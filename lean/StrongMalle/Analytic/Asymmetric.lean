/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import StrongMalle.Analytic.DirichletMoments
public import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Asymmetric power-saving Dirichlet hyperbola convolution

Companion to Lemma B.1(b) of Strong Malle v1.01. A single summable
Dirichlet weight controls both the translated polynomial coefficients and
the approximation to the convolution, including its omitted tail.
-/

namespace StrongMalle.Analytic

open Real Finset Polynomial

/-- On both signs of a logarithmic argument, a fixed positive power controls
every polynomial of bounded degree with a uniform coefficient-norm factor. -/
private theorem polynomial_log_bound (r : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ (Q : ℝ[X]), Q.natDegree < r →
      ∀ y v : ℝ, 1 ≤ y → |v| ≤ log y →
        |Q.eval v| ≤ H * coeffSup r Q * y ^ δ := by
  let c := fun k : ℕ ↦ (k.factorial : ℝ) / δ^k
  have hc (k) : 0 ≤ c k := by dsimp [c]; positivity
  refine ⟨1 + ∑ k ∈ range r, c k, le_add_of_nonneg_right (sum_nonneg fun k _ ↦ hc k), ?_⟩
  intro Q hQ y v hy hv
  have hnorm : 0 ≤ coeffSup r Q := norm_nonneg _
  have hy' : 0 < y := by linarith
  have hpow (k : ℕ) : |v|^k ≤ c k * y^δ := by
    have h := (div_le_iff₀ (by positivity : 0 < (k.factorial : ℝ))).mp
      (pow_div_factorial_le_exp _ (mul_nonneg (log_nonneg hy) hδ.le) k)
    calc
      _ ≤ (log y)^k := pow_le_pow_left₀ (abs_nonneg _) hv k
      _ ≤ _ := by
        dsimp [c]
        rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hδ k)]
        rw [mul_pow, ← rpow_def_of_pos hy', mul_comm (y^δ)] at h
        exact h
  calc
    |Q.eval v| = |∑ k ∈ range r, Q.coeff k * v^k| := by rw [eval_eq_sum_range' hQ]
    _ ≤ ∑ k ∈ range r, |Q.coeff k * v^k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ range r, c k * (coeffSup r Q * y^δ) := by
      apply sum_le_sum
      intro k hk
      have hkQ : |Q.coeff k| ≤ coeffSup r Q :=
        norm_le_pi_norm (fun i : Fin r ↦ Q.coeff i.val) ⟨k, mem_range.mp hk⟩
      rw [abs_mul, abs_pow]
      calc
        _ ≤ coeffSup r Q * (c k * y^δ) :=
          mul_le_mul hkQ (hpow k) (pow_nonneg (abs_nonneg _) _) hnorm
        _ = _ := by ring
    _ = (∑ k ∈ range r, c k) * (coeffSup r Q * y^δ) := (sum_mul ..).symm
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hnorm (rpow_nonneg hy'.le _))

/-- Construct the limiting polynomial by summing the actual Taylor coefficients
of each translated polynomial. The index `i` in the series denotes `m-1`. -/
private theorem shifted_polynomial
    {r : ℕ} {α δ H : ℝ} (Q : ℝ[X]) (hQ : Q.natDegree < r)
    (hlog : ∀ (P : ℝ[X]), P.natDegree < r → ∀ y v : ℝ, 1 ≤ y → |v| ≤ log y →
      |P.eval v| ≤ H * coeffSup r P * y ^ δ)
    (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a (n+1))
    (hw : Summable fun n : ℕ ↦ a (n+1) * ((n+1 : ℕ) : ℝ) ^ (-(α-δ))) :
    ∃ R : ℝ[X], R.natDegree ≤ r-1 ∧ ∀ u : ℝ,
      HasSum (fun n : ℕ ↦ a (n+1) * ((n+1 : ℕ) : ℝ) ^ (-α) *
        Q.eval (u - log (n+1 : ℕ))) (R.eval u) := by
  classical
  let b := fun n : ℕ ↦ a (n+1) * ((n+1 : ℕ) : ℝ) ^ (-α)
  let T := fun n : ℕ ↦ taylor (-log (n+1 : ℕ)) Q
  let c := fun k n : ℕ ↦ b n * (T n).coeff k
  have hcoef (k : ℕ) : Summable (c k) := by
    let P := hasseDeriv k Q
    have hP : P.natDegree < r := (natDegree_hasseDeriv_le Q k).trans_lt
      ((Nat.sub_le ..).trans_lt hQ)
    apply Summable.of_norm_bounded (hw.mul_right (H * coeffSup r P))
    intro n
    let m : ℝ := (n+1 : ℕ)
    have hm : 1 ≤ m := by dsimp [m]; exact_mod_cast Nat.le_add_left 1 n
    have hmp : 0 < m := by linarith
    have hb : 0 ≤ b n := mul_nonneg (ha n) (rpow_nonneg hmp.le _)
    have h := hlog P hP m (-log m) hm (by rw [abs_neg, abs_of_nonneg (log_nonneg hm)])
    change |b n * (T n).coeff k| ≤ (a (n+1) * m^(-(α-δ))) * _
    rw [abs_mul, abs_of_nonneg hb]
    calc
      _ ≤ b n * ((H * coeffSup r P) * m^δ) :=
        mul_le_mul_of_nonneg_left (by simpa [T, P, m, taylor_coeff] using h) hb
      _ = _ := by
        change (a (n+1) * m^(-α)) * _ = _
        rw [show -(α-δ) = -α + δ by ring, rpow_add hmp]; ring
  let R := ∑ k ∈ range r, monomial k (∑' n, c k n)
  refine ⟨R, natDegree_sum_le_of_forall_le _ _ (fun k hk ↦ (natDegree_monomial_le _).trans
    (by have := mem_range.mp hk; omega)), ?_⟩
  intro u
  have heval (n : ℕ) : b n * Q.eval (u - log (n+1 : ℕ)) = ∑ k ∈ range r, c k n * u^k := by
    have hT : (T n).natDegree < r := by simpa [T] using hQ
    rw [show Q.eval (u - log (n+1 : ℕ)) = (T n).eval u by simp [T, taylor_apply, eval_comp, sub_eq_add_neg],
      eval_eq_sum_range' hT, mul_sum]
    exact sum_congr rfl fun k _ ↦ by dsimp [c]; ring
  change HasSum (fun n : ℕ ↦ b n * _) _
  simp_rw [heval]
  simpa [R, eval_finsetSum, eval_monomial] using
    (hasSum_sum (s := range r) fun k _ ↦ (hcoef k).hasSum.mul_right (u^k))

/-- Extend the error bound below the first integer. In that range the sum
vanishes and the entire polynomial is a tail evaluated at `-log (1/y)`. -/
private theorem partial_error_all_scales {α δ₂ δ H M : ℝ} {r : ℕ}
    (b : ℕ → ℝ) (Q : ℝ[X]) (hM : 0 ≤ M) (hH : 1 ≤ H) (hδ₂ : δ ≤ δ₂)
    (hlog : ∀ y v : ℝ, 1 ≤ y → |v| ≤ log y →
      |Q.eval v| ≤ H * coeffSup r Q * y ^ δ)
    (hB : ∀ y, 1 ≤ y → |partialSum b y - y^α * Q.eval (log y)| ≤ M * y^(α-δ₂))
    {y : ℝ} (hy : 0 < y) :
    |partialSum b y - y^α * Q.eval (log y)| ≤ H * (coeffSup r Q + M) * y^(α-δ) := by
  have hq : 0 ≤ coeffSup r Q := norm_nonneg _
  by_cases h : 1 ≤ y
  · refine (hB y h).trans (mul_le_mul ?_ (rpow_le_rpow_of_exponent_le h (by linarith))
      (rpow_nonneg hy.le _) (by positivity))
    exact (le_add_of_nonneg_left hq : M ≤ coeffSup r Q + M).trans
      (le_mul_of_one_le_left (by positivity) hH)
  · have hlt := lt_of_not_ge h
    have hz : partialSum b y = 0 := by simp [partialSum, Nat.floor_eq_zero.mpr hlt]
    rw [hz, zero_sub, abs_neg, abs_mul, abs_of_pos (rpow_pos_of_pos hy α)]
    have hInv : 1 ≤ y⁻¹ := (one_le_inv₀ hy).mpr hlt.le
    have hb := hlog y⁻¹ (log y) hInv (by rw [log_inv, abs_of_nonpos (log_nonpos hy.le hlt.le)])
    calc
      _ ≤ y^α * (H * coeffSup r Q * (y⁻¹)^δ) := mul_le_mul_of_nonneg_left hb (rpow_nonneg hy.le _)
      _ = H * coeffSup r Q * y^(α-δ) := by
        rw [← rpow_neg_eq_inv_rpow, sub_eq_add_neg, rpow_add hy]; ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right hM

/-- The infinite series of fiber partial sums is the finite hyperbola sum. -/
private theorem hyperbola_hasSum (a b : ℕ → ℝ) (x : ℝ) :
    HasSum (fun n : ℕ ↦ a (n+1) * partialSum b (x / (n+1 : ℕ))) (hyperbolaSum a b x) := by
  rw [hyperbolaSum, sum_positive_eq_range]
  apply hasSum_sum_of_ne_finset_zero
  intro n hn
  have hle : ⌊x⌋₊ ≤ n := Nat.le_of_not_gt (fun h ↦ hn (mem_range.mpr h))
  have hlt : x < (n+1 : ℕ) := Nat.lt_of_floor_lt (by omega)
  have h : x / (n+1 : ℕ) < 1 := (div_lt_one (by positivity)).mpr hlt
  rw [partialSum, Nat.floor_eq_zero.mpr h]
  simp

/-- **Lemma B.1(b), asymmetric exponents.** The constant precedes both
sequences, the input polynomial and both error scales. The series at each
real argument converges absolutely and has sum equal to the evaluation of
one polynomial of the asserted degree. In the series, `m = n+1`. -/
public theorem asymmetric_convolution (α α₁ : ℝ) (r₂ : ℕ) (δ₂ δ : ℝ)
    (hα₁ : 0 ≤ α₁) (_hα : α₁ < α) (hr : 1 ≤ r₂) (_hδ₂ : 0 < δ₂)
    (hδ : 0 < δ) (hgap : δ < min δ₂ (α-α₁)) :
    ∃ K : ℝ, 0 < K ∧ ∀ (a b : ℕ → ℝ) (Q : ℝ[X]) (MA MB : ℝ),
      (∀ n, 0 ≤ a (n+1)) → (∀ n, 0 ≤ b (n+1)) → 0 ≤ MA → 0 ≤ MB →
      Q.natDegree ≤ r₂-1 →
      (∀ x, 1 ≤ x → partialSum a x ≤ MA * x^α₁) →
      (∀ x, 1 ≤ x → |partialSum b x - x^α * Q.eval (log x)| ≤ MB * x^(α-δ₂)) →
      ∃ R : ℝ[X], R.natDegree ≤ r₂-1 ∧
        (∀ u : ℝ,
          let f := fun n : ℕ ↦ a (n+1) * ((n+1 : ℕ) : ℝ)^(-α) * Q.eval (u - log (n+1 : ℕ))
          Summable (fun n ↦ |f n|) ∧ HasSum f (R.eval u)) ∧
        ∀ x : ℝ, 2 ≤ x →
          |hyperbolaSum a b x - x^α * R.eval (log x)| ≤
            K * MA * (coeffSup r₂ Q + MB) * x^(α-δ) := by
  have hs : α₁ < α-δ := by linarith [(lt_min_iff.mp hgap).2]
  obtain ⟨K, hK, mass⟩ := dirichlet_mass_bound hα₁ hs
  obtain ⟨H, hH, polyBound⟩ := polynomial_log_bound r₂ hδ
  refine ⟨K * H, mul_pos hK (by linarith), ?_⟩
  intro a b Q MA MB ha _hb hMA hMB hdeg hA hB
  have hQ : Q.natDegree < r₂ := by omega
  let w := fun n : ℕ ↦ a (n+1) * ((n+1 : ℕ) : ℝ)^(-(α-δ))
  obtain ⟨hw, hmass⟩ : Summable w ∧ ∑' n, w n ≤ K * MA := mass a MA hMA ha hA
  obtain ⟨R, hR, hseries⟩ := shifted_polynomial Q hQ polyBound a ha hw
  refine ⟨R, hR, fun u ↦ ⟨(hseries u).summable.abs, hseries u⟩, ?_⟩
  intro x hx
  have hx' : 0 < x := by linarith
  let S := H * (coeffSup r₂ Q + MB) * x^(α-δ)
  have hq : 0 ≤ coeffSup r₂ Q := norm_nonneg _
  have hS : 0 ≤ S := by dsimp [S]; positivity
  let f := fun n : ℕ ↦ a (n+1) * partialSum b (x / (n+1 : ℕ)) -
    x^α * (a (n+1) * ((n+1 : ℕ) : ℝ)^(-α) * Q.eval (log x - log (n+1 : ℕ)))
  have hf : HasSum f (hyperbolaSum a b x - x^α * R.eval (log x)) :=
    (hyperbola_hasSum a b x).sub ((hseries (log x)).mul_left _)
  have hpoint (n : ℕ) : |f n| ≤ S * w n := by
    let m : ℝ := (n+1 : ℕ)
    have hm : 0 < m := by dsimp [m]; positivity
    have splitPow (t : ℝ) : (x/m)^t = x^t * m^(-t) := by
      rw [div_rpow hx'.le hm.le, rpow_neg hm.le, div_eq_mul_inv]
    have hterm : f n = a (n+1) * (partialSum b (x/m) - (x/m)^α * Q.eval (log (x/m))) := by
      dsimp only [f, m]
      rw [splitPow, log_div hx'.ne' hm.ne']; dsimp [m]; ring
    rw [hterm, abs_mul, abs_of_nonneg (ha n)]
    calc
      _ ≤ a (n+1) * (H * (coeffSup r₂ Q + MB) * (x/m)^(α-δ)) :=
        mul_le_mul_of_nonneg_left (partial_error_all_scales b Q hMB hH
          (lt_min_iff.mp hgap).1.le (polyBound Q hQ) hB (div_pos hx' hm)) (ha n)
      _ = _ := by rw [splitPow]; dsimp [S, w, m]; ring
  have hmajorant := hw.hasSum.mul_left S
  have htotal : |hyperbolaSum a b x - x^α * R.eval (log x)| ≤ S * ∑' n, w n :=
    abs_le.mpr ⟨hasSum_le (fun n ↦ (abs_le.mp (hpoint n)).1) hmajorant.neg hf,
      hasSum_le (fun n ↦ (abs_le.mp (hpoint n)).2) hf hmajorant⟩
  calc
    _ ≤ S * ∑' n, w n := htotal
    _ ≤ S * (K * MA) := mul_le_mul_of_nonneg_left hmass hS
    _ = _ := by dsimp [S]; ring

end StrongMalle.Analytic
