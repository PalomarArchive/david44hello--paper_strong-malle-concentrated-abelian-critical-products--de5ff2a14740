/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform Vandermonde coefficient decay

Companion to Lemma B.2 of the frozen Strong Malle v1.01. We sample at
`log X = (1 + log r) * (β + j)`. Interpolation of the rescaled polynomial
uses fixed translated nodes. Its coefficient of order `k` is the original
coefficient times `(1 + log r)^k ≥ 1`, including when `r = 1`.
-/

namespace StrongMalle.Analytic

open Polynomial Finset Real

/-- Extract coefficients by Lagrange interpolation on a scaled arithmetic progression. -/
private theorem coeff_bound_of_samples {d : ℕ} {β scale B : ℝ} (p : ℝ[X])
    (hp : p.natDegree < d) (hs : 1 ≤ scale) (hB : 0 ≤ B)
    (hv : ∀ j ∈ range d, |p.eval (scale * (β + j))| ≤ B) (k : ℕ) :
    |p.coeff k| ≤ (∑ j ∈ range d, ∑ m ∈ range d,
      |(Lagrange.basis (range d) (fun i : ℕ ↦ β + i) j).coeff m|) * B := by
  classical
  let v : ℕ → ℝ := fun i ↦ β + i
  let q := p.comp (C scale * X)
  have hinj : Set.InjOn v (range d) := by
    intro i _ j _ hij
    exact_mod_cast add_left_cancel (show β + (i : ℝ) = β + j from hij)
  have hdeg : q.degree < ↑(range d).card := by
    rw [card_range]
    apply degree_le_natDegree.trans_lt
    apply WithBot.coe_lt_coe.mpr
    dsimp [q]
    rw [natDegree_comp, natDegree_C_mul_X _ (by linarith), mul_one]
    exact hp
  by_cases hk : k < d
  · have hcoeff := congrArg (fun f : ℝ[X] ↦ f.coeff k) (Lagrange.eq_interpolate hinj hdeg)
    simp only [Lagrange.interpolate_apply, finsetSum_coeff, coeff_C_mul] at hcoeff
    calc
      |p.coeff k| ≤ |p.coeff k| * scale ^ k :=
        le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hs)
      _ = |q.coeff k| := by simp [q, abs_mul, abs_of_nonneg (show 0 ≤ scale by linarith)]
      _ = |∑ j ∈ range d, q.eval (v j) * (Lagrange.basis (range d) v j).coeff k| :=
        congrArg abs hcoeff
      _ ≤ ∑ j ∈ range d, |q.eval (v j) * (Lagrange.basis (range d) v j).coeff k| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ range d, (∑ m ∈ range d, |(Lagrange.basis (range d) v j).coeff m|) * B := by
        refine sum_le_sum fun j hj ↦ ?_
        rw [abs_mul, mul_comm]
        apply mul_le_mul _ _ (abs_nonneg _) (sum_nonneg fun _ _ ↦ abs_nonneg _)
        · exact single_le_sum (fun m _ ↦ abs_nonneg ((Lagrange.basis (range d) v j).coeff m))
            (mem_range.mpr hk)
        · simpa [q, v, eval_comp] using hv j hj
      _ = _ := by rw [sum_mul]
  · rw [coeff_eq_zero_of_natDegree_lt (hp.trans_le (Nat.le_of_not_gt hk)), abs_zero]
    exact mul_nonneg (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _) hB

/-- The two scalar estimates at an individual log-scale node. Here `t` lies
between the initial node and a fixed upper bound `U`, and `x = exp ((1 + log r) * t)`.
The error has the full exponent `-α*τ` before the ε' loss. -/
private theorem normalized_sample_bounds
    {α τ δ C q₀ C₀ K₁ K₂ r D t U η ε' : ℝ}
    (hτ : 0 ≤ τ) (hδ : 0 ≤ δ) (hC : 0 ≤ C) (hC₀ : 1 ≤ C₀) (hK : 0 ≤ K₁)
    (hr : 1 ≤ r) (hD : 0 ≤ D) (hDle : D ≤ C₀ * r ^ q₀)
    (ht : 1 ≤ t) (htτ : τ ≤ t) (hterr : C * q₀ + α * τ ≤ t * δ)
    (htU : t ≤ U) (hη : 0 ≤ η) (hε : (1 + U) * η = ε')
    (N E : ℝ → ℝ)
    (herr : ∀ x, 2 ≤ x → |E x| ≤ K₁ * D ^ C * x ^ (α - δ))
    (hcount : ∀ x, r ^ τ ≤ x →
      0 ≤ N x ∧ N x ≤ K₂ * r ^ η * (x / r ^ τ) ^ (α + η)) :
    let z := (1 + log r) * t
    let x := exp z
    2 ≤ x ∧ (0 ≤ N x * exp (-z * α) ∧
      N x * exp (-z * α) ≤ |K₂| * exp (U * η) * r ^ (-α * τ + ε')) ∧
    |E x| * exp (-z * α) ≤ K₁ * C₀ ^ C * r ^ (-α * τ) := by
  let L := log r
  let z := (1 + L) * t
  let x := exp z
  change 2 ≤ x ∧ (0 ≤ N x * exp (-z * α) ∧ _) ∧ _
  have hrp : 0 < r := by linarith
  have hL : 0 ≤ L := log_nonneg hr
  have hzt : L * t ≤ z := by dsimp [z]; nlinarith
  have hz1 : 1 ≤ z := by dsimp [z]; nlinarith [mul_nonneg hL (show 0 ≤ t by linarith)]
  have hx2 : 2 ≤ x :=
    (show (2 : ℝ) ≤ exp 1 by linarith [Real.add_one_le_exp (1 : ℝ)]).trans
      (exp_le_exp.mpr hz1)
  have hzτ : L * τ ≤ z := (mul_le_mul_of_nonneg_left htτ hL).trans hzt
  have hxτ : r ^ τ ≤ x := by
    rw [rpow_def_of_pos hrp]; exact exp_le_exp.mpr hzτ
  obtain ⟨hN₀, hN⟩ := hcount x hxτ
  have hweight := (exp_pos (-z * α)).le
  refine ⟨hx2, ⟨mul_nonneg hN₀ hweight, ?_⟩, ?_⟩
  · have hratio : x / r ^ τ = exp (z - L * τ) := by
      rw [exp_sub, rpow_def_of_pos hrp]
    have hsum : L * η + (z - L * τ) * (α + η) + -z * α ≤
        U * η + L * (-α * τ + ε') := by
      have hzU : z ≤ (1 + L) * U := mul_le_mul_of_nonneg_left htU (by linarith)
      rw [← hε]
      nlinarith only [mul_le_mul_of_nonneg_right hzU hη,
        mul_nonneg (mul_nonneg hL hτ) hη]
    calc
      N x * exp (-z * α) ≤ (K₂ * r ^ η * (x / r ^ τ) ^ (α + η)) * exp (-z * α) :=
        mul_le_mul_of_nonneg_right hN hweight
      _ ≤ (|K₂| * r ^ η * (x / r ^ τ) ^ (α + η)) * exp (-z * α) := by
        gcongr; exact le_abs_self _
      _ = |K₂| * exp (L * η + (z - L * τ) * (α + η) + -z * α) := by
        rw [hratio, ← exp_mul, rpow_def_of_pos hrp, exp_add, exp_add]; dsimp [L]; ring
      _ ≤ |K₂| * exp (U * η + L * (-α * τ + ε')) :=
        mul_le_mul_of_nonneg_left (exp_le_exp.mpr hsum) (abs_nonneg _)
      _ = _ := by rw [exp_add, rpow_def_of_pos hrp]; dsimp [L]; ring
  · have hDC : D ^ C ≤ C₀ ^ C * exp (L * (q₀ * C)) := by
      calc
        D ^ C ≤ (C₀ * r ^ q₀) ^ C := rpow_le_rpow hD hDle hC
        _ = _ := by
          rw [mul_rpow (by linarith : 0 ≤ C₀) (rpow_nonneg hrp.le _),
            ← rpow_mul hrp.le, rpow_def_of_pos hrp]
    have hexp : L * (q₀ * C) + z * (α - δ) + -z * α ≤ L * (-α * τ) := by
      nlinarith only [mul_le_mul_of_nonneg_left hterr hL, mul_le_mul_of_nonneg_right hzt hδ]
    calc
      |E x| * exp (-z * α) ≤ K₁ * D ^ C * x ^ (α - δ) * exp (-z * α) :=
        mul_le_mul_of_nonneg_right (herr x hx2) hweight
      _ ≤ K₁ * (C₀ ^ C * exp (L * (q₀ * C))) * x ^ (α - δ) * exp (-z * α) := by
        gcongr
      _ = (K₁ * C₀ ^ C) * exp (L * (q₀ * C) + z * (α - δ) + -z * α) := by
        dsimp only [x]; rw [← exp_mul, exp_add, exp_add]; ring
      _ ≤ (K₁ * C₀ ^ C) * exp (L * (-α * τ)) :=
        mul_le_mul_of_nonneg_left (exp_le_exp.mpr hexp)
          (mul_nonneg hK (rpow_nonneg (by linarith) _))
      _ = _ := by rw [rpow_def_of_pos hrp]

/-- **Lemma B.2 (Vandermonde coefficient decay)**, with an explicit constant.
`K₂` supplies a uniform counting constant for each positive exponent.
The bound is simultaneous in the family member and in every coefficient index. -/
public theorem vandermonde_coefficient_decay
    {ι : Type*} (α τ δ C q₀ C₀ K₁ : ℝ) (d : ℕ) (K₂ : ℝ → ℝ)
    (_hα : 0 < α) (hτ : 0 < τ) (hδ : 0 < δ) (hC : 0 ≤ C)
    (_hq₀ : 1 ≤ q₀) (hC₀ : 1 ≤ C₀) (hK₁ : 1 ≤ K₁) (hd : 1 ≤ d)
    (r D : ι → ℝ) (N E : ι → ℝ → ℝ) (P : ι → ℝ[X])
    (hr : ∀ F, 1 ≤ r F) (hD : ∀ F, 1 ≤ D F ∧ D F ≤ C₀ * r F ^ q₀)
    (hdeg : ∀ F, (P F).natDegree ≤ d - 1)
    (hexpansion : ∀ F x, 2 ≤ x → N F x = x ^ α * (P F).eval (log x) + E F x)
    (herr : ∀ F x, 2 ≤ x → |E F x| ≤ K₁ * D F ^ C * x ^ (α - δ))
    (hcount : ∀ η > 0, ∀ F x, r F ^ τ ≤ x →
      0 ≤ N F x ∧ N F x ≤ K₂ η * r F ^ η * (x / r F ^ τ) ^ (α + η))
    (ε' : ℝ) (hε' : 0 < ε') :
    let β := max 1 (max τ ((C * q₀ + α * τ) / δ))
    let U := β + d
    let η := ε' / (1 + U)
    let V := ∑ j ∈ range d, ∑ m ∈ range d,
      |(Lagrange.basis (range d) (fun i : ℕ ↦ β + i) j).coeff m|
    ∀ F k, |(P F).coeff k| ≤
      (V * (|K₂ η| * exp (U * η) + K₁ * C₀ ^ C)) * r F ^ (-α * τ + ε') := by
  intro β U η V F k
  have hb : 1 ≤ β := le_max_left ..
  have hbτ : τ ≤ β := (le_max_left ..).trans (le_max_right ..)
  have hbe : C * q₀ + α * τ ≤ β * δ :=
    (div_le_iff₀ hδ).mp ((le_max_right ..).trans (le_max_right ..))
  have hU : 0 < 1 + U := by dsimp [U]; positivity
  have he : 0 < η := div_pos hε' hU
  have heq : (1 + U) * η = ε' := by dsimp [η]; field_simp
  have hrp : 0 < r F := lt_of_lt_of_le zero_lt_one (hr F)
  have hC₀p : 0 ≤ C₀ := by linarith
  have hK : 0 ≤ K₁ := by linarith
  have hB : 0 ≤ |K₂ η| * exp (U * η) + K₁ * C₀ ^ C :=
    add_nonneg (mul_nonneg (abs_nonneg _) (exp_pos _).le) (mul_nonneg hK (rpow_nonneg hC₀p _))
  rw [mul_assoc]
  apply coeff_bound_of_samples (P F) (by have := hdeg F; omega)
    (le_add_of_nonneg_right (log_nonneg (hr F))) (mul_nonneg hB (rpow_nonneg hrp.le _)) _ k
  intro j hj
  let t := β + j
  let z := (1 + log (r F)) * t
  have hbt : β ≤ t := le_add_of_nonneg_right (Nat.cast_nonneg j)
  have ht : 1 ≤ t := hb.trans hbt
  have htU : t ≤ U := by
    have hjd : j ≤ d := (mem_range.mp hj).le
    dsimp [t, U]; gcongr
  obtain ⟨hx, ⟨hN₀, hN⟩, hE⟩ : 2 ≤ exp z ∧ _ :=
    normalized_sample_bounds hτ.le hδ.le hC hC₀ hK (hr F)
      (zero_le_one.trans (hD F).1) (hD F).2 ht (hbτ.trans hbt)
      (hbe.trans (mul_le_mul_of_nonneg_right hbt hδ.le)) htU he.le heq
      (N F) (E F) (herr F) (hcount η he F)
  have hP : (P F).eval z = N F (exp z) * exp (-z * α) - E F (exp z) * exp (-z * α) := by
    rw [hexpansion F _ hx, log_exp, ← exp_mul, add_mul, add_sub_cancel_right,
      mul_right_comm, ← exp_add, neg_mul, add_neg_cancel, exp_zero, one_mul]
  change |(P F).eval z| ≤ _
  calc
    _ ≤ |N F (exp z) * exp (-z * α)| + |E F (exp z) * exp (-z * α)| := by
      rw [hP]
      exact abs_sub _ _
    _ ≤ |K₂ η| * exp (U * η) * r F ^ (-α * τ + ε') + K₁ * C₀ ^ C * r F ^ (-α * τ) := by
      rw [abs_of_nonneg hN₀, abs_mul, abs_of_pos (exp_pos _)]
      exact add_le_add hN hE
    _ ≤ _ := by
      rw [add_mul (|K₂ η| * exp (U * η)) (K₁ * C₀ ^ C)]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (rpow_le_rpow_of_exponent_le (hr F) (by linarith)) (mul_nonneg hK (rpow_nonneg hC₀p _)))

end StrongMalle.Analytic
