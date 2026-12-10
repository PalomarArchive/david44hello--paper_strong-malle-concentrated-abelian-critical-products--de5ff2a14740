/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import StrongMalle.Analytic.ConvolutionDefs
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A uniform Dirichlet moment from a partial-sum bound -/

namespace StrongMalle.Analytic

open Real Finset

/-- Reindex a finite sum over strictly positive integers starting at zero. -/
public theorem sum_positive_eq_range (f : ℕ → ℝ) (n : ℕ) :
    ∑ m ∈ Icc 1 n, f m = ∑ i ∈ range n, f (i+1) := by
  have h : Ico 1 (n+1) = Icc 1 n := by ext; simp
  simpa [Nat.Ico_zero_eq_range, h, Nat.add_comm 1] using
    (sum_Ico_add f 0 n 1).symm

/-- Dyadic summation of a nonnegative Dirichlet moment. The majorant depends
only on the growth exponent and the exponent of the weight. -/
public theorem dirichlet_mass_bound {p s : ℝ} (hp : 0 ≤ p) (hps : p < s) :
    ∃ K : ℝ, 0 < K ∧ ∀ (a : ℕ → ℝ) (M : ℝ), 0 ≤ M →
      (∀ n, 0 ≤ a (n+1)) → (∀ x, 1 ≤ x → partialSum a x ≤ M * x ^ p) →
      let w := fun n : ℕ ↦ a (n+1) * ((n+1 : ℕ) : ℝ) ^ (-s)
      Summable w ∧ ∑' n, w n ≤ K * M := by
  let q := (2 : ℝ) ^ (p - s)
  have hq : 0 ≤ q := rpow_nonneg (by norm_num) _
  have hq1 : q < 1 := rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  let A := (2 : ℝ) ^ p
  have hA : 0 < A := rpow_pos_of_pos (by norm_num) _
  refine ⟨1 + A * (1 - q)⁻¹, by positivity, ?_⟩
  intro a M hM ha hsum w
  have hw (i : ℕ) : 0 ≤ w i := mul_nonneg (ha i) (rpow_nonneg (by positivity) _)
  have hpartial (N : ℕ) (hN : 1 ≤ N) :
      ∑ i ∈ range N, a (i+1) ≤ M * (N : ℝ) ^ p := by
    simpa [partialSum, sum_positive_eq_range] using hsum (N : ℝ) (by exact_mod_cast hN)
  have hblock (k : ℕ) :
      ∑ i ∈ Ico (2^k) (2^(k+1)), w i ≤ M * A * q ^ k := by
    have hc : 0 ≤ ((2 : ℝ)^k) ^ (-s) := rpow_nonneg (by positivity) _
    calc
      _ ≤ ∑ i ∈ Ico (2^k) (2^(k+1)), a (i+1) * ((2 : ℝ)^k) ^ (-s) := by
        apply sum_le_sum
        intro i hi
        apply mul_le_mul_of_nonneg_left _ (ha i)
        apply rpow_le_rpow_of_nonpos (by positivity) _ (by linarith)
        exact_mod_cast (mem_Ico.mp hi).1.trans (Nat.le_succ i)
      _ = (∑ i ∈ Ico (2^k) (2^(k+1)), a (i+1)) * ((2 : ℝ)^k) ^ (-s) := (sum_mul ..).symm
      _ ≤ (∑ i ∈ range (2^(k+1)), a (i+1)) * ((2 : ℝ)^k) ^ (-s) := by
        apply mul_le_mul_of_nonneg_right _ hc
        exact sum_le_sum_of_subset_of_nonneg (fun _ hi ↦ mem_range.mpr (mem_Ico.mp hi).2)
          (fun i _ _ ↦ ha i)
      _ ≤ (M * ((2 : ℝ)^(k+1))^p) * ((2 : ℝ)^k) ^ (-s) := by
        apply mul_le_mul_of_nonneg_right _ hc
        simpa using hpartial (2^(k+1)) (k+1).one_le_two_pow
      _ = _ := by
        simp only [q, A, pow_succ, mul_rpow (by positivity : 0 ≤ (2 : ℝ)^k) (by norm_num : 0 ≤ (2:ℝ)),
          ← rpow_natCast_mul (by norm_num : 0 ≤ (2:ℝ)), ← rpow_mul_natCast (by norm_num : 0 ≤ (2:ℝ))]
        rw [show (p-s)*(k:ℝ) = (k:ℝ)*p + (k:ℝ)*(-s) by ring,
          rpow_add (by norm_num : 0 < (2:ℝ))]
        ring
  have hdyad (k : ℕ) :
      ∑ i ∈ range (2^k), w i ≤ M + M * A * ∑ j ∈ range k, q^j := by
    induction k with
    | zero =>
      simpa [w] using hpartial 1 (by decide)
    | succ k ih =>
      have hinc : 2^k ≤ 2^(k+1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ k)
      rw [← sum_range_add_sum_Ico _ hinc, sum_range_succ, mul_add, ← add_assoc]
      exact add_le_add ih (hblock k)
  have hall (N : ℕ) : ∑ i ∈ range N, w i ≤ (1 + A * (1 - q)⁻¹) * M := by
    calc
      _ ≤ ∑ i ∈ range (2^N), w i :=
        sum_le_sum_of_subset_of_nonneg (range_mono (by have := Nat.lt_two_pow_self (n := N); omega))
          (fun i _ _ ↦ hw i)
      _ ≤ _ := hdyad N
      _ ≤ M + M * A * (1 - q)⁻¹ := by
        apply add_le_add le_rfl
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hM hA.le)
        rw [← tsum_geometric_of_lt_one hq hq1]
        exact (summable_geometric_of_lt_one hq hq1).sum_le_tsum _ (fun _ _ ↦ pow_nonneg hq _)
      _ = _ := by ring
  exact ⟨summable_of_sum_range_le hw hall, Real.tsum_le_of_sum_range_le hw hall⟩

end StrongMalle.Analytic
