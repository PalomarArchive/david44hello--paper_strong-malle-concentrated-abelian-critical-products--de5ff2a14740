/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import StrongMalle.Analytic.ConvolutionDefs

/-! # The Dirichlet hyperbola identity with real cutoffs -/

@[expose] public section
noncomputable section
namespace StrongMalle.Analytic

private theorem cut_sum {x y : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) (f : ℕ → ℝ) :
    (∑ i ∈ Finset.Icc 1 ⌊x⌋₊, if (i : ℝ) ≤ y then f i else 0) =
      ∑ i ∈ Finset.Icc 1 ⌊y⌋₊, f i := by
  rw [← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_Icc, ← Nat.le_floor_iff hy]
  have := Nat.floor_mono hyx
  omega

private theorem cut_row {x : ℝ} (hx : 0 ≤ x) {i : ℕ} (hi : 1 ≤ i) (b : ℕ → ℝ) :
    (∑ j ∈ Finset.Icc 1 ⌊x⌋₊, if (i : ℝ) * j ≤ x then b j else 0) =
      partialSum b (x / i) := by
  have hi' : (0 : ℝ) < i := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hi)
  simp_rw [mul_comm (i : ℝ), ← le_div_iff₀ hi']
  exact cut_sum (div_nonneg hx hi'.le) (div_le_self hx (by exact_mod_cast hi)) b

/-- The change from a single triangular sum to the two short sums is exact
for all positive real cutoffs with product X. -/
theorem hyperbola_identity (a b : ℕ → ℝ) {u v : ℝ} (hu : 1 ≤ u) (hv : 1 ≤ v) :
    hyperbolaSum a b (u*v) =
      (∑ i ∈ Finset.Icc 1 ⌊u⌋₊, a i * partialSum b (u*v/i)) +
      (∑ j ∈ Finset.Icc 1 ⌊v⌋₊, b j * partialSum a (u*v/j)) -
      partialSum a u * partialSum b v := by
  let B := Finset.Icc 1 ⌊u*v⌋₊
  have hu0 := zero_le_one.trans hu
  have hv0 := zero_le_one.trans hv
  have hp := mul_nonneg hu0 hv0
  have hu' : u ≤ u*v := le_mul_of_one_le_right hu0 hv
  have hv' : v ≤ u*v := le_mul_of_one_le_left hv0 hu
  have hrow (f : ℕ → ℝ) (i : ℕ) (hi : i ∈ B) :
      partialSum f (u*v/i) = ∑ j ∈ B, if (i : ℝ)*j ≤ u*v then f j else 0 :=
    (cut_row hp (Finset.mem_Icc.mp hi).1 f).symm
  change (∑ i ∈ B, a i * partialSum b (u*v/i)) = _
  rw [← cut_sum hu0 hu' (fun i => a i * partialSum b (u*v/i)),
      ← cut_sum hv0 hv' (fun j => b j * partialSum a (u*v/j))]
  unfold partialSum
  rw [← cut_sum hu0 hu' a, ← cut_sum hv0 hv' b, Finset.sum_mul]
  change (∑ i ∈ B, a i * partialSum b (u*v/i)) =
    (∑ i ∈ B, if (i : ℝ) ≤ u then a i * partialSum b (u*v/i) else 0) +
    (∑ j ∈ B, if (j : ℝ) ≤ v then b j * partialSum a (u*v/j) else 0) -
    ∑ i ∈ B, (if (i : ℝ) ≤ u then a i else 0) * ∑ j ∈ B, if (j : ℝ) ≤ v then b j else 0
  have rows (c f : ℕ → ℝ) (t : ℝ) :
      (∑ i ∈ B, if (i : ℝ) ≤ t then c i * partialSum f (u*v/i) else 0) =
      ∑ i ∈ B, ∑ j ∈ B, if (i : ℝ) ≤ t ∧ (i : ℝ)*j ≤ u*v then c i*f j else 0 := by
    apply Finset.sum_congr rfl
    intro i hi
    by_cases hit : (i : ℝ) ≤ t
    · simp [hit, hrow f i hi, Finset.mul_sum, mul_ite]
    · simp [hit]
  rw [rows a b u, rows b a v, Finset.sum_comm (f := fun (j i : ℕ) =>
    if (j : ℝ) ≤ v ∧ (j : ℝ)*i ≤ u*v then b j*a i else 0)]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [hrow b i hi, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  by_cases h : (i : ℝ) ≤ u <;> by_cases k : (j : ℝ) ≤ v
  · have hprod := mul_le_mul h k (Nat.cast_nonneg j) hu0
    simp [h, k, hprod, mul_comm (j : ℝ), mul_comm (b j) (a i)]
  · simp [h, k, mul_ite]
  · simp [h, k, mul_comm (j : ℝ), mul_comm (b j) (a i), mul_ite]
  · have hprod : u*v < (i : ℝ)*j :=
      (mul_le_mul_of_nonneg_left (lt_of_not_ge k).le hu0).trans_lt
        (mul_lt_mul_of_pos_right (lt_of_not_ge h) (hv0.trans_lt (lt_of_not_ge k)))
    simp [h, k, hprod.not_ge]

end StrongMalle.Analytic
