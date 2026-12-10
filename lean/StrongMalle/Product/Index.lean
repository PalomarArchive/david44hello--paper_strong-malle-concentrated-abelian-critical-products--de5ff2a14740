/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import StrongMalle.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # The two index bounds and their equality cases -/

@[expose] public section
noncomputable section
namespace StrongMalle

/-- There are at most as many cycles as points, including on the empty type. -/
theorem count_cycles_le {X : Type*} [Finite X] (s : Equiv.Perm X) :
    Nat.card (Cycles s) ≤ Nat.card X :=
  Nat.card_le_card_of_surjective (Quotient.mk (Equiv.Perm.SameCycle.setoid s))
    (fun y => Quotient.inductionOn y fun x => ⟨x, rfl⟩)

/-- Compare the product-cycle formula to each pure factor, retaining both
individual equality cases. Here k is the number of cycles in the regular factor. -/
theorem gcd_index_comparison {ι : Type*} [Fintype ι] (l : ι → ℕ)
    (hl : ∀ i, 0 < l i) {d k : ℕ} (hd : 0 < d) (hk : 0 < k) :
    let m := ∑ i, l i
    let n := k * d
    let ix := m * n - k * ∑ i, Nat.gcd (l i) d
    let left := n * (m - Fintype.card ι)
    let right := m * (n - k)
    max left right ≤ ix ∧
      (ix = left ↔ ∀ i, d ∣ l i) ∧ (ix = right ↔ ∀ i, l i ∣ d) := by
  classical
  dsimp only
  let S := ∑ i, Nat.gcd (l i) d
  let m := ∑ i, l i
  let c := Fintype.card ι
  have h1 (i : ι) : Nat.gcd (l i) d ≤ d := Nat.gcd_le_right _ hd
  have h2 (i : ι) : Nat.gcd (l i) d ≤ l i := Nat.gcd_le_left _ (hl i)
  have hC : c ≤ m := by
    simpa [c, m] using Finset.sum_le_sum (s := Finset.univ) (f := fun _ : ι => 1)
      (g := l) fun i _ => hl i
  have hS1 : S ≤ c * d := by
    simpa [S, c] using Finset.sum_le_sum (s := Finset.univ) fun i _ => h1 i
  have hS2 : S ≤ m := Finset.sum_le_sum fun i _ => h2 i
  have e1 : S = c * d ↔ ∀ i, d ∣ l i := by
    have h := Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (fun i _ => h1 i)
    simpa [S, c, Nat.gcd_eq_right_iff_dvd] using h
  have e2 : S = m ↔ ∀ i, l i ∣ d := by
    have h := Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (fun i _ => h2 i)
    simpa [S, m, Nat.gcd_eq_left_iff_dvd] using h
  change max (k * d * (m-c)) (m * (k*d-k)) ≤ m*(k*d)-k*S ∧
    (_ ↔ _) ∧ (_ ↔ _)
  have hre : k*d*(m-c) = m*(k*d)-k*(c*d) := by
    rw [Nat.mul_sub]; congr 1 <;> ring
  have hre' : m*(k*d-k) = m*(k*d)-k*m := by rw [Nat.mul_sub, Nat.mul_comm m k]
  have hbound₁ : k*(c*d) ≤ m*(k*d) := by
    calc k*(c*d) = c*(k*d) := by ring
         _ ≤ m*(k*d) := Nat.mul_le_mul_right _ hC
  have hbound₂ : k*m ≤ m*(k*d) := by
    rw [Nat.mul_comm k m]
    gcongr
    exact Nat.le_mul_of_pos_right _ hd
  have hs₁ := Nat.mul_le_mul_left k hS1
  have hs₂ := Nat.mul_le_mul_left k hS2
  change max (k*d*(m-c)) (m*(k*d-k)) ≤ m*(k*d)-k*S ∧
    (m*(k*d)-k*S = k*d*(m-c) ↔ _) ∧ (m*(k*d)-k*S = m*(k*d-k) ↔ _)
  rw [hre, hre', ← e1, ← e2]
  refine ⟨max_le (by omega) (by omega), ?_, ?_⟩
  · constructor
    · intro h
      exact Nat.eq_of_mul_eq_mul_left hk (by omega)
    · intro h
      rw [h]
  · constructor
    · intro h
      exact Nat.eq_of_mul_eq_mul_left hk (by omega)
    · rintro h
      rw [h]

end StrongMalle
