/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import StrongMalle.Defs

/-! # Permutation indices above equal-sized blocks -/

@[expose] public section
noncomputable section

namespace StrongMalle

/-- Lemma 4.1 in the form of a permutation preserving a system of blocks. Each
cycle above a block cycle contains a point over a chosen representative block. -/
theorem block_index_le {X Y : Type*} [Finite X] [Finite Y]
    (s : Equiv.Perm X) (t : Equiv.Perm Y) (π : X → Y) (k : ℕ)
    (hπ : Function.Semiconj π s t) (hf : ∀ y, Nat.card {x // π x = y} = k) :
    k * permIndex t ≤ permIndex s := by
  classical
  let _ := Fintype.ofFinite Y
  let representatives := (c : Cycles t) × {x // π x = c.out}
  let tag : representatives → Cycles s :=
    fun z => Quotient.mk (Equiv.Perm.SameCycle.setoid s) z.2.val
  have hsur : Function.Surjective tag := by
    intro c
    let x := c.out
    let b : Cycles t := Quotient.mk _ (π x)
    have hrel : t.SameCycle (π x) b.out := Quotient.exact (Quotient.out_eq b).symm
    obtain ⟨n, hn⟩ := hrel.exists_nat_pow_eq
    have hmap : π ((s ^ n) x) = b.out := (hπ.iterate_right n x).trans hn
    refine ⟨⟨b, ⟨(s ^ n) x, hmap⟩⟩, ?_⟩
    change Quotient.mk _ ((s ^ n) x) = c
    apply Eq.trans _ (Quotient.out_eq c)
    apply Quotient.sound
    exact (s.sameCycle_pow_left).mpr (Equiv.Perm.SameCycle.refl s x)
  have hcycles := Nat.card_le_card_of_surjective tag hsur
  have hsize : Nat.card representatives = Nat.card (Cycles t) * k := by
    simp only [representatives, Nat.card_sigma, hf, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id, Fintype.card_eq_nat_card]
  have htotal : Nat.card X = Nat.card Y * k := by
    simpa only [Nat.card_sigma, hf, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id, Fintype.card_eq_nat_card] using (Nat.card_congr (Equiv.sigmaFiberEquiv π)).symm
  dsimp [permIndex]
  rw [htotal, Nat.mul_sub, Nat.mul_comm k (Nat.card Y), Nat.mul_comm k (Nat.card (Cycles t))]
  exact Nat.sub_le_sub_left (hcycles.trans_eq hsize) _

end StrongMalle
