/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import StrongMalle.Defs

/-! # Cauchy's obstruction at the critical product-action index -/

@[expose] public section
noncomputable section

namespace StrongMalle

/-- Under the critical bound, applying the first `p` powers of `s` to each
cycle representative gives a bijection. In particular, a singleton cycle
would give two different preimages of its representative. -/
private theorem prime_order_critical_index {X : Type*} [Finite X]
    (s : Equiv.Perm X) {p a : ℕ} (hp : p.Prime) (hs : orderOf s = p)
    (hmin : a ≤ permIndex s) (hbalance : p * a + Nat.card X = p * Nat.card X) :
    permIndex s = a ∧ (∀ x : X, s x ≠ x) ∧
      ∀ x : X, Function.minimalPeriod s x = p := by
  classical
  let q : X → Cycles s := Quotient.mk _
  have hcycle (x : X) : s.SameCycle (q x).out x :=
    Quotient.exact (Quotient.out_eq (q x))
  let enumerate : Fin p × Cycles s → X := fun u => (s ^ (u.1 : ℕ)) u.2.out
  have hsurj : Function.Surjective enumerate := by
    intro x
    obtain ⟨i, hi, hx⟩ := (hcycle x).exists_pow_eq'
    exact ⟨(⟨i, hs ▸ hi⟩, q x), hx⟩
  have hc : Nat.card (Cycles s) ≤ Nat.card X :=
    Nat.card_le_card_of_surjective q Quotient.mk_surjective
  change a ≤ Nat.card X - Nat.card (Cycles s) at hmin
  have hsum : a + Nat.card (Cycles s) ≤ Nat.card X := by omega
  have hbound : p * Nat.card (Cycles s) ≤ Nat.card X := by
    have hmul := Nat.mul_le_mul_left p hsum
    rw [Nat.mul_add, ← hbalance] at hmul
    exact Nat.le_of_add_le_add_left hmul
  have hcard : Nat.card (Fin p × Cycles s) = p * Nat.card (Cycles s) := by
    rw [Nat.card_prod, Nat.card_fin]
  have hbij := hsurj.bijective_of_nat_card_le (hcard.trans_le hbound)
  have hcount : p * Nat.card (Cycles s) = Nat.card X :=
    hcard.symm.trans (Nat.card_eq_of_bijective enumerate hbij)
  have hindex : a + Nat.card (Cycles s) = Nat.card X := by
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    rw [Nat.mul_add, hcount, hbalance]
  have hfree (x : X) (hx : s x = x) : False := by
    have hrep := (hcycle x).apply_eq_self_iff.mpr hx
    let i : Fin p := ⟨0, hp.pos⟩
    let j : Fin p := ⟨1, hp.one_lt⟩
    have he : enumerate (i, q x) = enumerate (j, q x) := by
      simpa [enumerate, i, j] using hrep.symm
    have hij := congrArg (fun u : Fin p × Cycles s => (u.1 : ℕ)) (hbij.injective he)
    exact Nat.zero_ne_one hij
  refine ⟨by unfold permIndex; omega, hfree, fun x => ?_⟩
  let : Fact p.Prime := ⟨hp⟩
  apply Function.minimalPeriod_eq_prime _ (hfree x)
  change (s : X → X)^[p] x = x
  rw [← Equiv.Perm.coe_pow, ← hs, pow_orderOf_eq_one]
  rfl

/-- At the critical tie, the prime divides the degree, the degree divides
the group order, and every element of order `p` attains the minimum index
and has period `p` at every point. Such an element exists by Cauchy's theorem. -/
theorem cauchy_obstruction {H X : Type*} [Group H] [Finite H] [Finite X]
    [Nontrivial X] [MulAction H X] [FaithfulSMul H X] [MulAction.IsPretransitive H X]
    {p : ℕ} (hp : p.Prime)
    (htie : p * minIndexBy (MulAction.toPerm : H → Equiv.Perm X) = Nat.card X * (p - 1)) :
    p ∣ Nat.card X ∧ Nat.card X ∣ Nat.card H ∧ (∃ h : H, orderOf h = p) ∧
      ∀ h : H, orderOf h = p →
        permIndex (MulAction.toPerm h : Equiv.Perm X) =
          minIndexBy (MulAction.toPerm : H → Equiv.Perm X) ∧
        (∀ x : X, h • x ≠ x) ∧
        ∀ x : X, Function.minimalPeriod (MulAction.toPerm h : Equiv.Perm X) x = p := by
  classical
  let a := minIndexBy (MulAction.toPerm : H → Equiv.Perm X)
  have hbalance : p * a + Nat.card X = p * Nat.card X := by
    dsimp only [a]
    rw [htie, ← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hp.one_le, Nat.mul_comm]
  have hdegree : p ∣ Nat.card X := by
    apply (Nat.dvd_add_right (Nat.dvd_mul_right p a)).mp
    rw [hbalance]
    exact Nat.dvd_mul_right _ _
  let x : X := Classical.arbitrary X
  have hgroup : Nat.card X ∣ Nat.card H := by
    have horbit := Nat.card_congr (MulAction.orbitEquivQuotientStabilizer H x)
    rw [MulAction.orbit_eq_univ, Nat.card_univ] at horbit
    rw [horbit]
    exact (MulAction.stabilizer H x).card_quotient_dvd_card
  let : Fact p.Prime := ⟨hp⟩
  refine ⟨hdegree, hgroup, exists_prime_orderOf_dvd_card' p (hdegree.trans hgroup), ?_⟩
  intro h hh
  have hne : h ≠ 1 := by
    rintro rfl
    exact hp.ne_one (hh.symm.trans orderOf_one)
  have hmin : a ≤ permIndex (MulAction.toPerm h : Equiv.Perm X) :=
    Nat.sInf_le ⟨h, hne, rfl⟩
  have horder : orderOf (MulAction.toPerm h : Equiv.Perm X) = p :=
    (orderOf_injective (MulAction.toPermHom H X) MulAction.toPerm_injective h).trans hh
  exact prime_order_critical_index _ hp horder hmin hbalance

end StrongMalle
