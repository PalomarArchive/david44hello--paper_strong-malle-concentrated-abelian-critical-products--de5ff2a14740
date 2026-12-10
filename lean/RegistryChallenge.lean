/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.Dynamics.PeriodicPts.Lemmas
public import Mathlib.GroupTheory.GroupAction.Quotient

/-! # Mixed minimal-index elements at the critical product tie

This challenge formalizes Proposition 5.3 of Strong Malle Asymptotics Hold
with Power Savings for Concentrated Abelian-Kernel Extensions and Critical
Products. It covers the finite permutation-group theorem underlying the
mixed contribution in Theorem 1.6. -/

@[expose] public section
noncomputable section

namespace StrongMalleRegistry

/-- Cycles include the singleton orbit of every fixed point. -/
abbrev Cycles {X : Type*} (s : Equiv.Perm X) := Quotient (Equiv.Perm.SameCycle.setoid s)

noncomputable instance cyclesFintype {X : Type*} [Finite X] (s : Equiv.Perm X) :
    Fintype (Cycles s) := Fintype.ofFinite _

/-- Length of the cycle containing a representative. -/
def cycleLength {X : Type*} (s : Equiv.Perm X) (c : Cycles s) : ℕ :=
  Function.minimalPeriod s c.out

/-- The permutation index is the degree minus the number of cycles. -/
def permIndex {X : Type*} (s : Equiv.Perm X) : ℕ :=
  Nat.card X - Nat.card (Cycles s)

/-- Minimum index among nonidentity elements of a represented group. -/
def minIndexBy {G X : Type*} [One G] (ρ : G → Equiv.Perm X) : ℕ :=
  sInf {i | ∃ g : G, g ≠ 1 ∧ permIndex (ρ g) = i}

/-- Proposition 5.3. Regularity, the exact product index, the two divisibility
criteria, and the classification and existence of all critical mixed minimizers. -/
theorem critical_mixed_minimizers
    (H A X Y : Type*) [Group H] [CommGroup A] [Finite H] [Finite A]
    [Finite X] [Finite Y] [Nontrivial X] [Nontrivial Y]
    [MulAction H X] [FaithfulSMul H X] [MulAction.IsPretransitive H X]
    [MulAction A Y] [FaithfulSMul A Y] [MulAction.IsPretransitive A Y] :
    let ρ : H → Equiv.Perm X := MulAction.toPerm
    let σ : A → Equiv.Perm Y := MulAction.toPerm
    let π : H × A → Equiv.Perm (X × Y) := fun z => (ρ z.1).prodCongr (σ z.2)
    let m := Nat.card X
    let n := Nat.card Y
    let p := (Nat.card A).minFac
    let aH := minIndexBy ρ
    let aA := minIndexBy σ
    let aG := minIndexBy π
    ((∀ y z : Y, ∃! x : A, x • y = z) ∧ n = Nat.card A ∧
      aA = n - n / p ∧ ∀ x : A, x ≠ 1 → (permIndex (σ x) = aA ↔ orderOf x = p)) ∧
    (∀ (h : H) (x : A), let d := orderOf x
      let i := permIndex (π (h, x))
      i = m * n - (n / d) * ∑ c : Cycles (ρ h), Nat.gcd (cycleLength (ρ h) c) d ∧
      max (n * permIndex (ρ h)) (m * permIndex (σ x)) ≤ i ∧
      (i = n * permIndex (ρ h) ↔ ∀ c : Cycles (ρ h), d ∣ cycleLength (ρ h) c) ∧
      (i = m * permIndex (σ x) ↔ ∀ c : Cycles (ρ h), cycleLength (ρ h) c ∣ d)) ∧
    aG = min (n * aH) (m * aA) ∧
    (n * aH = m * aA ↔ p * aH = m * (p - 1)) ∧
    (n * aH = m * aA →
      p ∣ m ∧ m ∣ Nat.card H ∧ (∃ h : H, orderOf h = p) ∧
      (∀ h : H, orderOf h = p → (∀ y : X, h • y ≠ y) ∧ permIndex (ρ h) = aH) ∧
      (∀ (h : H) (x : A), h ≠ 1 → x ≠ 1 →
        (permIndex (π (h, x)) = aG ↔ orderOf h = p ∧ orderOf x = p)) ∧
      ∃ (h : H) (x : A), h ≠ 1 ∧ x ≠ 1 ∧ permIndex (π (h, x)) = aG) :=
  sorry

end StrongMalleRegistry
