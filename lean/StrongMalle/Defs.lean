/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.Dynamics.PeriodicPts.Lemmas
public import Mathlib.GroupTheory.GroupAction.Quotient

/-! # Indices of finite permutation actions -/

@[expose] public section
noncomputable section

namespace StrongMalle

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

end StrongMalle
