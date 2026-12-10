/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import StrongMalle.Companion.TwistedOrbits
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # Descent of weighted traces and the maximal subgroup to cocycle classes -/

@[expose] public section
noncomputable section

namespace StrongMalle.TwistedOrbits

variable {G X : Type*} [Group G] [MulAction G X]

/-- The coboundary of a coordinatewise change of basis. -/
def coboundary (G X : Type*) [Group G] [MulAction G X] :
    (X → ℂˣ) →* actionCocycles G X where
  toFun b := ⟨fun g x => b (g • x) / b x, by
    intro g h x
    simp [mul_smul, div_eq_mul_inv, mul_assoc]⟩
  map_one' := by apply Subtype.ext; funext g x; simp
  map_mul' b c := by apply Subtype.ext; funext g x; exact mul_div_mul_comm ..

/-- First cohomology of the permutation action with complex unit-valued coefficients. -/
abbrev WeightClass (G X : Type*) [Group G] [MulAction G X] :=
  actionCocycles G X ⧸ (coboundary G X).range

private theorem equal_on_stabilizers {u v : actionCocycles G X}
    (h : QuotientGroup.leftRel (coboundary G X).range u v)
    (g : G) (x : X) (hx : g • x = x) : u.val g x = v.val g x := by
  rw [QuotientGroup.leftRel_apply] at h
  obtain ⟨b, hb⟩ := h
  have he := congrArg (fun w : actionCocycles G X => w.val g x) hb
  change b (g • x) / b x = (u.val g x)⁻¹ * v.val g x at he
  rw [hx, div_self'] at he
  exact (inv_mul_eq_one.mp he.symm)

variable [Fintype X]

/-- The trace depends only on the class modulo coboundaries. -/
def classTrace (q : WeightClass G X) (g : G) : ℂ :=
  Quotient.liftOn' q (fun w => weightedTrace w g) fun u v huv => by
    classical
    unfold weightedTrace
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : g • x = x
    · rw [ite_eq_left hx, ite_eq_left hx, equal_on_stabilizers huv g x hx]
    · simp [hx]

/-- The image of the subgroup of stabilizer-trivial cocycles in first cohomology. -/
def maximalWeightClasses : Subgroup (WeightClass G X) :=
  (maximalCocycles (G := G) (X := X)).map (QuotientGroup.mk' _)

variable [Fintype G]

/-- A class lies in the maximal subgroup exactly when its average trace counts every orbit. -/
theorem maximal_class_iff (q : WeightClass G X) :
    q ∈ maximalWeightClasses ↔ (∑ g : G, classTrace q g) / Fintype.card G =
      (Nat.card (MulAction.orbitRel.Quotient G X) : ℂ) := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact (mem_maximalCocycles_iff w).mp hw
  · refine QuotientGroup.induction_on q ?_
    intro w h
    exact ⟨w, (mem_maximalCocycles_iff w).mpr h, rfl⟩

/-- Every element of the maximal subgroup has untwisted trace pointwise. -/
theorem classTrace_of_maximal {q : WeightClass G X} (hq : q ∈ maximalWeightClasses) (g : G) :
    classTrace q g = (Nat.card (MulAction.fixedBy X g) : ℂ) := by
  obtain ⟨w, hw, rfl⟩ := hq
  exact weightedTrace_of_maximal w ((mem_maximalCocycles_iff w).mp hw) g

end StrongMalle.TwistedOrbits
