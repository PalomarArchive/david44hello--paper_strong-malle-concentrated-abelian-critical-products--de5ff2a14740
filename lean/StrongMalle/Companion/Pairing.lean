/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import StrongMalle.Companion.TwistedCohomology
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree

/-! # Transport of coefficient-valued cocycles to the weighted permutation action

For the finite part of Lemma 3.3 the coefficient is evaluated at a minimal
element with the cyclotomic twist. Equivariance of this evaluation converts
the ordinary group cocycle law to the action cocycle law. At fixed points
the resulting weights are exactly the evaluations in the printed trace.
-/

@[expose] public section
noncomputable section

namespace StrongMalle.TwistedOrbits
open groupCohomology

variable {G M X : Type*} [Group G] [CommGroup M] [MulDistribMulAction G M] [MulAction G X]

/-- Multiplicative cocycles with coefficients in a fixed group module. -/
def coefficientCocycles (G M : Type*) [Group G] [CommGroup M] [MulDistribMulAction G M] :
    Subgroup (G → M) where
  carrier := {a | IsMulCocycle₁ a}
  one_mem' := by intro g h; simp
  mul_mem' := by
    intro a b ha hb g h
    change a (g*h) * b (g*h) = g • (a h * b h) * (a g * b g)
    rw [ha g h, hb g h, smul_mul']; ac_rfl
  inv_mem' := by
    intro a ha g h
    change (a (g*h))⁻¹ = g • (a h)⁻¹ * (a g)⁻¹
    rw [ha g h, smul_inv', mul_inv_rev, mul_comm]

/-- The subgroup of coboundaries is the range of the principal cocycle map. -/
def principalCocycle (G M : Type*) [Group G] [CommGroup M] [MulDistribMulAction G M] :
    M →* coefficientCocycles G M where
  toFun b := ⟨fun g => g • b / b, by
    intro g h
    simp [smul_smul, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]⟩
  map_one' := by apply Subtype.ext; funext g; simp
  map_mul' a b := by
    apply Subtype.ext; funext g
    change g • (a*b) / (a*b) = (g • a / a) * (g • b / b)
    rw [smul_mul', mul_div_mul_comm]

abbrev CoefficientClass (G M : Type*) [Group G] [CommGroup M] [MulDistribMulAction G M] :=
  coefficientCocycles G M ⧸ (principalCocycle G M).range

variable (e : M →* (X → ℂˣ)) (he : ∀ (g : G) (b : M) (x : X), e (g • b) (g • x) = e b x)

include e he

/-- Evaluate a coefficient cocycle at the transported point. -/
def evaluateCocycle : coefficientCocycles G M →* actionCocycles G X where
  toFun a := ⟨fun g x => e (a.val g) (g • x), by
    intro g h x
    change e (a.val (g*h)) ((g*h) • x) = e (a.val g) (g • (h • x)) * e (a.val h) (h • x)
    rw [a.property g h, map_mul, Pi.mul_apply, mul_smul, he, mul_comm]⟩
  map_one' := by apply Subtype.ext; funext g x; simp
  map_mul' a b := by
    apply Subtype.ext; funext g x
    exact congrFun (e.map_mul (a.val g) (b.val g)) (g • x)

/-- Coboundaries remain coboundaries after evaluation, giving the map on
first cohomology used by the maximal subgroup criterion. -/
def evaluateClass : CoefficientClass G M →* WeightClass G X :=
  QuotientGroup.map _ _ (evaluateCocycle e he) (by
    rintro a ⟨b, rfl⟩
    refine ⟨(e b)⁻¹, ?_⟩
    apply Subtype.ext; funext g x
    change (e b (g • x))⁻¹ / (e b x)⁻¹ = e (g • b / b) (g • x)
    rw [map_div, Pi.div_apply, he]
    simp [div_eq_mul_inv, mul_comm])

variable [Fintype X]

/-- On a representative the weighted trace sums its evaluations on exactly the
points fixed by the group element. -/
theorem classTrace_evaluate (a : coefficientCocycles G M) (g : G) [DecidableEq X] :
    classTrace (evaluateClass e he (QuotientGroup.mk' _ a)) g =
      ∑ x : X, if g • x = x then (e (a.val g) x : ℂ) else 0 := by
  classical
  change weightedTrace (evaluateCocycle e he a) g = _
  unfold weightedTrace
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : g • x = x
  · simp [hx, evaluateCocycle]
  · simp [hx]

/-- Within any subgroup of coefficient classes the maximal locus is a
subgroup, and its whole trace is the ordinary fixed-point count. -/
theorem maximal_subgroup_in_classes [Fintype G] (S : Subgroup (CoefficientClass G M)) :
    ∃ T : Subgroup S, ∀ q : S,
      (q ∈ T ↔ (∑ g : G, classTrace (evaluateClass e he q.val) g) / Fintype.card G =
        (Nat.card (MulAction.orbitRel.Quotient G X) : ℂ)) ∧
      (q ∈ T → ∀ g : G, classTrace (evaluateClass e he q.val) g =
        (Nat.card (MulAction.fixedBy X g) : ℂ)) := by
  refine ⟨maximalWeightClasses.comap ((evaluateClass e he).comp S.subtype), fun q => ?_⟩
  exact ⟨maximal_class_iff _, fun h _ => classTrace_of_maximal h _⟩

end StrongMalle.TwistedOrbits
