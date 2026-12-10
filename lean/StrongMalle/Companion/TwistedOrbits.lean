/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Weighted Burnside counting for a finite group action

The stabilizer character of an action cocycle contributes one to the weighted
average on its orbit exactly when it is trivial. This gives the finite
group-action statements of Lemma `lem:integrality`, parts 2–4.
-/

@[expose] public section
noncomputable section

namespace StrongMalle.TwistedOrbits

open MulAction

variable (G X : Type*) [Group G] [MulAction G X]

/-- Complex unit-valued cocycles on the action, with pointwise multiplication. -/
def actionCocycles : Subgroup (G → X → ℂˣ) where
  carrier := {w | ∀ g h x, w (g * h) x = w g (h • x) * w h x}
  one_mem' := by simp
  mul_mem' := by
    intro u v hu hv g h x
    change u (g * h) x * v (g * h) x =
      (u g (h • x) * v g (h • x)) * (u h x * v h x)
    rw [hu, hv]
    ac_rfl
  inv_mem' := by
    intro u hu g h x
    change (u (g * h) x)⁻¹ = (u g (h • x))⁻¹ * (u h x)⁻¹
    rw [hu g h x, mul_inv_rev, mul_comm]

/-- Membership requires exactly the multiplicative cocycle law. -/
theorem mem_actionCocycles_iff (u : G → X → ℂˣ) :
    u ∈ actionCocycles G X ↔ ∀ g h x, u (g * h) x = u g (h • x) * u h x := Iff.rfl

variable {G X} (w : actionCocycles G X)

/-- Restriction of a cocycle to the stabilizer of a point. -/
def stabilizerWeight (x : X) : stabilizer G x →* ℂˣ where
  toFun g := w.1 g x
  map_one' := by
    have h := w.2 1 1 x
    simpa using h.symm
  map_mul' g h := by
    change w.1 (↑g * ↑h) x = w.1 g x * w.1 h x
    rw [w.2, mem_stabilizer_iff.mp h.2]

/-- Every element fixing the point has unit weight there. -/
def TrivialAt (x : X) : Prop := ∀ g : G, g • x = x → w.1 g x = 1

theorem trivialAt_iff_stabilizerWeight_eq_one (x : X) :
    TrivialAt w x ↔ stabilizerWeight w x = 1 := by
  constructor
  · intro h
    exact MonoidHom.ext fun g => h g g.2
  · intro h g hg
    exact DFunLike.congr_fun h (⟨g, hg⟩ : stabilizer G x)

/-- Transport along the action preserves the weight of a stabilizing element. -/
theorem weight_conj_smul (t g : G) (x : X) (hg : g • x = x) :
    w.1 (t * g * t⁻¹) (t • x) = w.1 g x := by
  apply mul_right_cancel (b := w.1 t x)
  calc
    _ = w.1 ((t * g * t⁻¹) * t) x := (w.2 _ _ _).symm
    _ = w.1 (t * g) x := by simp [mul_assoc]
    _ = w.1 g x * w.1 t x := by rw [w.2, hg, mul_comm]

private theorem trivialAt_of_smul (t : G) (x : X) (h : TrivialAt w (t • x)) :
    TrivialAt w x := by
  intro g hg
  rw [← weight_conj_smul w t g x hg]
  exact h _ (by simp [mul_smul, hg])

theorem trivialAt_smul_iff (t : G) (x : X) : TrivialAt w (t • x) ↔ TrivialAt w x := by
  refine ⟨trivialAt_of_smul w t x, fun h => trivialAt_of_smul w t⁻¹ (t • x) ?_⟩
  simpa using h

theorem trivialAt_iff_of_orbitRel {x y : X} (h : orbitRel G X x y) :
    TrivialAt w x ↔ TrivialAt w y := by
  obtain ⟨t, rfl⟩ := h
  exact trivialAt_smul_iff w t y

/-- The stabilizer character is trivial on this orbit. -/
def TrivialOrbit : orbitRel.Quotient G X → Prop :=
  Quotient.lift (TrivialAt w) fun _ _ h => propext (trivialAt_iff_of_orbitRel w h)

@[simp] theorem trivialOrbit_mk (x : X) :
    TrivialOrbit w (Quotient.mk (orbitRel G X) x) ↔ TrivialAt w x := Iff.rfl

/-- The subgroup of cocycles taking value one at every fixed point. -/
def maximalCocycles : Subgroup (actionCocycles G X) where
  carrier := {u | ∀ x, TrivialAt u x}
  one_mem' := fun _ _ _ => rfl
  mul_mem' := by
    intro u v hu hv x g hg
    change u.1 g x * v.1 g x = 1
    rw [hu x g hg, hv x g hg, mul_one]
  inv_mem' := by
    intro u hu x g hg
    change (u.1 g x)⁻¹ = 1
    rw [hu x g hg, inv_one]

/-- The count of contributing orbits is bounded by the total number of orbits. -/
theorem card_trivialOrbits_le [Finite X] :
    Nat.card {q : orbitRel.Quotient G X // TrivialOrbit w q} ≤
      Nat.card (orbitRel.Quotient G X) := Finite.card_subtype_le _

section FiniteAction

open scoped Classical

variable [Fintype X]

/-- Weighted fixed-point trace at a group element. -/
def weightedTrace (g : G) : ℂ := by
  classical
  exact ∑ x : X, if g • x = x then (w.1 g x : ℂ) else 0

variable [Fintype G]

/-- Average of the weighted fixed-point trace over the group. -/
def weightedAverage : ℂ := (∑ g : G, weightedTrace w g) / Fintype.card G

/-- Sum down a fixed-point column, with the group element varying. -/
private def columnSum (x : X) : ℂ := by
  classical
  exact ∑ g : G, if g • x = x then (w.1 g x : ℂ) else 0

omit [Fintype X] in
private theorem columnSum_eq (x : X) :
    columnSum w x = (if TrivialAt w x then (Nat.card (stabilizer G x) : ℂ) else 0) := by
  classical
  let χ := stabilizerWeight w x
  have restrictSum : columnSum w x = ∑ s : stabilizer G x, (χ s : ℂ) := by
    unfold columnSum
    rw [← Finset.sum_filter]
    exact Finset.sum_subtype _ (by simp [mem_stabilizer_iff]) _
  rw [restrictSum]
  by_cases h : TrivialAt w x
  · have hχ := (trivialAt_iff_stabilizerWeight_eq_one w x).mp h
    simp [χ, hχ, h, Nat.card_eq_fintype_card]
  · rw [ite_eq_right h]
    by_contra hsum
    apply h
    intro g hg
    let a : stabilizer G x := ⟨g, hg⟩
    have shift : (χ a : ℂ) * (∑ s : stabilizer G x, (χ s : ℂ)) =
        ∑ s : stabilizer G x, (χ s : ℂ) := by
      rw [Finset.mul_sum]
      simpa only [map_mul, Units.val_mul] using
        (Group.mulLeft_bijective a).sum_comp (fun s => (χ s : ℂ))
    exact Units.ext ((mul_eq_right₀ hsum).mp shift)

private theorem orbit_columnSum (q : orbitRel.Quotient G X) :
    (∑ x : {x // Quotient.mk (orbitRel G X) x = q}, columnSum w x) =
      if TrivialOrbit w q then (Fintype.card G : ℂ) else 0 := by
  classical
  induction q using Quotient.inductionOn with
  | _ a =>
    let fiber := {x // Quotient.mk (orbitRel G X) x = Quotient.mk (orbitRel G X) a}
    have rel (x : fiber) : orbitRel G X (x : X) a := Quotient.exact x.2
    have cardFiber : Fintype.card fiber = Fintype.card (orbit G a) :=
      Fintype.card_congr (Equiv.subtypeEquivRight fun _ => Quotient.eq)
    change (∑ x : fiber, columnSum w x) =
      if TrivialAt w a then (Fintype.card G : ℂ) else 0
    by_cases ha : TrivialAt w a
    · rw [ite_eq_left ha]
      calc
        _ = ∑ _ : fiber, (Fintype.card (stabilizer G a) : ℂ) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [columnSum_eq, ite_eq_left ((trivialAt_iff_of_orbitRel w (rel x)).mpr ha),
            Nat.card_eq_fintype_card,
            Fintype.card_congr (stabilizerEquivStabilizerOfOrbitRel (rel x)).toEquiv]
        _ = (Fintype.card G : ℂ) := by
          simpa [cardFiber, nsmul_eq_mul] using
            congrArg (Nat.cast : ℕ → ℂ) (card_orbit_mul_card_stabilizer_eq_card_group G a)
    · rw [ite_eq_right ha]
      refine Finset.sum_eq_zero fun x _ => ?_
      exact (columnSum_eq w x).trans (ite_eq_right fun hx =>
        ha ((trivialAt_iff_of_orbitRel w (rel x)).mp hx))

/-- Weighted Burnside formula. Each orbit with trivial stabilizer character counts once. -/
theorem weightedAverage_eq_card_trivialOrbits :
    weightedAverage w = (Nat.card {q : orbitRel.Quotient G X // TrivialOrbit w q} : ℂ) := by
  classical
  let _ := Fintype.ofFinite (orbitRel.Quotient G X)
  apply (div_eq_iff (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := G)))).mpr
  calc
    (∑ g : G, weightedTrace w g) = ∑ x : X, columnSum w x := Finset.sum_comm
    _ = ∑ q : orbitRel.Quotient G X, ∑ x : {x // Quotient.mk (orbitRel G X) x = q},
        columnSum w x := (Fintype.sum_fiberwise _ _).symm
    _ = ∑ q : orbitRel.Quotient G X,
        (if TrivialOrbit w q then (1 : ℂ) else 0) * Fintype.card G := by
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [orbit_columnSum]
      split <;> simp
    _ = _ := by rw [← Finset.sum_mul, Finset.sum_boole, Nat.card_eq_fintype_card,
                       Fintype.card_subtype]

/-- A cocycle is maximal precisely when its average reaches the total orbit count. -/
theorem mem_maximalCocycles_iff :
    w ∈ maximalCocycles ↔ weightedAverage w = (Nat.card (orbitRel.Quotient G X) : ℂ) := by
  classical
  let _ := Fintype.ofFinite (orbitRel.Quotient G X)
  rw [weightedAverage_eq_card_trivialOrbits, Nat.cast_inj, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.card_univ,
    Finset.card_filter_eq_iff]
  constructor
  · intro h q _
    exact Quotient.inductionOn q fun x => h x
  · intro h x
    exact h (Quotient.mk _ x) (Finset.mem_univ _)

/-- For a maximal average, every trace equals the ordinary fixed-point count. -/
theorem weightedTrace_of_maximal
    (h : weightedAverage w = (Nat.card (orbitRel.Quotient G X) : ℂ)) (g : G) :
    weightedTrace w g = (Nat.card (fixedBy X g) : ℂ) := by
  classical
  have hw := (mem_maximalCocycles_iff w).mpr h
  calc
    weightedTrace w g = ∑ x : X, if g • x = x then (1 : ℂ) else 0 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : g • x = x <;> simp [hx, hw x g]
    _ = _ := by rw [Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]; rfl

end FiniteAction

end StrongMalle.TwistedOrbits
