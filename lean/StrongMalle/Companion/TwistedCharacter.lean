/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import StrongMalle.Companion.TwistedOrbits
public import Mathlib.RepresentationTheory.Character
public import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-! # Character interpretation of the twisted fixed-point trace in Lemma 3.3 -/

@[expose] public section
noncomputable section

namespace StrongMalle.TwistedOrbits

variable {G X : Type*} [Group G] [MulAction G X] (w : actionCocycles G X)

/-- Transport functions on the finite set along the action, multiplying each
coordinate by its cocycle weight. -/
def monomialRep : Representation ℂ G (X → ℂ) where
  toFun g :=
    { toFun := fun f x => (w.val g (g⁻¹ • x) : ℂ) * f (g⁻¹ • x)
      map_add' := by intro a b; funext x; exact mul_add ..
      map_smul' := by intro a b; funext x; change _ * (a * _) = a * (_ * _); ring }
  map_one' := by
    ext f x
    change (w.val 1 ((1 : G)⁻¹ • x) : ℂ) * f ((1 : G)⁻¹ • x) = f x
    have hw : w.val 1 x = 1 := (stabilizerWeight w x).map_one
    simp [hw]
  map_mul' g h := by
    ext f x
    change (w.val (g*h) ((g*h)⁻¹ • x) : ℂ) * f ((g*h)⁻¹ • x) =
      (w.val g (g⁻¹ • x) : ℂ) * ((w.val h (h⁻¹ • (g⁻¹ • x)) : ℂ) * f (h⁻¹ • (g⁻¹ • x)))
    rw [w.property g h _]
    simp only [mul_inv_rev, mul_smul, smul_inv_smul, Units.val_mul, mul_assoc]

variable [Fintype X]

/-- The character of the monomial representation is the weighted fixed-point sum. -/
theorem monomial_character (g : G) : (monomialRep w).character g = weightedTrace w g := by
  classical
  rw [Representation.character, LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ X),
    Matrix.trace, weightedTrace]
  apply Finset.sum_congr rfl
  intro x _
  change (w.val g (g⁻¹ • x) : ℂ) * (Pi.single x (1 : ℂ) : X → ℂ) (g⁻¹ • x) = _
  by_cases hx : g • x = x
  · have he : g⁻¹ • x = x := (inv_smul_eq_iff).mpr hx.symm
    simp [hx, he]
  · have he : g⁻¹ • x ≠ x := fun h => hx (by simpa using (congrArg (g • ·) h).symm)
    simp [hx, he]

theorem weightedTrace_conj (g t : G) : weightedTrace w (t*g*t⁻¹) = weightedTrace w g := by
  simpa only [← monomial_character] using (monomialRep w).char_conj g t

/-- The scalar product with any finite-dimensional complex character is the
dimension of a space of intertwiners. For an irreducible this is its multiplicity. -/
theorem coefficient_eq_dimension [Fintype G] {V : Type*} [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) :
    (Nat.card G : ℂ)⁻¹ * ∑ g : G, weightedTrace w g * ρ.character g⁻¹ =
      Module.finrank ℂ (Representation.IntertwiningMap ρ (monomialRep w)) := by
  have h : (Nat.card G : ℂ) ≠ 0 := by exact_mod_cast (Finite.card_pos (α := G)).ne'
  let _ := invertibleOfNonzero h
  simpa only [monomial_character] using ρ.card_inv_mul_sum_char_mul_char_eq_finrank (monomialRep w)

/-- A character coefficient is bounded in modulus by the degree of the test
representation times the number of sites of the weighted action. -/
theorem norm_coefficient_le [Fintype G] {V : Type*} [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) :
    ‖(Nat.card G : ℂ)⁻¹ * ∑ g : G, weightedTrace w g * ρ.character g⁻¹‖ ≤
      (Fintype.card X : ℝ) * Module.finrank ℂ V := by
  let forget : Representation.IntertwiningMap ρ (monomialRep w) →ₗ[ℂ] (V →ₗ[ℂ] X → ℂ) :=
    { toFun := fun f => f.toLinearMap
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have h := LinearMap.finrank_le_finrank_of_injective
    (f := forget) (Representation.IntertwiningMap.toLinearMap_injective ρ (monomialRep w))
  rw [Module.finrank_linearMap, Module.finrank_pi] at h
  rw [coefficient_eq_dimension, Complex.norm_natCast, mul_comm]
  exact_mod_cast h

end StrongMalle.TwistedOrbits
