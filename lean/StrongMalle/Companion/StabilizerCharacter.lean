/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import StrongMalle.Companion.CharacterDecomposition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Trivial-character multiplicity and coefficient bounds in finite Lemma 3.3 -/

@[expose] public section
noncomputable section

namespace StrongMalle.TwistedOrbits

open Representation
open scoped MonoidAlgebra

variable {G : Type*} [Group G]

private theorem trivialLine_irreducible : IsIrreducible (trivial ℂ G ℂ) := by
  let τ := trivial ℂ G ℂ
  exact (irreducible_iff_isSimpleModule_asModule τ).2 <| (isSimpleModule_iff ..).2 <|
    is_simple_module_of_finrank_eq_one (τ.asModuleEquiv.finrank_eq.trans (Module.finrank_self ℂ))

private theorem trivialLine_character : (trivial ℂ G ℂ).character = fun _ => 1 := by
  funext g
  simp [Representation.character, isTrivial_def]

variable [Fintype G] {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Any nonzero vector in an irreducible generates a quotient of the group
algebra, whose standard basis is indexed by the group. -/
theorem irreducible_degree_le_card (σ : Representation ℂ G V) [IsIrreducible σ] :
    Module.finrank ℂ V ≤ Fintype.card G := by
  have := IsSimpleModule.nontrivial ℂ[G] σ.asModule
  obtain ⟨v, hv⟩ := exists_ne (0 : σ.asModule)
  let f := (LinearMap.toSpanSingleton ℂ[G] σ.asModule v).restrictScalars ℂ
  have hf : Function.Surjective f := IsSimpleModule.toSpanSingleton_surjective ℂ[G] hv
  have := Module.Finite.of_basis (MonoidAlgebra.basis G ℂ)
  calc
    Module.finrank ℂ V = Module.finrank ℂ σ.asModule := σ.asModuleEquiv.finrank_eq.symm
    _ ≤ Module.finrank ℂ ℂ[G] := LinearMap.finrank_le_finrank_of_surjective hf
    _ = Fintype.card G := Module.finrank_eq_card_basis (MonoidAlgebra.basis G ℂ)

variable {X : Type*} [MulAction G X] [Fintype X] (w : actionCocycles G X)
    {c : (G → ℂ) →₀ ℂ}

/-- Testing the expansion against the trivial line gives exactly the average. -/
theorem trivial_coefficient_eq_weightedAverage (hc : IsComplexWeightedTraceExpansion w c) :
    c (fun _ => 1) = weightedAverage w := by
  have : IsIrreducible (trivial ℂ G ℂ) := trivialLine_irreducible
  simpa [trivialLine_character, weightedAverage, Nat.card_eq_fintype_card, div_eq_mul_inv,
    mul_comm] using complex_expansion_coefficient w hc (trivial ℂ G ℂ)

/-- Each orbit whose stabilizer character is trivial contributes one copy of the
trivial character to the monomial representation. -/
theorem trivial_coefficient_eq_card_trivialOrbits (hc : IsComplexWeightedTraceExpansion w c) :
    c (fun _ => 1) =
      (Nat.card {q : MulAction.orbitRel.Quotient G X // TrivialOrbit w q} : ℂ) :=
  (trivial_coefficient_eq_weightedAverage w hc).trans (weightedAverage_eq_card_trivialOrbits w)

/-- The sharp bound from the intertwiner space, evaluated on the coefficient
family itself. The norm of the character at the identity is its natural degree. -/
theorem norm_expansion_coefficient_le (hc : IsComplexWeightedTraceExpansion w c)
    {χ : G → ℂ} (hχ : IsIrreducibleCharacter χ) : ‖c χ‖ ≤ (Fintype.card X : ℝ) * ‖χ 1‖ := by
  obtain ⟨n, σ, hσ, rfl⟩ := hχ
  rw [complex_expansion_coefficient w hc σ, char_one, Complex.norm_natCast]
  exact norm_coefficient_le w σ

omit [MulAction G X] in
/-- If the ambient order bounds the site count, and its product with the exponent
bounds the acting group order, then the degree bound gives the paper's estimate. -/
theorem character_degree_bound_of_card_bounds {a e : ℕ}
    (hX : Fintype.card X ≤ a) (hG : Fintype.card G ≤ a * e)
    {χ : G → ℂ} (hχ : IsIrreducibleCharacter χ) :
    (Fintype.card X : ℝ) * ‖χ 1‖ ≤ (a : ℝ) ^ 2 * e := by
  obtain ⟨n, σ, hσ, rfl⟩ := hχ
  rw [char_one, Complex.norm_natCast]
  rw [pow_two, mul_assoc]
  exact_mod_cast Nat.mul_le_mul hX ((irreducible_degree_le_card σ).trans hG)

/-- The coefficient modulus is at most the square of the ambient order times
the exponent under the two cardinality bounds of the paper. -/
theorem norm_expansion_coefficient_le_ambient (hc : IsComplexWeightedTraceExpansion w c)
    {a e : ℕ} (hX : Fintype.card X ≤ a) (hG : Fintype.card G ≤ a * e)
    {χ : G → ℂ} (hχ : IsIrreducibleCharacter χ) : ‖c χ‖ ≤ (a : ℝ) ^ 2 * e :=
  (norm_expansion_coefficient_le w hc hχ).trans (character_degree_bound_of_card_bounds hX hG hχ)

/-- The finite character expansion, its sharp bound, and the stabilizer count
hold for the same unique coefficient family. -/
theorem weightedTrace_stabilizer_character :
    ∃! c : (G → ℂ) →₀ ℂ, IsComplexWeightedTraceExpansion w c ∧
      c (fun _ => 1) = weightedAverage w ∧
      c (fun _ => 1) = (Nat.card {q : MulAction.orbitRel.Quotient G X // TrivialOrbit w q} : ℂ) ∧
      ∀ χ : G → ℂ, IsIrreducibleCharacter χ → ‖c χ‖ ≤ (Fintype.card X : ℝ) * ‖χ 1‖ := by
  obtain ⟨c, hc, hu⟩ := weightedTrace_complex_irreducible_expansion w
  exact ⟨c, ⟨hc, trivial_coefficient_eq_weightedAverage w hc,
    trivial_coefficient_eq_card_trivialOrbits w hc, fun _ => norm_expansion_coefficient_le w hc⟩,
    fun d hd => hu d hd.1⟩

end StrongMalle.TwistedOrbits
