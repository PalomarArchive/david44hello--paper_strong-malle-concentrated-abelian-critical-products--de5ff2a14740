/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import StrongMalle.Companion.TwistedCharacter
import Mathlib.RepresentationTheory.Maschke
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Irreducible expansion of the weighted trace in Lemma 3.3(1) -/

@[expose] public section
noncomputable section

namespace StrongMalle.TwistedOrbits

open Representation

variable {G : Type*} [Group G] {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]

/-- An irreducible character occurring on an invariant subspace of the given action. -/
def IsConstituentCharacter (τ : Representation ℂ G W) (χ : G → ℂ) : Prop :=
  ∃ S : Subrepresentation τ, IsIrreducible S.toRepresentation ∧ S.toRepresentation.character = χ

private lemma irreducible_of_equiv {ρ : Representation ℂ G V} {τ : Representation ℂ G W}
    (e : ρ.Equiv τ) [IsIrreducible ρ] : IsIrreducible τ := by
  let f := IntertwiningMap.equivLinearMapAsModule _ _ e.toIntertwiningMap
  let E := LinearEquiv.ofBijective f (show Function.Bijective f from e.toLinearEquiv.bijective)
  exact (irreducible_iff_isSimpleModule_asModule τ).2 (IsSimpleModule.congr E.symm)

/-- Character of a finite-dimensional complex irreducible. Coordinate spaces give
a single universe of witnesses, independent of the carrier of the original action. -/
def IsIrreducibleCharacter (χ : G → ℂ) : Prop :=
  ∃ (n : ℕ) (σ : Representation ℂ G (Fin n → ℂ)), IsIrreducible σ ∧ σ.character = χ

theorem isIrreducibleCharacter_character (ρ : Representation ℂ G V) [FiniteDimensional ℂ V]
    [IsIrreducible ρ] : IsIrreducibleCharacter ρ.character := by
  let e := (Module.finBasis ℂ V).equivFun
  let σ := e.conjRingEquiv.toMonoidHom.comp ρ
  let E : ρ.Equiv σ := .mk e fun g => by
    apply LinearMap.ext
    intro x
    change e (ρ g x) = e (ρ g (e.symm (e x)))
    rw [e.symm_apply_apply]
  exact ⟨_, σ, irreducible_of_equiv E, (char_iso E).symm⟩

private lemma constituent_of_embedding {ρ : Representation ℂ G V} {τ : Representation ℂ G W}
    (i : IntertwiningMap ρ τ) (hi : Function.Injective i) (hρ : IsIrreducible ρ) :
    IsConstituentCharacter τ ρ.character := by
  let e : ρ.Equiv i.range.toRepresentation :=
    .mk (LinearEquiv.ofInjective i.toLinearMap hi) fun g => by
      apply LinearMap.ext
      intro v
      exact Subtype.ext (IntertwiningMap.isIntertwining ρ τ i g v)
  exact ⟨i.range, irreducible_of_equiv e, (char_iso e).symm⟩

private lemma split_character (ρ : Representation ℂ G V) [FiniteDimensional ℂ V]
    (S T : Subrepresentation ρ) (h : IsCompl S T) (g : G) :
    ρ.character g = S.toRepresentation.character g + T.toRepresentation.character g := by
  have hc : IsCompl S.toSubmodule T.toSubmodule := ⟨
    disjoint_iff.mpr (congrArg Subrepresentation.toSubmodule h.inf_eq_bot),
    codisjoint_iff.mpr (congrArg Subrepresentation.toSubmodule h.sup_eq_top)⟩
  let e : (S.toRepresentation.prod T.toRepresentation).Equiv ρ :=
    .mk (S.toSubmodule.prodEquivOfIsCompl T.toSubmodule hc) fun a => by
      apply LinearMap.ext
      rintro ⟨v, t⟩
      exact (map_add (ρ a) (v : V) (t : V)).symm
  rw [← char_iso e]
  exact LinearMap.trace_prodMap' _ _

/-- Descend through Maschke complements, retaining the embedding into the original
representation so that each terminal summand gives an actual invariant subspace. -/
private lemma split_expansion [Fintype G] (τ : Representation ℂ G W)
    {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) [FiniteDimensional ℂ V]
    (i : IntertwiningMap ρ τ) (hi : Function.Injective i) :
    ∃ m : (G → ℂ) →₀ ℕ,
      (∀ χ ∈ m.support, IsConstituentCharacter τ χ) ∧
      ∀ g, ρ.character g = m.sum (fun χ n => (n : ℂ) * χ g) := by
  classical
  by_cases hV : Subsingleton V
  · refine ⟨0, by simp, fun g => ?_⟩
    simp [Representation.character, Subsingleton.elim (ρ g) 0]
  by_cases hρ : IsIrreducible ρ
  · refine ⟨Finsupp.single ρ.character 1, ?_, fun g => ?_⟩
    · simpa using constituent_of_embedding i hi hρ
    · simp
  have : Nontrivial V := not_subsingleton_iff_nontrivial.mp hV
  have : Nontrivial (Subrepresentation ρ) :=
    ⟨⊥, ⊤, fun h => bot_ne_top (α := Submodule ℂ V) (congrArg Subrepresentation.toSubmodule h)⟩
  obtain ⟨S, hS₀, hS₁⟩ : ∃ S : Subrepresentation ρ, S ≠ ⊥ ∧ S ≠ ⊤ := by
    by_contra! h
    exact hρ (.of_forall_eq_top h)
  have : NeZero (Nat.card G : ℂ) := ⟨by exact_mod_cast (Finite.card_pos (α := G)).ne'⟩
  obtain ⟨T, hc⟩ := exists_isCompl S
  have hT₁ : T ≠ ⊤ := fun h => hS₀ (by simpa [h] using hc.inf_eq_bot)
  let inclusion (P : Subrepresentation ρ) : IntertwiningMap P.toRepresentation ρ :=
    P.toSubmodule.subtype.intertwiningMap_of_isIntertwiningMap _ _ fun _ _ => rfl
  have dim_lt (P : Subrepresentation ρ) (hP : P ≠ ⊤) :
      Module.finrank ℂ P.toSubmodule < Module.finrank ℂ V :=
    Submodule.finrank_lt fun h => hP (Subrepresentation.toSubmodule_injective h)
  obtain ⟨a, ha, ea⟩ := split_expansion τ S.toRepresentation (i.comp (inclusion S))
    (hi.comp Subtype.val_injective)
  obtain ⟨b, hb, eb⟩ := split_expansion τ T.toRepresentation (i.comp (inclusion T))
    (hi.comp Subtype.val_injective)
  refine ⟨a + b, ?_, fun g => ?_⟩
  · intro χ hχ
    exact (Finset.mem_union.mp (Finsupp.support_add hχ)).elim (ha χ) (hb χ)
  · rw [split_character ρ S T hc, ea, eb, Finsupp.sum_add_index']
    · simp
    · intros
      simp [add_mul]
termination_by Module.finrank ℂ V
decreasing_by
  all_goals first | exact dim_lt S hS₁ | exact dim_lt T hT₁

variable {X : Type*} [MulAction G X] [Fintype X] (w : actionCocycles G X)

/-- Multiplicities are indexed by character functions. Thus isomorphic copies
have a single coefficient, and the support consists of actual constituents. -/
def IsWeightedTraceExpansion (m : (G → ℂ) →₀ ℕ) : Prop :=
  (∀ χ ∈ m.support, IsConstituentCharacter (monomialRep w) χ) ∧
  ∀ g, weightedTrace w g = m.sum (fun χ n => (n : ℂ) * χ g)

/-- An arbitrary complex expansion. Every nonzero coefficient is indexed by an
irreducible character, with no requirement that it occur in the monomial action. -/
def IsComplexWeightedTraceExpansion (c : (G → ℂ) →₀ ℂ) : Prop :=
  (∀ χ ∈ c.support, IsIrreducibleCharacter χ) ∧
  ∀ g, weightedTrace w g = c.sum (fun χ z => z * χ g)

theorem IsWeightedTraceExpansion.toComplex {m : (G → ℂ) →₀ ℕ} (hm : IsWeightedTraceExpansion w m) :
    IsComplexWeightedTraceExpansion w (m.mapRange (Nat.cast : ℕ → ℂ) Nat.cast_zero) := by
  constructor
  · intro χ hχ
    obtain ⟨S, hS, rfl⟩ := hm.1 χ (Finsupp.support_mapRange hχ)
    exact isIrreducibleCharacter_character S.toRepresentation
  · intro g
    simpa only [Finsupp.sum, Finsupp.support_mapRange_of_injective _ _ Nat.cast_injective,
      Finsupp.mapRange_apply] using hm.2 g

variable [Fintype G]

open scoped Classical in
private lemma irreducible_pairing (ρ : Representation ℂ G V) (σ : Representation ℂ G W)
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [IsIrreducible ρ] [IsIrreducible σ] :
    (Nat.card G : ℂ)⁻¹ * ∑ g : G, ρ.character g * σ.character g⁻¹ =
      if ρ.character = σ.character then 1 else 0 := by
  let _ := invertibleOfNonzero (show (Nat.card G : ℂ) ≠ 0 by
    exact_mod_cast (Finite.card_pos (α := G)).ne')
  by_cases h : ρ.character = σ.character
  · rw [ite_eq_left h, h]
    simpa [Nonempty.intro (Representation.Equiv.refl σ)] using char_orthonormal σ σ
  · have hn : ¬ Nonempty (σ.Equiv ρ) := fun ⟨e⟩ => h (char_iso e).symm
    simpa [h, hn] using char_orthonormal ρ σ

/-- In every complex expansion, testing against any irreducible extracts its entry,
whether or not that irreducible belongs to the support. -/
theorem complex_expansion_coefficient {c : (G → ℂ) →₀ ℂ} (hc : IsComplexWeightedTraceExpansion w c)
    (σ : Representation ℂ G V) [FiniteDimensional ℂ V] [IsIrreducible σ] :
    c σ.character = (Nat.card G : ℂ)⁻¹ * ∑ g : G, weightedTrace w g * σ.character g⁻¹ := by
  classical
  symm
  calc
    _ = ∑ χ ∈ c.support, c χ *
        ((Nat.card G : ℂ)⁻¹ * ∑ g : G, χ g * σ.character g⁻¹) := by
      simp_rw [hc.2, Finsupp.sum, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro χ _
      rw [← Finset.mul_sum, mul_left_comm]
    _ = ∑ χ ∈ c.support, if χ = σ.character then c χ else 0 := by
      apply Finset.sum_congr rfl
      intro χ hχ
      obtain ⟨n, ρ, hρ, rfl⟩ := hc.1 χ hχ
      rw [irreducible_pairing ρ σ]
      split <;> simp
    _ = _ := by
      by_cases h : σ.character ∈ c.support
      · simp [h]
      · simp_all [Finsupp.mem_support_iff]

theorem IsComplexWeightedTraceExpansion.unique {c d : (G → ℂ) →₀ ℂ}
    (hc : IsComplexWeightedTraceExpansion w c) (hd : IsComplexWeightedTraceExpansion w d) : c = d := by
  ext χ
  by_cases h : IsIrreducibleCharacter χ
  · obtain ⟨n, σ, hσ, rfl⟩ := h
    exact (complex_expansion_coefficient w hc σ).trans (complex_expansion_coefficient w hd σ).symm
  · have hc₀ : χ ∉ c.support := fun hχ => h (hc.1 χ hχ)
    have hd₀ : χ ∉ d.support := fun hχ => h (hd.1 χ hχ)
    simp_all [Finsupp.mem_support_iff]

/-- Orthogonality extracts the multiplicity of any irreducible test representation,
including zero when its character is absent from the finite support. -/
theorem expansion_multiplicity {m : (G → ℂ) →₀ ℕ} (hm : IsWeightedTraceExpansion w m)
    (σ : Representation ℂ G V) [FiniteDimensional ℂ V] [IsIrreducible σ] :
    (m σ.character : ℂ) =
      (Nat.card G : ℂ)⁻¹ * ∑ g : G, weightedTrace w g * σ.character g⁻¹ :=
  complex_expansion_coefficient w (hm.toComplex w) σ

/-- The same multiplicity is the complex dimension of the space of intertwiners
into the monomial representation. -/
theorem expansion_multiplicity_eq_finrank {m : (G → ℂ) →₀ ℕ} (hm : IsWeightedTraceExpansion w m)
    (σ : Representation ℂ G V) [FiniteDimensional ℂ V] [IsIrreducible σ] :
    m σ.character = Module.finrank ℂ (IntertwiningMap σ (monomialRep w)) := by
  exact_mod_cast (expansion_multiplicity w hm σ).trans (coefficient_eq_dimension w σ)

/-- The weighted trace in Lemma 3.3(1) has a unique finite expansion into
irreducible characters with natural multiplicities. -/
theorem weightedTrace_irreducible_expansion :
    ∃! m : (G → ℂ) →₀ ℕ, IsWeightedTraceExpansion w m := by
  classical
  let ρ := monomialRep w
  obtain ⟨m, hs, he⟩ := split_expansion ρ ρ (IntertwiningMap.id ρ) Function.injective_id
  have hm : IsWeightedTraceExpansion w m := ⟨hs, fun g => (monomial_character w g).symm.trans (he g)⟩
  refine ⟨m, hm, fun n hn => ?_⟩
  exact Finsupp.mapRange_injective _ _ Nat.cast_injective ((hn.toComplex w).unique w (hm.toComplex w))

/-- Even in a competing complex expansion, every function outside the actual
irreducible constituents of the monomial representation has coefficient zero. -/
theorem complex_expansion_eq_zero_of_not_constituent {c : (G → ℂ) →₀ ℂ}
    (hc : IsComplexWeightedTraceExpansion w c) {χ : G → ℂ}
    (hχ : ¬ IsConstituentCharacter (monomialRep w) χ) : c χ = 0 := by
  obtain ⟨m, hm, _⟩ := weightedTrace_irreducible_expansion w
  have h : χ ∉ m.support := fun hmem => hχ (hm.1 χ hmem)
  rw [hc.unique w (hm.toComplex w), Finsupp.mapRange_apply, Finsupp.notMem_support_iff.mp h,
    Nat.cast_zero]

/-- Lemma 3.3(1) with unrestricted complex coefficients. The unique expansion is
the natural multiplicity expansion after casting its coefficients to ℂ. -/
theorem weightedTrace_complex_irreducible_expansion :
    ∃! c : (G → ℂ) →₀ ℂ, IsComplexWeightedTraceExpansion w c := by
  obtain ⟨m, hm, _⟩ := weightedTrace_irreducible_expansion w
  exact ⟨_, hm.toComplex w, fun _ hc => hc.unique w (hm.toComplex w)⟩

end StrongMalle.TwistedOrbits
