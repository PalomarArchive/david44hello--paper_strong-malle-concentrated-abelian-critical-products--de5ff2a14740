/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import StrongMalle.Companion.StabilizerCharacter
public import StrongMalle.Companion.TatePairing

/-! # Finite stabilizer-character theorem for cyclotomically twisted coefficient cocycles -/

@[expose] public section
noncomputable section

namespace StrongMalle.TwistedOrbits

open MulAction

/-- Passing through a surjective group quotient acting in the same way preserves
the orbit set. This identifies the two orbit counts in Lemma 3.3. -/
def orbitEquivOfQuotient {G H X : Type*} [Group G] [Group H] [MulAction G X] [MulAction H X]
    (f : G →* H) (hf : Function.Surjective f) (hact : ∀ (g : G) (x : X), g • x = f g • x) :
    orbitRel.Quotient G X ≃ orbitRel.Quotient H X :=
  Quotient.congrRight fun x y => by
    simp only [orbitRel_apply, mem_orbit_iff]
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨f g, (hact g y).symm⟩
    · rintro ⟨h, rfl⟩
      obtain ⟨g,rfl⟩ := hf h
      exact ⟨g,hact g y⟩

/-- Lemma 3.3, finite algebra. A coefficient-valued 1-cocycle gives a class
function with a unique character expansion. Its trivial coefficient counts
stabilizer-trivial orbits. Inside any subgroup of coefficient classes the
maximal locus is a subgroup, and each of its classes has ordinary fixed-point trace.
The finite quotient and the two cyclotomic actions are the input data. -/
theorem finite_stabilizer_character
    {G M A X : Type*} [Group G] [Fintype G] [CommGroup M] [CommGroup A]
    [MulDistribMulAction G M] [MulDistribMulAction G A] [MulAction G X] [Fintype X]
    {e ambient : ℕ} [NeZero e] (χ : G →* (ZMod e)ˣ)
    (pair : M →* A →* rootsOfUnity e ℂ) (site : X → A)
    (dual : ∀ (g : G) (b : M) (a : A), pair (g • b) (g • a) =
      (pair b a) ^ (χ g : ZMod e).val)
    (twist : ∀ (g : G) (x : X), site (g • x) =
      (g • site x) ^ ((χ g)⁻¹ : (ZMod e)ˣ).val.val)
    (sites_le : Fintype.card X ≤ ambient) (quotient_le : Fintype.card G ≤ ambient * e)
    (α : coefficientCocycles G M) (S : Subgroup (CoefficientClass G M)) :
    let ev := siteEvaluation pair site
    let he := tate_pairing_equivariant χ pair site dual twist
    let w := evaluateCocycle ev he α
    (∀ g t, weightedTrace w (t*g*t⁻¹) = weightedTrace w g) ∧
    (∃! c : (G → ℂ) →₀ ℂ, IsComplexWeightedTraceExpansion w c ∧
      c (fun _ => 1) = (Nat.card {o : orbitRel.Quotient G X // TrivialOrbit w o} : ℂ) ∧
      (∀ ψ, IsIrreducibleCharacter ψ →
        ‖c ψ‖ ≤ (Fintype.card X : ℝ) * ‖ψ 1‖ ∧
        (Fintype.card X : ℝ) * ‖ψ 1‖ ≤ (ambient : ℝ)^2 * e)) ∧
    (∀ x y : X, orbitRel G X x y → (TrivialAt w x ↔ TrivialAt w y)) ∧
    (∃ T : Subgroup S, ∀ q : S,
      (q ∈ T ↔ (∑ g : G, classTrace (evaluateClass ev he q.val) g) / Fintype.card G =
        (Nat.card (orbitRel.Quotient G X) : ℂ)) ∧
      (q ∈ T → ∀ g : G, classTrace (evaluateClass ev he q.val) g = (Nat.card (fixedBy X g) : ℂ))) := by
  let ev := siteEvaluation pair site
  let he := tate_pairing_equivariant χ pair site dual twist
  let w := evaluateCocycle ev he α
  refine ⟨weightedTrace_conj w, ?_, fun _ _ h => trivialAt_iff_of_orbitRel w h,
    maximal_subgroup_in_classes ev he S⟩
  obtain ⟨c,hc,hu⟩ := weightedTrace_complex_irreducible_expansion w
  refine ⟨c, ⟨hc, trivial_coefficient_eq_card_trivialOrbits w hc, fun ψ hψ => ?_⟩,
    fun d hd => hu d hd.1⟩
  exact ⟨norm_expansion_coefficient_le w hc hψ, character_degree_bound_of_card_bounds sites_le quotient_le hψ⟩

end StrongMalle.TwistedOrbits
