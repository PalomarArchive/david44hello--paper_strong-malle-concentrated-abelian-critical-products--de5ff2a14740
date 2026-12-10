/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import StrongMalle.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.NumberTheory.NumberField.ClassNumber

/-! # UNREFEREED — Alpöge's field counts and class-group torsion bounds (A1)

Mathematical source: December 7, 2026 statement archive,
`ClassGroupsAndFields.lean`, lines 14–39, 53–68, 90–96 and 104–138.
Frozen Strong Malle v1.01, lines 344–349 and 359–368. Fields are counted
as actual subfields of a fixed algebraic closure. The index is the degree
minus the number of cycles on embeddings, including the singleton cycles.
-/

@[expose] public section
noncomputable section

namespace StrongMalle.Companion.Prior

namespace FieldCounts

open NumberField

/-- An embedded number field, retaining its particular image in the closure. -/
structure EmbeddedField where
  carrier : IntermediateField ℚ (AlgebraicClosure ℚ)
  finite : FiniteDimensional ℚ carrier

instance (E : EmbeddedField) : NumberField E.carrier where
  to_finiteDimensional := E.finite

/-- Count all degree-`d` embedded fields satisfying a given predicate. -/
def countLE (d : ℕ) (condition : EmbeddedField → Prop) (upper : ℝ) : Prop :=
  let fields := {E : EmbeddedField | Module.finrank ℚ E.carrier = d ∧ condition E}
  fields.Finite ∧ (fields.ncard : ℝ) ≤ upper

/-- Postcomposition acts on the embeddings of the selected subfield. -/
def embeddingIndex (E : EmbeddedField) (τ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) : ℕ :=
  permIndex ((AlgEquiv.refl (R := ℚ) (A₁ := E.carrier)).arrowCongr τ)

/-- The common error exponent in all five estimates. -/
def exponent (g : ℕ) : ℝ := 1 / ((g : ℝ) + 1)

/-- The field constant, torsion constant and admissible torsion exponents are
parameters, so both tower regimes have exactly the same five estimates. -/
structure Estimates (d g C : ℕ) (torsionC : ℕ → ℕ) (eligible : ℕ → Prop) : Prop where
  ramification (m : ℕ) (hm : 0 < m) :
    countLE d (fun E => ∀ q : ℕ, q.Prime → (q : ℤ) ∣ discr E.carrier → q ∣ m)
      (C * (m : ℝ) ^ exponent g)
  multiplicity (D : ℕ) (hD : 0 < D) :
    countLE d (fun E => (discr E.carrier).natAbs = D) (C * (D : ℝ) ^ exponent g)
  discriminant (X : ℝ) (hX : 1 ≤ X) :
    countLE d (fun E => |(discr E.carrier : ℝ)| ≤ X) (C * X ^ (1 + exponent g))
  malle (a : ℕ) (ha : 0 < a) (X : ℝ) (hX : 1 ≤ X) :
    countLE d (fun E => |(discr E.carrier : ℝ)| ≤ X ∧
      ∀ τ, embeddingIndex E τ = 0 ∨ a ≤ embeddingIndex E τ)
      (C * X ^ (1 / (a : ℝ) + exponent g))
  torsion (ℓ : ℕ) (hℓ : 0 < ℓ) (hadm : eligible ℓ) (K : Type) [Field K] [NumberField K]
      (hdeg : Module.finrank ℚ K = d) :
    (Nat.card {u : ClassGroup (𝓞 K) // u ^ ℓ = 1} : ℝ) ≤
      torsionC ℓ * |(discr K : ℝ)| ^ exponent g

/-- Iterate binary exponentiation five times starting at the degree-dependent seed. -/
def fiveTower (d g : ℕ) : ℕ :=
  (fun n : ℕ => 2 ^ n)^[5] (2 ^ (7 * (d + 4) ^ 4) * (g + 1) ^ 6)

/-- The degree-uniform constant for degrees and torsion exponents at most `g`. -/
def sixTower (g : ℕ) : ℕ := (fun n : ℕ => 2 ^ n)^[6] ((g + 2) ^ 27)

end FieldCounts

open FieldCounts

/-- UNREFEREED A1. The five-tower regime is uniform in the sense that
`d` and `g` are independent. The six-tower constant works for `d ≤ g`,
with `ℓ ≤ g` required only for the torsion estimate. -/
def ClassGroupsAndFields : Prop :=
  (∀ d g, Estimates d g (fiveTower d g) (fun ℓ => fiveTower ((d + 1) * ℓ) g) (fun _ => True)) ∧
  ∀ g d, d ≤ g → Estimates d g (sixTower g) (fun _ => sixTower g) (fun ℓ => ℓ ≤ g)

end StrongMalle.Companion.Prior
