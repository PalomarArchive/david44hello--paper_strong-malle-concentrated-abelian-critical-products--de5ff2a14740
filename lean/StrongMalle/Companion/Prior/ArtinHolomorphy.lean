/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.Algebra.CharZero.Infinite
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.RingTheory.Ideal.Pointwise
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

/-! # UNREFEREED — Alpöge's Artin holomorphy statement (A2)

Mathematical source: December 7, 2026 statement archive, `ArtinHolomorphy.lean`,
lines 24–51 and 57–58. Frozen Strong Malle v1.01, lines 370–371.
The Frobenius convention is arithmetic. The residue equation and the restriction
of the representation specify the determinant even at ramified primes.
-/

@[expose] public section
noncomputable section

namespace StrongMalle.Companion.Prior

open NumberField IsDedekindDomain

namespace Artin

variable {K L V : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [AddCommGroup V] [Module ℂ V]

/-- The subspace fixed by the inertia group of the chosen prime upstairs. -/
def fixedSpace (ρ : Representation ℂ (L ≃ₐ[K] L) V) (Q : Ideal (𝓞 L)) : Submodule ℂ V :=
  let I := Q.inertia (L ≃ₐ[K] L)
  Representation.invariants (ρ.comp I.subtype)

/-- Data for a local Artin factor above `v`, including the action on its residue field. -/
structure LocalData (ρ : Representation ℂ (L ≃ₐ[K] L) V) (v : HeightOneSpectrum (𝓞 K)) where
  prime : Ideal (𝓞 L)
  isPrime : prime.IsPrime
  liesAbove : prime.comap (algebraMap (𝓞 K) (𝓞 L)) = v.asIdeal
  frobenius : L ≃ₐ[K] L
  residue (y : 𝓞 L) : Ideal.Quotient.mk prime (frobenius • y) =
    (Ideal.Quotient.mk prime y) ^ Nat.card (𝓞 K ⧸ v.asIdeal)
  preserves : ∀ y ∈ fixedSpace ρ prime, ρ frobenius y ∈ fixedSpace ρ prime

/-- Evaluate the inverse local factor's denominator at `t`. -/
def LocalData.denominator {ρ : Representation ℂ (L ≃ₐ[K] L) V}
    {v : HeightOneSpectrum (𝓞 K)} (D : LocalData ρ v) (t : ℂ) : ℂ :=
  let A : Module.End ℂ (fixedSpace ρ D.prime) := (ρ D.frobenius).restrict D.preserves
  LinearMap.det (1 - t • A)

/-- A family consists of local determinants if each component comes from a
prime above its index and a lift of residue Frobenius there. -/
def determinantFamily (ρ : Representation ℂ (L ≃ₐ[K] L) V)
    (P : HeightOneSpectrum (𝓞 K) → ℂ → ℂ) : Prop :=
  ∀ v, ∃ D : LocalData ρ v, D.denominator = P v

/-- The Artin Euler product for every possible choice of local determinants. -/
def entireEulerProduct (ρ : Representation ℂ (L ≃ₐ[K] L) V) : Prop :=
  (∀ v, Nonempty (LocalData ρ v)) ∧
    ∀ P, determinantFamily ρ P → ∃ continuation : ℂ → ℂ,
      Differentiable ℂ continuation ∧ ∀ s : ℂ, 1 < s.re →
        HasProd (fun v => (P v ((v.asIdeal.absNorm : ℂ) ^ (-s)))⁻¹) (continuation s)

end Artin

/-- UNREFEREED A2. Every nonzero, irreducible, nontrivial finite-dimensional
complex Galois representation has an entire Artin Euler product continuation. -/
def ArtinHolomorphy : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (L : Type) [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] (V : Type) [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [Nontrivial V] (ρ : Representation ℂ (L ≃ₐ[K] L) V),
    (∀ W : Submodule ℂ V, (∀ σ, W ≤ W.comap (ρ σ)) → W = ⊥ ∨ W = ⊤) →
    (∃ σ, ρ σ ≠ 1) → Artin.entireEulerProduct ρ

end StrongMalle.Companion.Prior
