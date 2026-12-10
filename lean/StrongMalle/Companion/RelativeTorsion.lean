/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import StrongMalle.Companion.Prior.ClassGroupsAndFields
public import Mathlib.NumberTheory.NumberField.Discriminant.Different

/-! # The class-group torsion estimate in a relative number-field tower -/

@[expose] public section
noncomputable section

namespace StrongMalle.Companion
open NumberField Prior Prior.FieldCounts

/-- Absolute norm of the relative different. This is the factor contributed by
the relative discriminant in the absolute tower formula. -/
def relativeDifferentNorm (k L : Type) [Field k] [NumberField k] [Field L] [NumberField L]
    [Algebra k L] : ℕ := Ideal.absNorm (differentIdeal (𝓞 k) (𝓞 L))

theorem absolute_discriminant_tower (k L : Type) [Field k] [NumberField k] [Field L]
    [NumberField L] [Algebra k L] :
    |(discr L : ℝ)| = (relativeDifferentNorm k L : ℝ) * |(discr k : ℝ)| ^ Module.finrank k L := by
  have h := congrArg (Nat.cast : ℕ → ℝ)
    (natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow k (𝓞 k) L (𝓞 L))
  simpa only [Nat.cast_natAbs, Int.cast_abs, Nat.cast_mul, Nat.cast_pow, relativeDifferentNorm] using h

/-- Lemma 2.1(5), given the UNREFEREED ClassGroupsAndFields statement.
The relative norm and the base-field discriminant carry the printed exponents. -/
theorem relative_class_group_torsion (hA1 : ClassGroupsAndFields)
    (k L : Type) [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L]
    (g ℓ : ℕ) (hℓ : 0 < ℓ) :
    (Nat.card {c : ClassGroup (𝓞 L) // c ^ ℓ = 1} : ℝ) ≤
      fiveTower ((Module.finrank ℚ L + 1) * ℓ) g *
        |(discr k : ℝ)| ^ ((Module.finrank k L : ℝ) / ((g : ℝ) + 1)) *
        (relativeDifferentNorm k L : ℝ) ^ exponent g := by
  have h := (hA1.1 (Module.finrank ℚ L) g).torsion ℓ hℓ trivial L rfl
  rw [absolute_discriminant_tower k L, Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast_mul (abs_nonneg _)] at h
  convert h using 1
  simp only [exponent, div_eq_mul_inv, one_mul]
  ring

/-- The epsilon form of the absolute Malle upper bound, given the UNREFEREED A1.
The tower constant is independent of the discriminant cutoff. -/
theorem absolute_malle_upper_eps (hA1 : ClassGroupsAndFields)
    (d a : ℕ) (ha : 0 < a) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℕ, ∀ X : ℝ, 1 ≤ X →
      countLE d (fun E => |(discr E.carrier : ℝ)| ≤ X ∧
        ∀ σ, embeddingIndex E σ = 0 ∨ a ≤ embeddingIndex E σ)
        (C * X ^ (1 / (a : ℝ) + ε)) := by
  obtain ⟨g, hg⟩ := exists_nat_gt (1 / ε)
  have hexp : exponent g ≤ ε := by
    have h₁ := (div_lt_iff₀ hε).mp hg
    apply (div_le_iff₀ (by positivity : 0 < (g : ℝ) + 1)).mpr
    nlinarith
  refine ⟨fiveTower d g, fun X hX => ?_⟩
  obtain ⟨hfin,hcard⟩ := (hA1.1 d g).malle a ha X hX
  exact ⟨hfin, hcard.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hX (add_le_add le_rfl hexp)) (Nat.cast_nonneg _))⟩

end StrongMalle.Companion
