/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import StrongMalle.Companion.RelativeTorsion
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Data.Set.Card

/-! # Base-field transfer for discriminant counts over an embedded number field -/

@[expose] public section
noncomputable section

namespace StrongMalle.Companion
open NumberField Prior Prior.FieldCounts

/-- Larger embedded number fields in the same fixed algebraic closure. -/
abbrev FieldsOver (k : EmbeddedField) := {E : EmbeddedField // k.carrier ≤ E.carrier}

namespace FieldsOver
variable {k : EmbeddedField}

@[instance_reducible] def inclusionAlgebra (E : FieldsOver k) : Algebra k.carrier E.val.carrier :=
  (IntermediateField.inclusion E.property).toRingHom.toAlgebra

def degree (E : FieldsOver k) : ℕ :=
  let _ := E.inclusionAlgebra
  Module.finrank k.carrier E.val.carrier

def normDifferent (E : FieldsOver k) : ℕ :=
  let _ := E.inclusionAlgebra
  relativeDifferentNorm k.carrier E.val.carrier

theorem absolute_degree (E : FieldsOver k) :
    Module.finrank ℚ E.val.carrier = Module.finrank ℚ k.carrier * degree E := by
  let _ := inclusionAlgebra E
  exact (Module.finrank_mul_finrank ℚ k.carrier E.val.carrier).symm

theorem discriminant_factor (E : FieldsOver k) :
    (discr E.val.carrier).natAbs = normDifferent E * (discr k.carrier).natAbs ^ degree E := by
  let _ := inclusionAlgebra E
  exact natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow k.carrier (𝓞 k.carrier)
    E.val.carrier (𝓞 E.val.carrier)

end FieldsOver

private theorem transfer_count {k : EmbeddedField} (s : Set (FieldsOver k))
    {d : ℕ} {P : EmbeddedField → Prop} {u : ℝ} (h : countLE d P u)
    (hmap : ∀ E ∈ s, Module.finrank ℚ E.val.carrier = d ∧ P E.val) :
    s.Finite ∧ (s.ncard : ℝ) ≤ u := by
  obtain ⟨hf,hc⟩ := h
  have hh : Set.MapsTo Subtype.val s {E : EmbeddedField | Module.finrank ℚ E.carrier = d ∧ P E} := hmap
  exact ⟨Set.Finite.of_injOn hh Subtype.val_injective.injOn hf,
    (Nat.cast_le.mpr (Set.ncard_le_ncard_of_injOn Subtype.val hh Subtype.val_injective.injOn hf)).trans hc⟩

private theorem base_abs_ge_one (k : EmbeddedField) : 1 ≤ (discr k.carrier).natAbs :=
  Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (discr_ne_zero k.carrier))

/-- Lemma 2.1(2), given UNREFEREED A1. The factor of the absolute base
discriminant is included before taking the nearly-linear power. -/
theorem relative_nearly_linear (hA1 : ClassGroupsAndFields) (k : EmbeddedField)
    (m g : ℕ) {X : ℝ} (hX : 1 ≤ X) :
    let s := {E : FieldsOver k | E.degree = m ∧ (E.normDifferent : ℝ) ≤ X}
    s.Finite ∧ (s.ncard : ℝ) ≤
      fiveTower (Module.finrank ℚ k.carrier * m) g *
        (|(discr k.carrier : ℝ)| ^ m * X) ^ (1 + exponent g) := by
  let B : ℝ := (discr k.carrier).natAbs
  have hB : 1 ≤ B := by dsimp [B]; exact_mod_cast base_abs_ge_one k
  have hBX : 1 ≤ B ^ m * X := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hB) hX
  have hn := (hA1.1 (Module.finrank ℚ k.carrier * m) g).discriminant (B ^ m * X) hBX
  have castB : B = |(discr k.carrier : ℝ)| := by simp [B]
  rw [← castB]
  apply transfer_count _ hn
  rintro E ⟨hm,hrel⟩
  refine ⟨by rw [E.absolute_degree, hm], ?_⟩
  have he := congrArg (Nat.cast : ℕ → ℝ) E.discriminant_factor
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs, hm] at he
  rw [he, ← castB, mul_comm]
  exact mul_le_mul_of_nonneg_left hrel (pow_nonneg (by linarith) _)

/-- Lemma 2.1(3), given UNREFEREED A1. Count overfields whose relative
discriminant has a specified absolute norm. -/
theorem relative_discriminant_multiplicity (hA1 : ClassGroupsAndFields) (k : EmbeddedField)
    (m g D : ℕ) (hD : 0 < D) :
    let s := {E : FieldsOver k | E.degree = m ∧ E.normDifferent = D}
    s.Finite ∧ (s.ncard : ℝ) ≤
      fiveTower (Module.finrank ℚ k.carrier * m) g * |(discr k.carrier : ℝ)| ^
        ((m : ℝ) / ((g : ℝ) + 1)) * (D : ℝ) ^ exponent g := by
  let B := (discr k.carrier).natAbs
  have hB : 0 < B := base_abs_ge_one k
  have hn := (hA1.1 (Module.finrank ℚ k.carrier * m) g).multiplicity
    (D * B ^ m) (mul_pos hD (pow_pos hB _))
  have hu : ((D * B ^ m : ℕ) : ℝ) ^ exponent g =
      (D : ℝ) ^ exponent g * |(discr k.carrier : ℝ)| ^ ((m : ℝ) / ((g : ℝ) + 1)) := by
    rw [Nat.cast_mul, Nat.cast_pow, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast_mul (by positivity : (0 : ℝ) ≤ B)]
    simp [B, exponent, div_eq_mul_inv]
  dsimp only
  rw [mul_assoc, mul_comm (|(discr k.carrier : ℝ)| ^ _), ← hu]
  apply transfer_count _ hn
  rintro E ⟨hm, hd⟩
  exact ⟨E.absolute_degree.trans (by rw [hm]), E.discriminant_factor.trans (by rw [hd, hm])⟩

/-- Lemma 2.1(4), in terms of the rational primes dividing the norm of the
relative different. The comparison includes every rational prime in the base
discriminant and uses UNREFEREED A1 as an explicit hypothesis. -/
theorem relative_unramified_outside (hA1 : ClassGroupsAndFields) (k : EmbeddedField)
    (m g M : ℕ) (hM : 0 < M) :
    let s := {E : FieldsOver k | E.degree = m ∧
      ∀ q : ℕ, q.Prime → q ∣ E.normDifferent → q ∣ M}
    s.Finite ∧ (s.ncard : ℝ) ≤ fiveTower (Module.finrank ℚ k.carrier * m) g *
      |(discr k.carrier : ℝ)| ^ exponent g * (M : ℝ) ^ exponent g := by
  let B := (discr k.carrier).natAbs
  have hB : 0 < B := base_abs_ge_one k
  have h := (hA1.1 (Module.finrank ℚ k.carrier * m) g).ramification (B*M) (mul_pos hB hM)
  have he : ((B*M : ℕ) : ℝ) ^ exponent g =
      |(discr k.carrier : ℝ)| ^ exponent g * (M : ℝ) ^ exponent g := by
    rw [Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]
    simp [B]
  dsimp only
  rw [mul_assoc, ← he]
  apply transfer_count _ h
  rintro E ⟨hm, ht⟩
  refine ⟨E.absolute_degree.trans (by rw [hm]), ?_⟩
  intro q hq hd
  have hd' : q ∣ (discr E.val.carrier).natAbs := Int.natCast_dvd.mp hd
  rw [E.discriminant_factor] at hd'
  rcases hq.dvd_mul.mp hd' with hr | hb
  · exact dvd_mul_of_dvd_right (ht q hq hr) B
  · exact dvd_mul_of_dvd_left (hq.dvd_of_dvd_pow hb) M

end StrongMalle.Companion
