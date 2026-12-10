/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.NumberTheory.NumberField.DedekindZeta

/-! # UNREFEREED — Alpöge's extended Riemann hypothesis (A3)

Mathematical source: December 7, 2026 statement archive,
`ExtendedRiemannHypothesis.lean`, lines 8–12. Frozen Strong Malle v1.01,
Table of prior theorems, lines 373–374. A3 is an explicit hypothesis below.
-/

@[expose] public section
noncomputable section

namespace StrongMalle.Companion.Prior

/-- The open half-plane strictly to the right of the vertical line through `r`. -/
def rightHalfPlane (r : ℝ) : Set ℂ := {s | r < s.re}

/-- UNREFEREED A3. The pole-removed Dedekind zeta series extends to an entire
function whose zeros in the positive half-plane have real part one half. -/
def ExtendedRiemannHypothesis : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], ∃ Z : ℂ → ℂ,
    Differentiable ℂ Z ∧
    Set.EqOn Z (fun s => (s - 1) * NumberField.dedekindZeta F s) (rightHalfPlane 1) ∧
    {s | Z s = 0} ∩ rightHalfPlane 0 ⊆ {s | s.re = 1 / 2}

/-- Conditional on A3, the Dedekind zeta series admits a continuation
holomorphic off 1 and zero-free to the right of the critical line off 1. -/
theorem exists_zeroFree_zeta_continuation (hA3 : ExtendedRiemannHypothesis)
    (F : Type) [Field F] [NumberField F] :
    ∃ f : ℂ → ℂ, Set.EqOn f (NumberField.dedekindZeta F) (rightHalfPlane 1) ∧
      (∀ s : ℂ, s ≠ 1 → DifferentiableAt ℂ f s) ∧
      ∀ s ∈ rightHalfPlane (1 / 2), s ≠ 1 → f s ≠ 0 := by
  obtain ⟨Z, hdiff, hagree, hzeros⟩ := hA3 F
  refine ⟨fun s => Z s / (s - 1), ?_, ?_, ?_⟩
  · intro s hs
    have hs1 : s ≠ 1 := by
      rintro rfl
      exact (lt_irrefl (1 : ℝ)) hs
    exact (div_eq_iff (sub_ne_zero.mpr hs1)).mpr ((hagree hs).trans (mul_comm _ _))
  · intro s hs
    exact (hdiff s).div (differentiableAt_id.sub_const 1) (sub_ne_zero.mpr hs)
  · intro s hs hs1
    apply div_ne_zero _ (sub_ne_zero.mpr hs1)
    intro hz
    change (1 / 2 : ℝ) < s.re at hs
    have hpos : s ∈ rightHalfPlane 0 := lt_trans (by norm_num : (0 : ℝ) < 1 / 2) hs
    exact hs.ne' (hzeros ⟨hz, hpos⟩)

end StrongMalle.Companion.Prior
