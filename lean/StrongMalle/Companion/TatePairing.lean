/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import StrongMalle.Companion.Pairing
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.RootsOfUnity.Basic

/-! # Cancellation of the cyclotomic twist in the finite stabilizer pairing -/

@[expose] public section
noncomputable section

namespace StrongMalle.TwistedOrbits

variable {G M A X : Type*} [Group G] [CommGroup M] [CommGroup A]
  [MulDistribMulAction G M] [MulDistribMulAction G A] [MulAction G X] {n : ℕ} [NeZero n]

/-- Raising an n-th root of unity to a cyclotomic unit and then its inverse
recovers the original root, including for composite n. -/
theorem cancel_root_twist (z : rootsOfUnity n ℂ) (u : (ZMod n)ˣ) :
    ((z : ℂˣ) ^ (u : ZMod n).val) ^ (u⁻¹ : (ZMod n)ˣ).val.val = (z : ℂˣ) := by
  rw [← pow_mul]
  have hm : (u : ZMod n).val * (u⁻¹ : (ZMod n)ˣ).val.val ≡ 1 [MOD n] := by
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    simp
  simpa using pow_eq_pow_of_modEq hm ((mem_rootsOfUnity n _).mp z.property)

/-- Evaluation at a member of the minimal set with a twisted action. -/
def siteEvaluation (pair : M →* A →* rootsOfUnity n ℂ) (site : X → A) : M →* (X → ℂˣ) where
  toFun b x := (pair b (site x)).val
  map_one' := by ext x; simp
  map_mul' a b := by ext x; simp

/-- The dual action contributes the cyclotomic power and the action on minimal
elements contributes its inverse. These two powers cancel in the evaluation. -/
theorem tate_pairing_equivariant (χ : G →* (ZMod n)ˣ)
    (pair : M →* A →* rootsOfUnity n ℂ) (site : X → A)
    (hdual : ∀ (g : G) (b : M) (a : A),
      pair (g • b) (g • a) = (pair b a) ^ (χ g : ZMod n).val)
    (hsite : ∀ (g : G) (x : X),
      site (g • x) = (g • site x) ^ ((χ g)⁻¹ : (ZMod n)ˣ).val.val) (g : G) (b : M) (x : X) :
    siteEvaluation pair site (g • b) (g • x) = siteEvaluation pair site b x := by
  change (pair (g • b) (site (g • x))).val = (pair b (site x)).val
  rw [hsite, map_pow, hdual]
  exact cancel_root_twist (pair b (site x)) (χ g)

end StrongMalle.TwistedOrbits
