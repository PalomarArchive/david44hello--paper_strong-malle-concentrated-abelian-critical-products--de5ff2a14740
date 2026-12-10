/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import StrongMalle.Defs
public import Mathlib.Data.ZMod.Basic
import StrongMalle.Product.Cycles
import StrongMalle.TraceZero.BlockIndex
import Mathlib.Algebra.Field.ZMod

/-! # Indices in the affine action on blocks of prime size -/

@[expose] public section
noncomputable section

namespace StrongMalle.TraceZero

variable {m p : ℕ}

/-- The translation coordinate is indexed by the source block. -/
def affine (b : Equiv.Perm (Fin m)) (w : Fin m → ZMod p) : Equiv.Perm (Fin m × ZMod p) where
  toFun x := (b x.1, x.2 + w x.1)
  invFun x := (b.symm x.1, x.2 - w (b.symm x.1))
  left_inv := by intro x; simp
  right_inv := by intro x; simp

@[simp] theorem affine_apply (b : Equiv.Perm (Fin m)) (w : Fin m → ZMod p)
    (i : Fin m) (t : ZMod p) : affine b w (i, t) = (b i, t + w i) := rfl

@[simp] theorem affine_one_zero : affine (1 : Equiv.Perm (Fin m)) (0 : Fin m → ZMod p) = 1 := by
  ext x : 1
  rcases x with ⟨i,t⟩
  simp

theorem affine_eq_iff {b c : Equiv.Perm (Fin m)} {w v : Fin m → ZMod p} :
    affine b w = affine c v ↔ b = c ∧ w = v := by
  constructor
  · intro h
    have he (i : Fin m) := Equiv.congr_fun h (i, 0)
    exact ⟨Equiv.ext fun i => congrArg Prod.fst (he i),
      funext fun i => by simpa using congrArg Prod.snd (he i)⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem affine_mul (b c : Equiv.Perm (Fin m)) (w v : Fin m → ZMod p) :
    affine b w * affine c v = affine (b * c) (fun i => v i + w (c i)) := by
  ext ⟨i,t⟩ : 1
  simp [Equiv.Perm.mul_apply, add_assoc]

theorem affine_inv (b : Equiv.Perm (Fin m)) (w : Fin m → ZMod p) :
    (affine b w)⁻¹ = affine b⁻¹ (fun i => -w (b⁻¹ i)) := by
  ext ⟨i,t⟩ : 1
  exact Prod.ext rfl (sub_eq_add_neg ..)

variable [Fact p.Prime]

private theorem translate_pow (w : Fin m → ZMod p) (n : ℕ) (i : Fin m) (t : ZMod p) :
    (affine 1 w ^ n) (i, t) = (i, t + (n : ZMod p) * w i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, affine_apply]
    simp [add_mul, add_assoc]

/-- Cycle representatives in block i are all p coordinates for a zero translation
and just the coordinate zero for a nonzero translation. -/
private def fiberCycles (w : Fin m → ZMod p) :
    Cycles (affine 1 w) ≃ Σ i : Fin m, {t : ZMod p // w i ≠ 0 → t = 0} := by
  classical
  let label (x : Fin m × ZMod p) : Σ i : Fin m, {t : ZMod p // w i ≠ 0 → t = 0} :=
    ⟨x.1, if h : w x.1 = 0 then ⟨x.2, fun hn => (hn h).elim⟩ else ⟨0, fun _ => rfl⟩⟩
  refine
    { toFun := Quotient.lift label ?_
      invFun := fun x => Quotient.mk _ (x.1, x.2.val)
      left_inv := ?_
      right_inv := ?_ }
  · rintro ⟨i,t⟩ y h
    obtain ⟨n, hn⟩ := (show (affine 1 w).SameCycle _ _ from h).exists_nat_pow_eq
    rw [translate_pow] at hn
    subst y
    by_cases hi : w i = 0 <;> simp [label, hi]
  · intro q
    induction q using Quotient.inductionOn with
    | _ x =>
      rcases x with ⟨i,t⟩
      change Quotient.mk _ ((label (i,t)).1, (label (i,t)).2.val) = Quotient.mk _ (i,t)
      by_cases hi : w i = 0
      · simp [label, hi]
      · simp only [label, hi, dite_false]
        apply Quotient.sound
        use ((t / w i).val : ℤ)
        rw [zpow_natCast, translate_pow, ZMod.natCast_zmod_val, zero_add, div_mul_cancel₀ _ hi]
  · rintro ⟨i, ⟨t,ht⟩⟩
    change label (i,t) = _
    by_cases hi : w i = 0
    · simp [label, hi]
    · simp [label, hi, ht hi]

/-- Every moved block contributes p − 1 to the index of a pure translation. -/
theorem translation_index (w : Fin m → ZMod p) :
    permIndex (affine 1 w) = (Finset.univ.filter fun i => w i ≠ 0).card * (p - 1) := by
  classical
  have hc (i : Fin m) : Nat.card {t : ZMod p // w i ≠ 0 → t = 0} =
      if w i = 0 then p else 1 := by
    by_cases hi : w i = 0 <;>
      simp [Nat.card_eq_fintype_card, Fintype.card_subtype, hi, ZMod.card]
  have hp := (Fact.out : p.Prime).one_le
  have split (i : Fin m) : p = (if w i = 0 then p else 1) +
      (if w i ≠ 0 then p - 1 else 0) := by
    by_cases hi : w i = 0
    · simp [hi]
    · simp [hi]
      omega
  have total := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => split i)
  rw [Finset.sum_add_distrib, ← Finset.sum_filter] at total
  simp only [permIndex, Nat.card_congr (fiberCycles w), Nat.card_sigma, hc,
    Nat.card_prod, Nat.card_fin, Nat.card_zmod]
  apply Nat.sub_eq_of_eq_add
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_id, Nat.add_comm] using total

/-- Projecting onto block labels bounds the index of any affine lift. -/
theorem affine_index_ge (b : Equiv.Perm (Fin m)) (w : Fin m → ZMod p) :
    p * permIndex b ≤ permIndex (affine b w) := by
  apply block_index_le _ _ Prod.fst p (fun _ => rfl)
  intro i
  let e : {x : Fin m × ZMod p // x.1 = i} ≃ ZMod p :=
    { toFun := fun x => x.1.2
      invFun := fun t => ⟨(i,t), rfl⟩
      left_inv := fun ⟨⟨j,t⟩,h⟩ => by subst i; rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_zmod]

/-- With zero translation the lift is the direct product with the identity. -/
theorem affine_zero_index (b : Equiv.Perm (Fin m)) :
    permIndex (affine b (0 : Fin m → ZMod p)) = p * permIndex b := by
  have hprod : affine b (0 : Fin m → ZMod p) = b.prodCongr (1 : Equiv.Perm (ZMod p)) := by
    ext ⟨i,t⟩ : 1
    simp
  have hc := card_cycles_prodCongr_uniform b (1 : Equiv.Perm (ZMod p))
    (d := 1) (by decide) (fun t => by simp)
  rw [hprod, permIndex, hc, permIndex, Nat.card_prod, Nat.card_zmod, Nat.mul_sub]
  simp only [Nat.div_one, Nat.gcd_one_right, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Nat.cast_id, Nat.one_mul, Fintype.card_eq_nat_card, Nat.mul_comm]

end StrongMalle.TraceZero
