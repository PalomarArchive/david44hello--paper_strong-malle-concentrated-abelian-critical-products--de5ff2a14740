/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import StrongMalle.TraceZero.FiberCycles
import StrongMalle.Product.Minimum

/-! # The sharp concentration threshold for trace-zero semidirect products

We realize the group as a subgroup of permutations of the actual points
`Fin m × ZMod p`. The kernel consists of the translations of coordinate sum zero.
-/

@[expose] public section
noncomputable section

namespace StrongMalle.TraceZero

variable (m p : ℕ)

/-- The additive group of vectors of trace zero. -/
def traceZero : AddSubgroup (Fin m → ZMod p) where
  carrier := {w | ∑ i, w i = 0}
  zero_mem' := by simp
  add_mem' := by
    intro v w hv hw
    change ∑ i, (v i + w i) = 0
    rw [Finset.sum_add_distrib, hv, hw, add_zero]
  neg_mem' := by
    intro v hv
    change ∑ i, -v i = 0
    rw [Finset.sum_neg_distrib, hv, neg_zero]

variable {m p}

/-- The trace-zero group acting faithfully by affine permutations of the blocks. -/
def affineGroup (B : Subgroup (Equiv.Perm (Fin m))) (p : ℕ) :
    Subgroup (Equiv.Perm (Fin m × ZMod p)) where
  carrier := {s | ∃ (b : B) (w : traceZero m p), affine b.val w.val = s}
  one_mem' := ⟨1, 0, affine_one_zero⟩
  mul_mem' := by
    rintro _ _ ⟨b,w,rfl⟩ ⟨c,v,rfl⟩
    refine ⟨b * c, ⟨fun i => v.val i + w.val (c.val i), ?_⟩, (affine_mul ..).symm⟩
    change ∑ i, (v.val i + w.val (c.val i)) = 0
    rw [Finset.sum_add_distrib, Equiv.sum_comp c.val w.val, w.property, v.property, add_zero]
  inv_mem' := by
    rintro _ ⟨b,w,rfl⟩
    refine ⟨b⁻¹, ⟨fun i => -w.val (b.val.symm i), ?_⟩, (affine_inv ..).symm⟩
    change ∑ i, -w.val (b.val.symm i) = 0
    rw [Finset.sum_neg_distrib, b.val.symm.sum_comp, w.property, neg_zero]

/-- The translation subgroup, obtained by acting trivially on block labels. -/
def translationKernel (m p : ℕ) : Subgroup (Equiv.Perm (Fin m × ZMod p)) :=
  affineGroup ⊥ p

theorem mem_translationKernel_iff {s : Equiv.Perm (Fin m × ZMod p)} :
    s ∈ translationKernel m p ↔ ∃ w : traceZero m p, affine 1 w.val = s := by
  constructor
  · rintro ⟨b,w,rfl⟩
    exact ⟨w, by rw [Subgroup.mem_bot.mp b.property]⟩
  · rintro ⟨w,rfl⟩
    exact ⟨1,w,rfl⟩

theorem affine_mem_translationKernel_iff (b : Equiv.Perm (Fin m)) (w : traceZero m p) :
    affine b w.val ∈ translationKernel m p ↔ b = 1 := by
  rw [mem_translationKernel_iff]
  constructor
  · rintro ⟨v,h⟩
    exact (affine_eq_iff.mp h).1.symm
  · rintro rfl
    exact ⟨w,rfl⟩

/-- Inside the affine group, the translations are precisely the kernel on block labels. -/
theorem mem_translationKernel_iff_fixes_blocks {B : Subgroup (Equiv.Perm (Fin m))}
    {s : Equiv.Perm (Fin m × ZMod p)} (hs : s ∈ affineGroup B p) :
    s ∈ translationKernel m p ↔ ∀ x, (s x).1 = x.1 := by
  obtain ⟨b,w,rfl⟩ := hs
  rw [affine_mem_translationKernel_iff]
  exact ⟨fun h x => by change b.val x.1 = x.1; rw [h]; rfl,
    fun h => Equiv.ext fun i => h (i,0)⟩

/-- Minimum index among the nonidentity elements of the translation kernel. -/
def kernelMinimum (m p : ℕ) : ℕ :=
  sInf (permIndex '' {s | s ∈ translationKernel m p ∧ s ≠ 1})

/-- Minimum index among the affine group elements outside the translation kernel. -/
def outsideMinimum (B : Subgroup (Equiv.Perm (Fin m))) (p : ℕ) : ℕ :=
  sInf (permIndex '' {s | s ∈ affineGroup B p ∧ s ∉ translationKernel m p})

private theorem two_le_support (w : traceZero m p) (hw : w.val ≠ 0) :
    2 ≤ (Finset.univ.filter fun i => w.val i ≠ 0).card := by
  classical
  by_contra! h
  have hs := Finset.card_le_one.mp (Nat.le_of_lt_succ h)
  obtain ⟨i,hi⟩ : ∃ i, w.val i ≠ 0 := by
    by_contra! hn
    exact hw (funext hn)
  apply hi
  calc
    w.val i = ∑ k, w.val k := (Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (by
      intro j _ hj
      by_contra hne
      exact hj (hs j (by simp [hne]) i (by simp [hi])))).symm
    _ = 0 := w.property

variable [Fact p.Prime]

/-- The vector with entries 1 and −1 on distinct blocks attains support two,
including in characteristic two. -/
private theorem exists_support_two (hm : 3 ≤ m) :
    ∃ w : traceZero m p, w.val ≠ 0 ∧ (Finset.univ.filter fun i => w.val i ≠ 0).card = 2 := by
  classical
  let i : Fin m := ⟨0, by omega⟩
  let j : Fin m := ⟨1, by omega⟩
  have hij : i ≠ j := fun h => Nat.zero_ne_one (congrArg Fin.val h)
  let v (k : Fin m) : ZMod p := (if k = i then 1 else 0) - (if k = j then 1 else 0)
  have hv : v ∈ traceZero m p := by
    change ∑ k, ((if k = i then (1 : ZMod p) else 0) - (if k = j then 1 else 0)) = 0
    simp [Finset.sum_sub_distrib]
  have hsupport : (Finset.univ.filter fun k => v k ≠ 0) = {i,j} := by
    ext k
    by_cases hki : k = i
    · subst k
      simp [v,hij]
    · by_cases hkj : k = j
      · subst k
        simp [v,hij.symm]
      · simp [v,hki,hkj]
  refine ⟨⟨v,hv⟩, ?_, ?_⟩
  · intro h
    have he := congrFun h i
    simp [v,hij] at he
  · change (Finset.univ.filter fun k => v k ≠ 0).card = 2
    simp [hsupport,hij]

theorem kernelMinimum_eq (hm : 3 ≤ m) : kernelMinimum m p = 2 * (p - 1) := by
  apply IsLeast.csInf_eq
  constructor
  · obtain ⟨w,hw,hs⟩ := exists_support_two (p := p) hm
    refine ⟨affine 1 w.val, ⟨mem_translationKernel_iff.mpr ⟨w,rfl⟩, ?_⟩, ?_⟩
    · intro h
      exact hw (affine_eq_iff.mp (h.trans affine_one_zero.symm)).2
    · rw [translation_index, hs]
  · rintro _ ⟨s,⟨hker,hne⟩,rfl⟩
    obtain ⟨w,rfl⟩ := mem_translationKernel_iff.mp hker
    have hw : w.val ≠ 0 := fun h => hne (h ▸ affine_one_zero)
    rw [translation_index]
    exact Nat.mul_le_mul_right _ (two_le_support w hw)

variable (B : Subgroup (Equiv.Perm (Fin m))) [MulAction.IsPretransitive B (Fin m)]

private theorem base_nontrivial (hm : 3 ≤ m) : Nontrivial B := by
  let i : Fin m := ⟨0, by omega⟩
  let j : Fin m := ⟨1, by omega⟩
  obtain ⟨b,h⟩ := MulAction.exists_smul_eq B i j
  apply nontrivial_of_ne b 1
  rintro rfl
  exact Nat.zero_ne_one (congrArg Fin.val ((one_smul B i).symm.trans h))

theorem outsideMinimum_eq (hm : 3 ≤ m) :
    outsideMinimum B p = p * minIndexBy (fun b : B => b.val) := by
  let _ := base_nontrivial B hm
  apply IsLeast.csInf_eq
  constructor
  · obtain ⟨b,hb,hmin⟩ := minIndexBy_exists_attains (fun b : B => b.val)
    refine ⟨affine b.val (0 : Fin m → ZMod p), ⟨⟨b,0,rfl⟩, ?_⟩, ?_⟩
    · exact fun hk => hb (Subtype.ext ((affine_mem_translationKernel_iff b.val 0).mp hk))
    · rw [affine_zero_index, hmin]
  · rintro _ ⟨s,⟨⟨b,w,rfl⟩,hout⟩,rfl⟩
    have hb : b ≠ 1 := fun h => hout ((affine_mem_translationKernel_iff b.val w).mpr
      (congrArg Subtype.val h))
    exact (Nat.mul_le_mul_left p (minIndexBy_le_of_ne (fun b : B => b.val) hb)).trans
      (affine_index_ge b.val w.val)

/-- Group-theoretic part of Corollary 1.3. The two actual minima determine
concentration exactly at base index two. -/
theorem threshold (hm : 3 ≤ m) :
    kernelMinimum m p = 2 * (p - 1) ∧
    outsideMinimum B p = p * minIndexBy (fun b : B => b.val) ∧
    (kernelMinimum m p < outsideMinimum B p ↔ 2 ≤ minIndexBy (fun b : B => b.val)) := by
  have hk := kernelMinimum_eq (p := p) hm
  have ho := outsideMinimum_eq (p := p) B hm
  refine ⟨hk, ho, ?_⟩
  rw [hk, ho]
  have hp := (Fact.out : p.Prime).two_le
  constructor
  · intro h
    by_contra! hsmall
    have hle := Nat.mul_le_mul_left p (show minIndexBy (fun b : B => b.val) ≤ 1 by omega)
    omega
  · intro h
    have hle := Nat.mul_le_mul_left p h
    omega

end StrongMalle.TraceZero
