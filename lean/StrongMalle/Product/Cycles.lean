/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import StrongMalle.Defs
public import Mathlib.Data.Fintype.BigOperators

/-! # Orbits of a product of finite permutations -/

@[expose] public section
noncomputable section

namespace StrongMalle

variable {X Y : Type*}

/-- The cycle containing a given point. -/
abbrev cycleOf (s : Equiv.Perm X) (x : X) : Cycles s :=
  Quotient.mk (Equiv.Perm.SameCycle.setoid s) x

private theorem periodicPt_orderOf (s : Equiv.Perm X) (x : X) :
    Function.IsPeriodicPt s (orderOf s) x := by
  change (s ^ orderOf s) x = x
  rw [pow_orderOf_eq_one]
  rfl

theorem cycleLength_dvd_orderOf (s : Equiv.Perm X) (c : Cycles s) :
    cycleLength s c ∣ orderOf s :=
  (periodicPt_orderOf s c.out).minimalPeriod_dvd

variable [Finite X]

theorem cycleLength_pos (s : Equiv.Perm X) (c : Cycles s) :
    0 < cycleLength s c :=
  (periodicPt_orderOf s c.out).minimalPeriod_pos (orderOf_pos s)

@[simp] theorem cycleLength_cycleOf (s : Equiv.Perm X) (x : X) :
    cycleLength s (cycleOf s x) = Function.minimalPeriod s x := by
  let c := cycleOf s x
  have h : s.SameCycle x c.out := Quotient.exact (Quotient.out_eq c).symm
  obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
  change Function.minimalPeriod s c.out = _
  rw [← hn, Equiv.Perm.coe_pow]
  exact Function.minimalPeriod_apply_iterate
    ((Function.minimalPeriod_pos_iff_mem_periodicPts).mp
      ((periodicPt_orderOf s x).minimalPeriod_pos (orderOf_pos s))) n

/-- Iterating from the representative enumerates the actual points in the cycle. -/
def finEquivCycleFiber (s : Equiv.Perm X) (c : Cycles s) :
    Fin (cycleLength s c) ≃ {x : X // cycleOf s x = c} := by
  let f (i : Fin (cycleLength s c)) : {x : X // cycleOf s x = c} :=
    ⟨(s ^ (i : ℕ)) c.out, (Quotient.sound
      ((Equiv.Perm.SameCycle.refl s c.out).pow_left)).trans (Quotient.out_eq c)⟩
  apply Equiv.ofBijective f
  constructor
  · intro i j h
    exact Fin.ext ((Function.iterate_eq_iterate_iff_of_lt_minimalPeriod i.isLt j.isLt).mp
      (congrArg Subtype.val h))
  · intro ⟨x, hx⟩
    have h : s.SameCycle c.out x := Quotient.exact ((Quotient.out_eq c).trans hx.symm)
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    refine ⟨⟨n % cycleLength s c, Nat.mod_lt _ (cycleLength_pos s c)⟩, Subtype.ext ?_⟩
    exact (Function.iterate_mod_minimalPeriod_eq (f := (s : X → X)) (x := c.out)).trans hn

theorem card_cycleFiber (s : Equiv.Perm X) (c : Cycles s) :
    Nat.card {x : X // cycleOf s x = c} = cycleLength s c :=
  Nat.card_eq_of_equiv_fin (finEquivCycleFiber s c).symm

theorem card_sameCycle (s : Equiv.Perm X) (x : X) :
    Nat.card {y : X // s.SameCycle x y} = Function.minimalPeriod s x := by
  rw [← cycleLength_cycleOf, ← card_cycleFiber]
  apply Nat.card_congr
  exact Equiv.subtypeEquivRight fun _ =>
    ⟨fun h => Quotient.sound h.symm, fun h => (Equiv.Perm.sameCycle_comm).mp (Quotient.exact h)⟩

theorem sum_cycleLength (s : Equiv.Perm X) :
    ∑ c : Cycles s, cycleLength s c = Nat.card X := by
  simpa only [Nat.card_sigma, card_cycleFiber] using
    Nat.card_congr (Equiv.sigmaFiberEquiv (cycleOf s))

variable [Finite Y]

/-- The two factor cycles visited by a product cycle. -/
def prodCycleFactors (s : Equiv.Perm X) (t : Equiv.Perm Y) :
    Cycles (s.prodCongr t) → Cycles s × Cycles t :=
  Quotient.lift (fun p : X × Y => (cycleOf s p.1, cycleOf t p.2)) (by
    intro p q hpq
    obtain ⟨n, hn⟩ := (show Equiv.Perm.SameCycle (s.prodCongr t) p q from hpq).exists_nat_pow_eq
    change (Prod.map s t)^[n] p = q at hn
    rw [Prod.map_iterate] at hn
    subst q
    exact Prod.ext (Quotient.sound ((Equiv.Perm.SameCycle.refl s p.1).pow_right (n := n)))
      (Quotient.sound ((Equiv.Perm.SameCycle.refl t p.2).pow_right (n := n))))

theorem cycleLength_prodCongr (s : Equiv.Perm X) (t : Equiv.Perm Y)
    (c : Cycles (s.prodCongr t)) :
    cycleLength (s.prodCongr t) c =
      Nat.lcm (cycleLength s (prodCycleFactors s t c).1)
        (cycleLength t (prodCycleFactors s t c).2) := by
  induction c using Quotient.inductionOn with
  | _ p =>
    change cycleLength (s.prodCongr t) (cycleOf _ p) =
      Nat.lcm (cycleLength s (cycleOf s p.1)) (cycleLength t (cycleOf t p.2))
    simpa only [cycleLength_cycleOf, Equiv.prodCongr_apply] using
      (Function.minimalPeriod_prodMap (s : X → X) (t : Y → Y) p)

/-- A rectangle given by one cycle in each factor splits into exactly gcd-many cycles. -/
theorem card_prodCycleFactors_fiber (s : Equiv.Perm X) (t : Equiv.Perm Y)
    (c : Cycles s) (e : Cycles t) :
    Nat.card {k // prodCycleFactors s t k = (c, e)} = Nat.gcd (cycleLength s c) (cycleLength t e) := by
  classical
  let P := {k // prodCycleFactors s t k = (c, e)}
  let L := Nat.lcm (cycleLength s c) (cycleLength t e)
  let rect := {p : X × Y // cycleOf s p.1 = c ∧ cycleOf t p.2 = e}
  have split : (Σ k : P, {p // cycleOf (s.prodCongr t) p = k.val}) ≃ rect :=
    Equiv.sigmaSubtypeFiberEquivSubtype (cycleOf (s.prodCongr t)) fun p => by
      change (cycleOf s p.1 = c ∧ cycleOf t p.2 = e) ↔ (cycleOf s p.1, cycleOf t p.2) = (c, e)
      exact ⟨fun h => Prod.ext h.1 h.2, fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩
  have hrect : Nat.card rect = cycleLength s c * cycleLength t e := by
    rw [Nat.card_congr (show rect ≃ {x // cycleOf s x = c} × {y // cycleOf t y = e} from
      Equiv.subtypeProdEquivProd (p := fun x : X => cycleOf s x = c)
        (q := fun y : Y => cycleOf t y = e)), Nat.card_prod, card_cycleFiber, card_cycleFiber]
  have hlen (k : P) : cycleLength (s.prodCongr t) k.val = L := by
    rw [cycleLength_prodCongr, k.property]
  apply Nat.eq_of_mul_eq_mul_right (Nat.lcm_pos (cycleLength_pos s c) (cycleLength_pos t e))
  have h := Nat.card_congr split
  simpa only [Nat.card_sigma, card_cycleFiber, hlen, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Nat.cast_id, Nat.gcd_mul_lcm, hrect, Fintype.card_eq_nat_card, L, P] using h

/-- Product orbit count for an arbitrary pair of finite permutations. -/
theorem card_cycles_prodCongr (s : Equiv.Perm X) (t : Equiv.Perm Y) :
    Nat.card (Cycles (s.prodCongr t)) =
      ∑ c : Cycles s, ∑ e : Cycles t, Nat.gcd (cycleLength s c) (cycleLength t e) := by
  have h := Nat.card_congr (Equiv.sigmaFiberEquiv (prodCycleFactors s t))
  simpa only [Nat.card_sigma, Fintype.sum_prod_type, card_prodCycleFactors_fiber] using h.symm

/-- Uniform cycle length gives an exact natural-number quotient for the number of cycles. -/
theorem card_cycles_uniform (t : Equiv.Perm Y) {d : ℕ} (hd : 0 < d)
    (ht : ∀ y, Function.minimalPeriod t y = d) : Nat.card (Cycles t) = Nat.card Y / d := by
  have hlen (c : Cycles t) : cycleLength t c = d := ht c.out
  have h := sum_cycleLength t
  simp only [hlen, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id, Fintype.card_eq_nat_card] at h
  rw [← h, Nat.mul_div_cancel _ hd]

/-- The product orbit formula when all cycles in the second factor have length `d`. -/
theorem card_cycles_prodCongr_uniform (s : Equiv.Perm X) (t : Equiv.Perm Y) {d : ℕ}
    (hd : 0 < d) (ht : ∀ y, Function.minimalPeriod t y = d) :
    Nat.card (Cycles (s.prodCongr t)) =
      (Nat.card Y / d) * ∑ c : Cycles s, Nat.gcd (cycleLength s c) d := by
  have hlen (e : Cycles t) : cycleLength t e = d := ht e.out
  simp only [card_cycles_prodCongr, hlen, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_eq_nat_card, card_cycles_uniform t hd ht, Nat.cast_id, Finset.mul_sum]

end StrongMalle
