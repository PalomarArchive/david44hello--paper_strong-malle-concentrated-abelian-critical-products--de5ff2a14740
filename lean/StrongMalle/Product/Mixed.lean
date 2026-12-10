/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import StrongMalle.Product.Cycles
public import StrongMalle.Product.Index
public import StrongMalle.Product.Regular
public import StrongMalle.Product.Critical

/-! # Mixed minimal-index elements in a transitive product action -/

@[expose] public section
noncomputable section
namespace StrongMalle

private theorem uniform_index {X Y : Type*} [Finite X] [Finite Y] [Nonempty Y]
    (s : Equiv.Perm X) (t : Equiv.Perm Y) (d : ℕ) (hd : 0 < d)
    (ht : ∀ y, Function.minimalPeriod t y = d) :
    let i := permIndex (s.prodCongr t)
    i = Nat.card X * Nat.card Y - (Nat.card Y / d) *
        ∑ c : Cycles s, Nat.gcd (cycleLength s c) d ∧
      max (Nat.card Y * permIndex s) (Nat.card X * permIndex t) ≤ i ∧
      (i = Nat.card Y * permIndex s ↔ ∀ c, d ∣ cycleLength s c) ∧
      (i = Nat.card X * permIndex t ↔ ∀ c, cycleLength s c ∣ d) := by
  let k := Nat.card Y / d
  have hn : k*d = Nat.card Y := by
    have h := sum_cycleLength t
    have he (c : Cycles t) : cycleLength t c = d := ht c.out
    simpa only [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id, Fintype.card_eq_nat_card,
      card_cycles_uniform t hd ht, k] using h
  have hk : 0 < k := Nat.pos_of_ne_zero fun hz => by
    simp [hz] at hn
    exact (Nat.ne_of_gt (Finite.card_pos (α := Y))) hn.symm
  have hi : permIndex (s.prodCongr t) = Nat.card X * Nat.card Y -
      k * ∑ c : Cycles s, Nat.gcd (cycleLength s c) d := by
    rw [permIndex, Nat.card_prod, card_cycles_prodCongr_uniform s t hd ht]
  refine ⟨hi, ?_⟩
  rw [hi]
  have h := gcd_index_comparison (cycleLength s) (cycleLength_pos s) hd hk
  simpa only [sum_cycleLength, hn, Fintype.card_eq_nat_card, permIndex,
    card_cycles_uniform t hd ht, k] using h

private theorem tie_iff {n m p h : ℕ} (hn : 0 < n) (hp : 0 < p) (hpn : p ∣ n) :
    n * h = m * (n - n / p) ↔ p * h = m * (p - 1) := by
  let k := n / p
  have hkn : k*p = n := Nat.div_mul_cancel hpn
  have hk : 0 < k := Nat.div_pos (Nat.le_of_dvd hn hpn) hp
  have hs : n - n / p = k*(p-1) := by rw [Nat.mul_sub, Nat.mul_one, hkn]
  rw [hs, ← hkn, mul_assoc, mul_left_comm m k]
  exact Nat.mul_right_inj hk.ne'

private theorem product_minimum {H A X Y : Type*} [Group H] [Group A] [Nontrivial H]
    [Nontrivial A] (ρ : H → Equiv.Perm X) (σ : A → Equiv.Perm Y)
    (left : ∀ h, permIndex ((ρ h).prodCongr (σ 1)) = Nat.card Y * permIndex (ρ h))
    (right : ∀ a, permIndex ((ρ 1).prodCongr (σ a)) = Nat.card X * permIndex (σ a))
    (lower : ∀ h a, max (Nat.card Y * permIndex (ρ h)) (Nat.card X * permIndex (σ a))
        ≤ permIndex ((ρ h).prodCongr (σ a))) :
    minIndexBy (fun z : H × A => (ρ z.1).prodCongr (σ z.2)) =
      min (Nat.card Y * minIndexBy ρ) (Nat.card X * minIndexBy σ) := by
  let π := fun z : H × A => (ρ z.1).prodCongr (σ z.2)
  obtain ⟨h, hne, hh⟩ := minIndexBy_exists_attains ρ
  obtain ⟨a, ane, ha⟩ := minIndexBy_exists_attains σ
  obtain ⟨⟨h',a'⟩, hpair, hmin⟩ := minIndexBy_exists_attains π
  change minIndexBy π = _
  apply le_antisymm
  · apply le_min
    · have ht := minIndexBy_le_of_ne π (g := (h,1)) (fun he => hne (congrArg Prod.fst he))
      simpa [π, left, hh] using ht
    · have ht := minIndexBy_le_of_ne π (g := (1,a)) (fun he => ane (congrArg Prod.snd he))
      simpa [π, right, ha] using ht
  · rw [← hmin]
    by_cases hh' : h' = 1
    · have ha' : a' ≠ 1 := fun he => hpair (Prod.ext hh' he)
      exact (min_le_right ..).trans ((Nat.mul_le_mul_left _ (minIndexBy_le_of_ne σ ha')).trans
        ((le_max_right ..).trans (lower h' a')))
    · exact (min_le_left ..).trans ((Nat.mul_le_mul_left _ (minIndexBy_le_of_ne ρ hh')).trans
        ((le_max_left ..).trans (lower h' a')))

private theorem order_dvd_of_lengths {H X : Type*} [Group H] [Finite X]
    [MulAction H X] [FaithfulSMul H X] (h : H) (d : ℕ)
    (hl : ∀ c : Cycles (MulAction.toPerm h : Equiv.Perm X), cycleLength _ c ∣ d) :
    orderOf h ∣ d := by
  apply orderOf_dvd_of_pow_eq_one
  apply MulAction.toPerm_injective (β := X)
  change MulAction.toPermHom H X (h ^ d) = MulAction.toPermHom H X 1
  rw [map_pow, map_one]
  ext x
  apply Function.isPeriodicPt_iff_minimalPeriod_dvd.mpr
  simpa using hl (cycleOf (MulAction.toPerm h) x)

/-- Proposition 5.3. Regularity, the exact product index, the two divisibility
criteria, and the classification and existence of all critical mixed minimizers. -/
theorem critical_mixed_minimizers
    (H A X Y : Type*) [Group H] [CommGroup A] [Finite H] [Finite A]
    [Finite X] [Finite Y] [Nontrivial X] [Nontrivial Y]
    [MulAction H X] [FaithfulSMul H X] [MulAction.IsPretransitive H X]
    [MulAction A Y] [FaithfulSMul A Y] [MulAction.IsPretransitive A Y] :
    let ρ : H → Equiv.Perm X := MulAction.toPerm
    let σ : A → Equiv.Perm Y := MulAction.toPerm
    let π : H × A → Equiv.Perm (X × Y) := fun z => (ρ z.1).prodCongr (σ z.2)
    let m := Nat.card X
    let n := Nat.card Y
    let p := (Nat.card A).minFac
    let aH := minIndexBy ρ
    let aA := minIndexBy σ
    let aG := minIndexBy π
    ((∀ y z : Y, ∃! x : A, x • y = z) ∧ n = Nat.card A ∧
      aA = n - n / p ∧ ∀ x : A, x ≠ 1 → (permIndex (σ x) = aA ↔ orderOf x = p)) ∧
    (∀ (h : H) (x : A), let d := orderOf x
      let i := permIndex (π (h, x))
      i = m * n - (n / d) * ∑ c : Cycles (ρ h), Nat.gcd (cycleLength (ρ h) c) d ∧
      max (n * permIndex (ρ h)) (m * permIndex (σ x)) ≤ i ∧
      (i = n * permIndex (ρ h) ↔ ∀ c : Cycles (ρ h), d ∣ cycleLength (ρ h) c) ∧
      (i = m * permIndex (σ x) ↔ ∀ c : Cycles (ρ h), cycleLength (ρ h) c ∣ d)) ∧
    aG = min (n * aH) (m * aA) ∧
    (n * aH = m * aA ↔ p * aH = m * (p - 1)) ∧
    (n * aH = m * aA →
      p ∣ m ∧ m ∣ Nat.card H ∧ (∃ h : H, orderOf h = p) ∧
      (∀ h : H, orderOf h = p → (∀ y : X, h • y ≠ y) ∧ permIndex (ρ h) = aH) ∧
      (∀ (h : H) (x : A), h ≠ 1 → x ≠ 1 →
        (permIndex (π (h, x)) = aG ↔ orderOf h = p ∧ orderOf x = p)) ∧
      ∃ (h : H) (x : A), h ≠ 1 ∧ x ≠ 1 ∧ permIndex (π (h, x)) = aG) := by
  classical
  let ρ : H → Equiv.Perm X := MulAction.toPerm
  let σ : A → Equiv.Perm Y := MulAction.toPerm
  let π := fun z : H × A => (ρ z.1).prodCongr (σ z.2)
  let m := Nat.card X
  let n := Nat.card Y
  let p := (Nat.card A).minFac
  let aH := minIndexBy ρ
  let aA := minIndexBy σ
  let aG := minIndexBy π
  have hm : 0 < m := Finite.card_pos
  have hn : 0 < n := Finite.card_pos
  have hnA : n = Nat.card A := regular_card_eq A Y
  have hAn : 1 < Nat.card A := hnA ▸ (Finite.one_lt_card (α := Y))
  have hp : p.Prime := Nat.minFac_prime hAn.ne'
  have hpn : p ∣ n := hnA ▸ Nat.minFac_dvd _
  have : Nontrivial A := Finite.one_lt_card_iff_nontrivial.mp hAn
  have hsur : Function.Surjective (fun h : H => h • Classical.arbitrary X) :=
    fun y => MulAction.exists_smul_eq H _ y
  have : Nontrivial H := hsur.nontrivial
  have hreg (y z : Y) : ∃! x : A, x • y = z := (regularOrbitEquiv A Y y).bijective.existsUnique z
  have hamin : aA = n - n / p := by rw [hnA]; exact regular_minIndexBy A Y
  have hachar (x : A) (hx : x ≠ 1) : permIndex (σ x) = aA ↔ orderOf x = p :=
    regular_permIndex_eq_minIndexBy_iff A Y x hx
  have hi (h : H) (x : A) := uniform_index (ρ h) (σ x) (orderOf x) (orderOf_pos x)
    (regular_minimalPeriod A Y x)
  have hleft (h : H) : permIndex (π (h, 1)) = n * permIndex (ρ h) :=
    (hi h 1).2.2.1.mpr (fun c => by simp)
  have hright (x : A) : permIndex (π (1, x)) = m * permIndex (σ x) := by
    apply (hi 1 x).2.2.2.mpr
    intro c
    have hl : cycleLength (ρ 1) c = 1 := by
      change Function.minimalPeriod (fun z : X => (1 : H) • z) c.out = 1
      exact Function.minimalPeriod_eq_one_iff_isFixedPt.mpr (one_smul H c.out)
    rw [hl]
    exact one_dvd _
  have hmin : aG = min (n*aH) (m*aA) :=
    product_minimum ρ σ hleft hright (fun h x => (hi h x).2.1)
  have htie : n*aH = m*aA ↔ p*aH = m*(p-1) := by
    rw [hamin]
    exact tie_iff hn hp.pos hpn
  refine ⟨⟨hreg, hnA, hamin, hachar⟩, hi, hmin, htie, ?_⟩
  intro hcrit
  change n * aH = m * aA at hcrit
  obtain ⟨hpm, hmh, hex, hfree⟩ := cauchy_obstruction (H := H) (X := X) hp (htie.mp hcrit)
  have hcritH : aG = n*aH := by rw [hmin, hcrit, min_self]
  have hcritA : aG = m*aA := hcritH.trans hcrit
  have hmix (h : H) (x : A) (hh : h ≠ 1) (hx : x ≠ 1) :
      permIndex (π (h,x)) = aG ↔ orderOf h = p ∧ orderOf x = p := by
    constructor
    · intro heq
      have alow := (le_max_right ..).trans (hi h x).2.1
      change m * permIndex (σ x) ≤ permIndex (π (h,x)) at alow
      have haidx : permIndex (σ x) = aA := le_antisymm
        (Nat.le_of_mul_le_mul_left (alow.trans_eq (heq.trans hcritA)) hm) (minIndexBy_le_of_ne σ hx)
      have hor := (hachar x hx).mp haidx
      have hperiod := (hi h x).2.2.2.mp (show permIndex (π (h,x)) = m*permIndex (σ x) by
        rw [heq, hcritA, haidx])
      have hdvd := order_dvd_of_lengths (X := X) h (orderOf x) hperiod
      rw [hor] at hdvd
      exact ⟨(hp.eq_one_or_self_of_dvd _ hdvd).resolve_left (orderOf_eq_one_iff.not.mpr hh), hor⟩
    · rintro ⟨ho, xo⟩
      obtain ⟨hidx, _, hper⟩ := hfree h ho
      have hel := (hi h x).2.2.1.mpr (fun c => by
        change orderOf x ∣ Function.minimalPeriod (ρ h) c.out
        rw [xo, hper c.out])
      exact hel.trans ((congrArg (n * ·) hidx).trans hcritH.symm)
  obtain ⟨h, ho⟩ := hex
  obtain ⟨x, hx, xo⟩ := regular_exists_orderOf_minFac A Y
  have hh : h ≠ 1 := fun he => hp.ne_one (ho.symm.trans (orderOf_eq_one_iff.mpr he))
  exact ⟨hpm, hmh, ⟨h, ho⟩, (fun g hg => ⟨(hfree g hg).2.1, (hfree g hg).1⟩),
    hmix, h, x, hh, hx, (hmix h x hh hx).mpr ⟨ho, xo⟩⟩

end StrongMalle
