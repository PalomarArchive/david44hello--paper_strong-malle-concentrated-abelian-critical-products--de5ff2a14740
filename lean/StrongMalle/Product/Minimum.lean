/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import StrongMalle.Defs

/-! # Attainment of the minimum permutation index -/

@[expose] public section
noncomputable section

namespace StrongMalle

variable {G X : Type*} [One G] (ρ : G → Equiv.Perm X)

/-- Each nonidentity element bounds the minimum index from above. -/
theorem minIndexBy_le_of_ne {g : G} (hg : g ≠ 1) :
    minIndexBy ρ ≤ permIndex (ρ g) :=
  Nat.sInf_le (s := {i | ∃ g : G, g ≠ 1 ∧ permIndex (ρ g) = i}) ⟨g, hg, rfl⟩

/-- Some nonidentity element attains the minimum whenever the domain is nontrivial. -/
theorem minIndexBy_exists_attains [Nontrivial G] :
    ∃ g : G, g ≠ 1 ∧ permIndex (ρ g) = minIndexBy ρ := by
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  exact Nat.sInf_mem (s := {i | ∃ g : G, g ≠ 1 ∧ permIndex (ρ g) = i})
    ⟨_, g, hg, rfl⟩

end StrongMalle
