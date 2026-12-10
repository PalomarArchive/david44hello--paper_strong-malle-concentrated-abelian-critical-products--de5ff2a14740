/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Order.Floor.Semiring

/-! # Partial sums and the finite hyperbola sum in Lemma B.1 -/

@[expose] public section
noncomputable section

namespace StrongMalle.Analytic

/-- Positive indices up to a real cutoff. The value at index zero plays no role. -/
def partialSum (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n

/-- Sum over positive pairs (m,n) with mn ≤ x, grouped by their first index. -/
def hyperbolaSum (a b : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, a m * partialSum b (x / m)

/-- Supremum norm of the coefficients at degrees strictly below r. -/
def coeffSup (r : ℕ) (P : Polynomial ℝ) : ℝ := ‖fun i : Fin r => P.coeff i.val‖

end StrongMalle.Analytic
