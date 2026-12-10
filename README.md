# Critical Mixed Minimal-Index Elements in Transitive Product Actions (Strong Malle, Proposition 5.3) — Lean 4 Formalization

**Author:** Dave Goel  
**Paper version:** v1.01 (December 8, 2026)  
**Paper:** *Strong Malle Asymptotics Hold with Power Savings for Concentrated Abelian-Kernel Extensions and Critical Products* (36 pp.)  
**Paper DOI:** https://doi.org/10.5281/zenodo.24990618 (v1.01: https://doi.org/10.5281/zenodo.24990619)  
**Hexagon:** https://hexagonmath.org/2612.00875

## Scope of the Lean 4 Formalization

This branch carries the pure Apache-2.0 Lean 4.35.0 formalization of **Proposition 5.3** (the exact product-action index formula and Cauchy mixed-orbit theorem for transitive product actions) together with a companion
proof library (`28` modules under `lean/StrongMalle/`, `29` library modules including root
`lean/StrongMalle.lean`, `30` zero-sorry proof modules with `lean/RegistrySolution.lean`):

- **Standalone Palomar Comparator target (`StrongMalleRegistry.critical_mixed_minimizers`, unconditional, Mathlib-only, 74-line pure term-mode challenge):**
  Formalizes **Proposition 5.3** in full: for any finite group `H` acting faithfully and transitively on a finite set `X` (`m = |X| ≥ 2`) and any finite abelian group `A` acting faithfully and transitively on a finite set `Y` (`n = |Y| ≥ 2`), with `p = minFac |A|`, proves:
  1. Regularity of the `A`-action, `n = |A|`, `a(A) = n - n / p`, and exact minimizer characterization `permIndex (σ x) = a(A) ↔ orderOf x = p`.
  2. For every `(h, x) ∈ H × A` with `d = orderOf x`, the exact index formula `permIndex (π (h, x)) = m n - (n / d) ∑_{c ∈ Cycles(ρ h)} gcd(len c, d)` (summing over all cycles including fixed points), both lower bounds `max (n · ind(h)) (m · ind(x)) ≤ ind(h, x)`, and both divisibility equality criteria (`∀ c, d ∣ len c` and `∀ c, len c ∣ d`).
  3. The product minimum `a(H × A) = min (n a(H)) (m a(A))`, criticality equivalence `n a(H) = m a(A) ↔ p a(H) = m (p - 1)`, and at the critical tie: `p ∣ m`, `m ∣ |H|`, existence and freeness of order-`p` elements of `H` (each minimizing `ind`), complete classification of mixed minimizers (`orderOf h = p ∧ orderOf x = p`), and existence of a mixed minimizer.

- **Unconditional companion modules (`lean/StrongMalle/`):**
  - `TraceZero/BlockIndex.lean`: **Lemma 4.1** (`StrongMalle.block_index_le` — block-action index comparison `k · ind(t) ≤ ind(s)`).
  - `TraceZero/{FiberCycles,Threshold}.lean`: **Corollary 1.3** finite permutation threshold (`StrongMalle.TraceZero.threshold` — sharp concentration threshold `a(B) ≥ 2` for trace-zero semidirect products on `Fin m × ZMod p`).
  - `Companion/{TatePairing,TwistedOrbits,Pairing,TwistedCharacter,CharacterDecomposition,StabilizerCharacter,Integrality}.lean`: **Lemma 3.3** finite algebra (`StrongMalle.TwistedOrbits.finite_stabilizer_character` — conjugation invariance, unique complex irreducible-character expansion, exact integrality of the trivial coefficient counting stabilizer-trivial orbits, and maximal-locus subgroup characterization).
  - `Analytic/{ConvolutionDefs,DirichletMoments,Hyperbola,Vandermonde,Asymmetric}.lean`: **Lemma B.1** exact hyperbola identity (`hyperbola_identity`), complete **Lemma B.1(b)** asymmetric power-saving Dirichlet hyperbola convolution (`asymmetric_convolution`), and **Lemma B.2** Vandermonde coefficient decay (`vandermonde_coefficient_decay`).

- **Conditional companion modules (`lean/StrongMalle/Companion/{Prior/*,RelativeTorsion,BaseCounts}.lean`, NEVER imported by `StrongMalle.lean`, `RegistryChallenge.lean`, or `RegistrySolution.lean`):**
  Restate Alpöge's (2026, **UNREFEREED**) three external inputs (`A1` `ClassGroupsAndFields`, `A2` `ArtinHolomorphy`, `A3` `ExtendedRiemannHypothesis`) as explicit named `Prop` hypotheses and deduce **Lemma 2.1(2)–(4)** relative base-field transfer (`relative_class_group_torsion`, `relative_nearly_linear`, `relative_discriminant_multiplicity`, `relative_unramified_outside` given `A1`) and `exists_zeroFree_zeta_continuation` (given `A3`).

All 28 modules under `lean/StrongMalle/`, root `lean/StrongMalle.lean`, and
`lean/RegistrySolution.lean` (30 zero-sorry proof modules total) build with zero `sorry`, zero custom Lean axioms, and zero `native_decide`, depending strictly on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). `lean/RegistryChallenge.lean` is statement-side Comparator scaffolding containing one deliberate `sorry` placeholder.

**Not formalized in Lean:** All number-field counting and analytic number theory theorems of the paper — **Theorems 1.1, 1.5, 1.6, 1.7, 1.8**, **Corollaries 1.2, 1.3 (field-counting asymptotic), 1.4, 3.2, 3.6, 7.1**, **Theorem 2.2**, **Lemmas 2.1(1),(5), 2.3, 3.1, 3.4, 4.2, 4.3, B.1(a)**, **Theorem 3.5**, **Propositions 4.4, 5.2, 6.1**, and **Conjecture 8.1** — are NOT formalized in Lean (the paper deduces field-counting asymptotics from these algebraic/analytic engines combined with external analytic number theory and unrefereed Alpöge 2026 inputs).

## What is in this repository

- `lean/` — Lean 4.35.0 library (`StrongMalle/`), standalone Palomar challenge and solution (`RegistryChallenge.lean`, `RegistrySolution.lean`), `comparator.json`, `formalization.yaml`, `PrintAxioms.lean`, claim maps (`CLAIM_MAP.tsv`, `PROOF_STEPS.tsv`), audit files (`AUDIT.md`, `AUDIT_NOTES.md`), proof guide (`WHAT_TO_READ.md`), and verification scripts (`scripts/`).
- `.github/workflows/palomar-preflight.yml` — Palomar mechanical preflight workflow.
- `LICENSE`, `NOTICE` — Apache License, Version 2.0.

## License

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0. See `LICENSE` and `NOTICE`.
