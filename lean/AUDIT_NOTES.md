# Audit Notes (Paper v1.01)

## Frozen Manuscript Reference

All theorem numbers, labels, and line ranges in `CLAIM_MAP.tsv` refer to the frozen `v1.01`
LaTeX source of *Strong Malle Asymptotics Hold with Power Savings for Concentrated Abelian-Kernel
Extensions and Critical Products* (Dave Goel, December 8, 2026; Zenodo `10.5281/zenodo.24990619`,
Concept DOI `10.5281/zenodo.24990618`, Hexagon `2612.00875`):

| File | MD5 |
| --- | --- |
| `P092_strong_malle_v1.01_64b2a1e6.tex` | `64b2a1e63af89ef7c5c35a35611b93c3` |
| `P092_strong_malle_v1.01_da609e63.pdf` | `da609e63359fc8ab29978c45e5421552` |

## External Inputs & Scope Caveats

1. **Standalone Comparator target (`RegistryChallenge.lean` / `RegistrySolution.lean`):**
   `StrongMalleRegistry.critical_mixed_minimizers` (**Proposition 5.3** complete) is **100%
   unconditional** and depends strictly on Mathlib and Lean's three standard axioms
   (`propext`, `Classical.choice`, `Quot.sound`). It uses a 74-line pure term-mode standalone
   challenge with 3 Mathlib imports and 1 deliberate statement-side `sorry` placeholder.
2. **Unconditional companion library (`StrongMalle/`):**
   - `Product/*` + `Defs.lean`: full proof of Proposition 5.3.
   - `TraceZero/BlockIndex.lean`: Lemma 4.1 (`block_index_le`).
   - `TraceZero/{FiberCycles,Threshold}.lean`: Corollary 1.3 finite permutation concentration
     threshold `a(B) ≥ 2` (`StrongMalle.TraceZero.threshold`; number-field counting asymptotic in
     Corollary 1.3 is NOT formalized).
   - `Companion/{TatePairing,TwistedOrbits,Pairing,TwistedCharacter,CharacterDecomposition,StabilizerCharacter,Integrality}.lean`:
     Lemma 3.3 finite stabilizer-character algebra (`finite_stabilizer_character`,
     `weightedAverage_eq_card_trivialOrbits`, `weightedTrace_complex_irreducible_expansion`,
     `trivial_coefficient_eq_card_trivialOrbits`, `maximal_subgroup_in_classes`,
     `orbitEquivOfQuotient`; global Selmer twist identification and Artin Euler product
     construction are NOT formalized).
   - `Analytic/{ConvolutionDefs,DirichletMoments,Hyperbola,Vandermonde,Asymmetric}.lean`:
     Lemma B.1 exact hyperbola identity (`hyperbola_identity`), complete Lemma B.1(b)
     asymmetric power-saving Dirichlet hyperbola convolution (`asymmetric_convolution`), and
     Lemma B.2 Vandermonde coefficient decay (`vandermonde_coefficient_decay`). Lemma B.1(a)
     (critical equal-exponent regime) is NOT formalized.
3. **Conditional companion modules (`Companion/Prior/*`, `Companion/RelativeTorsion.lean`,
   `Companion/BaseCounts.lean` — NEVER imported by `StrongMalle.lean`, `RegistryChallenge.lean`,
   or `RegistrySolution.lean`):**
   Restate Alpöge's (2026, **UNREFEREED**, December 7, 2026 statement archive) three inputs
   `A1` (`ClassGroupsAndFields`), `A2` (`ArtinHolomorphy`), and `A3`
   (`ExtendedRiemannHypothesis`) as explicit named `Prop` hypotheses (restated rather than
   copied because the original archive carries no license), and deduce Lemma 2.1(2)–(4) relative
   base-field transfer (`relative_class_group_torsion`, `relative_nearly_linear`,
   `relative_discriminant_multiplicity`, `relative_unramified_outside` given `A1`) and
   `exists_zeroFree_zeta_continuation` (given `A3`).
4. **Partial paper scope:**
   All number-field counting and analytic number theory theorems (**Theorems 1.1, 1.5–1.8**,
   **Corollaries 1.2, 1.3 [field count], 1.4, 3.2, 3.6, 7.1**, **Theorem 2.2**, **Lemmas
   2.1(1),(5), 2.3, 3.1, 3.4, 4.2, 4.3, B.1(a)**, **Theorem 3.5**, **Propositions 4.4, 5.2,
   6.1**, and **Conjecture 8.1**) are NOT formalized in Lean and are recorded honestly in
   `CLAIM_MAP.tsv`.
5. **Kernel & Comparator hygiene:**
   - Zero `sorry`, `admit`, `native_decide`, custom Lean postulates, or bare `import Mathlib` in
     `StrongMalle/` or `RegistrySolution.lean`.
   - `RegistryChallenge.lean` contains strictly the 1 deliberate statement-side `sorry`
     placeholder (74 lines, pure term-mode, `0` `:= by`).
   - `AUDIT.md` is generated directly by `python3 scripts/audit.py --markdown > AUDIT.md`.
