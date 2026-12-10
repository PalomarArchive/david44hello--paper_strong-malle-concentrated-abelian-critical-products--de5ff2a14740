# What to Read — Proof Guide

This guide explains what `lean/` proves, how its Lean statements relate to the frozen `v1.01`
manuscript (*Strong Malle Asymptotics Hold with Power Savings for Concentrated Abelian-Kernel
Extensions and Critical Products*, Dave Goel, December 8, 2026, 36 pp.), and how the release is
verified.

## 1. Standalone Compared Theorem (`RegistryChallenge.lean` / `RegistrySolution.lean`)

The single declaration in `comparator.json` is **100% unconditional** and depends strictly on
Mathlib and Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **`StrongMalleRegistry.critical_mixed_minimizers`** (**Proposition 5.3 complete**, `prop:cauchy`,
  lines `920–935`, proved via `StrongMalle/Defs.lean` and
  `StrongMalle/Product/{Cycles,Index,Regular,Minimum,Critical,Mixed}.lean`):
  - Quantifies over any finite group `H` acting faithfully and transitively on a finite set `X`
    (`m = |X| ≥ 2`) and any finite abelian group `A` acting faithfully and transitively on a
    finite set `Y` (`n = |Y| ≥ 2`), with `p = (Nat.card A).minFac`.
  - Cycles `Cycles s` are defined as the quotient of `Equiv.Perm.SameCycle.setoid s`, explicitly
    including all singleton fixed-point cycles; `permIndex s := Nat.card X - Nat.card (Cycles s)`;
    `minIndexBy ρ` minimizes over all nonidentity elements.
  - **Part (1):** Proves the `A`-action is regular (`∀ y z, ∃! x, x • y = z`), `n = |A|`,
    `a(A) = n - n / p`, and the minimizers are precisely the elements of order `p`.
  - **Part (2):** For every `(h, x) ∈ H × A` with `d = orderOf x`, proves the exact index
    formula `permIndex (π (h, x)) = m * n - (n / d) * ∑ c : Cycles (ρ h), Nat.gcd (cycleLength (ρ h) c) d`,
    both lower bounds `max (n * permIndex (ρ h)) (m * permIndex (σ x)) ≤ permIndex (π (h, x))`,
    and both individual divisibility equality criteria (`∀ c, d ∣ cycleLength (ρ h) c` and
    `∀ c, cycleLength (ρ h) c ∣ d`).
  - **Part (3):** Proves `a(H × A) = min (n * a(H)) (m * a(A))`, criticality equivalence
    `n * a(H) = m * a(A) ↔ p * a(H) = m * (p - 1)`, and under the critical tie `n * a(H) = m * a(A)`:
    `p ∣ m`, `m ∣ |H|`, existence of an order-`p` element of `H`, freeness and index-minimality
    of every order-`p` element of `H`, exact classification of mixed minimizers
    (`permIndex (π (h, x)) = a(G) ↔ orderOf h = p ∧ orderOf x = p`), and existence of a mixed
    minimizer `(h, x)` with `h ≠ 1`, `x ≠ 1`.

## 2. Companion Library Modules (`StrongMalle/`)

All 28 modules under `StrongMalle/` (29 library modules including root `StrongMalle.lean`; 30
zero-sorry proof modules with `RegistrySolution.lean`) compile with zero `sorry` and strictly
Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Unconditional companion results (imported by root `StrongMalle.lean`):**
  - `TraceZero/BlockIndex.lean`: **Lemma 4.1** (`StrongMalle.block_index_le`) — block-action
    index comparison `k * permIndex t ≤ permIndex s` for any `k`-to-`1` semiconjugacy `π`.
  - `TraceZero/{FiberCycles,Threshold}.lean`: **Corollary 1.3** finite permutation threshold
    (`StrongMalle.TraceZero.threshold`) — exact sharp concentration threshold `a(B) ≥ 2` for
    trace-zero semidirect products acting faithfully on `Fin m × ZMod p`.
  - `Companion/{TatePairing,TwistedOrbits,Pairing,TwistedCharacter,CharacterDecomposition,StabilizerCharacter,Integrality}.lean`:
    **Lemma 3.3** finite stabilizer-character algebra (`StrongMalle.TwistedOrbits.finite_stabilizer_character`,
    `weightedAverage_eq_card_trivialOrbits`, `weightedTrace_complex_irreducible_expansion`,
    `trivial_coefficient_eq_card_trivialOrbits`, `maximal_subgroup_in_classes`,
    `orbitEquivOfQuotient`) — conjugation invariance, unique complex irreducible-character
    expansion, exact integrality of the trivial coefficient counting stabilizer-trivial orbits,
    and maximal-locus subgroup characterization.
  - `Analytic/{ConvolutionDefs,DirichletMoments,Hyperbola,Vandermonde,Asymmetric}.lean`:
    **Lemma B.1** exact hyperbola identity (`StrongMalle.Analytic.hyperbola_identity`), complete
    **Lemma B.1(b)** asymmetric power-saving Dirichlet hyperbola convolution
    (`StrongMalle.Analytic.asymmetric_convolution`, including the absolutely convergent shifted
    polynomial, degree bound, and uniform power-saving error constant), and **Lemma B.2**
    Vandermonde coefficient decay (`StrongMalle.Analytic.vandermonde_coefficient_decay`).

- **Conditional companion results (NEVER imported by `StrongMalle.lean`, `RegistryChallenge.lean`,
  or `RegistrySolution.lean`):**
  - `Companion/Prior/{ClassGroupsAndFields,ArtinHolomorphy,ExtendedRiemannHypothesis}.lean`:
    Explicit named `Prop` restatements of Alpöge's (2026, **UNREFEREED**) inputs `A1`, `A2`,
    and `A3`, plus `exists_zeroFree_zeta_continuation` (conditional on `A3`).
  - `Companion/{RelativeTorsion,BaseCounts}.lean`: **Lemma 2.1(2)–(4)** relative base-field
    transfer (`relative_class_group_torsion`, `relative_nearly_linear`,
    `relative_discriminant_multiplicity`, `relative_unramified_outside`) conditional on
    UNREFEREED `A1` (`ClassGroupsAndFields`).

## 3. Not Formalized

Recorded honestly in `CLAIM_MAP.tsv`:
- All number-field counting and analytic number theory theorems (**Theorems 1.1, 1.5–1.8**,
  **Corollaries 1.2, 1.3 [field count], 1.4, 3.2, 3.6, 7.1**, **Theorem 2.2**, **Lemmas
  2.1(1),(5), 2.3, 3.1, 3.4, 4.2, 4.3, B.1(a)**, **Theorem 3.5**, **Propositions 4.4, 5.2,
  6.1**, and **Conjecture 8.1**).

## 4. Verification and Kernel Checking

The release was verified cold on Lean `v4.35.0` (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) at
commit `2c113b6d017c70e6f0da5a1d86f089e30ff044b5` (tree `29277bac2b1584ba95cd4456f98a416b5dd5cd35`;
all 32 `.lean` files, comparator inputs, claim maps, scripts, and build manifests carry over
byte-identically to the final commit):

1. `bash scripts/check.sh` — **PASS** (`FROZEN_STATEMENTS_SHA256SUMS` 3/3 OK; source hygiene scan
   clean; `3,878` + `3,874` build jobs, `0` errors and `0` warnings across all `28` modules under
   `StrongMalle/`, root `StrongMalle.lean`, and `RegistrySolution.lean`; `20` distinct mapped
   declarations across `9` mapped rows, `22` unmapped; `AUDIT.md` matches; clean `git status`).
2. `lake env lean PrintAxioms.lean` & full-library axiom scan — **PASS**: the Comparator target
   and all `93/93` public theorems (`92` library + `1` `RegistrySolution`) depend strictly on
   `[propext, Classical.choice, Quot.sound]`.
3. `bash scripts/kernel_replay.sh` + standalone `nanoda 0.4.32` — **PASS (7/7 kernels)**:
   - `leanchecker` olean replay: `28` modules under `StrongMalle/` + `1` declaration-free root
     parent (`StrongMalle.lean`) = `29` inventoried (`354 s`, peak RSS `3.1 GB`).
   - `leanexport`: `282/282` safe names covered (`missing=0`), `64,856` declaration records
     (`507,795,617` bytes, SHA-256 `4d7218af61c2fa195282e1d34db66f7815f75fedd5e4e7f30df7b44c7c440952`).
   - Accepted by all 6 export checkers (`leanchecker --from-export`,
     `leanchecker-paranoid --from-export`, `lean4lean --import` `64,853` decls, bundled `nanoda`
     `67,074` decls, `con-leche --verified` `64,856` decls, `con-ron --verified` `64,856` decls)
     plus standalone `nanoda 0.4.32` (`67,074` declarations, `0` errors).
4. Sandboxed `lake comparator --config=comparator.json` — **PASS (4/4 runs)**: standard mode
   (`Lean default`), external `nanoda 0.4.32` mode, `--paranoid` mode (all 6 kernels: `Lean
   paranoid`, `lean4lean` `10,326` decls, `nanoda`, `con-leche --verified` `10,329` decls,
   `con-ron --verified` `10,329` decls, `Lean default`), plus a mutated-definition negative control
   (mutating `permIndex` subtraction `- → +`) rejected cleanly (`exit 1`).
