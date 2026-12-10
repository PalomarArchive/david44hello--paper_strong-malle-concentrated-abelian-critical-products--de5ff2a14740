# Lean 4 Formalization (`StrongMalle`)

Lean 4.35.0 (`Mathlib v4.35.0`) formalization for *"Strong Malle Asymptotics Hold with Power Savings for Concentrated Abelian-Kernel Extensions and Critical Products"* (Dave Goel, v1.01, 36 pp.; Zenodo Concept DOI `10.5281/zenodo.24990618`, Hexagon `2612.00875`).

## Scope

- **Standalone unconditional Palomar Comparator target** (`RegistryChallenge.lean` / `RegistrySolution.lean` / `comparator.json`, 74-line pure term-mode Mathlib-only challenge, zero custom postulates):
  - `StrongMalleRegistry.critical_mixed_minimizers` — **Proposition 5.3** complete (regularity of transitive faithful abelian action, exact `gcd` product-action index formula, both divisibility equality criteria, product minimum, criticality equivalence `p a(H) = m(p - 1)`, prime-order freeness, and classification + existence of mixed minimal-index elements at the critical tie).
- **Companion proof library (`28` modules under `StrongMalle/`, `29` library modules including root `StrongMalle.lean`, `30` zero-sorry proof modules with `RegistrySolution.lean`, strictly `[propext, Classical.choice, Quot.sound]`):**
  - **Unconditional:** Proposition 5.3 (`Product/*`), Lemma 4.1 (`TraceZero/BlockIndex.lean`), Corollary 1.3 finite permutation threshold `a(B) ≥ 2` (`TraceZero/{FiberCycles,Threshold}.lean`), Lemma 3.3 finite stabilizer-character algebra (`Companion/{TatePairing,TwistedOrbits,Pairing,TwistedCharacter,CharacterDecomposition,StabilizerCharacter,Integrality}.lean`), Lemma B.1 exact hyperbola identity (`Analytic/Hyperbola.lean`), Lemma B.1(b) complete asymmetric power-saving Dirichlet hyperbola convolution (`Analytic/Asymmetric.lean`), and Lemma B.2 Vandermonde coefficient decay (`Analytic/Vandermonde.lean`).
  - **Conditional on explicit named `Prop` hypotheses for Alpöge 2026 (UNREFEREED; NEVER imported by `StrongMalle.lean`, `RegistryChallenge.lean`, or `RegistrySolution.lean`):** Lemma 2.1(2)–(4) relative base-field transfer (`Companion/{RelativeTorsion,BaseCounts}.lean`, given `ClassGroupsAndFields` A1) and `exists_zeroFree_zeta_continuation` (`Companion/Prior/ExtendedRiemannHypothesis.lean`, given `ExtendedRiemannHypothesis` A3).
- **Not formalized in Lean:** Theorems 1.1, 1.5–1.8, Corollaries 1.2, 1.3 (field-counting asymptotic), 1.4, 3.2, 3.6, 7.1, Theorem 2.2, Lemmas 2.1(1),(5), 2.3, 3.1, 3.4, 4.2, 4.3, B.1(a), Theorem 3.5, Propositions 4.4, 5.2, 6.1, and Conjecture 8.1.

## How to Verify

From `lean/`:

```bash
bash scripts/check.sh          # builds library + solution, runs hygiene & CLAIM_MAP axiom audit
lake env lean PrintAxioms.lean # prints type & standard-only axiom report for Comparator target
bash scripts/kernel_replay.sh  # replays all olean modules & export checkers
```

See [WHAT_TO_READ.md](WHAT_TO_READ.md), [CLAIM_MAP.tsv](CLAIM_MAP.tsv), [PROOF_STEPS.tsv](PROOF_STEPS.tsv), [AUDIT.md](AUDIT.md), and [AUDIT_NOTES.md](AUDIT_NOTES.md) for full details.
