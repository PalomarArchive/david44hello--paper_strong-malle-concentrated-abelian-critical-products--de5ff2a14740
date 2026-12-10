# Kernel axiom audit

Lean reported dependencies for 20 distinct declarations in 9 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 22.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `StrongMalle.Analytic.asymmetric_convolution` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `StrongMalle.Analytic.hyperbola_identity` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `StrongMalle.Analytic.vandermonde_coefficient_decay` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `StrongMalle.Companion.Prior.exists_zeroFree_zeta_continuation` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `StrongMalle.Companion.relative_class_group_torsion` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `StrongMalle.Companion.relative_discriminant_multiplicity` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `StrongMalle.Companion.relative_nearly_linear` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `StrongMalle.Companion.relative_unramified_outside` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `StrongMalle.TraceZero.threshold` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `StrongMalle.TwistedOrbits.finite_stabilizer_character` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `StrongMalle.TwistedOrbits.maximal_subgroup_in_classes` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `StrongMalle.TwistedOrbits.orbitEquivOfQuotient` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `StrongMalle.TwistedOrbits.trivial_coefficient_eq_card_trivialOrbits` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `StrongMalle.TwistedOrbits.weightedAverage_eq_card_trivialOrbits` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `StrongMalle.TwistedOrbits.weightedTrace_complex_irreducible_expansion` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `StrongMalle.block_index_le` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `StrongMalle.card_cycles_prodCongr_uniform` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `StrongMalle.cauchy_obstruction` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `StrongMalle.critical_mixed_minimizers` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `StrongMalleRegistry.critical_mixed_minimizers` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
