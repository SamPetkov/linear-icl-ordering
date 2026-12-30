# Errata and deviations

This record compares the Lean files with the [30 December 2026 manuscript](../paper/main.pdf), identified by its hash in [SHA256SUMS.txt](../SHA256SUMS.txt). Page and section numbers refer to that version. Each numbered item counts once. We reserve errata for errors in the stated mathematics and list changes of scope, convention or proof as deviations. We found no erratum affecting Theorem 6. The [axiom reports](../proof/replay.log) use only the standard Lean axioms of propositional extensionality, classical choice and quotient soundness.

| Source | Errata | Deviations |
| --- | ---: | ---: |
| When Matching Task Covariances Raises Test Error in Linear In-Context Learning | 0 | 4 |

## Manuscript

### Errata

None identified.

### Deviations

1. **Section 2, directional cost.** The object formalized is the deterministic cost as a function of a spectral law. The random training model explains its origin. See [Letey et al., ICLR 2026](https://proceedings.iclr.cc/paper_files/paper/2026/file/d133e4b815a42d28dd3783b7bb2ae8d6-Paper-Conference.pdf), equations (16) and (D.2). No finite-sample confidence guarantee is inferred.
2. **Section 7, Theorem 6.** The main statement uses a simple empirical spectrum. The additional [weighted theorem](../proof/Alignment/Weighted.lean) indexes the distinct support points directly and assumes at most half the mass is at the maximum. Its result about all sufficiently large noise levels also applies without this mass restriction.
3. **Figure 1.** The plotted continuation is numerical. The signs in the example are checked separately by rational arithmetic and in Lean.
4. **Appendix A, Figure 2.** The Gaussian conditioning calculation and the finite-dimensional training experiment are outside Lean. [The simulation files](../experiments/README.md) reproduce this comparison.
