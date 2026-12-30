# When Matching Task Covariances Raises Test Error in Linear In-Context Learning

Samuil Petkov · École normale supérieure, Université PSL · 30 December 2026

[Hexagon 2612.12606v1](https://hexagonmath.org/2612.12606v1) · [Paper, 10 pages](paper/main.pdf) · [LaTeX](paper/main.tex) · [Guide to the Lean proofs](proof/README.md) · [References](SOURCES.md)

Suppose that a family of regression tasks varies most in one direction. Where should a test distribution put its largest variance? In the linear attention model studied here, matching the training distribution can give **higher** predicted error than assigning the same variances in reverse order.

[Page 1](paper/main.pdf) gives a counterexample to the ordering proposed in [Letey et al., Appendix D](https://proceedings.iclr.cc/paper_files/paper/2026/file/d133e4b815a42d28dd3783b7bb2ae8d6-Paper-Conference.pdf#page=30). [Theorem 6](paper/main.pdf#page=7) asks when label noise can reverse every pair. Let $d\ge 2$ and let the training covariance have distinct eigenvalues of mean one. Write $\alpha$ for context length divided by $d$ and $\tau$ for the number of training prompts divided by $d^2$. For $0\lt\tau\lt 1$, reversal is possible precisely when

$$
\alpha\gt 2 \quad\text{and}\quad \tau\lt \frac{\alpha-2}{2(\alpha-1)} .
$$

At context length $8d$ the cutoff is $3/7$. Exactly at the cutoff the two largest eigenvalues retain their order at every finite noise level. Below the cutoff all pairs reverse at sufficiently high noise. A single pair can change order at least twice as noise increases. [Page 8](paper/main.pdf#page=8) gives the example and explains the role of multiplicities.

## Formal results

[SharpOriginal](proof/Alignment/SharpOriginal.lean) proves the equivalence in the original deterministic cost. [Weighted](proof/Alignment/Weighted.lean) extends it to a finite distribution with at most half its mass at its largest point. [Matrices](proof/Alignment/Matrices.lean) verifies the two covariance matrices and the error gap in the opening example. [TwoZeros](proof/Alignment/TwoZeros.lean) proves that the same pair has two distinct ties.

The analysis begins with the deterministic error formula in Letey et al. Its derivation from random training is an external input. The plotted curves illustrate the result. The bounds on the ordering follow from the proofs.

## Finite training runs

[Appendix A](paper/main.pdf#page=10) compares the model prediction with minimum-norm fits. At dimension 128 and noise variance 3, reversing the variances lowered expected test error in 115 of 128 fits. The average difference was 0.00453, compared with the prediction 0.00430. At dimension 16, the pointwise interval includes zero. The [code and data](experiments/README.md) include a noiseless control. This numerical study is outside Lean.

## Reproduction

The [replay record](proof/replay.log) covers 32 Lean modules and 517 named declarations including definitions. [Audit.lean](proof/Audit.lean) requests the axiom reports. The [replay script](proof/replay.py) accepts only propositional extensionality, classical choice and quotient soundness.

With Python 3.10 or later, from the repository root, run

```sh
python -I -S -B verify.py
python -I -X utf8 -B proof/replay.py --hashes
```

The first command checks the examples using fractions. [Expected output](examples.txt) is included. The second verifies the Lean package hashes without running Lean. The [plot script](plot.py) uses Matplotlib and regenerates the figure in its own directory. Both [Figure 1](paper/crossings.pdf) and [Figure 2](paper/finite-size.pdf) are supplied for compilation.

For a full replay use Lean 4.37.1 and [Mathlib at 58f6e1a](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf). In a separate checkout of that Mathlib revision, restore its dependency cache with `lake exe cache get` if needed. From that checkout, substitute the absolute path of this repository in the command below.

```sh
lake env python -I -X utf8 -B "/path/to/linear-icl-ordering/proof/replay.py"
```

This compiles the project in an empty temporary directory, checks the axiom reports and runs the Lean kernel checker. To build the article, run `pdflatex -halt-on-error main.tex` three times in `paper/`.

## Errata and deviations

The [comparison with the manuscript](docs/ERRATA-AND-DEVIATIONS.md) records 0 errata and 4 differences in scope, formulation or proof.

## Citation and licenses

Please cite Samuil Petkov, *When Matching Task Covariances Raises Test Error in Linear In-Context Learning* (2026), [companion repository](https://github.com/SamPetkov/linear-icl-ordering). The manuscript describes the role of AI in the research and writing.

The paper, its LaTeX source and any included figure are © 2026 Samuil Petkov, distributed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The Lean proofs, scripts and supporting documentation are distributed under the [Apache License 2.0](LICENSE).
