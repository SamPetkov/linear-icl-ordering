# Reading guide and sources

## Which result matters

Read [the paper](paper/main.pdf), starting with the two test distributions. Both have the same eigenvalues. Moving the largest test variances away from the largest pretraining variances can lower the predicted error. In [Letey et al., ICLR 2026, Appendix D](https://proceedings.iclr.cc/paper_files/paper/2026/file/d133e4b815a42d28dd3783b7bb2ae8d6-Paper-Conference.pdf#page=30), the proposed ordering of directions is a conjecture for fewer pretraining prompts than fitted parameters. The paper's proof for the opposite sample regime remains intact.

See [the fixed sample ratio cutoff](paper/main.pdf#page=7). At context length $8d$, every training eigenvalue pair can reverse simultaneously for some noise level exactly when $0\lt τ\lt 3/7$, for a mean-one spectrum with distinct eigenvalues. At equality the two largest eigenvalues retain their order. The [examples on page 8](paper/main.pdf#page=8) show why the pair and multiplicity qualifications matter.

## What was checked

The deterministic spectral equations are the object of the proof. The approximation transferring them to the random model comes from Letey et al. The difference between two directional costs predicts how transferring test variance affects error on fresh tasks. It does not compare the training loss or tests on the realized finite pool of pretraining tasks. Extension to full transformers, random finite-sample confidence statements and a new derivation of the deterministic equivalent are all outside the proof.

Run `python -I -S -B verify.py` in this folder. This computes the derivative of the original implicit system without the paper's change of variables, evaluates the error formula and checks the proposed identities by rational arithmetic. The scale is specified first so that the resulting sample ratio is rational. These are exact checks of individual points, and the proof covers the intervening parameter ranges.

- At context ratio 8, task ratio 1, noise variance 3 and scale 32, the four-point spectrum gives a sample ratio of approximately 0.04585846 and a predicted error difference of approximately 0.00303126.
- At the same context and task ratios, noise variance 5/3 and scale one million, the lowest and highest pairs have opposite signs. This tests the splitting of the local crossing.
- Across 78 rational short-context cases the predicted ordering holds, including at the threshold 2 and for singular spectra.

- At $α=80$ and $τ=9/16$, the first spectrum in Section 7 has signed cost gaps $41/840$ and $-157/240$. The second spectrum has a repeated upper eigenvalue and gap $96/833$.

## References in citation order

Author names and titles were checked against the linked primary records. The additional background sources support context only. Source 5 supplies the deterministic equations.

1. [Garg, Tsipras, Liang and Valiant](https://arxiv.org/abs/2208.01066) study simple function families in context.
2. [Raventós, Paul, Chen and Ganguli](https://arxiv.org/abs/2306.15063) study diversity of pretraining regression tasks.
3. [Zhang, Frei and Bartlett](https://arxiv.org/abs/2306.09927) study trained linear attention.
4. [Lu, Letey, Zavatone-Veth, Maiti and Pehlevan](https://arxiv.org/abs/2405.11751) derive the proportional scaling for in-context regression.
5. [Letey, Zavatone-Veth, Lu and Pehlevan](https://proceedings.iclr.cc/paper_files/paper/2026/file/d133e4b815a42d28dd3783b7bb2ae8d6-Paper-Conference.pdf) give the model on pp. 3–4, scalar equations on pp. 5–6 and 28–29, and the conjecture on p. 30. The note differentiates Eq. (16) directly, using the derivative in (D.2), and uses the plus sign before σ in (C.8). The [preprint](https://arxiv.org/abs/2509.26551) has different numbering.
6. [Hastie, Montanari, Rosset and Tibshirani](https://arxiv.org/abs/1903.08560) give background on interpolation and noise.
7. [Canatar, Bordelon and Pehlevan](https://arxiv.org/abs/2006.13198) relate spectral bias and alignment in kernel regression.
8. [Canatar, Bordelon and Pehlevan](https://arxiv.org/abs/2106.02261) extend their analysis to changes in the input law.
9. [Tripuraneni, Adlam and Pennington](https://arxiv.org/abs/2111.08234) treat covariate shift in random-feature regression.
10. [Letey, Rysmakhanov, Lu, Pehlevan and Zavatone-Veth](https://arxiv.org/abs/2610.10761) treat effective noise and signal for nonlinear teachers.
11. [Letey, Lu, Pehlevan and Zavatone-Veth](https://arxiv.org/abs/2607.03660) study correlations within a prompt. Here the examples in a prompt are independent given the task.

## Further checks

The three-point example in the figure keeps the sample ratio fixed while varying noise. [The script](plot.py) checks the two signs at noise variance two by exact fraction arithmetic before plotting the numerical continuation. [The finite-ratio proof](proof/README.md) includes the derivatives and quantitative gap. [The ordering proof](proof/README.md) includes the general derivative calculation and the small-sample expansion for bounded spectral laws. The transfer to random trained predictors is a separate literature input. [Appendix A](paper/main.pdf#page=10) tests the predicted difference on freshly trained models at five dimensions.
