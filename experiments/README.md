# Finite-size check for Appendix A

[Appendix A](../paper/main.pdf#page=10) compares matching and reflected task covariances on the same minimum-norm fit. The sign of the test error difference is positive when reflection helps.

With Python, NumPy, SciPy and Matplotlib installed, run these two commands from this directory. The first regenerates both CSV files using the seeds in the script. The second writes a local copy of the figure.

    python -I -B finite_size.py
    python -I -B plot_finite.py

The reference run used Python 3.14.3, NumPy 2.3.5, SciPy 1.18.0 and Matplotlib 3.11.0. All runs used one numerical thread. The code creates a fresh training pool, prompt assignments and observation noise for each fit. No fitted model or external dataset is required.

## Data

* [Replicates](replicates.csv) contains one row per fitted predictor. The last column is its expected test error on the matched covariance minus its expected error on the reflected covariance. We compute this conditional expectation analytically.
* [Summary](summary.csv) gives the deterministic prediction, the sample mean and standard error, a pointwise approximate 95% Student interval for that mean and the fraction of strictly positive gaps. The intervals quantify training variability in the mean, without adjustment across settings.
* The conditional sampler accounts for the 7,936 fits in Figure 2. It generates sufficient statistics directly from the conditional Gaussian distribution in Appendix A. A separate set of 1,024 fits at dimension 16 uses the full context arrays and checks the dual Gram solution against direct minimum-norm least squares. The two samplers use independent draws.

At noise variance 3 and dimension 128 the prediction is about 0.00430 and the sample mean about 0.00453. Through dimension 96 the prediction is above the pointwise intervals. At dimension 16 the interval includes zero. This finite-size check addresses one fixed training ratio. It does not estimate the transition or establish a finite-sample error bound.
