# A guide to the Lean proofs

Start with [SharpOriginal](Alignment/SharpOriginal.lean) for the fixed training ratio question. Each filename below is a separate module. The names of the parameters match the paper except that the dimension is usually called n in Lean, and d in the scalar modules denotes the context noise δ.

## Where the paper enters

[GeneralFixed](Alignment/GeneralFixed.lean) states the fixed point in the variables A and t. [GeneralNoise](Alignment/GeneralNoise.lean) defines the directional cost using actual derivatives in the effective noise. It proves that every positive local solution for A has the same derivatives at the evaluation point. [GeneralResolvent](Alignment/GeneralResolvent.lean) gives the quadratic cost and pair identity. [BorelOriginal](Alignment/BorelOriginal.lean) treats an arbitrary bounded probability law of mean one.

## Results in order

* **Section 4.** [ICLMain](Alignment/ICLMain.lean) collects the original finite-law reversal and lower bound on the reflected test gap. [BorelReversal](Alignment/BorelReversal.lean) handles the corresponding integrals and strictness. [Grid](Alignment/Grid.lean) proves that the evenly spaced spectrum has mean one, the stated variance and the reversal symmetry. The test gap is bounded below by $343\tau/94208$ in all dimensions at least two.
* **Section 5.** [BorelMain](Alignment/BorelMain.lean) proves the uniform small-ratio expansion for the original cost. [BorelCrossing](Alignment/BorelCrossing.lean) proves existence and local uniqueness of the crossing and the quadratic remainder in equation (11) for a fixed pair. [Crossing](Alignment/Crossing.lean) gives the corresponding finite-law proof. [Three](Alignment/Three.lean) verifies the exact rational point in the figure.
* **Section 6.** [BorelShort](Alignment/BorelShort.lean) proves the short-context order. In [BorelMain](Alignment/BorelMain.lean) the theorem `threshold_on_spectrum` uses a full-measure set in the necessary direction, and proves reversal on the full supporting interval in the sufficient direction.

* **Section 7.** [Ceiling](Alignment/Ceiling.lean) keeps the largest two eigenvalues in strict order at and above the cutoff. [High](Alignment/High.lean) gives eventual reversal on bounded intervals below it. [Sharp](Alignment/Sharp.lean) combines the two directions. In [SharpOriginal](Alignment/SharpOriginal.lean), `sharp_original_iff` states the equivalence in the original cost. [BoundaryExamples](Alignment/BoundaryExamples.lean) gives the two examples at sample ratio $9/16$. In [TwoZeros](Alignment/TwoZeros.lean), `simple_two_zeros` locates two ties of the same pair in the disjoint noise intervals $(0,2/3)$ and $(2/3,285/7)$. This is an existence result. It leaves the total number of ties unspecified.

[Weighted](Alignment/Weighted.lean) extends the cutoff to a finite distribution with mass at most one half at its maximum and proves eventual reversal in the original cost.

## From eigenvalues to the opening example

[Matrices](Alignment/Matrices.lean) constructs both test covariance matrices in a supplied orthonormal basis. They are positive semidefinite, have trace equal to the dimension and sum to twice the identity. The trace formula for the difference between their risks cancels the two common terms. The final theorem `reversed_matrix_gap` gives the same dimension-independent gap as the grid calculation for $\kappa\ge 1$ and $0\lt \tau\le 1/16$.

The statements concern a deterministic prediction for fresh test tasks. [Source 5](../SOURCES.md) supplies the link to the randomly trained predictor. The project does not derive this approximation or provide a finite-sample confidence interval.

## Replay

Use Lean 4.37.1 and a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. Run the following in this directory from an environment in which Lean can import that Mathlib and its dependencies.

```text
python -I -X utf8 -B replay.py --hashes
python -I -X utf8 -B replay.py
```

The script verifies the [source hashes](SHA256SUMS.txt), compiles all 32 project modules into a fresh temporary directory and runs [the axiom audit](Audit.lean). It allows only propositional extensionality, classical choice and quotient soundness. Finally it runs `leanchecker --verbose Alignment` and checks that every module was replayed. The [combined record](replay.log) contains the module hashes, individual reports and kernel output. The [rational check](../verify.py) can be run separately without Lean.
