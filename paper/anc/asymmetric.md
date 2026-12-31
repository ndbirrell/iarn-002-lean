# Independent search over preparations and exclusion measurements

Run these commands in this directory with Python 3.12 and NumPy 2.3.5.
The output files below have fresh names to preserve the recorded runs in
`asymmetric.csv` (dimension 4), `dim6.csv` (dimension 6), and
`general.csv` (dimension 6 with general exclusion effects).

```sh
python asymmetric.py > rerun4.csv
python asymmetric.py --dimension 6 > rerun6.csv
python asymmetric.py --dimension 6 --general > rerun_general.csv
```

The default grid contains 46 budgets from zero through
\((2-\sqrt{3})/4\), including extra points around the ideal qubit score.
To repeat just the dimension-6 comparison at 0.003, use
`python asymmetric.py --dimension 6 --e .003 --seed 19261255`.
The cap seed is the base seed plus twice the zero-based grid index. The
mean seed is one higher. Linear algebra libraries can affect the last
digits, iteration counts, and convergence of individual starts.

## Strategies

The preparations are four independent complex unit vectors. The qubit
plane is fixed to the first two coordinates by a basis choice. Each
upper pair is a unit direction times \(\sqrt{1-t_i}\). The remaining
coordinates have squared norm \(t_i\). They are formed by dropping one
auxiliary complex coordinate from a sphere of radius \(\sqrt e\) for
each input under the cap, or one per input from a single joint sphere
of radius \(2\sqrt e\) under the mean rule. This allows unused leakage.

The binary observables are the spectral signs of the three signed
preparation sums. For exclusion, fix labels 1, 2, 3 and write their
column matrix as \(T\). An arbitrary unitary \(U\) of size three
specifies a projective basis in the realization \(Z=\sqrt{T^*T}\).
The loss is the sum of the three squared diagonal magnitudes of
\(U^* Z\). When evaluating the final score, lift this basis to the
preparation space by the polar isometry of \(T\), extended at rank
deficiency, and assign the remaining orthogonal complement to output 1.
At zero leakage the compression to the occupied qubit can yield a
nonprojective measurement.

With `--general`, use a matrix \(U=[U_1\ U_2\ U_3]\) with three
orthonormal rows and nine columns. Each block contributes the effect
\(U_iU_i^*\). This represents every three-outcome POVM on the triple
span by choosing the positive square roots of its effects, after
extending to dimension three if necessary. Its loss is
\(\sum_i\|U_i^* Z_i\|^2\), where \(Z_i\) denotes column \(i\).
For every final candidate, the script constructs all three physical
effects by the same lift, checks positivity, Hermiticity and completeness
to \(10^{-11}\), and recomputes the loss using these effects.

## Optimization and checks

Each case uses 32 independent random starts with half on the budget
boundary and half in the interior when \(e>0\). The search uses
projected analytic gradients and inverse BFGS updates with backtracking.
Every trial step normalizes the spheres and takes a unitary polar factor.
The stopping limits are 120 iterations and a scaled gradient norm of
\(10^{-10}\). Finite differences check the gradient on separate random
points. Independent singular value decompositions recompute the binary
trace norms and the exclusion measurements. The script checks measurement
orthogonality, span, unit norms and budget feasibility to \(10^{-11}\).

Each CSV row records the best feasible score found, breaking ties within
\(2\times10^{-15}\) by smaller gradient norm. The score is binary success
minus one fifth of the **sum** of the conditional exclusion errors.
The gap is the binary ceiling minus this score. The column
`within_1e_minus_10` counts starts within \(10^{-10}\) of that case's
best score.

The cyclic diagnostics are computed only after optimization. Rephase
columns 1–3 so the three overlaps with column 4 are real and nonnegative.
Then \(r\) is their mean and \(x,y\) are the real part and absolute
imaginary part of the mean of the directed overlaps 12, 23, 31.
`cyclic_spread` is the largest absolute deviation of any of the six
overlaps from its group's mean, retaining complex phases.

The default measurement scores in the two dimensions agree to within
\(3.4\times10^{-16}\). At dimension six the general and default scores
agree to within \(4.5\times10^{-16}\). In the general run 2,916 of 2,944
starts reached within \(10^{-10}\) of the best for their case.
The search gives numerical lower bounds for the
three-outcome score. It uses one tuple at a time, with no optimization
over mixtures under the mean rule. Its measurement family, random
starts and sampled budgets cannot establish a global upper bound or
prove cyclic symmetry.
