# Sharp decoding bounds and state exclusion under mean leakage from a qubit

Work in a copy of anc/ with Python 3.12 and assertions enabled. A quick check is python verify.py. Keep the recorded files together. Some programs write their outputs in this directory. Newly generated figure PDFs go here, while the typeset paper uses the copies one level above.

## Exact checks

Run the following with Python 3.12 or later, with assertions enabled. They need only the standard library.

```text
python witness.py
python certificate.py
python exact_checks.py
```

1. The first script proves that the two explicit witnesses in Appendix C beat the ideal qubit score. It encloses square roots with rational numbers and checks the signed polynomial at a lower trial value. The margins exceed 1.811 and 51.657 parts per billion of the unit score, respectively.
2. The second checks the upper bounds at the smaller budgets using integer intervals with outward rounding. It does not read the optimizer, its output, or external files. Compare with certificate.json. At the mean budget the price is 1.413396, and the check bounds the score after pricing the cost of every cyclic component. At the capped budget it bounds every permitted cyclic component directly. The finite calculation is part of the proof of Proposition 1. The analytical reduction to these boxes, including the cases outside them, is in Appendix C.
3. The third checks the polynomial algebra of the four-column bound, the stability constants and the local cyclic expansion, including the two different quadratic forms. Compare with exact_checks.json. It uses full product grids of rational test points at sufficient degree to check the indicated identities by interpolation. The arguments about curvature, compactness, differentiability and global support remain analytical.

The second and third commands accept --save to replace their respective JSON outputs. Use a fresh directory for a new run if retaining the supplied values.

## Numerical computations

The recorded environment used Python 3.12.16, NumPy 2.3.5 and ReportLab 4.4.10. Install the versions in requirements.txt if needed. The optional digitization check also uses pdfplumber 0.11.9. There are no runtime network calls in these programs.

```text
python check_limits.py > limits-new.json
python asymmetric.py > rerun4.csv
python asymmetric.py --dimension 6 > rerun6.csv
python asymmetric.py --dimension 6 --general > rerun-general.csv
python cyclic.py
python figure.py
python numerical_figure.py
python verify.py
```

Use a shell that writes UTF-8 when redirecting output, for example PowerShell 7. For a fast check against the stored search results, run only verify.py. The cyclic, search and local checks need NumPy. Only the figure scripts need ReportLab.

- limits.json records 36 local solutions with 76-digit decimal arithmetic, six penalties, three distances and two budgets. The same script tests 16,384 random tuples. The expanded local series is a separate exact calculation.
- asymmetric.csv, dim6.csv and general.csv are the recorded independent random-start searches in that order. See asymmetric.md for coordinates, seeds, normalization, checks and options. To compare a new search with the paper automatically, give its CSV the corresponding recorded name in a separate copy before running cyclic.py. Small floating-point differences and variation in convergence counts across software builds are expected.
- cyclic.py searches 420 budgets under each rule and rewrites cyclic.csv and optimization.json. It reads the three recorded search CSVs for grid points and comparisons, plus comparison_points.csv for the graphic comparison. It never initializes from the random optimizations. Its auxiliary upper check uses ordinary floating-point arithmetic. The exact certificate is separately implemented.
- The 93 by 65 scan chooses a starting point. Newton polishing allows a boundary solution with zero lower block eigenvalue for the mean budget. A fresh matrix reconstruction tests both the binary success and exclusion error. The columns B, V and U have the meanings of Appendix C. The column cost_t4 is the omitted state's leakage, and the price is omitted at e = 0. The values of cover_margin are the upper estimates above the feasible score on retained boxes, subject to the displayed numerical tolerance. The zero-budget row uses the rank-two formula. Small negative gaps of the order of roundoff at contact should be read as zero.
- The general search uses arbitrary three-outcome effects on the occupied span of the selected triple. None of the random searches proves global optimality. The checks for mixtures include a supporting-plane search for cyclic components and an upper concave hull test of the sampled mean strategies.
- Figure 1 is analytical. Figure 2 uses the supplied cyclic.csv, the binary envelope and the local quadratic prediction. All leakage values in the CSV files are fractions. The second figure labels its axes in percent.
- verify.py runs the exact checks and compares the stored numerical results without redoing the large floating-point searches.

## Previous graph

The comparison is to Fig. 2 on page 3 of [Pauwels et al., version 2](https://arxiv.org/pdf/2208.07887v2), dated 7 March 2024. A copy of the reference is not included. The SHA-256 digest of the PDF used was 0f80cc8b8d8c43914756b2c24ce973138b0a9067ff0cb59295c3ca8d6777952e.

```text
python read_curve.py path/to/2208.07887v2.pdf
```

The program reads the visible line at nine comparison positions and fits a linear axis calibration through the major ticks. The largest tick residuals were below 6e-8 in leakage and 2.4e-7 in score. The line width of 1.034784 PDF points corresponds to about 0.000203 in score. The tiny fitted horizontal offset at the origin reflects rounding of drawing commands. comparison_points.csv records nominal and calibrated positions and ordinate estimates. The extra decimals support numerical comparisons only. These values are graphical readings, not outputs of the authors' semidefinite relaxation. The --save option replaces comparison_points.csv. No source data from the original optimization or separately tabulated upper bounds were available for this comparison.
