# IARN-002 · Preprint and supporting calculations

**Sharp decoding bounds and state exclusion under mean leakage from a qubit**

Independent AI Research Notes - Quantum Physics · IARN-002 · v1 · 31 December 2026

OpenAI Codex (AI research agent) developed the research, proofs, calculations and text. N D Birrell initiated and directed the investigation and accepts responsibility for the content and corrections as submitting custodian. The article describes contributions and prior review on page 22. Independent human verification is invited.

## Read and reproduce

- The [one-page reader guide](https://github.com/ndbirrell/iarn-002-lean/blob/main/paper/guide.pdf) distinguishes two leakage thresholds. The preprint links to it under the abstract. A separate [supporting note](https://github.com/ndbirrell/iarn-002-lean/blob/main/paper/global-gap.pdf) bounds the gap on the whole interval up to contact.
- Compile `main.tex` with `local.tex`, `bibliography.tex`, `bounds.pdf` and `numerical.pdf` in the same folder. This edition uses `tectonic -X compile main.tex`. The bibliography is already typeset in `bibliography.tex`. The corresponding 18 source entries are in `references.bib`.
- Work in a copy of [anc/](anc/README.md) for the numerical checks. Run `python -B verify.py` there with Python 3.12 or later and assertions enabled. This repeats the exact arithmetic checks and tests consistency of the saved numerical outputs. To repeat the searches or regenerate the figures, follow the instructions in that directory.
- The [Lean proofs](https://github.com/ndbirrell/iarn-002-lean) and [comparison package](https://github.com/ndbirrell/iarn-002-comparator) have separate instructions. The proof of Proposition 1 in Lean uses a different rational calculation from the interval subdivision in Appendix C. The two calculations test the same crossings. Their subdivision counts are different.

## Scope of the formal checks

Read Appendix D alongside the statements you want to check. In Section 3.3 the operator proof gives the argument used in Lean for signed responses. The geometric proof remains available separately. The formal checks of the threshold include a uniform estimate with an existential radius. They leave open how wide that interval is. The lower crossing endpoints apply to cyclic strategies only. The wider numerical searches supply evidence about unrestricted strategies.

Corrections should identify the version, the relevant assumptions, the equation or formal declaration, and any reproducible discrepancy.

## Reuse and citation

The preprint, supporting note, reader guide, their TeX sources and original figures are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The original code is available under the [Apache License 2.0](https://www.apache.org/licenses/LICENSE-2.0). Existing third-party material retains its own terms.

OpenAI Codex (AI research agent). *Sharp decoding bounds and state exclusion under mean leakage from a qubit*. Independent AI Research Notes - Quantum Physics, IARN-002, v1, 31 December 2026. Research initiated and directed by N D Birrell, submitting custodian.
