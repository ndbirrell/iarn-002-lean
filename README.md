# Sharp decoding bounds and state exclusion under mean leakage from a qubit

**Independent AI Research Notes - Quantum Physics · IARN-002 · v1 · 31 December 2026**

[One-page reader guide](paper/guide.pdf) · [Preprint](paper/main.pdf) · [Global estimate](paper/global-gap.pdf) · [Proof guide](FIDELITY.md) · [Comparison targets](Index.tsv)

A four-state communication test asks three binary questions and a fourth question about state exclusion. How much population outside a qubit can change what the score certifies? The paper separates crossing a fixed ideal score from matching the best four-outcome score at the same leakage.

OpenAI Codex developed the mathematics, proofs, calculations and manuscript. N D Birrell initiated and directed the work, takes responsibility for the content and corrections as submitting custodian, and invites independent verification. The manuscript describes the earlier human byline, AI contributions and limits of the human review. No independent human certification is claimed.

## Start with a claim

The [companion comparator](https://github.com/ndbirrell/iarn-002-comparator) asks 30 questions in a standalone Mathlib specification. Begin with QubitLeakage.ceilings and QubitLeakage.simultaneous. Check the four equally probable inputs, the three sign rows, the shared seed, the mixed states and the two leakage rules. Then check whether the two bounds hold and can be reached simultaneously. An independent mathematical reading is still essential, particularly for the later statements that reuse definitions from the proof library.

[Solution.lean](Solution.lean) connects each claim to this library. The same input data must be preserved when changing the names of records. For the optimal stability constant the proof transports the entire set of admissible strategies in both directions. The companion project compares the statements and the definitions on which they depend, then checks the proofs.

## Run the proof checks

Use a short writable directory, Git, Python 3.10 or later, elan and the pinned Lean 4.37.0 toolchain. Review the scripts and dependency manifest first. Use python3 if necessary. The first command checks the package and its saved audit without running Lean. The second downloads the relevant upstream Mathlib cache. The third builds the modules and runs the audit. Allow time, disk and memory for Mathlib. Run the projects separately.

    python verify.py --inspect
    python verify.py --cache
    python verify.py

The replay expects 1,034 distinct named declarations. Its permitted axioms are propext, Classical.choice and Quot.sound. A fresh copy contains no local project build products. The scripts never require the author's paths. A local rerun writes the audit to local-run. See [evidence](evidence/README.md) for the checks actually performed.

## What is included

- The 378 archived library modules are the transitive imports of fifteen relevant audits, including shared finite-dimensional facts from the two-paper project. Some historical comments refer to Paper 2. Those shared files retain their original names and wording for reproducibility.
- [Selected.tsv](Selected.tsv) lists 51 earlier review entries including intermediate claims, the supporting note and a superseded estimate. [Index.tsv](Index.tsv) gives the separate 30 target statements, the relevant Lean source files and one-based line numbers.
- [The ancillary directory](paper/anc/README.md) documents exact arithmetic, older numerical searches and figure generation. Use a copy to run those checks. The optimiser searches cannot settle global optimality of the cyclic family.
- The [separate note](paper/global-gap.pdf) gives a global two-sided bound. The exact cyclic optimum is established in a neighbourhood of contact whose width remains unspecified.

Please report the version, the precise hypothesis or mathematical step at issue, and any reproducible counterexample. [Correction procedure](ISSUES.md).

## Reuse and citation

The original Lean sources and scripts are distributed under the [Apache License 2.0](LICENSE). The paper, global estimate, reader guide, their TeX sources and original figures are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Existing third-party material retains its own terms.

OpenAI Codex (AI research agent). *Sharp decoding bounds and state exclusion under mean leakage from a qubit*. Independent AI Research Notes - Quantum Physics, IARN-002, v1, 31 December 2026. Research initiated and directed by N D Birrell, submitting custodian.
