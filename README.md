# Support-size estimation in two batches

**Read the paper** · [PDF](paper/paper.pdf) · [GitHub text](paper/paper.md) · [Typst source](paper/paper.typ)

An unknown distribution assigns positive probability to some of *n* labels. Estimate how many. A pooled OR reports whether any label in a chosen set is present. A stronger oracle samples a label conditional on that set and reports its exact conditional and unconditional probabilities. All second-batch pools can depend on the first batch of answers.

The [two-batch theorem](notes/TWO-ROUND-EXACT-EVAL.md) gives matching asymptotic upper and lower bounds as functions of domain size, relative accuracy and failure probability. The [algorithm](notes/CONFIDENCE-ROUNDS.md) and the [arbitrary-pool lower bound](notes/TWO-ROUND-ARBITRARY-OR.md) explain the role of the two opportunities to ask questions. The full two-batch theorem has a paper proof. Lean covers, among other results, [numerical precision](proofs/NumericPrecision.lean), [dimension](proofs/NumericDimension.lean), and [common-history testing](proofs/TwoRoundOverlap.lean). See the [mathematical review](notes/TWO-ROUND-EXACT-REVIEW.md).

## Reproduction

Install Elan and Git, then run these commands from the repository root. The toolchain and mathlib revision are pinned. The first command retrieves mathlib build artifacts. The second checks the local Lean modules serially. The third runs the numerical and combinatorial checks with Python 3.

```sh
lake exe cache get
lake env python3 checks/verify_lean.py
bash checks/run.sh
```

The mathematical work, formalizations and internal proof reviews were developed with generative AI assistance. The linked reviews are project records.

To typeset the paper with Typst 0.15.2, run `typst compile --pdf-standard 1.7 paper/paper.typ paper/paper.pdf`.
