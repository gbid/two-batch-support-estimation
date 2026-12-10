# Support-size estimation in two batches

**Read the paper** · [PDF](paper/paper.pdf) · [GitHub text](paper/paper.md) · [Typst source](paper/paper.typ)

An unknown distribution assigns positive probability to some of *n* labels. Estimate how many. A pooled OR reports whether any label in a chosen set is present. A stronger oracle samples a label conditional on that set and reports its exact conditional and unconditional probabilities. All second-batch pools can depend on the first batch of answers.

For domain size $n$, relative error $\varepsilon$, and failure probability $\delta$, put $L=\log(1/\delta)$, $A=L/\varepsilon^2$, and $M=1+\max\{0,\log(n/A)\}$. Theorem 1 gives the optimal worst-input expected query count in both models as

$$
\Theta\!\left(\min\!\left\{n,AM,\max\!\left\{A,\sqrt{AM},(A^2ML)^{1/3}\right\}\right\}\right).
$$

**Lean verifies the complete lower bound in both models.** For every randomized strategy that succeeds on each fixed input, the theorem bounds the expected number of queries it must use in the worst case. The strategy may choose both the contents and the size of its second batch from the first replies. The bounds hold for $n\ge 2$, $0<\varepsilon\le 1/32$, and $0<\delta\le 1/16$. At fixed accuracy and $\delta=1/n$, this gives $\Omega((\log n)^{4/3})$. [OR theorem](proofs/ORLowerBound.lean) · [Exact conditional-evaluation theorem](proofs/ExactLowerBound.lean)

The checked proof uses a finite sequence of independent coin flips for each label. A label enters the support when one of its flips succeeds. This lets several input sizes share the same first-batch observations and lets the proof count what a single second batch can distinguish. For the numerical oracle, the first successful flip for each label also selects its probability mass from a finite geometric construction. The matching upper bound and the continuous-time lower-bound argument are in the paper. [Algorithm](notes/CONFIDENCE-ROUNDS.md) · [Finite hard inputs](proofs/ExactHardInputs.lean) · [Numerical two-batch comparison](proofs/EvalFiniteCube.lean)

## Reproduction

Install Elan and Git, then run these commands from the repository root. The toolchain and mathlib revision are pinned. The first command retrieves mathlib build artifacts. The second checks the local Lean modules serially. The third runs the numerical and combinatorial checks with Python 3.

```sh
lake exe cache get
lake env python3 checks/verify_lean.py
bash checks/run.sh
```

The mathematical work, formalizations and internal proof reviews were developed with generative AI assistance. The linked reviews are project records.

To typeset the paper with Typst 0.15.1, run `typst compile --pdf-standard 1.7 paper/paper.typ paper/paper.pdf`.
