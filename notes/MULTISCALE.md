# The precision cost of nonadaptive counting across scales

Write B=ε⁻² and L=log(1/δ). Assume 0<ε≤1/32 and 0<δ≤1/16. A randomized one-batch OR estimator of the number of marked items in [n], accurate to relative error ε with failure at most δ on every input, requires expected batch size

    Ω(BL · log(n/(BL)))     for n ≥ C BL.

A universal constant C suffices. Together with the dense lower bound in [Exact cardinality slices](EXACT_SLICES.md), this gives Ω(min{n, BL[1+log₊(n/(BL))]}) for all n, up to absolute constants. A simple upper bound is O(min{n, BL[1+log₊(n/B)]}). Consequently the rate is sharp for every n at constant confidence. It is also sharp whenever n/B≥C L², among other regimes. [The sharper one-batch upper](HIGH-CONFIDENCE-BATCH.md) matches the lower for every n, ε and δ in the stated range and transfers to unrestricted exact COND-EVAL. The simpler constant-confidence construction is retained below.

Here, one-batch means the design and number of rows are chosen independently of the data. A procedure that releases the entire batch but stops decoding as soon as possible incurs the size of the released batch. An adaptive query-count objective with a preselected stream and data-dependent stopping is different.

## An information bound for an arbitrary pooling design

Fix p≤1/4 and compare independent marks at densities p and (1+8ε)p. Sample a common subset A with independent inclusion probability p/2. Under each hypothesis set X=A∪Y, where Y has independent coordinates of probability

    b₀ = (p/2)/(1−p/2),      b₁ = (p/2+8εp)/(1−p/2).

These give precisely the two desired product laws. The random design R (including the decoder's coins) and A have identical joint laws under both hypotheses. Conditional on R,A, every prescribed row meeting A has answer one. Let U be the union of the rows disjoint from A. Revealing Y on the distinct coordinates of U recovers all remaining responses. Its exact conditional relative entropy is |U| kl(b₀,b₁) by independence. Thus arbitrary overlap, correlations of answers, and decoder postprocessing all satisfy

    D(law₀(R,answers) || law₁(R,answers))
      ≤ kl(b₀,b₁) E|U|
      ≤ 512 ε² E_R Σ_{row S} p |S| exp(−p|S|/2).

Indeed, b₁≥p/2, b₁≤1/2, and b₁−b₀≤(64/7)εp<10εp. The elementary χ² upper bound gives kl(b₀,b₁)≤400 ε²p. For a fixed row S the chance of avoiding A is exactly (1−p/2)^|S|, and the union bound on its contribution to |U| suffices. The common marks are revealed only in the analysis, with a distribution allowed to depend on the pair of hypotheses being compared.

For x≥0 the inequality 1+x/4≤exp(x/4) implies

    x exp(−x/2) ≤ 4[exp(−x/4)−exp(−x/2)].

Thus the sum over p=p₀,2p₀,…,2^(J−1)p₀ of p|S| exp(−p|S|/2) is at most 4, by telescoping. For every fixed randomized design, the sum of transcript divergences for all J hypothesis pairs tested on that design is at most 2048 ε² E|R|. Different scales may use independent auxiliary subsets A in this argument.

## Each scale requires log(1/δ) information

Take p₀=12 BL/n. If 2^(J−1)p₀≤1/4, each scale has np ε²≥12 L. The multiplicative Chernoff inequalities give confusion probability ≤δ for the low cardinality being above (1+ε)np, and ≤δ for the high cardinality being below (1−ε)(1+8ε)np. The post-estimation intervals are separated since (1+ε)² < (1−ε)²(1+8ε). Thresholding the numerical output gives a binary test with error ≤2δ on either prior. Data processing yields transcript divergence at least (1−2δ)log(1/(2δ))−log 2 ≥ c L for δ≤1/16, with e.g. c=1/4. The number of scales is 1+floor(log₂(n/(48 BL))) when n≥48 BL. Summing completes the lower bound. If BL is comparable with or exceeds n, [the exact-slice dense lower bound](EXACT_SLICES.md) with k=floor(n/4), g=⌈4εk⌉ supplies Ω(min(n,BL)). For εk<1 the gap is bounded and the same expression holds. Finitely many small n follow by comparing the empty and a singleton input.

## A matching upper at constant confidence

It suffices first to obtain a 0.9-success estimator with O(min{n, B[1+log₊(n/B)]}) tests. Use singleton tests if n≤B. Otherwise choose jointly, before observing any answers, the rows for the following three independent designs.

* Obtain a fixed-factor bracket for the count d with failure at most 1/100 using O(log n) rows by the known constant-factor nonadaptive algorithm and a fixed number of repetitions. Rescale its estimate so that d/F≤D≤Fd for an absolute F≥2.
* Set M=⌈C₁ B⌉ for a sufficiently large absolute constant C₁. Hash all labels independently and uniformly to M bins; test every bin. The number Z of occupied bins for fixed d has mean μ_d=M(1−(1−1/M)^d). Replacing a random ball location can change Z only if the old or the new bin contains another ball, an event of probability ≤2(d−1)/M. Efron–Stein gives Var Z≤d(d−1)/M. For d≤F² M, restrict the decoder to integers i∈[0,⌈F² M⌉] and choose i minimizing |Z−μ_i|. In this range the consecutive means are separated by an absolute c_F>0, since μ_(i+1)−μ_i=(1−1/M)^i. Hence |i−d|≤2|Z−μ_d|/c_F. Chebyshev and sufficiently large C₁ give relative error ε with probability ≥0.99 for every such d; d=0 is exact.
* For scales m=M,2M,4M,… up to the first m≥2Fn, choose O_F(B) independent tests with inclusion probability 1/m per label. If the coarse estimate D≤FM use the occupancy estimator, valid because d≤F²M on coarse success. Otherwise use the first grid point m≥D. Then d/m lies between 1/(2F) and F. The negative fraction of the rows at that scale estimates a^d, where a=1−1/m. Choose a candidate integer i∈[0,⌈Fm⌉] minimizing the absolute distance of a^i to the fraction. Adjacent means are separated by at least c'_F/m; Hoeffding gives estimation error ≤εd with probability 0.99 if the constant in the number of tests is sufficiently large. Only the single independently selected scale needs this accuracy, so no union bound over scales occurs.

The coarse design fits the budget since log n=log B+log(n/B). Independent repetitions and a median give the stated high-confidence upper bound. The case n<B uses deterministic singleton queries throughout.

## Relationship to published results

The combined Bshouty–Harcos–Cheung–Hatami–Ostuni theorem assumes a factor α bounded away from 1. It gives Ω(log_α n) at fixed confidence, including variable absolute thresholds. The argument above establishes the ε⁻² and high-confidence dependence for ordinary OR tests. Bshouty's 2026 partial-detection work also bounds information across scales for nonadaptive rows. Its target is discovery of marked labels; it bounds per-row response entropy, which does not provide the ε² comparison for two close densities. The shared-subset disclosure is what gives the vanishing divergence at every scale. Priority still requires independent audit. [Combined counting paper, Theorem 1.1](https://arxiv.org/html/2309.10286) · [Partial detection, Theorem 1](https://arxiv.org/html/2608.11858v1)

[Ron and Tsur](https://arxiv.org/pdf/1404.5568) also pose the set-size question with unrestricted subset queries. They describe their lower bounds as constant-ε bounds and focus on dependence on universe and set size. Their subset-sampling oracle returns a uniformly selected marked element and can reveal more information than OR. The proof here treats unrestricted OR tests.


Kamath obtained a closely related nonadaptive precision-times-domain bound for equivalence testing of two distributions using conditional samples. That problem tests equality versus separation in total variation. Its hard distributions use the same support. Our target is the cardinality of one support, including when exact conditional probabilities are reported. [Kamath, 2026](https://arxiv.org/abs/2610.11145)

## Formal verification

[Multiscale.lean](../proofs/Multiscale.lean) proves the fixed-input answer identity for the common marks and outstanding rows, bounds the expected number of distinct residual coordinates exposed by the simulator on an arbitrary finite design, and derives the directional information budget and its telescoping sum. Its theorem `randomized_batch_lower` allows mixtures of designs, arbitrary overlapping pools and random batch size. If each of J dyadic pairs is distinguished with the stated two errors, the expected batch size obeys J log(1/δ) ≤ 6400 ε² E|R|. The identification of the simulator's law with the product input distribution and the conversion from uniform numerical accuracy by multiplicative Chernoff are stated in the paper proof. The upper bound and its occupancy variance bound are analytic arguments. An exact finite check in [check_masked.py](../checks/check_masked.py) compares transcript laws at both biases in 360 three-row cases; all probabilities coincide exactly.
