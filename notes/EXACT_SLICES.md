# Testing two exact cardinalities by adaptive queries

Let 1 ≤ g ≤ k, and 0 < δ ≤ 1/16. An adaptive randomized estimator must distinguish H=k from H=k+g, with error at most δ on every input. Some input of the smaller cardinality requires expected query count

$$
  Ω\bigl(\min\{k,(k/g)^2\log(1/δ)\}\bigr).
$$

This holds for OR group tests on 4k labels, and by padding on every larger universe. It also holds for conditional samples accompanied by the exact *unconditional* probability of the sampled label, on distributions of support exactly 5k versus 5k+g on 8k labels. In this second model every positive mass is either 1/(8k) or 2/(8k). The lower bound even allows interleaving both types of queries to the same underlying hidden vector. The group-testing result on 4k labels is sharp up to absolute factors for the full range of parameters.

## Oracle simulation

Choose a uniform k-subset or (k+g)-subset of [4k] and cache every membership bit the simulator has read. In a group query scan candidates until one is marked or the list is exhausted. For conditional sampling, block i contains two labeled positions Lᵢ,Rᵢ and two tickets. Its first ticket is at Lᵢ. Its second ticket is at Lᵢ for zero and Rᵢ for one. At any query set, draw an independent uniform ordering of all tickets. Scan for the first ticket whose location is in the set. This samples a label proportionally to its mass within the set. Return the label and its mass (or the null symbol if no ticket qualifies). If access to the oracle is limited to positive-mass sets the bound still applies.

The following implementation matters. A first ticket at an eligible Lᵢ always ends the scan; if its bit is fresh, read it to attach the mass. A second ticket with both positions eligible ends the scan after reading its bit. A second ticket with one position eligible has one distinguished bit value for which the query ends with a known location and known mass. Tickets with no eligible position require no probe. Cached bits always suffice for subsequent calls on that block. Thus at every fresh probe, a bit value fixed before the probe ends the current query upon a match. At most one match occurs in each query begun, even when a cap interrupts a query. Independent randomness only determines the order and subsequent algorithm choices.

## A bounded experiment exposes little information

Stop just after the t-th fresh probe with t=⌊k/2⌋, suppressing the ordinary output whenever that cap is reached. First suppose k≥2, so t≥k/3. At each earlier history of fresh coordinates and their values, condition also on the random choices and decisions so far. The unseen coordinates are uniform subject to the residual cardinality: all consistent completions yield that same observed history when the coins are fixed. If j<t probes have revealed s ones, the two conditional success probabilities at the next fresh coordinate are

$$
p=(k-s)/(4k-j),\qquad q=(k+g-s)/(4k-j).
$$

In particular 1/8 ≤ p ≤ q ≤ 4/7 and q−p ≤ 2g/(7k). For a Bernoulli observation, log x ≤ x−1 gives
$$
D(p\Vert q)≤(q-p)^2/[q(1-q)] ≤ 2(g/k)^2.
$$
Independent coins contribute zero to the transcript divergence. The chain rule of relative entropy therefore bounds the divergence of the full stopped transcript, in the low-to-high direction, by 2(g/k)² E₀T, where T counts fresh probes. Equivalently, sum the conditional log-likelihood increments: there are at most t nonzero terms, with uniformly bounded size. This also covers arbitrary almost-surely halting protocols and arbitrary independent coins.

Under the low prior, the distinguished outcome has probability at least 1/8 at each fresh probe, conditional on its full past. The expected number of matches is therefore at least E₀T/8; every match belongs to a distinct begun query. If Q denotes the number of queries of the original uncapped run, coupling gives E₀T≤8 E₀Q. If E₀Q≥k/100 we are done. Otherwise the low cap probability is at most E₀T/t≤24/100. Define A as an ordinary low output obtained strictly before the cap. Then P₀(A)≥1−δ−24/100≥2/3 and P₁(A)≤δ, without any control of the high cap probability. Binary data processing gives D≥P₀(A)log(1/δ)−log 2≥(5/12)log(1/δ). Hence E₀Q≥(5/192)(k/g)² log(1/δ). A low input attaining at least the average exists. For k=1, before the first query the two output distributions agree. Coupling their common randomness gives a query with probability at least 1−2δ, completing this case.

## Tight upper bounds and consequences

On 4k labels, query every singleton for an exact O(k) decision. An alternative test includes each item independently with probability 1/(k+1) in each of independent pools. With a=k/(k+1), the null-response probabilities differ by aᵏ(1−aᵍ)≥g a^(k+g−1)/(k+1)≥g/(2e²k). Hoeffding's inequality and a midpoint threshold give O((k/g)² log(1/δ)) queries on every input, regardless of the total domain size. The best of the two bounds matches the theorem on the stated dense universe. For the support gadget, draw an unconditional sample and inspect the reported mass. The probability of seeing a mass-1/(8k) atom is H/(4k), so O((k/g)² log(1/δ)) samples suffice. Inspecting all left labels separately recovers H exactly in 4k mass-queries (their conditioning sets always have positive mass).

For relative estimation choose k, g so that the closed (1±ε) output intervals of the two counts are disjoint. For instance ε≤1/32 and g=⌈16εk⌉ suffices for both k versus k+g and 5k versus 5k+g, provided g≤k. For εk≥1 the factor (k/g)² is Θ(ε⁻²). The exact-slice problem consequently exposes the ε⁻² log(1/δ) precision term and its k-saturation without a product-prior concentration loss. For εk<1 use g=⌈16εk⌉ bounded by 16, and the same expression yields the expected saturation up to an absolute constant.

## Literature scope

Ambainis, Belovs, Regev and de Wolf explicitly define exact gapped group testing. Their Theorem 3.5 gives a classical randomized lower bound up to polylogarithmic factors, Ω̃(min{k,(k/g)²}) at constant error by reduction from Gap Hamming Distance. Their Theorem 3.3 gives O(min{k log k,1+(k/g)²}) for arbitrary universe size. The present theorem removes the lower-bound polylogarithmic slack and gives the high-confidence dependence through finite-population saturation, with an explicit low-slice expected bound. The dense-domain upper does not settle the small-gap sparse-domain query complexity. [SODA 2016, full paper](https://arxiv.org/pdf/1507.03126)

Bshouty et al. ask explicitly for a precision-sensitive lower bound for relative group counting, and Chakraborty et al. ask about precision for COND-PR support estimation. The above exact promises imply both lower bounds. The stronger COND-EVAL model can identify the ticket support by a query containing all right labels when it reports the exact conditional point mass. Historical priority beyond the literature located remains subject to review. [ALT 2018, Section 5](https://proceedings.mlr.press/v83/bshouty18a/bshouty18a.pdf) · [MFCS 2023](https://doi.org/10.4230/LIPIcs.MFCS.2023.33)
