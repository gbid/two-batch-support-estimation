# Sharp one-batch approximate counting at every confidence

For $0<\varepsilon\le1/32$, $0<\delta\le1/16$, put $L=\log(1/\delta)$ and $A_0=\varepsilon^{-2}L$. The optimal number of nonadaptive OR queries for estimating the cardinality of an arbitrary marked subset of an $n$-element universe to relative error $\varepsilon$, with failure probability at most $\delta$ on each fixed input, is

$$
 \Theta\!\left(\min\{n, A_0[1+\log_+(n/A_0)]\}\right).
$$

The upper bound below fixes the batch size in advance. The lower bound allows variable batch size and charges its expectation. The same rate holds for one-batch support-size estimation with full exact COND-EVAL on unrestricted distributions, since the oracle tests nonemptiness by its failure flag and the exact-oracle lower bound is available. The upper is a query-complexity result. Construction of the universally valid small-scale test matrices can use finite exhaustive search. Their existence, choice and verification use zero oracle queries. The decoder is polynomial-time given the matrices. [OR lower bound](MULTISCALE.md) · [Exact-oracle lower bound](EVAL-BATCHES.md)

Write $\alpha=\varepsilon/4$, $L'=\log(20/\delta)$, $M=\lceil C\alpha^{-2}L'\rceil$, and $D=\lceil C\alpha^{-1}L'\rceil$. Here $C$ is a sufficiently large absolute constant fixed below. If $n\le 4M$, singleton queries give the required rate. In the rest assume $n>4M$. Prepare all the following rows before receiving answers.

## Small counts by eliminating impossible labels

Let $U_s$ be the number of labels that lie in no negative row among the small-count design. Every truly marked label survives, so $U_s\ge d$ for every outcome. This is the usual COMP decoding rule. For each dyadic $k=1,2,4,\ldots$ up to and including the first $k\ge D$, handle all $k/2<d\le k$. Put $g=\lceil\alpha k/2\rceil$. If fewer than $g$ false labels survive, then $U_s-d\le g-1<\alpha d$. An extra test of the whole universe handles $d=0$ exactly.

One row selects each label independently with probability $1/(2k)$. For a true set $S$ of size at most $k$ and a disjoint set $T$ of $g\le k$ possible false labels, it eliminates some label in $T$ if it avoids $S$ and intersects $T$. These events are independent, with joint probability at least $g/(8k)$. Indeed avoiding $S$ has probability at least $1/2$, and the first two inclusion-exclusion terms for hitting $T$ give at least $g/(4k)$. Thus $q$ fresh rows miss that pair with probability at most $\exp[-qg/(8k)]$.

* For $k\le L'$, make the guarantee simultaneous over every $|S|\le k$ and every $|T|=g$. There are at most $(en/k)^k(en/g)^g$ pairs, by the binomial sum bound $\sum_{j\le k}\binom nj\le(en/k)^k$. A union bound gives a valid deterministic design of $O((k/\alpha)\log(2en/(\alpha k)))$ rows. One may find a successful matrix by finite search or precompute it independently of the input.
* For $k>L'$, the guarantee need only hold for the actual fixed $S$. A union bound over the $\binom ng$ choices of $T$ gives failure at most $e^{-L'}$ with $O(k\log(2en/(\alpha k))+L'/\alpha)$ fresh random rows. For fixed $d$ only its designated scale must succeed, since rows from every other scale can only remove false labels.

The first cost sums to $O((L'/\alpha)\log(2en/(\alpha L')))$. The second sums to $O(D\log(2en/(\alpha D))+(L'/\alpha)[1+\log(1/\alpha)])$. For the weighted logarithm use $\sum_{k\le K,\;k\,\mathrm{dyadic}} k\log(cn/k)=O(K[1+\log(cn/K)])$. Both costs are $O(M[1+\log(n/M)])$, since $D=\Theta(\alpha M)$ and $\alpha\log(1/\alpha)$ is bounded. Constants may depend on the fixed numerical constant $C$. This proves $d\le U_s\le(1+\alpha)d$ with the required probability when $1\le d\le D$.

## Large counts by hashing and pooled tests

Hash every label independently and uniformly to one of $M$ bins and test each bin. Let $Z_t$ denote the number of occupied bins after revealing the first $t$ of the marked labels, in any fixed order. With $a=1-1/M$, $\mu_t=M(1-a^t)$, and $I_t=Z_t-Z_{t-1}$, the conditional expectation $p_t=1-Z_{t-1}/M$ gives

$$
 Z_d-\mu_d=\sum_{t=1}^d a^{d-t}(I_t-p_t).
$$

The summands are martingale differences with absolute value at most one. For each $t$, conditional variance is at most $1-p_t\le(t-1)/M$. The two one-sided Freedman inequalities give

$$
 \Pr(|Z_d-\mu_d|\ge u)\le 2\exp\!\left(-\frac{u^2}{d(d-1)/M+2u/3}\right).
$$

For $d\le 2M$, choose the integer $i\in[0,2M]$ minimizing $|Z_d-\mu_i|$. Consecutive means are separated by $a^{i}\ge 1/16$ in this range for $M\ge2$. Thus an error exceeding $\alpha d$ forces $|Z_d-\mu_d|\ge\alpha d/32$. For $D\le d\le2M$ this tail is at most $2\exp[-c\min(\alpha^2 M,\alpha d)]\le2e^{-L'}$ by the choice of $C$.

It remains to select this hash estimate or the appropriate larger scale. For each $s=M,2M,4M,\ldots$ up to the first $s\ge2n$, choose two independent groups of rows, each including every label with probability $1/s$. The first group has $b=\lceil C_1 L'\rceil$ rows for a sufficiently large constant $C_1$, and the second has $\lceil C_2\alpha^{-2}L'\rceil$ rows. Select the largest $s$ for which at least half the first group reports positive. If no such scale is present, use the hash estimate.

For every $s\ge16d>0$, a row has positive probability at most $d/s$, so the probability of choosing such a scale is at most the sum of $(4d/s)^{b/2}$ over this dyadic tail. The sum is $O(2^{-b})$. For $d\ge2M$ the largest scale $s\le d/2$ lies in $(d/4,d/2]$. Its positive probability is at least $1-e^{-2}$, and it passes the majority test except with probability $e^{-\Omega(b)}$. Thus outside failure probability $2e^{-L'}$, selecting the hash implies $d<2M$, and every selected scale satisfies $s/16\le d\le4s$. The latter upper bound also holds when $d<2M$, since $s\ge M$.

At the independently selected scale, invert the observed negative fraction of the second group by finding the closest mean $(1-1/s)^i$ over integers $0\le i\le4s$. Consecutive means differ by at least $c_0/s$ for an absolute $c_0>0$. Hoeffding's inequality with $d\ge s/16$ bounds the probability of relative error exceeding $\alpha$ by $2e^{-L'}$ for sufficiently large $C_2$. Independence of the second group avoids a union bound over its scales. These rows and the hash use $O(M[1+\log(n/M)])$ queries in total.

Denote the estimate from this procedure by $\widehat d$, and set $U_\ell=\max\{D,\widehat d/(1-\alpha)\}$. Output $\min\{U_s,U_\ell\}$ for nonempty input. When $d\le D$, $U_\ell\ge d$ deterministically and the small-count guarantee applies. When $d>D$, $U_s\ge d$ deterministically and the large-count estimate satisfies $d\le U_\ell\le (1+\alpha)d/(1-\alpha)\le(1+\varepsilon)d$ outside the stated failure events. The total failure is below $\delta$. The cardinality estimate may be real-valued; rounding it down preserves this one-sided guarantee for integer $d$.

The sparse matrices are the classical $(k,g)$-list-disjunct designs. The independent foundations referee checked the splitting scales, query sums, occupancy martingale, cutoff selection and clamped estimator. The proposed new result is their joint parameter bound with the matching multiscale lower bound. [Indyk, Ngo and Rudra](https://dspace.mit.edu/entities/publication/2c26d5c9-0f6a-49ac-9464-6c8da174ab8b) · [Freedman](https://doi.org/10.1214/aop/1176996452)

[BatchUpper.lean](../proofs/BatchUpper.lean) formally checks the exact COMP survivor cardinality from list separation, the Bernoulli-row probability lower bound and the weighted occupancy-martingale identity. The distributional independence, concentration inequalities and asymptotic query accounting are paper steps.
