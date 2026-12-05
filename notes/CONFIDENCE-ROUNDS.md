# Confidence and intermediate batch counts

Let $B=\varepsilon^{-2}$, $L=\log(1/\delta)$, $A=BL$, and $M=1+\log_+(n/A)$. Assume $0<\varepsilon\le1/32$, $0<\delta\le1/16$. The unrestricted exact-COND-EVAL lower in the foundations stream extends from a deterministic cap to worst-input expected query count. The intermediate-round upper below uses only OR answers. The bounds match in some growing-confidence regimes. The precise general intermediate-round law remains open. [Master-simulation proof](EVAL-ALL-ROUNDS.md) · [Sharp one-batch result](HIGH-CONFIDENCE-BATCH.md)

## An asymmetric cutoff for expected cost

For a putative $r$-batch estimator with worst-input expected cost $Q$, mark overflow and stop immediately before releasing a batch which would put the total above $t=\lceil 16(Q+1)\rceil$. Keep the disjoint-band priors and master simulator from the all-round proof; take only geometric cutoffs with $k\ge C A$ so the cardinality concentration error under either hypothesis is at most $\delta$. For the test at scale $k$, declare *low* only if the estimator finished before overflowing and its numerical estimate is in the designated low range. Under the common low law this event has probability at least $1-2\delta-1/16$ by Markov, uniform over the actual fixed distributions. Under the scale-specific high law its probability is at most $2\delta$. A geometric simulation with transcript discrepancy at most $\delta/4$ at this finite cap therefore retains common-low-to-high KL at least $cL$ for each scale. Overflow and the decoding decision are recoverable from the clipped procedure. The overflow flag is shared by the same master over all candidate scales and changes no branching or cost estimates. In particular it never contributes a constant to the high-law error.

Summing across the $\Theta(M)$ scales and applying the earlier master-width recurrence, together with the fully adaptive precision lower, gives

$$
Q=\Omega\left(\min\left\{n,\; A+\min_{1\le s\le r} s(AM)^{1/s}\right\}\right).
$$

If too few cutoffs remain, the additive $A$ lower bound capped at $n$ suffices. This argument uses a different two-outcome test at each cutoff, which is permitted because their data processing is performed separately on the same master transcript.

## An upper bound from independent permutation minima

For $n\ge A$ put $J=1+\lceil\log_2(n/B)\rceil$, changing either argument by an absolute factor to handle integer endpoints. For any integers $2\le s\le r$, $h\ge1$, and $b\ge2$, there is an $s$-batch OR estimator using

$$
O\left((s-1)hb + A\left[1+J/b^{s-1}+L/h\right]\right)
$$

queries, with absolute constants. The minimum with $n$ singletons and the independently established sharp one-batch rate is always available. This bound is exploratory only in its optimality; the algorithm and proof are elementary.

Draw $h$ independent permutations. In each, let $T$ be the rank of the first marked item and $D=n/T$. An OR query on a permutation prefix compares $T$ to its endpoint exactly; this works for all the adaptively chosen prefix endpoints in a batch. For $d\ge1$, $u\ge2$ an integer, and a universal $C$, the probability that $|\log_2 D-\log_2 d|>u$ is at most $C2^{-u}$. For the upper tail of $D$, the union bound gives $\Pr[T<n/(d2^u)]\le2^{-u}$. For its lower tail, if the proposed rank exceeds $n$ the event is empty; otherwise the probability that the first $\lfloor 2^u n/d\rfloor$ locations contain no mark is at most $\exp[-d\lfloor 2^u n/d\rfloor/n]\le \exp(1-2^u)$. The entire universe can be tested once to handle $d=0$.

Clip $\log_2 D$ and $\log_2 d$ to the same grid of $J+O(1)$ dyadic cells running from $B$ to $n$, with a common overflow cell below $B$. Quantizing and clipping add only a constant to the cell discrepancy. Median-of-$h$ independent cell indices are within $u=C_0(1+L/h)$ cells of the true clipped cell with failure at most $\delta/10$: a failure requires at least $h/2$ individually bad permutations, of probability at most $2^h(C2^{-u+O(1)})^{h/2}$. The comparison procedure never needs to know $d$.

Perform balanced $b$-way ordered search on each permutation cell for $s-1$ rounds. The partitions are common to all permutations, though their visited intervals can differ. The final bucket length is at most $\lceil(J+O(1))/b^{s-1}\rceil$. The bucket of the median can be determined directly from the median of the observed bucket numbers; use the lower middle rank for even $h$. In the last round test all dyadic scales in that bucket padded on either side by $\lceil u\rceil+4$ cells, clipping at the domain boundaries. The padded interval contains the true clipped cell at the stated confidence. Its row design must also answer the sparse overflow case.

At each retained ordinary scale $v\ge B$ prepare two independent groups of pooled tests with inclusion probability $1/v$. Use $O(L)$ coarse rows and $O(BL)$ precision rows. Choose the largest scale whose coarse tests are positive at least half the time, and invert the mean negative probability in its precision rows. As in the sharp one-batch upper, a selected scale $v>16d$ has probability at most $(4d/v)^{cL}$, summable over the dyadic tail, and a scale in $(d/4,d/2]$ passes except with probability $\exp[-c'L]$. For $d\ge2\lceil B\rceil$ the padded interval includes such a scale on the permutation success event, using the additional four end cells. For $d<2\lceil B\rceil$ every selected scale already has $d/v\le 3$. On the good event a selected scale therefore has $v/16\le d\le4v$. The independent precision rows estimate $d$ to error $\varepsilon d$ with conditional failure at most $\delta/10$ by the negative-probability inversion argument in the one-batch proof. No union bound is needed for those precision rows.

When no scale is selected, use a separate occupancy estimate for $d\le2\lceil B\rceil$: issue $CL$ independent hashes, each with $C' B$ bins, and take the median of their constant-success estimates. By the occupancy variance bound, this uses $O(A)$ queries at failure at most $\delta/10$. The hashes may always be included in the last batch. Independent final-round designs and the coarse-screen constants give total failure less than $\delta$. [Sparse occupancy proof](MULTISCALE.md)

For example, with $h=1$ and $b=\lceil(AJ)^{1/s}\rceil$, the upper is $O(s(AJ)^{1/s}+AL)$. This matches the master lower when that search term dominates $AL$ and $s$ is a minimizer. For two rounds and $J$ sufficiently larger than $AL^2$, the sharp rate is $\Theta(\sqrt{AM})$. In smaller ranges multiple permutations can trade first-batch work for a narrower high-confidence interval. The present arguments do not show that the extra confidence-dependent cost of this algorithm is necessary.
