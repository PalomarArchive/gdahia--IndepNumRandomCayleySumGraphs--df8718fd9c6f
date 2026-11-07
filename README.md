# On the independence number of sparser random Cayley graphs

Lean 4 formalization of the main result of Marcelo Campos, Gabriel Dahia and João Pedro Marciano,
[*On the independence number of sparser random Cayley graphs*](https://arxiv.org/abs/2406.09361v3).
For a prime $n$ and $(\log n)^{-1/80} \le p \le 1/2$, the Cayley sum graph of a $p$-random
subset of $\mathbb{Z}/n\mathbb{Z}$ has independence number $(2 + o(1)) \log_{1/(1-p)} n$ with high
probability, with an explicit bound on how large $n$ must be. For $p = 1/2$ this gives the
theorem of Green and Morris, [*Counting sets with small sumset and
applications*](https://arxiv.org/abs/1305.3079), the sharp form of Green's bound with constant
160: the Cayley sum graph of a uniformly random subset of
$\mathbb{Z}/n\mathbb{Z}$ has clique number and independence number $(2 + o(1)) \log_2 n$ with
high probability. In particular, some Cayley sum graph on $\mathbb{Z}/n\mathbb{Z}$ has clique
number and independence number at most $(2 + o(1)) \log_2 n$.

The proof follows the paper, with three changes.

- Freiman's lemma via few translates is the sharp weak version proved in
  [sharp-weak-freiman-via-few-translates.tex](sharp-weak-freiman-via-few-translates.tex): a finite
  set $A$ of affine dimension $r \ge 1$ has a subset $T$ with
  $\left\lvert T \right\rvert \le r + 1$ and
  $\left\lvert A + T \right\rvert \ge (r + 2) \left\lvert A \right\rvert / 2$. The formalization
  proves it with a simplex of maximal volume.
- The fingerprints of sets with small restricted sumset come from the deterministic argument of
  Nenadov, [*A remark on the independence number of sparse random Cayley sum
  graphs*](https://arxiv.org/abs/2503.02100v1), instead of the supersaturation result of the paper.
- The sets with large restricted sumset are counted by Proposition 8.6 with the exponent
  $(2 + \varepsilon) m / k$, proved in an earlier stage from Appendix B.

The dependencies provide the following.

- [CountingSetsWithSmallSumset](https://github.com/gdahia/CountingSetsWithSmallSumset), the
  formalization of Green's *Counting sets with small sumset, and the clique number of random
  Cayley graphs*, provides the restricted sumset, Cayley sum graphs, and Green's count of sets
  with small restricted sumset (Proposition 8.5).
- [ChangFreimanRuzsa](https://github.com/gdahia/ChangFreimanRuzsa) provides Chang's theorem in
  $\mathbb{Z}/n\mathbb{Z}$ with a proper progression of dimension at most the Freiman dimension
  (Corollary 8.4).
- [SumOfSetsInSeveralDimensions](https://github.com/gdahia/SumOfSetsInSeveralDimensions) provides
  Freiman dimension, Freiman models and Freiman's lemma.

## Results

The results are numbered as in version 3 of the arXiv preprint. For a finite set $X$ in an
abelian group, $X \mathbin{\hat{+}} X = \lbrace x + y : x, y \in X,\ x \ne y \rbrace$ is its
restricted sumset (`restrictedSumset X`). The Cayley sum graph $\Gamma_A$ of
$A \subseteq \mathbb{Z}/n\mathbb{Z}$ joins distinct $x$ and $y$ when $x + y \in A$
(`cayleySumGraph' A`, defined as `SimpleGraph.fromRel fun x y ↦ x + y ∈ A`). $A_p$ is the
$p$-random subset of $\mathbb{Z}/n\mathbb{Z}$, which contains each element independently with
probability $p$ (`setBer(Set.univ, p)`).

In the bounds on $n$ below, $\varepsilon' = \min(\varepsilon, 1)$, $\eta' = \min(\eta, 1)$ and
$E = \exp(\exp(10^4 / \varepsilon'))$.

**Theorem 1** (`le_setBernoulli_real_indepNum_mem_Icc'`, Theorem 1.1). Let
$\varepsilon, \eta > 0$, let $n \ge \exp(2E / \eta')$ be prime and let
$(\log n)^{-1/80} \le p \le 1/2$. Then

$$\mathbb{P}\Big((2 - \varepsilon) \log_{1/(1-p)} n \le \alpha(\Gamma_{A_p}) \le
(2 + \varepsilon) \log_{1/(1-p)} n\Big) \ge 1 - \eta.$$

**Theorem 2** (`le_setBernoulli_real_cliqueNum_mem_Icc_and_indepNum_mem_Icc'`, Green and
Morris). Let $\varepsilon, \eta > 0$ and let $n \ge \exp(4E / \eta')$ be prime. Then

$$\mathbb{P}\Big(\omega(\Gamma_{A_{1/2}}),\ \alpha(\Gamma_{A_{1/2}}) \in
\big[(2 - \varepsilon) \log_2 n,\ (2 + \varepsilon) \log_2 n\big]\Big) \ge 1 - \eta.$$

**Theorem 3** (`exists_cliqueNum_le_and_indepNum_le'`, Green and Morris). Let
$\varepsilon > 0$ and let $n \ge \exp(3E)$ be prime. Then there is
$A \subseteq \mathbb{Z}/n\mathbb{Z}$ with $\omega(\Gamma_A) \le (2 + \varepsilon) \log_2 n$ and
$\alpha(\Gamma_A) \le (2 + \varepsilon) \log_2 n$.

Theorem 1.1 of the paper assumes only $p \ge (\log n)^{-1/80}$ and asserts the conclusion for
$n$ large enough. The upper bound $p \le 1/2$ is the assumption of its lower bound, Theorem 9.1,
and the statement fails without some upper bound on $p$: at $p = 1$ the graph is complete, so
$\alpha = 1$, while $\log_{1/(1-p)} n = 0$. Green and Morris state Theorem 2 for the clique
number; the uniform random set has the same distribution as its complement, so the two numbers
have the same distribution.

The library also proves the following.

| Result | Lean name |
| --- | --- |
| Theorem 8.1, the upper bound, for $n \ge \exp(E / \eta')$ | `setBernoulli_real_lt_indepNum_le` |
| Theorem 9.1, the lower bound, for $(\log n)^{-1} \le p \le 1/2$ | `setBernoulli_real_indepNum_lt_mul_logb_le` |
| Theorem 9.1, for $n^{-\varepsilon'/40} \le p \le 1/2$ | `setBernoulli_real_indepNum_lt_mul_logb_le_of_rpow_neg_le` |
| Proposition 8.6 | `card_filter_le_rpow_two_add_add` |
| Proposition 8.6, with exponent $(2 + \varepsilon) m / k$ | `card_filter_le_rpow_two_add` |
| Sharp weak Freiman lemma via few translates | `exists_subset_card_le_and_add_two_mul_card_le_two_mul_card_add_of_freimanDim_eq` |
| Proposition 8.3 | `exists_subset_hasRobustFreimanDim` |
| Nenadov's fingerprint lemma | `exists_subset_card_le_and_mul_card_le_two_mul_card_add_self` |
| Proposition 8.5, in the form used | `card_restrictedSumsetCardSets_zmod_le_rpow` |
| Section 8.1, the sets in $\mathcal{X}_1$ | `setBernoulli_real_exists_card_restrictedSumset_le_rpow_le` |
| Section 8.2, the sets in $\mathcal{X}_2$ | `setBernoulli_real_exists_rpow_lt_card_restrictedSumset_lt_le` |
| Section 8.3, the sets in $\mathcal{X}_3$ | `setBernoulli_real_exists_mul_sq_le_card_restrictedSumset_le` |
| Definition B.1 | `IsMDissociated` |
| Lemma B.2 | `card_le_of_isMDissociated`, with the bound $(2 + \varepsilon) m / k$ |
| Lemma B.2, deterministic form | `half_sub_mul_card_mul_le_card_add` |
| Observation B.3 | `exists_sum_abs_le_of_walk` |
| Lemma B.4 | `exists_card_mul_sq_le_and_center_eq_of_adj`, stated with centers |
| Observation B.5 | `card_image_add_unitVectors_le`, as a bound on sumsets |
| Proposition B.6 | `half_sub_mul_card_le_card_add_unitVectors` |
| Lemma B.7 | `card_l1Ball_le_four_mul_pow`, for $d \ge 1$ |

[formalization.yaml](formalization.yaml) lists the differences from the paper.

Proposition 8.6 bounds by $n^{(2 + \delta + \varepsilon) m / k}$, for $k$ above an explicit
threshold depending on $\delta$, $\eta$ and $\varepsilon$, the number of sets
$X \subseteq \mathbb{Z}/n\mathbb{Z}$ with $\left\lvert X \right\rvert = k$ and
$\left\lvert X \mathbin{\hat{+}} X \right\rvert = m$, if $n$ is prime,
$k \le (\log n)^{2 - \eta}$ and $m \ge \delta k^2 / 10$. The paper states it for sufficiently
small $\delta$, for the subfamily $\mathcal{X}\_3^{(m)}$ of these sets, and with exponent
$(2 + \delta + o(1)) m / k$; the proof gives the exponent $(2 + \varepsilon) m / k$, which the
upper bound uses.

[Challenge.lean](IndepNumSparserRandomCayleyGraphsPalomar/Challenge.lean) contains Theorems 1
to 3, under the library names with a prime and with `sorry` placeholders.
[Solution.lean](IndepNumSparserRandomCayleyGraphsPalomar/Solution.lean) proves each statement by
the library theorem without the prime. The library and the solution contain no `sorry`, and the
theorems depend on no axioms other than `propext`, `Classical.choice` and `Quot.sound`.

## Files

| Files in `IndepNumSparserRandomCayleyGraphs/` | Contents |
| --- | --- |
| `IndepNum.lean` | Theorem 1.1, the theorem of Green and Morris and its Ramsey corollary |
| `Probability/RandomSet.lean` | The random set, union bounds and independent sets of Cayley sum graphs |
| `LowerBound/ZMod.lean` | Theorem 9.1, by the second moment method |
| `UpperBound/ZMod.lean` | Theorem 8.1 |
| `UpperBound/Basic.lean` | The union bound over restricted sumsets and explicit estimates |
| `UpperBound/SmallDoubling.lean` | Section 8.1 |
| `UpperBound/Structure.lean` | Fingerprints of sets with small restricted sumset |
| `UpperBound/Fingerprints.lean` | The number of fingerprints |
| `UpperBound/MiddleDoubling.lean` | Section 8.2 and Proposition 8.5 |
| `UpperBound/LargeDoubling.lean` | Section 8.3 |
| `FewTranslates/Simplex.lean` | The sharp weak Freiman lemma via few translates in $\mathbb{R}^r$ |
| `FewTranslates/Subset.lean` | Choosing few translates that keep a proportion of a sumset |
| `FewTranslates/FreimanDim.lean` | Freiman's lemma via few translates, by Freiman dimension |
| `Fingerprint/Robust.lean` | Robust Freiman dimension, Proposition 8.3 |
| `Fingerprint/Basic.lean` | Nenadov's fingerprint lemma |
| `GAP/Count.lean` | The number of proper progressions |
| `Grid/Basic.lean` | Unit vectors of the integer grid |
| `Grid/L1Ball.lean` | Integer vectors of bounded $\ell^1$ norm, Lemma B.7 |
| `SimpleGraph/Partition.lean` | Partitioning a graph into balls, Lemma B.4 |
| `Analysis/LogPow.lean` | Powers of logarithms against powers |
| `Isoperimetry/Basic.lean` | Lower and upper coordinates of points of the grid |
| `Isoperimetry/Codegree.lean` | Sparse adjacent triples |
| `Isoperimetry/Inequality.lean` | Proposition B.6 |
| `Dissociation/Basic.lean` | Definition B.1, Observations B.3 and B.5 |
| `Dissociation/Dimension.lean` | The deterministic form of Lemma B.2 |
| `Dissociation/ZMod.lean` | Lemma B.2 |
| `Dissociation/Count.lean` | Counting sets by a maximal dissociated subset |
| `ZMod.lean` | Proposition 8.6 |

`paper/` holds the LaTeX source of the paper.

## Build

The Lean and Mathlib versions and the commits of the dependencies are pinned in
`lean-toolchain`, `lakefile.toml` and `lake-manifest.json`.

```sh
lake exe cache get
lake build
```

The default build includes the library and the solution. `lake build Challenge` builds the
challenge; its three `sorry` warnings are expected.

## Verification

`Challenge.lean` imports only the Mathlib modules `Mathlib.Analysis.SpecialFunctions.Log.Base`,
`Mathlib.Combinatorics.SimpleGraph.Clique` and `Mathlib.Probability.Distributions.SetBernoulli`
and makes one definition, `cayleySumGraph'`, the Cayley sum graph
`SimpleGraph.fromRel fun x y ↦ x + y ∈ A`. It states the three theorems above with `sorry`.
`Solution.lean` repeats the definition verbatim; it agrees with the library's `cayleySumGraph`
by definition. The definition is complete rather than a hole, so it is not listed under
`definition_names`. [comparator.json](comparator.json) names the three theorems,
`IndepNumSparserRandomCayleyGraphsPalomar.Challenge` and
`IndepNumSparserRandomCayleyGraphsPalomar.Solution` as the modules to compare, and `propext`,
`Classical.choice` and `Quot.sound` as the permitted axioms. The two modules sit in
`IndepNumSparserRandomCayleyGraphsPalomar/` rather than at the root, so that they do not clash
with the `Challenge` and `Solution` modules of the projects this one requires.

CI also runs `scripts/check-lean-sources.py`, `scripts/validate-formalization.rb` and
`scripts/verify-comparator.sh`. The last one needs Linux with `bwrap`.
