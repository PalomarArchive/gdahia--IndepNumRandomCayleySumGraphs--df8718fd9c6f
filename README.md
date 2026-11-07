# On the independence number of sparser random Cayley graphs

Lean 4 formalization of the main result of Marcelo Campos, Gabriel Dahia and João Pedro Marciano,
[*On the independence number of sparser random Cayley graphs*](https://arxiv.org/abs/2406.09361v3),
Theorem 1.1, with an explicit bound on how large $n$ must be: for a prime $n$ and
$(\log n)^{-1/80} \le p \le 1/2$, the Cayley sum graph of a $p$-random subset of
$\mathbb{Z}/n\mathbb{Z}$ has independence number $(2 + o(1)) \log_{1/(1-p)} n$ with high
probability. For $p = 1/2$ this gives the theorem of Ben Green and Robert Morris,
[*Counting sets with small sumset and applications*](https://arxiv.org/abs/1305.3079), that the
clique number and the independence number of the Cayley sum graph of a uniformly random subset of
$\mathbb{Z}/n\mathbb{Z}$ are $(2 + o(1)) \log_2 n$ with high probability, and its Ramsey
corollary.

The proof of the upper bound uses the deterministic fingerprint argument of Rajko Nenadov,
[*A remark on the independence number of sparse random Cayley sum
graphs*](https://arxiv.org/abs/2503.02100v1), in place of the supersaturation argument of the
paper, with a sharp weak form of Freiman's lemma via few translates from an unpublished note
written by ChatGPT 5.5. It builds on three Lake dependencies:
[CountingSetsWithSmallSumset](https://github.com/gdahia/CountingSetsWithSmallSumset) for
restricted sumsets, Cayley sum graphs and Green's count of sets with small restricted sumset,
[ChangFreimanRuzsa](https://github.com/gdahia/ChangFreimanRuzsa) for Chang's theorem in
$\mathbb{Z}/n\mathbb{Z}$, and
[SumOfSetsInSeveralDimensions](https://github.com/gdahia/SumOfSetsInSeveralDimensions) for
Freiman dimension and Freiman models.

## Results

**Theorem 1** (`IndepNumSparserRandomCayleyGraphs.le_setBernoulli_real_indepNum_mem_Icc'`,
Theorem 1.1 of the paper). Let $\varepsilon, \eta > 0$. If $n$ is a prime with
$n \ge n_0(\varepsilon, \eta)$ and $(\log n)^{-1/80} \le p \le 1/2$, then

$$\mathbb{P}\Big((2 - \varepsilon) \log_{1/(1-p)} n \le \alpha(\Gamma_{A_p}) \le
(2 + \varepsilon) \log_{1/(1-p)} n\Big) \ge 1 - \eta,$$

where $n_0(\varepsilon, \eta) = \exp(2E / \eta')$ (`n₀' ε η`), $\varepsilon' = \min(\varepsilon, 1)$,
$\eta' = \min(\eta, 1)$, $E = \exp(\exp(10^4 / \varepsilon'))$, $A_p$ is the $p$-random subset of
$\mathbb{Z}/n\mathbb{Z}$, which contains each element independently with probability $p$
(`setBer(Set.univ, p)`), $\Gamma_A$ is the Cayley sum graph of $A$, which joins distinct $x$ and
$y$ when $x + y \in A$ (`cayleySumGraph' A`), and $\alpha$ is the independence number.

**Theorem 2**
(`IndepNumSparserRandomCayleyGraphs.le_setBernoulli_real_cliqueNum_mem_Icc_and_indepNum_mem_Icc'`,
the theorem of Green and Morris). Let $\varepsilon, \eta > 0$. If $n$ is a prime with
$n \ge n_0^{\mathrm{GM}}(\varepsilon, \eta)$, then

$$\mathbb{P}\Big(\omega(\Gamma_{A_{1/2}}),\ \alpha(\Gamma_{A_{1/2}}) \in
\big[(2 - \varepsilon) \log_2 n,\ (2 + \varepsilon) \log_2 n\big]\Big) \ge 1 - \eta,$$

where $n_0^{\mathrm{GM}}(\varepsilon, \eta) = \exp(4E / \eta')$ (`GreenMorris.n₀' ε η`) and
$\omega$ is the clique number.

**Theorem 3** (`IndepNumSparserRandomCayleyGraphs.exists_cliqueNum_le_and_indepNum_le'`, the
Ramsey corollary of Green and Morris). Let $\varepsilon > 0$. If $n$ is a prime with
$n \ge n_0^{\mathrm{R}}(\varepsilon)$, then some $A \subseteq \mathbb{Z}/n\mathbb{Z}$ satisfies

$$\omega(\Gamma_A) \le (2 + \varepsilon) \log_2 n \quad\text{and}\quad
\alpha(\Gamma_A) \le (2 + \varepsilon) \log_2 n,$$

where $n_0^{\mathrm{R}}(\varepsilon) = \exp(3E)$ (`Ramsey.n₀' ε`).

Theorem 1.1 of the paper assumes only $p \ge (\log n)^{-1/80}$ and asserts the conclusion for
$n$ large enough. Some upper bound on $p$ is needed: at $p = 1$ the graph is complete, so
$\alpha = 1$, while $\log_{1/(1-p)} n = 0$. Green and Morris state Theorem 2 for the clique
number.

[Solution.lean](IndepNumSparserRandomCayleyGraphsPalomar/Solution.lean) proves the statements of
[Challenge.lean](IndepNumSparserRandomCayleyGraphsPalomar/Challenge.lean) by the library theorems
of the same names without the prime.

## Files

| File | Contents |
| --- | --- |
| `IndepNumSparserRandomCayleyGraphs/Analysis/LogPow.lean` | Powers of logarithms against powers |
| `IndepNumSparserRandomCayleyGraphs/Analysis/Choose.lean` | Bounds on binomial coefficients |
| `IndepNumSparserRandomCayleyGraphs/Analysis/Quadratic.lean` | A quadratic inequality |
| `IndepNumSparserRandomCayleyGraphs/Analysis/Rpow.lean` | Inequalities between real powers and exponentials |
| `IndepNumSparserRandomCayleyGraphs/Analysis/ExpExp.lean` | Polynomials in $1/\varepsilon$ against $\exp(\exp(10^4/\varepsilon))$ |
| `IndepNumSparserRandomCayleyGraphs/Finset/Powerset.lean` | Small subsets of a finite set |
| `IndepNumSparserRandomCayleyGraphs/Probability/RandomSet.lean` | Random subsets of a finite set and the union bound |
| `IndepNumSparserRandomCayleyGraphs/Probability/SecondMoment.lean` | The second moment method for random subsets |
| `IndepNumSparserRandomCayleyGraphs/CayleySumGraph/Basic.lean` | Independent sets of Cayley sum graphs |
| `IndepNumSparserRandomCayleyGraphs/CayleySumGraph/Domination.lean` | Dominating sets of Cayley sum graphs |
| `IndepNumSparserRandomCayleyGraphs/WeakSidon/Basic.lean` | Weak Sidon sets |
| `IndepNumSparserRandomCayleyGraphs/SimpleGraph/Partition.lean` | Partitioning a graph into balls |
| `IndepNumSparserRandomCayleyGraphs/Grid/Basic.lean` | Unit vectors of the integer grid |
| `IndepNumSparserRandomCayleyGraphs/Grid/L1Ball.lean` | Integer vectors of bounded $\ell^1$ norm |
| `IndepNumSparserRandomCayleyGraphs/GAP/Count.lean` | The number of proper progressions |
| `IndepNumSparserRandomCayleyGraphs/Isoperimetry/Basic.lean` | Lower and upper coordinates of points of the grid |
| `IndepNumSparserRandomCayleyGraphs/Isoperimetry/Codegree.lean` | Sparse adjacent triples |
| `IndepNumSparserRandomCayleyGraphs/Isoperimetry/Inequality.lean` | The isoperimetric inequality in the grid |
| `IndepNumSparserRandomCayleyGraphs/Dissociation/Basic.lean` | Dissociated sets and the graph of meeting translates |
| `IndepNumSparserRandomCayleyGraphs/Dissociation/Dimension.lean` | Dissociated subsets of sets with small sumset |
| `IndepNumSparserRandomCayleyGraphs/Dissociation/ZMod.lean` | Dissociated subsets of sets with large restricted sumset in $\mathbb{Z}/n\mathbb{Z}$ |
| `IndepNumSparserRandomCayleyGraphs/Dissociation/Count.lean` | Counting sets by a maximal dissociated subset |
| `IndepNumSparserRandomCayleyGraphs/FewTranslates/Simplex.lean` | Few translates from a simplex of maximal volume |
| `IndepNumSparserRandomCayleyGraphs/FewTranslates/Subset.lean` | A subset of the translates with a proportional sumset |
| `IndepNumSparserRandomCayleyGraphs/FewTranslates/FreimanDim.lean` | Freiman's lemma via few translates |
| `IndepNumSparserRandomCayleyGraphs/Fingerprint/Robust.lean` | Robust Freiman dimension |
| `IndepNumSparserRandomCayleyGraphs/Fingerprint/Basic.lean` | Nenadov's fingerprint lemma |
| `IndepNumSparserRandomCayleyGraphs/LowerBound/ZMod.lean` | The lower bound on the independence number, by the second moment method |
| `IndepNumSparserRandomCayleyGraphs/UpperBound/UnionBound.lean` | The union bound over restricted sumsets |
| `IndepNumSparserRandomCayleyGraphs/UpperBound/Fingerprints.lean` | The number of fingerprints |
| `IndepNumSparserRandomCayleyGraphs/UpperBound/Structure.lean` | Fingerprints of sets with small restricted sumset |
| `IndepNumSparserRandomCayleyGraphs/UpperBound/SmallDoubling.lean` | The upper bound for sets with small restricted sumset |
| `IndepNumSparserRandomCayleyGraphs/UpperBound/MiddleDoubling.lean` | The upper bound for sets with restricted sumset of intermediate size |
| `IndepNumSparserRandomCayleyGraphs/UpperBound/LargeRestrictedSumset.lean` | Counting sets with large restricted sumset in $\mathbb{Z}/n\mathbb{Z}$ |
| `IndepNumSparserRandomCayleyGraphs/UpperBound/LargeDoubling.lean` | The upper bound for sets with large restricted sumset |
| `IndepNumSparserRandomCayleyGraphs/UpperBound/ZMod.lean` | The upper bound on the independence number |
| `IndepNumSparserRandomCayleyGraphs/ZMod.lean` | Theorems 1 to 3 |
| `IndepNumSparserRandomCayleyGraphsPalomar/Challenge.lean` | The statements of Theorems 1 to 3 |
| `IndepNumSparserRandomCayleyGraphsPalomar/Solution.lean` | Their proofs by the library |

[formalization.yaml](formalization.yaml) records the sources, the differences from them, the scope,
and the use of AI coding agents.

## Verification

`Challenge.lean` imports only the Mathlib modules `Mathlib.Analysis.SpecialFunctions.Log.Base`,
`Mathlib.Combinatorics.SimpleGraph.Clique` and `Mathlib.Probability.Distributions.SetBernoulli`.
It defines the Cayley sum graph `cayleySumGraph' A := SimpleGraph.fromRel fun x y ↦ x + y ∈ A` and
the bounds `n₀'`, `GreenMorris.n₀'` and `Ramsey.n₀'` on `n`, which `Solution.lean` repeats and
which agree with the library's `cayleySumGraph`, `n₀`, `GreenMorris.n₀` and `Ramsey.n₀` by
definition. It states Theorems 1 to 3 as `le_setBernoulli_real_indepNum_mem_Icc'`,
`le_setBernoulli_real_cliqueNum_mem_Icc_and_indepNum_mem_Icc'` and
`exists_cliqueNum_le_and_indepNum_le'` with `sorry`. [comparator.json](comparator.json) names these
theorems, `IndepNumSparserRandomCayleyGraphsPalomar.Challenge` and
`IndepNumSparserRandomCayleyGraphsPalomar.Solution` as the modules to compare, no definitions,
and `propext`, `Classical.choice` and `Quot.sound` as the permitted axioms.

## Build

The Lean and Mathlib versions are pinned in `lean-toolchain`, `lakefile.toml` and
`lake-manifest.json`, which also pins the commits of the three dependencies that Lake fetches
from GitHub.

```sh
lake exe cache get
lake build
```

The default build includes the library and the solution. `lake build Challenge` builds the
statements, with the expected `sorry` warnings.

CI also runs `scripts/check-lean-sources.py`, `scripts/validate-formalization.rb` and
`scripts/verify-comparator.sh`. The last one needs Linux with `bwrap`.
