# On the independence number of sparser random Cayley graphs

Lean 4 formalization of the main result of Marcelo Campos, Gabriel Dahia and João Pedro Marciano,
[*On the independence number of sparser random Cayley graphs*](https://arxiv.org/abs/2406.09361v3),
Theorem 1.1: for a prime $n$ and $(\log n)^{-1/80} \le p \le 1/2$, the Cayley sum graph of a
$p$-random subset of $\mathbb{Z}/n\mathbb{Z}$ has independence number $(2 + o(1)) \log_{1/(1-p)} n$
with high probability. For $p = 1/2$ this gives the theorem of Ben Green and Robert Morris,
[*Counting sets with small sumset and applications*](https://arxiv.org/abs/1305.3079), that the
clique number and the independence number of the Cayley sum graph of a uniformly random subset of
$\mathbb{Z}/n\mathbb{Z}$ are $(2 + o(1)) \log_2 n$ with high probability, and its Ramsey
corollary.

The proof of the upper bound uses the deterministic fingerprint argument of Rajko Nenadov,
[*A remark on the independence number of sparse random Cayley sum
graphs*](https://arxiv.org/abs/2503.02100v1), in place of the supersaturation argument of the
paper, with a sharp weak form of Freiman's lemma via few translates, proved by an argument by
ChatGPT 5.5. It builds on four Lake dependencies:
[CountingSetsWithSmallSumset](https://github.com/gdahia/CountingSetsWithSmallSumset) for
restricted sumsets, Cayley sum graphs, Green's count of sets with small restricted sumset and
the probability that a random set contains none of a family of disjoint sets,
[ChangFreimanRuzsa](https://github.com/gdahia/ChangFreimanRuzsa) for Chang's theorem in
$\mathbb{Z}/n\mathbb{Z}$, and
[SumOfSetsInSeveralDimensions](https://github.com/gdahia/SumOfSetsInSeveralDimensions) for
Freiman dimension and Freiman models, and [Tau Ceti](https://github.com/TauCetiProject/TauCeti)
for a bound on the number of distinct pairs of a finite set.

## Results

**Theorem 1** (`IndepNumRandomCayleySumGraphs.indepNum_randomCayleySumGraph_asymptotic_whp'`,
Theorem 1.1 of the paper). Let $\varepsilon, \eta > 0$. If $n$ is a sufficiently large
prime and $(\log n)^{-1/80} \le p \le 1/2$, then

$$\mathbb{P}\Big((2 - \varepsilon) \log_{1/(1-p)} n \le \alpha(\Gamma_{A_p}) \le
(2 + \varepsilon) \log_{1/(1-p)} n\Big) \ge 1 - \eta,$$

where $A_p$ is a $p$-random subset of $\mathbb{Z}/n\mathbb{Z}$, which contains each element
independently with probability $p$, $\Gamma_A$ is the Cayley sum graph of $A$, which joins
distinct $x$ and $y$ when $x + y \in A$, and $\alpha$ is the independence number.

**Theorem 2**
(`IndepNumRandomCayleySumGraphs.clique_and_indepNum_randomCayleySumGraph_asymptotic_whp'`,
the theorem of Green and Morris). Let $\varepsilon, \eta > 0$. If $n$ is a sufficiently large
prime, then

$$\mathbb{P}\Big(\omega(\Gamma_{A_{1/2}}),\ \alpha(\Gamma_{A_{1/2}}) \in
\big[(2 - \varepsilon) \log_2 n,\ (2 + \varepsilon) \log_2 n\big]\Big) \ge 1 - \eta,$$

where $\omega$ is the clique number.

**Theorem 3** (`IndepNumRandomCayleySumGraphs.exists_cayleySumGraph_clique_and_indepNum_le'`, the
Ramsey corollary of Green and Morris). Let $\varepsilon > 0$. If $n$ is a sufficiently large
prime, then some $A \subseteq \mathbb{Z}/n\mathbb{Z}$ satisfies

$$\omega(\Gamma_A) \le (2 + \varepsilon) \log_2 n \quad\text{and}\quad
\alpha(\Gamma_A) \le (2 + \varepsilon) \log_2 n.$$

[Solution.lean](IndepNumRandomCayleySumGraphsPalomar/Solution.lean) proves the statements of
[Challenge.lean](IndepNumRandomCayleySumGraphsPalomar/Challenge.lean).

## Files

| File | Contents |
| --- | --- |
| `IndepNumRandomCayleySumGraphs/Analysis/LogPow.lean` | Powers of logarithms against powers |
| `IndepNumRandomCayleySumGraphs/Analysis/Choose.lean` | Bounds on binomial coefficients |
| `IndepNumRandomCayleySumGraphs/Analysis/Rpow.lean` | Inequalities between real powers and exponentials |
| `IndepNumRandomCayleySumGraphs/Analysis/ExpExp.lean` | Polynomials in $1/\varepsilon$ against $\exp(\exp(10^4/\varepsilon))$ |
| `IndepNumRandomCayleySumGraphs/Finset/Powerset.lean` | Small subsets of a finite set |
| `IndepNumRandomCayleySumGraphs/Probability/RandomSet.lean` | Random subsets of a finite set and the union bound |
| `IndepNumRandomCayleySumGraphs/Probability/SecondMoment.lean` | The second moment method for random subsets |
| `IndepNumRandomCayleySumGraphs/CayleySumGraph/Basic.lean` | Independent sets of Cayley sum graphs |
| `IndepNumRandomCayleySumGraphs/CayleySumGraph/Domination.lean` | Dominating sets of Cayley sum graphs |
| `IndepNumRandomCayleySumGraphs/WeakSidon/Basic.lean` | Weak Sidon sets |
| `IndepNumRandomCayleySumGraphs/SimpleGraph/Partition.lean` | Partitioning a graph into balls |
| `IndepNumRandomCayleySumGraphs/Grid/Basic.lean` | Unit vectors of the integer grid |
| `IndepNumRandomCayleySumGraphs/Grid/L1Ball.lean` | Integer vectors of bounded $\ell^1$ norm |
| `IndepNumRandomCayleySumGraphs/GAP/Count.lean` | The number of proper progressions |
| `IndepNumRandomCayleySumGraphs/Isoperimetry/Basic.lean` | Lower and upper coordinates of points of the grid |
| `IndepNumRandomCayleySumGraphs/Isoperimetry/Codegree.lean` | Sparse adjacent triples |
| `IndepNumRandomCayleySumGraphs/Isoperimetry/Inequality.lean` | The isoperimetric inequality in the grid |
| `IndepNumRandomCayleySumGraphs/Dissociation/Basic.lean` | Dissociated sets and the graph of meeting translates |
| `IndepNumRandomCayleySumGraphs/Dissociation/Dimension.lean` | Dissociated subsets of sets with small sumset |
| `IndepNumRandomCayleySumGraphs/Dissociation/ZMod.lean` | Dissociated subsets of sets with large sumset in $\mathbb{Z}/n\mathbb{Z}$ |
| `IndepNumRandomCayleySumGraphs/Dissociation/Count.lean` | Counting sets by a maximal dissociated subset |
| `IndepNumRandomCayleySumGraphs/FewTranslates/Simplex.lean` | Few translates from a simplex of maximal volume |
| `IndepNumRandomCayleySumGraphs/FewTranslates/Subset.lean` | A subset of the translates with a proportional sumset |
| `IndepNumRandomCayleySumGraphs/FewTranslates/FreimanDim.lean` | Freiman's lemma via few translates |
| `IndepNumRandomCayleySumGraphs/Fingerprint/Robust.lean` | Robust Freiman dimension |
| `IndepNumRandomCayleySumGraphs/Fingerprint/Basic.lean` | Nenadov's fingerprint lemma |
| `IndepNumRandomCayleySumGraphs/LowerBound/SecondMoment.lean` | The second moment bound for weak Sidon sets |
| `IndepNumRandomCayleySumGraphs/LowerBound/ZMod.lean` | The lower bound on the independence number |
| `IndepNumRandomCayleySumGraphs/UpperBound/UnionBound.lean` | The union bound over sumsets |
| `IndepNumRandomCayleySumGraphs/UpperBound/Fingerprints.lean` | The number of fingerprints |
| `IndepNumRandomCayleySumGraphs/UpperBound/SmallSumsetFingerprint.lean` | Fingerprints of sets with small sumset |
| `IndepNumRandomCayleySumGraphs/UpperBound/SmallSumset.lean` | The upper bound for sets with small sumset |
| `IndepNumRandomCayleySumGraphs/UpperBound/IntermediateSumset.lean` | The upper bound for sets with sumset of intermediate size |
| `IndepNumRandomCayleySumGraphs/UpperBound/LargeSumsetCount.lean` | Counting sets with large sumset in $\mathbb{Z}/n\mathbb{Z}$ |
| `IndepNumRandomCayleySumGraphs/UpperBound/LargeSumset.lean` | The upper bound for sets with large sumset |
| `IndepNumRandomCayleySumGraphs/UpperBound/ZMod.lean` | The upper bound on the independence number |
| `IndepNumRandomCayleySumGraphs/ZMod.lean` | Theorems 1 to 3 |
| `IndepNumRandomCayleySumGraphsPalomar/Challenge.lean` | The statements of Theorems 1 to 3 |
| `IndepNumRandomCayleySumGraphsPalomar/Solution.lean` | Their proofs by the library |

[formalization.yaml](formalization.yaml) records the sources, the differences from them, the scope,
and the use of AI coding agents.

## Verification

`Challenge.lean` imports only the Mathlib modules `Mathlib.Analysis.SpecialFunctions.Log.Base`,
`Mathlib.Combinatorics.SimpleGraph.Clique` and `Mathlib.Probability.Distributions.SetBernoulli`.
It defines the Cayley sum graph `cayleySumGraph' A := SimpleGraph.fromRel fun x y ↦ x + y ∈ A` and
the bound `n₀'` on `n` of the three theorems. It states Theorems 1 to 3 as
`indepNum_randomCayleySumGraph_asymptotic_whp'`,
`clique_and_indepNum_randomCayleySumGraph_asymptotic_whp'` and
`exists_cayleySumGraph_clique_and_indepNum_le'` with `sorry`. [comparator.json](comparator.json)
names these theorems, `IndepNumRandomCayleySumGraphsPalomar.Challenge` and
`IndepNumRandomCayleySumGraphsPalomar.Solution` as the modules to compare, no definitions, and
`propext`, `Classical.choice` and `Quot.sound` as the permitted axioms.

## Build

The Lean and Mathlib versions are pinned in `lean-toolchain`, `lakefile.toml` and
`lake-manifest.json`, which also pins the commits of the four dependencies that Lake fetches
from GitHub.

```sh
lake exe cache get
lake build
```

The default build includes the library and the solution. `lake build Challenge` builds the
statements, with the expected `sorry` warnings.

CI also runs `scripts/check-lean-sources.py`, `scripts/validate-formalization.rb` and
`scripts/verify-comparator.sh`. The last one needs Linux with `bwrap`.
