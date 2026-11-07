/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Probability.Distributions.SetBernoulli
import IndepNumSparserRandomCayleyGraphs.ZMod

/-!
# The independence number of sparser random Cayley sum graphs

The statements of `Challenge.lean`, proved by the results of the library with the same names without
the prime. The definitions `cayleySumGraph'`, `n₀'`, `GreenMorris.n₀'` and `Ramsey.n₀'` are those of
`Challenge.lean`, which agree with `cayleySumGraph`, `n₀`, `GreenMorris.n₀` and `Ramsey.n₀` by
definition.
-/

@[expose] public section

open Real MeasureTheory ProbabilityTheory unitInterval

namespace IndepNumSparserRandomCayleyGraphs

/-- The Cayley sum graph of `A`, which joins distinct `x` and `y` when `x + y ∈ A`. -/
def cayleySumGraph' {G : Type*} [Add G] (A : Set G) : SimpleGraph G :=
  SimpleGraph.fromRel fun x y ↦ x + y ∈ A

/-- The bound `n₀' ε η = exp (2 * exp (exp (10 ^ 4 / min ε 1)) / min η 1)` on `n` in Theorem 1.1. -/
noncomputable def n₀' (ε η : ℝ) : ℝ :=
  exp (2 * exp (exp (10 ^ 4 / min ε 1)) / min η 1)

/-- **Theorem 1.1**. Let `0 < ε` and `0 < η`, let `n` be a prime with `n₀' ε η ≤ n` and let
`log n ^ (-1 / 80) ≤ p ≤ 1 / 2`. Then the Cayley sum graph of a `p`-random subset of `ZMod n` has
independence number between `(2 - ε) * logb (1 / (1 - p)) n` and `(2 + ε) * logb (1 / (1 - p)) n`
with probability at least `1 - η`. -/
theorem le_setBernoulli_real_indepNum_mem_Icc' {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) {n : ℕ}
    (hnprime : n.Prime) (hn : n₀' ε η ≤ n) (p : I) (hp : log n ^ (-(1 / 80) : ℝ) ≤ p)
    (hp2 : (p : ℝ) ≤ 1 / 2) :
    1 - η ≤ setBer((Set.univ : Set (ZMod n)), p).real
      {A | ((cayleySumGraph' A).indepNum : ℝ) ∈
        Set.Icc ((2 - ε) * logb (1 / (1 - p)) n) ((2 + ε) * logb (1 / (1 - p)) n)} :=
  le_setBernoulli_real_indepNum_mem_Icc hε hη hnprime hn p hp hp2

/-- The bound `GreenMorris.n₀' ε η = exp (4 * exp (exp (10 ^ 4 / min ε 1)) / min η 1)` on `n` in the
theorem of Green and Morris. -/
noncomputable def GreenMorris.n₀' (ε η : ℝ) : ℝ :=
  exp (4 * exp (exp (10 ^ 4 / min ε 1)) / min η 1)

/-- **The theorem of Green and Morris**, the sharp form of Green's bound. Let `0 < ε` and `0 < η`
and let `n` be a prime with `GreenMorris.n₀' ε η ≤ n`. Then the Cayley sum graph of a uniformly
random subset of `ZMod n` has clique number and independence number between `(2 - ε) * logb 2 n` and
`(2 + ε) * logb 2 n` with probability at least `1 - η`. -/
theorem le_setBernoulli_real_cliqueNum_mem_Icc_and_indepNum_mem_Icc' {ε η : ℝ} (hε : 0 < ε)
    (hη : 0 < η) {n : ℕ} (hnprime : n.Prime) (hn : GreenMorris.n₀' ε η ≤ n) :
    1 - η ≤ setBer((Set.univ : Set (ZMod n)), (⟨1 / 2, by norm_num, by norm_num⟩ : I)).real
      {A | ((cayleySumGraph' A).cliqueNum : ℝ) ∈
          Set.Icc ((2 - ε) * logb 2 n) ((2 + ε) * logb 2 n) ∧
        ((cayleySumGraph' A).indepNum : ℝ) ∈
          Set.Icc ((2 - ε) * logb 2 n) ((2 + ε) * logb 2 n)} :=
  le_setBernoulli_real_cliqueNum_mem_Icc_and_indepNum_mem_Icc hε hη hnprime hn

/-- The bound `Ramsey.n₀' ε = exp (3 * exp (exp (10 ^ 4 / min ε 1)))` on `n` in the Ramsey corollary
of Green and Morris. -/
noncomputable def Ramsey.n₀' (ε : ℝ) : ℝ :=
  exp (3 * exp (exp (10 ^ 4 / min ε 1)))

/-- **The Ramsey corollary of Green and Morris**, the sharp form of Green's Ramsey bound. Let
`0 < ε` and let `n` be a prime with `Ramsey.n₀' ε ≤ n`. Then some Cayley sum graph on `ZMod n` has
clique number and independence number at most `(2 + ε) * logb 2 n`. -/
theorem exists_cliqueNum_le_and_indepNum_le' {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hnprime : n.Prime)
    (hn : Ramsey.n₀' ε ≤ n) :
    ∃ A : Set (ZMod n), (cayleySumGraph' A).cliqueNum ≤ (2 + ε) * logb 2 n ∧
      (cayleySumGraph' A).indepNum ≤ (2 + ε) * logb 2 n :=
  exists_cliqueNum_le_and_indepNum_le hε hnprime hn

end IndepNumSparserRandomCayleyGraphs
