/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import CountingSetsWithSmallSumset.CayleySumGraph
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.Distributions.SetBernoulli
import IndepNumRandomCayleySumGraphs.Analysis.ExpExp
import IndepNumRandomCayleySumGraphs.LowerBound.ZMod
import IndepNumRandomCayleySumGraphs.Probability.RandomSet
import IndepNumRandomCayleySumGraphs.UpperBound.ZMod

/-!
# The independence number of sparser random Cayley sum graphs

Theorem 1.1 of Campos, Dahia and Marciano, *On the independence number of sparser random Cayley
graphs*, with an explicit bound on `n`: for a prime `n` with `n₀ ε η ≤ n` and
`log n ^ (-1 / 80) ≤ p ≤ 1 / 2`, the Cayley sum graph of a `p`-random subset of `ZMod n` has
independence number between `(2 - ε) * logb (1 / (1 - p)) n` and `(2 + ε) * logb (1 / (1 - p)) n`
with probability at least `1 - η`. With `p = 1 / 2`, the distribution of the random set is invariant
under complements, and the complement of a Cayley sum graph is the Cayley sum graph of the
complement, so the clique number has the same distribution. This gives the theorem of Green and
Morris, the sharp form of Green's bound: for every `0 < ε` and `0 < η` and every large prime `n`,
the clique number and the independence number of the Cayley sum graph of a uniformly random subset
of `ZMod n` lie between `(2 - ε) * logb 2 n` and `(2 + ε) * logb 2 n` with probability at least
`1 - η`. In particular, for large primes `n`, some Cayley sum graph on `ZMod n` has clique number
and independence number at most `(2 + ε) * logb 2 n`.

## Main definitions

* `n₀ ε η`: the bound on `n` in the main statements, with `η = 1` in the Ramsey corollary.

## Main statements

* `indepNum_randomCayleySumGraph_asymptotic_whp`: Theorem 1.1.
* `clique_and_indepNum_randomCayleySumGraph_asymptotic_whp`: the theorem of Green and Morris.
* `exists_cayleySumGraph_clique_and_indepNum_le`: its Ramsey corollary.
-/

public section

open Finset Real MeasureTheory ProbabilityTheory unitInterval CountingSetsWithSmallSumset
  SimpleGraph

namespace IndepNumRandomCayleySumGraphs

section Probability

variable {Ω : Type*} [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {f g : Ω → ℝ} {a b η η₁ η₂ : ℝ}

/-- If `b < f` has probability at most `η`, then `f ≤ b` has probability at least `1 - η`. -/
private lemma one_sub_le_probReal_setOf_apply_le (h : μ.real {ω | b < f ω} ≤ η) :
    1 - η ≤ μ.real {ω | f ω ≤ b} := by
  rw [← compl_compl {ω | f ω ≤ b}, probReal_compl_eq_one_sub .of_discrete, Set.compl_ofPred,
    sub_le_sub_iff_left]
  simpa using h

/-- If `f < a` has probability at most `η`, then `a ≤ f` has probability at least `1 - η`. -/
private lemma one_sub_le_probReal_setOf_le_apply (h : μ.real {ω | f ω < a} ≤ η) :
    1 - η ≤ μ.real {ω | a ≤ f ω} := by
  rw [← compl_compl {ω | a ≤ f ω}, probReal_compl_eq_one_sub .of_discrete, Set.compl_ofPred,
    sub_le_sub_iff_left]
  simpa using h

/-- If `s` and `t` have probabilities at least `1 - η₁` and `1 - η₂`, then `s ∩ t` has probability
at least `1 - (η₁ + η₂)`. -/
private lemma one_sub_add_le_probReal_inter {s t : Set Ω} (hs : 1 - η₁ ≤ μ.real s)
    (ht : 1 - η₂ ≤ μ.real t) : 1 - (η₁ + η₂) ≤ μ.real (s ∩ t) := by
  linarith [measureReal_union_add_inter (μ := μ) (s := s) (.of_discrete : MeasurableSet t),
    measureReal_le_one (μ := μ) (s := s ∪ t)]

/-- If `b < f` and `b < g` have probabilities at most `η₁` and `η₂` with `η₁ + η₂ < 1`, then
`f ω ≤ b` and `g ω ≤ b` for some `ω`. -/
private lemma exists_apply_le_and_apply_le (hf : μ.real {ω | b < f ω} ≤ η₁)
    (hg : μ.real {ω | b < g ω} ≤ η₂) (hη : η₁ + η₂ < 1) : ∃ ω, f ω ≤ b ∧ g ω ≤ b :=
  nonempty_of_measureReal_ne_zero ((sub_pos.2 hη).trans_le (one_sub_add_le_probReal_inter
    (one_sub_le_probReal_setOf_apply_le hf) (one_sub_le_probReal_setOf_apply_le hg))).ne'

end Probability

/-- The bound `n₀ ε η = exp (4 * exp (exp (10 ^ 4 / min ε 1)) / min η 1)` on `n` in Theorem 1.1, in
the theorem of Green and Morris and, with `η = 1`, in its Ramsey corollary. -/
@[expose]
noncomputable def n₀ (ε η : ℝ) : ℝ :=
  exp (4 * exp (exp (10 ^ 4 / min ε 1)) / min η 1)

/-- If `0 < η` and `n₀ ε η ≤ n`, then `exp (exp (exp (10 ^ 4 / min ε 1)) / min (η / 4) 1) ≤ n`, the
bound on `n` of the upper bound for `η / 4`. -/
private lemma exp_exp_exp_div_min_div_four_le {ε η : ℝ} (hη : 0 < η) {n : ℕ} (hn : n₀ ε η ≤ n) :
    exp (exp (exp (10 ^ 4 / min ε 1)) / min (η / 4) 1) ≤ n := by
  grw [← hn, n₀, mul_comm, ← div_div_eq_mul_div, ← min_div_div_right (by norm_num),
    (by norm_num : (1 / 4 : ℝ) ≤ 1)]

/-- If `0 < ε`, `0 < η` and `n₀ ε η ≤ n`, then `exp (10 ^ 4 / (min ε 1 ^ 2 * min (η / 4) 1)) ≤ n`,
the bound on `n` of the lower bound for `η / 4`. -/
private lemma exp_div_sq_mul_min_div_four_le {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) {n : ℕ}
    (hn : n₀ ε η ≤ n) : exp (10 ^ 4 / (min ε 1 ^ 2 * min (η / 4) 1)) ≤ n := by
  grw [← exp_exp_exp_div_min_div_four_le hη hn,
    ← ten_pow_four_div_sq_le_exp_exp (lt_min hε one_pos) (min_le_right ε 1), div_div]

/-- If `0 < ε`, `0 < η` and `n₀ ε η ≤ n`, then `2 ^ 80 ≤ log n`. -/
private lemma two_pow_eighty_le_log {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) {n : ℕ}
    (hn : n₀ ε η ≤ n) : 2 ^ 80 ≤ log n := by
  rw [le_log_iff_exp_le ((exp_pos _).trans_le hn)]
  grw [← exp_exp_exp_div_min_div_four_le hη hn, ← le_div_self (exp_pos _).le
    (by positivity : 0 < min (η / 4) 1) (min_le_right _ _),
    two_pow_eighty_le_exp_exp (lt_min hε one_pos) (min_le_right ε 1)]

/-- If `1 ≤ log n`, then `(log n)⁻¹ ≤ log n ^ (-1 / 80)`. -/
private lemma inv_log_le_rpow_neg_one_div_eighty {n : ℕ} (hlog : 1 ≤ log n) :
    (log n)⁻¹ ≤ log n ^ (-(1 / 80) : ℝ) := by
  rw [← rpow_neg_one]
  exact rpow_le_rpow_of_exponent_le hlog (by norm_num)

/-- Let `0 < ε` and `0 < η`, let `n` be a prime with `n₀ ε η ≤ n` and let
`log n ^ (-1 / 80) ≤ p ≤ 1 / 2`. Then the Cayley sum graph of a `p`-random subset of `ZMod n` has
independence number between `(2 - ε) * logb (1 / (1 - p)) n` and `(2 + ε) * logb (1 / (1 - p)) n`
with probability at least `1 - η / 2`. -/
private lemma one_sub_half_le_setBernoulli_real_indepNum_mem_Icc {ε η : ℝ} (hε : 0 < ε)
    (hη : 0 < η) {n : ℕ} (hnprime : n.Prime) (hn : n₀ ε η ≤ n) (p : I)
    (hp : log n ^ (-(1 / 80) : ℝ) ≤ p) (hp2 : (p : ℝ) ≤ 1 / 2) :
    1 - η / 2 ≤ setBer((Set.univ : Set (ZMod n)), p).real
      {A | ((cayleySumGraph A).indepNum : ℝ) ∈
        Set.Icc ((2 - ε) * logb (1 / (1 - p)) n) ((2 + ε) * logb (1 / (1 - p)) n)} := by
  have : Fact n.Prime := ⟨hnprime⟩
  simp_rw [Set.mem_Icc, Set.ofPred_and]
  rw [(by ring : η / 2 = η / 4 + η / 4)]
  apply one_sub_add_le_probReal_inter
  · apply one_sub_le_probReal_setOf_le_apply
    apply setBernoulli_real_indepNum_lt_mul_logb_le hε (by positivity) _ p _ hp2
    · exact exp_div_sq_mul_min_div_four_le hε hη hn
    · grw [inv_log_le_rpow_neg_one_div_eighty (by linarith [two_pow_eighty_le_log hε hη hn]), hp]
  · apply one_sub_le_probReal_setOf_apply_le
    exact setBernoulli_real_mul_logb_lt_indepNum_le hε (by positivity)
      (exp_exp_exp_div_min_div_four_le hη hn) p hp hp2

/-- **Theorem 1.1**. Let `0 < ε` and `0 < η`, let `n` be a prime with `n₀ ε η ≤ n` and let
`log n ^ (-1 / 80) ≤ p ≤ 1 / 2`. Then the Cayley sum graph of a `p`-random subset of `ZMod n` has
independence number between `(2 - ε) * logb (1 / (1 - p)) n` and `(2 + ε) * logb (1 / (1 - p)) n`
with probability at least `1 - η`. -/
theorem indepNum_randomCayleySumGraph_asymptotic_whp {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) {n : ℕ}
    (hnprime : n.Prime) (hn : n₀ ε η ≤ n) (p : I) (hp : log n ^ (-(1 / 80) : ℝ) ≤ p)
    (hp2 : (p : ℝ) ≤ 1 / 2) :
    1 - η ≤ setBer((Set.univ : Set (ZMod n)), p).real
      {A | ((cayleySumGraph A).indepNum : ℝ) ∈
        Set.Icc ((2 - ε) * logb (1 / (1 - p)) n) ((2 + ε) * logb (1 / (1 - p)) n)} := by
  grw [← one_sub_half_le_setBernoulli_real_indepNum_mem_Icc hε hη hnprime hn p hp hp2,
    half_le_self hη.le]

/-- For `p = 1 / 2`, the distribution of the random set is invariant under complements. -/
private lemma setBernoulli_real_half_preimage_compl {α : Type*} [Finite α] (S : Set (Set α)) :
    setBer((Set.univ : Set α), (⟨1 / 2, by norm_num, by norm_num⟩ : I)).real (compl ⁻¹' S) =
      setBer((Set.univ : Set α), (⟨1 / 2, by norm_num, by norm_num⟩ : I)).real S := by
  classical
  have := Fintype.ofFinite α
  rw [setBernoulli_real_eq_sum_setWeight, setBernoulli_real_eq_sum_setWeight]
  refine sum_nbij' compl compl (by simp) (by simp) (by simp) (by simp) ?_
  intro A _
  simp only [setWeight, card_compl, Nat.sub_sub_self (card_le_univ A)]
  norm_num
  ring

/-- For `p = 1 / 2`, the clique number and the independence number of the Cayley sum graph of the
random set have the same distribution. -/
private lemma setBernoulli_real_half_cliqueNum_mem_eq (n : ℕ) [NeZero n] (S : Set ℝ) :
    setBer((Set.univ : Set (ZMod n)), (⟨1 / 2, by norm_num, by norm_num⟩ : I)).real
        {A | ((cayleySumGraph A).cliqueNum : ℝ) ∈ S} =
      setBer((Set.univ : Set (ZMod n)), (⟨1 / 2, by norm_num, by norm_num⟩ : I)).real
        {A | ((cayleySumGraph A).indepNum : ℝ) ∈ S} := by
  rw [← setBernoulli_real_half_preimage_compl]
  congr 1
  ext A
  simp [← indepNum_compl, compl_cayleySumGraph]

/-- For `p = 1 / 2`, the base `1 / (1 - p)` of the logarithm is `2`. -/
private lemma one_div_one_sub_half :
    (1 : ℝ) / (1 - (⟨1 / 2, by norm_num, by norm_num⟩ : I)) = 2 := by
  norm_num

/-- If `2 ^ 80 ≤ log n`, then `log n ^ (-1 / 80) ≤ 1 / 2`. -/
private lemma rpow_neg_one_div_eighty_le_half {n : ℕ} (hlog : 2 ^ 80 ≤ log n) :
    log n ^ (-(1 / 80) : ℝ) ≤ 1 / 2 := by
  calc log n ^ (-(1 / 80) : ℝ) ≤ (2 ^ 80 : ℝ) ^ (-(1 / 80) : ℝ) :=
        rpow_le_rpow_of_nonpos (by positivity) hlog (by norm_num)
    _ = 1 / 2 := by
        rw [← rpow_natCast, ← rpow_mul (by norm_num)]
        norm_num

/-- **The theorem of Green and Morris**, the sharp form of Green's bound. Let `0 < ε` and `0 < η`
and let `n` be a prime with `n₀ ε η ≤ n`. Then the Cayley sum graph of a uniformly random subset of
`ZMod n` has clique number and independence number between `(2 - ε) * logb 2 n` and
`(2 + ε) * logb 2 n` with probability at least `1 - η`. -/
theorem clique_and_indepNum_randomCayleySumGraph_asymptotic_whp {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η)
    {n : ℕ} (hnprime : n.Prime) (hn : n₀ ε η ≤ n) :
    1 - η ≤ setBer((Set.univ : Set (ZMod n)), (⟨1 / 2, by norm_num, by norm_num⟩ : I)).real
      {A | ((cayleySumGraph A).cliqueNum : ℝ) ∈
          Set.Icc ((2 - ε) * logb 2 n) ((2 + ε) * logb 2 n) ∧
        ((cayleySumGraph A).indepNum : ℝ) ∈
          Set.Icc ((2 - ε) * logb 2 n) ((2 + ε) * logb 2 n)} := by
  have : NeZero n := ⟨hnprime.ne_zero⟩
  have hI := one_sub_half_le_setBernoulli_real_indepNum_mem_Icc hε hη hnprime hn
    ⟨1 / 2, by norm_num, by norm_num⟩
    (rpow_neg_one_div_eighty_le_half (two_pow_eighty_le_log hε hη hn)) le_rfl
  rw [one_div_one_sub_half] at hI
  exact (one_sub_add_le_probReal_inter
    (hI.trans_eq (setBernoulli_real_half_cliqueNum_mem_eq n _).symm) hI).trans' (by linarith)

/-- **The Ramsey corollary of Green and Morris**, the sharp form of Green's Ramsey bound. Let
`0 < ε` and let `n` be a prime with `n₀ ε 1 ≤ n`. Then some Cayley sum graph on `ZMod n` has clique
number and independence number at most `(2 + ε) * logb 2 n`. -/
theorem exists_cayleySumGraph_clique_and_indepNum_le {ε : ℝ} (hε : 0 < ε) {n : ℕ}
    (hnprime : n.Prime) (hn : n₀ ε 1 ≤ n) :
    ∃ A : Set (ZMod n), (cayleySumGraph A).cliqueNum ≤ (2 + ε) * logb 2 n ∧
      (cayleySumGraph A).indepNum ≤ (2 + ε) * logb 2 n := by
  have : Fact n.Prime := ⟨hnprime⟩
  have hI := setBernoulli_real_mul_logb_lt_indepNum_le hε (by norm_num)
    (exp_exp_exp_div_min_div_four_le one_pos hn) ⟨1 / 2, by norm_num, by norm_num⟩
    (rpow_neg_one_div_eighty_le_half (two_pow_eighty_le_log hε one_pos hn)) le_rfl
  rw [one_div_one_sub_half] at hI
  exact exists_apply_le_and_apply_le
    ((setBernoulli_real_half_cliqueNum_mem_eq n (Set.Ioi _)).trans_le hI) hI (by norm_num)

end IndepNumRandomCayleySumGraphs
