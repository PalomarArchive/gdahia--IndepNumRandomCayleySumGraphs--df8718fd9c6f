/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import CountingSetsWithSmallSumset.CayleySumGraph
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.Distributions.SetBernoulli
import IndepNumSparserRandomCayleyGraphs.LowerBound.ZMod
import IndepNumSparserRandomCayleyGraphs.UpperBound.ZMod

/-!
# The independence number of sparser random Cayley sum graphs

Theorem 1.1 of Campos, Dahia and Marciano, *On the independence number of sparser random Cayley
graphs*, with an explicit bound on `n`: for a prime `n` with
`exp (2 * exp (exp (10 ^ 4 / min ε 1)) / min η 1) ≤ n` and `log n ^ (-1 / 80) ≤ p ≤ 1 / 2`, the
Cayley sum graph of a `p`-random subset of `ZMod n` has independence number between
`(2 - ε) * logb (1 / (1 - p)) n` and `(2 + ε) * logb (1 / (1 - p)) n` with probability at least
`1 - η`. With `p = 1 / 2`, the distribution of the random set is invariant under complements, and
the complement of a Cayley sum graph is the Cayley sum graph of the complement, so the clique
number has the same distribution. This gives the theorem of Green and Morris, the sharp form of
Green's bound: the clique number and the independence number of the Cayley sum graph of a
uniformly random subset of `ZMod n` are `(2 + o(1)) * logb 2 n` with high probability. In
particular, for large primes `n`, some Cayley sum graph on `ZMod n` has clique number and
independence number at most `(2 + ε) * logb 2 n`.

## Main statements

* `le_setBernoulli_real_indepNum_mem_Icc`: Theorem 1.1.
* `le_setBernoulli_real_cliqueNum_mem_Icc_and_indepNum_mem_Icc`: the theorem of Green and
  Morris.
* `exists_cliqueNum_le_and_indepNum_le`: its Ramsey corollary.
-/

@[expose] public section

open Finset Real MeasureTheory ProbabilityTheory unitInterval CountingSetsWithSmallSumset
  SimpleGraph

namespace IndepNumSparserRandomCayleyGraphs

/-- If `0 < ε ≤ 1`, then `10 ^ 4 / ε ^ 2` and `2 ^ 80` are at most `exp (exp (10 ^ 4 / ε))`. -/
lemma le_exp_exp_ten_pow_four_div {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    10 ^ 4 / ε ^ 2 ≤ exp (exp (10 ^ 4 / ε)) ∧ 2 ^ 80 ≤ exp (exp (10 ^ 4 / ε)) := by
  set y := 10 ^ 4 / ε with hy
  have hy4 : 10 ^ 4 ≤ y := le_div_self (by norm_num) hε hε1
  have hy2 : y ^ 2 / 2 ≤ exp y := by
    simpa using Real.pow_div_factorial_le_exp (x := y) (by linarith) 2
  have hee : exp y ≤ exp (exp y) := by linarith [add_one_le_exp (exp y)]
  refine ⟨?_, ?_⟩
  · calc 10 ^ 4 / ε ^ 2 = y ^ 2 / 10 ^ 4 := by rw [hy]; field_simp
      _ ≤ y ^ 2 / 2 := by gcongr; norm_num
      _ ≤ exp (exp y) := hy2.trans hee
  · calc (2 : ℝ) ^ 80 ≤ exp 1 ^ 80 := by gcongr; linarith [add_one_le_exp (1 : ℝ)]
      _ = exp 80 := by rw [← exp_nat_mul]; norm_num
      _ ≤ exp (exp y) := exp_le_exp.2 (by linarith [add_one_le_exp y])

/-- The bound `exp (c * exp (exp (10 ^ 4 / min ε 1)) / min η 1) ≤ n`, for `c ≥ 1`, gives the
bounds on `n` of the upper and of the lower bound with `η / c` in place of `η`, and
`2 ^ 80 ≤ log n`. -/
lemma le_of_exp_mul_exp_exp_div_le {ε η c : ℝ} (hε : 0 < ε) (hη : 0 < η) (hc : 1 ≤ c) {n : ℕ}
    (hn : exp (c * exp (exp (10 ^ 4 / min ε 1)) / min η 1) ≤ n) :
    exp (exp (exp (10 ^ 4 / min ε 1)) / min (η / c) 1) ≤ n ∧
      exp (10 ^ 4 / (min ε 1 ^ 2 * min (η / c) 1)) ≤ n ∧ 2 ^ 80 ≤ log n := by
  obtain ⟨h₁, h₂⟩ := le_exp_exp_ten_pow_four_div (lt_min hε one_pos) (min_le_right ε 1)
  set E := exp (exp (10 ^ 4 / min ε 1))
  have hη' : 0 < min η 1 := lt_min hη one_pos
  have hm : min η 1 / c ≤ min (η / c) 1 :=
    le_min (div_le_div_of_nonneg_right (min_le_left _ _) (by linarith))
      ((div_le_one (by linarith)).2 ((min_le_right _ _).trans hc))
  have hm0 : 0 < min (η / c) 1 := lt_min (by positivity) one_pos
  have hE : E / min (η / c) 1 ≤ c * E / min η 1 := by
    calc E / min (η / c) 1 ≤ E / (min η 1 / c) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hm
      _ = c * E / min η 1 := by field_simp
  refine ⟨(exp_le_exp.2 hE).trans hn, (exp_le_exp.2 ?_).trans hn, ?_⟩
  · rw [← div_div]
    exact (div_le_div_of_nonneg_right h₁ hm0.le).trans hE
  · have hlog : c * E / min η 1 ≤ log n := by
      rw [le_log_iff_exp_le ((exp_pos _).trans_le hn)]
      exact hn
    have : E ≤ c * E / min η 1 := by
      rw [le_div_iff₀ hη']
      nlinarith [min_le_right η 1]
    linarith

/-- **Theorem 1.1**. Let `ε, η > 0`, let `n` be a prime with
`exp (2 * exp (exp (10 ^ 4 / min ε 1)) / min η 1) ≤ n` and let `log n ^ (-1 / 80) ≤ p ≤ 1 / 2`.
Then the Cayley sum graph of a `p`-random subset of `ZMod n` has independence number between
`(2 - ε) * logb (1 / (1 - p)) n` and `(2 + ε) * logb (1 / (1 - p)) n` with probability at least
`1 - η`. -/
theorem le_setBernoulli_real_indepNum_mem_Icc {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) {n : ℕ}
    [Fact n.Prime] (hn : exp (2 * exp (exp (10 ^ 4 / min ε 1)) / min η 1) ≤ n) (p : I)
    (hp : log n ^ (-(1 / 80) : ℝ) ≤ p) (hp2 : (p : ℝ) ≤ 1 / 2) :
    1 - η ≤ setBer((Set.univ : Set (ZMod n)), p).real
      {A | ((cayleySumGraph A).indepNum : ℝ) ∈
        Set.Icc ((2 - ε) * logb (1 / (1 - p)) n) ((2 + ε) * logb (1 / (1 - p)) n)} := by
  obtain ⟨hup, hlo, hlog⟩ := le_of_exp_mul_exp_exp_div_le hε hη one_le_two hn
  have : NeZero n := ⟨(Fact.out : n.Prime).ne_zero⟩
  have hp' : (log n)⁻¹ ≤ p := by
    refine le_trans ?_ hp
    rw [← rpow_neg_one]
    exact rpow_le_rpow_of_exponent_le (le_trans (by norm_num) hlog) (by norm_num)
  have hcover : Set.univ ⊆ {A : Set (ZMod n) | ((cayleySumGraph A).indepNum : ℝ) ∈
      Set.Icc ((2 - ε) * logb (1 / (1 - p)) n) ((2 + ε) * logb (1 / (1 - p)) n)} ∪
      {A | ((cayleySumGraph A).indepNum : ℝ) < (2 - ε) * logb (1 / (1 - p)) n} ∪
      {A | (2 + ε) * logb (1 / (1 - p)) n < (cayleySumGraph A).indepNum} := by
    intro A _
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_Icc]
    by_cases h₁ : ((cayleySumGraph A).indepNum : ℝ) < (2 - ε) * logb (1 / (1 - p)) n
    · exact Or.inl (Or.inr h₁)
    by_cases h₂ : (2 + ε) * logb (1 / (1 - p)) n < (cayleySumGraph A).indepNum
    · exact Or.inr h₂
    exact Or.inl (Or.inl ⟨not_lt.1 h₁, not_lt.1 h₂⟩)
  have := (measureReal_mono (μ := setBer((Set.univ : Set (ZMod n)), p)) hcover
    (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans
    (add_le_add (measureReal_union_le _ _) le_rfl))
  rw [probReal_univ] at this
  linarith [setBernoulli_real_indepNum_lt_mul_logb_le hε (half_pos hη) hlo p hp' hp2,
    setBernoulli_real_lt_indepNum_le hε (half_pos hη) hup p hp hp2]

/-- For `p = 1 / 2`, the distribution of the random set is invariant under complements. -/
lemma setBernoulli_real_half_preimage_compl {α : Type*} [Finite α] (S : Set (Set α)) :
    setBer((Set.univ : Set α), (⟨1 / 2, by norm_num, by norm_num⟩ : I)).real (compl ⁻¹' S) =
      setBer((Set.univ : Set α), (⟨1 / 2, by norm_num, by norm_num⟩ : I)).real S := by
  classical
  have := Fintype.ofFinite α
  rw [setBernoulli_real_eq_sum_setWeight, setBernoulli_real_eq_sum_setWeight]
  refine sum_nbij' compl compl (by simp) (by simp) (by simp) (by simp) fun A _ ↦ ?_
  simp only [setWeight, card_compl, Nat.sub_sub_self (card_le_univ A)]
  norm_num
  ring

/-- If `2 ^ 80 ≤ log n`, then `log n ^ (-1 / 80) ≤ 1 / 2`. -/
lemma rpow_neg_one_div_eighty_le_half {n : ℕ} (hlog : 2 ^ 80 ≤ log n) :
    log n ^ (-(1 / 80) : ℝ) ≤ 1 / 2 := by
  calc log n ^ (-(1 / 80) : ℝ) ≤ (2 ^ 80 : ℝ) ^ (-(1 / 80) : ℝ) :=
        rpow_le_rpow_of_nonpos (by positivity) hlog (by norm_num)
    _ = 1 / 2 := by
        rw [← rpow_natCast, ← rpow_mul (by norm_num)]
        norm_num

/-- **The theorem of Green and Morris**, the sharp form of Green's bound. Let `ε, η > 0` and let
`n` be a prime with `exp (4 * exp (exp (10 ^ 4 / min ε 1)) / min η 1) ≤ n`. Then the Cayley sum
graph of a uniformly random subset of `ZMod n` has clique number and independence number between
`(2 - ε) * logb 2 n` and `(2 + ε) * logb 2 n` with probability at least `1 - η`. -/
theorem le_setBernoulli_real_cliqueNum_mem_Icc_and_indepNum_mem_Icc {ε η : ℝ} (hε : 0 < ε)
    (hη : 0 < η) {n : ℕ} (hn : n.Prime)
    (hN : exp (4 * exp (exp (10 ^ 4 / min ε 1)) / min η 1) ≤ n) :
    1 - η ≤ setBer((Set.univ : Set (ZMod n)), (⟨1 / 2, by norm_num, by norm_num⟩ : I)).real
      {A | ((cayleySumGraph A).cliqueNum : ℝ) ∈
          Set.Icc ((2 - ε) * logb 2 n) ((2 + ε) * logb 2 n) ∧
        ((cayleySumGraph A).indepNum : ℝ) ∈
          Set.Icc ((2 - ε) * logb 2 n) ((2 + ε) * logb 2 n)} := by
  obtain ⟨hup, hlo, hlog⟩ := le_of_exp_mul_exp_exp_div_le hε hη (by norm_num : (1 : ℝ) ≤ 4) hN
  have : Fact n.Prime := ⟨hn⟩
  have : NeZero n := ⟨hn.ne_zero⟩
  set p : I := ⟨1 / 2, by norm_num, by norm_num⟩
  set a := (2 - ε) * logb 2 n
  set b := (2 + ε) * logb 2 n
  have hp' : (log n)⁻¹ ≤ (p : ℝ) := by
    calc (log n)⁻¹ ≤ ((2 : ℝ) ^ 80)⁻¹ := inv_anti₀ (by positivity) hlog
      _ ≤ (p : ℝ) := by norm_num [p]
  have h2 : (1 : ℝ) / (1 - p) = 2 := by norm_num [p]
  have hp2 : (p : ℝ) ≤ 1 / 2 := by norm_num [p]
  have hI₁ := setBernoulli_real_indepNum_lt_mul_logb_le hε (by positivity) hlo p hp' hp2
  have hI₂ := setBernoulli_real_lt_indepNum_le hε (by positivity) hup p
    (rpow_neg_one_div_eighty_le_half hlog) hp2
  rw [h2] at hI₁ hI₂
  have hC₁ : setBer((Set.univ : Set (ZMod n)), p).real
      {A | ((cayleySumGraph A).cliqueNum : ℝ) < a} ≤ η / 4 := by
    refine le_of_eq_of_le ?_ hI₁
    rw [← setBernoulli_real_half_preimage_compl]
    congr with A
    simp [a, ← indepNum_compl, compl_cayleySumGraph]
  have hC₂ : setBer((Set.univ : Set (ZMod n)), p).real
      {A | b < (cayleySumGraph A).cliqueNum} ≤ η / 4 := by
    refine le_of_eq_of_le ?_ hI₂
    rw [← setBernoulli_real_half_preimage_compl]
    congr with A
    simp [b, ← indepNum_compl, compl_cayleySumGraph]
  have hcover : Set.univ ⊆
      {A : Set (ZMod n) | ((cayleySumGraph A).cliqueNum : ℝ) ∈ Set.Icc a b ∧
        ((cayleySumGraph A).indepNum : ℝ) ∈ Set.Icc a b} ∪
      {A | ((cayleySumGraph A).indepNum : ℝ) < a} ∪ {A | b < (cayleySumGraph A).indepNum} ∪
      {A | ((cayleySumGraph A).cliqueNum : ℝ) < a} ∪ {A | b < (cayleySumGraph A).cliqueNum} := by
    intro A _
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_Icc]
    by_cases h₁ : ((cayleySumGraph A).indepNum : ℝ) < a
    · exact Or.inl (Or.inl (Or.inl (Or.inr h₁)))
    by_cases h₂ : b < ((cayleySumGraph A).indepNum : ℝ)
    · exact Or.inl (Or.inl (Or.inr h₂))
    by_cases h₃ : ((cayleySumGraph A).cliqueNum : ℝ) < a
    · exact Or.inl (Or.inr h₃)
    by_cases h₄ : b < ((cayleySumGraph A).cliqueNum : ℝ)
    · exact Or.inr h₄
    exact Or.inl (Or.inl (Or.inl (Or.inl
      ⟨⟨not_lt.1 h₃, not_lt.1 h₄⟩, ⟨not_lt.1 h₁, not_lt.1 h₂⟩⟩)))
  have := (measureReal_mono (μ := setBer((Set.univ : Set (ZMod n)), p)) hcover
    (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans (add_le_add
      ((measureReal_union_le _ _).trans (add_le_add ((measureReal_union_le _ _).trans
        (add_le_add (measureReal_union_le _ _) le_rfl)) le_rfl)) le_rfl))
  rw [probReal_univ] at this
  linarith

/-- **The Ramsey corollary of Green and Morris**, the sharp form of Green's Ramsey bound. Let
`ε > 0` and let `n` be a prime with `exp (3 * exp (exp (10 ^ 4 / min ε 1))) ≤ n`. Then some
Cayley sum graph on `ZMod n` has clique number and independence number at most
`(2 + ε) * logb 2 n`. -/
theorem exists_cliqueNum_le_and_indepNum_le {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : n.Prime)
    (hN : exp (3 * exp (exp (10 ^ 4 / min ε 1))) ≤ n) : ∃ A : Set (ZMod n),
      ((cayleySumGraph A).cliqueNum : ℝ) ≤ (2 + ε) * logb 2 n ∧
        ((cayleySumGraph A).indepNum : ℝ) ≤ (2 + ε) * logb 2 n := by
  obtain ⟨hup, -, hlog⟩ := le_of_exp_mul_exp_exp_div_le hε one_pos (by norm_num : (1 : ℝ) ≤ 3)
    (by rwa [min_self, div_one])
  have : Fact n.Prime := ⟨hn⟩
  set p : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have h2 : (1 : ℝ) / (1 - p) = 2 := by norm_num [p]
  have hB := setBernoulli_real_lt_indepNum_le hε (by norm_num) hup p
    (rpow_neg_one_div_eighty_le_half hlog) (by norm_num [p])
  rw [h2] at hB
  have hC : setBer((Set.univ : Set (ZMod n)), p).real
      {A | (2 + ε) * logb 2 n < (cayleySumGraph A).cliqueNum} ≤ 1 / 3 := by
    refine le_of_eq_of_le ?_ hB
    rw [← setBernoulli_real_half_preimage_compl]
    congr with A
    simp [← indepNum_compl, compl_cayleySumGraph]
  by_contra! h
  have hcover : Set.univ ⊆ {A : Set (ZMod n) | (2 + ε) * logb 2 n < (cayleySumGraph A).cliqueNum} ∪
      {A | (2 + ε) * logb 2 n < (cayleySumGraph A).indepNum} := by
    intro A _
    by_contra! hA
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hA
    exact (h A hA.1).not_ge hA.2
  have := (measureReal_mono (μ := setBer((Set.univ : Set (ZMod n)), p)) hcover
    (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  rw [probReal_univ] at this
  linarith

end IndepNumSparserRandomCayleyGraphs
