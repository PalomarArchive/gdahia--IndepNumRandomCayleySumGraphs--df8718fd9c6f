/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import CountingSetsWithSmallSumset.CayleySumGraph
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.Distributions.SetBernoulli
import IndepNumSparserRandomCayleyGraphs.Analysis.ExpExp
import IndepNumSparserRandomCayleyGraphs.CayleySumGraph.Basic
import IndepNumSparserRandomCayleyGraphs.UpperBound.LargeDoubling
import IndepNumSparserRandomCayleyGraphs.UpperBound.MiddleDoubling
import IndepNumSparserRandomCayleyGraphs.UpperBound.SmallDoubling

/-!
# The upper bound on the independence number

Section 8 of Campos, Dahia and Marciano. Let `n` be a prime with
`exp (exp (exp (10 ^ 4 / min ε 1)) / min η 1) ≤ n` and `log n ^ (-1 / 80) ≤ p ≤ 1 / 2`, and write
`L = logb (1 / (1 - p)) n`. With `k = ⌊(2 + min ε 1) * L⌋₊ + 1`, the Cayley sum graph of a
`p`-random set has an independent set of size `k` only if the restricted sumset of some `k`-set
misses the random set. Then `exp (exp (10 ^ 4 / min ε 1)) ≤ k`, `(1 - p) ^ k ≤ n ^ (-(2 + ε))` and
`k ^ (79 / 80) ≤ 6 * log n`, and the sets with small, intermediate and large restricted sumset each
contribute at most `1 / k`.

## Main statements

* `setBernoulli_real_le_indepNum_le`: the bound `3 / k` on the probability of an independent set of
  size `k`.
* `setBernoulli_real_lt_indepNum_le`: the upper bound.
-/

public section

open Finset Real MeasureTheory ProbabilityTheory unitInterval CountingSetsWithSmallSumset

namespace IndepNumSparserRandomCayleyGraphs

/-- If `0 < p ≤ 1 / 2`, then `log n ≤ logb (1 / (1 - p)) n`. -/
private lemma log_le_logb_one_div_one_sub (n : ℕ) {p : ℝ} (hp : 0 < p) (hp2 : p ≤ 1 / 2) :
    log n ≤ logb (1 / (1 - p)) n := by
  have h : 1 < 1 / (1 - p) := (one_lt_div (by linarith)).2 (by linarith)
  refine le_div_self (log_natCast_nonneg n) (log_pos h) ?_
  grw [log_le_sub_one_of_pos (zero_lt_one.trans h), sub_le_iff_le_add, div_le_iff₀ (by linarith)]
  linarith

/-- If `log n ^ (-1 / 80) ≤ p < 1` and `1 ≤ log n`, then `logb (1 / (1 - p)) n ≤ log n ^ (81 / 80)`.
-/
private lemma logb_one_div_one_sub_le_rpow {n : ℕ} {p : ℝ} (hn : 1 ≤ log n)
    (hp : log n ^ (-(1 / 80) : ℝ) ≤ p) (hp1 : p < 1) :
    logb (1 / (1 - p)) n ≤ log n ^ (81 / 80 : ℝ) := by
  have hlam : p ≤ log (1 / (1 - p)) := by
    rw [one_div, log_inv]
    linarith [log_le_sub_one_of_pos (by linarith : 0 < 1 - p)]
  rw [logb, div_le_iff₀ ((rpow_pos_of_pos (by linarith) _).trans_le (hp.trans hlam))]
  calc log n = log n ^ (81 / 80 : ℝ) * log n ^ (-(1 / 80) : ℝ) := by
        rw [← rpow_add (by linarith)]
        norm_num
    _ ≤ log n ^ (81 / 80 : ℝ) * log (1 / (1 - p)) := by grw [hp, hlam]

/-- If `0 < n`, `0 < p`, `p < 1` and `(2 + ε) * logb (1 / (1 - p)) n ≤ k`, then
`(1 - p) ^ k ≤ n ^ (-(2 + ε))`. -/
private lemma pow_le_rpow_neg_of_mul_logb_le {n k : ℕ} {p ε : ℝ} (hn : 0 < n) (hp : 0 < p)
    (hp1 : p < 1) (hk : (2 + ε) * logb (1 / (1 - p)) n ≤ k) :
    (1 - p) ^ k ≤ n ^ (-(2 + ε)) := by
  rw [logb, one_div, log_inv, ← mul_div_assoc,
    div_le_iff₀ (neg_pos.2 (log_neg (by linarith) (by linarith)))] at hk
  rw [← rpow_natCast, rpow_def_of_pos (by linarith), rpow_def_of_pos (by positivity), exp_le_exp]
  linarith

/-- If `log n ^ (-1 / 80) ≤ p < 1`, `1 ≤ log n`, `ε ≤ 1` and
`k ≤ (2 + ε) * logb (1 / (1 - p)) n + 1`, then `k ^ (79 / 80) ≤ 6 * log n`. -/
private lemma rpow_le_six_mul_log_of_le_mul_logb_add_one {n k : ℕ} {p ε : ℝ} (hn : 1 ≤ log n)
    (hp : log n ^ (-(1 / 80) : ℝ) ≤ p) (hp1 : p < 1) (hε1 : ε ≤ 1)
    (hk : k ≤ (2 + ε) * logb (1 / (1 - p)) n + 1) : k ^ (79 / 80 : ℝ) ≤ 6 * log n := by
  have hL := logb_one_div_one_sub_le_rpow hn hp hp1
  have hp0 : 0 ≤ p := (rpow_nonneg (by linarith) _).trans hp
  have hL0 : 0 ≤ logb (1 / (1 - p)) n :=
    div_nonneg (by linarith) (log_nonneg ((one_le_div (by linarith)).2 (by linarith)))
  calc (k : ℝ) ^ (79 / 80 : ℝ) ≤ (4 * log n ^ (81 / 80 : ℝ)) ^ (79 / 80 : ℝ) := by
        gcongr
        nlinarith [one_le_rpow hn (by norm_num : (0 : ℝ) ≤ 81 / 80)]
    _ = 4 ^ (79 / 80 : ℝ) * log n ^ (6399 / 6400 : ℝ) := by
        rw [mul_rpow (by norm_num) (by positivity), ← rpow_mul (by linarith)]
        norm_num
    _ ≤ 4 ^ (1 : ℝ) * log n ^ (1 : ℝ) := by gcongr <;> norm_num [hn]
    _ ≤ 6 * log n := by
        rw [rpow_one, rpow_one]
        linarith

/-- If the Cayley sum graph of `A` has independence number at least `k`, then some `k`-set whose
restricted sumset misses `A` has a restricted sumset of size at most `k ^ (41 / 40)`, between
`k ^ (41 / 40)` and `ε * k ^ 2 / 40`, or at least `ε * k ^ 2 / 40`. -/
private lemma setOf_le_indepNum_subset (n k : ℕ) [NeZero n] (ε : ℝ) :
    {A : Set (ZMod n) | k ≤ (cayleySumGraph A).indepNum} ⊆
      ({A | ∃ X : Finset (ZMod n), #X = k ∧
        #(restrictedSumset X) ≤ (k : ℝ) ^ (41 / 40 : ℝ) ∧
          Disjoint (restrictedSumset X : Set (ZMod n)) A} ∪
      {A | ∃ X : Finset (ZMod n), #X = k ∧
        (k : ℝ) ^ (41 / 40 : ℝ) < #(restrictedSumset X) ∧
          #(restrictedSumset X) < ε * k ^ 2 / 40 ∧
            Disjoint (restrictedSumset X : Set (ZMod n)) A}) ∪
      {A | ∃ X : Finset (ZMod n), #X = k ∧
        ε * k ^ 2 / 40 ≤ #(restrictedSumset X) ∧
          Disjoint (restrictedSumset X : Set (ZMod n)) A} := by
  intro A hA
  obtain ⟨X, hXk, hXA⟩ := le_indepNum_cayleySumGraph_iff.1 hA
  rcases le_or_gt (#(restrictedSumset X) : ℝ) ((k : ℝ) ^ (41 / 40 : ℝ)) with h₁ | h₁
  · left; left
    exact ⟨X, hXk, h₁, hXA⟩
  rcases lt_or_ge (#(restrictedSumset X) : ℝ) (ε * k ^ 2 / 40) with h₂ | h₂
  · left; right
    exact ⟨X, hXk, h₁, h₂, hXA⟩
  · right
    exact ⟨X, hXk, h₂, hXA⟩

/-- Independent sets of size `k`. Let `0 < ε ≤ 1` and `k ≥ exp (exp (10 ^ 4 / ε))`. If `n` is prime,
`(1 - p) ^ k ≤ n ^ (-(2 + ε))` and `k ^ (79 / 80) ≤ 6 * log n`, then the Cayley sum graph of a
`p`-random subset of `ZMod n` has independence number at least `k` with probability at most `3 / k`.
-/
lemma setBernoulli_real_le_indepNum_le {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {k : ℕ}
    (hk : exp (exp (10 ^ 4 / ε)) ≤ k) (n : ℕ) [Fact n.Prime] (p : I)
    (hqk : (1 - p : ℝ) ^ k ≤ n ^ (-(2 + ε))) (hkn : k ^ (79 / 80 : ℝ) ≤ 6 * log n) :
    setBer((Set.univ : Set (ZMod n)), p).real {A | k ≤ (cayleySumGraph A).indepNum} ≤ 3 / k := by
  grw [measureReal_mono (setOf_le_indepNum_subset n k ε), measureReal_union_le,
    measureReal_union_le,
    setBernoulli_real_exists_card_restrictedSumset_le_rpow_le hε hε1 hk n p hqk hkn,
    setBernoulli_real_exists_rpow_lt_card_restrictedSumset_lt_le hε hε1 hk n p hqk hkn,
    setBernoulli_real_exists_mul_sq_le_card_restrictedSumset_le hε hε1 hk n p hqk hkn]
  apply le_of_eq
  ring

/-- The upper bound with `3 / log n` in place of `η`. Let `0 < ε`, let `n` be a prime with
`exp (exp (10 ^ 4 / min ε 1)) ≤ log n` and let `log n ^ (-1 / 80) ≤ p ≤ 1 / 2`. Then the Cayley sum
graph of a `p`-random subset of `ZMod n` has independence number greater than
`(2 + ε) * logb (1 / (1 - p)) n` with probability at most `3 / log n`. -/
private lemma setBernoulli_real_lt_indepNum_le_three_div_log {ε : ℝ} (hε : 0 < ε) {n : ℕ}
    [Fact n.Prime] (hn : exp (exp (10 ^ 4 / min ε 1)) ≤ log n) (p : I)
    (hp : log n ^ (-(1 / 80) : ℝ) ≤ p) (hp2 : (p : ℝ) ≤ 1 / 2) :
    setBer((Set.univ : Set (ZMod n)), p).real
      {A | (2 + ε) * logb (1 / (1 - p)) n < (cayleySumGraph A).indepNum} ≤ 3 / log n := by
  have hε' : 0 < min ε 1 := lt_min hε one_pos
  have hlog : 1 ≤ log n := one_le_of_exp_exp_le hn
  have hL := log_le_logb_one_div_one_sub n ((rpow_pos_of_pos (by linarith) _).trans_le hp) hp2
  set k := ⌊(2 + min ε 1) * logb (1 / (1 - p)) n⌋₊ + 1
  have hkL : (2 + min ε 1) * logb (1 / (1 - p)) n < k := by
    push_cast [k]
    exact Nat.lt_floor_add_one _
  calc _ ≤ setBer((Set.univ : Set (ZMod n)), p).real
        {A : Set (ZMod n) | k ≤ (cayleySumGraph A).indepNum} := by
        refine measureReal_mono ?_ (measure_ne_top _ _)
        intro A hA
        rw [Set.mem_ofPred_eq, Nat.add_one_le_iff, Nat.floor_lt (by nlinarith)]
        exact hA.trans_le' (mul_le_mul_of_nonneg_right (by linarith [min_le_left ε 1])
          (by linarith))
    _ ≤ 3 / k := by
        refine setBernoulli_real_le_indepNum_le hε' (min_le_right _ _) (by nlinarith) n p
          (pow_le_rpow_neg_of_mul_logb_le (Fact.out : n.Prime).pos
            ((rpow_pos_of_pos (by linarith) _).trans_le hp) (by linarith) hkL.le)
          (rpow_le_six_mul_log_of_le_mul_logb_add_one hlog hp (by linarith) (min_le_right ε 1) ?_)
        push_cast [k]
        linarith [Nat.floor_le (by nlinarith : 0 ≤ (2 + min ε 1) * logb (1 / (1 - p)) n)]
    _ ≤ 3 / log n := by
        gcongr
        nlinarith

/-- **Theorem 8.1**, the upper bound on the independence number. Let `0 < ε`, `0 < η`, let `n` be a
prime with `exp (exp (exp (10 ^ 4 / min ε 1)) / min η 1) ≤ n` and let
`log n ^ (-1 / 80) ≤ p ≤ 1 / 2`. Then the Cayley sum graph of a `p`-random subset of `ZMod n` has
independence number greater than `(2 + ε) * logb (1 / (1 - p)) n` with probability at most `η`. -/
lemma setBernoulli_real_lt_indepNum_le {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) {n : ℕ} [Fact n.Prime]
    (hn : exp (exp (exp (10 ^ 4 / min ε 1)) / min η 1) ≤ n) (p : I)
    (hp : log n ^ (-(1 / 80) : ℝ) ≤ p) (hp2 : (p : ℝ) ≤ 1 / 2) :
    setBer((Set.univ : Set (ZMod n)), p).real
      {A | (2 + ε) * logb (1 / (1 - p)) n < (cayleySumGraph A).indepNum} ≤ η := by
  have hE : 3 ≤ exp (exp (10 ^ 4 / min ε 1)) := by
    linarith [add_one_le_exp (10 ^ 4 / min ε 1), add_one_le_exp (exp (10 ^ 4 / min ε 1)),
      le_div_self (by norm_num : (0 : ℝ) ≤ 10 ^ 4) (lt_min hε one_pos) (min_le_right ε 1)]
  have hlog : exp (exp (10 ^ 4 / min ε 1)) / min η 1 ≤ log n :=
    (le_log_iff_exp_le (by exact_mod_cast (Fact.out : n.Prime).pos)).2 hn
  grw [setBernoulli_real_lt_indepNum_le_three_div_log hε
    ((le_div_self (by positivity) (lt_min hη one_pos) (min_le_right η 1)).trans hlog) p hp hp2,
    ← hlog]
  rw [div_div_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith [min_le_left η 1]

end IndepNumSparserRandomCayleyGraphs
