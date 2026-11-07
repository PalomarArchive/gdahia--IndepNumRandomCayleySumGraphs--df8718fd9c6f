/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import CountingSetsWithSmallSumset.CayleySumGraph
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.Distributions.SetBernoulli
import IndepNumSparserRandomCayleyGraphs.Probability.RandomSet
import IndepNumSparserRandomCayleyGraphs.UpperBound.LargeDoubling
import IndepNumSparserRandomCayleyGraphs.UpperBound.MiddleDoubling
import IndepNumSparserRandomCayleyGraphs.UpperBound.SmallDoubling

/-!
# The upper bound on the independence number

Section 8 of Campos, Dahia and Marciano. Let `n` be a prime with
`exp (exp (exp (10 ^ 4 / min ε 1)) / min η 1) ≤ n` and `log n ^ (-1 / 80) ≤ p ≤ 1 / 2`, and write
`L = logb (1 / (1 - p)) n`. With `k = ⌊(2 + ε) * L⌋₊ + 1`, the Cayley sum graph of a `p`-random
set has an independent set of size `k` only if the restricted sumset of some `k`-set misses the
random set. Then `exp (exp (10 ^ 4 / min ε 1)) ≤ k`, `(1 - p) ^ k ≤ n ^ (-(2 + ε))` and
`k ^ (79 / 80) ≤ 6 * log n`, and the sets with small, intermediate and large restricted sumset
each contribute at most `1 / k`.

## Main statements

* `setBernoulli_real_lt_indepNum_le`: the upper bound.
-/

@[expose] public section

open Finset Real MeasureTheory ProbabilityTheory unitInterval CountingSetsWithSmallSumset

namespace IndepNumSparserRandomCayleyGraphs

/-- If `k ≥ (2 + ε) * logb (1 / (1 - p)) n` with `0 < p < 1` and `n > 0`, then
`(1 - p) ^ k ≤ n ^ (-(2 + ε))`. -/
lemma pow_le_rpow_neg_of_mul_logb_le {n k : ℕ} {p ε : ℝ} (hn : 0 < n) (hp : 0 < p) (hp1 : p < 1)
    (hk : (2 + ε) * logb (1 / (1 - p)) n ≤ k) : (1 - p) ^ k ≤ (n : ℝ) ^ (-(2 + ε)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hlam : 0 < log (1 / (1 - p)) := log_pos (by rw [lt_div_iff₀ (by linarith)]; linarith)
  rw [logb, ← mul_div_assoc, div_le_iff₀ hlam] at hk
  rw [← rpow_natCast, rpow_def_of_pos (by linarith), rpow_def_of_pos hn0, exp_le_exp]
  rw [one_div, log_inv] at hk
  linarith

/-- If `log n ^ (-1 / 80) ≤ p < 1`, `1 ≤ log n`, `ε ≤ 1` and
`k ≤ (2 + ε) * logb (1 / (1 - p)) n + 1`, then `k ^ (79 / 80) ≤ 6 * log n`. -/
lemma rpow_le_six_mul_log_of_le_mul_logb_add_one {n k : ℕ} {p ε : ℝ} (hn : 1 ≤ log n)
    (hp : log n ^ (-(1 / 80) : ℝ) ≤ p) (hp1 : p < 1) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hk : k ≤ (2 + ε) * logb (1 / (1 - p)) n + 1) :
    (k : ℝ) ^ (79 / 80 : ℝ) ≤ 6 * log n := by
  have hp0 : 0 < p := (rpow_pos_of_pos (by linarith) _).trans_le hp
  have hlamp : p ≤ log (1 / (1 - p)) := by
    rw [one_div, log_inv]
    linarith [log_le_sub_one_of_pos (by linarith : 0 < 1 - p)]
  have hlam0 : 0 < log (1 / (1 - p)) := hp0.trans_le hlamp
  have hL0 : 0 ≤ logb (1 / (1 - p)) n := div_nonneg (by linarith) hlam0.le
  have hL2 : logb (1 / (1 - p)) n ≤ log n ^ (81 / 80 : ℝ) := by
    rw [logb, div_le_iff₀ hlam0]
    calc log n = log n ^ (81 / 80 : ℝ) * log n ^ (-(1 / 80) : ℝ) := by
          rw [← rpow_add (by linarith)]
          norm_num
      _ ≤ log n ^ (81 / 80 : ℝ) * log (1 / (1 - p)) := by gcongr; linarith
  have hk4 : (k : ℝ) ≤ 4 * log n ^ (81 / 80 : ℝ) := by
    nlinarith [one_le_rpow hn (by norm_num : (0 : ℝ) ≤ 81 / 80)]
  calc (k : ℝ) ^ (79 / 80 : ℝ) ≤ (4 * log n ^ (81 / 80 : ℝ)) ^ (79 / 80 : ℝ) := by gcongr
    _ = (4 : ℝ) ^ (79 / 80 : ℝ) * log n ^ (6399 / 6400 : ℝ) := by
        rw [mul_rpow (by norm_num) (by positivity), ← rpow_mul (by linarith)]
        norm_num
    _ ≤ (4 : ℝ) ^ (1 : ℝ) * log n ^ (1 : ℝ) :=
        mul_le_mul (rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
          (rpow_le_rpow_of_exponent_le hn (by norm_num)) (by positivity) (by positivity)
    _ ≤ 6 * log n := by
        rw [rpow_one, rpow_one]
        linarith

/-- An independent set of size `k` in the Cayley sum graph of `A` is a `k`-set whose restricted
sumset misses `A`, and it has small, intermediate or large restricted sumset. -/
lemma setOf_le_indepNum_subset {n k : ℕ} [NeZero n] (ε : ℝ) :
    {A : Set (ZMod n) | k ≤ (cayleySumGraph A).indepNum} ⊆
      ({A | ∃ X : Finset (ZMod n), #X = k ∧
        (#(restrictedSumset X) : ℝ) ≤ (k : ℝ) ^ (41 / 40 : ℝ) ∧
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
  · exact Or.inl (Or.inl ⟨X, hXk, h₁, hXA⟩)
  rcases lt_or_ge (#(restrictedSumset X) : ℝ) (ε * k ^ 2 / 40) with h₂ | h₂
  · exact Or.inl (Or.inr ⟨X, hXk, h₁, h₂, hXA⟩)
  · exact Or.inr ⟨X, hXk, h₂, hXA⟩

/-- **The upper bound on the independence number** (Theorem 8.1). Let `ε, η > 0`, let `n` be a
prime with `exp (exp (exp (10 ^ 4 / min ε 1)) / min η 1) ≤ n` and let
`log n ^ (-1 / 80) ≤ p ≤ 1 / 2`. Then the Cayley sum graph of a `p`-random subset of `ZMod n`
has independence number greater than `(2 + ε) * logb (1 / (1 - p)) n` with probability at most
`η`. -/
theorem setBernoulli_real_lt_indepNum_le {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) {n : ℕ}
    [Fact n.Prime] (hn : exp (exp (exp (10 ^ 4 / min ε 1)) / min η 1) ≤ n) (p : I)
    (hp : log n ^ (-(1 / 80) : ℝ) ≤ p) (hp2 : (p : ℝ) ≤ 1 / 2) :
    setBer((Set.univ : Set (ZMod n)), p).real
      {A | (2 + ε) * logb (1 / (1 - p)) n < (cayleySumGraph A).indepNum} ≤ η := by
  set ε' := min ε 1
  have hε' : 0 < ε' := lt_min hε one_pos
  have hε'1 : ε' ≤ 1 := min_le_right _ _
  have hE : 3 ≤ exp (exp (10 ^ 4 / ε')) := by
    have : 10 ^ 4 ≤ 10 ^ 4 / ε' := le_div_self (by norm_num) hε' hε'1
    linarith [add_one_le_exp (10 ^ 4 / ε'), add_one_le_exp (exp (10 ^ 4 / ε'))]
  set E := exp (exp (10 ^ 4 / ε'))
  have hη' : 0 < min η 1 := lt_min hη one_pos
  have hn0 : 0 < n := (Fact.out : n.Prime).pos
  have hlog : E / min η 1 ≤ log n := by
    rw [le_log_iff_exp_le (by exact_mod_cast hn0)]
    exact hn
  have hEη : E ≤ E / min η 1 := le_div_self (by linarith) hη' (min_le_right _ _)
  have h3η : 3 / η ≤ E / min η 1 := div_le_div₀ (by linarith) hE hη' (min_le_left _ _)
  have hlog1 : 1 ≤ log n := by linarith
  have hp0 : (0 : ℝ) < p := (rpow_pos_of_pos (by linarith) _).trans_le hp
  have hp1 : (p : ℝ) < 1 := by linarith
  have hlam0 : 0 < log (1 / (1 - p)) := log_pos (by rw [lt_div_iff₀ (by linarith)]; linarith)
  have hlam1 : log (1 / (1 - p)) ≤ 1 := by
    have : log (1 / (1 - p)) ≤ log 2 :=
      log_le_log (div_pos one_pos (by linarith)) (by rw [div_le_iff₀ (by linarith)]; linarith)
    linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hL : log n ≤ logb (1 / (1 - p)) n := by
    rw [logb, le_div_iff₀ hlam0]
    nlinarith
  set L := logb (1 / (1 - p)) n
  set k := ⌊(2 + ε') * L⌋₊ + 1
  have hkL : (2 + ε') * L ≤ k := by
    push_cast [k]
    exact (Nat.lt_floor_add_one _).le
  have hkL' : (k : ℝ) ≤ (2 + ε') * L + 1 := by
    push_cast [k]
    linarith [Nat.floor_le (by nlinarith : 0 ≤ (2 + ε') * L)]
  have hk2 : 2 * log n ≤ k := by nlinarith
  have hkE : E ≤ k := by linarith
  have hqk := pow_le_rpow_neg_of_mul_logb_le hn0 hp0 hp1 hkL
  have hkn := rpow_le_six_mul_log_of_le_mul_logb_add_one hlog1 hp hp1 hε' hε'1 hkL'
  have hk0 : (0 : ℝ) < k := by positivity
  calc _ ≤ setBer((Set.univ : Set (ZMod n)), p).real
        {A : Set (ZMod n) | k ≤ (cayleySumGraph A).indepNum} := by
        refine measureReal_mono (fun A (hA : _ < _) ↦ ?_) (measure_ne_top _ _)
        rw [Set.mem_ofPred_eq, Nat.add_one_le_iff, Nat.floor_lt (by nlinarith)]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith [min_le_left ε 1])
          (by linarith)) hA
    _ ≤ 1 / k + 1 / k + 1 / k :=
        (measureReal_mono (setOf_le_indepNum_subset ε') (measure_ne_top _ _)).trans
          ((measureReal_union_le _ _).trans (add_le_add ((measureReal_union_le _ _).trans
            (add_le_add
              (setBernoulli_real_exists_card_restrictedSumset_le_rpow_le hε' hε'1 hkE n p hqk hkn)
              (setBernoulli_real_exists_rpow_lt_card_restrictedSumset_lt_le hε' hε'1 hkE n p hqk
                hkn)))
            (setBernoulli_real_exists_mul_sq_le_card_restrictedSumset_le hε' hε'1 hkE n p hqk hkn)))
    _ ≤ η := by
        have : 3 / η ≤ k := by linarith
        rw [div_le_iff₀ hη] at this
        rw [← add_div, ← add_div, div_le_iff₀ hk0]
        linarith

end IndepNumSparserRandomCayleyGraphs
