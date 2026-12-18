/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import CountingSetsWithSmallSumset.RestrictedSumset
public import Mathlib.Probability.Distributions.SetBernoulli
import IndepNumRandomCayleySumGraphs.Analysis.ExpExp
import IndepNumRandomCayleySumGraphs.Analysis.Rpow
import IndepNumRandomCayleySumGraphs.UpperBound.LargeSumsetCount
import IndepNumRandomCayleySumGraphs.UpperBound.UnionBound
import Mathlib.Combinatorics.SimpleGraph.Init

/-!
# The upper bound for sets with large sumset

Section 8.3 of Campos, Dahia and Marciano. Let `(1 - p) ^ k ≤ n ^ (-(2 + ε))` and
`k ^ (79 / 80) ≤ 6 * log n`. By Proposition 8.6, at most `n ^ ((2 + ε / 2) * m / k)` sets
`X ⊆ ZMod n` have `k` elements and a restricted sumset of size `m ≥ ε * k ^ 2 / 40`, and each of
them is independent with probability `(1 - p) ^ m ≤ n ^ (-(2 + ε) * m / k)`. Summing over `m`, some
such set is independent with probability at most `n ^ (-(ε ^ 2 / 160) * k)`, hence at most `1 / k`,
if `0 < ε ≤ 1` and `k ≥ exp (exp (10 ^ 4 / ε))`.

## Main statements

* `setBernoulli_real_exists_mul_sq_le_card_restrictedSumset_le_rpow`: the bound
  `n ^ (-(ε ^ 2 / 160) * k)` for sets with restricted sumset of size at least `ε * k ^ 2 / 40`.
* `setBernoulli_real_exists_mul_sq_le_card_restrictedSumset_le`: the bound `1 / k` for the same
  sets.
-/

public section

open Finset Real MeasureTheory ProbabilityTheory unitInterval CountingSetsWithSmallSumset
open scoped Pointwise

namespace IndepNumRandomCayleySumGraphs

/-- A term of the sum over sizes of restricted sumsets: if `1 ≤ n`, `S ≤ n ^ ((2 + ε / 2) * m / k)`,
`q ^ k ≤ n ^ (-(2 + ε))` with `0 ≤ q` and `ε * k ^ 2 / 40 ≤ m`, then
`S * q ^ m ≤ n ^ (-(ε ^ 2 / 80) * k)`. -/
private lemma mul_pow_le_rpow_neg_mul_of_le_rpow {n k m : ℕ} {S q ε : ℝ} (hn : 1 ≤ n) (hk : 0 < k)
    (hε : 0 < ε) (hq : 0 ≤ q) (hS : S ≤ n ^ ((2 + ε / 2) * m / k)) (hqk : q ^ k ≤ n ^ (-(2 + ε)))
    (hm : ε * k ^ 2 / 40 ≤ m) :
    S * q ^ m ≤ (n : ℝ) ^ (-(ε ^ 2 / 80) * k) := by
  have hmk : ε * k / 40 ≤ m / k := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  calc S * q ^ m ≤ (n : ℝ) ^ ((2 + ε / 2) * m / k) * (n : ℝ) ^ (-((2 + ε) * m / k)) := by
        grw [hS, pow_le_rpow_neg_mul_div m hq hk hqk (Nat.cast_nonneg n)]
    _ = (n : ℝ) ^ (-(ε / 2) * (m / k)) := by
        rw [← rpow_add (by positivity)]
        ring_nf
    _ ≤ (n : ℝ) ^ (-(ε ^ 2 / 80) * k) := by
        apply rpow_le_rpow_of_exponent_le (by exact_mod_cast hn)
        nlinarith [mul_le_mul_of_nonneg_left hmk (by positivity : 0 ≤ ε / 2)]

/-- If `0 < ε ≤ 1` and `exp (exp (10 ^ 4 / ε)) ≤ k`, then
`(k ^ 2 + 1) * exp (-(ε ^ 2 / 160) * k) ≤ 1 / k`. -/
private lemma sq_add_one_mul_exp_neg_mul_le_one_div {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {k : ℕ}
    (hk : exp (exp (10 ^ 4 / ε)) ≤ k) :
    (k ^ 2 + 1) * exp (-(ε ^ 2 / 160) * k) ≤ 1 / k := by
  have h := sq_add_one_mul_exp_neg_mul_rpow_le_one_div one_pos (by positivity : 0 < ε ^ 2 / 160)
    (one_le_of_exp_exp_le hk) ?_
  · rwa [rpow_one] at h
  grw [← hk, ← exp_le_exp_exp, (by norm_num : (4 : ℝ) / 1 = (4 : ℕ)), rpow_natCast]
  exact (div_pow_le_exp hε hε1 (j := 8) (c := 2 * 640 ^ 4) (by norm_num) (by norm_num)).trans_eq'
    (by ring)

/-- If `0 < ε ≤ 1`, `exp (exp (10 ^ 4 / ε)) ≤ k` and `k ^ (79 / 80) ≤ 6 * L`, then `1 ≤ L`. -/
private lemma one_le_of_rpow_le_mul_of_exp_exp_le {ε k L : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hk : exp (exp (10 ^ 4 / ε)) ≤ k) (hkL : k ^ (79 / 80 : ℝ) ≤ 6 * L) : 1 ≤ L := by
  have h := mul_rpow_le_rpow_of_exp_exp_le hε hε1 (a := 0) (b := 79 / 80) (c := 6) (by norm_num)
    (by norm_num) (by norm_num) (by linarith) hk
  rw [rpow_zero] at h
  linarith

/-- If `0 < ε ≤ 1`, `exp (exp (10 ^ 4 / ε)) ≤ k`, `0 < x` and `k ^ (79 / 80) ≤ 6 * log x`, then
`(k ^ 2 + 1) * x ^ (-(ε ^ 2 / 160) * k) ≤ 1 / k`. -/
private lemma sq_add_one_mul_rpow_neg_mul_le_one_div {ε x : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {k : ℕ}
    (hk : exp (exp (10 ^ 4 / ε)) ≤ k) (hx : 0 < x) (hkx : k ^ (79 / 80 : ℝ) ≤ 6 * log x) :
    (k ^ 2 + 1) * x ^ (-(ε ^ 2 / 160) * k) ≤ 1 / k := by
  grw [← sq_add_one_mul_exp_neg_mul_le_one_div hε hε1 hk, rpow_def_of_pos hx]
  gcongr _ * exp ?_
  nlinarith [mul_le_mul_of_nonneg_right (one_le_of_rpow_le_mul_of_exp_exp_le hε hε1 hk hkx)
    (by positivity : 0 ≤ ε ^ 2 / 160 * k)]

/-- Sets with large restricted sumset. Let `0 < ε ≤ 1` and `k ≥ exp (exp (10 ^ 4 / ε))`. If `n` is
prime, `(1 - p) ^ k ≤ n ^ (-(2 + ε))` and `k ^ (79 / 80) ≤ 6 * log n`, then with probability at most
`n ^ (-(ε ^ 2 / 160) * k)` the restricted sumset of some `k`-set `X ⊆ ZMod n` with
`ε * k ^ 2 / 40 ≤ #(restrictedSumset X)` misses the `p`-random set. -/
lemma setBernoulli_real_exists_mul_sq_le_card_restrictedSumset_le_rpow {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) {k : ℕ} (hk : exp (exp (10 ^ 4 / ε)) ≤ k) (n : ℕ) [Fact n.Prime] (p : I)
    (hqk : (1 - p : ℝ) ^ k ≤ n ^ (-(2 + ε))) (hkn : k ^ (79 / 80 : ℝ) ≤ 6 * log n) :
    setBer((Set.univ : Set (ZMod n)), p).real {A | ∃ X : Finset (ZMod n), #X = k ∧
      ε * k ^ 2 / 40 ≤ #(restrictedSumset X) ∧
        Disjoint (restrictedSumset X : Set (ZMod n)) A} ≤ (n : ℝ) ^ (-(ε ^ 2 / 160) * k) := by
  have hkL : k ≤ log n ^ (2 - 1 / 2 : ℝ) := by
    norm_num
    refine le_rpow_three_div_two_of_rpow_le ?_ (log_natCast_nonneg n) hkn
    grw [← hk]
    linarith [add_one_le_exp (10 ^ 4 / ε), add_one_le_exp (exp (10 ^ 4 / ε)),
      le_div_self (by norm_num : (0 : ℝ) ≤ 10 ^ 4) hε hε1]
  have hn : (0 : ℝ) < n := by exact_mod_cast (Fact.out : n.Prime).pos
  calc _ ≤ ((k : ℝ) ^ 2 + 1) * (n : ℝ) ^ (-(ε ^ 2 / 80) * k) := by
        apply setBernoulli_real_exists_card_restrictedSumset_disjoint_le p
          (fun m : ℕ ↦ ε * k ^ 2 / 40 ≤ m) (by positivity)
        rintro m - hm
        exact mul_pow_le_rpow_neg_mul_of_le_rpow (Fact.out : n.Prime).one_lt.le
          (by exact_mod_cast one_le_of_exp_exp_le hk) hε (unitInterval.one_sub_nonneg p)
          (card_filter_le_rpow_two_add_mul_div (δ := ε / 4) (η := 1 / 2) (ε := ε / 2)
            (by positivity) (by norm_num) (by positivity)
            ((LargeSumset.k₀_le_exp_exp hε hε1).trans hk) hkL (by linarith)) hqk hm
    _ = ((k : ℝ) ^ 2 + 1) * (n : ℝ) ^ (-(ε ^ 2 / 160) * k) * (n : ℝ) ^ (-(ε ^ 2 / 160) * k) := by
        rw [mul_assoc, ← rpow_add hn]
        ring_nf
    _ ≤ (n : ℝ) ^ (-(ε ^ 2 / 160) * k) := by
        grw [sq_add_one_mul_rpow_neg_mul_le_one_div hε hε1 hk hn hkn]
        exact mul_le_of_le_one_left (by positivity)
          (div_le_one_of_le₀ (one_le_of_exp_exp_le hk) (by positivity))

/-- Sets with large restricted sumset. Let `0 < ε ≤ 1` and `k ≥ exp (exp (10 ^ 4 / ε))`. If `n` is
prime, `(1 - p) ^ k ≤ n ^ (-(2 + ε))` and `k ^ (79 / 80) ≤ 6 * log n`, then with probability at most
`1 / k` the restricted sumset of some `k`-set `X ⊆ ZMod n` with
`ε * k ^ 2 / 40 ≤ #(restrictedSumset X)` misses the `p`-random set. -/
lemma setBernoulli_real_exists_mul_sq_le_card_restrictedSumset_le {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {k : ℕ} (hk : exp (exp (10 ^ 4 / ε)) ≤ k) (n : ℕ) [Fact n.Prime] (p : I)
    (hqk : (1 - p : ℝ) ^ k ≤ n ^ (-(2 + ε))) (hkn : k ^ (79 / 80 : ℝ) ≤ 6 * log n) :
    setBer((Set.univ : Set (ZMod n)), p).real {A | ∃ X : Finset (ZMod n), #X = k ∧
      ε * k ^ 2 / 40 ≤ #(restrictedSumset X) ∧
        Disjoint (restrictedSumset X : Set (ZMod n)) A} ≤ 1 / k := by
  grw [setBernoulli_real_exists_mul_sq_le_card_restrictedSumset_le_rpow hε hε1 hk n p hqk hkn,
    ← sq_add_one_mul_rpow_neg_mul_le_one_div hε hε1 hk
      (by exact_mod_cast (Fact.out : n.Prime).pos) hkn]
  exact le_mul_of_one_le_left (by positivity) (by nlinarith)

end IndepNumRandomCayleySumGraphs
