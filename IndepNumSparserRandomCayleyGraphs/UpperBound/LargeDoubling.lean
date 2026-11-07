/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import CountingSetsWithSmallSumset.RestrictedSumset
public import Mathlib.Probability.Distributions.SetBernoulli
import IndepNumSparserRandomCayleyGraphs.Analysis.ExpExp
import IndepNumSparserRandomCayleyGraphs.Analysis.Rpow
import IndepNumSparserRandomCayleyGraphs.UpperBound.LargeRestrictedSumset
import IndepNumSparserRandomCayleyGraphs.UpperBound.UnionBound
import Mathlib.Combinatorics.SimpleGraph.Init

/-!
# The upper bound for sets with large restricted sumset

Section 8.3 of Campos, Dahia and Marciano. Let `(1 - p) ^ k ≤ n ^ (-(2 + ε))` and
`k ^ (79 / 80) ≤ 6 * log n`. By Proposition 8.6, at most `n ^ ((2 + ε / 2) * m / k)` sets
`X ⊆ ZMod n` have `k` elements and a restricted sumset of size `m ≥ ε * k ^ 2 / 40`, and each of
them is independent with probability `(1 - p) ^ m ≤ n ^ (-(2 + ε) * m / k)`. Summing over `m`, some
such set is independent with probability at most `1 / k` if `0 < ε ≤ 1` and
`k ≥ exp (exp (10 ^ 4 / ε))`.

## Main statements

* `setBernoulli_real_exists_mul_sq_le_card_restrictedSumset_le`: the bound for sets with restricted
  sumset of size at least `ε * k ^ 2 / 40`.
-/

public section

open Finset Real MeasureTheory ProbabilityTheory unitInterval CountingSetsWithSmallSumset
open scoped Pointwise

namespace IndepNumSparserRandomCayleyGraphs

/-- A term of the sum over sizes of restricted sumsets: if `S ≤ n ^ ((2 + ε / 2) * m / k)`,
`q ^ k ≤ n ^ (-(2 + ε))` with `0 ≤ q`, `ε * k ^ 2 / 40 ≤ m` and `k ^ (79 / 80) ≤ 6 * log n`, then
`S * q ^ m ≤ exp (-(ε ^ 2 / 480) * k ^ (159 / 80))`. -/
private lemma mul_pow_le_exp_of_le_rpow {n k m : ℕ} {S q ε : ℝ} (hn : 1 ≤ n) (hk : 0 < k)
    (hε : 0 < ε) (hq : 0 ≤ q) (hS : S ≤ n ^ ((2 + ε / 2) * m / k)) (hqk : q ^ k ≤ n ^ (-(2 + ε)))
    (hm : ε * k ^ 2 / 40 ≤ m) (hkn : k ^ (79 / 80 : ℝ) ≤ 6 * log n) :
    S * q ^ m ≤ exp (-(ε ^ 2 / 480) * k ^ (159 / 80 : ℝ)) := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hmk : ε * k / 40 ≤ m / k := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hsplit : (k : ℝ) ^ (159 / 80 : ℝ) = k * (k : ℝ) ^ (79 / 80 : ℝ) := by
    rw [← rpow_one_add' (by positivity) (by norm_num)]
    norm_num
  calc S * q ^ m ≤ (n : ℝ) ^ ((2 + ε / 2) * m / k) * (n : ℝ) ^ (-((2 + ε) * m / k)) := by
        grw [hS, pow_le_rpow_neg_mul_div m hq hk hqk hn0.le]
    _ = exp (-(ε / 2 * (m / k)) * log n) := by
        rw [← rpow_add hn0, rpow_def_of_pos hn0, mul_comm]
        ring_nf
    _ ≤ exp (-(ε ^ 2 / 480) * (k : ℝ) ^ (159 / 80 : ℝ)) := by
        rw [exp_le_exp, hsplit]
        nlinarith [mul_le_mul_of_nonneg_left hmk (by positivity : 0 ≤ ε / 2 * log n),
          mul_le_mul_of_nonneg_left hkn (by positivity : 0 ≤ ε ^ 2 / 480 * k)]

/-- The threshold of Proposition 8.6 for `δ = ε / 4`, `η = 1 / 2` and `ε / 2` in place of `ε` is at
most `exp (exp (10 ^ 4 / ε))` if `0 < ε ≤ 1`. -/
private lemma max_le_exp_exp {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    max (max (exp ((15 * (32 / min (1 / 2 : ℝ) 1) ^ 4) ^ (8 / min (1 / 2 : ℝ) 1)))
        (max ((32 / (ε / 2) + 4) ^ (4 / min (1 / 2 : ℝ) 1))
          (10464 * (16 / (ε / 2) + 4) ^ 9 * (10 / (ε / 4) + 1) ^ 8)))
      (exp (max (exp ((5760 / (ε / 2 * (ε / 4))) ^ (1 / 3 : ℝ))) (max (8 / (ε / 2) + 2) 6))) ≤
        exp (exp (10 ^ 4 / ε)) := by
  have hx : 10 ^ 4 ≤ 10 ^ 4 / ε := le_div_self (by norm_num) hε hε1
  refine max_le (max_le ?_ (max_le ?_ ?_)) ?_
  · rw [exp_le_exp, (by norm_num : (32 : ℝ) / min (1 / 2) 1 = 64),
      (by norm_num : (8 : ℝ) / min (1 / 2) 1 = (16 : ℕ)), rpow_natCast]
    grw [← hx, ← pow_div_factorial_le_exp (10 ^ 4) (by norm_num) 60]
    norm_num [Nat.factorial]
  · rw [(by norm_num : (4 : ℝ) / min (1 / 2) 1 = (8 : ℕ)), rpow_natCast]
    grw [← exp_le_exp_exp, ← div_pow_le_exp hε hε1 (j := 8) (c := 68 ^ 8) (by norm_num)
      (by norm_num), ← div_pow, div_div_add_le_div hε hε1 (c := 68) (by norm_num) (by norm_num)]
  · grw [← exp_le_exp_exp, ← div_pow_le_exp hε hε1 (j := 17) (c := 10464 * 36 ^ 9 * 41 ^ 8)
      (by norm_num) (by norm_num), div_div_add_le_div hε hε1 (a := 16) (d := 2) (c := 36)
      (by norm_num) (by norm_num), div_div_add_le_div hε hε1 (a := 10) (d := 4) (c := 41)
      (by norm_num) (by norm_num)]
    apply le_of_eq
    field_simp
  · rw [exp_le_exp]
    refine max_le ?_ (max_le ?_ ?_)
    · rw [exp_le_exp, one_div, rpow_inv_le_iff_of_pos (by positivity) (by positivity)
        (by norm_num), rpow_ofNat, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hε1 (sq_nonneg ε)]
    · grw [div_div_add_le_div hε hε1 (a := 8) (d := 2) (c := 18) (by norm_num) (by norm_num)]
      simpa using div_pow_le_exp hε hε1 (j := 1) (c := 18) (by norm_num) (by norm_num)
    · linarith [add_one_le_exp (10 ^ 4 / ε)]

/-- If `0 < ε ≤ 1` and `exp (exp (10 ^ 4 / ε)) ≤ k`, then the at most `k ^ 2 + 1` terms of the sum
over sizes of restricted sumsets, each at most `exp (-(ε ^ 2 / 480) * k ^ (159 / 80))`, sum to at
most `1 / k`. -/
private lemma sq_add_one_mul_exp_neg_sq_le_one_div {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {k : ℕ}
    (hk : exp (exp (10 ^ 4 / ε)) ≤ k) :
    (k ^ 2 + 1) * exp (-(ε ^ 2 / 480) * k ^ (159 / 80 : ℝ)) ≤ 1 / k := by
  refine sq_add_one_mul_exp_neg_mul_rpow_le_one_div (by norm_num) (by positivity)
    (one_le_of_exp_exp_le hk) ?_
  have hb : 4 / (159 / 80 * (ε ^ 2 / 480)) ≤ 1000 / ε ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_pos hε 2]
  grw [← hk, ← exp_le_exp_exp, hb, rpow_le_rpow_of_exponent_le
    ((one_le_div₀ (by positivity)).2 (by nlinarith)) (by norm_num : (4 : ℝ) / (159 / 80) ≤ 3),
    rpow_ofNat]
  exact (div_pow_le_exp hε hε1 (j := 6) (c := 2 * 10 ^ 9) (by norm_num) (by norm_num)).trans_eq'
    (by ring)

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
  have hkL : k ≤ log n ^ (2 - 1 / 2 : ℝ) := by
    norm_num
    refine le_rpow_three_div_two_of_rpow_le ?_ (log_natCast_nonneg n) hkn
    grw [← hk]
    linarith [add_one_le_exp (10 ^ 4 / ε), add_one_le_exp (exp (10 ^ 4 / ε)),
      le_div_self (by norm_num : (0 : ℝ) ≤ 10 ^ 4) hε hε1]
  grw [← sq_add_one_mul_exp_neg_sq_le_one_div hε hε1 hk]
  apply setBernoulli_real_exists_card_restrictedSumset_disjoint_le p
    (fun m : ℕ ↦ ε * k ^ 2 / 40 ≤ m) (exp_pos _).le
  rintro m - hm
  exact mul_pow_le_exp_of_le_rpow (Fact.out : n.Prime).one_lt.le
    (by exact_mod_cast one_le_of_exp_exp_le hk) hε (unitInterval.one_sub_nonneg p)
    (card_filter_le_rpow_two_add_mul_div (δ := ε / 4) (η := 1 / 2) (ε := ε / 2) (by positivity)
      (by norm_num) (by positivity) ((max_le_exp_exp hε hε1).trans hk) hkL (by linarith)) hqk hm
    hkn

end IndepNumSparserRandomCayleyGraphs
