/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import CountingSetsWithSmallSumset.RestrictedSumset
public import Mathlib.Probability.Distributions.SetBernoulli
import IndepNumSparserRandomCayleyGraphs.UpperBound.Basic
import IndepNumSparserRandomCayleyGraphs.ZMod
import Mathlib.Combinatorics.SimpleGraph.Init

/-!
# The upper bound for sets with large restricted sumset

Section 8.3 of Campos, Dahia and Marciano. Let `(1 - p) ^ k ≤ n ^ (-(2 + ε))` and
`k ^ (79 / 80) ≤ 6 * log n`. By Proposition 8.6, at most `n ^ ((2 + ε / 2) * m / k)` sets
`X ⊆ ZMod n` have `k` elements and a restricted sumset of size `m ≥ ε * k ^ 2 / 40`, and each of
them is independent with probability `(1 - p) ^ m ≤ n ^ (-(2 + ε) * m / k)`. Summing over `m`,
some such set is independent with probability at most `1 / k` if `0 < ε ≤ 1` and
`k ≥ exp (exp (10 ^ 4 / ε))`.

## Main statements

* `setBernoulli_real_exists_mul_sq_le_card_restrictedSumset_le`: the bound for sets with
  restricted sumset of size at least `ε * k ^ 2 / 40`.
-/

@[expose] public section

open Finset Real MeasureTheory ProbabilityTheory unitInterval CountingSetsWithSmallSumset
open scoped Pointwise

namespace IndepNumSparserRandomCayleyGraphs

/-- A term of the sum over sizes of restricted sumsets: if `#S ≤ n ^ ((2 + ε / 2) * m / k)`,
`(1 - p) ^ k ≤ n ^ (-(2 + ε))`, `ε * k ^ 2 / 40 ≤ m` and `k ^ (79 / 80) ≤ 6 * log n`, then
`#S * (1 - p) ^ m ≤ exp (-(ε ^ 2 / 480) * k ^ (159 / 80))`. -/
lemma mul_pow_le_exp_of_le_rpow {n k m : ℕ} {S q ε : ℝ} (hn : 1 ≤ n) (hk : 0 < k) (hε : 0 < ε)
    (hq : 0 ≤ q) (hS : S ≤ (n : ℝ) ^ ((2 + ε / 2) * m / k)) (hqk : q ^ k ≤ (n : ℝ) ^ (-(2 + ε)))
    (hm : ε * k ^ 2 / 40 ≤ m) (hkn : (k : ℝ) ^ (79 / 80 : ℝ) ≤ 6 * log n) :
    S * q ^ m ≤ exp (-(ε ^ 2 / 480) * (k : ℝ) ^ (159 / 80 : ℝ)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hlog : 0 ≤ log n := log_nonneg (by exact_mod_cast hn)
  calc S * q ^ m ≤ (n : ℝ) ^ ((2 + ε / 2) * m / k) * (n : ℝ) ^ (-((2 + ε) * m / k)) := by
        exact mul_le_mul hS (pow_le_rpow_neg_mul_div m hq hk hqk hn0.le) (pow_nonneg hq m)
          (by positivity)
    _ = exp (-(ε / 2 * (m / k)) * log n) := by
        rw [← rpow_add hn0, rpow_def_of_pos hn0, mul_comm]
        ring_nf
    _ ≤ exp (-(ε ^ 2 / 480) * (k : ℝ) ^ (159 / 80 : ℝ)) := by
        rw [exp_le_exp]
        have hmk : ε * k / 40 ≤ m / k := by
          rw [le_div_iff₀ hk0]
          linarith
        have hsplit : (k : ℝ) ^ (159 / 80 : ℝ) = k * (k : ℝ) ^ (79 / 80 : ℝ) := by
          rw [← rpow_one_add' hk0.le (by norm_num)]
          norm_num
        rw [hsplit]
        nlinarith [mul_le_mul_of_nonneg_left hmk (by positivity : 0 ≤ ε / 2 * log n),
          mul_le_mul_of_nonneg_left hkn (by positivity : 0 ≤ ε ^ 2 / 480 * k)]

/-- `c / ε ^ j ≤ exp (10 ^ 4 / ε)` if `0 < ε ≤ 1`, `j ≤ 17` and `c ≤ 10 ^ 31`. -/
lemma div_pow_le_exp {ε c : ℝ} {j : ℕ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hj : j ≤ 17)
    (hc : c ≤ 10 ^ 31) : c / ε ^ j ≤ exp (10 ^ 4 / ε) := by
  calc c / ε ^ j ≤ 10 ^ 31 / ε ^ j := by gcongr
    _ ≤ 10 ^ 31 / ε ^ 17 :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_of_le_one hε.le hε1 hj)
    _ ≤ (10 ^ 4 / ε) ^ 17 / (Nat.factorial 17 : ℕ) := by
        rw [div_pow, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        norm_num [Nat.factorial]
        nlinarith [pow_pos hε 17]
    _ ≤ exp (10 ^ 4 / ε) := pow_div_factorial_le_exp (x := 10 ^ 4 / ε) (by positivity) 17

/-- The threshold of Proposition 8.6 for `δ = ε / 4`, `η = 1 / 2` and `ε / 2` in place of `ε`
is at most `exp (exp (10 ^ 4 / ε))` if `0 < ε ≤ 1`. -/
lemma max_le_exp_exp {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    max (max (exp ((15 * (32 / min (1 / 2 : ℝ) 1) ^ 4) ^ (8 / min (1 / 2 : ℝ) 1)))
        (max ((32 / (ε / 2) + 4) ^ (4 / min (1 / 2 : ℝ) 1))
          (10464 * (16 / (ε / 2) + 4) ^ 9 * (10 / (ε / 4) + 1) ^ 8)))
      (exp (max (exp ((5760 / (ε / 2 * (ε / 4))) ^ (1 / 3 : ℝ))) (max (8 / (ε / 2) + 2) 6))) ≤
        exp (exp (10 ^ 4 / ε)) := by
  have hx : 10 ^ 4 ≤ 10 ^ 4 / ε := by
    rw [le_div_iff₀ hε]
    nlinarith
  have hE : exp (10 ^ 4 / ε) ≤ exp (exp (10 ^ 4 / ε)) :=
    exp_le_exp.2 (by linarith [add_one_le_exp (10 ^ 4 / ε)])
  have hlin (a d b c : ℝ) (hb : 0 ≤ b) (h : a * d + b ≤ c) : a / (ε / d) + b ≤ c / ε := by
    rw [div_div_eq_mul_div, div_add' _ _ _ hε.ne', div_le_div_iff_of_pos_right hε]
    nlinarith [mul_le_mul_of_nonneg_left hε1 hb]
  refine max_le (max_le ?_ (max_le ?_ ?_)) ?_
  · rw [exp_le_exp, (by norm_num : (32 : ℝ) / min (1 / 2) 1 = 64),
      (by norm_num : (8 : ℝ) / min (1 / 2) 1 = (16 : ℕ)), rpow_natCast]
    exact le_trans (by norm_num [Nat.factorial])
      ((pow_div_factorial_le_exp (x := 10 ^ 4) (by norm_num) 60).trans (exp_le_exp.2 hx))
  · rw [(by norm_num : (4 : ℝ) / min (1 / 2) 1 = (8 : ℕ)), rpow_natCast]
    refine le_trans ?_ ((div_pow_le_exp hε hε1 (j := 8) (c := 68 ^ 8) (by norm_num)
      (by norm_num)).trans hE)
    rw [← div_pow]
    exact pow_le_pow_left₀ (by positivity) (hlin 32 2 4 68 (by norm_num) (by norm_num)) 8
  · refine le_trans ?_ ((div_pow_le_exp hε hε1 (j := 17) (c := 10464 * 36 ^ 9 * 41 ^ 8)
      (by norm_num) (by norm_num)).trans hE)
    calc 10464 * (16 / (ε / 2) + 4) ^ 9 * (10 / (ε / 4) + 1) ^ 8 ≤
        10464 * (36 / ε) ^ 9 * (41 / ε) ^ 8 := by
          gcongr
          · exact hlin 16 2 4 36 (by norm_num) (by norm_num)
          · exact hlin 10 4 1 41 (by norm_num) (by norm_num)
      _ = 10464 * 36 ^ 9 * 41 ^ 8 / ε ^ 17 := by
          field_simp
  · rw [exp_le_exp]
    refine max_le ?_ (max_le ?_ ?_)
    · refine exp_le_exp.2 ((rpow_le_rpow (by positivity) (?_ : _ ≤ (10 ^ 4 / ε) ^ (3 : ℕ))
        (by norm_num)).trans_eq (by rw [← rpow_natCast, ← rpow_mul (by positivity)]; norm_num))
      rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hε1 (sq_nonneg ε)]
    · refine le_trans ?_ (div_pow_le_exp hε hε1 (j := 1) (c := 18) (by norm_num) (by norm_num))
      rw [pow_one]
      exact hlin 8 2 2 18 (by norm_num) (by norm_num)
    · simpa using div_pow_le_exp hε hε1 (j := 0) (c := 6) (by norm_num) (by norm_num)

/-- **Sets with large restricted sumset**. Let `0 < ε ≤ 1` and `k ≥ exp (exp (10 ^ 4 / ε))`. If
`n` is prime, `(1 - p) ^ k ≤ n ^ (-(2 + ε))` and `k ^ (79 / 80) ≤ 6 * log n`, then with
probability at most `1 / k` the restricted sumset of some `k`-set `X ⊆ ZMod n` with
`ε * k ^ 2 / 40 ≤ #(restrictedSumset X)` misses the `p`-random set. -/
theorem setBernoulli_real_exists_mul_sq_le_card_restrictedSumset_le {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) {k : ℕ} (hk : exp (exp (10 ^ 4 / ε)) ≤ k) :
    ∀ (n : ℕ) [Fact n.Prime] (p : I),
      (1 - p : ℝ) ^ k ≤ (n : ℝ) ^ (-(2 + ε)) → (k : ℝ) ^ (79 / 80 : ℝ) ≤ 6 * log n →
      setBer((Set.univ : Set (ZMod n)), p).real {A | ∃ X : Finset (ZMod n), #X = k ∧
        ε * k ^ 2 / 40 ≤ #(restrictedSumset X) ∧
          Disjoint (restrictedSumset X : Set (ZMod n)) A} ≤ 1 / k := by
  intro n _ p hqk hkn
  have hE : exp (10 ^ 4 / ε) ≤ k :=
    (exp_le_exp.2 (by linarith [add_one_le_exp (10 ^ 4 / ε)])).trans hk
  have hk7 : (7 ^ 4 : ℝ) ≤ k := le_trans
    (by simpa using div_pow_le_exp hε hε1 (j := 0) (c := 7 ^ 4) (by norm_num) (by norm_num)) hE
  have hk0 : (0 : ℝ) < k := by linarith
  have hk₁ : 0 < k := by exact_mod_cast hk0
  have hcount := card_filter_le_rpow_two_add (δ := ε / 4) (η := 1 / 2) (ε := ε / 2)
    (by positivity) (by norm_num) (by positivity) ((max_le_exp_exp hε hε1).trans hk)
  have hexp : (k : ℝ) ^ (3 : ℝ) * exp (-(ε ^ 2 / 480) * (k : ℝ) ^ (159 / 80 : ℝ)) ≤ 1 / 2 := by
    refine rpow_mul_exp_neg_mul_rpow_le (by norm_num) (by norm_num) (by positivity) (by norm_num)
      (le_trans ?_ hE)
    have hb1 : 1 ≤ (3 + 1) / (159 / 80 * (ε ^ 2 / 480)) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [mul_le_mul hε1 hε1 hε.le zero_le_one]
    have hb : (3 + 1) / (159 / 80 * (ε ^ 2 / 480)) ≤ 1000 / ε ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [pow_pos hε 2]
    calc ((3 + 1) / (159 / 80 * (ε ^ 2 / 480))) ^ ((3 + 1 : ℝ) / (159 / 80)) / (1 / 2) ≤
        ((3 + 1) / (159 / 80 * (ε ^ 2 / 480))) ^ 3 / (1 / 2) :=
          div_le_div_of_nonneg_right ((rpow_le_rpow_of_exponent_le hb1
            (by norm_num : (3 + 1 : ℝ) / (159 / 80) ≤ (3 : ℕ))).trans_eq (rpow_natCast _ 3))
            (by norm_num)
      _ ≤ (1000 / ε ^ 2) ^ 3 / (1 / 2) :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hb 3) (by norm_num)
      _ = 2 * 10 ^ 9 / ε ^ 6 := by
          field_simp
          ring
      _ ≤ exp (10 ^ 4 / ε) := div_pow_le_exp hε hε1 (by norm_num) (by norm_num)
  have hn : 1 ≤ n := (Fact.out : n.Prime).one_lt.le
  have hq : (0 : ℝ) ≤ 1 - p := by simp [p.2.2]
  have hkL : (k : ℝ) ≤ log n ^ (2 - 1 / 2 : ℝ) := by
    norm_num
    exact le_rpow_three_div_two_of_rpow_le hk7 (log_nonneg (by exact_mod_cast hn)) hkn
  set 𝒳 : Finset (Finset (ZMod n)) :=
    {X | #X = k ∧ ε * k ^ 2 / 40 ≤ #(restrictedSumset X)} with h𝒳
  set t : Finset ℕ := {m ∈ range (k ^ 2 + 1) | ε * k ^ 2 / 40 ≤ m} with ht
  calc _ ≤ setBer((Set.univ : Set (ZMod n)), p).real
        {A | ∃ X ∈ 𝒳, Disjoint (restrictedSumset X : Set (ZMod n)) A} := by
        refine measureReal_mono ?_
        rintro A ⟨X, hXk, hXm, hXA⟩
        exact ⟨X, by simp [h𝒳, hXk, hXm], hXA⟩
    _ ≤ ∑ X ∈ 𝒳, (1 - p : ℝ) ^ #(restrictedSumset X) :=
        setBernoulli_real_exists_disjoint_restrictedSumset_le p 𝒳
    _ ≤ ∑ m ∈ t, (#(restrictedSumsetCardSets (ZMod n) k m) : ℝ) * (1 - p) ^ m := by
        refine sum_pow_card_restrictedSumset_le hq fun X hX ↦ ?_
        obtain ⟨hXk, hXm⟩ := (mem_filter.1 hX).2
        refine ⟨hXk, mem_filter.2 ⟨mem_range.2 (Nat.lt_succ_of_le ?_), hXm⟩⟩
        calc #(restrictedSumset X) ≤ #(X + X) := card_restrictedSumset_le_card_add X
          _ ≤ #X * #X := card_add_le
          _ = k ^ 2 := by rw [hXk, sq]
    _ ≤ ∑ m ∈ t, exp (-(ε ^ 2 / 480) * (k : ℝ) ^ (159 / 80 : ℝ)) := by
        gcongr with m hm
        have hm' := (mem_filter.1 hm).2
        exact mul_pow_le_exp_of_le_rpow hn hk₁ hε hq (hcount n m hkL (by linarith)) hqk hm' hkn
    _ ≤ (k ^ 2 + 1) * exp (-(ε ^ 2 / 480) * (k : ℝ) ^ (159 / 80 : ℝ)) := by
        rw [sum_const, nsmul_eq_mul]
        gcongr
        exact_mod_cast (card_filter_le _ _).trans (card_range _).le
    _ ≤ 1 / k := by
        rw [le_div_iff₀ hk0]
        have h3 : (k : ℝ) ^ (3 : ℝ) = k ^ 3 := by exact_mod_cast rpow_natCast (k : ℝ) 3
        rw [h3] at hexp
        have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk₁
        nlinarith [exp_pos (-(ε ^ 2 / 480) * (k : ℝ) ^ (159 / 80 : ℝ)),
          mul_le_mul_of_nonneg_right (by nlinarith : (k : ℝ) ^ 2 + 1 ≤ 2 * k ^ 2)
            (exp_pos (-(ε ^ 2 / 480) * (k : ℝ) ^ (159 / 80 : ℝ))).le]

end IndepNumSparserRandomCayleyGraphs
