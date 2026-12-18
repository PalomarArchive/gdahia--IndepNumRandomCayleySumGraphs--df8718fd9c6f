/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import CountingSetsWithSmallSumset.CayleySumGraph
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.Distributions.SetBernoulli
import IndepNumRandomCayleySumGraphs.Analysis.Choose
import IndepNumRandomCayleySumGraphs.LowerBound.SecondMoment
import Mathlib.Data.Nat.Choose.Cast

/-!
# The lower bound for the independence number

Theorem 9.1 of Campos, Dahia and Marciano: if `exp (10 ^ 4 / (min ε 1 ^ 2 * min η 1)) ≤ n`,
`(log n)⁻¹ ≤ p` and `p ≤ 1 / 2`, then the Cayley sum graph of a `p`-random subset of `ZMod n` has
independence number at least `(2 - ε) * logb (1 / (1 - p)) n` with probability at least `1 - η`. The
proof is a second moment computation for the number of independent weak Sidon `k`-sets, for the
`p`-random subset of a finite abelian group.

The second moment bound of `LowerBound/SecondMoment.lean` applies with
`k = ⌈(2 - ε) * logb (1 / (1 - p)) n⌉₊`.

## Main statements

* `setBernoulli_real_indepNum_lt_mul_logb_le`: Theorem 9.1 for `(log n)⁻¹ ≤ p` and `p ≤ 1 / 2`.
-/

public section

open Finset Real ProbabilityTheory unitInterval CountingSetsWithSmallSumset

namespace IndepNumRandomCayleySumGraphs

section Thresholds

/-- `a * log x ^ 10 ≤ x ^ (20 * t)` if `0 < a`, `0 < t`, `1 ≤ x` and
`log (a / t ^ 10) ≤ 10 * t * log x`. -/
private lemma mul_log_pow_le_rpow {a t x : ℝ} (ha : 0 < a) (ht : 0 < t) (hx : 1 ≤ x)
    (h : log (a / t ^ 10) ≤ 10 * t * log x) :
    a * log x ^ 10 ≤ x ^ (20 * t) := by
  have hx0 : 0 < x := by linarith
  have hc : a / t ^ 10 ≤ x ^ (t * 10) := by
    rw [← log_le_log_iff (by positivity) (by positivity), log_rpow hx0]
    linarith
  calc a * log x ^ 10 ≤ a * (x ^ t / t) ^ 10 := by
        gcongr
        · exact log_nonneg hx
        · exact log_le_rpow_div hx0.le ht
    _ = a / t ^ 10 * x ^ (t * 10) := by
        rw [div_pow, ← rpow_mul_natCast hx0.le]
        push_cast
        ring
    _ ≤ x ^ (t * 10) * x ^ (t * 10) := by gcongr
    _ = x ^ (20 * t) := by
        rw [← rpow_add hx0]
        ring_nf

/-- `1 ≤ log x` if `0 < ε`, `ε ≤ 1`, `0 < η`, `η ≤ 1` and `exp (10 ^ 4 / (ε ^ 2 * η)) ≤ x`. -/
private lemma one_le_log_of_exp_div_le {ε η x : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hη : 0 < η)
    (hη1 : η ≤ 1) (hx : exp (10 ^ 4 / (ε ^ 2 * η)) ≤ x) :
    1 ≤ log x := by
  rw [le_log_iff_exp_le ((exp_pos _).trans_le hx)]
  grw [← hx]
  gcongr
  rw [le_div_iff₀ (by positivity)]
  nlinarith [pow_le_one₀ (n := 2) hε.le hε1]

/-- `log (2 ^ 14 / η / (ε / 2 ^ 7) ^ 10) ≤ 10 * (ε / 2 ^ 7) * log x` if `0 < ε`, `ε ≤ 1`, `0 < η`,
`η ≤ 1` and `exp (10 ^ 4 / (ε ^ 2 * η)) ≤ x`. -/
private lemma log_div_div_pow_le_mul_log {ε η x : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hη : 0 < η)
    (hη1 : η ≤ 1) (hx : exp (10 ^ 4 / (ε ^ 2 * η)) ≤ x) :
    log (2 ^ 14 / η / (ε / 2 ^ 7) ^ 10) ≤ 10 * (ε / 2 ^ 7) * log x := by
  rw [log_div (by positivity) (by positivity), log_div (by positivity) hη.ne', log_pow,
    log_pow, log_div hε.ne' (by positivity), log_pow]
  push_cast
  calc _ ≤ 84 * (ε⁻¹ * η⁻¹) := by
        nlinarith [log_lt_sub_one_of_pos two_pos (by norm_num),
          (by simpa using log_le_sub_one_of_pos (inv_pos.2 hε) : -log ε ≤ ε⁻¹ - 1),
          (by simpa using log_le_sub_one_of_pos (inv_pos.2 hη) : -log η ≤ η⁻¹ - 1),
          mul_le_mul ((one_le_inv₀ hε).2 hε1) ((one_le_inv₀ hη).2 hη1) zero_le_one
            (by positivity),
          le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ ε⁻¹) ((one_le_inv₀ hη).2 hη1),
          le_mul_of_one_le_left (by positivity : (0 : ℝ) ≤ η⁻¹) ((one_le_inv₀ hε).2 hε1)]
    _ ≤ 78125 / 100 * (ε⁻¹ * η⁻¹) := by nlinarith [mul_pos (inv_pos.2 hε) (inv_pos.2 hη)]
    _ = 10 * (ε / 2 ^ 7) * (10 ^ 4 / (ε ^ 2 * η)) := by
        field_simp
        ring
    _ ≤ 10 * (ε / 2 ^ 7) * log x := by
        grw [← (le_log_iff_exp_le ((exp_pos _).trans_le hx)).2 hx]

/-- `2 ^ 14 * log x ^ 10 ≤ η * x ^ (3 * ε / 8)` if `0 < ε`, `ε ≤ 1`, `0 < η`, `η ≤ 1` and
`exp (10 ^ 4 / (ε ^ 2 * η)) ≤ x`. -/
private lemma two_pow_mul_log_pow_le_mul_rpow {ε η x : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hη : 0 < η)
    (hη1 : η ≤ 1) (hx : exp (10 ^ 4 / (ε ^ 2 * η)) ≤ x) :
    2 ^ 14 * log x ^ 10 ≤ η * x ^ (3 * ε / 8) := by
  have hx1 : 1 ≤ x := (one_le_exp (by positivity)).trans hx
  calc 2 ^ 14 * log x ^ 10 = η * (2 ^ 14 / η * log x ^ 10) := by field_simp
    _ ≤ η * x ^ (20 * (ε / 2 ^ 7)) := by
        gcongr
        exact mul_log_pow_le_rpow (by positivity) (by positivity) hx1
          (log_div_div_pow_le_mul_log hε hε1 hη hη1 hx)
    _ ≤ η * x ^ (3 * ε / 8) := by
        gcongr
        linarith

/-- `c = exp (-log q / 2)` satisfies `q * c ^ 2 = 1`. -/
private lemma mul_exp_neg_log_div_two_sq {q : ℝ} (hq : 0 < q) : q * exp (-log q / 2) ^ 2 = 1 := by
  rw [sq, ← exp_add, add_halves, exp_neg, exp_log hq, mul_inv_cancel₀ hq.ne']

/-- With `c = exp (-log q / 2)`, so that `q * c ^ 2 = 1`: if `(k - 1) * -log q ≤ (2 - ε) * log n`,
then `c ^ k * n ^ (ε / 2) ≤ n / q`. -/
private lemma exp_neg_log_div_two_pow_mul_rpow_le {q ε n : ℝ} (hq : 0 < q) (hq1 : q ≤ 1)
    (hn : 0 < n) {k : ℕ} (hkq : (k - 1) * -log q ≤ (2 - ε) * log n) :
    exp (-log q / 2) ^ k * n ^ (ε / 2) ≤ n / q := by
  rw [rpow_def_of_pos hn, ← exp_nat_mul, ← exp_add, ← exp_log (div_pos hn hq),
    log_div hn.ne' hq.ne', exp_le_exp]
  linarith [log_nonpos hq.le hq1]

/-- `n ^ (ε / 2) / (2 * k) ≤ n.choose k * q ^ k.choose 2` if `0 < q`, `1 ≤ k`, `2 * k ≤ n`,
`2 * k ≤ n ^ (ε / 2)` and `(k - 1) * -log q ≤ (2 - ε) * log n`: the expected number of independent
`k`-sets is large. -/
private lemma rpow_div_le_choose_mul_pow_choose_two {q ε : ℝ} (hq : 0 < q) {n k : ℕ} (hk : 1 ≤ k)
    (hkn : 2 * k ≤ n) (hkε : 2 * k ≤ (n : ℝ) ^ (ε / 2)) (hkq : (k - 1) * -log q ≤ (2 - ε) * log n) :
    (n : ℝ) ^ (ε / 2) / (2 * k) ≤ n.choose k * q ^ k.choose 2 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by grind : 0 < n)
  calc (n : ℝ) ^ (ε / 2) / (2 * k) ≤ (n ^ (ε / 2) / (2 * k)) ^ k :=
        le_self_pow₀ ((one_le_div (by positivity)).2 hkε) (by grind)
    _ = (n / (2 * k)) ^ k * (n ^ (ε / 2) / n) ^ k := by
        rw [← mul_pow]
        field_simp
    _ ≤ n.choose k * q ^ k.choose 2 := by
        gcongr ?_ * ?_
        · exact div_two_mul_pow_le_choose hkn
        · rw [← log_le_log_iff (by positivity) (by positivity), log_pow, log_pow,
            log_div (by positivity) hn0.ne', log_rpow hn0, Nat.cast_choose_two]
          nlinarith [mul_le_mul_of_nonneg_left hkq (by positivity : (0 : ℝ) ≤ k / 2)]

/-- If `1 ≤ k` and `64 * k ^ 5 ≤ y`, then `2 * k ≤ y`. -/
private lemma two_mul_le_of_mul_pow_five_le {k : ℕ} (hk : 1 ≤ k) {y : ℝ} (hky : 64 * k ^ 5 ≤ y) :
    2 * k ≤ y := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  linarith [le_self_pow₀ hk1 (by norm_num : 5 ≠ 0)]

/-- If `1 ≤ k` and `64 * k ^ 5 ≤ y`, then `32 * k ^ 4 ≤ y`. -/
private lemma thirty_two_mul_pow_four_le_of_mul_pow_five_le {k : ℕ} (hk : 1 ≤ k) {y : ℝ}
    (hky : 64 * k ^ 5 ≤ y) :
    32 * k ^ 4 ≤ y := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  linarith [pow_le_pow_right₀ hk1 (by norm_num : 4 ≤ 5), (by positivity : (0 : ℝ) ≤ k ^ 4)]

/-- With `c = exp (-log (1 - p) / 2)`: if `p ≤ 1 / 2`, `0 < n` and
`(k - 1) * -log (1 - p) ≤ (2 - ε) * log n`, then `c ^ k * n ^ (ε / 2) ≤ 2 * n`. -/
private lemma exp_neg_log_div_two_pow_mul_rpow_le_two_mul {p : I} (hp : (p : ℝ) ≤ 1 / 2) {ε n : ℝ}
    (hn : 0 < n) {k : ℕ} (hkt : (k - 1) * -log (1 - p) ≤ (2 - ε) * log n) :
    exp (-log (1 - p) / 2) ^ k * n ^ (ε / 2) ≤ 2 * n := by
  grw [exp_neg_log_div_two_pow_mul_rpow_le (by linarith) (one_sub_le_one p) hn hkt,
    div_le_iff₀ (by linarith)]
  nlinarith

/-- The last hypothesis of the second moment bound: if `1 ≤ k`, `64 * k ^ 5 ≤ y`, `a * y ≤ 2 * n`
and `64 * k ^ 5 ≤ n`, then `k ^ 4 * a ≤ n - k`. -/
private lemma pow_four_mul_le_sub {k n : ℕ} (hk : 1 ≤ k) {a y : ℝ} (hky : 64 * k ^ 5 ≤ y)
    (hay : a * y ≤ 2 * n) (hkn : 64 * k ^ 5 ≤ (n : ℝ)) :
    k ^ 4 * a ≤ (n - k : ℕ) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk2 : 2 * k ≤ (n : ℝ) := two_mul_le_of_mul_pow_five_le hk hkn
  rw [Nat.cast_sub ((Nat.cast_le (α := ℝ)).1 (by linarith))]
  refine le_of_mul_le_mul_right ?_ (by linarith [one_le_pow₀ (n := 5) hk1] : 0 < y)
  nlinarith [mul_le_mul_of_nonneg_left hay (by positivity : (0 : ℝ) ≤ k ^ 4),
    mul_le_mul_of_nonneg_left hky (by linarith : (0 : ℝ) ≤ n - k),
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hk1 (by norm_num : 4 ≤ 5))
      (by positivity : (0 : ℝ) ≤ n),
    mul_nonneg (by linarith : (0 : ℝ) ≤ n / 2 - k) (by positivity : (0 : ℝ) ≤ k ^ 5),
    (by positivity : (0 : ℝ) ≤ n * k ^ 5)]

/-- The first moment term of the second moment bound is small: if `0 < q`, `1 ≤ k`,
`64 * k ^ 5 ≤ n`, `(k - 1) * -log q ≤ (2 - ε) * log n` and `64 * k ^ 5` is at most `n ^ (ε / 2)`
and `η * n ^ (ε / 2)`, then `2 / (n.choose k * q ^ k.choose 2) ≤ η / 2`. -/
private lemma two_div_choose_mul_pow_choose_two_le {q ε η : ℝ} (hq : 0 < q) {n k : ℕ} (hk : 1 ≤ k)
    (hkn : 64 * k ^ 5 ≤ (n : ℝ)) (hkq : (k - 1) * -log q ≤ (2 - ε) * log n)
    (hky : 64 * k ^ 5 ≤ (n : ℝ) ^ (ε / 2)) (hηy : 64 * k ^ 5 ≤ η * n ^ (ε / 2)) :
    2 / (n.choose k * q ^ k.choose 2) ≤ η / 2 := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hy0 : (0 : ℝ) < n ^ (ε / 2) := by linarith [one_le_pow₀ (n := 5) hk1]
  grw [← rpow_div_le_choose_mul_pow_choose_two hq hk
    (by exact_mod_cast two_mul_le_of_mul_pow_five_le hk hkn)
    (two_mul_le_of_mul_pow_five_le hk hky) hkq, div_div_eq_mul_div, div_le_iff₀ hy0]
  linarith [le_self_pow₀ hk1 (by norm_num : 5 ≠ 0)]

/-- The variance term of the second moment bound is small: if `1 ≤ k`, `64 * k ^ 5 ≤ y`,
`a * y ≤ 2 * n`, `64 * k ^ 5 ≤ η * y` and `64 * k ^ 5 ≤ n`, then
`2 * k * (k ^ 4 * a / (n - k)) ≤ η / 2`. -/
private lemma two_mul_mul_pow_four_mul_div_sub_le {k n : ℕ} (hk : 1 ≤ k) {a y η : ℝ}
    (hky : 64 * k ^ 5 ≤ y) (hay : a * y ≤ 2 * n) (hηy : 64 * k ^ 5 ≤ η * y)
    (hkn : 64 * k ^ 5 ≤ (n : ℝ)) :
    2 * k * (k ^ 4 * a / (n - k : ℕ)) ≤ η / 2 := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk2 : 2 * k ≤ (n : ℝ) := two_mul_le_of_mul_pow_five_le hk hkn
  rw [Nat.cast_sub ((Nat.cast_le (α := ℝ)).1 (by linarith)), ← mul_div_assoc,
    div_le_iff₀ (by linarith)]
  refine le_of_mul_le_mul_right ?_ (by linarith [one_le_pow₀ (n := 5) hk1] : 0 < y)
  nlinarith [mul_le_mul_of_nonneg_left hay (by positivity : (0 : ℝ) ≤ 2 * k ^ 5),
    mul_le_mul_of_nonneg_left hηy (by linarith : (0 : ℝ) ≤ n - k),
    mul_nonneg (by linarith : (0 : ℝ) ≤ n / 2 - k) (by positivity : (0 : ℝ) ≤ k ^ 5),
    (by positivity : (0 : ℝ) ≤ n * k ^ 5)]

variable {G : Type*} [Fintype G] [AddCommGroup G]

/-- The second moment bound with `k` chosen as in Theorem 9.1. Let `n = Fintype.card G`. If
`p ≤ 1 / 2`, `ε ≤ 2`, `1 ≤ k`, `(k - 1) * -log (1 - p) ≤ (2 - ε) * log n` and
`64 * k ^ 5 ≤ min η 1 * n ^ (ε / 2)`, then the independence number is less than `k` with probability
at most `η`. -/
private lemma setBernoulli_real_indepNum_lt_le_of_pow_le {p : I} (hp : (p : ℝ) ≤ 1 / 2) {ε η : ℝ}
    (hε : ε ≤ 2) {k : ℕ} (hk : 1 ≤ k)
    (hkt : (k - 1) * -log (1 - p) ≤ (2 - ε) * log (Fintype.card G))
    (hkn : 64 * k ^ 5 ≤ min η 1 * Fintype.card G ^ (ε / 2)) :
    setBer((Set.univ : Set G), p).real {A | (cayleySumGraph A).indepNum < k} ≤ η := by
  have hq : 0 < 1 - (p : ℝ) := by linarith
  have hy : 64 * k ^ 5 ≤ (Fintype.card G : ℝ) ^ (ε / 2) := by grw [hkn, min_le_right, one_mul]
  have hyn : 64 * k ^ 5 ≤ (Fintype.card G : ℝ) :=
    hy.trans (rpow_le_self_of_one_le (by exact_mod_cast Fintype.card_pos) (by linarith))
  have hcy := exp_neg_log_div_two_pow_mul_rpow_le_two_mul hp
    (by exact_mod_cast Fintype.card_pos : (0 : ℝ) < Fintype.card G) hkt
  grw [setBernoulli_real_indepNum_lt_le_two_div_add hq
    (one_le_exp (div_nonneg (neg_nonneg.2 (log_nonpos hq.le (one_sub_le_one p))) zero_le_two))
    (mul_exp_neg_log_div_two_sq hq).ge
    (by exact_mod_cast thirty_two_mul_pow_four_le_of_mul_pow_five_le hk hyn)
    (by exact_mod_cast two_mul_le_of_mul_pow_five_le hk hyn) (pow_four_mul_le_sub hk hy hcy hyn),
    two_div_choose_mul_pow_choose_two_le hq hk hyn hkt hy (by grw [hkn, min_le_left]),
    two_mul_mul_pow_four_mul_div_sub_le hk hy hcy (by grw [hkn, min_le_left]) hyn, add_halves]

end Thresholds

/-- `logb (1 / (1 - p)) n ≤ log n / p` if `1 ≤ n`, `0 < p` and `p < 1`. -/
private lemma logb_one_div_one_sub_le_log_div {n p : ℝ} (hn : 1 ≤ n) (hp : 0 < p) (hp1 : p < 1) :
    logb (1 / (1 - p)) n ≤ log n / p := by
  rw [logb, one_div, log_inv]
  exact div_le_div_of_nonneg_left (log_nonneg hn) hp
    (by linarith [log_le_sub_one_of_pos (by linarith : 0 < 1 - p)])

/-- Theorem 9.1 for `0 < p` and `p ≤ 1 / 2`, given some `ε'` with `0 < ε'` and `ε' ≤ min ε 1` and a
bound `1 ≤ M` on `log n / p` with `64 * (3 * M) ^ 5 ≤ min η 1 * n ^ (ε' / 2)`. The second moment
bound applies with `k = ⌈(2 - ε') * logb (1 / (1 - p)) n⌉₊ ≤ 3 * M`. -/
private lemma setBernoulli_real_indepNum_lt_mul_logb_le_of_log_div_le {ε ε' η M : ℝ} (hε' : 0 < ε')
    (hε'ε : ε' ≤ ε) (hε'1 : ε' ≤ 1) (hη : 0 < η) {n : ℕ} [NeZero n] {p : I}
    (hp : 0 < (p : ℝ)) (hp2 : (p : ℝ) ≤ 1 / 2) (hM : log n / p ≤ M) (hM1 : 1 ≤ M)
    (hMn : 64 * (3 * M) ^ 5 ≤ min η 1 * n ^ (ε' / 2)) :
    setBer((Set.univ : Set (ZMod n)), p).real
      {A | (cayleySumGraph A).indepNum < (2 - ε) * logb (1 / (1 - p)) n} ≤ η := by
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast NeZero.one_le
  have ht : p ≤ -log (1 - p) := by linarith [log_le_sub_one_of_pos (by linarith : 0 < 1 - (p : ℝ))]
  have hL : 0 ≤ logb (1 / (1 - p)) n := logb_nonneg ((one_lt_div (by linarith)).2 (by linarith)) hn
  grw [MeasureTheory.measureReal_mono (Set.ofPred_subset_ofPred.2 fun A hA ↦ hA.trans_le
    (mul_le_mul_of_nonneg_right (by linarith : 2 - ε ≤ 2 - ε') hL))]
  simp_rw [← Nat.lt_ceil]
  set k := ⌈(2 - ε') * logb (1 / (1 - p)) n⌉₊
  have hk : k < (2 - ε') * logb (1 / (1 - p)) n + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg (by linarith) hL)
  obtain hk0 | hk0 := k.eq_zero_or_pos
  · simp [hk0, hη.le]
  refine setBernoulli_real_indepNum_lt_le_of_pow_le (ε := ε') hp2 (by linarith) hk0 ?_ ?_ <;>
    rw [ZMod.card]
  · calc (k - 1) * -log (1 - p) ≤ (2 - ε') * logb (1 / (1 - p)) n * -log (1 - p) := by
          gcongr <;> linarith
      _ = (2 - ε') * log n := by
          rw [logb, one_div, log_inv, mul_assoc,
            div_mul_cancel₀ _ (by linarith : 0 < -log (1 - p)).ne']
  · grw [← hMn]
    gcongr
    nlinarith [(logb_one_div_one_sub_le_log_div hn hp (by linarith)).trans hM]

/-- **Theorem 9.1**. Let `0 < ε` and `0 < η`. If `exp (10 ^ 4 / (min ε 1 ^ 2 * min η 1)) ≤ n`,
`(log n)⁻¹ ≤ p` and `p ≤ 1 / 2`, then the Cayley sum graph of a `p`-random subset of `ZMod n` has
independence number less than `(2 - ε) * logb (1 / (1 - p)) n` with probability at most `η`. -/
lemma setBernoulli_real_indepNum_lt_mul_logb_le {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) {n : ℕ}
    [NeZero n] (hn : exp (10 ^ 4 / (min ε 1 ^ 2 * min η 1)) ≤ n) (p : I) (hp : (log n)⁻¹ ≤ p)
    (hp2 : (p : ℝ) ≤ 1 / 2) :
    setBer((Set.univ : Set (ZMod n)), p).real
      {A | (cayleySumGraph A).indepNum < (2 - ε) * logb (1 / (1 - p)) n} ≤ η := by
  have hε' := lt_min hε one_pos
  have hℓ := one_le_log_of_exp_div_le hε' (min_le_right _ _) (lt_min hη one_pos)
    (min_le_right _ _) hn
  have hp0 : 0 < (p : ℝ) := (inv_pos.2 (by linarith)).trans_le hp
  refine setBernoulli_real_indepNum_lt_mul_logb_le_of_log_div_le hε' (min_le_left _ _)
    (min_le_right _ _) hη hp0 hp2 (M := log n ^ 2) ?_ (by nlinarith) ?_
  · rw [div_le_iff₀ hp0]
    nlinarith [mul_le_mul_of_nonneg_left hp (by linarith : 0 ≤ log n),
      mul_inv_cancel₀ (by linarith : log n ≠ 0)]
  · calc 64 * (3 * log n ^ 2) ^ 5 ≤ 2 ^ 14 * log n ^ 10 := by
          nlinarith [pow_nonneg (hℓ.trans' zero_le_one) 10]
      _ ≤ min η 1 * n ^ (3 * min ε 1 / 8) :=
          two_pow_mul_log_pow_le_mul_rpow hε' (min_le_right _ _) (lt_min hη one_pos)
            (min_le_right _ _) hn
      _ ≤ min η 1 * n ^ (min ε 1 / 2) := by
          gcongr _ * _ ^ ?_
          · exact (one_le_exp (by positivity)).trans hn
          · linarith

end IndepNumRandomCayleySumGraphs
