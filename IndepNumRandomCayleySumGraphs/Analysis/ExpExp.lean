/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import IndepNumRandomCayleySumGraphs.Analysis.Rpow

/-!
# Polynomials in `1 / ε` against `exp (exp (10 ^ 4 / ε))`

For `0 < ε ≤ 1`, linear terms `a / (ε / d) + b` are at most `c / ε` for `a * d + b ≤ c`, explicit
polynomials in `1 / ε` are at most `exp (10 ^ 4 / ε)`, and powers `B ^ b` with `B * ε ≤ 10 ^ 200`
and `b ≤ 200` are at most `exp (exp (10 ^ 4 / ε))`. So every `x ≥ exp (exp (10 ^ 4 / ε))` satisfies
`c * x ^ a ≤ x ^ b` and `(c / ε) ^ b ≤ x ^ a` for suitable constants.

## Main statements

* `div_pow_le_exp`: `c / ε ^ j ≤ exp (10 ^ 4 / ε)` for `j ≤ 17` and `c ≤ 10 ^ 31`.
* `mul_rpow_le_exp_exp`: `C * B ^ b ≤ exp (exp (10 ^ 4 / ε))` for `C ≤ 10 ^ 200`, `B * ε ≤ 10 ^ 200`
  and `b ≤ 200`.
* `rpow_le_exp_exp`: `B ^ b ≤ exp (exp (10 ^ 4 / ε))` for `B * ε ≤ 10 ^ 200` and `b ≤ 200`.
* `mul_rpow_le_rpow_of_exp_exp_le`: `c * x ^ a ≤ x ^ b` for `x ≥ exp (exp (10 ^ 4 / ε))`.
-/

public section

open Real

namespace IndepNumRandomCayleySumGraphs

/-- `exp x ≤ exp (exp x)`. -/
lemma exp_le_exp_exp (x : ℝ) : exp x ≤ exp (exp x) :=
  exp_le_exp.2 (by linarith [add_one_le_exp x])

/-- If `exp (exp y) ≤ x`, then `1 ≤ x`. -/
lemma one_le_of_exp_exp_le {x y : ℝ} (h : exp (exp y) ≤ x) : 1 ≤ x :=
  (one_le_exp (exp_pos y).le).trans h

/-- `a / (ε / d) + b ≤ c / ε` if `0 < ε ≤ 1`, `0 ≤ b` and `a * d + b ≤ c`. -/
lemma div_div_add_le_div {ε a b c d : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hb : 0 ≤ b)
    (h : a * d + b ≤ c) : a / (ε / d) + b ≤ c / ε := by
  rw [div_div_eq_mul_div, div_add' _ _ _ hε.ne', div_le_div_iff_of_pos_right hε]
  nlinarith [mul_le_mul_of_nonneg_left hε1 hb]

/-- `c / ε ^ j ≤ exp (10 ^ 4 / ε)` if `0 < ε ≤ 1`, `j ≤ 17` and `c ≤ 10 ^ 31`. -/
lemma div_pow_le_exp {ε c : ℝ} {j : ℕ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hj : j ≤ 17) (hc : c ≤ 10 ^ 31) :
    c / ε ^ j ≤ exp (10 ^ 4 / ε) := by
  grw [hc, ← pow_le_pow_of_le_one hε.le hε1 hj,
    ← pow_div_factorial_le_exp (10 ^ 4 / ε) (by positivity) 17]
  rw [div_pow, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  norm_num [Nat.factorial]
  nlinarith [pow_pos hε 17]

/-- `10 ^ 4 / ε ^ 2 ≤ exp (exp (10 ^ 4 / ε))` if `0 < ε ≤ 1`. -/
lemma ten_pow_four_div_sq_le_exp_exp {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    10 ^ 4 / ε ^ 2 ≤ exp (exp (10 ^ 4 / ε)) :=
  (div_pow_le_exp hε hε1 (by norm_num) (by norm_num)).trans (exp_le_exp_exp _)

/-- `2 ^ 80 ≤ exp (exp (10 ^ 4 / ε))` if `0 < ε ≤ 1`. -/
lemma two_pow_eighty_le_exp_exp {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    2 ^ 80 ≤ exp (exp (10 ^ 4 / ε)) := by
  grw [← exp_le_exp_exp, ← div_pow_le_exp hε hε1 (j := 0) (c := 2 ^ 80) (by norm_num)
    (by norm_num)]
  simp

/-- `C * B ^ b ≤ exp (exp (10 ^ 4 / ε))` if `0 < ε ≤ 1`, `0 < C ≤ 10 ^ 200`, `0 < B` with
`B * ε ≤ 10 ^ 200` and `0 ≤ b ≤ 200`. -/
lemma mul_rpow_le_exp_exp {ε C B b : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hC : 0 < C) (hC' : C ≤ 10 ^ 200)
    (hB : 0 < B) (hB' : B * ε ≤ 10 ^ 200) (hb : 0 ≤ b) (hb' : b ≤ 200) :
    C * B ^ b ≤ exp (exp (10 ^ 4 / ε)) := by
  have h10 : log (10 ^ 200 : ℝ) ≤ 1800 := by
    rw [log_pow, Nat.cast_ofNat]
    linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10)]
  have hlogB : log B ≤ 1800 + ε⁻¹ := by
    linarith [log_le_log (mul_pos hB hε) hB', log_mul hB.ne' hε.ne',
      log_le_sub_one_of_pos (inv_pos.2 hε), log_inv ε]
  have hexp : 5 * 10 ^ 7 * (ε⁻¹ * ε⁻¹) ≤ exp (10 ^ 4 / ε) :=
    (div_pow_le_exp hε hε1 (j := 2) (c := 5 * 10 ^ 7) (by norm_num) (by norm_num)).trans_eq'
      (by ring)
  rw [rpow_def_of_pos hB, ← exp_log hC, ← exp_add, exp_le_exp]
  linarith [log_le_log hC hC', mul_le_mul_of_nonneg_right hlogB hb, (one_le_inv₀ hε).2 hε1,
    mul_le_mul_of_nonneg_left ((one_le_inv₀ hε).2 hε1) (by positivity : 0 ≤ ε⁻¹),
    mul_le_mul_of_nonneg_left hb' (by positivity : 0 ≤ 1800 + ε⁻¹)]

/-- `B ^ b ≤ exp (exp (10 ^ 4 / ε))` if `0 < ε ≤ 1`, `0 < B` with `B * ε ≤ 10 ^ 200` and
`0 ≤ b ≤ 200`. -/
lemma rpow_le_exp_exp {ε B b : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hB : 0 < B)
    (hB' : B * ε ≤ 10 ^ 200) (hb : 0 ≤ b) (hb' : b ≤ 200) : B ^ b ≤ exp (exp (10 ^ 4 / ε)) := by
  simpa using mul_rpow_le_exp_exp hε hε1 one_pos (by norm_num) hB hB' hb hb'

/-- `c * x ^ a ≤ x ^ b` if `0 < ε ≤ 1`, `a < b` with `1 / (b - a) ≤ 200`, `0 < c` with
`c * ε ≤ 10 ^ 200`, and `exp (exp (10 ^ 4 / ε)) ≤ x`. -/
lemma mul_rpow_le_rpow_of_exp_exp_le {ε a b c x : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hab : a < b)
    (hab' : 1 / (b - a) ≤ 200) (hc : 0 < c) (hcε : c * ε ≤ 10 ^ 200)
    (hx : exp (exp (10 ^ 4 / ε)) ≤ x) : c * x ^ a ≤ x ^ b := by
  apply mul_rpow_le_rpow hab hc.le ((exp_pos _).trans_le hx)
  grw [← hx]
  exact rpow_le_exp_exp hε hε1 hc hcε (one_div_pos.2 (sub_pos.2 hab)).le hab'

/-- `(c / ε) ^ b ≤ x ^ a` if `0 < ε ≤ 1`, `0 < c ≤ 10 ^ 200`, `0 < a`, `0 ≤ b ≤ 200 * a` and
`exp (exp (10 ^ 4 / ε)) ≤ x`. -/
private lemma div_rpow_le_rpow_of_exp_exp_le {ε a b c x : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hc : 0 < c)
    (hc' : c ≤ 10 ^ 200) (ha : 0 < a) (hb : 0 ≤ b) (hab : b ≤ 200 * a)
    (hx : exp (exp (10 ^ 4 / ε)) ≤ x) : (c / ε) ^ b ≤ x ^ a := by
  rw [← rpow_inv_le_iff_of_pos (by positivity) ((exp_pos _).le.trans hx) ha,
    ← rpow_mul (by positivity), ← div_eq_mul_inv]
  grw [← hx]
  apply rpow_le_exp_exp hε hε1 (by positivity) _ (by positivity) ((div_le_iff₀ ha).2 (by linarith))
  rwa [div_mul_cancel₀ c hε.ne']

/-- `c / ε ≤ x ^ a` if `0 < ε ≤ 1`, `0 < c ≤ 10 ^ 200`, `1 ≤ 200 * a` and
`exp (exp (10 ^ 4 / ε)) ≤ x`. -/
lemma div_le_rpow_of_exp_exp_le {ε a c x : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hc : 0 < c)
    (hc' : c ≤ 10 ^ 200) (ha : 1 ≤ 200 * a) (hx : exp (exp (10 ^ 4 / ε)) ≤ x) :
    c / ε ≤ x ^ a := by
  simpa using div_rpow_le_rpow_of_exp_exp_le hε hε1 hc hc' (by linarith) zero_le_one ha hx

end IndepNumRandomCayleySumGraphs
