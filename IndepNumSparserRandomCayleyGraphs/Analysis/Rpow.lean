/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Inequalities between real powers and exponentials

Rewriting `x ^ (j / m)` as a natural-number power of `x ^ (1 / m)`, transferring `q ^ k ≤ N ^ (-c)`
to other exponents, comparing `c * x ^ a` with `x ^ b`, and the decay of `x ^ s * exp (-c * x ^ a)`
with an explicit threshold on `x`.

## Main statements

* `rpow_le_rpow_neg_mul_div`: `q ^ x ≤ N ^ (-(c * x / k))` if `q ^ k ≤ N ^ (-c)`.
* `mul_rpow_le_rpow`: `c * x ^ a ≤ x ^ b` for `x ≥ c ^ (1 / (b - a))`.
* `rpow_mul_exp_neg_mul_rpow_le`: `x ^ s * exp (-c * x ^ a) ≤ η` for
  `x ≥ ((s + 1) / (a * c)) ^ ((s + 1) / a) / η`.
* `sq_add_one_mul_exp_neg_mul_rpow_le_one_div`: `(k ^ 2 + 1) * exp (-c * k ^ a) ≤ 1 / k` for
  `k ≥ 2 * (4 / (a * c)) ^ (4 / a)`.
-/

public section

open Real

namespace IndepNumSparserRandomCayleyGraphs

/-- `x ^ (j / m) = (x ^ (1 / m)) ^ j` for `x ≥ 0` and a numeral `j`. -/
lemma rpow_ofNat_div_eq_pow {x : ℝ} (hx : 0 ≤ x) (m : ℝ) (j : ℕ) [j.AtLeastTwo] :
    x ^ ((ofNat(j) : ℝ) / m) = (x ^ (1 / m)) ^ (ofNat(j) : ℕ) := by
  rw [← rpow_mul_natCast hx, Nat.cast_ofNat, one_div_mul_eq_div]

/-- `(x ^ (1 / m)) ^ m = x` for `x ≥ 0` and a numeral `m`. -/
lemma rpow_one_div_ofNat_pow_ofNat {x : ℝ} (hx : 0 ≤ x) (m : ℕ) [m.AtLeastTwo] :
    (x ^ (1 / (ofNat(m) : ℝ))) ^ (ofNat(m) : ℕ) = x := by
  rw [← rpow_ofNat_div_eq_pow hx, div_self (OfNat.ofNat_ne_zero _), rpow_one]

/-- If `q ^ k ≤ N ^ (-c)` with `0 ≤ q`, `0 ≤ N` and `0 < k`, then `q ^ x ≤ N ^ (-(c * x / k))` for
every real `x ≥ 0`. -/
lemma rpow_le_rpow_neg_mul_div {q N c x : ℝ} {k : ℕ} (hq : 0 ≤ q) (hk : 0 < k) (hx : 0 ≤ x)
    (h : q ^ k ≤ N ^ (-c)) (hN : 0 ≤ N) : q ^ x ≤ N ^ (-(c * x / k)) := by
  rw [(by ring : -(c * x / k) = -c * (x / k)), rpow_mul hN]
  grw [← h]
  rw [← rpow_natCast, ← rpow_mul hq, mul_div_cancel₀ _ (by positivity)]

/-- If `q ^ k ≤ N ^ (-c)` with `0 ≤ q`, `0 ≤ N` and `0 < k`, then `q ^ m ≤ N ^ (-(c * m / k))`. -/
lemma pow_le_rpow_neg_mul_div {q N c : ℝ} {k : ℕ} (m : ℕ) (hq : 0 ≤ q) (hk : 0 < k)
    (h : q ^ k ≤ N ^ (-c)) (hN : 0 ≤ N) : q ^ m ≤ N ^ (-(c * m / k)) := by
  simpa using rpow_le_rpow_neg_mul_div hq hk (Nat.cast_nonneg m) h hN

/-- `c * x ^ a ≤ x ^ b` for `x ≥ c ^ (1 / (b - a))`, if `a < b`, `0 ≤ c` and `0 < x`. -/
lemma mul_rpow_le_rpow {a b c x : ℝ} (hab : a < b) (hc : 0 ≤ c) (hx : 0 < x)
    (hcx : c ^ (1 / (b - a)) ≤ x) : c * x ^ a ≤ x ^ b := by
  rw [← sub_add_cancel b a, rpow_add hx]
  gcongr
  rwa [← rpow_inv_le_iff_of_pos hc hx.le (by linarith), ← one_div]

/-- If `k ^ (79 / 80) ≤ 6 * L` and `7 ^ 4 ≤ k`, then `k ≤ L ^ (3 / 2)`. -/
lemma le_rpow_three_div_two_of_rpow_le {k L : ℝ} (hk7 : 7 ^ 4 ≤ k) (hL : 0 ≤ L)
    (hkL : k ^ (79 / 80 : ℝ) ≤ 6 * L) : k ≤ L ^ (3 / 2 : ℝ) := by
  have h7 : 7 ^ (1 / (79 / 80 - 2 / 3) : ℝ) ≤ k := by
    grw [← hk7, ← rpow_natCast]
    exact rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  rw [← rpow_inv_le_iff_of_pos (by linarith) hL (by norm_num),
    (by norm_num : (3 / 2 : ℝ)⁻¹ = 2 / 3)]
  linarith [mul_rpow_le_rpow (by norm_num) (by norm_num) (by linarith) h7,
    rpow_nonneg (by linarith : 0 ≤ k) (2 / 3)]

/-- `x ^ s * exp (-c * x ^ a) ≤ η` for `x ≥ ((s + 1) / (a * c)) ^ ((s + 1) / a) / η`, if `0 ≤ s`,
`0 < a`, `0 < c` and `0 < η`. -/
lemma rpow_mul_exp_neg_mul_rpow_le {s a c η x : ℝ} (hs : 0 ≤ s) (ha : 0 < a) (hc : 0 < c)
    (hη : 0 < η) (hx : ((s + 1) / (a * c)) ^ ((s + 1) / a) / η ≤ x) :
    x ^ s * exp (-c * x ^ a) ≤ η := by
  rw [← div_div] at hx
  set r := (s + 1) / a with hr
  have hr0 : 0 < r := by positivity
  have hx0 : 0 < x := (by positivity : 0 < (r / c) ^ r / η).trans_le hx
  rw [div_le_iff₀ hη] at hx
  rw [neg_mul, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  calc x ^ s = (c / r * (r / c)) ^ r * x ^ s := by field_simp; simp
    _ ≤ (c / r) ^ r * (x * η) * x ^ s := by rw [mul_rpow (by positivity) (by positivity)]; gcongr
    _ = η * ((c / r) ^ r * x ^ (s + 1)) := by rw [rpow_add hx0, rpow_one]; ring
    _ = η * (c * x ^ a / r) ^ r := by
        rw [mul_div_right_comm, mul_rpow (by positivity) (by positivity), ← rpow_mul hx0.le, hr,
          mul_div_cancel₀ _ ha.ne']
    _ ≤ η * exp (c * x ^ a / r) ^ r := by
        gcongr
        linarith [add_one_le_exp (c * x ^ a / r)]
    _ = η * exp (c * x ^ a) := by rw [← exp_mul, div_mul_cancel₀ _ hr0.ne']

/-- `(k ^ 2 + 1) * exp (-c * k ^ a) ≤ 1 / k` for `k ≥ 2 * (4 / (a * c)) ^ (4 / a)`, if `0 < a`,
`0 < c` and `1 ≤ k`. -/
lemma sq_add_one_mul_exp_neg_mul_rpow_le_one_div {a c k : ℝ} (ha : 0 < a) (hc : 0 < c) (hk1 : 1 ≤ k)
    (hk : 2 * (4 / (a * c)) ^ (4 / a) ≤ k) :
    (k ^ 2 + 1) * exp (-c * k ^ a) ≤ 1 / k := by
  have h : k ^ (3 : ℝ) * exp (-c * k ^ a) ≤ 1 / 2 :=
    rpow_mul_exp_neg_mul_rpow_le (by norm_num) ha hc (by norm_num) (hk.trans_eq' (by ring_nf))
  rw [rpow_ofNat] at h
  rw [le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right (le_self_pow₀ hk1 (by norm_num : 3 ≠ 0))
    (exp_pos (-c * k ^ a)).le]

end IndepNumSparserRandomCayleyGraphs
