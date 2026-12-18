/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.Ring.RingNF

/-!
# Bounds on binomial coefficients

Lowering the size of a set by `s` divides the number of choices by at least `((n - k) / k) ^ s`, and
`(n / (2 * k)) ^ k ≤ n.choose k` if `2 * k ≤ n`.

## Main statements

* `sub_pow_mul_choose_sub_le`: `(n - k) ^ s * n.choose (k - s) ≤ k ^ s * n.choose k`.
* `div_two_mul_pow_le_choose`: `(n / (2 * k)) ^ k ≤ n.choose k` if `2 * k ≤ n`.
-/

public section

namespace IndepNumRandomCayleySumGraphs

/-- `(n - k) ^ s * n.choose (k - s) ≤ k ^ s * n.choose k`: lowering the size of a set by one divides
the number of choices by at least `(n - k) / k`. -/
lemma sub_pow_mul_choose_sub_le {n k s : ℕ} (hs : s ≤ k) :
    (n - k) ^ s * n.choose (k - s) ≤ k ^ s * n.choose k := by
  induction s with
  | zero => simp
  | succ s ih =>
    have h := Nat.choose_succ_right_eq n (k - (s + 1))
    rw [(by grind : k - (s + 1) + 1 = k - s)] at h
    rw [pow_succ, pow_succ, mul_assoc, mul_comm (n - k), mul_right_comm (k ^ s)]
    nth_grw 2 [(by grind : n - k ≤ n - (k - (s + 1)))]
    rw [← h, ← mul_assoc]
    grw [ih (by grind), (by grind : k - s ≤ k)]

/-- `(n / (2 * k)) ^ k ≤ n.choose k` if `2 * k ≤ n`. -/
lemma div_two_mul_pow_le_choose {n k : ℕ} (hk : 2 * k ≤ n) :
    ((n : ℝ) / (2 * k)) ^ k ≤ n.choose k := by
  obtain rfl | hk0 := k.eq_zero_or_pos
  · simp
  grw [← Nat.pow_le_choose]
  rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  norm_cast
  grw [Nat.factorial_le_pow, ← mul_pow, ← mul_pow, (by grind : n ≤ 2 * (n + 1 - k))]
  apply le_of_eq
  ring

end IndepNumRandomCayleySumGraphs
