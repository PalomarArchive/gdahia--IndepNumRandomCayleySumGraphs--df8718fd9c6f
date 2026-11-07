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

namespace IndepNumSparserRandomCayleyGraphs

/-- `(n - k) ^ s * n.choose (k - s) ≤ k ^ s * n.choose k`: lowering the size of a set by one divides
the number of choices by at least `(n - k) / k`. -/
lemma sub_pow_mul_choose_sub_le {n k s : ℕ} (hs : s ≤ k) :
    (n - k) ^ s * n.choose (k - s) ≤ k ^ s * n.choose k := by
  induction s with
  | zero => simp
  | succ s ih =>
    have h := Nat.choose_succ_right_eq n (k - (s + 1))
    rw [(by grind : k - (s + 1) + 1 = k - s)] at h
    calc (n - k) ^ (s + 1) * n.choose (k - (s + 1))
        ≤ (n - k) ^ s * (n.choose (k - (s + 1)) * (n - (k - (s + 1)))) := by
          rw [pow_succ, mul_assoc, mul_comm (n - k)]
          gcongr
          grind
      _ = (n - k) ^ s * n.choose (k - s) * (k - s) := by rw [← h, mul_assoc]
      _ ≤ k ^ s * n.choose k * k := by
          grw [ih (by grind)]
          gcongr
          grind
      _ = k ^ (s + 1) * n.choose k := by ring

/-- `(n / (2 * k)) ^ k ≤ n.choose k` if `2 * k ≤ n`. -/
lemma div_two_mul_pow_le_choose {n k : ℕ} (hk : 2 * k ≤ n) :
    ((n : ℝ) / (2 * k)) ^ k ≤ n.choose k := by
  rcases k.eq_zero_or_pos with rfl | hk0
  · simp
  grw [← Nat.pow_le_choose]
  rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast calc n ^ k * k.factorial ≤ n ^ k * k ^ k := by grw [Nat.factorial_le_pow]
    _ = (n * k) ^ k := by ring
    _ ≤ (2 * (n + 1 - k) * k) ^ k := by
        gcongr
        grind
    _ = (n + 1 - k) ^ k * (2 * k) ^ k := by ring

end IndepNumSparserRandomCayleyGraphs
