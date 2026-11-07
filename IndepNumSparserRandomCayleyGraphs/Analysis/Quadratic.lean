/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Analysis.Real.Sqrt

/-!
# A quadratic inequality

If `0 ≤ N`, `0 ≤ K` and `x ^ 2 ≤ N * (x + K * N ^ 2)`, then `x ≤ N + N * √(N * K)`.

## Main statements

* `le_add_mul_sqrt_of_sq_le_mul_add`: `x ≤ N + N * √(N * K)` if `x ^ 2 ≤ N * (x + K * N ^ 2)`.
-/

public section

namespace IndepNumSparserRandomCayleyGraphs

/-- If `0 ≤ N`, `0 ≤ K` and `x ^ 2 ≤ N * (x + K * N ^ 2)`, then `x ≤ N + N * √(N * K)`. -/
lemma le_add_mul_sqrt_of_sq_le_mul_add {x N K : ℝ} (hN : 0 ≤ N) (hK : 0 ≤ K)
    (h : x ^ 2 ≤ N * (x + K * N ^ 2)) : x ≤ N + N * √(N * K) := by
  have hr := Real.sq_sqrt (mul_nonneg hN hK)
  have ha : 0 ≤ N * √(N * K) := by positivity
  by_contra! hx
  nlinarith [mul_pos (by linarith : 0 < x - N * √(N * K)) (by linarith : 0 < x - N),
    mul_nonneg ha (by linarith : 0 ≤ x - N - N * √(N * K))]

end IndepNumSparserRandomCayleyGraphs
