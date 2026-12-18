/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Algebra
import Mathlib.Tactic.Positivity.Finset

/-!
# Powers of logarithms against powers

Two inequalities between `L`, `log L` and real powers of `L`, with explicit thresholds on `L`. In
Appendix B they are applied with `L = log n`.

## Main statements

* `rpow_add_le_div_log_pow`: `12 * L ^ (1 - θ) + 3 ≤ L / log L ^ 4` for
  `L ≥ (15 * (8 / θ) ^ 4) ^ (2 / θ)`, if `0 < θ ≤ 1`.
-/

public section

open Real

namespace IndepNumRandomCayleySumGraphs

/-- For `1 ≤ L` and `0 < θ`, `log L ^ 4 ≤ (8 / θ) ^ 4 * L ^ (θ / 2)`. -/
private lemma log_pow_four_le_mul_rpow {θ L : ℝ} (hθ : 0 < θ) (hL : 1 ≤ L) :
    log L ^ 4 ≤ (8 / θ) ^ 4 * L ^ (θ / 2) := by
  calc log L ^ 4 ≤ (L ^ (θ / 8) / (θ / 8)) ^ 4 := by
        gcongr
        · exact log_nonneg hL
        · exact log_le_rpow_div (by linarith) (by positivity)
    _ = (8 / θ) ^ 4 * L ^ (θ / 2) := by
        rw [div_pow, ← rpow_natCast, ← rpow_mul (by linarith)]
        field_simp
        ring_nf

/-- For `0 < θ ≤ 1` and `L ≥ (15 * (8 / θ) ^ 4) ^ (2 / θ)`, `12 * L ^ (1 - θ) + 3 ≤ L / log L ^ 4`.
-/
lemma rpow_add_le_div_log_pow {θ L : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hL : (15 * (8 / θ) ^ 4) ^ (2 / θ) ≤ L) : 12 * L ^ (1 - θ) + 3 ≤ L / log L ^ 4 := by
  have hB : 1 < 15 * (8 / θ) ^ 4 := by
    nlinarith [one_le_pow₀ (n := 4) ((one_le_div hθ).2 (by linarith) : 1 ≤ 8 / θ)]
  have hL1 : 1 < L := (one_lt_rpow hB (by positivity)).trans_le hL
  have hLθ : 15 * (8 / θ) ^ 4 ≤ L ^ (θ / 2) :=
    (rpow_inv_le_iff_of_pos (by positivity) (by linarith) (by positivity)).1 (by rwa [inv_div])
  rw [le_div_iff₀ (pow_pos (log_pos hL1) 4)]
  calc (12 * L ^ (1 - θ) + 3) * log L ^ 4 ≤ 15 * L ^ (1 - θ) * ((8 / θ) ^ 4 * L ^ (θ / 2)) := by
        gcongr
        · linarith [one_le_rpow hL1.le (by linarith : 0 ≤ 1 - θ)]
        · exact log_pow_four_le_mul_rpow hθ hL1.le
    _ = L ^ (1 - θ) * (15 * (8 / θ) ^ 4) * L ^ (θ / 2) := by ring
    _ ≤ L ^ (1 - θ) * L ^ (θ / 2) * L ^ (θ / 2) := by gcongr
    _ = L := by
        rw [← rpow_add (by linarith), ← rpow_add (by linarith),
          (by ring : 1 - θ + θ / 2 + θ / 2 = 1), rpow_one]

end IndepNumRandomCayleySumGraphs
