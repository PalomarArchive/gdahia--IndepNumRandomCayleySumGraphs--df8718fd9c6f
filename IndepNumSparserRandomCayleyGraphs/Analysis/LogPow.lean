/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Powers of logarithms against powers

Two inequalities between `L`, `log L` and real powers of `L`, with explicit thresholds on `L`. In
Appendix B they are applied with `L = log n`.

## Main statements

* `rpow_add_le_div_log_pow`: `12 * L ^ (1 - θ) + 3 ≤ L / log L ^ 4` for
  `L ≥ (15 * (8 / θ) ^ 4) ^ (2 / θ)`, if `0 < θ ≤ 1`.
* `div_log_pow_add_le`: `3 * L / log L ^ 3 + 3 * log L ≤ θ * L` for `L ≥ exp (24 / θ)`, if
  `0 < θ ≤ 1`.
-/

@[expose] public section

open Real

namespace IndepNumSparserRandomCayleyGraphs

lemma rpow_add_le_div_log_pow {θ L : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hL : (15 * (8 / θ) ^ 4) ^ (2 / θ) ≤ L) : 12 * L ^ (1 - θ) + 3 ≤ L / log L ^ 4 := by
  have hB : 1 < 15 * (8 / θ) ^ 4 := by
    nlinarith [one_le_pow₀ (n := 4) ((one_le_div hθ).2 (by linarith) : 1 ≤ 8 / θ)]
  have hL1 : 1 < L := (one_lt_rpow hB (by positivity)).trans_le hL
  have hL0 : 0 < L := by linarith
  have hlog : 0 < log L := log_pos hL1
  have hlogL : log L ^ 4 ≤ (8 / θ) ^ 4 * L ^ (θ / 2) := by
    have h := log_le_rpow_div hL0.le (by positivity : 0 < θ / 8)
    calc log L ^ 4 ≤ (L ^ (θ / 8) / (θ / 8)) ^ 4 := pow_le_pow_left₀ hlog.le h 4
      _ = (8 / θ) ^ 4 * L ^ (θ / 2) := by
          rw [div_pow, ← rpow_natCast, ← rpow_mul hL0.le]
          field_simp
          ring_nf
  have hLθ : 15 * (8 / θ) ^ 4 ≤ L ^ (θ / 2) := by
    calc 15 * (8 / θ) ^ 4 = ((15 * (8 / θ) ^ 4) ^ (2 / θ)) ^ (θ / 2) := by
          rw [← rpow_mul (by linarith), div_mul_div_comm, mul_comm 2 θ,
            div_self (by positivity), rpow_one]
      _ ≤ L ^ (θ / 2) := rpow_le_rpow (by positivity) hL (by positivity)
  have h1θ : 1 ≤ L ^ (1 - θ) := one_le_rpow hL1.le (by linarith)
  have hsplit : L ^ (1 - θ) * L ^ (θ / 2) * L ^ (θ / 2) = L := by
    rw [← rpow_add hL0, ← rpow_add hL0, (by ring : 1 - θ + θ / 2 + θ / 2 = 1), rpow_one]
  rw [le_div_iff₀ (by positivity)]
  calc (12 * L ^ (1 - θ) + 3) * log L ^ 4 ≤ 15 * L ^ (1 - θ) * ((8 / θ) ^ 4 * L ^ (θ / 2)) :=
        mul_le_mul (by linarith) hlogL (by positivity) (by positivity)
    _ = L ^ (1 - θ) * (15 * (8 / θ) ^ 4) * L ^ (θ / 2) := by ring
    _ ≤ L ^ (1 - θ) * L ^ (θ / 2) * L ^ (θ / 2) := by gcongr
    _ = L := hsplit

lemma div_log_pow_add_le {θ L : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hL : exp (24 / θ) ≤ L) :
    3 * L / log L ^ 3 + 3 * log L ≤ θ * L := by
  have hL0 : 0 < L := (exp_pos _).trans_le hL
  have hx : 24 / θ ≤ log L := by rwa [le_log_iff_exp_le hL0]
  have h24 : 24 ≤ 24 / θ := by rw [le_div_iff₀ hθ]; nlinarith
  set x := log L
  have hx1 : 1 ≤ x := by linarith
  have hx3 : x ≤ x ^ 3 := le_self_pow₀ hx1 (by norm_num)
  have hLx : x ^ 2 / 2 ≤ L := by
    have := Real.pow_div_factorial_le_exp (x := x) (by linarith) 2
    rw [exp_log hL0] at this
    simpa using this
  have hθx : 24 ≤ θ * x := by rwa [div_le_iff₀ hθ, mul_comm] at hx
  have h₁ : 3 * L / x ^ 3 ≤ θ * L / 8 := by
    rw [div_le_iff₀ (by positivity)]
    have : 24 ≤ θ * x ^ 3 := by
      nlinarith [mul_le_mul hθx (one_le_pow₀ (n := 2) hx1) zero_le_one (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left this hL0.le]
  have h₂ : 3 * x ≤ θ * L / 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hLx hθ.le, mul_le_mul_of_nonneg_right hθx (by linarith :
      (0 : ℝ) ≤ x)]
  linarith

end IndepNumSparserRandomCayleyGraphs
