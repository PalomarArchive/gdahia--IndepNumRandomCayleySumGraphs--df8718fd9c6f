/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import CountingSetsWithSmallSumset.RestrictedSumset
public import IndepNumSparserRandomCayleyGraphs.Dissociation.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import IndepNumSparserRandomCayleyGraphs.Analysis.LogPow
import IndepNumSparserRandomCayleyGraphs.Dissociation.Dimension
import IndepNumSparserRandomCayleyGraphs.Isoperimetry.Inequality

/-!
# Dissociated subsets of sets with large restricted sumset in `ZMod n`

Lemma B.2: let `0 < δ`, `0 < η`, `0 < ε` and `M = log n / log (log n) ^ 4`. Let `k` be at least
`exp ((15 * (32 / min η 1) ^ 4) ^ (8 / min η 1))`, `(16 / ε + 4) ^ (4 / min η 1)` and
`10464 * (8 / ε + 4) ^ 9 * (10 / δ + 1) ^ 8`. If `k ≤ (log n) ^ (2 - η)`, `X ⊆ ZMod n` has `k`
elements and `m ≥ δ * k ^ 2 / 10` is the size of its restricted sumset, then every `M`-dissociated
subset of `X` has at most `(2 + ε) * m / k` elements. The paper states the bound with `2 + δ` plus a
term that tends to zero in place of `2 + ε`, for small `δ`.

If `#D < δ * k / 10` this holds since `m / k ≥ δ * k / 10`. Otherwise the isoperimetric inequality
applies to the sets of at most `k ≤ (10 / δ) * #D` vectors in `D → ℤ`. With `R = ⌊k ^ α⌋₊` for
`α = 1 / 2 + η / 8`, the deterministic form of Lemma B.2 gives
`(1 / 2 - γ) * #D * (k - k ^ 2 / (R + 1) ^ 2) ≤ #(X + X) ≤ m + k`.

## Main definitions

* `LargeDoubling.M n`: the parameter `⌊log n / log (log n) ^ 4⌋₊`.

## Main statements

* `LargeDoubling.M_lt`: `LargeDoubling.M n < n` if `log (log n) ≥ 1`.
* `card_le_of_isMDissociated`: Lemma B.2.
-/

public section

open Finset Real CountingSetsWithSmallSumset
open scoped Pointwise

namespace IndepNumSparserRandomCayleyGraphs

/-- The parameter `M = log n / log (log n) ^ 4` of Appendix B, rounded down. -/
noncomputable def LargeDoubling.M (n : ℕ) : ℕ :=
  ⌊log n / log (log n) ^ 4⌋₊

/-- `LargeDoubling.M n ≤ log n / log (log n) ^ 4`. -/
lemma LargeDoubling.M_le (n : ℕ) : LargeDoubling.M n ≤ log n / log (log n) ^ 4 :=
  Nat.floor_le (by positivity)

/-- `LargeDoubling.M n < n` if `1 ≤ log (log n)`. -/
lemma LargeDoubling.M_lt {n : ℕ} (hlog : 1 ≤ log (log n)) : LargeDoubling.M n < n := by
  obtain rfl | hn := n.eq_zero_or_pos
  · norm_num at hlog
  rw [← Nat.cast_lt (α := ℝ)]
  grw [LargeDoubling.M_le n, div_le_self (log_natCast_nonneg n) (one_le_pow₀ hlog)]
  linarith [log_le_sub_one_of_pos (by exact_mod_cast hn : (0 : ℝ) < n)]

/-- The final estimate of Lemma B.2: if `(1 / 2 - γ) * d * (k - Z) ≤ m + k` for
`γ = ε / (4 * (2 + ε))`, the exceptional set `Z` is small and `k` is small compared to `m`, then
`d ≤ (2 + ε) * m / k`. -/
private lemma le_two_add_mul_div_of_half_sub_mul_le {k m d Z ε δ u : ℝ} (hk : 0 < k) (hε : 0 < ε)
    (hδ : 0 < δ) (hd : 0 ≤ d) (hm : δ * k ^ 2 / 10 ≤ m) (hZ : Z ≤ k * u)
    (hu : u ≤ ε / (4 * (4 + ε))) (hkδ : 10 / δ / k ≤ ε / 16)
    (h : (1 / 2 - ε / (4 * (2 + ε))) * d * (k - Z) ≤ m + k) :
    d ≤ (2 + ε) * m / k := by
  rw [le_div_iff₀ (by positivity)] at hu
  rw [div_div, div_le_div_iff₀ (by positivity) (by norm_num)] at hkδ
  have hγ : 1 / 2 - ε / (4 * (2 + ε)) = (4 + ε) / (4 * (2 + ε)) := by
    field_simp
    ring
  rw [hγ, mul_assoc, div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h
  have hZ' : 4 * (4 + ε) * Z ≤ ε * k := by
    nlinarith [mul_le_mul_of_nonneg_left hZ (by positivity : 0 ≤ 4 + ε)]
  have hmk : 16 * k ≤ ε * m := by
    nlinarith [mul_le_mul_of_nonneg_left hm hε.le]
  rw [le_div_iff₀ hk]
  nlinarith [mul_le_mul_of_nonneg_left hZ' hd,
    mul_le_mul_of_nonneg_left hmk (by positivity : 0 ≤ 2 + ε),
    mul_nonneg (mul_nonneg (by positivity : 0 ≤ 2 + ε) (by nlinarith : 0 ≤ m)) hε.le]

/-- With `R = ⌊k ^ (1 / 2 + θ / 2)⌋₊`, the exceptional set of Lemma B.4 has at most `k * k ^ (-θ)`
points. -/
private lemma sq_div_floor_rpow_add_one_sq_le {k θ : ℝ} (hk : 0 < k) :
    k ^ 2 / (⌊k ^ (1 / 2 + θ / 2)⌋₊ + 1) ^ 2 ≤ k * k ^ (-θ) := by
  have h : k ^ (1 + θ) ≤ (⌊k ^ (1 / 2 + θ / 2)⌋₊ + 1) ^ 2 := by
    rw [(by ring : 1 + θ = (1 / 2 + θ / 2) * 2), rpow_mul hk.le, rpow_two]
    gcongr
    exact (Nat.lt_floor_add_one _).le
  rw [div_le_iff₀ (by positivity)]
  grw [← h]
  rw [mul_assoc, ← rpow_add hk, (by ring : -θ + (1 + θ) = 1), rpow_one, sq]

/-- If `0 < θ` and `k ≥ (16 / ε + 4) ^ θ⁻¹`, then `k ^ (-θ) ≤ ε / (4 * (4 + ε))`. -/
private lemma rpow_neg_le_div_of_rpow_inv_le {k θ ε : ℝ} (hθ : 0 < θ) (hε : 0 < ε)
    (hk : (16 / ε + 4) ^ θ⁻¹ ≤ k) :
    k ^ (-θ) ≤ ε / (4 * (4 + ε)) := by
  have h : 16 / ε + 4 ≤ k ^ θ := by
    grw [← hk, ← rpow_mul (by positivity), inv_mul_cancel₀ hθ.ne', rpow_one]
  rw [rpow_neg ((by positivity : 0 ≤ (16 / ε + 4) ^ θ⁻¹).trans hk)]
  grw [← h]
  field_simp
  linarith

/-- If `0 ≤ u`, `1 ≤ r`, `i ≤ 8` and `j ≤ 9`, then `u ^ i * r ^ j ≤ (u + 1) ^ 8 * r ^ 9`. -/
private lemma pow_mul_pow_le_add_one_pow_mul_pow {u r : ℝ} (hu : 0 ≤ u) (hr : 1 ≤ r) {i j : ℕ}
    (hi : i ≤ 8) (hj : j ≤ 9) :
    u ^ i * r ^ j ≤ (u + 1) ^ 8 * r ^ 9 := by
  gcongr
  grw [← pow_le_pow_right₀ (by linarith : 1 ≤ u + 1) hi]
  gcongr
  linarith

/-- If `k ≥ 10464 * (8 / ε + 4) ^ 9 * (10 / δ + 1) ^ 8`, then `10 / δ / k ≤ ε / 16`. -/
private lemma div_div_le_div_of_mul_pow_le {δ ε k : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (hk : 10464 * (8 / ε + 4) ^ 9 * (10 / δ + 1) ^ 8 ≤ k) :
    10 / δ / k ≤ ε / 16 := by
  have h := pow_mul_pow_le_add_one_pow_mul_pow (u := 10 / δ) (r := 8 / ε + 4) (by positivity)
    (by linarith [(by positivity : 0 < 8 / ε)]) (i := 1) (j := 1) (by norm_num) (by norm_num)
  have hεr : ε * (10 / δ * (8 / ε + 4)) = 10 / δ * (8 + 4 * ε) := by field_simp
  rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hk) (by norm_num)]
  rw [pow_one, pow_one] at h
  nlinarith [mul_le_mul_of_nonneg_left h hε.le, mul_le_mul_of_nonneg_left hk hε.le,
    (by positivity : 0 < 10 / δ * ε)]

/-- If `k ≥ 10464 * (8 / ε + 4) ^ 9 * (10 / δ + 1) ^ 8` and `d ≥ δ * k / 10`, then `d` is at least
the threshold of Proposition B.6 for `γ = ε / (4 * (2 + ε))` and `C = 10 / δ`. -/
private lemma div_sq_add_div_pow_three_add_div_pow_nine_le {δ ε k d : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (hk : 10464 * (8 / ε + 4) ^ 9 * (10 / δ + 1) ^ 8 ≤ k) (hd : δ * k / 10 ≤ d) :
    48 * (10 / δ) / (ε / (4 * (2 + ε))) ^ 2 + 48 * (10 / δ) ^ 2 / (ε / (4 * (2 + ε))) ^ 3 +
      10368 * (10 / δ) ^ 7 / (ε / (4 * (2 + ε))) ^ 9 ≤ d := by
  have hr : 1 ≤ 8 / ε + 4 := by linarith [(by positivity : 0 < 8 / ε)]
  have hγ : (ε / (4 * (2 + ε)))⁻¹ = 8 / ε + 4 := by
    field_simp
    ring
  simp only [div_eq_mul_inv _ ((ε / (4 * (2 + ε))) ^ _), ← inv_pow, hγ]
  grw [← hd, (by field_simp : δ * k / 10 = k / (10 / δ))]
  rw [le_div_iff₀ (by positivity)]
  nlinarith [pow_mul_pow_le_add_one_pow_mul_pow (by positivity : 0 ≤ 10 / δ) hr (i := 2) (j := 2)
      (by norm_num) (by norm_num),
    pow_mul_pow_le_add_one_pow_mul_pow (by positivity : 0 ≤ 10 / δ) hr (i := 3) (j := 3)
      (by norm_num) (by norm_num),
    pow_mul_pow_le_add_one_pow_mul_pow (by positivity : 0 ≤ 10 / δ) hr (i := 8) (j := 9)
      (by norm_num) (by norm_num)]

/-- If `0 < θ`, `θ ≤ 1 / 4`, `4 * θ ≤ η`, `log n ≥ (15 * (8 / θ) ^ 4) ^ (2 / θ)` and
`k ≤ log n ^ (2 - η)`, then `R = ⌊k ^ (1 / 2 + θ / 2)⌋₊` satisfies `12 * R + 2 ≤ LargeDoubling.M n`.
-/
private lemma twelve_mul_floor_rpow_add_two_le {θ η k : ℝ} {n : ℕ} (hθ : 0 < θ) (hθ1 : θ ≤ 1 / 4)
    (hθη : 4 * θ ≤ η) (hk : 0 ≤ k) (hL : (15 * (8 / θ) ^ 4) ^ (2 / θ) ≤ log n)
    (hkn : k ≤ log n ^ (2 - η)) :
    12 * ⌊k ^ (1 / 2 + θ / 2)⌋₊ + 2 ≤ LargeDoubling.M n := by
  have hL1 : 1 ≤ log n := by
    grw [← hL]
    apply one_le_rpow _ (by positivity)
    nlinarith [one_le_pow₀ (n := 4) ((one_le_div hθ).2 (by linarith) : 1 ≤ 8 / θ)]
  rw [LargeDoubling.M]
  apply Nat.le_floor
  push_cast
  grw [Nat.floor_le (by positivity), hkn, ← rpow_mul (by linarith),
    rpow_le_rpow_of_exponent_le hL1 (by nlinarith : (2 - η) * (1 / 2 + θ / 2) ≤ 1 - θ)]
  linarith [rpow_add_le_div_log_pow hθ (by linarith) hL]

/-- **Lemma B.2**. Let `0 < δ`, `0 < η`, `0 < ε`, and let `k` be at least
`exp ((15 * (32 / min η 1) ^ 4) ^ (8 / min η 1))`, `(16 / ε + 4) ^ (4 / min η 1)` and
`10464 * (8 / ε + 4) ^ 9 * (10 / δ + 1) ^ 8`. If `k ≤ (log n) ^ (2 - η)` and `X ⊆ ZMod n` has `k`
elements and a restricted sumset of size `m ≥ δ * k ^ 2 / 10`, then every
`LargeDoubling.M n`-dissociated subset of `X` has at most `(2 + ε) * m / k` elements. -/
lemma card_le_of_isMDissociated {δ η ε : ℝ} (hδ : 0 < δ) (hη : 0 < η) (hε : 0 < ε) {k : ℕ}
    (hk : max (exp ((15 * (32 / min η 1) ^ 4) ^ (8 / min η 1)))
      (max ((16 / ε + 4) ^ (4 / min η 1)) (10464 * (8 / ε + 4) ^ 9 * (10 / δ + 1) ^ 8)) ≤ k)
    {n m : ℕ} [NeZero n] {X D : Finset (ZMod n)} (hkn : k ≤ log n ^ (2 - η))
    (hm : δ * k ^ 2 / 10 ≤ m) (hX : #X = k) (hXm : #(restrictedSumset X) = m) (hDX : D ⊆ X)
    (hD : IsMDissociated (LargeDoubling.M n) D) : #D ≤ (2 + ε) * m / k := by
  subst hX
  rw [max_le_iff, max_le_iff] at hk
  obtain ⟨hk₂, hk₃, hk₁⟩ := hk
  have hk0 : (0 : ℝ) < #X := (exp_pos _).trans_le hk₂
  obtain hsmall | hsmall := lt_or_ge (#D : ℝ) (δ * #X / 10)
  · rw [mul_div_assoc]
    nlinarith [div_nonneg (Nat.cast_nonneg m) hk0.le,
      (le_div_iff₀ hk0).2 (by nlinarith : δ * #X / 10 * #X ≤ m)]
  have hL : (15 * (8 / (min η 1 / 4)) ^ 4) ^ (2 / (min η 1 / 4)) ≤ log n := by
    rw [(by ring : 8 / (min η 1 / 4) = 32 / min η 1), (by ring : 2 / (min η 1 / 4) = 8 / min η 1),
      le_log_iff_exp_le (by exact_mod_cast Nat.pos_of_neZero n)]
    exact hk₂.trans (by exact_mod_cast (card_le_univ X).trans_eq (ZMod.card n))
  have hiso (S : Finset (D → ℤ)) (hS : #S ≤ #X) :
      (1 / 2 - ε / (4 * (2 + ε))) * #D * #S ≤ #(S + unitVectors D) := by
    rw [← Fintype.card_coe D]
    refine half_sub_mul_card_le_card_add_unitVectors (C := 10 / δ) (by positivity) (by positivity)
      ?_ ?_
    · rw [Fintype.card_coe]
      exact div_sq_add_div_pow_three_add_div_pow_nine_le hδ hε hk₁ hsmall
    · rw [Fintype.card_coe, div_mul_eq_mul_div, le_div_iff₀ hδ]
      nlinarith [(by exact_mod_cast hS : (#S : ℝ) ≤ #X)]
  refine le_two_add_mul_div_of_half_sub_mul_le hk0 hε hδ (Nat.cast_nonneg _) hm
    (sq_div_floor_rpow_add_one_sq_le (θ := min η 1 / 4) hk0)
    (rpow_neg_le_div_of_rpow_inv_le (by positivity) hε ?_) (div_div_le_div_of_mul_pow_le hδ hε hk₁)
    ?_
  · rwa [inv_div]
  grw [half_sub_mul_card_mul_le_card_add ((div_le_iff₀ (by positivity)).2 (by linarith)) hDX hD
    (twelve_mul_floor_rpow_add_two_le (by positivity) (by grind) (by grind) (Nat.cast_nonneg _) hL
      hkn) hiso]
  exact_mod_cast hXm ▸ card_add_le_card_restrictedSumset_add_card X

end IndepNumSparserRandomCayleyGraphs
