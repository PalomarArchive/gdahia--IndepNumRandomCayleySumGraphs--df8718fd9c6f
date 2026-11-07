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

Lemma B.2: let `δ, η, ε > 0` and `M = log n / (log log n) ^ 4`. Let `k` be at least
`exp ((15 * (32 / min η 1) ^ 4) ^ (8 / min η 1))`, `(16 / ε + 4) ^ (4 / min η 1)` and
`10464 * (8 / ε + 4) ^ 9 * (10 / δ + 1) ^ 8`. If `k ≤ (log n) ^ (2 - η)`, `X ⊆ ZMod n` has `k`
elements and `m ≥ δ * k ^ 2 / 10` is the size of its restricted sumset, then every
`M`-dissociated subset of `X` has at most `(2 + ε) * m / k` elements. The paper states the bound
`(2 + δ + o(1)) * m / k` for small `δ`.

If `#D < δ * k / 10` this holds since `m / k ≥ δ * k / 10`. Otherwise the isoperimetric inequality
applies to the sets of at most `k ≤ (10 / δ) * #D` vectors in `D → ℤ`. With `R = ⌊k ^ α⌋₊` for
`α = 1 / 2 + η / 8`, the deterministic form of Lemma B.2 gives
`(1 / 2 - γ) * #D * (k - k ^ 2 / (R + 1) ^ 2) ≤ #(X + X) ≤ m + k`.

## Main definitions

* `LargeDoubling.M n`: the parameter `⌊log n / (log log n) ^ 4⌋₊`.

## Main statements

* `card_le_of_isMDissociated`: Lemma B.2.
-/

@[expose] public section

open Finset Real CountingSetsWithSmallSumset
open scoped Pointwise

namespace IndepNumSparserRandomCayleyGraphs

/-- The parameter `M = log n / (log log n) ^ 4` of Appendix B, rounded down. -/
noncomputable def LargeDoubling.M (n : ℕ) : ℕ :=
  ⌊log n / log (log n) ^ 4⌋₊

lemma le_two_add_mul_div_of_half_sub_mul_le {k m d Z ε δ u : ℝ} (hk : 0 < k) (hε : 0 < ε)
    (hδ : 0 < δ) (hd : 0 ≤ d) (hm : δ * k ^ 2 / 10 ≤ m) (hZ : Z ≤ k * u)
    (hu : u ≤ ε / (4 * (4 + ε))) (hkδ : 10 / δ / k ≤ ε / 16)
    (h : (1 / 2 - ε / (4 * (2 + ε))) * d * (k - Z) ≤ m + k) :
    d ≤ (2 + ε) * m / k := by
  rw [div_div] at hkδ
  have hγ : 1 / 2 - ε / (4 * (2 + ε)) = (4 + ε) / (4 * (2 + ε)) := by
    field_simp
    ring
  have hw : k * ((16 + 3 * ε) / (4 * (4 + ε))) ≤ k - Z := by
    have : (16 + 3 * ε) / (4 * (4 + ε)) = 1 - ε / (4 * (4 + ε)) := by
      field_simp
      ring
    rw [this]
    nlinarith
  have hmk : k ≤ m * ε / 16 := by
    rw [div_le_iff₀ (by positivity)] at hkδ
    nlinarith
  have h' : (4 + ε) / (4 * (2 + ε)) * d * (k * ((16 + 3 * ε) / (4 * (4 + ε)))) ≤
      m * (16 + ε) / 16 := by
    refine (mul_le_mul_of_nonneg_left hw (mul_nonneg (by positivity) hd)).trans ?_
    rw [← hγ]
    linarith
  have h'' : d * k * (16 + 3 * ε) ≤ (2 + ε) * m * (16 + ε) := by
    have : (4 + ε) / (4 * (2 + ε)) * d * (k * ((16 + 3 * ε) / (4 * (4 + ε)))) =
        d * k * (16 + 3 * ε) / (16 * (2 + ε)) := by
      field_simp
      ring
    rw [this, div_le_div_iff₀ (by positivity) (by norm_num)] at h'
    nlinarith
  rw [le_div_iff₀ hk]
  nlinarith

/-- With `R = ⌊k ^ (1 / 2 + θ / 2)⌋₊`, the exceptional set of Lemma B.4 has at most
`k * k ^ (-θ)` points. -/
lemma sq_div_floor_rpow_add_one_sq_le {k θ : ℝ} (hk : 0 < k) :
    k ^ 2 / (⌊k ^ (1 / 2 + θ / 2)⌋₊ + 1) ^ 2 ≤ k * k ^ (-θ) := by
  have h₁ : k ^ (1 + θ) ≤ (⌊k ^ (1 / 2 + θ / 2)⌋₊ + 1) ^ 2 := by
    rw [(by ring : 1 + θ = (1 / 2 + θ / 2) * 2), rpow_mul hk.le,
      (by norm_num : (2 : ℝ) = ((2 : ℕ) : ℝ)), rpow_natCast]
    exact pow_le_pow_left₀ (by positivity) (Nat.lt_floor_add_one _).le 2
  have h₂ : k ^ (-θ) * k ^ (1 + θ) = k := by
    rw [← rpow_add hk, (by ring : -θ + (1 + θ) = 1), rpow_one]
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ k * k ^ (-θ))]

/-- The thresholds of Lemma B.2 that do not involve `η`: if
`k ≥ 10464 * (8 / ε + 4) ^ 9 * (10 / δ + 1) ^ 8` and `d ≥ δ * k / 10`, then
`10 / δ / k ≤ ε / 16` and `d` is at least the threshold of Proposition B.6 for
`γ = ε / (4 * (2 + ε))` and `C = 10 / δ`. -/
lemma div_div_le_and_le_of_le {δ ε k d : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (hk : 10464 * (8 / ε + 4) ^ 9 * (10 / δ + 1) ^ 8 ≤ k) (hd : δ * k / 10 ≤ d) :
    10 / δ / k ≤ ε / 16 ∧ 48 * (10 / δ) / (ε / (4 * (2 + ε))) ^ 2 +
      48 * (10 / δ) ^ 2 / (ε / (4 * (2 + ε))) ^ 3 +
        10368 * (10 / δ) ^ 7 / (ε / (4 * (2 + ε))) ^ 9 ≤ d := by
  set r := 8 / ε + 4 with hr
  set u := 10 / δ with hu
  have hr1 : 1 ≤ r := by linarith [(by positivity : (0 : ℝ) < 8 / ε)]
  have hu0 : 0 < u := by positivity
  have hk0 : 0 < k := lt_of_lt_of_le (by positivity) hk
  have hv (j : ℕ) (hj : j ≤ 8) : u ^ j ≤ (u + 1) ^ 8 :=
    (pow_le_pow_left₀ hu0.le (by linarith) j).trans (pow_le_pow_right₀ (by linarith) hj)
  have hr' (j : ℕ) (hj : j ≤ 9) : r ^ j ≤ r ^ 9 := pow_le_pow_right₀ hr1 hj
  have hprod (i j : ℕ) (hi : i ≤ 8) (hj : j ≤ 9) : u ^ i * r ^ j ≤ (u + 1) ^ 8 * r ^ 9 :=
    mul_le_mul (hv i hi) (hr' j hj) (by positivity) (by positivity)
  rw [(by rw [hu]; field_simp : δ * k / 10 = k / u)] at hd
  constructor
  · have her : ε * r = 8 + 4 * ε := by
      rw [hr]
      field_simp
    rw [div_le_div_iff₀ hk0 (by norm_num)]
    nlinarith [hprod 1 1 (by norm_num) (by norm_num)]
  · have hγ : (ε / (4 * (2 + ε)))⁻¹ = r := by
      rw [hr]
      field_simp
      ring
    simp only [div_eq_mul_inv _ ((ε / (4 * (2 + ε))) ^ _), ← inv_pow, hγ]
    refine le_trans ?_ hd
    rw [le_div_iff₀ hu0]
    nlinarith [hprod 2 2 (by norm_num) (by norm_num), hprod 3 3 (by norm_num) (by norm_num),
      hprod 8 9 (by norm_num) (by norm_num)]

/-- **Lemma B.2**. Let `δ, η, ε > 0` and
`k ≥ max (exp ((15 * (32 / min η 1) ^ 4) ^ (8 / min η 1)))`
`(max ((16 / ε + 4) ^ (4 / min η 1)) (10464 * (8 / ε + 4) ^ 9 * (10 / δ + 1) ^ 8))`.
If `k ≤ (log n) ^ (2 - η)` and `X ⊆ ZMod n` has `k` elements and a restricted sumset of size
`m ≥ δ * k ^ 2 / 10`, then every `LargeDoubling.M n`-dissociated subset of `X` has at most
`(2 + ε) * m / k` elements. -/
theorem card_le_of_isMDissociated {δ η ε : ℝ} (hδ : 0 < δ) (hη : 0 < η) (hε : 0 < ε) {k : ℕ}
    (hk : max (exp ((15 * (32 / min η 1) ^ 4) ^ (8 / min η 1)))
      (max ((16 / ε + 4) ^ (4 / min η 1)) (10464 * (8 / ε + 4) ^ 9 * (10 / δ + 1) ^ 8)) ≤ k)
    (n m : ℕ) [NeZero n] (X D : Finset (ZMod n)) (hkn : k ≤ log n ^ (2 - η))
    (hm : δ * k ^ 2 / 10 ≤ m) (hX : #X = k) (hXm : #(restrictedSumset X) = m) (hDX : D ⊆ X)
    (hD : IsMDissociated (LargeDoubling.M n) D) : #D ≤ (2 + ε) * m / k := by
  set θ := min η 1 / 4
  have hθ : 0 < θ := by positivity
  have hθ1 : θ ≤ 1 / 4 := by grind
  obtain ⟨hk₂, hk₃, hk₁⟩ : _ ∧ _ ∧ _ := by simpa only [max_le_iff] using hk
  have hk0 : (0 : ℝ) < k := (exp_pos _).trans_le hk₂
  have hk₃' : (k : ℝ) ^ (-θ) ≤ ε / (4 * (4 + ε)) := by
    have : 16 / ε + 4 ≤ (k : ℝ) ^ θ := by
      calc 16 / ε + 4 = ((16 / ε + 4) ^ (4 / min η 1)) ^ θ := by
            rw [← rpow_mul (by positivity),
              (by simp only [θ]; field_simp : 4 / min η 1 * θ = 1), rpow_one]
        _ ≤ (k : ℝ) ^ θ := rpow_le_rpow (by positivity) hk₃ hθ.le
    rw [rpow_neg hk0.le]
    exact (inv_anti₀ (by positivity) this).trans_eq (by field_simp; ring)
  by_cases hsmall : (#D : ℝ) < δ * k / 10
  · have : δ * k / 10 ≤ m / k := by
      rw [le_div_iff₀ hk0]
      nlinarith
    rw [mul_div_assoc]
    nlinarith [div_nonneg (Nat.cast_nonneg m) hk0.le]
  push Not at hsmall
  obtain ⟨hk₄, hB6⟩ := div_div_le_and_le_of_le hδ hε hk₁ hsmall
  have hiso (S : Finset (D → ℤ)) (hS : #S ≤ #X) :
      (1 / 2 - ε / (4 * (2 + ε))) * #D * #S ≤ #(S + unitVectors D) := by
    have := half_sub_mul_card_le_card_add_unitVectors (ι := D) (S := S)
      (γ := ε / (4 * (2 + ε))) (C := 10 / δ) (by positivity) (by positivity)
      (by rwa [Fintype.card_coe]) ?_
    · rwa [Fintype.card_coe] at this
    · rw [Fintype.card_coe, div_mul_eq_mul_div, le_div_iff₀ hδ]
      have : (#S : ℝ) ≤ k := by exact_mod_cast hX ▸ hS
      nlinarith
  have hL : (15 * (8 / θ) ^ 4) ^ (2 / θ) ≤ log n := by
    rw [(by simp only [θ]; field_simp; norm_num : 8 / θ = 32 / min η 1),
      (by simp only [θ]; field_simp; norm_num : 2 / θ = 8 / min η 1),
      le_log_iff_exp_le (by exact_mod_cast Nat.pos_of_neZero n)]
    exact hk₂.trans (by exact_mod_cast hX ▸ (card_le_univ X).trans_eq (ZMod.card n))
  have hL1 : 1 ≤ log n := by
    refine le_trans (one_le_rpow ?_ (by positivity)) hL
    nlinarith [one_le_pow₀ (n := 4) ((one_le_div hθ).2 (by linarith) : 1 ≤ 8 / θ)]
  have hkL : (k : ℝ) ≤ log n ^ (2 - 4 * θ) :=
    hkn.trans (rpow_le_rpow_of_exponent_le hL1 (by simp only [θ]; linarith [min_le_left η 1]))
  have hR : (⌊(k : ℝ) ^ (1 / 2 + θ / 2)⌋₊ : ℝ) ≤ log n ^ (1 - θ) := by
    refine (Nat.floor_le (by positivity)).trans ((rpow_le_rpow (by positivity) hkL
      (by positivity)).trans ?_)
    rw [← rpow_mul (by linarith)]
    exact rpow_le_rpow_of_exponent_le hL1 (by linarith [sq_nonneg θ,
      (by ring : (2 - 4 * θ) * (1 / 2 + θ / 2) = 1 - θ - 2 * θ ^ 2)])
  have hRM : 12 * ⌊(k : ℝ) ^ (1 / 2 + θ / 2)⌋₊ + 2 ≤ LargeDoubling.M n := by
    rw [LargeDoubling.M]
    apply Nat.le_floor
    push_cast
    linarith [rpow_add_le_div_log_pow hθ (by linarith) hL]
  have key := half_sub_mul_card_mul_le_card_add (γ := ε / (4 * (2 + ε)))
    ((div_le_iff₀ (by positivity)).2 (by linarith)) hDX hD hRM hiso
  have hXX : (#(X + X) : ℝ) ≤ m + k := by
    exact_mod_cast hXm ▸ hX ▸ card_add_le_card_restrictedSumset_add_card X
  rw [hX] at key
  exact le_two_add_mul_div_of_half_sub_mul_le hk0 hε hδ (Nat.cast_nonneg _) hm
    (sq_div_floor_rpow_add_one_sq_le hk0) hk₃' hk₄ (key.trans hXX)

end IndepNumSparserRandomCayleyGraphs
