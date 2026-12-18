/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import IndepNumRandomCayleySumGraphs.Grid.Basic
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Basic.Real.Basic
import IndepNumRandomCayleySumGraphs.Isoperimetry.Codegree
import TauCeti.Data.Finset.Basic

/-!
# The isoperimetric inequality in the grid

Proposition B.6: for all `0 < γ` and `0 < C`, if
`48 * C / γ ^ 2 + 48 * C ^ 2 / γ ^ 3 + 10368 * C ^ 7 / γ ^ 9 ≤ Fintype.card ι`, every
`S : Finset (ι → ℤ)` with `#S ≤ C * Fintype.card ι` satisfies
`(1 / 2 - γ) * Fintype.card ι * #S ≤ #(S + unitVectors ι)`. The paper takes this from the
isoperimetric inequality of Wang and Wang. Here it is proved by counting. With `N = #S` and
`d = Fintype.card ι`, the excess `d * N - #(S + unitVectors ι)` is the sum of
`#(lowerCoords S y) - 1` over `y ∈ S + unitVectors ι`. For a threshold `t`, the points with at least
`t` lower coordinates contribute at most `N ^ 2 / (t - 1)`. Each other point `y` contributes at most
half the number of pairs of its lower coordinates, that is, half the number of adjacent triples
through `y`. Among these, the triples through a point with at least `t` upper coordinates number at
most `(d - 1) * (N + b ^ 2)`, where `b ≤ N ^ 2 / (t * (t - 1))` counts these points, and the
remaining triples are sparse.

## Main statements

* `half_sub_mul_card_le_card_add_unitVectors`: Proposition B.6.
-/

public section

open Finset
open scoped Pointwise

namespace IndepNumRandomCayleySumGraphs

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset (ι → ℤ)) {t : ℕ}

/-- A point `y` with fewer than `t` lower coordinates contributes `#(lowerCoords S y) - 1`, at most
half the number of adjacent triples through `y`. Each of these triples is sparse or passes through a
point with at least `t` upper coordinates. -/
private lemma two_mul_sum_card_lowerCoords_sub_one_le (t : ℕ) :
    2 * ∑ y ∈ S + unitVectors ι with ¬t ≤ #(lowerCoords S y), (#(lowerCoords S y) - 1) ≤
      #(sparseTriples S t) +
        ∑ z ∈ S - unitVectors ι with t ≤ #(upperCoords S z), #(upperCoords S z).offDiag := by
  rw [mul_sum]
  grw [sum_le_sum fun y _ ↦ two_mul_card_sub_one_le_card_offDiag (lowerCoords S y),
    sum_card_offDiag_lowerCoords_filter, sum_card_offDiag_upperCoords_filter, ← card_union_le]
  apply card_le_card
  rintro ⟨s, i, j⟩ hp
  simp only [mem_sparseTriples, mem_adjTriples, mem_filter, mem_union, not_le] at hp ⊢
  grind

/-- The isoperimetric inequality as an inequality of natural numbers, with error terms for the
points with at least `t` lower coordinates, for the sparse triples and for the points with at least
`t` upper coordinates. -/
private lemma card_mul_card_add_card_le [Nonempty ι] (t : ℕ) :
    Fintype.card ι * #S + #S ≤ 2 * #(S + unitVectors ι) +
      2 * ∑ y ∈ S + unitVectors ι with t ≤ #(lowerCoords S y), #(lowerCoords S y) +
      #(sparseTriples S t) +
      Fintype.card ι * #{z ∈ S - unitVectors ι | t ≤ #(upperCoords S z)} ^ 2 := by
  have h := card_mul_card_eq_card_add_add_sum S
  rw [← sum_filter_add_sum_filter_not _ fun y ↦ t ≤ #(lowerCoords S y)] at h
  have h' : ∑ y ∈ S + unitVectors ι with t ≤ #(lowerCoords S y), (#(lowerCoords S y) - 1) ≤
      ∑ y ∈ S + unitVectors ι with t ≤ #(lowerCoords S y), #(lowerCoords S y) := by
    gcongr with y
    exact Nat.sub_le _ _
  nlinarith [two_mul_sum_card_lowerCoords_sub_one_le S t,
    sum_card_offDiag_upperCoords_add_le S {z ∈ S - unitVectors ι | t ≤ #(upperCoords S z)},
    Nat.mul_le_mul_left (Fintype.card ι)
      (card_offDiag_le_sq {z ∈ S - unitVectors ι | t ≤ #(upperCoords S z)})]

/-- For `t ≥ 16`, the points with at least `t` lower coordinates carry at most `2 * #S ^ 2 / t`
lower coordinates. -/
private lemma two_mul_sum_card_lowerCoords_le (ht : 16 ≤ t) :
    2 * ∑ y ∈ S + unitVectors ι with t ≤ #(lowerCoords S y), (#(lowerCoords S y) : ℝ) ≤
      4 * #S ^ 2 / t := by
  have h := mul_sum_card_lowerCoords_le S t
  grw [card_offDiag_le_sq, ← Nat.cast_le (α := ℝ)] at h
  push_cast [Nat.cast_sub (by grind : 1 ≤ t)] at h
  have ht' : (16 : ℝ) ≤ t := by exact_mod_cast ht
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sum_nonneg fun y (_ : y ∈ {y ∈ S + unitVectors ι | t ≤ #(lowerCoords S y)}) ↦
    (Nat.cast_nonneg #(lowerCoords S y) : (0 : ℝ) ≤ _)]

/-- For `t ≥ 16`, at most `2 * #S ^ 2 / t ^ 2` points have at least `t` upper coordinates. The
statement bounds the square of their number. -/
private lemma sq_card_filter_upperCoords_le (ht : 16 ≤ t) :
    (#{z ∈ S - unitVectors ι | t ≤ #(upperCoords S z)} : ℝ) ^ 2 ≤ 4 * #S ^ 4 / t ^ 4 := by
  have h := mul_card_filter_le_card_offDiag S t
  grw [card_offDiag_le_sq, ← Nat.cast_le (α := ℝ)] at h
  push_cast [Nat.cast_sub (by grind : 1 ≤ t)] at h
  have ht' : (16 : ℝ) ≤ t := by exact_mod_cast ht
  have hB : #{z ∈ S - unitVectors ι | t ≤ #(upperCoords S z)} * (t : ℝ) ^ 2 ≤ 2 * #S ^ 2 := by
    nlinarith [mul_nonneg
      (by positivity : (0 : ℝ) ≤ #{z ∈ S - unitVectors ι | t ≤ #(upperCoords S z)} * t)
      (by linarith : (0 : ℝ) ≤ t - 2)]
  rw [le_div_iff₀ (by positivity)]
  nlinarith [mul_self_le_mul_self (by positivity) hB]

/-- For `t ≥ 16`, there are at most `#S + #S * √(3 * #S * t)` sparse triples. -/
private lemma card_sparseTriples_le_add_mul_sqrt (ht : 16 ≤ t) :
    #(sparseTriples S t) ≤ #S + #S * √(3 * #S * t) := by
  grw [card_sparseTriples_le]
  gcongr #S + #S * √?_
  linarith [mul_le_mul_of_nonneg_left (by exact_mod_cast ht : (16 : ℝ) ≤ t)
    (by positivity : (0 : ℝ) ≤ #S)]

/-- The isoperimetric inequality in the grid, with an explicit error term depending on a threshold
`t ≥ 16`. -/
private lemma card_mul_card_le (ht : 16 ≤ t) :
    Fintype.card ι * #S ≤ 2 * #(S + unitVectors ι) + 4 * #S ^ 2 / t +
      4 * Fintype.card ι * #S ^ 4 / t ^ 4 + #S * √(3 * #S * t) := by
  obtain hι | hι := isEmpty_or_nonempty ι
  · simp only [Fintype.card_eq_zero, Nat.cast_zero, zero_mul]
    positivity
  have h := card_mul_card_add_card_le S t
  rw [← Nat.cast_le (α := ℝ)] at h
  push_cast at h
  nlinarith [two_mul_sum_card_lowerCoords_le S ht,
    card_sparseTriples_le_add_mul_sqrt S ht,
    mul_le_mul_of_nonneg_left (sq_card_filter_upperCoords_le S ht)
      (Nat.cast_nonneg (α := ℝ) (Fintype.card ι)),
    (by ring : Fintype.card ι * (4 * #S ^ 4 / t ^ 4 : ℝ) = 4 * Fintype.card ι * #S ^ 4 / t ^ 4)]

variable {S}

/-- The first error term: if `0 ≤ N`, `0 ≤ d`, `0 < t`, `N ≤ C * d` and `8 * C ≤ γ * t`, then
`4 * N ^ 2 / t ≤ γ / 2 * d * N`. -/
private lemma four_mul_sq_div_le {N d t C γ : ℝ} (hN : 0 ≤ N) (hd : 0 ≤ d) (ht : 0 < t)
    (hS : N ≤ C * d) (h₁ : 8 * C ≤ γ * t) : 4 * N ^ 2 / t ≤ γ / 2 * d * N := by
  rw [div_le_iff₀ ht]
  nlinarith [mul_le_mul_of_nonneg_left hS hN, mul_le_mul_of_nonneg_left h₁ (mul_nonneg hd hN)]

/-- The second error term: if `0 ≤ N`, `0 ≤ d`, `0 < t`, `N ≤ C * d` and
`8 * C ^ 3 * d ^ 3 ≤ γ * t ^ 4`, then `4 * d * N ^ 4 / t ^ 4 ≤ γ / 2 * d * N`. -/
private lemma four_mul_mul_pow_four_div_pow_four_le {N d t C γ : ℝ} (hN : 0 ≤ N) (hd : 0 ≤ d)
    (ht : 0 < t) (hS : N ≤ C * d) (h₂ : 8 * C ^ 3 * d ^ 3 ≤ γ * t ^ 4) :
    4 * d * N ^ 4 / t ^ 4 ≤ γ / 2 * d * N := by
  have hN3 : 8 * N ^ 3 ≤ γ * t ^ 4 := by nlinarith [pow_le_pow_left₀ hN hS 3, mul_pow C d 3]
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hN3 (mul_nonneg hd hN)]

/-- The third error term: if `0 ≤ N`, `0 ≤ d`, `0 ≤ t`, `0 ≤ γ`, `N ≤ C * d` and
`3 * C * t ≤ γ ^ 2 * d`, then `N * √(3 * N * t) ≤ γ * d * N`. -/
private lemma mul_sqrt_three_mul_mul_le {N d t C γ : ℝ} (hN : 0 ≤ N) (hd : 0 ≤ d) (ht : 0 ≤ t)
    (hγ : 0 ≤ γ) (hS : N ≤ C * d) (h₃ : 3 * C * t ≤ γ ^ 2 * d) :
    N * √(3 * N * t) ≤ γ * d * N := by
  rw [mul_comm (γ * d) N]
  gcongr
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  nlinarith [mul_le_mul_of_nonneg_left hS (by positivity : (0 : ℝ) ≤ 3 * t),
    mul_le_mul_of_nonneg_left h₃ hd]

/-- The isoperimetric inequality for a threshold `t ≥ 16`: if `#S ≤ C * Fintype.card ι`,
`8 * C ≤ γ * t`, `8 * C ^ 3 * Fintype.card ι ^ 3 ≤ γ * t ^ 4` and
`3 * C * t ≤ γ ^ 2 * Fintype.card ι`, then
`(1 / 2 - γ) * Fintype.card ι * #S ≤ #(S + unitVectors ι)`. -/
private lemma half_sub_mul_card_le_card_add {γ C : ℝ} (hγ : 0 ≤ γ) (ht : 16 ≤ t)
    (hS : #S ≤ C * Fintype.card ι) (h₁ : 8 * C ≤ γ * t)
    (h₂ : 8 * C ^ 3 * Fintype.card ι ^ 3 ≤ γ * t ^ 4) (h₃ : 3 * C * t ≤ γ ^ 2 * Fintype.card ι) :
    (1 / 2 - γ) * Fintype.card ι * #S ≤ #(S + unitVectors ι) := by
  have ht' : (0 : ℝ) < t := by exact_mod_cast (by grind : 0 < t)
  linarith [card_mul_card_le S ht,
    four_mul_sq_div_le (by positivity) (by positivity) ht' hS h₁,
    four_mul_mul_pow_four_div_pow_four_le (by positivity) (by positivity) ht' hS h₂,
    mul_sqrt_three_mul_mul_le (by positivity) (by positivity) ht'.le hγ hS h₃]

/-- The isoperimetric inequality for the threshold `⌊τ⌋₊`, with conditions on the real number `τ`.
-/
private lemma half_sub_mul_card_le_card_add_real {γ C τ : ℝ} (hγ : 0 ≤ γ) (hC : 0 ≤ C)
    (hS : #S ≤ C * Fintype.card ι) (hτ : 16 ≤ τ) (h₁ : 16 * C ≤ γ * τ)
    (h₂ : 128 * C ^ 3 * Fintype.card ι ^ 3 ≤ γ * τ ^ 4) (h₃ : 3 * C * τ ≤ γ ^ 2 * Fintype.card ι) :
    (1 / 2 - γ) * Fintype.card ι * #S ≤ #(S + unitVectors ι) := by
  have hfl := Nat.floor_le (by positivity : 0 ≤ τ)
  have hlow : τ / 2 ≤ ⌊τ⌋₊ := by linarith [Nat.lt_floor_add_one τ]
  apply half_sub_mul_card_le_card_add hγ (Nat.le_floor (by exact_mod_cast hτ)) hS
  · nlinarith
  · nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlow 4) hγ]
  · nlinarith

/-- **Isoperimetric inequality in the grid** (Proposition B.6). Let `0 < γ` and `0 < C`. Every
`S : Finset (ι → ℤ)` with `#S ≤ C * Fintype.card ι` satisfies
`(1 / 2 - γ) * Fintype.card ι * #S ≤ #(S + unitVectors ι)`, provided that
`48 * C / γ ^ 2 + 48 * C ^ 2 / γ ^ 3 + 10368 * C ^ 7 / γ ^ 9 ≤ Fintype.card ι`. -/
lemma half_sub_mul_card_le_card_add_unitVectors {γ C : ℝ} (hγ : 0 < γ) (hC : 0 < C)
    (hd : 48 * C / γ ^ 2 + 48 * C ^ 2 / γ ^ 3 + 10368 * C ^ 7 / γ ^ 9 ≤ Fintype.card ι)
    (hS : #S ≤ C * Fintype.card ι) :
    (1 / 2 - γ) * Fintype.card ι * #S ≤ #(S + unitVectors ι) := by
  have h₁ : 48 * C / γ ^ 2 ≤ Fintype.card ι := by
    linarith [(by positivity : 0 ≤ 48 * C ^ 2 / γ ^ 3), (by positivity : 0 ≤ 10368 * C ^ 7 / γ ^ 9)]
  have h₂ : 48 * C ^ 2 / γ ^ 3 ≤ Fintype.card ι := by
    linarith [(by positivity : 0 ≤ 48 * C / γ ^ 2), (by positivity : 0 ≤ 10368 * C ^ 7 / γ ^ 9)]
  have h₃ : 10368 * C ^ 7 / γ ^ 9 ≤ Fintype.card ι := by
    linarith [(by positivity : 0 ≤ 48 * C / γ ^ 2), (by positivity : 0 ≤ 48 * C ^ 2 / γ ^ 3)]
  rw [div_le_iff₀ (by positivity)] at h₁ h₂ h₃
  apply half_sub_mul_card_le_card_add_real (τ :=γ ^ 2 * Fintype.card ι / (3 * C)) hγ.le hC.le hS
  · rw [le_div_iff₀ (by positivity)]
    linarith
  · rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    nlinarith
  · rw [div_pow, mul_div_assoc', le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h₃ (by positivity : (0 : ℝ) ≤ Fintype.card ι ^ 3)]
  · rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    linarith

end IndepNumRandomCayleySumGraphs
