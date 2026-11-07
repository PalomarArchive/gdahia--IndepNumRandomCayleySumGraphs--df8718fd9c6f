/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import IndepNumSparserRandomCayleyGraphs.Isoperimetry.Codegree

/-!
# The isoperimetric inequality in the grid

Proposition B.6: for all `γ > 0` and `C > 0`, if
`Fintype.card ι ≥ 48 * C / γ ^ 2 + 48 * C ^ 2 / γ ^ 3 + 10368 * C ^ 7 / γ ^ 9`, every
`S : Finset (ι → ℤ)` with `#S ≤ C * Fintype.card ι` satisfies
`#(S + unitVectors ι) ≥ (1 / 2 - γ) * Fintype.card ι * #S`. The paper takes this from the
isoperimetric inequality of Wang and Wang. Here it is proved by counting. With
`N = #S` and `d = Fintype.card ι`, the excess `d * N - #(S + unitVectors ι)` is the sum of
`#(lowerCoords S y) - 1` over `y ∈ S + unitVectors ι`. For a threshold `t`, the points with at
least `t` lower coordinates contribute at most `N ^ 2 / (t - 1)`. Each other point `y`
contributes at most half the number of pairs of its lower coordinates, that is, half the number
of adjacent triples through `y`. Among these, the triples through a point with at least `t`
upper coordinates number at most `(d - 1) * (N + b ^ 2)`, where `b ≤ N ^ 2 / (t * (t - 1))`
counts these points, and the remaining triples are sparse.

## Main statements

* `card_mul_card_le`: an explicit isoperimetric inequality depending on the threshold `t`.
* `half_sub_mul_card_le_card_add_unitVectors`: Proposition B.6.
-/

@[expose] public section

open Finset
open scoped Pointwise

namespace IndepNumSparserRandomCayleyGraphs

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Finset (ι → ℤ)} {t : ℕ}

lemma card_mul_card_add_card_le [Nonempty ι] (t : ℕ) :
    Fintype.card ι * #S + #S ≤ 2 * #(S + unitVectors ι) +
      2 * ∑ y ∈ S + unitVectors ι with t ≤ #(lowerCoords S y), #(lowerCoords S y) +
      #(sparseTriples S t) +
      Fintype.card ι * #{z ∈ S - unitVectors ι | t ≤ #(upperCoords S z)} ^ 2 := by
  set B := ({z ∈ S - unitVectors ι | t ≤ #(upperCoords S z)} : Finset _)
  have h₁ := card_mul_card_eq_card_add_add_sum (S := S)
  rw [← sum_filter_add_sum_filter_not _ fun y ↦ t ≤ #(lowerCoords S y)] at h₁
  have h₂ : ∑ y ∈ S + unitVectors ι with t ≤ #(lowerCoords S y), (#(lowerCoords S y) - 1) ≤
      ∑ y ∈ S + unitVectors ι with t ≤ #(lowerCoords S y), #(lowerCoords S y) := by
    apply sum_le_sum
    grind
  have h₃ : 2 * ∑ y ∈ S + unitVectors ι with ¬t ≤ #(lowerCoords S y), (#(lowerCoords S y) - 1) ≤
      #(sparseTriples S t) + ∑ z ∈ B, #(upperCoords S z).offDiag := by
    rw [mul_sum]
    refine (sum_le_sum fun y _ ↦ two_mul_card_sub_one_le_card_offDiag _).trans ?_
    rw [sum_card_offDiag_lowerCoords_filter, sum_card_offDiag_upperCoords_filter]
    refine (card_le_card ?_).trans (card_union_le _ _)
    intro p hp
    simp only [sparseTriples, mem_filter, mem_union, not_le] at hp ⊢
    grind
  nlinarith [sum_card_offDiag_upperCoords_add_le (S := S) B,
    Nat.mul_le_mul_left (Fintype.card ι) (card_offDiag_le_sq B)]

/-- **Isoperimetric inequality in the grid**, with an explicit error term depending on a
threshold `t ≥ 16`. -/
lemma card_mul_card_le (ht : 16 ≤ t) :
    Fintype.card ι * #S ≤ 2 * #(S + unitVectors ι) + 4 * #S ^ 2 / t +
      4 * Fintype.card ι * #S ^ 4 / t ^ 4 + #S * √(3 * #S * t) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp only [Fintype.card_eq_zero, Nat.cast_zero, zero_mul]
    positivity
  have h := card_mul_card_add_card_le (S := S) t
  have hbig := (mul_sum_card_lowerCoords_le (S := S) t).trans (card_offDiag_le_sq S)
  have hB := (mul_card_filter_le_card_offDiag (S := S) t).trans (card_offDiag_le_sq S)
  have ht₁ : ((t - 1 : ℕ) : ℝ) = t - 1 := by
    rw [Nat.cast_sub (by grind), Nat.cast_one]
  rw [← Nat.cast_le (α := ℝ)] at h hbig hB
  push_cast [ht₁] at h hbig hB
  have ht' : (16 : ℝ) ≤ t := by exact_mod_cast ht
  have h₁ : 2 * ∑ y ∈ S + unitVectors ι with t ≤ #(lowerCoords S y), (#(lowerCoords S y) : ℝ) ≤
      4 * #S ^ 2 / t := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sum_nonneg fun y (_ : y ∈ {y ∈ S + unitVectors ι | t ≤ #(lowerCoords S y)}) ↦
      (Nat.cast_nonneg #(lowerCoords S y) : (0 : ℝ) ≤ _)]
  have h₂ : #{z ∈ S - unitVectors ι | t ≤ #(upperCoords S z)} ≤ 2 * #S ^ 2 / (t ^ 2 : ℝ) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ #{z ∈ S - unitVectors ι | t ≤ #(upperCoords S z)})]
  have h₃ : Fintype.card ι * (#{z ∈ S - unitVectors ι | t ≤ #(upperCoords S z)} : ℝ) ^ 2 ≤
      4 * Fintype.card ι * #S ^ 4 / t ^ 4 := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₂ 2)
      (by positivity)).trans_eq ?_
    ring
  have h₄ : √(#S * (2 * t + 16)) ≤ √(3 * #S * t) :=
    Real.sqrt_le_sqrt (by nlinarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ #S)])
  nlinarith [card_sparseTriples_le (S := S) (t := t),
    mul_le_mul_of_nonneg_left h₄ (Nat.cast_nonneg #S : (0 : ℝ) ≤ _)]

lemma half_sub_mul_card_le_card_add {γ C : ℝ} (hγ : 0 ≤ γ) (ht : 16 ≤ t)
    (hS : #S ≤ C * Fintype.card ι) (h₁ : 8 * C ≤ γ * t)
    (h₂ : 8 * C ^ 3 * Fintype.card ι ^ 3 ≤ γ * t ^ 4) (h₃ : 3 * C * t ≤ γ ^ 2 * Fintype.card ι) :
    (1 / 2 - γ) * Fintype.card ι * #S ≤ #(S + unitVectors ι) := by
  have ht' : (16 : ℝ) ≤ t := by exact_mod_cast ht
  have hN : (0 : ℝ) ≤ #S := Nat.cast_nonneg _
  have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have e₁ : 4 * #S ^ 2 / t ≤ γ / 2 * Fintype.card ι * #S := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hS hN, mul_le_mul_of_nonneg_left h₁ (mul_nonneg hd hN)]
  have e₂ : 4 * Fintype.card ι * #S ^ 4 / t ^ 4 ≤ γ / 2 * Fintype.card ι * #S := by
    rw [div_le_iff₀ (by positivity)]
    have : 8 * #S ^ 3 ≤ γ * t ^ 4 := by
      nlinarith [pow_le_pow_left₀ hN hS 3, mul_pow C (Fintype.card ι : ℝ) 3]
    nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg hd hN)]
  have e₃ : #S * √(3 * #S * t) ≤ γ * Fintype.card ι * #S := by
    rw [mul_comm (γ * _) (#S : ℝ)]
    gcongr
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    nlinarith [mul_le_mul_of_nonneg_left hS (by positivity : (0 : ℝ) ≤ 3 * t),
      mul_le_mul_of_nonneg_left h₃ hd]
  nlinarith [card_mul_card_le (S := S) ht]

/-- **Isoperimetric inequality in the grid** (Proposition B.6). Let `γ > 0` and `C > 0`. Every
`S : Finset (ι → ℤ)` with `#S ≤ C * Fintype.card ι` satisfies
`(1 / 2 - γ) * Fintype.card ι * #S ≤ #(S + unitVectors ι)`, provided that
`Fintype.card ι ≥ 48 * C / γ ^ 2 + 48 * C ^ 2 / γ ^ 3 + 10368 * C ^ 7 / γ ^ 9`. -/
theorem half_sub_mul_card_le_card_add_unitVectors {γ C : ℝ} (hγ : 0 < γ) (hC : 0 < C)
    (hd : 48 * C / γ ^ 2 + 48 * C ^ 2 / γ ^ 3 + 10368 * C ^ 7 / γ ^ 9 ≤ Fintype.card ι)
    (hS : #S ≤ C * Fintype.card ι) :
    (1 / 2 - γ) * Fintype.card ι * #S ≤ #(S + unitVectors ι) := by
  set ε := γ ^ 2 / (3 * C)
  have hε : 0 < ε := by positivity
  have hd' : 16 / ε + 16 * C / (γ * ε) + 128 * C ^ 3 / (γ * ε ^ 4) ≤ Fintype.card ι :=
    le_of_eq_of_le (by simp only [ε]; field_simp; ring) hd
  have h₁ : 16 / ε ≤ Fintype.card ι := by
    linarith [(by positivity : 0 ≤ 16 * C / (γ * ε)),
      (by positivity : 0 ≤ 128 * C ^ 3 / (γ * ε ^ 4))]
  have h₂ : 16 * C / (γ * ε) ≤ Fintype.card ι := by
    linarith [(by positivity : 0 ≤ 16 / ε), (by positivity : 0 ≤ 128 * C ^ 3 / (γ * ε ^ 4))]
  have h₃ : 128 * C ^ 3 / (γ * ε ^ 4) ≤ Fintype.card ι := by
    linarith [(by positivity : 0 ≤ 16 / ε), (by positivity : 0 ≤ 16 * C / (γ * ε))]
  rw [div_le_iff₀ (by positivity)] at h₁ h₂ h₃
  have hfl := Nat.floor_le (by positivity : 0 ≤ ε * Fintype.card ι)
  have hfl' := Nat.lt_floor_add_one (ε * Fintype.card ι)
  have hlow : ε * Fintype.card ι / 2 ≤ ⌊ε * Fintype.card ι⌋₊ := by linarith
  apply half_sub_mul_card_le_card_add (t := ⌊ε * Fintype.card ι⌋₊) hγ.le (Nat.le_floor (by
    push_cast; linarith)) hS
  · nlinarith
  · have := pow_le_pow_left₀ (by positivity) hlow 4
    nlinarith [mul_le_mul_of_nonneg_left this hγ.le, pow_nonneg (Nat.cast_nonneg
      (Fintype.card ι) : (0 : ℝ) ≤ _) 3]
  · refine (mul_le_mul_of_nonneg_left hfl (by positivity)).trans_eq ?_
    simp only [ε]
    field_simp

end IndepNumSparserRandomCayleyGraphs
