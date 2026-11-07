/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import IndepNumSparserRandomCayleyGraphs.Fingerprint.Robust
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import IndepNumSparserRandomCayleyGraphs.FewTranslates.FreimanDim
import Mathlib.Algebra.Group.Action.Pointwise.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.CastCard
import Mathlib.Tactic.Positivity.Finset

/-!
# Fingerprints

Nenadov's fingerprint lemma, *A remark on the independence number of sparse random Cayley sum
graphs*, Lemma 3.1, in the form used here. Let `X` have `ε`-robust Freiman dimension `d`, and let
`ℓ ≥ 1` satisfy `ℓ * (d + 1) ≤ ε * #X`. Then some `F ⊆ X` with at most
`ℓ * (d + 1) + #X / (ℓ * ε) + 1` elements satisfies `(1 - 2 * ε) * (d + 1) * #X ≤ 2 * #(F + F)`.

The proof has two phases. In the first, `ℓ` disjoint subsets of `X` with at most `d + 1` elements
are removed from `X` one after the other. Each one is a set `T ⊆ X'` of the remaining set `X'` with
`(d + 1) * #X' ≤ 2 * #(X' + T)`, by Freiman's lemma via few translates; robustness keeps the Freiman
dimension of `X'` at least `d`. In the second, with `F` the union of these sets, elements `x ∈ X`
are added greedily to maximize the number of new points of `x +ᵥ F`. Counting the pairs `(x, y)`
with `y - x ∈ F` shows that each step adds at least `ℓ * ε * (d + 1) / 2` points while fewer than
`(1 - 2 * ε) * (d + 1) * #X / 2` are covered.

## Main statements

* `exists_subset_card_le_and_mul_card_le_two_mul_card_add_self`: Nenadov's fingerprint lemma.
-/

public section

open Finset SumOfSetsInSeveralDimensions
open scoped Pointwise

namespace IndepNumSparserRandomCayleyGraphs

variable {G : Type*} [DecidableEq G] [AddCommGroup G]

/-- Translating a disjoint union splits the points outside `Y` of the translate. -/
private lemma card_vadd_finset_union_sdiff (x : G) {F T : Finset G} (h : Disjoint F T)
    (Y : Finset G) :
    #((x +ᵥ (F ∪ T)) \ Y) = #((x +ᵥ F) \ Y) + #((x +ᵥ T) \ Y) := by
  rw [vadd_finset_union, union_sdiff_distrib, card_union_of_disjoint]
  exact ((disjoint_image (add_right_injective x)).2 h).mono sdiff_subset sdiff_subset

/-- Union bound: the points of `X + T` outside `Y` are covered by the translates `x +ᵥ T`. -/
private lemma card_add_sdiff_le_sum_card_vadd_finset_sdiff (X T Y : Finset G) :
    #((X + T) \ Y) ≤ ∑ x ∈ X, #((x +ᵥ T) \ Y) := by
  grw [← card_biUnion_le]
  apply card_le_card
  intro z hz
  obtain ⟨hz, hzY⟩ := mem_sdiff.1 hz
  obtain ⟨x, hx, t, ht, rfl⟩ := mem_add.1 hz
  exact mem_biUnion.2 ⟨x, hx, mem_sdiff.2 ⟨mem_vadd_finset.2 ⟨t, ht, rfl⟩, hzY⟩⟩

/-- If `X' ⊆ X`, `(1 - ε) * #X ≤ #X'` and `(d + 1) * #X' ≤ 2 * #(X' + T)`, then for every `Y` the
translates `x +ᵥ T` with `x ∈ X` have at least `(1 - ε) * (d + 1) * #X / 2 - #Y` incidences with
points outside `Y`. -/
private lemma sub_card_le_sum_card_vadd_finset_sdiff {X X' T : Finset G} {ε : ℝ} {d : ℕ}
    (hX' : X' ⊆ X) (hcard : (1 - ε) * #X ≤ #X') (hT : (d + 1) * #X' ≤ 2 * #(X' + T))
    (Y : Finset G) :
    (1 - ε) * (d + 1) * #X / 2 - #Y ≤ ∑ x ∈ X, (#((x +ᵥ T) \ Y) : ℝ) := by
  have hT' : ((d : ℝ) + 1) * #X' ≤ 2 * #(X' + T) := by exact_mod_cast hT
  linarith [mul_le_mul_of_nonneg_left hcard (by positivity : (0 : ℝ) ≤ d + 1),
    (by exact_mod_cast (card_le_card (add_subset_add_right hX')).trans card_le_card_sdiff_add_card :
      (#(X' + T) : ℝ) ≤ #((X + T) \ Y) + #Y),
    (by exact_mod_cast card_add_sdiff_le_sum_card_vadd_finset_sdiff X T Y :
      (#((X + T) \ Y) : ℝ) ≤ ∑ x ∈ X, (#((x +ᵥ T) \ Y) : ℝ))]

/-- Phase I of the fingerprint lemma. If `X` has `ε`-robust Freiman dimension `d` and
`j * (d + 1) ≤ ε * #X`, then some `F ⊆ X` with `#F ≤ j * (d + 1)` (a union of `j` disjoint sets of
few translates) has, for every `Y`, at least `j * ((1 - ε) * (d + 1) * #X / 2 - #Y)` incidences
between translates `x +ᵥ F` with `x ∈ X` and points outside `Y`. -/
private lemma exists_subset_card_le_and_le_sum_card_vadd_finset_sdiff {X : Finset G} {ε : ℝ} {d : ℕ}
    (hε : ε < 1) (hX : HasRobustFreimanDim ε d X) {j : ℕ} (hj : j * (d + 1) ≤ ε * #X) :
    ∃ F ⊆ X, #F ≤ j * (d + 1) ∧ ∀ Y : Finset G,
      j * ((1 - ε) * (d + 1) * #X / 2 - #Y) ≤ ∑ x ∈ X, (#((x +ᵥ F) \ Y) : ℝ) := by
  obtain ⟨-, hX⟩ := hX
  induction j with
  | zero => exact ⟨∅, empty_subset _, by simp, by simp⟩
  | succ j ih =>
  push_cast at hj
  obtain ⟨F, hFX, hFcard, hF⟩ := ih (by nlinarith)
  have hcard : (1 - ε) * #X + (d + 1) ≤ #(X \ F) := by
    rw [cast_card_sdiff hFX]
    linarith [(by exact_mod_cast hFcard : (#F : ℝ) ≤ j * (d + 1))]
  have hcard' : (1 - ε) * #X ≤ #(X \ F) := by linarith
  have hX₀ : 0 ≤ (1 - ε) * #X := mul_nonneg (by linarith) (by positivity)
  obtain ⟨T, hT, hTcard, hTX⟩ := exists_subset_card_le_and_mul_card_le_two_mul_card_add
    (card_pos.1 ((Nat.cast_pos (α := ℝ)).1 (by linarith))) (hX _ sdiff_subset hcard')
  refine ⟨F ∪ T, union_subset hFX (hT.trans sdiff_subset), ?_, ?_⟩
  · grw [card_union_le, hFcard, hTcard]
    grind
  · intro Y
    simp_rw [card_vadd_finset_union_sdiff _ (disjoint_of_subset_right hT disjoint_sdiff),
      Nat.cast_add, sum_add_distrib]
    push_cast
    linarith [hF Y, sub_card_le_sum_card_vadd_finset_sdiff sdiff_subset hcard' hTX Y]

/-- Averaging the incidences of Phase I: every `Y` with `#Y < (1 - 2 * ε) * (d + 1) * #X / 2` misses
at least `ℓ * ε * (d + 1) / 2` points of some translate `x +ᵥ F` with `x ∈ X`. -/
private lemma exists_mem_le_card_vadd_finset_sdiff {X F Y : Finset G} {ε : ℝ} {d ℓ : ℕ}
    (hX : X.Nonempty)
    (hF : ∀ Y : Finset G, ℓ * ((1 - ε) * (d + 1) * #X / 2 - #Y) ≤ ∑ x ∈ X, (#((x +ᵥ F) \ Y) : ℝ))
    (hY : #Y < (1 - 2 * ε) * (d + 1) * #X / 2) :
    ∃ x ∈ X, ℓ * ε * (d + 1) / 2 ≤ #((x +ᵥ F) \ Y) := by
  refine exists_le_of_sum_le hX ?_
  rw [sum_const, nsmul_eq_mul]
  grw [← hF Y]
  linarith [mul_le_mul_of_nonneg_left hY.le (by positivity : (0 : ℝ) ≤ ℓ)]

/-- The greedy step of Phase II. If every `Y` with `#Y < τ` misses at least `g` points of some
translate `x +ᵥ F` with `x ∈ X`, then for every `j` some `F' ⊆ X` with `#F' ≤ j` satisfies
`min τ (j * g) ≤ #(F + F')`. -/
private lemma exists_subset_card_le_and_min_le_card_add {F X : Finset G} {τ g : ℝ}
    (h : ∀ Y : Finset G, #Y < τ → ∃ x ∈ X, g ≤ #((x +ᵥ F) \ Y)) (j : ℕ) :
    ∃ F' ⊆ X, #F' ≤ j ∧ min τ (j * g) ≤ #(F + F') := by
  induction j with
  | zero => exact ⟨∅, empty_subset _, by simp, by simp⟩
  | succ j ih =>
  obtain ⟨F', hF'X, hF'card, hF'⟩ := ih
  by_cases hτ : τ ≤ #(F + F')
  · exact ⟨F', hF'X, by grind, (min_le_left _ _).trans hτ⟩
  obtain ⟨x, hx, hgx⟩ := h _ (not_le.1 hτ)
  refine ⟨insert x F', insert_subset hx hF'X, by grw [card_insert_le, hF'card], ?_⟩
  rw [insert_eq, add_union, add_comm F, singleton_add, ← card_sdiff_add_card]
  push_cast
  grind

/-- Phase II of the fingerprint lemma. If every `Y` with `#Y < τ` misses at least `g` points of some
translate `x +ᵥ F` with `x ∈ X`, and `τ ≤ j * g`, then some `F' ⊆ X` with `#F' ≤ j` satisfies
`τ ≤ #(F + F')`. -/
private lemma exists_subset_card_le_and_le_card_add {F X : Finset G} {τ g : ℝ}
    (h : ∀ Y : Finset G, #Y < τ → ∃ x ∈ X, g ≤ #((x +ᵥ F) \ Y)) {j : ℕ} (hj : τ ≤ j * g) :
    ∃ F' ⊆ X, #F' ≤ j ∧ τ ≤ #(F + F') := by
  obtain ⟨F', hF'X, hF'card, hF'⟩ := exists_subset_card_le_and_min_le_card_add h j
  exact ⟨F', hF'X, hF'card, by rwa [min_eq_left hj] at hF'⟩

/-- **Nenadov's fingerprint lemma**. If `X` has `ε`-robust Freiman dimension `d`, `0 < ε`, `1 ≤ ℓ`
and `ℓ * (d + 1) ≤ ε * #X`, then some `F ⊆ X` with at most `ℓ * (d + 1) + #X / (ℓ * ε) + 1` elements
satisfies `(1 - 2 * ε) * (d + 1) * #X ≤ 2 * #(F + F)`. -/
lemma exists_subset_card_le_and_mul_card_le_two_mul_card_add_self {X : Finset G} {ε : ℝ} {d ℓ : ℕ}
    (hε : 0 < ε) (hℓ : 1 ≤ ℓ) (hℓX : ℓ * (d + 1) ≤ ε * #X) (hX : HasRobustFreimanDim ε d X) :
    ∃ F ⊆ X, #F ≤ ℓ * (d + 1) + #X / (ℓ * ε) + 1 ∧
      (1 - 2 * ε) * (d + 1) * #X ≤ 2 * #(F + F) := by
  obtain rfl | hXne := X.eq_empty_or_nonempty
  · refine ⟨∅, empty_subset _, ?_, by simp⟩
    simp only [card_empty, CharP.cast_eq_zero, zero_div, add_zero]
    positivity
  obtain hε₁ | hε₁ := le_or_gt 1 ε
  · refine ⟨∅, empty_subset _, ?_, ?_⟩
    · simp only [card_empty, CharP.cast_eq_zero]
      positivity
    · rw [empty_add, card_empty, Nat.cast_zero, mul_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith)
        (by positivity)) (by positivity)
  have hℓε : 0 < ℓ * ε := mul_pos (by exact_mod_cast hℓ) hε
  have hceil : #X ≤ ⌈#X / (ℓ * ε)⌉₊ * (ℓ * ε) := (div_le_iff₀ hℓε).1 (Nat.le_ceil _)
  have hτ : (1 - 2 * ε) * (d + 1) * #X / 2 ≤ ⌈#X / (ℓ * ε)⌉₊ * (ℓ * ε * (d + 1) / 2) := by
    nlinarith [mul_le_mul_of_nonneg_left hceil (by positivity : (0 : ℝ) ≤ d + 1),
      mul_nonneg hε.le (by positivity : (0 : ℝ) ≤ (d + 1) * #X)]
  obtain ⟨F, hFX, hFcard, hF⟩ :=
    exists_subset_card_le_and_le_sum_card_vadd_finset_sdiff hε₁ hX hℓX
  obtain ⟨F', hF'X, hF'card, hF'⟩ :=
    exists_subset_card_le_and_le_card_add (fun _ ↦ exists_mem_le_card_vadd_finset_sdiff hXne hF) hτ
  refine ⟨F ∪ F', union_subset hFX hF'X, ?_, ?_⟩
  · grw [card_union_le, hFcard, hF'card]
    push_cast
    linarith [Nat.ceil_lt_add_one (div_nonneg (Nat.cast_nonneg #X) hℓε.le)]
  · grw [← card_le_card (add_subset_add subset_union_left subset_union_right)]
    linarith

end IndepNumSparserRandomCayleyGraphs
