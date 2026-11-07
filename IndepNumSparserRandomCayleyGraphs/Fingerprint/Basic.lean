/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import IndepNumSparserRandomCayleyGraphs.Fingerprint.Robust
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import IndepNumSparserRandomCayleyGraphs.FewTranslates.FreimanDim
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Positivity.Finset

/-!
# Fingerprints

Nenadov's fingerprint lemma, *A remark on the independence number of sparse random Cayley sum
graphs*, Lemma 3.1, in the form used here. Let `X` have `ε`-robust Freiman dimension `d`, and let
`ℓ ≥ 1` satisfy `ℓ * (d + 1) ≤ ε * #X`. Then some `F ⊆ X` with at most
`ℓ * (d + 1) + #X / (ℓ * ε) + 1` elements satisfies `(1 - 2 * ε) * (d + 1) * #X ≤ 2 * #(F + F)`.

The proof has two phases. In the first, `ℓ` disjoint sets `T₁, …, T_ℓ ⊆ X` of at most `d + 1`
translates are removed from `X` one after the other, each with
`(d + 1) * #X_i ≤ 2 * #(X_i + T_i)` by Freiman's lemma via few translates; robustness keeps the
Freiman dimension of the remaining set at least `d`. In the second, with `F_T = T₁ ∪ … ∪ T_ℓ`,
elements `x ∈ X` are added greedily to maximize the number of new points of `F_T + x`. Counting
the pairs `(x, y)` with `y - x ∈ F_T` shows that each step adds at least `ℓ * ε * (d + 1) / 2`
points while fewer than `(1 - 2 * ε) * (d + 1) * #X / 2` are covered.

## Main statements

* `exists_subset_card_le_and_mul_card_le_two_mul_card_add_self`: Nenadov's fingerprint lemma.
-/

@[expose] public section

open Finset SumOfSetsInSeveralDimensions
open scoped Pointwise

namespace IndepNumSparserRandomCayleyGraphs

variable {G : Type*} [DecidableEq G] [AddCommGroup G]

/-- Translating a disjoint union splits the points outside `Y` of the translate. -/
lemma card_vadd_finset_union_sdiff (x : G) {F T : Finset G} (h : Disjoint F T) (Y : Finset G) :
    #((x +ᵥ (F ∪ T)) \ Y) = #((x +ᵥ F) \ Y) + #((x +ᵥ T) \ Y) := by
  rw [vadd_finset_union, union_sdiff_distrib, card_union_of_disjoint]
  exact ((disjoint_image (add_right_injective x)).2 h).mono sdiff_subset sdiff_subset

/-- Union bound: the points of `X + T` outside `Y` are covered by the translates `x +ᵥ T`. -/
lemma card_add_sdiff_le_sum_card_vadd_finset_sdiff (X T Y : Finset G) :
    #((X + T) \ Y) ≤ ∑ x ∈ X, #((x +ᵥ T) \ Y) := by
  refine (card_le_card fun z hz => ?_).trans card_biUnion_le
  obtain ⟨hz, hzY⟩ := mem_sdiff.1 hz
  obtain ⟨x, hx, t, ht, rfl⟩ := mem_add.1 hz
  exact mem_biUnion.2 ⟨x, hx, mem_sdiff.2 ⟨mem_vadd_finset.2 ⟨t, ht, rfl⟩, hzY⟩⟩

/-- Phase I of the fingerprint lemma. If `X` has `ε`-robust Freiman dimension `d` and
`j * (d + 1) ≤ ε * #X`, then some `F ⊆ X` with `#F ≤ j * (d + 1)` (a union of `j` disjoint sets
of few translates) has, for every `Y`, at least `j * ((1 - ε) * (d + 1) * #X / 2 - #Y)` incidences
between translates `x +ᵥ F` with `x ∈ X` and points outside `Y`. -/
lemma exists_subset_card_le_and_le_sum_card_vadd_finset_sdiff {X : Finset G} {ε : ℝ} {d : ℕ}
    (hε : ε < 1) (hXne : X.Nonempty) (hX : HasRobustFreimanDim ε d X) (j : ℕ)
    (hj : j * (d + 1) ≤ ε * #X) :
    ∃ F ⊆ X, #F ≤ j * (d + 1) ∧ ∀ Y : Finset G,
      j * ((1 - ε) * (d + 1) * #X / 2 - #Y) ≤ ∑ x ∈ X, (#((x +ᵥ F) \ Y) : ℝ) := by
  obtain ⟨-, hX⟩ := hX
  induction j with
  | zero => exact ⟨∅, empty_subset _, by simp, fun Y => by simp⟩
  | succ j ih =>
  push_cast at hj
  obtain ⟨F, hFX, hFcard, hF⟩ := ih (by nlinarith)
  have hsdiff : (#(X \ F) : ℝ) + #F = #X := by exact_mod_cast card_sdiff_add_card_eq_card hFX
  have hcard : (1 - ε) * #X ≤ #(X \ F) := by
    have : (#F : ℝ) ≤ j * (d + 1) := by exact_mod_cast hFcard
    nlinarith
  have hne : (X \ F).Nonempty := by
    rw [← card_pos, ← Nat.cast_pos (α := ℝ)]
    have : (0 : ℝ) < #X := by exact_mod_cast hXne.card_pos
    nlinarith
  obtain ⟨T, hT, hTcard, hTX⟩ :=
    exists_subset_card_le_and_mul_card_le_two_mul_card_add hne (hX _ sdiff_subset hcard)
  refine ⟨F ∪ T, union_subset hFX (hT.trans sdiff_subset), ?_, fun Y => ?_⟩
  · grw [card_union_le, hFcard, hTcard]
    grind
  have hdisj : Disjoint F T := disjoint_of_subset_right hT disjoint_sdiff
  simp_rw [card_vadd_finset_union_sdiff _ hdisj, Nat.cast_add, sum_add_distrib]
  have h₁ : (#((X + T) \ Y) : ℝ) ≤ ∑ x ∈ X, (#((x +ᵥ T) \ Y) : ℝ) := by
    exact_mod_cast card_add_sdiff_le_sum_card_vadd_finset_sdiff X T Y
  have h₂ : (#(X + T) : ℝ) ≤ #((X + T) \ Y) + #Y := by exact_mod_cast card_le_card_sdiff_add_card
  have h₃ : (#((X \ F) + T) : ℝ) ≤ #(X + T) := by
    exact_mod_cast card_le_card (add_subset_add_right sdiff_subset)
  have h₄ : ((d : ℝ) + 1) * #(X \ F) ≤ 2 * #((X \ F) + T) := by exact_mod_cast hTX
  have h₅ := hF Y
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left hcard (by positivity : (0 : ℝ) ≤ d + 1)]

/-- Phase II of the fingerprint lemma, the greedy step. If every `Y` with `#Y < τ` misses at
least `g` points of some translate `x +ᵥ F` with `x ∈ X`, then for every `j` some `F' ⊆ X` with
`#F' ≤ j` satisfies `min τ (j * g) ≤ #(F + F')`. -/
lemma exists_subset_card_le_and_min_le_card_add {F X : Finset G} {τ g : ℝ}
    (h : ∀ Y : Finset G, #Y < τ → ∃ x ∈ X, g ≤ #((x +ᵥ F) \ Y)) (j : ℕ) :
    ∃ F' ⊆ X, #F' ≤ j ∧ min τ (j * g) ≤ #(F + F') := by
  induction j with
  | zero => exact ⟨∅, empty_subset _, by simp, by simp⟩
  | succ j ih =>
  obtain ⟨F', hF'X, hF'card, hF'⟩ := ih
  by_cases hτ : τ ≤ #(F + F')
  · exact ⟨F', hF'X, by grind, (min_le_left _ _).trans hτ⟩
  obtain ⟨x, hx, hgx⟩ := h _ (not_le.1 hτ)
  have hjg : j * g ≤ #(F + F') := by
    rcases min_le_iff.1 hF' with h' | h' <;> grind
  have hadd : F + insert x F' = (x +ᵥ F) ∪ (F + F') := by
    ext z
    simp only [mem_add, mem_insert, mem_union, mem_vadd_finset, vadd_eq_add]
    grind [add_comm]
  refine ⟨insert x F', insert_subset hx hF'X, by grw [card_insert_le, hF'card], ?_⟩
  rw [hadd, ← card_sdiff_add_card]
  push_cast
  exact (min_le_right _ _).trans (by linarith)

/-- **Nenadov's fingerprint lemma**. If `X` has `ε`-robust Freiman dimension `d`, `0 < ε`,
`1 ≤ ℓ` and `ℓ * (d + 1) ≤ ε * #X`, then some `F ⊆ X` with at most
`ℓ * (d + 1) + #X / (ℓ * ε) + 1` elements satisfies `(1 - 2 * ε) * (d + 1) * #X ≤ 2 * #(F + F)`.
-/
theorem exists_subset_card_le_and_mul_card_le_two_mul_card_add_self {X : Finset G} {ε : ℝ}
    {d ℓ : ℕ} (hε : 0 < ε) (hℓ : 1 ≤ ℓ) (hℓX : ℓ * (d + 1) ≤ ε * #X)
    (hX : HasRobustFreimanDim ε d X) :
    ∃ F ⊆ X, #F ≤ ℓ * (d + 1) + #X / (ℓ * ε) + 1 ∧
      (1 - 2 * ε) * (d + 1) * #X ≤ 2 * #(F + F) := by
  have hℓ' : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  rcases X.eq_empty_or_nonempty with rfl | hXne
  · refine ⟨∅, empty_subset _, ?_, by simp⟩
    simp only [card_empty, CharP.cast_eq_zero, zero_div, add_zero]
    positivity
  rcases le_or_gt (1 / 2) ε with hε2 | hε2
  · refine ⟨∅, empty_subset _, by simp only [card_empty, CharP.cast_eq_zero]; positivity, ?_⟩
    have : 1 - 2 * ε ≤ 0 := by linarith
    simpa using mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg this
      (by positivity)) (Nat.cast_nonneg (α := ℝ) #X)
  obtain ⟨F, hFX, hFcard, hF⟩ :=
    exists_subset_card_le_and_le_sum_card_vadd_finset_sdiff (by linarith) hXne hX ℓ hℓX
  set τ := (1 - 2 * ε) * (d + 1) * #X / 2 with hτ_def
  set g := ℓ * ε * (d + 1) / 2 with hg_def
  have hg : 0 < g := by positivity
  obtain ⟨F', hF'X, hF'card, hF'⟩ := exists_subset_card_le_and_min_le_card_add (F := F)
    (X := X) (τ := τ) (g := g) (fun Y hY => exists_le_of_sum_le hXne (by
      rw [sum_const, nsmul_eq_mul]
      grw [← hF Y]
      nlinarith [mul_le_mul_of_nonneg_left hY.le (by positivity : (0 : ℝ) ≤ ℓ)])) ⌈τ / g⌉₊
  refine ⟨F ∪ F', union_subset hFX hF'X, ?_, ?_⟩
  · have hτg : τ / g ≤ #X / (ℓ * ε) := by
      rw [div_le_div_iff₀ hg (by positivity), hτ_def, hg_def]
      have : 0 ≤ ℓ * ε * ε * (d + 1) * #X := by positivity
      linarith
    have hτ0 : 0 ≤ τ := by
      have : 0 ≤ 1 - 2 * ε := by linarith
      positivity
    have hceil := Nat.ceil_lt_add_one (div_nonneg hτ0 hg.le)
    have hcard : (#(F ∪ F') : ℝ) ≤ #F + #F' := by exact_mod_cast card_union_le F F'
    have hF'card' : (#F' : ℝ) ≤ ⌈τ / g⌉₊ := by exact_mod_cast hF'card
    have hFcard' : (#F : ℝ) ≤ ℓ * (d + 1) := by exact_mod_cast hFcard
    linarith
  · have hτ : τ ≤ ⌈τ / g⌉₊ * g := (div_le_iff₀ hg).1 (Nat.le_ceil _)
    have : (#(F + F') : ℝ) ≤ #((F ∪ F') + (F ∪ F')) := by
      exact_mod_cast card_le_card (add_subset_add subset_union_left subset_union_right)
    rw [min_eq_left hτ] at hF'
    linarith

end IndepNumSparserRandomCayleyGraphs
