/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import SumOfSetsInSeveralDimensions.FreimanDimension
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import IndepNumSparserRandomCayleyGraphs.FewTranslates.Simplex
import IndepNumSparserRandomCayleyGraphs.FewTranslates.Subset
import SumOfSetsInSeveralDimensions.FreimanDimensionSumsetBounds

/-!
# Freiman's lemma via few translates

A finite set `X` of Freiman dimension `r ≥ 1` in an abelian group has a set `T ⊆ X` of at most
`r + 1` translates with `(r + 2) * #X ≤ 2 * #(X + T)`. This is the sharp weak form of Freiman's
lemma via few translates: the bound `#(X + T) ≥ (r + 2) * #X / 2` is attained by the vertices of a
simplex, even with `T = X`. The proof transfers the bound for a simplex of maximum volume through a
Freiman model of `X` in `ℝ^r`.

If `d ≤ freimanDim X`, then some `T ⊆ X` with at most `d + 1` elements satisfies
`(d + 1) * #X ≤ 2 * #(X + T)`, by choosing `d + 1` of the `r + 1` translates with Nenadov's
Proposition 3.3.

## Main statements

* `exists_subset_card_le_and_add_two_mul_card_le_two_mul_card_add_of_freimanDim_eq`: the sharp
  weak Freiman lemma via few translates.
* `exists_subset_card_le_and_mul_card_le_two_mul_card_add`: `d + 1` translates for
  `d ≤ freimanDim X`.
-/

@[expose] public section

open Finset SumOfSetsInSeveralDimensions
open scoped Pointwise

namespace IndepNumSparserRandomCayleyGraphs

variable {G : Type*} [DecidableEq G] [AddCommGroup G]

/-- **Freiman's lemma via few translates**, sharp weak form. If `X` has Freiman dimension
`r ≥ 1`, then some `T ⊆ X` with at most `r + 1` elements satisfies
`(r + 2) * #X ≤ 2 * #(X + T)`. -/
theorem exists_subset_card_le_and_add_two_mul_card_le_two_mul_card_add_of_freimanDim_eq
    {X : Finset G} {r : ℕ} (hr : 1 ≤ r) (hX : freimanDim X = r) :
    ∃ T ⊆ X, #T ≤ r + 1 ∧ (r + 2) * #X ≤ 2 * #(X + T) := by
  obtain ⟨f, hf, hdim⟩ := exists_isAddFreimanIso_of_freimanDim_eq hX (by grind)
  obtain ⟨S, hSX, hS, hXS⟩ := exists_subset_card_le_and_add_two_mul_card_le_two_mul_card_add hdim
  obtain ⟨T, hTX, rfl⟩ := subset_image_iff.1 hSX
  have hinj := hf.bijOn.injOn
  refine ⟨T, hTX, ?_, ?_⟩
  · rwa [card_image_of_injOn (hinj.mono (coe_subset.2 hTX))] at hS
  · rwa [card_image_of_injOn hinj, card_add_image_of_isAddFreimanIso hf subset_rfl hTX] at hXS

/-- If `X` is nonempty and `d ≤ freimanDim X`, then some `T ⊆ X` with at most `d + 1` elements
satisfies `(d + 1) * #X ≤ 2 * #(X + T)`. -/
theorem exists_subset_card_le_and_mul_card_le_two_mul_card_add {X : Finset G} {d : ℕ}
    (hX : X.Nonempty) (hd : d ≤ freimanDim X) :
    ∃ T ⊆ X, #T ≤ d + 1 ∧ (d + 1) * #X ≤ 2 * #(X + T) := by
  obtain h₀ | hr := (freimanDim X).eq_zero_or_pos
  · obtain ⟨x, hx⟩ := hX
    exact ⟨{x}, singleton_subset_iff.2 hx, by simp, by rw [card_add_singleton]; grind⟩
  obtain ⟨T, hTX, hT, hXT⟩ :=
    exists_subset_card_le_and_add_two_mul_card_le_two_mul_card_add_of_freimanDim_eq hr rfl
  by_cases hTd : #T ≤ d + 1
  · exact ⟨T, hTX, hTd, (Nat.mul_le_mul_right _ (by grind)).trans hXT⟩
  obtain ⟨T', hT'T, hT', hle⟩ := exists_subset_card_eq_and_mul_card_add_le X (T := T)
    (t := d + 1) (by grind)
  refine ⟨T', hT'T.trans hTX, hT'.le, ?_⟩
  refine Nat.le_of_mul_le_mul_left (c := freimanDim X + 2) ?_ (by grind)
  calc (freimanDim X + 2) * ((d + 1) * #X) = (d + 1) * ((freimanDim X + 2) * #X) := by ring
    _ ≤ (d + 1) * (2 * #(X + T)) := by grw [hXT]
    _ = 2 * ((d + 1) * #(X + T)) := by ring
    _ ≤ 2 * (#T * #(X + T')) := by grw [hle]
    _ ≤ 2 * ((freimanDim X + 2) * #(X + T')) := by grw [hT]; grind
    _ = (freimanDim X + 2) * (2 * #(X + T')) := by ring

end IndepNumSparserRandomCayleyGraphs
