/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Data.Finset.Prod

/-!
# Small subsets of a finite set

A finite set `T` has at most `(#T + 1) ^ j` subsets with at most `j` elements.

## Main statements

* `card_filter_powerset_card_le_le`: at most `(#T + 1) ^ j` subsets of `T` have at most `j`
  elements.
-/

public section

open Finset

namespace IndepNumSparserRandomCayleyGraphs

/-- At most `(#T + 1) ^ j` subsets of `T` have at most `j` elements. -/
lemma card_filter_powerset_card_le_le {α : Type*} (T : Finset α) (j : ℕ) :
    #{Y ∈ T.powerset | #Y ≤ j} ≤ (#T + 1) ^ j := by
  classical
  induction j with
  | zero => simp [filter_eq']
  | succ j ih =>
    grw [card_le_card (t := {Y ∈ T.powerset | #Y ≤ j} ∪
      (T ×ˢ {Y ∈ T.powerset | #Y ≤ j}).image fun (x, Y) ↦ insert x Y) ?_, card_union_le,
      card_image_le, card_product, ih]
    · grind
    · intro Y hY
      rw [mem_filter, mem_powerset] at hY
      obtain ⟨hYT, hYj⟩ := hY
      rcases Y.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
      · simp
      · refine mem_union_right _ (mem_image.2 ⟨(a, Y.erase a), ?_, insert_erase ha⟩)
        simp only [mem_product, mem_filter, mem_powerset, card_erase_of_mem ha]
        exact ⟨hYT ha, (erase_subset _ _).trans hYT, by grind⟩

end IndepNumSparserRandomCayleyGraphs
