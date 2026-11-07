/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import CountingSetsWithSmallSumset.RestrictedSumset
public import IndepNumSparserRandomCayleyGraphs.GAP.Count
public import Mathlib.Basic.Real.Basic

/-!
# The number of fingerprints

The union bound for sets with small restricted sumset runs over fingerprints: subsets `F` of the
points of a proper progression of dimension at most `d` with at most `s` points, with at most `f`
elements and a restricted sumset of size at least `c * (d + 1)`. There are at most
`#G ^ (d + 1) * (s + 1) ^ d * (s + 1) ^ f` of them.

## Main definitions

* `fingerprints G d s f c`: the fingerprints.

## Main statements

* `card_fingerprints_le`: the count of the fingerprints.
-/

@[expose] public section

open Finset CountingSetsWithSmallSumset

namespace IndepNumSparserRandomCayleyGraphs

/-- A set with `N` elements has at most `(N + 1) ^ f` subsets with at most `f` elements. -/
lemma card_powerset_filter_card_le_le {α : Type*} (P : Finset α) (f : ℕ) :
    #{F ∈ P.powerset | #F ≤ f} ≤ (#P + 1) ^ f := by
  classical
  induction f with
  | zero => simpa using Finset.card_le_one.2 (by simp_all)
  | succ f ih =>
    calc #{F ∈ P.powerset | #F ≤ f + 1}
        ≤ #((insertNone P ×ˢ {F ∈ P.powerset | #F ≤ f}).image
            fun p : Option α × Finset α ↦ p.1.elim p.2 fun a ↦ insert a p.2) := by
          refine Finset.card_le_card fun F hF ↦ ?_
          simp only [mem_filter, mem_powerset] at hF
          obtain ⟨hFP, hcard⟩ := hF
          simp only [mem_image, mem_product, mem_insertNone, mem_filter, mem_powerset]
          rcases F.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
          · exact ⟨(none, ∅), by simp⟩
          · refine ⟨(some a, F.erase a), ⟨by simpa using hFP ha, ?_, ?_⟩, by simp [ha]⟩
            · exact (erase_subset _ _).trans hFP
            · grind [card_erase_of_mem ha]
      _ ≤ #(insertNone P ×ˢ {F ∈ P.powerset | #F ≤ f}) := card_image_le
      _ ≤ (#P + 1) ^ (f + 1) := by
        grw [card_product, card_insertNone, ih]
        grind

variable (G : Type*) [Fintype G] [DecidableEq G] [AddCommMonoid G]

/-- The fingerprints: the sets `F ⊆ P`, for `P` the points of a proper progression in `G` of
dimension at most `d` with at most `s` points, with `#F ≤ f` and
`c * (d + 1) ≤ #(restrictedSumset F)`. -/
noncomputable def fingerprints (d s f : ℕ) (c : ℝ) : Finset (Finset G) :=
  (properGAPPointSets G d s).biUnion fun P ↦
    {F ∈ P.powerset | #F ≤ f ∧ c * (d + 1) ≤ #(restrictedSumset F)}

variable {G}

lemma mem_fingerprints {d s f : ℕ} {c : ℝ} {F : Finset G} :
    F ∈ fingerprints G d s f c ↔ (∃ P ∈ properGAPPointSets G d s, F ⊆ P) ∧ #F ≤ f ∧
      c * (d + 1) ≤ #(restrictedSumset F) := by
  simp only [fingerprints, mem_biUnion, mem_filter, mem_powerset]
  grind

variable (G) in
/-- At most `#G ^ (d + 1) * (s + 1) ^ d * (s + 1) ^ f` sets are fingerprints. -/
theorem card_fingerprints_le (d s f : ℕ) (c : ℝ) :
    #(fingerprints G d s f c) ≤ Fintype.card G ^ (d + 1) * (s + 1) ^ d * (s + 1) ^ f := by
  grw [fingerprints, card_biUnion_le]
  calc _ ≤ ∑ _P ∈ properGAPPointSets G d s, (s + 1) ^ f := ?_
    _ ≤ _ := by
      grw [sum_const, smul_eq_mul, card_properGAPPointSets_le]
  refine sum_le_sum fun P hP ↦ ?_
  obtain ⟨Q, -, -, hs, rfl⟩ := mem_properGAPPointSets.1 hP
  refine (card_le_card fun F hF ↦ ?_).trans
    ((card_powerset_filter_card_le_le Q.toFinset f).trans (by gcongr))
  simp only [mem_filter] at hF ⊢
  grind

end IndepNumSparserRandomCayleyGraphs
