/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import CountingSetsWithSmallSumset.CayleySumGraph

/-!
# Independent sets of Cayley sum graphs

A finite set `X` is independent in the Cayley sum graph of `A` exactly when its restricted sumset
misses `A`, so the independence number is at least `k` exactly when some `k`-set has restricted
sumset disjoint from `A`.

## Main statements

* `isIndepSet_cayleySumGraph_iff`: `X` is independent iff its restricted sumset misses `A`.
* `le_indepNum_cayleySumGraph_iff`: `k ≤ (cayleySumGraph A).indepNum` iff some `k`-set has
  restricted sumset disjoint from `A`.
-/

public section

open Finset CountingSetsWithSmallSumset

namespace IndepNumSparserRandomCayleyGraphs

variable {α : Type*} [DecidableEq α] [AddCommMagma α] {A : Set α}

/-- A finite set `X` is independent in the Cayley sum graph of `A` iff its restricted sumset is
disjoint from `A`. -/
lemma isIndepSet_cayleySumGraph_iff {X : Finset α} :
    (cayleySumGraph A).IsIndepSet (X : Set α) ↔ Disjoint (restrictedSumset X : Set α) A := by
  simp only [SimpleGraph.isIndepSet_iff, Set.Pairwise, mem_coe, cayleySumGraph_adj,
    Set.disjoint_left, mem_restrictedSumset]
  grind

/-- The independence number of the Cayley sum graph of `A` is at least `k` iff some `k`-set has
restricted sumset disjoint from `A`. -/
lemma le_indepNum_cayleySumGraph_iff [Finite α] {k : ℕ} :
    k ≤ (cayleySumGraph A).indepNum ↔
      ∃ X : Finset α, #X = k ∧ Disjoint (restrictedSumset X : Set α) A := by
  constructor
  · intro hk
    obtain ⟨s, hs⟩ := (cayleySumGraph A).exists_isNIndepSet_indepNum
    obtain ⟨X, hXs, rfl⟩ := exists_subset_card_eq (hk.trans_eq hs.card_eq.symm)
    exact ⟨X, rfl, isIndepSet_cayleySumGraph_iff.1 (hs.isIndepSet.mono (coe_subset.2 hXs))⟩
  · rintro ⟨X, rfl, hX⟩
    exact (isIndepSet_cayleySumGraph_iff.2 hX).card_le_indepNum

end IndepNumSparserRandomCayleyGraphs
