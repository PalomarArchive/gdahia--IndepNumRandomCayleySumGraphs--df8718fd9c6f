/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import CountingSetsWithSmallSumset.RestrictedSumset
public import IndepNumSparserRandomCayleyGraphs.GAP.Count
public import Mathlib.Basic.Real.Basic
import IndepNumSparserRandomCayleyGraphs.Finset.Powerset

/-!
# The number of fingerprints

The union bound for sets with small restricted sumset runs over fingerprints: subsets `F` of the
points of a proper progression of dimension at most `d` with at most `s` points, with at most `f`
elements and a restricted sumset of size at least `c * (d + 1)`. There are at most
`Fintype.card G ^ (d + 1) * (s + 1) ^ d * (s + 1) ^ f` of them.

## Main definitions

* `fingerprints G d s f c`: the fingerprints.

## Main statements

* `card_fingerprints_le`: at most `Fintype.card G ^ (d + 1) * (s + 1) ^ d * (s + 1) ^ f` sets are
  fingerprints.
-/

public section

open Finset CountingSetsWithSmallSumset

namespace IndepNumSparserRandomCayleyGraphs

variable (G : Type*) [Fintype G] [DecidableEq G] [AddCommMonoid G]

/-- The fingerprints: the sets `F ⊆ P`, for `P` the points of a proper progression in `G` of
dimension at most `d` with at most `s` points, with `#F ≤ f` and
`c * (d + 1) ≤ #(restrictedSumset F)`. -/
noncomputable def fingerprints (d s f : ℕ) (c : ℝ) : Finset (Finset G) :=
  (properGAPPointSets G d s).biUnion fun P ↦
    {F ∈ P.powerset | #F ≤ f ∧ c * (d + 1) ≤ #(restrictedSumset F)}

variable {G}

/-- `F` is a fingerprint if it lies in the points of a proper progression of dimension at most `d`
with at most `s` points, has at most `f` elements and has a restricted sumset of size at least
`c * (d + 1)`. -/
lemma mem_fingerprints {d s f : ℕ} {c : ℝ} {F : Finset G} :
    F ∈ fingerprints G d s f c ↔ (∃ P ∈ properGAPPointSets G d s, F ⊆ P) ∧ #F ≤ f ∧
      c * (d + 1) ≤ #(restrictedSumset F) := by
  simp only [fingerprints, mem_biUnion, mem_filter, mem_powerset]
  grind

variable (G) in
/-- At most `Fintype.card G ^ (d + 1) * (s + 1) ^ d * (s + 1) ^ f` sets are fingerprints. -/
lemma card_fingerprints_le (d s f : ℕ) (c : ℝ) :
    #(fingerprints G d s f c) ≤ Fintype.card G ^ (d + 1) * (s + 1) ^ d * (s + 1) ^ f := by
  grw [fingerprints, card_biUnion_le, sum_le_card_nsmul _ _ ((s + 1) ^ f), smul_eq_mul,
    card_properGAPPointSets_le]
  intro P hP
  obtain ⟨Q, -, -, hs, rfl⟩ := mem_properGAPPointSets.1 hP
  grw [← hs, ← card_filter_powerset_card_le_le]
  apply card_le_card
  intro F
  grind

end IndepNumSparserRandomCayleyGraphs
