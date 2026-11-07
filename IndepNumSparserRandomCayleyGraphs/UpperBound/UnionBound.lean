/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import CountingSetsWithSmallSumset.RestrictedSumsetCardSets
public import Mathlib.Probability.Distributions.SetBernoulli
import IndepNumSparserRandomCayleyGraphs.Probability.RandomSet

/-!
# The union bound over restricted sumsets

The upper bound is a union bound over families of sets `X` whose restricted sumsets miss the random
set. This file contains the union bound for such families, the grouping of a sum over sets by the
size of their restricted sumset, and their combination for the `k`-sets of `ZMod n` whose restricted
sumset has a size in a given range.

## Main statements

* `setBernoulli_real_exists_disjoint_restrictedSumset_le`: the random set misses the restricted
  sumset of some member of `𝒳` with probability at most `∑ X ∈ 𝒳, (1 - p) ^ #(restrictedSumset X)`.
* `sum_pow_card_restrictedSumset_le`: grouping a sum over sets by the size of their restricted
  sumset.
* `setBernoulli_real_exists_card_restrictedSumset_disjoint_le`: if each term
  `#(restrictedSumsetCardSets (ZMod n) k m) * (1 - p) ^ m` with `P m` is at most `B`, then the
  random set misses the restricted sumset of some `k`-set `X` with `P #(restrictedSumset X)` with
  probability at most `(k ^ 2 + 1) * B`.
-/

public section

open Finset Real MeasureTheory ProbabilityTheory unitInterval CountingSetsWithSmallSumset

namespace IndepNumSparserRandomCayleyGraphs

section Add

variable {G : Type*} [DecidableEq G] [Add G]

/-- The random set misses the restricted sumset of some member of `𝒳` with probability at most
`∑ X ∈ 𝒳, (1 - p) ^ #(restrictedSumset X)`. -/
lemma setBernoulli_real_exists_disjoint_restrictedSumset_le (p : I) (𝒳 : Finset (Finset G)) :
    setBer((Set.univ : Set G), p).real
        {A | ∃ X ∈ 𝒳, Disjoint (restrictedSumset X : Set G) A} ≤
      ∑ X ∈ 𝒳, (1 - p : ℝ) ^ #(restrictedSumset X) := by
  rw [(by simp : {A | ∃ X ∈ 𝒳, Disjoint (restrictedSumset X : Set G) A} =
    {A | ∃ T ∈ 𝒳.image restrictedSumset, Disjoint (T : Set G) A})]
  grw [setBernoulli_real_exists_disjoint_le]
  apply sum_image_le_of_nonneg
  intro T _
  exact pow_nonneg (unitInterval.one_sub_nonneg p) _

variable [Fintype G]

/-- Grouping a sum over sets by the size of their restricted sumset: if every member of `𝒳` has `k`
elements and a restricted sumset whose size lies in `t`, then
`∑ X ∈ 𝒳, q ^ #(restrictedSumset X) ≤ ∑ m ∈ t, #(restrictedSumsetCardSets G k m) * q ^ m`. -/
lemma sum_pow_card_restrictedSumset_le {q : ℝ} (hq : 0 ≤ q) {k : ℕ} {𝒳 : Finset (Finset G)}
    {t : Finset ℕ} (h𝒳 : ∀ X ∈ 𝒳, #X = k ∧ #(restrictedSumset X) ∈ t) :
    ∑ X ∈ 𝒳, q ^ #(restrictedSumset X) ≤
      ∑ m ∈ t, #(restrictedSumsetCardSets G k m) * q ^ m := by
  obtain ⟨hk, ht⟩ := forall₂_and.1 h𝒳
  rw [← sum_fiberwise_of_maps_to' ht (q ^ ·)]
  gcongr with m
  rw [sum_const, nsmul_eq_mul]
  gcongr
  intro X hX
  grind [mem_restrictedSumsetCardSets]

end Add

/-- If `0 ≤ B` and `#(restrictedSumsetCardSets (ZMod n) k m) * (1 - p) ^ m ≤ B` for every
`m ≤ k ^ 2` with `P m`, then the random set misses the restricted sumset of some `k`-set
`X ⊆ ZMod n` with `P #(restrictedSumset X)` with probability at most `(k ^ 2 + 1) * B`. -/
lemma setBernoulli_real_exists_card_restrictedSumset_disjoint_le {n k : ℕ} [NeZero n] (p : I)
    (P : ℕ → Prop) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ m ≤ k ^ 2, P m → #(restrictedSumsetCardSets (ZMod n) k m) * (1 - p : ℝ) ^ m ≤ B) :
    setBer((Set.univ : Set (ZMod n)), p).real {A | ∃ X : Finset (ZMod n), #X = k ∧
      P #(restrictedSumset X) ∧ Disjoint (restrictedSumset X : Set (ZMod n)) A} ≤
        (k ^ 2 + 1) * B := by
  classical
  set 𝒳 : Finset (Finset (ZMod n)) := {X | #X = k ∧ P #(restrictedSumset X)}
  set t : Finset ℕ := {m ∈ range (k ^ 2 + 1) | P m}
  calc _ ≤ setBer((Set.univ : Set (ZMod n)), p).real
        {A | ∃ X ∈ 𝒳, Disjoint (restrictedSumset X : Set (ZMod n)) A} := by
        refine measureReal_mono ?_ (measure_ne_top _ _)
        rintro A ⟨X, hXk, hXm, hXA⟩
        exact ⟨X, by simp [𝒳, hXk, hXm], hXA⟩
    _ ≤ ∑ X ∈ 𝒳, (1 - p : ℝ) ^ #(restrictedSumset X) :=
        setBernoulli_real_exists_disjoint_restrictedSumset_le p 𝒳
    _ ≤ ∑ m ∈ t, (#(restrictedSumsetCardSets (ZMod n) k m) : ℝ) * (1 - p) ^ m := by
        apply sum_pow_card_restrictedSumset_le (unitInterval.one_sub_nonneg p)
        intro X hX
        obtain ⟨-, hXk, hXm⟩ := mem_filter.1 hX
        refine ⟨hXk, mem_filter.2 ⟨mem_range.2 (Nat.lt_succ_of_le ?_), hXm⟩⟩
        grw [card_restrictedSumset_le_card_add, card_add_le, hXk, sq]
    _ ≤ ∑ _m ∈ t, B := by
        gcongr with m hm
        obtain ⟨hm, hPm⟩ := mem_filter.1 hm
        exact hB m (Nat.lt_succ_iff.1 (mem_range.1 hm)) hPm
    _ ≤ (k ^ 2 + 1) * B := by
        rw [sum_const, nsmul_eq_mul]
        gcongr
        exact_mod_cast (card_filter_le _ _).trans (card_range _).le

end IndepNumSparserRandomCayleyGraphs
