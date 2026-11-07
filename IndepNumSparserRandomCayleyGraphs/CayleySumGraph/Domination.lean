/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import CountingSetsWithSmallSumset.RestrictedSumset
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Positivity.Finset

/-!
# Dominating sets of Cayley sum graphs

A set `D ⊆ Y` dominates `Y` with respect to `S` if every `y ∈ Y \ D` has `y + d ∈ S` for some
`d ∈ D`, that is, if `D` is a dominating set of the Cayley sum graph of `S` restricted to `Y`. A
vertex `v ∈ Y` has at most `#Y - sumDomNum S Y` neighbors in `Y`, since its non-neighbors dominate
`Y`. Hence the sums of distinct pairs of `Y` that lie in `S` are at most
`#Y * (#Y - sumDomNum S Y) / 2` many (Lemma 9.4 of Campos, Dahia and Marciano). A `k`-set `Y` with
`sumDomNum S Y = k - s` is a dominating set `D` of size `k - s` together with an `s`-subset of
`S - D`, which bounds the number of such sets.

## Main definitions

* `SumDominates S D Y`: `D ⊆ Y` and every `y ∈ Y \ D` has `y + d ∈ S` for some `d ∈ D`.
* `sumDomNum S Y`: the least size of a subset of `Y` that dominates `Y` with respect to `S`.

## Main statements

* `two_mul_card_inter_restrictedSumset_le`: Lemma 9.4.
* `card_filter_sumDomNum_eq_le`: at most `(Fintype.card G).choose (k - s) * (#S * k) ^ s` sets `Y`
  of size `k` have `sumDomNum S Y = k - s`.
-/

public section

open Finset CountingSetsWithSmallSumset
open scoped Pointwise

namespace IndepNumSparserRandomCayleyGraphs

variable {G : Type*}

/-- `D ⊆ Y` dominates `Y` with respect to `S` if every `y ∈ Y \ D` has `y + d ∈ S` for some `d ∈ D`:
it is a dominating set of the Cayley sum graph of `S` restricted to `Y`. -/
def SumDominates [Add G] (S D Y : Finset G) : Prop :=
  D ⊆ Y ∧ ∀ y ∈ Y, y ∉ D → ∃ d ∈ D, y + d ∈ S

/-- The least size of a subset of `Y` that dominates `Y` with respect to `S`. -/
noncomputable def sumDomNum [Add G] (S Y : Finset G) : ℕ :=
  sInf {m | ∃ D, SumDominates S D Y ∧ #D = m}

/-- Every set dominates itself. -/
private lemma sumDominates_self [Add G] (S Y : Finset G) : SumDominates S Y Y :=
  ⟨Subset.rfl, fun _ hy hy' ↦ (hy' hy).elim⟩

/-- A set `D` that dominates `Y` has at least `sumDomNum S Y` elements. -/
private lemma SumDominates.sumDomNum_le [Add G] {S D Y : Finset G} (h : SumDominates S D Y) :
    sumDomNum S Y ≤ #D :=
  Nat.sInf_le ⟨D, h, rfl⟩

/-- Some set of size `sumDomNum S Y` dominates `Y`. -/
private lemma exists_sumDominates_card_eq_sumDomNum [Add G] (S Y : Finset G) :
    ∃ D, SumDominates S D Y ∧ #D = sumDomNum S Y :=
  Nat.sInf_mem (s := {m | ∃ D, SumDominates S D Y ∧ #D = m}) ⟨#Y, Y, sumDominates_self S Y, rfl⟩

variable [DecidableEq G]

/-- A vertex `v ∈ Y` has at most `#Y - sumDomNum S Y` neighbors in `Y`, since the non-neighbors of
`v` dominate `Y`. -/
private lemma card_filter_add_mem_le [AddCommMagma G] (S : Finset G) {Y : Finset G} {v : G}
    (hv : v ∈ Y) :
    #{y ∈ Y | v ≠ y ∧ v + y ∈ S} ≤ #Y - sumDomNum S Y := by
  have h : SumDominates S (Y \ {y ∈ Y | v ≠ y ∧ v + y ∈ S}) Y := by
    refine ⟨sdiff_subset, ?_⟩
    intro y hy hy'
    refine ⟨v, by simp [hv], ?_⟩
    obtain ⟨-, h⟩ : v ≠ y ∧ v + y ∈ S := by simpa [hy] using hy'
    rwa [add_comm]
  grind [h.sumDomNum_le, card_sdiff_of_subset (filter_subset (fun y ↦ v ≠ y ∧ v + y ∈ S) Y),
    card_le_card (filter_subset (fun y ↦ v ≠ y ∧ v + y ∈ S) Y)]

/-- **Lemma 9.4**. The sums of distinct pairs of `Y` that lie in `S` are at most
`#Y * (#Y - sumDomNum S Y) / 2` many. -/
lemma two_mul_card_inter_restrictedSumset_le [AddCommMagma G] (S Y : Finset G) :
    2 * #(S ∩ restrictedSumset Y) ≤ #Y * (#Y - sumDomNum S Y) := by
  calc 2 * #(S ∩ restrictedSumset Y)
      ≤ #((Y ×ˢ Y).filter fun (a, b) ↦ a ≠ b ∧ a + b ∈ S) := by
        refine mul_card_image_le_card_of_maps_to (f := fun (a, b) ↦ a + b) ?_ 2 ?_
        · rintro ⟨a, b⟩ hab
          simp only [mem_filter, mem_product] at hab
          obtain ⟨⟨ha, hb⟩, hne, hS⟩ := hab
          exact mem_inter.2 ⟨hS, mem_restrictedSumset.2 ⟨a, ha, b, hb, hne, rfl⟩⟩
        · intro z hz
          obtain ⟨hS, hz⟩ := mem_inter.1 hz
          obtain ⟨a, ha, b, hb, hab, rfl⟩ := mem_restrictedSumset.1 hz
          rw [← card_pair (by simp [hab] : (a, b) ≠ (b, a))]
          refine card_le_card ?_
          simp [insert_subset_iff, ha, hb, hab, hab.symm, hS, add_comm b a]
    _ = ∑ v ∈ Y, #{y ∈ Y | v ≠ y ∧ v + y ∈ S} := by simp [card_filter, sum_product]
    _ ≤ #Y * (#Y - sumDomNum S Y) := by
        rw [← smul_eq_mul]
        apply sum_le_card_nsmul
        intro v hv
        exact card_filter_add_mem_le S hv

/-- If `S` meets the restricted sumset of `Y`, then `sumDomNum S Y < #Y`. -/
lemma sumDomNum_lt_card [AddCommMagma G] {S Y : Finset G} (h : ¬Disjoint S (restrictedSumset Y)) :
    sumDomNum S Y < #Y := by
  by_contra! hc
  grind [two_mul_card_inter_restrictedSumset_le S Y,
    card_pos.2 (not_disjoint_iff_nonempty_inter.1 h)]

omit [DecidableEq G] in
/-- The `k`-sets `Y` with `sumDomNum S Y = k - s` are at most
`(Fintype.card G).choose (k - s) * (#S * k) ^ s` many: such a `Y` is a dominating set `D` of size
`k - s` together with an `s`-subset of `S - D`. -/
lemma card_filter_sumDomNum_eq_le [Fintype G] [AddCommGroup G] (S : Finset G) {k s : ℕ}
    (hs : s ≤ k) :
    #{Y : Finset G | #Y = k ∧ sumDomNum S Y = k - s} ≤
      (Fintype.card G).choose (k - s) * (#S * k) ^ s := by
  classical
  calc #{Y : Finset G | #Y = k ∧ sumDomNum S Y = k - s}
      ≤ #((powersetCard (k - s) univ).biUnion
          fun D ↦ (powersetCard s (S - D)).image (D ∪ ·)) := by
        refine card_le_card ?_
        intro Y hY
        obtain ⟨hYk, hYt⟩ : #Y = k ∧ sumDomNum S Y = k - s := by simpa using hY
        obtain ⟨D, ⟨hDY, hdom⟩, hD⟩ := exists_sumDominates_card_eq_sumDomNum S Y
        simp only [mem_biUnion, mem_image, mem_powersetCard]
        refine ⟨D, ⟨subset_univ _, by grind⟩, Y \ D,
          ⟨?_, by grind [card_sdiff_of_subset hDY]⟩, union_sdiff_of_subset hDY⟩
        intro y hy
        obtain ⟨hyY, hyD⟩ := mem_sdiff.1 hy
        obtain ⟨d, hd, hyd⟩ := hdom y hyY hyD
        exact mem_sub.2 ⟨y + d, hyd, d, hd, add_sub_cancel_right y d⟩
    _ ≤ #(powersetCard (k - s) (univ : Finset G)) * (#S * k) ^ s := by
        refine card_biUnion_le_card_mul _ _ _ ?_
        intro D hD
        grw [card_image_le, card_powersetCard, Nat.choose_le_pow, card_sub_le]
        gcongr
        grind
    _ = _ := by rw [card_powersetCard, card_univ]

end IndepNumSparserRandomCayleyGraphs
