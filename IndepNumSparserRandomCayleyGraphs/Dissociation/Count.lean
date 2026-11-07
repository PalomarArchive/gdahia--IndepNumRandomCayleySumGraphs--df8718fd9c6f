/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import IndepNumSparserRandomCayleyGraphs.Dissociation.Basic
public import IndepNumSparserRandomCayleyGraphs.Grid.L1Ball
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith  -- shake: keep
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring  -- shake: keep

/-!
# Counting sets by a maximal dissociated subset

Let `p` be a prime and `M < p`. If `D` is a maximal `M`-dissociated subset of
`X ⊆ ZMod p`, every `x ∈ X \ D` satisfies a relation `c₀ * x + ∑ y ∈ D, c y * y = 0` with
`c₀ ≠ 0` and `|c₀| + ∑ y ∈ D, |c y| ≤ M`, so `x` is determined by `D` and an integer vector of
`ℓ¹` norm at most `M` indexed by `Option D`. Counting the choices of `D` and of these vectors
bounds the number of sets `X` of size at most `k` whose `M`-dissociated subsets have size at most
`d` by `(p + 1) ^ d * ((2 * d + 3) ^ M + 1) ^ k`. This is the counting step in the proof of
Proposition 8.6.

## Main definitions

* `solveCoeffs D c`: the solution `x` of `c none * x + ∑ y : D, c (some y) * y = 0`.
* `coeffCandidates M D`: the solutions for the vectors `c` of `ℓ¹` norm at most `M`.

## Main statements

* `card_filter_powerset_card_le_le`: at most `(#T + 1) ^ j` subsets of `T` have at most `j`
  elements.
* `mem_coeffCandidates_of_not_isMDissociated`: the points that cannot be added to an
  `M`-dissociated set `D` are candidates for `D`.
* `card_le_of_forall_isMDissociated_card_le`: the count.
-/

@[expose] public section

open Finset

namespace IndepNumSparserRandomCayleyGraphs

lemma card_filter_powerset_card_le_le {α : Type*} (T : Finset α) (j : ℕ) :
    #{Y ∈ T.powerset | #Y ≤ j} ≤ (#T + 1) ^ j := by
  classical
  induction j with
  | zero =>
    refine (card_le_card (t := {∅}) ?_).trans (by simp)
    intro Y hY
    simp_all
  | succ j ih =>
    refine (card_le_card (t := {Y ∈ T.powerset | #Y ≤ j} ∪
      (T ×ˢ {Y ∈ T.powerset | #Y ≤ j}).image fun x ↦ insert x.1 x.2) ?_).trans ?_
    · intro Y hY
      rw [mem_filter, mem_powerset] at hY
      rcases Y.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
      · exact mem_union_left _ (by simp)
      · refine mem_union_right _ (mem_image.2 ⟨(a, Y.erase a), ?_, insert_erase ha⟩)
        simp only [mem_product, mem_filter, mem_powerset, card_erase_of_mem ha]
        exact ⟨hY.1 ha, (erase_subset _ _).trans hY.1, by grind⟩
    · refine (card_union_le _ _).trans ?_
      have := card_image_le (s := T ×ˢ {Y ∈ T.powerset | #Y ≤ j}) (f := fun x ↦ insert x.1 x.2)
      rw [card_product] at this
      rw [pow_succ]
      nlinarith

variable {G : Type*} [AddCommGroup G] {M : ℕ}

lemma isMDissociated_empty : IsMDissociated M (∅ : Finset G) := by
  simp [IsMDissociated]

variable {p : ℕ} [Fact p.Prime]

/-- The solution `x` of `c none * x + ∑ y : D, c (some y) * y = 0`. -/
def solveCoeffs (D : Finset (ZMod p)) (c : Option D → ℤ) : ZMod p :=
  -(c none : ZMod p)⁻¹ * ∑ y : D, (c (some y) : ZMod p) * y

/-- The solutions `solveCoeffs D c` for the vectors `c : Option D → ℤ` of `ℓ¹` norm at most
`M`. -/
def coeffCandidates (M : ℕ) (D : Finset (ZMod p)) : Finset (ZMod p) :=
  (l1Ball (Option D) M).image (solveCoeffs D)

variable {D : Finset (ZMod p)}

lemma card_coeffCandidates_le : #(coeffCandidates M D) ≤ (2 * #D + 3) ^ M := by
  refine card_image_le.trans ((card_l1Ball_le M).trans_eq ?_)
  rw [Fintype.card_option, Fintype.card_coe]
  ring

lemma intCast_ne_zero_of_abs_le {a : ℤ} (ha : a ≠ 0) (hM : |a| ≤ M) (hMp : M < p) :
    (a : ZMod p) ≠ 0 := by
  rw [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
  intro h
  have := Int.natAbs_le_of_dvd_ne_zero h ha
  rw [Int.natAbs_natCast] at this
  rw [Int.abs_eq_natAbs] at hM
  grind

/-- A point `x ∉ D` such that `insert x D` is not `M`-dissociated is a candidate for `D`. -/
lemma mem_coeffCandidates_of_not_isMDissociated (hMp : M < p) (hD : IsMDissociated M D)
    {x : ZMod p} (hx : x ∉ D) (h : ¬IsMDissociated M (insert x D)) :
    x ∈ coeffCandidates M D := by
  simp only [IsMDissociated, not_forall, exists_prop] at h
  obtain ⟨c, hc, hsum, y, hy, hcy⟩ := h
  rw [sum_insert hx] at hc hsum
  have hcx : c x ≠ 0 := by
    intro hcx
    rw [hcx, zero_smul, zero_add] at hsum
    rw [hcx, abs_zero, zero_add] at hc
    rcases mem_insert.1 hy with rfl | hy
    · exact hcy hcx
    · exact hcy (hD c hc hsum y hy)
  refine mem_image.2 ⟨fun o ↦ o.elim (c x) fun y ↦ c y, mem_l1Ball.2 ?_, ?_⟩
  · rw [Fintype.sum_option, Option.elim_none]
    simp only [Option.elim_some]
    rwa [sum_coe_sort D fun y ↦ |c y|]
  · have hsum_nonneg : 0 ≤ ∑ y ∈ D, |c y| := sum_nonneg fun y _ ↦ abs_nonneg (c y)
    have hx0 := intCast_ne_zero_of_abs_le hcx (by linarith) hMp
    simp only [zsmul_eq_mul] at hsum
    rw [solveCoeffs, Option.elim_none]
    simp only [Option.elim_some]
    rw [sum_coe_sort D fun y ↦ (c y : ZMod p) * y]
    field_simp
    linear_combination -hsum

/-- The sets `X ⊆ ZMod p` of size at most `k` whose `M`-dissociated subsets have at most `d`
elements number at most `(p + 1) ^ d * ((2 * d + 3) ^ M + 1) ^ k`, if `M < p`. -/
theorem card_le_of_forall_isMDissociated_card_le (hMp : M < p) {𝒳 : Finset (Finset (ZMod p))}
    {k d : ℕ} (hk : ∀ X ∈ 𝒳, #X ≤ k) (hd : ∀ X ∈ 𝒳, ∀ D ⊆ X, IsMDissociated M D → #D ≤ d) :
    #𝒳 ≤ (p + 1) ^ d * ((2 * d + 3) ^ M + 1) ^ k := by
  classical
  choose D hD hDmax using fun X : Finset (ZMod p) ↦ exists_max_image
    ({D ∈ X.powerset | IsMDissociated M D}) card ⟨∅, mem_filter.2 ⟨empty_mem_powerset X,
      isMDissociated_empty⟩⟩
  simp only [mem_filter, mem_powerset] at hD hDmax
  set 𝒟 : Finset (Finset (ZMod p)) := {D ∈ (univ : Finset (ZMod p)).powerset | #D ≤ d}
  refine (card_le_card_of_injOn (fun X ↦ (D X, X \ D X)) (t := 𝒟.biUnion fun D' ↦
    ({Y ∈ (coeffCandidates M D').powerset | #Y ≤ k}).image fun Y ↦ (D', Y)) ?_ ?_).trans ?_
  · intro X hX
    rw [mem_coe] at hX
    rw [mem_coe, mem_biUnion]
    refine ⟨D X, mem_filter.2 ⟨mem_powerset.2 (subset_univ _), hd X hX _ (hD X).1 (hD X).2⟩,
      mem_image.2 ⟨X \ D X, mem_filter.2 ⟨mem_powerset.2 ?_, (card_le_card sdiff_subset).trans
        (hk X hX)⟩, rfl⟩⟩
    intro x hx
    rw [mem_sdiff] at hx
    refine mem_coeffCandidates_of_not_isMDissociated hMp (hD X).2 hx.2 ?_
    intro h
    have := hDmax X (insert x (D X)) ⟨insert_subset hx.1 (hD X).1, h⟩
    rw [card_insert_of_notMem hx.2] at this
    grind
  · intro X hX X' hX' h
    simp only [Prod.mk.injEq] at h
    rw [← sdiff_union_of_subset (hD X).1, ← sdiff_union_of_subset (hD X').1, h.2, h.1]
  · refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ (((2 * d + 3) ^ M + 1) ^ k) ?_).trans ?_)
    · intro D' hD'
      rw [mem_filter] at hD'
      refine card_image_le.trans ((card_filter_powerset_card_le_le _ k).trans ?_)
      gcongr
      exact card_coeffCandidates_le.trans (by gcongr; exact hD'.2)
    · rw [smul_eq_mul]
      gcongr
      refine (card_filter_powerset_card_le_le _ d).trans_eq ?_
      rw [card_univ, ZMod.card]

end IndepNumSparserRandomCayleyGraphs
