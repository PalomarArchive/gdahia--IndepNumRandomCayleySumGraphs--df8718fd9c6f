/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import IndepNumSparserRandomCayleyGraphs.Dissociation.Basic
public import IndepNumSparserRandomCayleyGraphs.Grid.L1Ball
public import Mathlib.Algebra.Field.ZMod
import IndepNumSparserRandomCayleyGraphs.Finset.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith  -- shake: keep
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.Ring  -- shake: keep

/-!
# Counting sets by a maximal dissociated subset

Let `p` be a prime and `M < p`. If `D` is a maximal `M`-dissociated subset of `X ⊆ ZMod p`, every
`x ∈ X \ D` satisfies a relation `c₀ * x + ∑ y ∈ D, c y * y = 0` with `c₀ ≠ 0` and
`|c₀| + ∑ y ∈ D, |c y| ≤ M`, so `x` is determined by `D` and a vector `c ∈ l1Ball (Option D) M`.
Counting the choices of `D` and of these vectors bounds the number of sets `X` of size at most `k`
whose `M`-dissociated subsets have size at most `d` by `(p + 1) ^ d * ((2 * d + 3) ^ M + 1) ^ k`.
This is the counting step in the proof of Proposition 8.6.

## Main definitions

* `solveCoeffs D c`: the solution `x` of `c none * x + ∑ y : D, c (some y) * y = 0`.
* `coeffCandidates M D`: the solutions for the vectors `c ∈ l1Ball (Option D) M`.

## Main statements

* `mem_coeffCandidates_of_not_isMDissociated`: the points that cannot be added to an `M`-dissociated
  set `D` are candidates for `D`.
* `sdiff_subset_coeffCandidates`: the points outside an `M`-dissociated subset of maximum size are
  candidates for it.
* `card_le_of_forall_isMDissociated_card_le`: at most `(p + 1) ^ d * ((2 * d + 3) ^ M + 1) ^ k` sets
  of size at most `k` have all their `M`-dissociated subsets of size at most `d`.
-/

public section

open Finset

namespace IndepNumSparserRandomCayleyGraphs

variable {M p : ℕ} [Fact p.Prime]

/-- The solution `x` of `c none * x + ∑ y : D, c (some y) * y = 0`. -/
def solveCoeffs (D : Finset (ZMod p)) (c : Option D → ℤ) : ZMod p :=
  -(c none : ZMod p)⁻¹ * ∑ y : D, (c (some y) : ZMod p) * y

/-- The solutions `solveCoeffs D c` for the vectors `c ∈ l1Ball (Option D) M`. -/
def coeffCandidates (M : ℕ) (D : Finset (ZMod p)) : Finset (ZMod p) :=
  (l1Ball (Option D) M).image (solveCoeffs D)

variable {D : Finset (ZMod p)}

/-- There are at most `(2 * #D + 3) ^ M` candidates for `D`. -/
private lemma card_coeffCandidates_le : #(coeffCandidates M D) ≤ (2 * #D + 3) ^ M := by
  grw [coeffCandidates, card_image_le, card_l1Ball_le, Fintype.card_option, Fintype.card_coe,
    (by ring : 2 * (#D + 1) + 1 = 2 * #D + 3)]

/-- A nonzero integer `a` with `|a| ≤ M < p` is nonzero in `ZMod p`. -/
private lemma intCast_ne_zero_of_abs_le {a : ℤ} (ha : a ≠ 0) (hM : |a| ≤ M) (hMp : M < p) :
    (a : ZMod p) ≠ 0 := by
  rw [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
  intro h
  exact ha (Int.eq_zero_of_abs_lt_dvd h (by grind))

/-- A point `x ∉ D` such that `insert x D` is not `M`-dissociated is a candidate for `D`. -/
lemma mem_coeffCandidates_of_not_isMDissociated (hMp : M < p) (hD : IsMDissociated M D) {x : ZMod p}
    (hx : x ∉ D) (h : ¬IsMDissociated M (insert x D)) :
    x ∈ coeffCandidates M D := by
  simp only [IsMDissociated, not_forall, exists_prop] at h
  obtain ⟨c, hc, hsum, y, hy, hcy⟩ := h
  rw [sum_insert hx] at hc hsum
  have hcx : c x ≠ 0 := by
    intro hcx
    simp only [hcx, zero_smul, abs_zero, zero_add] at hc hsum
    grind [hD c hc hsum]
  refine mem_image.2 ⟨fun o ↦ o.elim (c x) fun y ↦ c y, mem_l1Ball.2 ?_, ?_⟩
  · simpa [Fintype.sum_option, sum_attach D fun y ↦ |c y|] using hc
  · have := intCast_ne_zero_of_abs_le hcx
      (by linarith [(by positivity : 0 ≤ ∑ y ∈ D, |c y|)]) hMp
    simp only [zsmul_eq_mul] at hsum
    simp only [solveCoeffs, Option.elim_none, Option.elim_some,
      sum_coe_sort D fun y ↦ (c y : ZMod p) * y]
    field_simp
    linear_combination -hsum

/-- Points of `X` outside an `M`-dissociated subset `D` of maximum size are candidates for `D`. -/
lemma sdiff_subset_coeffCandidates (hMp : M < p) {X : Finset (ZMod p)} (hDX : D ⊆ X)
    (hD : IsMDissociated M D) (hmax : ∀ D' ⊆ X, IsMDissociated M D' → #D' ≤ #D) :
    X \ D ⊆ coeffCandidates M D := by
  intro x hx
  obtain ⟨hxX, hxD⟩ := mem_sdiff.1 hx
  refine mem_coeffCandidates_of_not_isMDissociated hMp hD hxD ?_
  intro h
  simpa [card_insert_of_notMem hxD] using hmax _ (insert_subset hxX hDX) h

/-- At most `((2 * #D + 3) ^ M + 1) ^ k` sets of size at most `k` contain `D` and have all their
points outside `D` among the candidates for `D`. -/
private lemma card_le_of_forall_sdiff_subset_coeffCandidates {𝒳 : Finset (Finset (ZMod p))} {k : ℕ}
    (hk : ∀ X ∈ 𝒳, #X ≤ k) (hDX : ∀ X ∈ 𝒳, D ⊆ X) (hXD : ∀ X ∈ 𝒳, X \ D ⊆ coeffCandidates M D) :
    #𝒳 ≤ ((2 * #D + 3) ^ M + 1) ^ k := by
  grw [card_le_card_of_injOn (· \ D) (t := {Y ∈ (coeffCandidates M D).powerset | #Y ≤ k}) ?_ ?_,
    card_filter_powerset_card_le_le, card_coeffCandidates_le]
  · intro X hX
    rw [mem_coe, mem_filter, mem_powerset]
    exact ⟨hXD X hX, (card_le_card sdiff_subset).trans (hk X hX)⟩
  · intro X hX X' hX' h
    rw [← sdiff_union_of_subset (hDX X hX), ← sdiff_union_of_subset (hDX X' hX')]
    exact congrArg (· ∪ D) h

/-- The sets `X ⊆ ZMod p` of size at most `k` whose `M`-dissociated subsets have at most `d`
elements number at most `(p + 1) ^ d * ((2 * d + 3) ^ M + 1) ^ k`, if `M < p`. -/
lemma card_le_of_forall_isMDissociated_card_le (hMp : M < p) {𝒳 : Finset (Finset (ZMod p))}
    {k d : ℕ} (hk : ∀ X ∈ 𝒳, #X ≤ k) (hd : ∀ X ∈ 𝒳, ∀ D ⊆ X, IsMDissociated M D → #D ≤ d) :
    #𝒳 ≤ (p + 1) ^ d * ((2 * d + 3) ^ M + 1) ^ k := by
  classical
  choose D hD hDmax using fun X : Finset (ZMod p) ↦ exists_max_image
    {D ∈ X.powerset | IsMDissociated M D} card ⟨∅, by simp [isMDissociated_empty]⟩
  simp only [mem_filter, mem_powerset, and_imp] at hD hDmax
  grw [card_le_mul_card_image_of_maps_to (f := D) (t := {D' ∈ univ.powerset | #D' ≤ d}) ?_
    (((2 * d + 3) ^ M + 1) ^ k) ?_, card_filter_powerset_card_le_le, card_univ, ZMod.card,
    mul_comm]
  · intro X hX
    obtain ⟨hDX, hDdis⟩ := hD X
    simpa using hd X hX _ hDX hDdis
  · intro D' hD'
    obtain ⟨-, hD'd⟩ := mem_filter.1 hD'
    grw [← hD'd]
    apply card_le_of_forall_sdiff_subset_coeffCandidates
    · intro X hX
      obtain ⟨hX, -⟩ := mem_filter.1 hX
      exact hk X hX
    · intro X hX
      obtain ⟨-, rfl⟩ := mem_filter.1 hX
      obtain ⟨hDX, -⟩ := hD X
      exact hDX
    · intro X hX
      obtain ⟨-, rfl⟩ := mem_filter.1 hX
      obtain ⟨hDX, hDdis⟩ := hD X
      exact sdiff_subset_coeffCandidates hMp hDX hDdis (hDmax X)

end IndepNumSparserRandomCayleyGraphs
