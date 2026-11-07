/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import IndepNumSparserRandomCayleyGraphs.Grid.Basic
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith  -- shake: keep

/-!
# Lower and upper coordinates of points of the grid

For `S : Finset (ι → ℤ)` and `y ∈ S + unitVectors ι`, the lower coordinates of `y` are the `i`
with `y - Pi.single i 1 ∈ S`. Counting the pairs `(y, i)` shows that `Fintype.card ι * #S` is
`#(S + unitVectors ι)` plus the excess `∑ y, (#(lowerCoords S y) - 1)`. Pairs of distinct lower
coordinates of `y`, and pairs of distinct upper coordinates of `z`, correspond to adjacent triples
`(s, i, j)`, with `s` and `s + Pi.single i 1 - Pi.single j 1` in `S`. There are at most
`#S.offDiag` adjacent triples. This bounds the contribution of the points with many lower
coordinates, and the number of points with many upper coordinates.

## Main definitions

* `lowerCoords S y`: the `i` with `y - Pi.single i 1 ∈ S`.
* `upperCoords S z`: the `i` with `z + Pi.single i 1 ∈ S`.
* `adjTriples S`: the triples `(s, i, j)` with `i ≠ j`, `s ∈ S` and
  `s + Pi.single i 1 - Pi.single j 1 ∈ S`.

## Main statements

* `card_mul_card_eq_card_add_add_sum`: `Fintype.card ι * #S` is `#(S + unitVectors ι)` plus the
  excess of the lower coordinates.
* `mul_sum_card_lowerCoords_le`: the points with at least `t` lower coordinates carry at most
  `#S.offDiag / (t - 1)` lower coordinates.
* `mul_card_filter_le_card_offDiag`: at most `#S.offDiag / (t * (t - 1))` points have at least
  `t` upper coordinates.
* `sum_card_offDiag_upperCoords_add_le`: pairs of upper coordinates of a set `B` of points, in
  terms of `#B.offDiag`.
-/

@[expose] public section

open Finset
open scoped Pointwise

namespace IndepNumSparserRandomCayleyGraphs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The coordinates `i` with `y - Pi.single i 1 ∈ S`. -/
def lowerCoords (S : Finset (ι → ℤ)) (y : ι → ℤ) : Finset ι :=
  {i | y - Pi.single i 1 ∈ S}

/-- The coordinates `i` with `z + Pi.single i 1 ∈ S`. -/
def upperCoords (S : Finset (ι → ℤ)) (z : ι → ℤ) : Finset ι :=
  {i | z + Pi.single i 1 ∈ S}

/-- The triples `(s, i, j)` with `i ≠ j`, `s ∈ S` and `s + Pi.single i 1 - Pi.single j 1 ∈ S`. -/
def adjTriples (S : Finset (ι → ℤ)) : Finset ((ι → ℤ) × ι × ι) :=
  (S ×ˢ univ ×ˢ univ).filter fun p ↦
    p.2.1 ≠ p.2.2 ∧ p.1 + Pi.single p.2.1 1 - Pi.single p.2.2 1 ∈ S

variable {S : Finset (ι → ℤ)}

@[simp]
lemma mem_lowerCoords {y : ι → ℤ} {i : ι} : i ∈ lowerCoords S y ↔ y - Pi.single i 1 ∈ S := by
  simp [lowerCoords]

@[simp]
lemma mem_upperCoords {z : ι → ℤ} {i : ι} : i ∈ upperCoords S z ↔ z + Pi.single i 1 ∈ S := by
  simp [upperCoords]

lemma mem_adjTriples {s : ι → ℤ} {i j : ι} :
    (s, i, j) ∈ adjTriples S ↔ s ∈ S ∧ i ≠ j ∧ s + Pi.single i 1 - Pi.single j 1 ∈ S := by
  simp [adjTriples]

omit [Fintype ι] [DecidableEq ι] in
lemma card_offDiag_le_sq {α : Type*} (s : Finset α) : #s.offDiag ≤ #s ^ 2 := by
  rw [offDiag_card, sq]
  exact Nat.sub_le _ _

omit [Fintype ι] [DecidableEq ι] in
lemma two_mul_card_sub_one_le_card_offDiag {α : Type*} (s : Finset α) :
    2 * (#s - 1) ≤ #s.offDiag := by
  rw [offDiag_card, ← Nat.mul_sub_one]
  rcases Nat.lt_or_ge #s 2 with h | h
  · simp [(by grind : #s - 1 = 0)]
  · exact Nat.mul_le_mul_right _ h

lemma card_filter_sub_single_mem (i : ι) :
    #{y ∈ S + unitVectors ι | y - Pi.single i 1 ∈ S} = #S := by
  refine card_nbij' (· - Pi.single i 1) (· + Pi.single i 1) ?_ ?_ ?_ ?_
  · intro y hy
    simp_all
  · intro s hs
    simp only [coe_filter, Set.mem_ofPred_eq, add_sub_cancel_right]
    exact ⟨add_mem_add hs (mem_unitVectors.2 ⟨i, rfl⟩), mem_coe.1 hs⟩
  · intro y _
    simp
  · intro s _
    simp

lemma sum_card_lowerCoords :
    ∑ y ∈ S + unitVectors ι, #(lowerCoords S y) = Fintype.card ι * #S := by
  simp_rw [lowerCoords, card_filter]
  rw [sum_comm]
  simp_rw [← card_filter, card_filter_sub_single_mem, sum_const, card_univ, smul_eq_mul]

lemma one_le_card_lowerCoords {y : ι → ℤ} (hy : y ∈ S + unitVectors ι) :
    1 ≤ #(lowerCoords S y) := by
  obtain ⟨s, hs, v, hv, rfl⟩ := mem_add.1 hy
  obtain ⟨i, rfl⟩ := mem_unitVectors.1 hv
  exact card_pos.2 ⟨i, by simpa⟩

lemma card_mul_card_eq_card_add_add_sum :
    Fintype.card ι * #S =
      #(S + unitVectors ι) + ∑ y ∈ S + unitVectors ι, (#(lowerCoords S y) - 1) := by
  rw [← sum_card_lowerCoords, card_eq_sum_ones, ← sum_add_distrib]
  apply sum_congr rfl
  intro y hy
  have := one_le_card_lowerCoords hy
  grind

lemma card_adjTriples_le : #(adjTriples S) ≤ #S.offDiag := by
  refine card_le_card_of_injOn (fun p ↦ (p.1, p.1 + Pi.single p.2.1 1 - Pi.single p.2.2 1)) ?_ ?_
  · rintro ⟨s, i, j⟩ h
    rw [mem_coe, mem_adjTriples] at h
    obtain ⟨hs, hij, hs'⟩ := h
    simp only [coe_offDiag, Set.mem_offDiag, mem_coe]
    refine ⟨hs, hs', fun h ↦ hij ?_⟩
    have := congrFun h i
    simp [hij] at this
  · rintro ⟨s, i, j⟩ h ⟨s', k, l⟩ h' heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, heq⟩ := heq
    rw [mem_coe, mem_adjTriples] at h
    rw [add_sub_assoc, add_sub_assoc] at heq
    obtain ⟨rfl, rfl⟩ := (single_sub_single_eq_iff (k := k) (l := l) h.2.1).1 (add_left_cancel heq)
    rfl

/-- Pairs of distinct lower coordinates of the points `y` with `P y` correspond to the adjacent
triples `(s, i, j)` with `P (s + Pi.single i 1)`. -/
lemma sum_card_offDiag_lowerCoords_filter (P : (ι → ℤ) → Prop) [DecidablePred P] :
    ∑ y ∈ S + unitVectors ι with P y, #(lowerCoords S y).offDiag =
      #{p ∈ adjTriples S | P (p.1 + Pi.single p.2.1 1)} := by
  rw [← card_sigma]
  refine card_nbij' (fun x ↦ (x.1 - Pi.single x.2.1 1, x.2.1, x.2.2))
    (fun p ↦ ⟨p.1 + Pi.single p.2.1 1, p.2.1, p.2.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨y, i, j⟩ h
    simp only [coe_sigma, Set.mem_sigma_iff, coe_filter, mem_coe, coe_offDiag,
      Set.mem_offDiag, mem_lowerCoords] at h
    simp only [coe_filter, Set.mem_ofPred_eq, mem_adjTriples, sub_add_cancel]
    exact ⟨⟨h.2.1, h.2.2.2, h.2.2.1⟩, h.1.2⟩
  · rintro ⟨s, i, j⟩ h
    simp only [coe_filter, Set.mem_ofPred_eq, mem_adjTriples] at h
    simp only [coe_sigma, Set.mem_sigma_iff, coe_filter, mem_coe, coe_offDiag,
      Set.mem_offDiag, mem_lowerCoords, add_sub_cancel_right]
    refine ⟨⟨add_mem_add h.1.1 (mem_unitVectors.2 ⟨i, rfl⟩), h.2⟩, h.1.1, h.1.2.2, h.1.2.1⟩
  · rintro ⟨y, i, j⟩ _
    simp
  · rintro ⟨s, i, j⟩ _
    simp

/-- Pairs of distinct upper coordinates of the points `z` with `P z` correspond to the adjacent
triples `(s, i, j)` with `P (s - Pi.single j 1)`. -/
lemma sum_card_offDiag_upperCoords_filter (P : (ι → ℤ) → Prop) [DecidablePred P] :
    ∑ z ∈ S - unitVectors ι with P z, #(upperCoords S z).offDiag =
      #{p ∈ adjTriples S | P (p.1 - Pi.single p.2.2 1)} := by
  rw [← card_sigma]
  refine card_nbij' (fun x ↦ (x.1 + Pi.single x.2.2 1, x.2.1, x.2.2))
    (fun p ↦ ⟨p.1 - Pi.single p.2.2 1, p.2.1, p.2.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨z, i, j⟩ h
    simp only [coe_sigma, Set.mem_sigma_iff, coe_filter, mem_coe, coe_offDiag,
      Set.mem_offDiag, mem_upperCoords] at h
    simp only [coe_filter, Set.mem_ofPred_eq, mem_adjTriples, add_sub_cancel_right,
      add_right_comm _ (Pi.single j 1) (Pi.single i 1)]
    exact ⟨⟨h.2.2.1, h.2.2.2, h.2.1⟩, h.1.2⟩
  · rintro ⟨s, i, j⟩ h
    simp only [coe_filter, Set.mem_ofPred_eq, mem_adjTriples] at h
    simp only [coe_sigma, Set.mem_sigma_iff, coe_filter, mem_coe, coe_offDiag,
      Set.mem_offDiag, mem_upperCoords, sub_add_cancel, sub_add_eq_add_sub]
    exact ⟨⟨sub_mem_sub h.1.1 (mem_unitVectors.2 ⟨j, rfl⟩), h.2⟩, h.1.2.2, h.1.1, h.1.2.1⟩
  · rintro ⟨z, i, j⟩ _
    simp
  · rintro ⟨s, i, j⟩ _
    simp

lemma sum_card_offDiag_lowerCoords_le :
    ∑ y ∈ S + unitVectors ι, #(lowerCoords S y).offDiag ≤ #S.offDiag := by
  have h := sum_card_offDiag_lowerCoords_filter (S := S) fun _ ↦ True
  rw [filter_true, filter_true] at h
  exact h.le.trans card_adjTriples_le

/-- The points with at least `t` lower coordinates carry at most `#S.offDiag / (t - 1)` lower
coordinates. -/
lemma mul_sum_card_lowerCoords_le (t : ℕ) :
    (t - 1) * ∑ y ∈ S + unitVectors ι with t ≤ #(lowerCoords S y), #(lowerCoords S y) ≤
      #S.offDiag := by
  refine le_trans ?_ ((sum_le_sum_of_subset
    (filter_subset (fun y ↦ t ≤ #(lowerCoords S y)) _)).trans sum_card_offDiag_lowerCoords_le)
  rw [mul_sum]
  apply sum_le_sum
  intro y hy
  rw [offDiag_card, mem_filter] at *
  rw [mul_comm, Nat.mul_sub_one]
  exact Nat.sub_le_sub_right (Nat.mul_le_mul_left _ hy.2) _

/-- The points with at least `t` upper coordinates number at most `#S.offDiag / (t * (t - 1))`. -/
lemma mul_card_filter_le_card_offDiag (t : ℕ) :
    t * (t - 1) * #{z ∈ S - unitVectors ι | t ≤ #(upperCoords S z)} ≤ #S.offDiag := by
  refine le_trans ?_ ((sum_card_offDiag_upperCoords_filter (S := S)
    fun z ↦ t ≤ #(upperCoords S z)).le.trans ((card_filter_le _ _).trans card_adjTriples_le))
  rw [mul_comm, ← smul_eq_mul]
  apply card_nsmul_le_sum
  intro z hz
  rw [offDiag_card, ← Nat.mul_sub_one]
  exact Nat.mul_le_mul (mem_filter.1 hz).2 (Nat.sub_le_sub_right (mem_filter.1 hz).2 1)

lemma card_upperCoords_eq (z : ι → ℤ) :
    #(upperCoords S z) = #{s ∈ S | s - z ∈ unitVectors ι} := by
  refine card_bij (fun i _ ↦ z + Pi.single i 1) ?_ ?_ ?_
  · intro i hi
    simp_all [mem_unitVectors]
  · intro i _ j _ h
    exact Pi.single_left_injective one_ne_zero (add_left_cancel h)
  · intro s hs
    obtain ⟨i, hi⟩ := mem_unitVectors.1 (mem_filter.1 hs).2
    exact ⟨i, by simp [hi, (mem_filter.1 hs).1], eq_sub_iff_add_eq'.1 hi⟩

/-- Two distinct points `z` and `z'` lie below at most one common point. -/
lemma eq_of_sub_mem_unitVectors {s s' z z' : ι → ℤ} (hzz' : z ≠ z')
    (hs : s - z ∈ unitVectors ι) (hs' : s - z' ∈ unitVectors ι)
    (ht : s' - z ∈ unitVectors ι) (ht' : s' - z' ∈ unitVectors ι) : s = s' := by
  obtain ⟨a, ha⟩ := mem_unitVectors.1 hs
  obtain ⟨b, hb⟩ := mem_unitVectors.1 hs'
  obtain ⟨c, hc⟩ := mem_unitVectors.1 ht
  obtain ⟨d, hd⟩ := mem_unitVectors.1 ht'
  have hba : b ≠ a := by
    rintro rfl
    exact hzz' (by rw [← sub_sub_cancel s z, ← ha, hb, sub_sub_cancel])
  have h : (Pi.single b 1 - Pi.single a 1 : ι → ℤ) = Pi.single d 1 - Pi.single c 1 := by
    rw [hb, ha, hd, hc]
    abel
  obtain ⟨-, rfl⟩ := (single_sub_single_eq_iff hba).1 h
  rw [← sub_add_cancel s z, ← sub_add_cancel s' z, ← ha, ← hc]

/-- Two distinct points lie below at most one common point of `S`, so the sets of points of `S`
above the points of `B` overlap in at most `#B.offDiag` points. -/
lemma sum_card_upperCoords_le (B : Finset (ι → ℤ)) :
    ∑ z ∈ B, #(upperCoords S z) ≤ #S + #B.offDiag := by
  simp_rw [card_upperCoords_eq, card_filter]
  rw [sum_comm]
  simp_rw [← card_filter]
  refine (sum_le_sum fun s _ ↦ (?_ : #{z ∈ B | s - z ∈ unitVectors ι} ≤
    1 + #({z ∈ B | s - z ∈ unitVectors ι} : Finset _).offDiag)).trans ?_
  · rw [offDiag_card]
    generalize #{z ∈ B | s - z ∈ unitVectors ι} = m
    cases m with
    | zero => simp
    | succ m =>
      rw [← Nat.mul_sub_one, Nat.add_sub_cancel]
      nlinarith
  rw [sum_add_distrib, card_eq_sum_ones S, ← card_sigma]
  gcongr
  refine card_le_card_of_injOn (fun x ↦ x.2) ?_ ?_
  · rintro ⟨s, z, z'⟩ h
    simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, coe_offDiag, Set.mem_offDiag,
      coe_filter] at h
    simp only [coe_offDiag, Set.mem_offDiag, mem_coe]
    exact ⟨h.2.1.1, h.2.2.1.1, h.2.2.2⟩
  · rintro ⟨s, z, z'⟩ h ⟨s', w, w'⟩ h' heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_offDiag, mem_filter] at h h'
    rw [eq_of_sub_mem_unitVectors h.2.2.2 h.2.1.2 h.2.2.1.2 h'.2.1.2 h'.2.2.1.2]

lemma sum_card_offDiag_upperCoords_add_le [Nonempty ι] (B : Finset (ι → ℤ)) :
    ∑ z ∈ B, #(upperCoords S z).offDiag + #S + #B.offDiag ≤
      Fintype.card ι * (#S + #B.offDiag) := by
  have h : ∑ z ∈ B, #(upperCoords S z).offDiag + ∑ z ∈ B, #(upperCoords S z) ≤
      Fintype.card ι * ∑ z ∈ B, #(upperCoords S z) := by
    rw [← sum_add_distrib, mul_sum]
    apply sum_le_sum
    intro z _
    rw [offDiag_card, Nat.sub_add_cancel (Nat.le_mul_self _)]
    exact Nat.mul_le_mul_right _ (card_le_univ _)
  nlinarith [sum_card_upperCoords_le (S := S) B, Fintype.card_pos (α := ι)]

end IndepNumSparserRandomCayleyGraphs
