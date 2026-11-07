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
import Mathlib.Tactic.Linarith  -- shake: keep

/-!
# Lower and upper coordinates of points of the grid

For `S : Finset (ι → ℤ)` and `y ∈ S + unitVectors ι`, the lower coordinates of `y` are the `i` with
`y - Pi.single i 1 ∈ S`. Counting the pairs `(y, i)` shows that `Fintype.card ι * #S` is
`#(S + unitVectors ι)` plus the excess `∑ y ∈ S + unitVectors ι, (#(lowerCoords S y) - 1)`. Pairs of
distinct lower coordinates of `y`, and pairs of distinct upper coordinates of `z`, correspond to
adjacent triples `(s, i, j)`, with `s` and `s + Pi.single i 1 - Pi.single j 1` in `S`. There are at
most `#S.offDiag` adjacent triples. This bounds the contribution of the points with many lower
coordinates, and the number of points with many upper coordinates.

## Main definitions

* `lowerCoords S y`: the `i` with `y - Pi.single i 1 ∈ S`.
* `upperCoords S z`: the `i` with `z + Pi.single i 1 ∈ S`.
* `adjTriples S`: the triples `(s, i, j)` with `i ≠ j`, `s ∈ S` and
  `s + Pi.single i 1 - Pi.single j 1 ∈ S`.

## Main statements

* `card_mul_card_eq_card_add_add_sum`: `Fintype.card ι * #S` is `#(S + unitVectors ι)` plus the
  excess of the lower coordinates.
* `mul_sum_card_lowerCoords_le`: the points with at least `t` lower coordinates carry `L` lower
  coordinates in total, with `(t - 1) * L ≤ #S.offDiag`.
* `mul_card_filter_le_card_offDiag`: the number `b` of points with at least `t` upper coordinates
  satisfies `t * (t - 1) * b ≤ #S.offDiag`.
* `sum_card_offDiag_upperCoords_add_le`: for every `B : Finset (ι → ℤ)`,
  `∑ z ∈ B, #(upperCoords S z).offDiag + #S + #B.offDiag ≤ Fintype.card ι * (#S + #B.offDiag)`.
-/

public section

open Finset
open scoped Pointwise

namespace IndepNumSparserRandomCayleyGraphs

section offDiag

variable {α : Type*} (s : Finset α)

/-- `#s.offDiag ≤ #s ^ 2`. -/
lemma card_offDiag_le_sq : #s.offDiag ≤ #s ^ 2 := by
  grind [offDiag_card]

/-- `2 * (#s - 1) ≤ #s.offDiag`. -/
lemma two_mul_card_sub_one_le_card_offDiag : 2 * (#s - 1) ≤ #s.offDiag := by
  rw [offDiag_card, ← Nat.mul_sub_one]
  rcases Nat.lt_or_ge #s 2 with h | h
  · grind
  · gcongr

/-- `#s ≤ 1 + #s.offDiag`. -/
private lemma card_le_one_add_card_offDiag : #s ≤ 1 + #s.offDiag := by
  grind [two_mul_card_sub_one_le_card_offDiag s]

/-- `#s.offDiag + #s ≤ Fintype.card α * #s`. -/
private lemma card_offDiag_add_card_le_card_mul [Fintype α] :
    #s.offDiag + #s ≤ Fintype.card α * #s := by
  rw [offDiag_card, Nat.sub_add_cancel (Nat.le_mul_self _)]
  gcongr
  exact card_le_univ s

end offDiag

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The coordinates `i` with `y - Pi.single i 1 ∈ S`. -/
def lowerCoords (S : Finset (ι → ℤ)) (y : ι → ℤ) : Finset ι :=
  {i | y - Pi.single i 1 ∈ S}

/-- The coordinates `i` with `z + Pi.single i 1 ∈ S`. -/
def upperCoords (S : Finset (ι → ℤ)) (z : ι → ℤ) : Finset ι :=
  {i | z + Pi.single i 1 ∈ S}

/-- The triples `(s, i, j)` with `i ≠ j`, `s ∈ S` and `s + Pi.single i 1 - Pi.single j 1 ∈ S`. -/
def adjTriples (S : Finset (ι → ℤ)) : Finset ((ι → ℤ) × ι × ι) :=
  (S ×ˢ univ ×ˢ univ).filter fun (s, i, j) ↦ i ≠ j ∧ s + Pi.single i 1 - Pi.single j 1 ∈ S

variable {S : Finset (ι → ℤ)}

/-- `i` is a lower coordinate of `y` if and only if `y - Pi.single i 1 ∈ S`. -/
@[simp]
lemma mem_lowerCoords {y : ι → ℤ} {i : ι} : i ∈ lowerCoords S y ↔ y - Pi.single i 1 ∈ S := by
  simp [lowerCoords]

/-- `i` is an upper coordinate of `z` if and only if `z + Pi.single i 1 ∈ S`. -/
@[simp]
lemma mem_upperCoords {z : ι → ℤ} {i : ι} : i ∈ upperCoords S z ↔ z + Pi.single i 1 ∈ S := by
  simp [upperCoords]

/-- `(s, i, j)` is an adjacent triple if and only if `s ∈ S`, `i ≠ j` and
`s + Pi.single i 1 - Pi.single j 1 ∈ S`. -/
lemma mem_adjTriples {s : ι → ℤ} {i j : ι} :
    (s, i, j) ∈ adjTriples S ↔ s ∈ S ∧ i ≠ j ∧ s + Pi.single i 1 - Pi.single j 1 ∈ S := by
  simp [adjTriples]

/-- Every point of `S + unitVectors ι` has a lower coordinate. -/
private lemma one_le_card_lowerCoords {y : ι → ℤ} (hy : y ∈ S + unitVectors ι) :
    1 ≤ #(lowerCoords S y) := by
  obtain ⟨s, hs, v, hv, rfl⟩ := mem_add.1 hy
  obtain ⟨i, rfl⟩ := mem_unitVectors.1 hv
  exact card_pos.2 ⟨i, by simpa⟩

variable (S)

/-- For each `i`, exactly `#S` points `y ∈ S + unitVectors ι` have `y - Pi.single i 1 ∈ S`. -/
private lemma card_filter_sub_single_mem (i : ι) :
    #{y ∈ S + unitVectors ι | y - Pi.single i 1 ∈ S} = #S := by
  refine card_nbij' (· - Pi.single i 1) (· + Pi.single i 1) ?_ ?_ ?_ ?_
  · intro y hy
    simp_all
  · intro s hs
    simp [add_mem_add hs (single_mem_unitVectors i), mem_coe.1 hs]
  · intro y _
    simp
  · intro s _
    simp

/-- The points of `S + unitVectors ι` have `Fintype.card ι * #S` lower coordinates in total. -/
private lemma sum_card_lowerCoords :
    ∑ y ∈ S + unitVectors ι, #(lowerCoords S y) = Fintype.card ι * #S := by
  simp_rw [lowerCoords, card_filter]
  rw [sum_comm]
  simp_rw [← card_filter, card_filter_sub_single_mem, sum_const, card_univ, smul_eq_mul]

/-- `Fintype.card ι * #S` is `#(S + unitVectors ι)` plus the excess
`∑ y ∈ S + unitVectors ι, (#(lowerCoords S y) - 1)`. -/
lemma card_mul_card_eq_card_add_add_sum :
    Fintype.card ι * #S =
      #(S + unitVectors ι) + ∑ y ∈ S + unitVectors ι, (#(lowerCoords S y) - 1) := by
  rw [← sum_card_lowerCoords, card_eq_sum_ones, ← sum_add_distrib]
  congr! 1 with y hy
  grind [one_le_card_lowerCoords hy]

/-- An adjacent triple `(s, i, j)` is determined by the pair of distinct points `s` and
`s + Pi.single i 1 - Pi.single j 1` of `S`, so there are at most `#S.offDiag` adjacent triples. -/
private lemma card_adjTriples_le : #(adjTriples S) ≤ #S.offDiag := by
  refine card_le_card_of_injOn (fun (s, i, j) ↦ (s, s + Pi.single i 1 - Pi.single j 1)) ?_ ?_
  · rintro ⟨s, i, j⟩ h
    obtain ⟨hs, hij, hs'⟩ := mem_adjTriples.1 h
    simp only [mem_coe, mem_offDiag]
    refine ⟨hs, hs', ?_⟩
    intro h
    simpa [hij] using congrFun h i
  · rintro ⟨s, i, j⟩ h ⟨s', k, l⟩ - heq
    obtain ⟨-, hij, -⟩ := mem_adjTriples.1 h
    obtain ⟨rfl, heq⟩ := Prod.mk.inj heq
    rw [add_sub_assoc, add_sub_assoc] at heq
    obtain ⟨rfl, rfl⟩ := (single_sub_single_eq_iff hij _ _).1 (add_left_cancel heq)
    rfl

/-- Pairs of distinct lower coordinates of the points `y` with `P y` correspond to the adjacent
triples `(s, i, j)` with `P (s + Pi.single i 1)`. -/
lemma sum_card_offDiag_lowerCoords_filter (P : (ι → ℤ) → Prop) [DecidablePred P] :
    ∑ y ∈ S + unitVectors ι with P y, #(lowerCoords S y).offDiag =
      #((adjTriples S).filter fun (s, i, _) ↦ P (s + Pi.single i 1)) := by
  rw [← card_sigma]
  refine card_nbij' (fun ⟨y, i, j⟩ ↦ (y - Pi.single i 1, i, j))
    (fun (s, i, j) ↦ ⟨s + Pi.single i 1, i, j⟩) ?_ ?_ ?_ ?_
  · rintro ⟨y, i, j⟩ h
    simp only [coe_sigma, Set.mem_sigma_iff, coe_filter, mem_coe, coe_offDiag,
      Set.mem_offDiag, mem_lowerCoords] at h
    obtain ⟨⟨-, hP⟩, hi, hj, hij⟩ := h
    simp [mem_adjTriples, hi, hj, hij, hP]
  · rintro ⟨s, i, j⟩ h
    simp only [coe_filter, Set.mem_ofPred_eq, mem_adjTriples] at h
    obtain ⟨⟨hs, hij, hs'⟩, hP⟩ := h
    simp [add_mem_add hs (single_mem_unitVectors i), hs, hs', hij, hP]
  · rintro ⟨y, i, j⟩ _
    simp
  · rintro ⟨s, i, j⟩ _
    simp

/-- Pairs of distinct upper coordinates of the points `z` with `P z` correspond to the adjacent
triples `(s, i, j)` with `P (s - Pi.single j 1)`. -/
lemma sum_card_offDiag_upperCoords_filter (P : (ι → ℤ) → Prop) [DecidablePred P] :
    ∑ z ∈ S - unitVectors ι with P z, #(upperCoords S z).offDiag =
      #((adjTriples S).filter fun (s, _, j) ↦ P (s - Pi.single j 1)) := by
  rw [← card_sigma]
  refine card_nbij' (fun ⟨z, i, j⟩ ↦ (z + Pi.single j 1, i, j))
    (fun (s, i, j) ↦ ⟨s - Pi.single j 1, i, j⟩) ?_ ?_ ?_ ?_
  · rintro ⟨z, i, j⟩ h
    simp only [coe_sigma, Set.mem_sigma_iff, coe_filter, mem_coe, coe_offDiag,
      Set.mem_offDiag, mem_upperCoords] at h
    obtain ⟨⟨-, hP⟩, hi, hj, hij⟩ := h
    simp [mem_adjTriples, add_right_comm _ (Pi.single j 1) (Pi.single i 1), hi, hj, hij, hP]
  · rintro ⟨s, i, j⟩ h
    simp only [coe_filter, Set.mem_ofPred_eq, mem_adjTriples] at h
    obtain ⟨⟨hs, hij, hs'⟩, hP⟩ := h
    simp [sub_mem_sub hs (single_mem_unitVectors j), sub_add_eq_add_sub, hs, hs', hij, hP]
  · rintro ⟨z, i, j⟩ _
    simp
  · rintro ⟨s, i, j⟩ _
    simp

/-- The points of `S + unitVectors ι` have at most `#S.offDiag` pairs of distinct lower coordinates
in total. -/
private lemma sum_card_offDiag_lowerCoords_le :
    ∑ y ∈ S + unitVectors ι, #(lowerCoords S y).offDiag ≤ #S.offDiag := by
  simpa using (sum_card_offDiag_lowerCoords_filter S fun _ ↦ True).trans_le
    ((card_filter_le _ _).trans (card_adjTriples_le S))

/-- The points of `S - unitVectors ι` have at most `#S.offDiag` pairs of distinct upper coordinates
in total. -/
private lemma sum_card_offDiag_upperCoords_le :
    ∑ z ∈ S - unitVectors ι, #(upperCoords S z).offDiag ≤ #S.offDiag := by
  simpa using (sum_card_offDiag_upperCoords_filter S fun _ ↦ True).trans_le
    ((card_filter_le _ _).trans (card_adjTriples_le S))

/-- The points with at least `t` lower coordinates carry `L` lower coordinates in total, with
`(t - 1) * L ≤ #S.offDiag`. -/
lemma mul_sum_card_lowerCoords_le (t : ℕ) :
    (t - 1) * ∑ y ∈ S + unitVectors ι with t ≤ #(lowerCoords S y), #(lowerCoords S y) ≤
      #S.offDiag := by
  grw [← sum_card_offDiag_lowerCoords_le,
    ← sum_le_sum_of_subset (filter_subset (fun y ↦ t ≤ #(lowerCoords S y)) _)]
  rw [mul_sum]
  gcongr with y hy
  obtain ⟨-, hy⟩ := mem_filter.1 hy
  rw [offDiag_card, ← Nat.mul_sub_one, mul_comm]
  gcongr

/-- The number `b` of points with at least `t` upper coordinates satisfies
`t * (t - 1) * b ≤ #S.offDiag`. -/
lemma mul_card_filter_le_card_offDiag (t : ℕ) :
    t * (t - 1) * #{z ∈ S - unitVectors ι | t ≤ #(upperCoords S z)} ≤ #S.offDiag := by
  grw [← sum_card_offDiag_upperCoords_le,
    ← sum_le_sum_of_subset (filter_subset (fun z ↦ t ≤ #(upperCoords S z)) _)]
  rw [mul_comm, ← smul_eq_mul]
  apply card_nsmul_le_sum
  intro z hz
  obtain ⟨-, hz⟩ := mem_filter.1 hz
  rw [offDiag_card, ← Nat.mul_sub_one]
  gcongr

/-- The upper coordinates of `z` correspond to the points `s ∈ S` with `s - z ∈ unitVectors ι`. -/
private lemma card_upperCoords_eq (z : ι → ℤ) :
    #(upperCoords S z) = #{s ∈ S | s - z ∈ unitVectors ι} := by
  refine card_bij (fun i _ ↦ z + Pi.single i 1) ?_ ?_ ?_
  · intro i hi
    simp_all [mem_unitVectors]
  · intro i _ j _ h
    exact Pi.single_left_injective one_ne_zero (add_left_cancel h)
  · intro s hs
    obtain ⟨hs, hsz⟩ := mem_filter.1 hs
    obtain ⟨i, hi⟩ := mem_unitVectors.1 hsz
    exact ⟨i, by simp [hi, hs], eq_sub_iff_add_eq'.1 hi⟩

/-- Two distinct points `z` and `z'` lie below at most one common point. -/
private lemma eq_of_sub_mem_unitVectors {s s' z z' : ι → ℤ} (hzz' : z ≠ z')
    (hs : s - z ∈ unitVectors ι) (hs' : s - z' ∈ unitVectors ι)
    (ht : s' - z ∈ unitVectors ι) (ht' : s' - z' ∈ unitVectors ι) : s = s' := by
  obtain ⟨a, ha⟩ := mem_unitVectors.1 hs
  obtain ⟨b, hb⟩ := mem_unitVectors.1 hs'
  obtain ⟨c, hc⟩ := mem_unitVectors.1 ht
  obtain ⟨d, hd⟩ := mem_unitVectors.1 ht'
  have hba : b ≠ a := by
    rintro rfl
    exact hzz' (by grind)
  obtain ⟨-, rfl⟩ := (single_sub_single_eq_iff hba d c).1
    (by grind : (Pi.single b 1 - Pi.single a 1 : ι → ℤ) = Pi.single d 1 - Pi.single c 1)
  grind

/-- Pairs of distinct points of `B` below a common point of `S` determine that point, so these pairs
number at most `#B.offDiag`. -/
private lemma sum_card_offDiag_filter_sub_mem_unitVectors_le (B : Finset (ι → ℤ)) :
    ∑ s ∈ S, #({z ∈ B | s - z ∈ unitVectors ι} : Finset _).offDiag ≤ #B.offDiag := by
  rw [← card_sigma]
  refine card_le_card_of_injOn Sigma.snd ?_ ?_
  · rintro ⟨s, z, z'⟩ h
    simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_offDiag, mem_filter] at h
    obtain ⟨-, ⟨hz, -⟩, ⟨hz', -⟩, hzz'⟩ := h
    simp [hz, hz', hzz']
  · rintro ⟨s, z, z'⟩ h ⟨s', w, w'⟩ h' heq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_offDiag, mem_filter] at h h'
    obtain ⟨-, ⟨-, hs⟩, ⟨-, hs'⟩, hzz'⟩ := h
    obtain ⟨-, ⟨-, ht⟩, ⟨-, ht'⟩, -⟩ := h'
    rw [eq_of_sub_mem_unitVectors hzz' hs hs' ht ht']

/-- Two distinct points lie below at most one common point of `S`, so the sets of points of `S`
above the points of `B` overlap in at most `#B.offDiag` points. -/
private lemma sum_card_upperCoords_le (B : Finset (ι → ℤ)) :
    ∑ z ∈ B, #(upperCoords S z) ≤ #S + #B.offDiag := by
  simp_rw [card_upperCoords_eq, card_filter]
  rw [sum_comm]
  simp_rw [← card_filter]
  grw [← sum_card_offDiag_filter_sub_mem_unitVectors_le S B, card_eq_sum_ones S,
    ← sum_add_distrib]
  gcongr with s
  exact card_le_one_add_card_offDiag _

/-- The pairs of distinct upper coordinates of the points of `B` satisfy
`∑ z ∈ B, #(upperCoords S z).offDiag + #S + #B.offDiag ≤ Fintype.card ι * (#S + #B.offDiag)`. -/
lemma sum_card_offDiag_upperCoords_add_le [Nonempty ι] (B : Finset (ι → ℤ)) :
    ∑ z ∈ B, #(upperCoords S z).offDiag + #S + #B.offDiag ≤
      Fintype.card ι * (#S + #B.offDiag) := by
  have h : ∑ z ∈ B, (#(upperCoords S z).offDiag + #(upperCoords S z)) ≤
      Fintype.card ι * ∑ z ∈ B, #(upperCoords S z) := by
    rw [mul_sum]
    gcongr with z
    exact card_offDiag_add_card_le_card_mul _
  rw [sum_add_distrib] at h
  nlinarith [sum_card_upperCoords_le S B, Fintype.card_pos (α := ι)]

end IndepNumSparserRandomCayleyGraphs
