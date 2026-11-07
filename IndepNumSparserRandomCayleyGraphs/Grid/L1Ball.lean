/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import IndepNumSparserRandomCayleyGraphs.Grid.Basic
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith  -- shake: keep

/-!
# Integer vectors of bounded `ℓ¹` norm

Every `c : ι → ℤ` with `∑ i, |c i| ≤ M` is a sum of `M` vectors among `0` and `± Pi.single i 1`,
so there are at most `(2 * Fintype.card ι + 1) ^ M` of them.

## Main definitions

* `l1Ball ι M`: the vectors `c : ι → ℤ` with `∑ i, |c i| ≤ M`.
* `signedUnitVectors ι`: `0` and the vectors `± Pi.single i 1`.

## Main statements

* `card_l1Ball_le`: `#(l1Ball ι M) ≤ (2 * Fintype.card ι + 1) ^ M`.
* `card_l1Ball_le_four_mul_pow`: Lemma B.7, `#(l1Ball ι M) ≤ (4 * Fintype.card ι) ^ M` for
  nonempty `ι`.
-/

@[expose] public section

open Finset
open scoped Pointwise

namespace IndepNumSparserRandomCayleyGraphs

variable (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- The integer vectors `c : ι → ℤ` with `∑ i, |c i| ≤ M`. -/
def l1Ball (M : ℕ) : Finset (ι → ℤ) :=
  {c ∈ Fintype.piFinset fun _ ↦ Icc (-M : ℤ) M | ∑ i, |c i| ≤ M}

/-- Zero and the unit vectors with either sign. -/
def signedUnitVectors : Finset (ι → ℤ) :=
  insert 0 (unitVectors ι ∪ -unitVectors ι)

variable {ι}

lemma mem_l1Ball {M : ℕ} {c : ι → ℤ} : c ∈ l1Ball ι M ↔ ∑ i, |c i| ≤ M := by
  simp only [l1Ball, mem_filter, Fintype.mem_piFinset, mem_Icc, and_iff_right_iff_imp]
  intro h i
  exact abs_le.1 ((single_le_sum (fun j _ ↦ abs_nonneg (c j)) (mem_univ i)).trans h)

lemma zero_mem_signedUnitVectors : 0 ∈ signedUnitVectors ι :=
  mem_insert_self _ _

lemma card_signedUnitVectors_le : #(signedUnitVectors ι) ≤ 2 * Fintype.card ι + 1 := by
  refine (card_insert_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans ?_) 1)
  rw [card_neg, two_mul]
  exact Nat.add_le_add card_image_le card_image_le

lemma sum_abs_sub_single_sign_add_one {c : ι → ℤ} {i : ι} (hi : c i ≠ 0) :
    ∑ j, |(c - Pi.single i (Int.sign (c i)) : ι → ℤ) j| + 1 = ∑ j, |c j| := by
  rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ _ (mem_univ i)]
  have : ∑ j ∈ univ.erase i, |(c - Pi.single i (Int.sign (c i)) : ι → ℤ) j| =
      ∑ j ∈ univ.erase i, |c j| := by
    apply sum_congr rfl
    intro j hj
    simp [ne_of_mem_erase hj]
  rw [this, Pi.sub_apply, Pi.single_eq_same]
  rcases lt_or_gt_of_ne hi with h | h
  · rw [Int.sign_eq_neg_one_of_neg h]
    grind
  · rw [Int.sign_eq_one_of_pos h]
    grind

lemma l1Ball_subset_nsmul (M : ℕ) : l1Ball ι M ⊆ M • signedUnitVectors ι := by
  induction M with
  | zero =>
    intro c hc
    rw [mem_l1Ball, Nat.cast_zero] at hc
    have : c = 0 := funext fun i ↦ abs_eq_zero.1 (le_antisymm ((single_le_sum
      (fun j _ ↦ abs_nonneg (c j)) (mem_univ i)).trans hc) (abs_nonneg _))
    rw [this, zero_nsmul]
    exact mem_zero.2 rfl
  | succ M ih =>
    intro c hc
    rw [succ_nsmul]
    by_cases h : c = 0
    · subst h
      simpa using add_mem_add (ih ((mem_l1Ball (c := 0)).2 (by simp))) zero_mem_signedUnitVectors
    obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    rw [Pi.zero_apply] at hi
    rw [← sub_add_cancel c (Pi.single i (Int.sign (c i)))]
    refine add_mem_add (ih (mem_l1Ball.2 ?_)) ?_
    · have := sum_abs_sub_single_sign_add_one hi
      rw [mem_l1Ball] at hc
      push_cast at hc
      linarith
    · rcases lt_or_gt_of_ne hi with h | h
      · rw [Int.sign_eq_neg_one_of_neg h, signedUnitVectors, mem_insert, mem_union, mem_neg,
          Pi.single_neg]
        exact Or.inr (Or.inr ⟨_, mem_unitVectors.2 ⟨i, rfl⟩, rfl⟩)
      · rw [Int.sign_eq_one_of_pos h, signedUnitVectors, mem_insert, mem_union]
        exact Or.inr (Or.inl (mem_unitVectors.2 ⟨i, rfl⟩))

lemma card_l1Ball_le (M : ℕ) : #(l1Ball ι M) ≤ (2 * Fintype.card ι + 1) ^ M :=
  (card_le_card (l1Ball_subset_nsmul M)).trans
    (card_nsmul_le.trans (Nat.pow_le_pow_left card_signedUnitVectors_le M))

/-- **Lemma B.7**, after Green and Morris. If `ι` is nonempty, at most `(4 * Fintype.card ι) ^ M`
vectors `c : ι → ℤ` satisfy `∑ i, |c i| ≤ M`. -/
lemma card_l1Ball_le_four_mul_pow [Nonempty ι] (M : ℕ) :
    #(l1Ball ι M) ≤ (4 * Fintype.card ι) ^ M :=
  (card_l1Ball_le M).trans (Nat.pow_le_pow_left (by grind [Fintype.card_pos (α := ι)]) M)

end IndepNumSparserRandomCayleyGraphs
