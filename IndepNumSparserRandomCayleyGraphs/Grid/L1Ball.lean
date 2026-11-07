/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import IndepNumSparserRandomCayleyGraphs.Grid.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith  -- shake: keep

/-!
# Integer vectors of bounded `ℓ¹` norm

Every `c : ι → ℤ` with `∑ i, |c i| ≤ M` is a sum of `M` vectors among `0`, `Pi.single i 1` and
`-Pi.single i 1`, so there are at most `(2 * Fintype.card ι + 1) ^ M` of them.

## Main definitions

* `l1Ball ι M`: the vectors `c : ι → ℤ` with `∑ i, |c i| ≤ M`.
* `signedUnitVectors ι`: `0` and the vectors `Pi.single i 1` and `-Pi.single i 1`.

## Main statements

* `card_l1Ball_le`: `#(l1Ball ι M) ≤ (2 * Fintype.card ι + 1) ^ M`.
* `card_l1Ball_le_four_mul_pow`: Lemma B.7, `#(l1Ball ι M) ≤ (4 * Fintype.card ι) ^ M` for nonempty
  `ι`.
-/

public section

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

/-- A vector `c` lies in `l1Ball ι M` if and only if `∑ i, |c i| ≤ M`. -/
lemma mem_l1Ball {M : ℕ} {c : ι → ℤ} : c ∈ l1Ball ι M ↔ ∑ i, |c i| ≤ M := by
  simp only [l1Ball, mem_filter, Fintype.mem_piFinset, mem_Icc, and_iff_right_iff_imp]
  intro h i
  rw [← abs_le]
  grw [← h]
  exact single_le_sum (fun j _ ↦ abs_nonneg (c j)) (mem_univ i)

/-- `0` is a signed unit vector. -/
private lemma zero_mem_signedUnitVectors : 0 ∈ signedUnitVectors ι :=
  mem_insert_self _ _

/-- `Pi.single i (Int.sign a)` is a signed unit vector. -/
private lemma single_sign_mem_signedUnitVectors (i : ι) (a : ℤ) :
    Pi.single i a.sign ∈ signedUnitVectors ι := by
  rcases Int.sign_trichotomy a with h | h | h <;>
    simp [h, signedUnitVectors, mem_unitVectors, ← Pi.single_neg]

/-- There are at most `2 * Fintype.card ι + 1` signed unit vectors. -/
private lemma card_signedUnitVectors_le : #(signedUnitVectors ι) ≤ 2 * Fintype.card ι + 1 := by
  rw [signedUnitVectors]
  grw [card_insert_le, card_union_le, card_neg, unitVectors, card_image_le, card_univ]
  grind

/-- If `c i ≠ 0`, then subtracting `Pi.single i (Int.sign (c i))` from `c` lowers its `ℓ¹` norm by
`1`. -/
private lemma sum_abs_sub_single_sign_add_one {c : ι → ℤ} {i : ι} (hi : c i ≠ 0) :
    ∑ j, |(c - Pi.single i (c i).sign : ι → ℤ) j| + 1 = ∑ j, |c j| := by
  rw [← sum_abs_single i, ← sum_add_distrib]
  congr with j
  grind [Pi.sub_apply, Int.sign_eq_neg_one_of_neg, Int.sign_eq_one_of_pos]

/-- Every vector of `ℓ¹` norm at most `M` is a sum of `M` signed unit vectors. -/
private lemma l1Ball_subset_nsmul (M : ℕ) : l1Ball ι M ⊆ M • signedUnitVectors ι := by
  induction M with
  | zero =>
    intro c hc
    simp only [zero_nsmul, mem_zero]
    ext i
    simp_all [l1Ball]
  | succ M ih =>
    intro c hc
    rw [succ_nsmul]
    rcases eq_or_ne c 0 with rfl | h
    · simpa using add_mem_add (ih (by simp [mem_l1Ball])) zero_mem_signedUnitVectors
    obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    rw [← sub_add_cancel c (Pi.single i (c i).sign)]
    refine add_mem_add (ih ?_) (single_sign_mem_signedUnitVectors i _)
    rw [mem_l1Ball] at hc ⊢
    push_cast at hc
    linarith [sum_abs_sub_single_sign_add_one hi]

/-- At most `(2 * Fintype.card ι + 1) ^ M` vectors `c : ι → ℤ` satisfy `∑ i, |c i| ≤ M`. -/
lemma card_l1Ball_le (M : ℕ) : #(l1Ball ι M) ≤ (2 * Fintype.card ι + 1) ^ M := by
  grw [l1Ball_subset_nsmul M, card_nsmul_le, card_signedUnitVectors_le]

/-- **Lemma B.7**, after Green and Morris. If `ι` is nonempty, at most `(4 * Fintype.card ι) ^ M`
vectors `c : ι → ℤ` satisfy `∑ i, |c i| ≤ M`. -/
lemma card_l1Ball_le_four_mul_pow [Nonempty ι] (M : ℕ) :
    #(l1Ball ι M) ≤ (4 * Fintype.card ι) ^ M := by
  grw [card_l1Ball_le M]
  gcongr
  grind [Fintype.card_pos (α := ι)]

end IndepNumSparserRandomCayleyGraphs
