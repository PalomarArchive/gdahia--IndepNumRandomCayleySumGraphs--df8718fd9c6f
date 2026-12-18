/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs

/-!
# Unit vectors of the integer grid

The unit vectors `Pi.single i 1` of `ι → ℤ`, and the `ℓ¹` norm `∑ i, |c i|` of integer vectors.

## Main definitions

* `unitVectors ι`: the unit vectors of `ι → ℤ`.

## Main statements

* `single_sub_single_eq_iff`: a difference `Pi.single i 1 - Pi.single j 1` of distinct unit vectors
  determines `i` and `j`.
* `sum_abs_add_le`, `sum_abs_sub_le`: the triangle inequality for the `ℓ¹` norm.
-/

public section

open Finset

namespace IndepNumRandomCayleySumGraphs

variable (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- The unit vectors `Pi.single i 1` of `ι → ℤ`. -/
def unitVectors : Finset (ι → ℤ) :=
  univ.image fun i ↦ Pi.single i 1

variable {ι}

/-- The unit vectors are the vectors `Pi.single i 1`. -/
lemma mem_unitVectors {v : ι → ℤ} : v ∈ unitVectors ι ↔ ∃ i, Pi.single i 1 = v := by
  simp [unitVectors]

/-- `Pi.single i 1` is a unit vector. -/
lemma single_mem_unitVectors (i : ι) : Pi.single i 1 ∈ unitVectors ι :=
  mem_unitVectors.2 ⟨i, rfl⟩

variable (ι) in
/-- There are at most `Fintype.card ι` unit vectors. -/
lemma card_unitVectors_le : #(unitVectors ι) ≤ Fintype.card ι := by
  grw [unitVectors, card_image_le, card_univ]

omit [Fintype ι] in
/-- If `i ≠ j`, then `Pi.single i 1 - Pi.single j 1 = Pi.single k 1 - Pi.single l 1` if and only if
`i = k` and `j = l`. -/
lemma single_sub_single_eq_iff {i j : ι} (hij : i ≠ j) (k l : ι) :
    (Pi.single i 1 - Pi.single j 1 : ι → ℤ) = Pi.single k 1 - Pi.single l 1 ↔ i = k ∧ j = l := by
  constructor
  · intro h
    grind [congrFun h i, congrFun h j, Pi.sub_apply]
  · rintro ⟨rfl, rfl⟩
    rfl

omit [DecidableEq ι] in
/-- The triangle inequality for the `ℓ¹` norm of a sum. -/
lemma sum_abs_add_le (f g : ι → ℤ) : ∑ i, |(f + g) i| ≤ ∑ i, |f i| + ∑ i, |g i| := by
  rw [← sum_add_distrib]
  gcongr with i
  exact abs_add_le _ _

omit [DecidableEq ι] in
/-- The triangle inequality for the `ℓ¹` norm of a difference. -/
lemma sum_abs_sub_le (f g : ι → ℤ) : ∑ i, |(f - g) i| ≤ ∑ i, |f i| + ∑ i, |g i| := by
  rw [← sum_add_distrib]
  gcongr with i
  exact abs_sub _ _

/-- The `ℓ¹` norm of a unit vector is `1`. -/
lemma sum_abs_single (i : ι) : ∑ j, |(Pi.single i 1 : ι → ℤ) j| = 1 := by
  simp [Pi.single_apply, apply_ite]

end IndepNumRandomCayleySumGraphs
