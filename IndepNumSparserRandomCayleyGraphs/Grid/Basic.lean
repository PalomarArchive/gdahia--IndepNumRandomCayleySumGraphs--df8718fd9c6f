/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs

/-!
# Unit vectors of the integer grid

The unit vectors `Pi.single i 1` of `ι → ℤ`, and the `ℓ¹` norm `∑ i, |c i|` of integer vectors.

## Main definitions

* `unitVectors ι`: the unit vectors of `ι → ℤ`.

## Main statements

* `single_sub_single_eq_iff`: a difference `e i - e j` of distinct unit vectors determines `i`
  and `j`.
* `sum_abs_add_le`, `sum_abs_sub_le`: the triangle inequality for the `ℓ¹` norm.
-/

@[expose] public section

open Finset

namespace IndepNumSparserRandomCayleyGraphs

variable (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- The unit vectors `Pi.single i 1` of `ι → ℤ`. -/
def unitVectors : Finset (ι → ℤ) :=
  univ.image fun i ↦ Pi.single i 1

variable {ι}

lemma mem_unitVectors {v : ι → ℤ} : v ∈ unitVectors ι ↔ ∃ i, Pi.single i 1 = v := by
  simp [unitVectors]

omit [Fintype ι] in
lemma single_sub_single_eq_iff {i j k l : ι} (hij : i ≠ j) :
    (Pi.single i 1 - Pi.single j 1 : ι → ℤ) = Pi.single k 1 - Pi.single l 1 ↔ i = k ∧ j = l := by
  refine ⟨?_, fun ⟨rfl, rfl⟩ ↦ rfl⟩
  intro h
  have hi := congrFun h i
  have hj := congrFun h j
  simp only [Pi.sub_apply, Pi.single_apply] at hi hj
  grind

omit [DecidableEq ι] in
lemma sum_abs_add_le (f g : ι → ℤ) : ∑ i, |(f + g) i| ≤ ∑ i, |f i| + ∑ i, |g i| := by
  rw [← sum_add_distrib]
  exact sum_le_sum fun i _ ↦ abs_add_le _ _

omit [DecidableEq ι] in
lemma sum_abs_sub_le (f g : ι → ℤ) : ∑ i, |(f - g) i| ≤ ∑ i, |f i| + ∑ i, |g i| := by
  rw [← sum_add_distrib]
  exact sum_le_sum fun i _ ↦ abs_sub _ _

lemma sum_abs_single (i : ι) : ∑ j, |(Pi.single i 1 : ι → ℤ) j| = 1 := by
  simp [Pi.single_apply, apply_ite]

end IndepNumSparserRandomCayleyGraphs
