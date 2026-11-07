/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import SumOfSetsInSeveralDimensions.FreimanDimension
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Positivity.Finset

/-!
# Robust Freiman dimension

A finite set `X` has `ε`-robust Freiman dimension `d` if `d ≤ freimanDim X` and every `Y ⊆ X`
with `#Y ≥ (1 - ε) * #X` has Freiman dimension at least `d`. Every finite set `X` has a subset
`X'` with `#X' ≥ (1 - ε * freimanDim X) * #X` and `ε`-robust Freiman dimension
`freimanDim X'` (Proposition 8.3 of Campos, Dahia and Marciano): remove small subsets that lower
the Freiman dimension while there are any.

## Main definitions

* `HasRobustFreimanDim ε d X`: `X` has `ε`-robust Freiman dimension `d`.

## Main statements

* `exists_subset_hasRobustFreimanDim`: Proposition 8.3.
-/

@[expose] public section

open Finset SumOfSetsInSeveralDimensions

namespace IndepNumSparserRandomCayleyGraphs

variable {G : Type*} [DecidableEq G] [AddCommMonoid G]

/-- The set `X` has `ε`-robust Freiman dimension `d`: `d ≤ freimanDim X`, and every `Y ⊆ X` with
`#Y ≥ (1 - ε) * #X` has Freiman dimension at least `d`. -/
def HasRobustFreimanDim (ε : ℝ) (d : ℕ) (X : Finset G) : Prop :=
  d ≤ freimanDim X ∧ ∀ Y ⊆ X, (1 - ε) * #X ≤ #Y → d ≤ freimanDim Y

/-- **Proposition 8.3**. Every finite set `X` has a subset `X'` with
`#X' ≥ (1 - ε * freimanDim X) * #X` and `ε`-robust Freiman dimension `freimanDim X'`. -/
theorem exists_subset_hasRobustFreimanDim {ε : ℝ} (hε : 0 ≤ ε) (X : Finset G) :
    ∃ X' ⊆ X, (1 - ε * freimanDim X) * #X ≤ #X' ∧ HasRobustFreimanDim ε (freimanDim X') X' := by
  induction hn : freimanDim X using Nat.strong_induction_on generalizing X with
  | _ n ih =>
  by_cases hX : HasRobustFreimanDim ε (freimanDim X) X
  · exact ⟨X, subset_rfl, by nlinarith [mul_nonneg hε (Nat.cast_nonneg (α := ℝ) n),
      (Nat.cast_nonneg (α := ℝ) #X)], hX⟩
  obtain ⟨Y, hYX, hY, hYdim⟩ : ∃ Y ⊆ X, (1 - ε) * #X ≤ #Y ∧ freimanDim Y < n := by
    simpa [HasRobustFreimanDim, hn] using hX
  obtain ⟨X', hX'Y, hX', hX'dim⟩ := ih _ hYdim Y rfl
  refine ⟨X', hX'Y.trans hYX, ?_, hX'dim⟩
  have hYn : (freimanDim Y : ℝ) + 1 ≤ n := by exact_mod_cast hYdim
  have hYX' : (#Y : ℝ) ≤ #X := by exact_mod_cast card_le_card hYX
  rcases le_or_gt 0 (1 - ε * freimanDim Y) with h | h
  · have hm : 0 ≤ ε * ε * freimanDim Y * #X := by positivity
    have hn' : 0 ≤ ε * (n - (freimanDim Y + 1)) * #X := by
      have := sub_nonneg.2 hYn
      positivity
    nlinarith [mul_le_mul_of_nonneg_left hY h]
  · nlinarith [(Nat.cast_nonneg (α := ℝ) #X), (Nat.cast_nonneg (α := ℝ) #X'),
      mul_le_mul_of_nonneg_left hYn hε]

end IndepNumSparserRandomCayleyGraphs
