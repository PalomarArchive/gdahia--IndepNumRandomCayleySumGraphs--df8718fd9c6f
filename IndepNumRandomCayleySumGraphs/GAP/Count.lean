/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ChangFreimanRuzsa.GAP.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The number of proper progressions

In a finite abelian group `G`, the point sets of the proper progressions of dimension at most `d`
with at most `s` points number at most `Fintype.card G ^ (d + 1) * (s + 1) ^ d`: such a progression
is determined by its origin, `d` steps and their bounds, after padding it with steps of bound `0`,
and each bound is less than `s` because the progression is proper.

## Main definitions

* `properGAPPointSets G d s`: the point sets of the proper progressions in `G` of dimension at most
  `d` with at most `s` points.

## Main statements

* `GAP.proper_natCast_mono`: a `t`-proper progression is `s`-proper for `s ≤ t`.
* `card_properGAPPointSets_le`: the count of the point sets.
-/

public section

open Finset
open scoped Pointwise

namespace GAP

variable {G : Type*} [AddCommGroup G]

/-- A `t`-proper progression is `s`-proper for natural numbers `s ≤ t`. -/
lemma proper_natCast_mono {P : GAP G} {s t : ℕ} (hst : s ≤ t) (h : P.Proper t) : P.Proper s := by
  rw [proper_natCast_iff_relations] at h ⊢
  intro v hv hvB
  apply h v hv
  intro i
  grw [hvB i]
  gcongr

/-- In a `1`-proper progression `P`, the length `P.bound i + 1` of each step is at most the number
of points. -/
private lemma bound_add_one_le_card_of_proper [DecidableEq G] {P : GAP G} (h : P.Proper 1)
    (i : Fin P.dim) : P.bound i + 1 ≤ #P.toFinset := by
  rw [card_eq_size h, size]
  exact single_le_prod (fun _ _ ↦ Nat.le_add_left 1 _) (mem_univ i)

/-- The progression with origin `0` and `k` steps `0` of bound `0`. -/
private def zero (k : ℕ) : GAP G :=
  { dim := k, origin := 0, step := 0, bound := 0 }

/-- The only point of `zero k` is `0`. -/
private lemma toFinset_zero [DecidableEq G] (k : ℕ) : (zero k : GAP G).toFinset = {0} := by
  ext x
  rw [ConvexProgression.mem_toFinset, mem_toConvexProgression, mem_iff_exists_eval, mem_singleton]
  constructor
  · rintro ⟨w, -, rfl⟩
    simp [eval, zero]
  · rintro rfl
    exact ⟨0, le_rfl, by simp [eval, zero]⟩

end GAP

namespace IndepNumRandomCayleySumGraphs

variable (G : Type*) [Fintype G] [DecidableEq G] [AddCommGroup G]

open Classical in
/-- The point sets of the proper progressions in `G` of dimension at most `d` with at most `s`
points. -/
noncomputable def properGAPPointSets (d s : ℕ) : Finset (Finset G) :=
  {P | ∃ Q : GAP G, Q.Proper 1 ∧ Q.dim ≤ d ∧ #Q.toFinset ≤ s ∧ Q.toFinset = P}

variable {G}

/-- A set lies in `properGAPPointSets G d s` if and only if it is the point set of a proper
progression of dimension at most `d` with at most `s` points. -/
lemma mem_properGAPPointSets {d s : ℕ} {P : Finset G} :
    P ∈ properGAPPointSets G d s ↔
      ∃ Q : GAP G, Q.Proper 1 ∧ Q.dim ≤ d ∧ #Q.toFinset ≤ s ∧ Q.toFinset = P := by
  classical
  simp [properGAPPointSets]

/-- The point set of the progression with origin `a`, steps `v i` and bounds `b i`. -/
private noncomputable def gapPointSetOfData (d s : ℕ) :
    G × (Fin d → G) × (Fin d → Fin (s + 1)) → Finset G :=
  fun (a, v, b) ↦ ({ dim := d, origin := a, step := v, bound := fun i ↦ b i } : GAP G).toFinset

/-- Every point set of a proper progression of dimension at most `d` with at most `s` points is
`gapPointSetOfData d s x` for some data `x`. -/
private lemma properGAPPointSets_subset_image (d s : ℕ) :
    properGAPPointSets G d s ⊆ univ.image (gapPointSetOfData d s) := by
  intro P hP
  obtain ⟨Q, hQ, hd, hs, rfl⟩ := mem_properGAPPointSets.1 hP
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
  refine mem_image.2
    ⟨⟨Q.origin + 0, Fin.append Q.step 0, fun i ↦ ⟨Fin.append Q.bound 0 i, ?_⟩⟩, mem_univ _, ?_⟩
  · induction i using Fin.addCases with
    | left i => grind [Fin.append_left, GAP.bound_add_one_le_card_of_proper hQ i]
    | right i => simp
  · change (Q.append (GAP.zero k)).toFinset = Q.toFinset
    rw [GAP.toFinset_append, GAP.toFinset_zero, singleton_zero, add_zero]

variable (G) in
/-- At most `Fintype.card G ^ (d + 1) * (s + 1) ^ d` sets are the points of a proper progression in
`G` of dimension at most `d` with at most `s` points. -/
lemma card_properGAPPointSets_le (d s : ℕ) :
    #(properGAPPointSets G d s) ≤ Fintype.card G ^ (d + 1) * (s + 1) ^ d := by
  grw [properGAPPointSets_subset_image, card_image_le]
  simp only [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin, prod_const, card_univ]
  grind

end IndepNumRandomCayleySumGraphs
