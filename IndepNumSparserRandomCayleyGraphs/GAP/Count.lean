/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ChangFreimanRuzsa.GAP.Basic
import ChangFreimanRuzsa.GAP.Relations
import Mathlib.Algebra.BigOperators.Fin

/-!
# The number of proper progressions

In a finite abelian group `G`, the point sets of the proper progressions of dimension at most `d`
with at most `s` points number at most `Fintype.card G ^ (d + 1) * (s + 1) ^ d`: such a progression
is determined by its origin, at most `d` steps and their bounds, and each bound is less than `s`
because the progression is proper.

## Main definitions

* `properGAPPointSets G d s`: the point sets of the proper progressions in `G` of dimension at most
  `d` with at most `s` points.

## Main statements

* `ChangFreimanRuzsa.GAP.Proper.of_nsmul`: a progression `P` is proper if `t • P` is, for `t ≥ 1`.
* `card_properGAPPointSets_le`: the count of the point sets.
-/

public section

open Finset ChangFreimanRuzsa

namespace ChangFreimanRuzsa.GAP

/-- A progression `P` is proper if `t • P` is proper for some `t ≥ 1`. -/
lemma Proper.of_nsmul {G : Type*} [AddCommGroup G] {P : GAP G} {t : ℕ} (ht : 1 ≤ t)
    (h : (t • P).Proper) : P.Proper :=
  (ext (one_nsmul _) (one_nsmul _) : 1 • P = P) ▸ h.of_nsmul_of_le ht

variable {G : Type*} [AddCommMonoid G]

/-- In a proper progression `P`, the length `P.bound v + 1` of each step is at most the number of
points. -/
private lemma Proper.bound_add_one_le_card [DecidableEq G] {P : GAP G} (h : P.Proper) (v : G) :
    P.bound v + 1 ≤ #P.toFinset := by
  by_cases hv : v ∈ P.bound.support
  · rw [card_eq_size h]
    exact single_le_prod (fun _ _ ↦ Nat.le_add_left 1 _) hv
  · simpa [Finsupp.notMem_support_iff.1 hv] using P.nonempty.card_pos

/-- A progression of dimension at most `d` is given by `d` numbered steps `v i` with coefficient
bounds `b i ≤ P.bound (v i)`, padding with steps of length `1`. -/
private lemma exists_ofSteps_eq (P : GAP G) {d : ℕ} (hd : P.dim ≤ d) :
    ∃ (v : Fin d → G) (b : Fin d → ℕ), (∀ i, b i ≤ P.bound (v i)) ∧
      ofSteps P.origin v (fun i ↦ b i + 1) = P := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
  refine ⟨Fin.append P.step 0, Fin.append (fun i ↦ P.bound (P.step i)) 0, ?_, ext rfl ?_⟩
  · intro i
    induction i using Fin.addCases <;> simp
  · conv_rhs => rw [← P.bound_ofSteps_step_length P.origin]
    simp [ofSteps, Fin.sum_univ_add, length]

end ChangFreimanRuzsa.GAP

namespace IndepNumSparserRandomCayleyGraphs

variable (G : Type*) [Fintype G] [DecidableEq G] [AddCommMonoid G]

open Classical in
/-- The point sets of the proper progressions in `G` of dimension at most `d` with at most `s`
points. -/
noncomputable def properGAPPointSets (d s : ℕ) : Finset (Finset G) :=
  {P | ∃ Q : GAP G, Q.Proper ∧ Q.dim ≤ d ∧ #Q.toFinset ≤ s ∧ Q.toFinset = P}

variable {G}

/-- A set lies in `properGAPPointSets G d s` if and only if it is the point set of a proper
progression of dimension at most `d` with at most `s` points. -/
lemma mem_properGAPPointSets {d s : ℕ} {P : Finset G} :
    P ∈ properGAPPointSets G d s ↔
      ∃ Q : GAP G, Q.Proper ∧ Q.dim ≤ d ∧ #Q.toFinset ≤ s ∧ Q.toFinset = P := by
  classical
  simp [properGAPPointSets]

/-- The point set of the progression with origin `a`, numbered steps `v i` and lengths `b i + 1`. -/
private noncomputable def gapPointSetOfData (d s : ℕ) :
    G × (Fin d → G) × (Fin d → Fin (s + 1)) → Finset G :=
  fun (a, v, b) ↦ (GAP.ofSteps a v fun i ↦ b i + 1).toFinset

/-- Every point set of a proper progression of dimension at most `d` with at most `s` points is
`gapPointSetOfData d s x` for some data `x`. -/
private lemma properGAPPointSets_subset_image (d s : ℕ) :
    properGAPPointSets G d s ⊆ univ.image (gapPointSetOfData d s) := by
  intro P hP
  obtain ⟨Q, hQ, hd, hs, rfl⟩ := mem_properGAPPointSets.1 hP
  obtain ⟨v, b, hb, hQb⟩ := Q.exists_ofSteps_eq hd
  exact mem_image.2 ⟨⟨Q.origin, v, fun i ↦ ⟨b i, by grind [hQ.bound_add_one_le_card (v i)]⟩⟩,
    mem_univ _, congrArg GAP.toFinset hQb⟩

variable (G) in
/-- At most `Fintype.card G ^ (d + 1) * (s + 1) ^ d` sets are the points of a proper progression in
`G` of dimension at most `d` with at most `s` points. -/
lemma card_properGAPPointSets_le (d s : ℕ) :
    #(properGAPPointSets G d s) ≤ Fintype.card G ^ (d + 1) * (s + 1) ^ d := by
  grw [properGAPPointSets_subset_image, card_image_le]
  simp only [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin, prod_const, card_univ]
  grind

end IndepNumSparserRandomCayleyGraphs
