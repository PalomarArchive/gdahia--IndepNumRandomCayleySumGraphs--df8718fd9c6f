/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import IndepNumRandomCayleySumGraphs.Grid.Basic
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-!
# Dissociated sets

A finite set `D` of an abelian group is `M`-dissociated if no nontrivial integer combination of its
elements with total absolute coefficient at most `M` vanishes (Definition B.1). Integer combinations
of `D` are the images of vectors `c : D → ℤ` under `Fintype.linearCombination ℤ ((↑) : D → G)`.

The graph `translateGraph X D` on a finite set `X` joins `a` and `b` when `a + D` and `b + D` meet.
Along a walk of length `ℓ` the endpoints differ by an integer combination of `D` with total absolute
coefficient at most `2 * ℓ` (Observation B.3). If the points `a ∈ P` are `y` plus combinations `φ a`
of `D` with small coefficients, then `φ` is injective on `P`, and
`c ↦ y + Fintype.linearCombination ℤ (↑) c` maps `P.image φ + unitVectors D` into `P + D`
injectively (Observation B.5).

## Main definitions

* `IsMDissociated M D`: Definition B.1.
* `translateGraph X D`: the graph on `X` joining `a` and `b` when `a + D` and `b + D` meet.

## Main statements

* `IsMDissociated.eq_zero`: vanishing combinations with total absolute coefficient at most `M` are
  trivial.
* `exists_sum_abs_le_of_walk`: Observation B.3.
* `card_image_add_unitVectors_le`: Observation B.5.
-/

public section

open Finset
open scoped Pointwise

namespace IndepNumRandomCayleySumGraphs

/-- The vectors of `P.image φ + unitVectors ι` are the `φ a + Pi.single i 1` with `a ∈ P`. -/
private lemma mem_image_add_unitVectors {α ι : Type*} [Fintype ι] [DecidableEq ι] {P : Finset α}
    {φ : α → ι → ℤ} {c : ι → ℤ} :
    c ∈ P.image φ + unitVectors ι ↔ ∃ a ∈ P, ∃ i, φ a + Pi.single i 1 = c := by
  simp [mem_add, mem_unitVectors]

variable {G : Type*} [AddCommGroup G]

/-- **Definition B.1**. A finite set `D` is `M`-dissociated if every integer combination of its
elements with total absolute coefficient at most `M` that vanishes is trivial. -/
def IsMDissociated (M : ℕ) (D : Finset G) : Prop :=
  ∀ c : G → ℤ, ∑ x ∈ D, |c x| ≤ M → ∑ x ∈ D, c x • x = 0 → ∀ x ∈ D, c x = 0

/-- The graph on `X` in which distinct `a` and `b` are adjacent when `a + D` and `b + D` meet. -/
def translateGraph (X D : Finset G) : SimpleGraph X where
  Adj a b := a ≠ b ∧ ∃ x ∈ D, ∃ y ∈ D, (a : G) + x = b + y
  symm := ⟨fun _ _ ⟨h, x, hx, y, hy, e⟩ ↦ ⟨h.symm, y, hy, x, hx, e.symm⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩

/-- A finite set `D` is `M`-dissociated iff every integer combination of its elements with total
absolute coefficient at most `M` that vanishes is trivial. -/
lemma isMDissociated_iff {M : ℕ} {D : Finset G} : IsMDissociated M D ↔
    ∀ c : G → ℤ, ∑ x ∈ D, |c x| ≤ M → ∑ x ∈ D, c x • x = 0 → ∀ x ∈ D, c x = 0 :=
  Iff.rfl

/-- Distinct `a` and `b` are adjacent in `translateGraph X D` iff `a + D` and `b + D` meet. -/
lemma translateGraph_adj {X D : Finset G} {a b : X} :
    (translateGraph X D).Adj a b ↔ a ≠ b ∧ ∃ x ∈ D, ∃ y ∈ D, (a : G) + x = b + y :=
  Iff.rfl

variable {M : ℕ} {D : Finset G}

/-- The empty set is `M`-dissociated. -/
lemma isMDissociated_empty : IsMDissociated M (∅ : Finset G) := by
  simp [IsMDissociated]

/-- A vector `c : D → ℤ` with `∑ x, |c x| ≤ M` whose integer combination of an `M`-dissociated set
`D` vanishes is zero. -/
lemma IsMDissociated.eq_zero (hD : IsMDissociated M D) {c : D → ℤ} (hc : ∑ x, |c x| ≤ M)
    (h : Fintype.linearCombination ℤ ((↑) : D → G) c = 0) : c = 0 := by
  classical
  rw [Fintype.linearCombination_apply] at h
  funext x
  simpa using hD (fun g ↦ if hg : g ∈ D then c ⟨g, hg⟩ else 0)
    (by simpa [← sum_coe_sort D] using hc) (by simpa [← sum_coe_sort D] using h) x x.prop

/-- **Observation B.3**. The endpoints of a walk of length `ℓ` in `translateGraph X D` differ by an
integer combination of `D` with total absolute coefficient at most `2 * ℓ`. -/
lemma exists_sum_abs_le_of_walk {X : Finset G} {u v : X} (p : (translateGraph X D).Walk u v) :
    ∃ c : D → ℤ, ∑ x, |c x| ≤ 2 * p.length ∧
      (v : G) = u + Fintype.linearCombination ℤ ((↑) : D → G) c := by
  classical
  induction p with
  | nil => exact ⟨0, by simp, by simp⟩
  | cons h p ih =>
    rw [SimpleGraph.Walk.length_cons]
    obtain ⟨c, hc, hv⟩ := ih
    obtain ⟨-, x, hx, y, hy, e⟩ := h
    refine ⟨c + Pi.single ⟨x, hx⟩ 1 - Pi.single ⟨y, hy⟩ 1, ?_, ?_⟩
    · grw [sum_abs_sub_le, sum_abs_add_le, sum_abs_single, sum_abs_single, hc]
      grind
    · rw [hv, map_sub, map_add, Fintype.linearCombination_apply_single,
        Fintype.linearCombination_apply_single, one_smul, one_smul]
      linear_combination (norm := abel) -e

variable {P : Finset G} {y : G} {φ : G → D → ℤ}

/-- If each `a ∈ P` equals `y` plus the combination `φ a` of `D`, then `φ` is injective on `P`. -/
lemma injOn_of_eq_add (hφ : ∀ a ∈ P, a = y + Fintype.linearCombination ℤ ((↑) : D → G) (φ a)) :
    Set.InjOn φ P := by
  intro a ha b hb h
  rw [hφ a ha, hφ b hb, h]

variable [DecidableEq G]

/-- **Observation B.5**. If every `a ∈ P` is `y` plus an integer combination `φ a` of an
`M`-dissociated set `D` with total absolute coefficient at most `L`, and `2 * L + 2 ≤ M`, then
`c ↦ y + Fintype.linearCombination ℤ (↑) c` maps `P.image φ + unitVectors D` into `P + D`
injectively. -/
lemma card_image_add_unitVectors_le (hD : IsMDissociated M D) {L : ℕ} (hLM : 2 * L + 2 ≤ M)
    (hφL : ∀ a ∈ P, ∑ x, |φ a x| ≤ L)
    (hφ : ∀ a ∈ P, a = y + Fintype.linearCombination ℤ ((↑) : D → G) (φ a)) :
    #(P.image φ + unitVectors D) ≤ #(P + D) := by
  refine card_le_card_of_injOn (fun c ↦ y + Fintype.linearCombination ℤ ((↑) : D → G) c) ?_ ?_
  · intro c hc
    obtain ⟨a, ha, i, rfl⟩ := mem_image_add_unitVectors.1 hc
    dsimp only
    rw [mem_coe, map_add, Fintype.linearCombination_apply_single, one_smul, ← add_assoc,
      ← hφ a ha]
    exact add_mem_add ha i.prop
  · intro c hc c' hc' h
    obtain ⟨a, ha, i, rfl⟩ := mem_image_add_unitVectors.1 hc
    obtain ⟨b, hb, j, rfl⟩ := mem_image_add_unitVectors.1 hc'
    rw [← sub_eq_zero]
    apply hD.eq_zero
    · grw [sum_abs_sub_le, sum_abs_add_le, sum_abs_add_le, sum_abs_single, sum_abs_single,
        hφL a ha, hφL b hb]
      grind
    · rw [map_sub, sub_eq_zero]
      exact add_left_cancel h

end IndepNumRandomCayleySumGraphs
