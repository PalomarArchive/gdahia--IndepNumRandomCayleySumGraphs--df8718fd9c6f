/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import IndepNumSparserRandomCayleyGraphs.Grid.Basic
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith  -- shake: keep
import Mathlib.Tactic.LinearCombination

/-!
# Dissociated sets

A finite set `D` of an abelian group is `M`-dissociated if no nontrivial integer combination of
its elements with total absolute coefficient at most `M` vanishes (Definition B.1). Integer
combinations of `D` are the images of vectors `c : D → ℤ` under
`Fintype.linearCombination ℤ ((↑) : D → G)`.

The graph `translateGraph X D` on a finite set `X` joins `a` and `b` when `a + D` and `b + D`
meet. Along a walk of length `ℓ` the endpoints differ by an integer combination of `D` with total
absolute coefficient at most `2 * ℓ` (Observation B.3). If the points of `P` are `y` plus
combinations `φ a` of `D` with small coefficients, then `φ` is injective and sends `P + D` into
`P.image φ + unitVectors D` injectively (Observation B.5).

## Main definitions

* `IsMDissociated M D`: Definition B.1.
* `translateGraph X D`: the graph on `X` joining `a` and `b` when `a + D` and `b + D` meet.

## Main statements

* `IsMDissociated.eq_zero`: vanishing combinations with total absolute coefficient at most `M`
  are trivial.
* `exists_sum_abs_le_of_walk`: Observation B.3.
* `card_image_add_unitVectors_le`: Observation B.5.
-/

@[expose] public section

open Finset
open scoped Pointwise

namespace IndepNumSparserRandomCayleyGraphs

variable {G : Type*} [AddCommGroup G]

/-- **Definition B.1**. A finite set `D` is `M`-dissociated if every integer combination of its
elements with total absolute coefficient at most `M` that vanishes is trivial. -/
def IsMDissociated (M : ℕ) (D : Finset G) : Prop :=
  ∀ c : G → ℤ, ∑ x ∈ D, |c x| ≤ M → ∑ x ∈ D, c x • x = 0 → ∀ x ∈ D, c x = 0

/-- The graph on `X` in which distinct `a` and `b` are adjacent when `a + D` and `b + D` meet. -/
def translateGraph (X D : Finset G) : SimpleGraph X where
  Adj a b := a ≠ b ∧ ∃ x ∈ D, ∃ y ∈ D, (a : G) + x = b + y
  symm := ⟨fun _ _ ⟨h, x, hx, y, hy, e⟩ ↦ ⟨h.symm, y, hy, x, hx, e.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

variable {M : ℕ} {D : Finset G}

lemma IsMDissociated.eq_zero (hD : IsMDissociated M D) {c : D → ℤ} (hc : ∑ x, |c x| ≤ M)
    (h : Fintype.linearCombination ℤ ((↑) : D → G) c = 0) : c = 0 := by
  classical
  rw [Fintype.linearCombination_apply] at h
  funext x
  have := hD (fun g ↦ if hg : g ∈ D then c ⟨g, hg⟩ else 0) ?_ ?_ x x.2
  · simpa using this
  · rw [← sum_coe_sort D]
    simpa using hc
  · rw [← sum_coe_sort D]
    simpa using h

/-- **Observation B.3**. The endpoints of a walk of length `ℓ` in `translateGraph X D` differ by
an integer combination of `D` with total absolute coefficient at most `2 * ℓ`. -/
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
    · refine (sum_abs_sub_le _ _).trans ?_
      have := sum_abs_add_le c (Pi.single ⟨x, hx⟩ 1)
      rw [sum_abs_single] at this ⊢
      push_cast
      linarith
    · rw [hv, map_sub, map_add, Fintype.linearCombination_apply_single,
        Fintype.linearCombination_apply_single, one_smul, one_smul]
      linear_combination (norm := abel) -e

variable {P : Finset G} {y : G} {φ : G → D → ℤ}

lemma injOn_of_eq_add (hφ : ∀ a ∈ P, a = y + Fintype.linearCombination ℤ ((↑) : D → G) (φ a)) :
    Set.InjOn φ P := by
  intro a ha b hb h
  rw [hφ a ha, hφ b hb, h]

variable [DecidableEq G]

/-- **Observation B.5**. If every `a ∈ P` is `y` plus an integer combination `φ a` of an
`M`-dissociated set `D` with total absolute coefficient at most `L`, and `2 * L + 2 ≤ M`, then
`c ↦ y + Fintype.linearCombination ℤ (↑) c` sends `P.image φ + unitVectors D` into `P + D`
injectively. -/
lemma card_image_add_unitVectors_le (hD : IsMDissociated M D) {L : ℕ} (hLM : 2 * L + 2 ≤ M)
    (hφ : ∀ a ∈ P, ∑ x, |φ a x| ≤ L ∧ a = y + Fintype.linearCombination ℤ ((↑) : D → G) (φ a)) :
    #(P.image φ + unitVectors D) ≤ #(P + D) := by
  refine card_le_card_of_injOn (fun c ↦ y + Fintype.linearCombination ℤ ((↑) : D → G) c) ?_ ?_
  · intro c hc
    obtain ⟨_, hc₁, e, he, rfl⟩ := mem_add.1 hc
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hc₁
    obtain ⟨i, rfl⟩ := mem_unitVectors.1 he
    dsimp only
    rw [mem_coe, map_add, Fintype.linearCombination_apply_single, one_smul, ← add_assoc,
      ← (hφ a ha).2]
    exact add_mem_add ha i.2
  · intro c hc c' hc' h
    obtain ⟨_, hc₁, e, he, rfl⟩ := mem_add.1 hc
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hc₁
    obtain ⟨i, rfl⟩ := mem_unitVectors.1 he
    obtain ⟨_, hc₂, e', he', rfl⟩ := mem_add.1 hc'
    obtain ⟨b, hb, rfl⟩ := mem_image.1 hc₂
    obtain ⟨j, rfl⟩ := mem_unitVectors.1 he'
    rw [← sub_eq_zero]
    apply hD.eq_zero
    · have h₁ := sum_abs_sub_le (φ a + Pi.single i 1) (φ b + Pi.single j 1)
      have h₂ := sum_abs_add_le (φ a) (Pi.single i 1)
      have h₃ := sum_abs_add_le (φ b) (Pi.single j 1)
      rw [sum_abs_single] at h₂ h₃
      have := (hφ a ha).1
      have := (hφ b hb).1
      push_cast at *
      linarith
    · rw [map_sub, sub_eq_zero]
      exact add_left_cancel h

end IndepNumSparserRandomCayleyGraphs
