/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Tactic.Ring.RingNF

/-!
# A subset of the translates with a proportional sumset

Let `X` and `T` be finite sets in an additive monoid. For every `t ≤ #T` some `T' ⊆ T` with `t`
elements satisfies `t * #(X + T) ≤ #T * #(X + T')`. This is Proposition 3.3 of Nenadov, *A remark
on the independence number of sparse random Cayley sum graphs*. The proof removes the elements
of `T` one at a time: some `a ∈ T` covers at most `#(X + T) / #T` points of `X + T` that no other
translate covers.

## Main statements

* `exists_subset_card_eq_and_mul_card_add_le`: the subset of `t` translates.
-/

@[expose] public section

open Finset
open scoped Pointwise

namespace IndepNumSparserRandomCayleyGraphs

variable {G : Type*} [DecidableEq G] [AddCommMonoid G]

/-- The translates `X + {a}` with `a ∈ T`, each with the points covered by the other translates
removed, are pairwise disjoint. -/
lemma pairwiseDisjoint_add_singleton_sdiff_add_erase (X T : Finset G) :
    (T : Set G).PairwiseDisjoint fun a ↦ (X + {a}) \ (X + T.erase a) := by
  intro a _ b hb hab
  refine disjoint_left.2 fun y hya hyb ↦ (mem_sdiff.1 hya).2 ?_
  exact add_subset_add_left (singleton_subset_iff.2 (mem_erase.2 ⟨hab.symm, hb⟩))
    (mem_sdiff.1 hyb).1

/-- Removing `a ∈ T` loses exactly the points that only the translate `X + {a}` covers. -/
lemma card_add_eq_card_add_erase_add_card_sdiff (X : Finset G) {T : Finset G} {a : G}
    (ha : a ∈ T) : #(X + T) = #(X + T.erase a) + #((X + {a}) \ (X + T.erase a)) := by
  rw [← card_union_of_disjoint disjoint_sdiff, union_sdiff_self_eq_union, union_comm,
    ← add_union, ← insert_eq, insert_erase ha]

/-- Some translate covers at most `#(X + T) / #T` points that no other translate covers, so it
can be removed at a proportional cost. -/
lemma exists_mem_sub_one_mul_card_add_le (X : Finset G) {T : Finset G} (hT : T.Nonempty) :
    ∃ a ∈ T, (#T - 1) * #(X + T) ≤ #T * #(X + T.erase a) := by
  obtain ⟨a, ha, hmin⟩ := T.exists_min_image (fun a ↦ #((X + {a}) \ (X + T.erase a))) hT
  refine ⟨a, ha, ?_⟩
  have hsum : #T * #((X + {a}) \ (X + T.erase a)) ≤ #(X + T) := by
    refine (card_nsmul_le_sum T _ _ hmin).trans ?_
    rw [← card_biUnion (pairwiseDisjoint_add_singleton_sdiff_add_erase X T)]
    refine card_le_card (biUnion_subset.2 fun b hb ↦ ?_)
    exact sdiff_subset.trans (add_subset_add_left (singleton_subset_iff.2 hb))
  rw [card_add_eq_card_add_erase_add_card_sdiff X ha] at hsum ⊢
  rw [Nat.sub_one_mul, Nat.mul_add]
  grind

/-- **Nenadov's Proposition 3.3**. If `t ≤ #T`, then some `T' ⊆ T` with `t` elements satisfies
`t * #(X + T) ≤ #T * #(X + T')`. -/
lemma exists_subset_card_eq_and_mul_card_add_le (X : Finset G) {T : Finset G} {t : ℕ}
    (ht : t ≤ #T) : ∃ T' ⊆ T, #T' = t ∧ t * #(X + T) ≤ #T * #(X + T') := by
  obtain rfl | ht₀ := t.eq_zero_or_pos
  · exact ⟨∅, empty_subset _, card_empty, by simp⟩
  induction h : #T - t generalizing T with
  | zero => exact ⟨T, subset_rfl, by grind, by grind⟩
  | succ n ih =>
    obtain ⟨a, ha, hle⟩ := exists_mem_sub_one_mul_card_add_le X (T := T) (by
      rw [← card_pos]; grind)
    have hcard : #(T.erase a) = #T - 1 := card_erase_of_mem ha
    obtain ⟨T', hT', hT't, hle'⟩ := ih (T := T.erase a) (by grind) (by grind)
    refine ⟨T', hT'.trans (erase_subset _ _), hT't, ?_⟩
    rw [hcard] at hle'
    refine Nat.le_of_mul_le_mul_left (c := #T - 1) ?_ (by grind)
    calc (#T - 1) * (t * #(X + T)) = t * ((#T - 1) * #(X + T)) := by ring
      _ ≤ t * (#T * #(X + T.erase a)) := by grw [hle]
      _ = #T * (t * #(X + T.erase a)) := by ring
      _ ≤ #T * ((#T - 1) * #(X + T')) := by grw [hle']
      _ = (#T - 1) * (#T * #(X + T')) := by ring

end IndepNumSparserRandomCayleyGraphs
