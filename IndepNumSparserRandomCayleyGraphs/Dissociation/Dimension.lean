/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import IndepNumSparserRandomCayleyGraphs.Dissociation.Basic
public import Mathlib.Basic.Real.Basic
import IndepNumSparserRandomCayleyGraphs.SimpleGraph.Partition
import Mathlib.Tactic.Linarith  -- shake: keep
import Mathlib.Tactic.Positivity.Finset

/-!
# Dissociated subsets of sets with small sumset

The deterministic core of Lemma B.2. Let `D ⊆ X` be `M`-dissociated with `12 * R + 2 ≤ M`, and
suppose the isoperimetric inequality `#(S + unitVectors D) ≥ (1 / 2 - γ) * #D * #S` holds for every
`S : Finset (D → ℤ)` with `#S ≤ #X`. Then
`#(X + X) ≥ (1 / 2 - γ) * #D * (#X - #X ^ 2 / (R + 1) ^ 2)`.

Partition `translateGraph X D` with Lemma B.4. Outside the exceptional set `Z`, the points with a
common center `q` form a part `P` with `P - q` in the integer combinations of `D` with total
absolute coefficient at most `6 * R` (Observation B.3). By Observation B.5 and the isoperimetric
inequality, `#(P + D) ≥ (1 / 2 - γ) * #D * #P`. The sets `P + D` of distinct parts are disjoint and
lie in `X + X`.

## Main definitions

* `centerFiber Z c q`: the points `a ∈ X` outside `Z` with `c a = q`, as a subset of `G`.

## Main statements

* `half_sub_mul_card_mul_le_card_add`: the deterministic form of Lemma B.2.
-/

public section

open Finset
open scoped Pointwise

namespace IndepNumSparserRandomCayleyGraphs

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {X D : Finset G}

/-- The points `a ∈ X` outside `Z` with `c a = q`, as a subset of `G`. -/
def centerFiber (Z : Finset X) (c : X → X) (q : X) : Finset G :=
  ({a ∈ Zᶜ | c a = q} : Finset X).map (Function.Embedding.subtype _)

variable {Z : Finset X} {c : X → X}

omit [AddCommGroup G] in
/-- The points of `centerFiber Z c q` are the `g ∈ X` outside `Z` with center `q`. -/
private lemma mem_centerFiber {q : X} {g : G} :
    g ∈ centerFiber Z c q ↔ ∃ h : g ∈ X, ⟨g, h⟩ ∉ Z ∧ c ⟨g, h⟩ = q := by
  simp [centerFiber]

omit [AddCommGroup G] in
/-- A fiber `centerFiber Z c q` has at most `#X` points. -/
private lemma card_centerFiber_le (q : X) : #(centerFiber Z c q) ≤ #X := by
  grw [centerFiber, card_map, card_le_univ, Fintype.card_coe]

omit [AddCommGroup G] in
/-- The fibers `centerFiber Z c q` and `Z` partition `X`. -/
private lemma sum_card_centerFiber_add_card : ∑ q, #(centerFiber Z c q) + #Z = #X := by
  simp only [centerFiber, card_map]
  rw [← card_eq_sum_card_fiberwise fun _ _ ↦ mem_univ _, card_compl,
    Nat.sub_add_cancel (card_le_univ _), Fintype.card_coe]

/-- If adjacent points outside `Z` have the same center, the sets `centerFiber Z c q + D` are
disjoint subsets of `X + X`. -/
private lemma sum_card_centerFiber_add_le (hDX : D ⊆ X)
    (hadj : ∀ v w, v ∉ Z → w ∉ Z → (translateGraph X D).Adj v w → c v = c w) :
    ∑ q, #(centerFiber Z c q + D) ≤ #(X + X) := by
  rw [← card_biUnion]
  · apply card_le_card
    rw [biUnion_subset]
    intro q _
    gcongr
    intro g hg
    obtain ⟨h, -⟩ := mem_centerFiber.1 hg
    exact h
  · intro q _ q' _ hqq'
    rw [Function.onFun, disjoint_left]
    intro g hg hg'
    obtain ⟨a, ha, x, hx, rfl⟩ := mem_add.1 hg
    obtain ⟨b, hb, y, hy, he⟩ := mem_add.1 hg'
    obtain ⟨haX, haZ, rfl⟩ := mem_centerFiber.1 ha
    obtain ⟨hbX, hbZ, rfl⟩ := mem_centerFiber.1 hb
    apply hqq'
    obtain rfl | hab := eq_or_ne a b
    · rfl
    · exact hadj _ _ haZ hbZ ⟨by simpa using hab, x, hx, y, hy, he.symm⟩

variable {M : ℕ}

/-- A part whose points are `y` plus integer combinations of `D` with total absolute coefficient at
most `L` satisfies the isoperimetric inequality, by Observation B.5. -/
private lemma half_sub_mul_card_le_card_add_of_forall_eq_add_linearCombination {γ : ℝ} {L : ℕ}
    (hD : IsMDissociated M D) (hLM : 2 * L + 2 ≤ M)
    (hiso : ∀ S : Finset (D → ℤ), #S ≤ #X → (1 / 2 - γ) * #D * #S ≤ #(S + unitVectors D))
    {P : Finset G} (hPX : #P ≤ #X) {y : G} (hP : ∀ a ∈ P, ∃ c : D → ℤ, ∑ x, |c x| ≤ L ∧
      a = y + Fintype.linearCombination ℤ ((↑) : D → G) c) :
    (1 / 2 - γ) * #D * #P ≤ #(P + D) := by
  choose! φ hφL hφ using hP
  rw [← card_image_of_injOn (injOn_of_eq_add hφ)]
  grw [← card_image_add_unitVectors_le hD hLM hφL hφ]
  exact hiso _ (card_image_le.trans hPX)

omit [DecidableEq G] in
/-- A point at distance at most `3 * R` from `q` in `translateGraph X D` is `q` plus an integer
combination of `D` with total absolute coefficient at most `6 * R`. -/
private lemma exists_sum_abs_le_of_edist_le {R : ℕ} {q a : X}
    (h : (translateGraph X D).edist q a ≤ 3 * R) :
    ∃ c : D → ℤ, ∑ x, |c x| ≤ 6 * R ∧
      (a : G) = q + Fintype.linearCombination ℤ ((↑) : D → G) c := by
  obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top
    (ne_top_of_le_ne_top (by exact_mod_cast ENat.natCast_ne_top (3 * R)) h)
  obtain ⟨c, hc, hv⟩ := exists_sum_abs_le_of_walk p
  refine ⟨c, ?_, hv⟩
  linarith [(by exact_mod_cast hp.trans_le h : p.length ≤ 3 * R)]

/-- **Lemma B.2**, deterministic form. If `D ⊆ X` is `M`-dissociated with `12 * R + 2 ≤ M` and the
isoperimetric inequality holds for sets of at most `#X` integer vectors indexed by `D`, then
`(1 / 2 - γ) * #D * (#X - #X ^ 2 / (R + 1) ^ 2) ≤ #(X + X)`. -/
lemma half_sub_mul_card_mul_le_card_add {γ : ℝ} (hγ : γ ≤ 1 / 2) {R : ℕ} (hDX : D ⊆ X)
    (hD : IsMDissociated M D) (hRM : 12 * R + 2 ≤ M)
    (hiso : ∀ S : Finset (D → ℤ), #S ≤ #X → (1 / 2 - γ) * #D * #S ≤ #(S + unitVectors D)) :
    (1 / 2 - γ) * #D * (#X - #X ^ 2 / (R + 1) ^ 2) ≤ #(X + X) := by
  obtain ⟨Z, c, hZ, hdist, hadj⟩ := exists_card_mul_sq_le_and_edist_le_and_eq_of_adj
    (translateGraph X D) R
  rw [Fintype.card_coe] at hZ
  have hZ' : (#Z : ℝ) ≤ #X ^ 2 / (R + 1) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast hZ
  grw [← sum_card_centerFiber_add_le hDX hadj]
  push_cast
  trans ∑ q, (1 / 2 - γ) * #D * #(centerFiber Z c q)
  · rw [← mul_sum]
    gcongr
    linarith [(by exact_mod_cast sum_card_centerFiber_add_card :
      (∑ q, #(centerFiber Z c q) : ℝ) + #Z = #X)]
  · gcongr with q
    refine half_sub_mul_card_le_card_add_of_forall_eq_add_linearCombination hD (L := 6 * R)
      (y := q) (by grind) hiso (card_centerFiber_le q) ?_
    intro a ha
    obtain ⟨haX, -, rfl⟩ := mem_centerFiber.1 ha
    push_cast
    exact exists_sum_abs_le_of_edist_le (hdist ⟨a, haX⟩)

end IndepNumSparserRandomCayleyGraphs
