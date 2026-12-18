/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import IndepNumRandomCayleySumGraphs.Isoperimetry.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Bound
import Mathlib.Tactic.LinearCombination
import TauCeti.Data.Finset.Basic

/-!
# Sparse adjacent triples

An adjacent triple `(s, i, j)` of `S` is sparse for a threshold `t` if fewer than `t` points of `S`
lie below `s + Pi.single i 1` and fewer than `t` points of `S` lie above `s - Pi.single j 1`. For
distinct points `s₁` and `s₂`, at most `2 * t + 16` pairs of sparse triples at a common point end at
`s₁` and at `s₂`. By the Cauchy–Schwarz inequality, this codegree bound gives at most
`#S + #S * √(#S * (2 * t + 16))` sparse triples.

## Main definitions

* `sparseTriples S t`: the sparse adjacent triples of `S` for the threshold `t`.

## Main statements

* `card_sparseTriples_le`: `#(sparseTriples S t) ≤ #S + #S * √(#S * (2 * t + 16))`.
-/

public section

open Finset

namespace IndepNumRandomCayleySumGraphs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The adjacent triples `(s, i, j)` such that fewer than `t` points of `S` lie below
`s + Pi.single i 1` and fewer than `t` points of `S` lie above `s - Pi.single j 1`. -/
def sparseTriples (S : Finset (ι → ℤ)) (t : ℕ) : Finset ((ι → ℤ) × ι × ι) :=
  (adjTriples S).filter fun (s, i, j) ↦
    #(lowerCoords S (s + Pi.single i 1)) < t ∧ #(upperCoords S (s - Pi.single j 1)) < t

/-- The pairs of sparse triples at a common point `s` that end at `s₁` and at `s₂`. -/
private def commonPairs (S : Finset (ι → ℤ)) (t : ℕ) (s₁ s₂ : ι → ℤ) :
    Finset (((ι → ℤ) × ι × ι) × (ι → ℤ) × ι × ι) :=
  (sparseTriples S t ×ˢ sparseTriples S t).filter fun ((s, a, b), (s', c, d)) ↦
    s = s' ∧ s + Pi.single a 1 - Pi.single b 1 = s₁ ∧ s' + Pi.single c 1 - Pi.single d 1 = s₂

variable {S : Finset (ι → ℤ)} {t : ℕ} {s₁ s₂ : ι → ℤ}

/-- A triple `(s, i, j)` is sparse if and only if it is adjacent, fewer than `t` points of `S` lie
below `s + Pi.single i 1` and fewer than `t` points of `S` lie above `s - Pi.single j 1`. -/
lemma mem_sparseTriples {s : ι → ℤ} {i j : ι} :
    (s, i, j) ∈ sparseTriples S t ↔ (s ∈ S ∧ i ≠ j ∧ s + Pi.single i 1 - Pi.single j 1 ∈ S) ∧
      #(lowerCoords S (s + Pi.single i 1)) < t ∧ #(upperCoords S (s - Pi.single j 1)) < t := by
  simp [sparseTriples, mem_adjTriples]

/-- A pair of sparse triples lies in `commonPairs S t s₁ s₂` if and only if both start at the same
point and they end at `s₁` and at `s₂`. -/
private lemma mem_commonPairs {s s' : ι → ℤ} {a b c d : ι} :
    ((s, a, b), (s', c, d)) ∈ commonPairs S t s₁ s₂ ↔
      ((s, a, b) ∈ sparseTriples S t ∧ (s', c, d) ∈ sparseTriples S t) ∧ s = s' ∧
        s + Pi.single a 1 - Pi.single b 1 = s₁ ∧ s' + Pi.single c 1 - Pi.single d 1 = s₂ := by
  simp [commonPairs]

/-- Two pairs of `commonPairs S t s₁ s₂` that leave their common points in a common coordinate `a`
and `a'` share the point `s + Pi.single a 1 = r + Pi.single a' 1`. -/
private lemma add_single_eq_of_mem_commonPairs (h : s₁ ≠ s₂) {s r : ι → ℤ} {a b d a' b' d' : ι}
    (hx : ((s, a, b), (s, a, d)) ∈ commonPairs S t s₁ s₂)
    (hy : ((r, a', b'), (r, a', d')) ∈ commonPairs S t s₁ s₂) :
    s + Pi.single a 1 = r + Pi.single a' 1 := by
  obtain ⟨-, -, h₁, h₂⟩ := mem_commonPairs.1 hx
  obtain ⟨-, -, h₁', h₂'⟩ := mem_commonPairs.1 hy
  have hbd : b ≠ d := by
    rintro rfl
    exact h (h₁.symm.trans h₂)
  obtain ⟨rfl, -⟩ := (single_sub_single_eq_iff hbd b' d').1
    (by linear_combination h₂ - h₁ - h₂' + h₁')
  linear_combination h₁ - h₁'

/-- Two pairs of `commonPairs S t s₁ s₂` that enter their common points from a common coordinate `b`
and `b'` share the point `s - Pi.single b 1 = r - Pi.single b' 1`. -/
private lemma sub_single_eq_of_mem_commonPairs (h : s₁ ≠ s₂) {s r : ι → ℤ} {a b c a' b' c' : ι}
    (hx : ((s, a, b), (s, c, b)) ∈ commonPairs S t s₁ s₂)
    (hy : ((r, a', b'), (r, c', b')) ∈ commonPairs S t s₁ s₂) :
    s - Pi.single b 1 = r - Pi.single b' 1 := by
  obtain ⟨-, -, h₁, h₂⟩ := mem_commonPairs.1 hx
  obtain ⟨-, -, h₁', h₂'⟩ := mem_commonPairs.1 hy
  have hca : c ≠ a := by
    rintro rfl
    exact h (h₁.symm.trans h₂)
  obtain ⟨-, rfl⟩ := (single_sub_single_eq_iff hca c' a').1
    (by linear_combination h₂ - h₁ - h₂' + h₁')
  linear_combination h₁ - h₁'

/-- If `s₁ = s + Pi.single a 1 - Pi.single b 1` and `s₂ = s + Pi.single c 1 - Pi.single d 1`, then
`s₁` and `s₂` differ in at most four coordinates. -/
private lemma card_filter_sub_ne_zero_le_four {s : ι → ℤ} {a b c d : ι}
    (h₁ : s + Pi.single a 1 - Pi.single b 1 = s₁) (h₂ : s + Pi.single c 1 - Pi.single d 1 = s₂) :
    #{i | (s₂ - s₁) i ≠ 0} ≤ 4 := by
  subst h₁ h₂
  grw [← card_le_four (a := a) (b := b) (c := c) (d := d)]
  apply card_le_card
  intro i hi
  by_contra hne
  simp_all [Pi.single_apply]

variable (S t)

/-- Pairs that leave `s` in the same coordinate `a` share the point `s + Pi.single a 1`, which has
fewer than `t` lower coordinates. -/
private lemma card_filter_commonPairs_fst_le (h : s₁ ≠ s₂) :
    #((commonPairs S t s₁ s₂).filter fun ((_, a, _), (_, c, _)) ↦ a = c) ≤ t := by
  obtain he | ⟨⟨⟨s₀, a₀, b₀⟩, s₀', c₀, d₀⟩, hx₀⟩ :=
    eq_empty_or_nonempty ((commonPairs S t s₁ s₂).filter fun ((_, a, _), (_, c, _)) ↦ a = c)
  · simp [he]
  obtain ⟨hx₀, rfl⟩ := mem_filter.1 hx₀
  obtain ⟨⟨hsp, -⟩, rfl, -⟩ := mem_commonPairs.1 hx₀
  obtain ⟨-, hlow, -⟩ := mem_sparseTriples.1 hsp
  grw [← hlow]
  refine card_le_card_of_injOn (fun ((_, a, _), _) ↦ a) ?_ ?_
  · rintro ⟨⟨s, a, b⟩, s', c, d⟩ hx
    obtain ⟨hx, rfl⟩ := mem_filter.1 hx
    obtain ⟨⟨hsp, -⟩, rfl, -⟩ := mem_commonPairs.1 hx
    obtain ⟨⟨hs, -⟩, -⟩ := mem_sparseTriples.1 hsp
    simpa [← add_single_eq_of_mem_commonPairs h hx hx₀] using hs
  · rintro ⟨⟨s, a, b⟩, s', c, d⟩ hx ⟨⟨r, a', b'⟩, r', c', d'⟩ hy (rfl : a = a')
    obtain ⟨hx, rfl⟩ := mem_filter.1 hx
    obtain ⟨hy, rfl⟩ := mem_filter.1 hy
    obtain ⟨-, rfl, h₁, h₂⟩ := mem_commonPairs.1 hx
    obtain ⟨-, rfl, h₁', h₂'⟩ := mem_commonPairs.1 hy
    obtain rfl : s = r := add_right_cancel (add_single_eq_of_mem_commonPairs h hx hy)
    obtain rfl : b = b' := Pi.single_left_injective one_ne_zero
      (by linear_combination h₁' - h₁ : (Pi.single b 1 : ι → ℤ) = Pi.single b' 1)
    obtain rfl : d = d' := Pi.single_left_injective one_ne_zero
      (by linear_combination h₂' - h₂ : (Pi.single d 1 : ι → ℤ) = Pi.single d' 1)
    rfl

/-- Pairs that enter `s` from the same coordinate `b` share the point `s - Pi.single b 1`, which has
fewer than `t` upper coordinates. -/
private lemma card_filter_commonPairs_snd_le (h : s₁ ≠ s₂) :
    #((commonPairs S t s₁ s₂).filter fun ((_, _, b), (_, _, d)) ↦ b = d) ≤ t := by
  obtain he | ⟨⟨⟨s₀, a₀, b₀⟩, s₀', c₀, d₀⟩, hx₀⟩ :=
    eq_empty_or_nonempty ((commonPairs S t s₁ s₂).filter fun ((_, _, b), (_, _, d)) ↦ b = d)
  · simp [he]
  obtain ⟨hx₀, rfl⟩ := mem_filter.1 hx₀
  obtain ⟨⟨hsp, -⟩, rfl, -⟩ := mem_commonPairs.1 hx₀
  obtain ⟨-, -, hup⟩ := mem_sparseTriples.1 hsp
  grw [← hup]
  refine card_le_card_of_injOn (fun ((_, _, b), _) ↦ b) ?_ ?_
  · rintro ⟨⟨s, a, b⟩, s', c, d⟩ hx
    obtain ⟨hx, rfl⟩ := mem_filter.1 hx
    obtain ⟨⟨hsp, -⟩, rfl, -⟩ := mem_commonPairs.1 hx
    obtain ⟨⟨hs, -⟩, -⟩ := mem_sparseTriples.1 hsp
    simpa [← sub_single_eq_of_mem_commonPairs h hx hx₀] using hs
  · rintro ⟨⟨s, a, b⟩, s', c, d⟩ hx ⟨⟨r, a', b'⟩, r', c', d'⟩ hy (rfl : b = b')
    obtain ⟨hx, rfl⟩ := mem_filter.1 hx
    obtain ⟨hy, rfl⟩ := mem_filter.1 hy
    obtain ⟨-, rfl, h₁, h₂⟩ := mem_commonPairs.1 hx
    obtain ⟨-, rfl, h₁', h₂'⟩ := mem_commonPairs.1 hy
    obtain rfl : s = r := sub_left_inj.1 (sub_single_eq_of_mem_commonPairs h hx hy)
    obtain rfl : a = a' := Pi.single_left_injective one_ne_zero
      (by linear_combination h₁ - h₁' : (Pi.single a 1 : ι → ℤ) = Pi.single a' 1)
    obtain rfl : c = c' := Pi.single_left_injective one_ne_zero
      (by linear_combination h₂ - h₂' : (Pi.single c 1 : ι → ℤ) = Pi.single c' 1)
    rfl

variable (s₁ s₂) in
/-- Pairs whose two steps use different coordinates move only within the at most four coordinates
where `s₁` and `s₂` differ. -/
private lemma card_filter_commonPairs_ne_le :
    #((commonPairs S t s₁ s₂).filter fun ((_, a, b), (_, c, d)) ↦ a ≠ c ∧ b ≠ d) ≤ 16 := by
  obtain he | ⟨⟨⟨s₀, a₀, b₀⟩, s₀', c₀, d₀⟩, hx₀⟩ :=
    eq_empty_or_nonempty ((commonPairs S t s₁ s₂).filter fun ((_, a, b), (_, c, d)) ↦ a ≠ c ∧ b ≠ d)
  · simp [he]
  obtain ⟨hx₀, -⟩ := mem_filter.1 hx₀
  obtain ⟨-, rfl, h₁, h₂⟩ := mem_commonPairs.1 hx₀
  rw [(by norm_num : 16 = 4 * 4)]
  grw [← card_filter_sub_ne_zero_le_four h₁ h₂, ← card_product]
  refine card_le_card_of_injOn (fun ((_, a, b), _) ↦ (a, b)) ?_ ?_
  · rintro ⟨⟨s, a, b⟩, s', c, d⟩ hx
    obtain ⟨hx, hac, hbd⟩ := mem_filter.1 hx
    obtain ⟨⟨hsp, hsp'⟩, rfl, rfl, rfl⟩ := mem_commonPairs.1 hx
    obtain ⟨⟨-, hab, -⟩, -⟩ := mem_sparseTriples.1 hsp
    obtain ⟨⟨-, hcd, -⟩, -⟩ := mem_sparseTriples.1 hsp'
    simp only [mem_coe, mem_product, mem_filter, mem_univ, true_and]
    constructor
    all_goals
      simp only [Pi.sub_apply, Pi.add_apply, Pi.single_apply]
      grind
  · rintro ⟨⟨s, a, b⟩, s', c, d⟩ hx ⟨⟨r, a', b'⟩, r', c', d'⟩ hy heq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    obtain ⟨hx, -⟩ := mem_filter.1 hx
    obtain ⟨hy, -⟩ := mem_filter.1 hy
    obtain ⟨⟨-, hsp'⟩, rfl, h₁, h₂⟩ := mem_commonPairs.1 hx
    obtain ⟨-, rfl, h₁', h₂'⟩ := mem_commonPairs.1 hy
    obtain ⟨⟨-, hcd, -⟩, -⟩ := mem_sparseTriples.1 hsp'
    obtain rfl : s = r := by linear_combination h₁ - h₁'
    obtain ⟨rfl, rfl⟩ := (single_sub_single_eq_iff hcd c' d').1
      (by linear_combination h₂ - h₂')
    rfl

/-- The codegree bound: for distinct points `s₁` and `s₂`, at most `2 * t + 16` pairs of sparse
triples at a common point end at `s₁` and at `s₂`. -/
private lemma card_commonPairs_le (h : s₁ ≠ s₂) : #(commonPairs S t s₁ s₂) ≤ 2 * t + 16 := by
  have hsub : commonPairs S t s₁ s₂ ⊆
      ((commonPairs S t s₁ s₂).filter fun ((_, a, _), (_, c, _)) ↦ a = c) ∪
        ((commonPairs S t s₁ s₂).filter fun ((_, _, b), (_, _, d)) ↦ b = d) ∪
        ((commonPairs S t s₁ s₂).filter fun ((_, a, b), (_, c, d)) ↦ a ≠ c ∧ b ≠ d) := by
    rintro ⟨⟨s, a, b⟩, s', c, d⟩ hx
    simp only [mem_union, mem_filter]
    tauto
  grw [hsub, card_union_le, card_union_le, card_filter_commonPairs_fst_le S t h,
    card_filter_commonPairs_snd_le S t h, card_filter_commonPairs_ne_le]
  grind

/-- The number of sparse triples is the sum over `s ∈ S` of the number of sparse triples at `s`. -/
private lemma card_sparseTriples_eq_sum :
    #(sparseTriples S t) = ∑ s ∈ S, #((sparseTriples S t).filter fun (r, _) ↦ r = s) := by
  apply card_eq_sum_card_fiberwise
  rintro ⟨s, i, j⟩ h
  obtain ⟨⟨hs, -⟩, -⟩ := mem_sparseTriples.1 h
  exact hs

/-- The sum over `s ∈ S` of the squared number of sparse triples at `s` is the number of pairs of
sparse triples at a common point. -/
private lemma sum_sq_card_filter_fst_eq :
    ∑ s ∈ S, #((sparseTriples S t).filter fun (r, _) ↦ r = s) ^ 2 =
      #((sparseTriples S t ×ˢ sparseTriples S t).filter fun ((r, _), (r', _)) ↦ r = r') := by
  rw [card_eq_sum_card_fiberwise (f := fun ((r, _), _) ↦ r) (t := S)]
  · congr! 1 with s
    rw [sq, ← card_product]
    congr 1
    ext ⟨⟨r, i, j⟩, r', k, l⟩
    simp only [mem_product, mem_filter]
    grind
  · rintro ⟨⟨s, i, j⟩, q⟩ h
    obtain ⟨hx, -⟩ := mem_filter.1 h
    obtain ⟨hsp, -⟩ := mem_product.1 hx
    obtain ⟨⟨hs, -⟩, -⟩ := mem_sparseTriples.1 hsp
    exact hs

/-- Pairs of distinct sparse triples at a common point end at distinct points of `S`. Their
endpoints lie in `S.offDiag`, and the fiber over `(s₁, s₂)` lies in `commonPairs S t s₁ s₂`. -/
private lemma card_filter_fst_eq_le :
    #((sparseTriples S t ×ˢ sparseTriples S t).filter fun ((r, _), (r', _)) ↦ r = r') ≤
      #(sparseTriples S t) + (2 * t + 16) * #S.offDiag := by
  rw [← card_filter_add_card_filter_not (fun (x, y) ↦ x = y)]
  gcongr
  · refine card_le_card_of_injOn Prod.fst ?_ ?_
    · rintro ⟨x, y⟩ h
      simp only [coe_filter, mem_filter, mem_product, Set.mem_ofPred_eq] at h
      obtain ⟨⟨⟨hx, -⟩, -⟩, -⟩ := h
      exact hx
    · rintro ⟨x, y⟩ h ⟨x', y'⟩ h' (rfl : x = x')
      obtain ⟨-, rfl⟩ := mem_filter.1 h
      obtain ⟨-, rfl⟩ := mem_filter.1 h'
      rfl
  · apply card_le_mul_card_image_of_maps_to (f := fun ((s, a, b), (s', c, d)) ↦
      (s + Pi.single a 1 - Pi.single b 1, s' + Pi.single c 1 - Pi.single d 1))
    · rintro ⟨⟨s, a, b⟩, s', c, d⟩ hx
      simp only [mem_filter, mem_product, mem_sparseTriples] at hx
      obtain ⟨⟨⟨⟨⟨-, hab, h₁⟩, -⟩, ⟨-, -, h₂⟩, -⟩, rfl⟩, hne⟩ := hx
      simp only [mem_offDiag]
      refine ⟨h₁, h₂, ?_⟩
      intro heq
      rw [add_sub_assoc, add_sub_assoc] at heq
      obtain ⟨rfl, rfl⟩ := (single_sub_single_eq_iff hab _ _).1 (add_left_cancel heq)
      exact hne rfl
    · rintro ⟨s₁, s₂⟩ h
      obtain ⟨-, -, h⟩ := mem_offDiag.1 h
      grw [← card_commonPairs_le S t h]
      apply card_le_card
      rintro ⟨⟨s, a, b⟩, s', c, d⟩ hx
      simp only [mem_filter, Prod.mk.injEq] at hx
      obtain ⟨⟨⟨hsp, hs⟩, -⟩, h₁, h₂⟩ := hx
      exact mem_commonPairs.2 ⟨mem_product.1 hsp, hs, h₁, h₂⟩

/-- If `0 ≤ N`, `0 ≤ K` and `x ^ 2 ≤ N * (x + K * N ^ 2)`, then `x ≤ N + N * √(N * K)`. -/
private lemma le_add_mul_sqrt_of_sq_le_mul_add {x N K : ℝ} (hN : 0 ≤ N) (hK : 0 ≤ K)
    (h : x ^ 2 ≤ N * (x + K * N ^ 2)) : x ≤ N + N * √(N * K) := by
  have hr := Real.sq_sqrt (mul_nonneg hN hK)
  have ha : 0 ≤ N * √(N * K) := by positivity
  by_contra! hx
  nlinarith [mul_pos (by linarith : 0 < x - N * √(N * K)) (by linarith : 0 < x - N),
    mul_nonneg ha (by linarith : 0 ≤ x - N - N * √(N * K))]

/-- The number of sparse triples is at most `N + N * √(N * (2 * t + 16))` for `N = #S`. -/
lemma card_sparseTriples_le :
    #(sparseTriples S t) ≤ #S + #S * √(#S * (2 * t + 16)) := by
  apply le_add_mul_sqrt_of_sq_le_mul_add (by positivity) (by positivity)
  have h := sq_sum_le_card_mul_sum_sq (s := S)
    (f := fun s ↦ #((sparseTriples S t).filter fun (r, _) ↦ r = s))
  rw [← card_sparseTriples_eq_sum, sum_sq_card_filter_fst_eq] at h
  grw [card_filter_fst_eq_le, card_offDiag_le_sq] at h
  exact_mod_cast h

end IndepNumRandomCayleySumGraphs
