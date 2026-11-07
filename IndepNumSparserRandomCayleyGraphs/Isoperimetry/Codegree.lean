/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import IndepNumSparserRandomCayleyGraphs.Isoperimetry.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Bound
import Mathlib.Tactic.LinearCombination

/-!
# Sparse adjacent triples

An adjacent triple `(s, i, j)` of `S` is sparse for a threshold `t` if fewer than `t` points of
`S` lie below `s + Pi.single i 1` and fewer than `t` points of `S` lie above
`s - Pi.single j 1`. Two distinct points of `S` are joined through at most `2 * t + 16` common
points by pairs of sparse triples. By the Cauchy–Schwarz inequality, this codegree bound gives
at most `#S + #S * √(#S * (2 * t + 16))` sparse triples.

## Main definitions

* `sparseTriples S t`: the sparse adjacent triples of `S` for the threshold `t`.

## Main statements

* `card_commonPairs_le`: the codegree bound.
* `card_sparseTriples_le`: `#(sparseTriples S t) ≤ #S + #S * √(#S * (2 * t + 16))`.
-/

@[expose] public section

open Finset

namespace IndepNumSparserRandomCayleyGraphs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The adjacent triples `(s, i, j)` such that fewer than `t` points of `S` lie below `s + e i`
and fewer than `t` points of `S` lie above `s - e j`. -/
def sparseTriples (S : Finset (ι → ℤ)) (t : ℕ) : Finset ((ι → ℤ) × ι × ι) :=
  {p ∈ adjTriples S | #(lowerCoords S (p.1 + Pi.single p.2.1 1)) < t ∧
    #(upperCoords S (p.1 - Pi.single p.2.2 1)) < t}

/-- The pairs of sparse triples at a common point `s` that end at `s₁` and at `s₂`. -/
def commonPairs (S : Finset (ι → ℤ)) (t : ℕ) (s₁ s₂ : ι → ℤ) :
    Finset (((ι → ℤ) × ι × ι) × (ι → ℤ) × ι × ι) :=
  {x ∈ sparseTriples S t ×ˢ sparseTriples S t | x.1.1 = x.2.1 ∧
    x.1.1 + Pi.single x.1.2.1 1 - Pi.single x.1.2.2 1 = s₁ ∧
    x.2.1 + Pi.single x.2.2.1 1 - Pi.single x.2.2.2 1 = s₂}

variable {S : Finset (ι → ℤ)} {t : ℕ}

lemma mem_sparseTriples {s : ι → ℤ} {i j : ι} :
    (s, i, j) ∈ sparseTriples S t ↔ (s ∈ S ∧ i ≠ j ∧ s + Pi.single i 1 - Pi.single j 1 ∈ S) ∧
      #(lowerCoords S (s + Pi.single i 1)) < t ∧ #(upperCoords S (s - Pi.single j 1)) < t := by
  simp [sparseTriples, mem_adjTriples]

lemma mem_commonPairs {s₁ s₂ s s' : ι → ℤ} {a b c d : ι} :
    ((s, a, b), (s', c, d)) ∈ commonPairs S t s₁ s₂ ↔
      ((s, a, b) ∈ sparseTriples S t ∧ (s', c, d) ∈ sparseTriples S t) ∧ s = s' ∧
        s + Pi.single a 1 - Pi.single b 1 = s₁ ∧ s' + Pi.single c 1 - Pi.single d 1 = s₂ := by
  simp [commonPairs]

/-- Pairs that leave `s` in the same coordinate share the point `s + Pi.single a 1`, which has
fewer than `t` lower coordinates. -/
lemma card_filter_commonPairs_fst_le {s₁ s₂ : ι → ℤ} (h : s₁ ≠ s₂) :
    #{x ∈ commonPairs S t s₁ s₂ | x.1.2.1 = x.2.2.1} ≤ t := by
  rcases eq_empty_or_nonempty {x ∈ commonPairs S t s₁ s₂ | x.1.2.1 = x.2.2.1} with he | hne
  · simp [he]
  obtain ⟨⟨⟨s₀, a₀, b₀⟩, ⟨s₀', c₀, d₀⟩⟩, hx₀⟩ := hne
  simp only [mem_filter, mem_commonPairs, mem_sparseTriples] at hx₀
  obtain ⟨⟨⟨⟨⟨hs₀, -⟩, hlow, -⟩, -⟩, rfl, h₁, h₂⟩, rfl⟩ := hx₀
  have key : ∀ x ∈ ({x ∈ commonPairs S t s₁ s₂ | x.1.2.1 = x.2.2.1} : Finset _),
      x.1.1 + Pi.single x.1.2.1 1 = s₀ + Pi.single a₀ 1 := by
    rintro ⟨⟨s, a, b⟩, ⟨s', c, d⟩⟩ hx
    simp only [mem_filter, mem_commonPairs] at hx
    obtain ⟨⟨-, rfl, h₁', h₂'⟩, rfl⟩ := hx
    have hbd : b ≠ d := by
      rintro rfl
      exact h (h₁'.symm.trans h₂')
    obtain ⟨rfl, -⟩ := (single_sub_single_eq_iff (k := b₀) (l := d₀) hbd).1
      (by linear_combination h₂' - h₁' - h₂ + h₁)
    linear_combination h₁' - h₁
  refine (card_le_card_of_injOn (fun x ↦ x.1.2.1) (t := lowerCoords S (s₀ + Pi.single a₀ 1))
    ?_ ?_).trans hlow.le
  · rintro ⟨⟨s, a, b⟩, ⟨s', c, d⟩⟩ hx
    have hk := key _ hx
    simp only [coe_filter, Set.mem_ofPred_eq, mem_commonPairs, mem_sparseTriples] at hx hk
    simp only [mem_coe, mem_lowerCoords, ← hk, add_sub_cancel_right]
    exact hx.1.1.1.1.1
  · rintro ⟨⟨s, a, b⟩, ⟨s', c, d⟩⟩ hx ⟨⟨r, a', b'⟩, ⟨r', c', d'⟩⟩ hx' (rfl : a = a')
    have hk := key _ hx
    have hk' := key _ hx'
    simp only [coe_filter, Set.mem_ofPred_eq, mem_commonPairs] at hx hx' hk hk'
    obtain ⟨⟨-, rfl, h₁', h₂'⟩, rfl⟩ := hx
    obtain ⟨⟨-, rfl, h₁'', h₂''⟩, rfl⟩ := hx'
    obtain rfl : s = r := by linear_combination hk - hk'
    obtain rfl : b = b' := Pi.single_left_injective one_ne_zero
      (by linear_combination h₁'' - h₁' : (Pi.single b 1 : ι → ℤ) = Pi.single b' 1)
    obtain rfl : d = d' := Pi.single_left_injective one_ne_zero
      (by linear_combination h₂'' - h₂' : (Pi.single d 1 : ι → ℤ) = Pi.single d' 1)
    rfl

/-- Pairs that enter `s` from the same coordinate share the point `s - Pi.single b 1`, which has
fewer than `t` upper coordinates. -/
lemma card_filter_commonPairs_snd_le {s₁ s₂ : ι → ℤ} (h : s₁ ≠ s₂) :
    #{x ∈ commonPairs S t s₁ s₂ | x.1.2.2 = x.2.2.2} ≤ t := by
  rcases eq_empty_or_nonempty {x ∈ commonPairs S t s₁ s₂ | x.1.2.2 = x.2.2.2} with he | hne
  · simp [he]
  obtain ⟨⟨⟨s₀, a₀, b₀⟩, ⟨s₀', c₀, d₀⟩⟩, hx₀⟩ := hne
  simp only [mem_filter, mem_commonPairs, mem_sparseTriples] at hx₀
  obtain ⟨⟨⟨⟨⟨hs₀, -⟩, -, hup⟩, -⟩, rfl, h₁, h₂⟩, rfl⟩ := hx₀
  have key : ∀ x ∈ ({x ∈ commonPairs S t s₁ s₂ | x.1.2.2 = x.2.2.2} : Finset _),
      x.1.1 - Pi.single x.1.2.2 1 = s₀ - Pi.single b₀ 1 := by
    rintro ⟨⟨s, a, b⟩, ⟨s', c, d⟩⟩ hx
    simp only [mem_filter, mem_commonPairs] at hx
    obtain ⟨⟨-, rfl, h₁', h₂'⟩, rfl⟩ := hx
    have hca : c ≠ a := by
      rintro rfl
      exact h (h₁'.symm.trans h₂')
    obtain ⟨-, rfl⟩ := (single_sub_single_eq_iff (k := c₀) (l := a₀) hca).1
      (by linear_combination h₂' - h₁' - h₂ + h₁)
    linear_combination h₁' - h₁
  refine (card_le_card_of_injOn (fun x ↦ x.1.2.2) (t := upperCoords S (s₀ - Pi.single b₀ 1))
    ?_ ?_).trans hup.le
  · rintro ⟨⟨s, a, b⟩, ⟨s', c, d⟩⟩ hx
    have hk := key _ hx
    simp only [coe_filter, Set.mem_ofPred_eq, mem_commonPairs, mem_sparseTriples] at hx hk
    simp only [mem_coe, mem_upperCoords, ← hk, sub_add_cancel]
    exact hx.1.1.1.1.1
  · rintro ⟨⟨s, a, b⟩, ⟨s', c, d⟩⟩ hx ⟨⟨r, a', b'⟩, ⟨r', c', d'⟩⟩ hx' (rfl : b = b')
    have hk := key _ hx
    have hk' := key _ hx'
    simp only [coe_filter, Set.mem_ofPred_eq, mem_commonPairs] at hx hx' hk hk'
    obtain ⟨⟨-, rfl, h₁', h₂'⟩, rfl⟩ := hx
    obtain ⟨⟨-, rfl, h₁'', h₂''⟩, rfl⟩ := hx'
    obtain rfl : s = r := by linear_combination hk - hk'
    obtain rfl : a = a' := Pi.single_left_injective one_ne_zero
      (by linear_combination h₁' - h₁'' : (Pi.single a 1 : ι → ℤ) = Pi.single a' 1)
    obtain rfl : c = c' := Pi.single_left_injective one_ne_zero
      (by linear_combination h₂' - h₂'' : (Pi.single c 1 : ι → ℤ) = Pi.single c' 1)
    rfl

/-- Pairs whose two steps use different coordinates move only within the at most four coordinates
where `s₁` and `s₂` differ. -/
lemma card_filter_commonPairs_ne_le {s₁ s₂ : ι → ℤ} :
    #{x ∈ commonPairs S t s₁ s₂ | x.1.2.1 ≠ x.2.2.1 ∧ x.1.2.2 ≠ x.2.2.2} ≤ 16 := by
  set F := ({x ∈ commonPairs S t s₁ s₂ | x.1.2.1 ≠ x.2.2.1 ∧ x.1.2.2 ≠ x.2.2.2} : Finset _)
  rcases eq_empty_or_nonempty F with he | hne
  · simp [he]
  obtain ⟨⟨⟨s₀, a₀, b₀⟩, ⟨s₀', c₀, d₀⟩⟩, hx₀⟩ := hne
  simp only [F, mem_filter, mem_commonPairs] at hx₀
  obtain ⟨⟨-, rfl, h₁, h₂⟩, -⟩ := hx₀
  set supp : Finset ι := {i | (s₂ - s₁) i ≠ 0}
  have hsupp : #supp ≤ 4 := by
    refine (card_le_card (t := {a₀, b₀, c₀, d₀}) ?_).trans (card_le_four)
    intro i hi
    simp only [supp, mem_filter, mem_univ, true_and, ← h₁, ← h₂] at hi
    simp only [mem_insert, mem_singleton]
    by_contra hne
    simp only [not_or] at hne
    apply hi
    simp [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2]
  refine (card_le_card_of_injOn (fun x ↦ (x.1.2.1, x.1.2.2)) (t := supp ×ˢ supp) ?_ ?_).trans
    ((card_product _ _).trans_le (by nlinarith))
  · rintro ⟨⟨s, a, b⟩, ⟨s', c, d⟩⟩ hx
    simp only [F, coe_filter, Set.mem_ofPred_eq, mem_commonPairs, mem_sparseTriples] at hx
    obtain ⟨⟨⟨⟨⟨-, hab, -⟩, -⟩, ⟨-, hcd, -⟩, -⟩, rfl, h₁', h₂'⟩, hac, hbd⟩ := hx
    simp only [mem_coe, mem_product, supp, mem_filter, mem_univ, true_and, ← h₁', ← h₂']
    constructor
    · simp [Pi.single_apply, hab, hac]
      grind
    · simp [Pi.single_apply, hbd, Ne.symm hab]
      grind
  · rintro ⟨⟨s, a, b⟩, ⟨s', c, d⟩⟩ hx ⟨⟨r, a', b'⟩, ⟨r', c', d'⟩⟩ hx' heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    simp only [F, coe_filter, Set.mem_ofPred_eq, mem_commonPairs, mem_sparseTriples] at hx hx'
    obtain ⟨⟨⟨-, ⟨-, hcd, -⟩, -⟩, rfl, h₁', h₂'⟩, -⟩ := hx
    obtain ⟨⟨-, rfl, h₁'', h₂''⟩, -⟩ := hx'
    obtain rfl : s = r := by linear_combination h₁' - h₁''
    obtain ⟨rfl, rfl⟩ := (single_sub_single_eq_iff (k := c') (l := d') hcd).1
      (by linear_combination h₂' - h₂'')
    rfl

/-- **Codegree bound.** Two distinct points `s₁` and `s₂` have at most `2 * t + 16` common
neighbors `s` such that both `(s, s₁)` and `(s, s₂)` come from sparse triples. -/
lemma card_commonPairs_le {s₁ s₂ : ι → ℤ} (h : s₁ ≠ s₂) :
    #(commonPairs S t s₁ s₂) ≤ 2 * t + 16 := by
  refine (card_le_card (t := {x ∈ commonPairs S t s₁ s₂ | x.1.2.1 = x.2.2.1} ∪
    ({x ∈ commonPairs S t s₁ s₂ | x.1.2.2 = x.2.2.2} ∪
      {x ∈ commonPairs S t s₁ s₂ | x.1.2.1 ≠ x.2.2.1 ∧ x.1.2.2 ≠ x.2.2.2})) ?_).trans ?_
  · intro x hx
    simp only [mem_union, mem_filter]
    tauto
  · refine (card_union_le _ _).trans ?_
    have := card_filter_commonPairs_fst_le (S := S) (t := t) h
    have := card_filter_commonPairs_snd_le (S := S) (t := t) h
    have := card_filter_commonPairs_ne_le (S := S) (t := t) (s₁ := s₁) (s₂ := s₂)
    have := card_union_le {x ∈ commonPairs S t s₁ s₂ | x.1.2.2 = x.2.2.2}
      {x ∈ commonPairs S t s₁ s₂ | x.1.2.1 ≠ x.2.2.1 ∧ x.1.2.2 ≠ x.2.2.2}
    grind

lemma card_sparseTriples_eq_sum :
    #(sparseTriples S t) = ∑ s ∈ S, #{p ∈ sparseTriples S t | p.1 = s} := by
  apply card_eq_sum_card_fiberwise
  rintro ⟨s, i, j⟩ h
  exact (mem_sparseTriples.1 h).1.1

lemma sum_sq_card_eq :
    ∑ s ∈ S, #{p ∈ sparseTriples S t | p.1 = s} ^ 2 =
      #{x ∈ sparseTriples S t ×ˢ sparseTriples S t | x.1.1 = x.2.1} := by
  rw [card_eq_sum_card_fiberwise (f := fun x ↦ x.1.1) (t := S)]
  · apply sum_congr rfl
    intro s _
    rw [sq, ← card_product]
    congr 1
    ext ⟨p, q⟩
    simp only [mem_product, mem_filter]
    grind
  · rintro ⟨⟨s, i, j⟩, q⟩ h
    exact (mem_sparseTriples.1 (mem_product.1 (mem_filter.1 h).1).1).1.1

lemma card_filter_fst_eq_le :
    #{x ∈ sparseTriples S t ×ˢ sparseTriples S t | x.1.1 = x.2.1} ≤
      #(sparseTriples S t) + (2 * t + 16) * #S.offDiag := by
  set W := ({x ∈ sparseTriples S t ×ˢ sparseTriples S t | x.1.1 = x.2.1} : Finset _)
  have hne : ∀ x ∈ ({x ∈ W | ¬x.1 = x.2} : Finset _),
      x.1.1 + Pi.single x.1.2.1 1 - Pi.single x.1.2.2 1 ≠
        x.2.1 + Pi.single x.2.2.1 1 - Pi.single x.2.2.2 1 := by
    rintro ⟨⟨s, a, b⟩, ⟨s', c, d⟩⟩ hx heq
    simp only [W, mem_filter, mem_product, mem_sparseTriples] at hx
    obtain ⟨⟨⟨⟨⟨-, hab, -⟩, -⟩, -⟩, rfl⟩, hne⟩ := hx
    rw [add_sub_assoc, add_sub_assoc] at heq
    obtain ⟨rfl, rfl⟩ := (single_sub_single_eq_iff hab).1 (add_left_cancel heq)
    exact hne rfl
  rw [← card_filter_add_card_filter_not (s := W) (fun x ↦ x.1 = x.2)]
  gcongr
  · refine card_le_card_of_injOn (fun x ↦ x.1) ?_ ?_
    · intro x hx
      exact (mem_product.1 (mem_filter.1 (mem_filter.1 hx).1).1).1
    · intro x hx y hy hxy
      rw [coe_filter, Set.mem_ofPred_eq] at hx hy
      rw [Prod.ext_iff]
      exact ⟨hxy, hx.2 ▸ hy.2 ▸ hxy⟩
  · refine (card_le_mul_card_image (f := fun x ↦ (x.1.1 + Pi.single x.1.2.1 1 -
      Pi.single x.1.2.2 1, x.2.1 + Pi.single x.2.2.1 1 - Pi.single x.2.2.2 1)) _ (2 * t + 16)
      ?_).trans
      (Nat.mul_le_mul_left _ (card_le_card (t := S.offDiag) ?_))
    · intro b hb
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hb
      refine (card_le_card ?_).trans (card_commonPairs_le (S := S) (t := t) (hne x hx))
      intro y hy
      simp only [W, mem_filter] at hy
      simp only [commonPairs, mem_filter]
      exact ⟨hy.1.1.1, hy.1.1.2, Prod.ext_iff.1 hy.2⟩
    · intro b hb
      obtain ⟨⟨⟨s, a, c⟩, ⟨s', a', c'⟩⟩, hx, rfl⟩ := mem_image.1 hb
      have := hne _ hx
      simp only [W, mem_filter, mem_product, mem_sparseTriples] at hx
      obtain ⟨⟨⟨⟨⟨-, -, h₁⟩, -⟩, ⟨-, -, h₂⟩, -⟩, -⟩, -⟩ := hx
      exact mem_offDiag.2 ⟨h₁, h₂, this⟩

omit [Fintype ι] [DecidableEq ι] in
lemma le_add_mul_sqrt_of_sq_le_mul_add {x N K : ℝ} (hN : 0 ≤ N) (hK : 0 ≤ K)
    (h : x ^ 2 ≤ N * (x + K * N ^ 2)) : x ≤ N + N * √(N * K) := by
  have hr := Real.sq_sqrt (mul_nonneg hN hK)
  have hr0 := Real.sqrt_nonneg (N * K)
  by_contra hx
  push Not at hx
  have ha : 0 ≤ N * √(N * K) := by positivity
  nlinarith [mul_pos (by linarith : 0 < x - N * √(N * K)) (by linarith : 0 < x - N),
    mul_nonneg ha (by linarith : 0 ≤ x - N - N * √(N * K))]

/-- The number of sparse triples is at most `N + N * √(N * (2 * t + 16))` for `N = #S`. -/
lemma card_sparseTriples_le :
    #(sparseTriples S t) ≤ #S + #S * √(#S * (2 * t + 16)) := by
  apply le_add_mul_sqrt_of_sq_le_mul_add (by positivity) (by positivity)
  have h := sq_sum_le_card_mul_sum_sq (s := S) (f := fun s ↦ #{p ∈ sparseTriples S t | p.1 = s})
  rw [← card_sparseTriples_eq_sum, sum_sq_card_eq] at h
  have : (#(sparseTriples S t) : ℝ) ^ 2 ≤
      #S * (#(sparseTriples S t) + (2 * t + 16) * #S.offDiag) := by
    exact_mod_cast h.trans (Nat.mul_le_mul_left _ card_filter_fst_eq_le)
  refine this.trans ?_
  gcongr
  exact_mod_cast card_offDiag_le_sq S

end IndepNumSparserRandomCayleyGraphs
