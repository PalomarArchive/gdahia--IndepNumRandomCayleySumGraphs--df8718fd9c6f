/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import CountingSetsWithSmallSumset.RestrictedSumset
public import Mathlib.Data.Finset.Powerset
import IndepNumSparserRandomCayleyGraphs.Analysis.Choose
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Ring.RingNF

/-!
# Weak Sidon sets

A `k`-set is a weak Sidon set if its restricted sumset has the largest possible size `k.choose 2`,
that is, if its sums of distinct pairs are distinct. A `k`-set that is not a weak Sidon set contains
four distinct elements `a`, `b`, `c` and `a + b - c`, so it is the union of such a set and a
`(k - 4)`-set. Hence at least half of the `k`-subsets of `G` are weak Sidon sets if
`32 * k ^ 4 ≤ Fintype.card G` and `2 * k ≤ Fintype.card G` (Lemma 9.2 of Campos, Dahia and
Marciano).

## Main definitions

* `weakSidonSets G k`: the `k`-subsets of `G` whose restricted sumset has `k.choose 2` elements.

## Main statements

* `exists_card_eq_four_subset_of_card_restrictedSumset_ne`: a set that is not a weak Sidon set
  contains four distinct elements `a`, `b`, `c` and `a + b - c`.
* `choose_le_two_mul_card_weakSidonSets`: Lemma 9.2.
-/

public section

open Finset CountingSetsWithSmallSumset

namespace IndepNumSparserRandomCayleyGraphs

variable {G : Type*} [DecidableEq G]

/-- The `k`-subsets of `G` whose restricted sumset has the largest possible size `k.choose 2`, that
is, whose sums of distinct pairs are distinct. -/
def weakSidonSets (G : Type*) [Fintype G] [DecidableEq G] [Add G] (k : ℕ) : Finset (Finset G) :=
  {X ∈ powersetCard k univ | #(restrictedSumset X) = k.choose 2}

/-- The weak Sidon `k`-sets are the `k`-sets whose restricted sumset has `k.choose 2` elements. -/
@[simp]
lemma mem_weakSidonSets [Fintype G] [Add G] {k : ℕ} {X : Finset G} :
    X ∈ weakSidonSets G k ↔ #X = k ∧ #(restrictedSumset X) = k.choose 2 := by
  simp [weakSidonSets]

/-- The restricted sumset of `X` is the image of the `2`-subsets of `X` under the sum. -/
private lemma restrictedSumset_eq_image_powersetCard [AddCommMonoid G] (X : Finset G) :
    restrictedSumset X = (powersetCard 2 X).image fun P ↦ ∑ x ∈ P, x := by
  ext z
  simp only [mem_restrictedSumset, mem_image, mem_powersetCard, card_eq_two]
  constructor
  · rintro ⟨a, ha, b, hb, hab, rfl⟩
    exact ⟨{a, b}, ⟨by simp [insert_subset_iff, ha, hb], a, b, hab, rfl⟩, sum_pair hab⟩
  · rintro ⟨P, ⟨hP, a, b, hab, rfl⟩, rfl⟩
    exact ⟨a, hP (by simp), b, hP (by simp), hab, (sum_pair (f := fun x ↦ x) hab).symm⟩

/-- If the restricted sumset of `X` has fewer than `(#X).choose 2` elements, then `X` contains four
distinct elements `a`, `b`, `c` and `a + b - c`. -/
lemma exists_card_eq_four_subset_of_card_restrictedSumset_ne [AddCommGroup G] {X : Finset G}
    (hX : #(restrictedSumset X) ≠ (#X).choose 2) :
    ∃ a b c : G, #{a, b, c, a + b - c} = 4 ∧ {a, b, c, a + b - c} ⊆ X := by
  rw [restrictedSumset_eq_image_powersetCard, ← card_powersetCard] at hX
  have : ¬Set.InjOn (fun P ↦ ∑ x ∈ P, x) (powersetCard 2 X : Set (Finset G)) :=
    mt card_image_of_injOn hX
  simp only [Set.InjOn, not_forall, mem_coe, mem_powersetCard, card_eq_two] at this
  obtain ⟨-, ⟨hPX, a, b, hab, rfl⟩, -, ⟨hQX, c, e, hce, rfl⟩, hsum, hPQ⟩ := this
  rw [sum_pair hab, sum_pair hce] at hsum
  obtain rfl := eq_sub_of_add_eq' hsum.symm
  have hac : a ≠ c := by
    rintro rfl
    exact hPQ (by simp)
  have hbc : b ≠ c := by
    rintro rfl
    exact hPQ (by grind [pair_comm])
  refine ⟨a, b, c, ?_, insert_subset (hPX (by simp)) (insert_subset (hPX (by simp)) hQX)⟩
  rw [card_insert_of_notMem, card_insert_of_notMem, card_pair hce] <;>
    grind [sub_eq_iff_eq_add, add_comm, add_left_cancel_iff, add_right_cancel_iff]

variable [Fintype G]

/-- The weak Sidon `k`-sets are `k`-sets. -/
private lemma weakSidonSets_subset_powersetCard [Add G] (k : ℕ) :
    weakSidonSets G k ⊆ powersetCard k univ :=
  filter_subset _ _

/-- At most `Fintype.card G ^ 3 * (Fintype.card G).choose (k - 4)` many `k`-sets are not weak Sidon
sets: each is the union of some `{a, b, c, a + b - c}` and a `(k - 4)`-set. -/
private lemma card_powersetCard_sdiff_weakSidonSets_le [AddCommGroup G] (k : ℕ) :
    #(powersetCard k univ \ weakSidonSets G k) ≤
      Fintype.card G ^ 3 * (Fintype.card G).choose (k - 4) := by
  calc #(powersetCard k univ \ weakSidonSets G k)
      ≤ #((univ : Finset (G × G × G)).biUnion fun (a, b, c) ↦ (powersetCard (k - 4) univ).image
          ({a, b, c, a + b - c} ∪ ·)) := by
        refine card_le_card ?_
        intro X hX
        obtain ⟨hXk, hX⟩ := mem_sdiff.1 hX
        obtain ⟨-, hXk⟩ := mem_powersetCard.1 hXk
        obtain ⟨a, b, c, h4, hT⟩ := exists_card_eq_four_subset_of_card_restrictedSumset_ne
          (fun h ↦ hX (mem_weakSidonSets.2 ⟨hXk, hXk ▸ h⟩))
        simp only [mem_biUnion, mem_univ, true_and, mem_image, mem_powersetCard, Prod.exists]
        exact ⟨a, b, c, X \ {a, b, c, a + b - c},
          ⟨subset_univ _, by grind [card_sdiff_of_subset hT]⟩, union_sdiff_of_subset hT⟩
    _ ≤ #(univ : Finset (G × G × G)) * (Fintype.card G).choose (k - 4) := by
        refine card_biUnion_le_card_mul _ _ _ ?_
        intro t _
        grw [card_image_le, card_powersetCard, card_univ]
    _ = _ := by
        rw [card_univ, Fintype.card_prod, Fintype.card_prod]
        ring

/-- The number of `k`-sets that are not weak Sidon sets, times `(Fintype.card G - k) ^ 4`, is at
most `Fintype.card G ^ 3 * k ^ 4 * (Fintype.card G).choose k`. -/
private lemma sub_pow_mul_card_powersetCard_sdiff_weakSidonSets_le [AddCommGroup G] (k : ℕ) :
    (Fintype.card G - k) ^ 4 * #(powersetCard k univ \ weakSidonSets G k) ≤
      Fintype.card G ^ 3 * k ^ 4 * (Fintype.card G).choose k := by
  by_cases hk : 4 ≤ k
  · grw [card_powersetCard_sdiff_weakSidonSets_le k, mul_left_comm, sub_pow_mul_choose_sub_le hk,
      mul_assoc]
  · rw [sdiff_eq_empty_iff_subset.2, card_empty, mul_zero]
    · exact Nat.zero_le _
    intro X hX
    obtain ⟨-, hXk⟩ := mem_powersetCard.1 hX
    by_contra hne
    obtain ⟨a, b, c, h4, hT⟩ := exists_card_eq_four_subset_of_card_restrictedSumset_ne
      (fun h ↦ hne (mem_weakSidonSets.2 ⟨hXk, hXk ▸ h⟩))
    grind [card_le_card hT]

/-- **Lemma 9.2**. If `32 * k ^ 4 ≤ Fintype.card G` and `2 * k ≤ Fintype.card G`, then at least half
of the `k`-subsets of `G` are weak Sidon sets. -/
lemma choose_le_two_mul_card_weakSidonSets [AddCommGroup G] {k : ℕ}
    (hk₄ : 32 * k ^ 4 ≤ Fintype.card G) (hk : 2 * k ≤ Fintype.card G) :
    (Fintype.card G).choose k ≤ 2 * #(weakSidonSets G k) := by
  set n := Fintype.card G
  set N := #(powersetCard k univ \ weakSidonSets G k)
  have hN : n ^ 4 * (2 * N) ≤ n ^ 4 * n.choose k := by
    calc n ^ 4 * (2 * N) ≤ 32 * ((n - k) ^ 4 * N) := by
          nlinarith [Nat.pow_le_pow_left (by grind : n ≤ 2 * (n - k)) 4]
      _ ≤ 32 * (n ^ 3 * k ^ 4 * n.choose k) := by
          grw [sub_pow_mul_card_powersetCard_sdiff_weakSidonSets_le]
      _ = n ^ 3 * (32 * k ^ 4) * n.choose k := by ring
      _ ≤ n ^ 3 * n * n.choose k := by grw [hk₄]
      _ = n ^ 4 * n.choose k := by ring
  grind [card_sdiff_of_subset (weakSidonSets_subset_powersetCard k), card_powersetCard, card_univ,
    card_le_card (weakSidonSets_subset_powersetCard (G := G) k),
    Nat.le_of_mul_le_mul_left hN (pow_pos Fintype.card_pos 4)]

end IndepNumSparserRandomCayleyGraphs
