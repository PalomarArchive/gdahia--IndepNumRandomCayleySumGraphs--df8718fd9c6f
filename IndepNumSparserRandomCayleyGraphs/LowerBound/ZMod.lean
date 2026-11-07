/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import IndepNumSparserRandomCayleyGraphs.Probability.RandomSet
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Choose.Cast

/-!
# The lower bound for the independence number

Theorem 9.1 of Campos, Dahia and Marciano: if `exp (10 ^ 4 / (min ε 1 ^ 2 * min η 1)) ≤ n` and
`(log n)⁻¹ ≤ p ≤ 1 / 2`, then the Cayley sum graph of a `p`-random subset of `ZMod n` has
independence number at least `(2 - ε) * logb (1 / (1 - p)) n` with probability at least `1 - η`.
The proof is a second moment computation for the number of independent `k`-sets whose restricted
sumset has `k.choose 2` elements (weak Sidon sets), written as finite sums of the weights
`setWeight p A` over a finite abelian group.

For weak Sidon `k`-sets `X` and `Y`, the sums of distinct pairs of `Y` that lie in the restricted
sumset `S` of `X` are the edges of the Cayley sum graph of `S` on `Y`, so there are at most
`k * (k - t) / 2` of them, where `t` is the least size of a dominating set `D` of that graph
(Lemma 9.4). The set `Y` is determined by `D` and the `(k - t)`-set `Y \ D ⊆ S - D`, which
bounds the number of such `Y` (Lemma 9.3). Since at least half of the `k`-sets are weak Sidon
sets (Lemma 9.2), the second moment method applies with `k = ⌈(2 - ε) * logb (1 / (1 - p)) n⌉₊`.

## Main definitions

* `sumDomNum S Y`: the least size of a subset `D ⊆ Y` such that every `y ∈ Y \ D` has
  `y + d ∈ S` for some `d ∈ D`.
* `weakSidonSets G k`: the `k`-subsets of `G` whose restricted sumset has `k.choose 2` elements.

## Main statements

* `sum_setWeight_forall_not_disjoint_mul_sq_le`: the second moment method for the events that
  the random set misses given finite sets.
* `two_mul_card_inter_restrictedSumset_le`: Lemma 9.4.
* `choose_le_two_mul_card_weakSidonSets`: Lemma 9.2.
* `setBernoulli_real_indepNum_lt_le`: the second moment bound in a finite abelian group.
* `setBernoulli_real_indepNum_lt_mul_logb_le`: Theorem 9.1 for `(log n)⁻¹ ≤ p ≤ 1 / 2`.
* `setBernoulli_real_indepNum_lt_mul_logb_le_of_rpow_neg_le`: Theorem 9.1 for
  `n ^ (-(min ε 1 / 40)) ≤ p ≤ 1 / 2`.
-/

@[expose] public section

open Finset Real ProbabilityTheory unitInterval CountingSetsWithSmallSumset

namespace IndepNumSparserRandomCayleyGraphs

section SecondMoment

variable {α ι : Type*} [Fintype α]

/-- **Chebyshev's inequality** for the weights `setWeight p`: the weight of the sets `A` with
`f A = 0` times the square of the mean of `f` is at most the variance of `f`. -/
lemma sum_setWeight_filter_eq_zero_mul_sq_le (p : I) (f : Finset α → ℝ) :
    (∑ A with f A = 0, setWeight p A) * (∑ A, setWeight p A * f A) ^ 2 ≤
      ∑ A, setWeight p A * f A ^ 2 - (∑ A, setWeight p A * f A) ^ 2 := by
  set E := ∑ A, setWeight p A * f A
  have key : ∑ A, setWeight p A * (f A - E) ^ 2 = ∑ A, setWeight p A * f A ^ 2 - E ^ 2 := by
    rw [sum_congr rfl fun A _ ↦ (by ring : setWeight p A * (f A - E) ^ 2 =
      setWeight p A * f A ^ 2 - 2 * E * (setWeight p A * f A) + E ^ 2 * setWeight p A),
      sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, sum_setWeight]
    ring
  rw [← key, sum_mul]
  refine (sum_le_sum fun A hA ↦ ?_).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun A _ _ ↦ ?_)
  · rw [(mem_filter.1 hA).2]
    simp
  · exact mul_nonneg (setWeight_nonneg p A) (sq_nonneg _)

variable [DecidableEq α]

/-- The random set misses `T i` for `∑ i ∈ s, (1 - p) ^ #(T i)` indices `i ∈ s` on average. -/
lemma sum_setWeight_mul_sum_ite_disjoint (p : I) (s : Finset ι) (T : ι → Finset α) :
    ∑ A, setWeight p A * ∑ i ∈ s, (if Disjoint A (T i) then (1 : ℝ) else 0) =
      ∑ i ∈ s, (1 - p : ℝ) ^ #(T i) := by
  simp_rw [mul_sum, mul_ite, mul_one, mul_zero]
  rw [sum_comm]
  exact sum_congr rfl fun i _ ↦ by rw [← sum_filter, sum_setWeight_disjoint]

/-- The second moment of the number of indices `i ∈ s` such that the random set misses `T i`. -/
lemma sum_setWeight_mul_sum_ite_disjoint_sq (p : I) (s : Finset ι) (T : ι → Finset α) :
    ∑ A, setWeight p A * (∑ i ∈ s, (if Disjoint A (T i) then (1 : ℝ) else 0)) ^ 2 =
      ∑ i ∈ s, ∑ j ∈ s, (1 - p : ℝ) ^ #(T i ∪ T j) := by
  simp_rw [sq, sum_mul_sum, ite_zero_mul_ite_zero, mul_one, ← disjoint_union_right, mul_sum,
    mul_ite, mul_one, mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ ↦ by rw [← sum_filter, sum_setWeight_disjoint]

/-- **The second moment method**. The random set meets every `T i`, `i ∈ s`, with probability at
most `(μ + Δ) / μ ^ 2`, where `μ = ∑ i ∈ s, (1 - p) ^ #(T i)` and `Δ` is the sum of
`(1 - p) ^ #(T i ∪ T j)` over the pairs of intersecting `T i` and `T j`. -/
lemma sum_setWeight_forall_not_disjoint_mul_sq_le (p : I) (s : Finset ι) (T : ι → Finset α) :
    (∑ A with ∀ i ∈ s, ¬Disjoint A (T i), setWeight p A) * (∑ i ∈ s, (1 - p : ℝ) ^ #(T i)) ^ 2 ≤
      ∑ i ∈ s, (1 - p : ℝ) ^ #(T i) +
        ∑ i ∈ s, ∑ j ∈ s with ¬Disjoint (T i) (T j), (1 - p : ℝ) ^ #(T i ∪ T j) := by
  classical
  have hq : (0 : ℝ) ≤ 1 - p := by linarith [p.2.2]
  have h := sum_setWeight_filter_eq_zero_mul_sq_le p
    fun A ↦ ∑ i ∈ s, (if Disjoint A (T i) then (1 : ℝ) else 0)
  have hf : (univ.filter fun A ↦ (∑ i ∈ s, if Disjoint A (T i) then (1 : ℝ) else 0) = 0) =
      univ.filter fun A ↦ ∀ i ∈ s, ¬Disjoint A (T i) :=
    filter_congr fun A _ ↦ by simp
  rw [sum_setWeight_mul_sum_ite_disjoint, sum_setWeight_mul_sum_ite_disjoint_sq, hf] at h
  refine h.trans ?_
  rw [sq, sum_mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_le_sum fun i hi ↦ ?_
  rw [← sum_sub_distrib, sum_filter]
  calc ∑ j ∈ s, ((1 - p : ℝ) ^ #(T i ∪ T j) - (1 - p) ^ #(T i) * (1 - p) ^ #(T j))
      ≤ ∑ j ∈ s, ((if i = j then (1 - p : ℝ) ^ #(T i) else 0) +
        if ¬Disjoint (T i) (T j) then (1 - p : ℝ) ^ #(T i ∪ T j) else 0) := by
        refine sum_le_sum fun j _ ↦ ?_
        by_cases hij : i = j
        · subst hij
          simp only [union_self, ite_true]
          have : (0 : ℝ) ≤ (1 - p) ^ #(T i) * (1 - p) ^ #(T i) := by positivity
          split_ifs <;> linarith [pow_nonneg hq #(T i)]
        · by_cases hd : Disjoint (T i) (T j)
          · simp [hij, hd, card_union_of_disjoint hd, pow_add]
          · simp only [hij, hd, ite_false, ite_true, not_false_eq_true, zero_add]
            have : (0 : ℝ) ≤ (1 - p) ^ #(T i) * (1 - p) ^ #(T j) := by positivity
            linarith
    _ = _ := by simp [sum_add_distrib, sum_ite_eq, hi]

end SecondMoment

section Domination

open scoped Pointwise

variable {G : Type*}

/-- `D ⊆ Y` dominates `Y` with respect to `S` if every `y ∈ Y \ D` has `y + d ∈ S` for some
`d ∈ D`: it is a dominating set of the Cayley sum graph of `S` restricted to `Y`. -/
def SumDominates [Add G] (S D Y : Finset G) : Prop :=
  D ⊆ Y ∧ ∀ y ∈ Y, y ∉ D → ∃ d ∈ D, y + d ∈ S

/-- The least size of a subset of `Y` that dominates `Y` with respect to `S`. -/
noncomputable def sumDomNum [Add G] (S Y : Finset G) : ℕ :=
  sInf {m | ∃ D, SumDominates S D Y ∧ #D = m}

lemma sumDominates_self [Add G] (S Y : Finset G) : SumDominates S Y Y :=
  ⟨Subset.rfl, fun _ hy hy' ↦ (hy' hy).elim⟩

lemma sumDomNum_le [Add G] {S D Y : Finset G} (h : SumDominates S D Y) : sumDomNum S Y ≤ #D :=
  Nat.sInf_le ⟨D, h, rfl⟩

lemma exists_sumDominates_card_eq_sumDomNum [Add G] (S Y : Finset G) :
    ∃ D, SumDominates S D Y ∧ #D = sumDomNum S Y :=
  Nat.sInf_mem (s := {m | ∃ D, SumDominates S D Y ∧ #D = m}) ⟨#Y, Y, sumDominates_self S Y, rfl⟩

variable [DecidableEq G]

/-- A vertex `v ∈ Y` has at most `#Y - sumDomNum S Y` neighbors in `Y`, since the non-neighbors
of `v` dominate `Y`. -/
lemma card_filter_add_mem_le [AddCommMagma G] (S : Finset G) {Y : Finset G} {v : G}
    (hv : v ∈ Y) : #{y ∈ Y | v ≠ y ∧ v + y ∈ S} ≤ #Y - sumDomNum S Y := by
  have h : SumDominates S (Y \ {y ∈ Y | v ≠ y ∧ v + y ∈ S}) Y := by
    refine ⟨sdiff_subset, fun y hy hy' ↦ ⟨v, by simp [hv], ?_⟩⟩
    obtain ⟨-, h⟩ : v ≠ y ∧ v + y ∈ S := by simpa [hy] using hy'
    rwa [add_comm]
  have := sumDomNum_le h
  rw [card_sdiff_of_subset (filter_subset _ _)] at this
  have := card_le_card (filter_subset (fun y ↦ v ≠ y ∧ v + y ∈ S) Y)
  grind

/-- **Lemma 9.4**. The sums of distinct pairs of `Y` that lie in `S` are at most
`#Y * (#Y - sumDomNum S Y) / 2` many. -/
lemma two_mul_card_inter_restrictedSumset_le [AddCommMagma G] (S Y : Finset G) :
    2 * #(S ∩ restrictedSumset Y) ≤ #Y * (#Y - sumDomNum S Y) := by
  calc 2 * #(S ∩ restrictedSumset Y)
      ≤ #{x ∈ Y ×ˢ Y | x.1 ≠ x.2 ∧ x.1 + x.2 ∈ S} := by
        refine mul_card_image_le_card_of_maps_to (f := fun x ↦ x.1 + x.2) ?_ 2 ?_
        · intro x hx
          obtain ⟨hx, hne, hS⟩ := mem_filter.1 hx
          obtain ⟨h₁, h₂⟩ := mem_product.1 hx
          exact mem_inter.2 ⟨hS, mem_restrictedSumset.2 ⟨_, h₁, _, h₂, hne, rfl⟩⟩
        · intro z hz
          obtain ⟨hS, hz⟩ := mem_inter.1 hz
          obtain ⟨a, ha, b, hb, hab, rfl⟩ := mem_restrictedSumset.1 hz
          rw [← card_pair (by simp [hab] : (a, b) ≠ (b, a))]
          refine card_le_card ?_
          simp [insert_subset_iff, ha, hb, hab, hab.symm, hS, add_comm b a]
    _ = ∑ v ∈ Y, #{y ∈ Y | v ≠ y ∧ v + y ∈ S} := by simp only [card_filter, sum_product]
    _ ≤ ∑ _v ∈ Y, (#Y - sumDomNum S Y) := sum_le_sum fun v hv ↦ card_filter_add_mem_le S hv
    _ = _ := by rw [sum_const, smul_eq_mul]

lemma sumDomNum_lt_card [AddCommMagma G] {S Y : Finset G}
    (h : ¬Disjoint S (restrictedSumset Y)) : sumDomNum S Y < #Y := by
  have := two_mul_card_inter_restrictedSumset_le S Y
  have := card_pos.2 (not_disjoint_iff_nonempty_inter.1 h)
  by_contra! hc
  have : #Y - sumDomNum S Y = 0 := by grind
  simp_all

omit [DecidableEq G] in
/-- The `k`-sets `Y` with `sumDomNum S Y = k - s` are at most
`(card G).choose (k - s) * (#S * k) ^ s` many: such a `Y` is a dominating set `D` of size `k - s`
together with an `s`-subset of `S - D`. -/
lemma card_filter_sumDomNum_eq_le [Fintype G] [AddCommGroup G] (S : Finset G) {k s : ℕ}
    (hs : s ≤ k) :
    #{Y : Finset G | #Y = k ∧ sumDomNum S Y = k - s} ≤
      (Fintype.card G).choose (k - s) * (#S * k) ^ s := by
  classical
  calc #{Y : Finset G | #Y = k ∧ sumDomNum S Y = k - s}
      ≤ #((powersetCard (k - s) univ).biUnion
          fun D ↦ (powersetCard s (S - D)).image (D ∪ ·)) := by
        refine card_le_card fun Y hY ↦ ?_
        obtain ⟨hYk, hYt⟩ := (mem_filter.1 hY).2
        obtain ⟨D, ⟨hDY, hdom⟩, hD⟩ := exists_sumDominates_card_eq_sumDomNum S Y
        simp only [mem_biUnion, mem_image, mem_powersetCard]
        refine ⟨D, ⟨subset_univ _, by grind⟩, Y \ D, ⟨fun y hy ↦ ?_, ?_⟩,
          union_sdiff_of_subset hDY⟩
        · obtain ⟨hyY, hyD⟩ := mem_sdiff.1 hy
          obtain ⟨d, hd, hyd⟩ := hdom y hyY hyD
          exact mem_sub.2 ⟨y + d, hyd, d, hd, add_sub_cancel_right y d⟩
        · grind [card_sdiff_of_subset hDY]
    _ ≤ ∑ D ∈ powersetCard (k - s) univ, #((powersetCard s (S - D)).image (D ∪ ·)) :=
        card_biUnion_le
    _ ≤ ∑ _D ∈ powersetCard (k - s) (univ : Finset G), (#S * k) ^ s := by
        refine sum_le_sum fun D hD ↦ card_image_le.trans ?_
        rw [card_powersetCard]
        refine (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (card_sub_le.trans ?_) _)
        exact Nat.mul_le_mul_left _ ((mem_powersetCard.1 hD).2.le.trans (Nat.sub_le _ _))
    _ = _ := by rw [sum_const, card_powersetCard, card_univ, smul_eq_mul]

end Domination

section Binomial

/-- `(n - k) ^ s * n.choose (k - s) ≤ k ^ s * n.choose k`: lowering the size of a set by one
divides the number of choices by at least `(n - k) / k`. -/
lemma sub_pow_mul_choose_sub_le {n k s : ℕ} (hs : s ≤ k) :
    (n - k) ^ s * n.choose (k - s) ≤ k ^ s * n.choose k := by
  induction s with
  | zero => simp
  | succ s ih =>
    have key : (n - k) * n.choose (k - (s + 1)) ≤ k * n.choose (k - s) := by
      have h := Nat.choose_succ_right_eq n (k - (s + 1))
      rw [(by omega : k - (s + 1) + 1 = k - s)] at h
      calc (n - k) * n.choose (k - (s + 1)) ≤ (n - (k - (s + 1))) * n.choose (k - (s + 1)) :=
            Nat.mul_le_mul_right _ (by omega)
        _ = n.choose (k - s) * (k - s) := by rw [h, mul_comm]
        _ ≤ k * n.choose (k - s) := by rw [mul_comm]; exact Nat.mul_le_mul_right _ (by omega)
    calc (n - k) ^ (s + 1) * n.choose (k - (s + 1))
        = (n - k) ^ s * ((n - k) * n.choose (k - (s + 1))) := by ring
      _ ≤ (n - k) ^ s * (k * n.choose (k - s)) := Nat.mul_le_mul_left _ key
      _ = k * ((n - k) ^ s * n.choose (k - s)) := by ring
      _ ≤ k * (k ^ s * n.choose k) := Nat.mul_le_mul_left _ (ih (by omega))
      _ = k ^ (s + 1) * n.choose k := by ring

end Binomial

section WeakSidon

variable {G : Type*} [DecidableEq G]

/-- The `k`-subsets of `G` whose restricted sumset has the largest possible size `k.choose 2`, that
is, whose sums of distinct pairs are distinct. -/
def weakSidonSets (G : Type*) [Fintype G] [DecidableEq G] [Add G] (k : ℕ) :
    Finset (Finset G) :=
  {X ∈ powersetCard k univ | #(restrictedSumset X) = k.choose 2}

lemma restrictedSumset_eq_image_powersetCard [AddCommMonoid G] (X : Finset G) :
    restrictedSumset X = (powersetCard 2 X).image fun P ↦ ∑ x ∈ P, x := by
  ext z
  simp only [mem_restrictedSumset, mem_image, mem_powersetCard, card_eq_two]
  constructor
  · rintro ⟨a, ha, b, hb, hab, rfl⟩
    exact ⟨{a, b}, ⟨by simp [insert_subset_iff, ha, hb], a, b, hab, rfl⟩, sum_pair hab⟩
  · rintro ⟨P, ⟨hP, a, b, hab, rfl⟩, rfl⟩
    exact ⟨a, hP (by simp), b, hP (by simp), hab, (sum_pair (f := fun x ↦ x) hab).symm⟩

/-- If the restricted sumset of `X` has fewer than `(#X).choose 2` elements, then `X` contains
four distinct elements `a, b, c, a + b - c`. -/
lemma exists_card_eq_four_subset_of_card_restrictedSumset_ne [AddCommGroup G] {X : Finset G}
    (hX : #(restrictedSumset X) ≠ (#X).choose 2) :
    ∃ a b c : G, #{a, b, c, a + b - c} = 4 ∧ {a, b, c, a + b - c} ⊆ X := by
  rw [restrictedSumset_eq_image_powersetCard, ← card_powersetCard] at hX
  have : ¬Set.InjOn (fun P ↦ ∑ x ∈ P, x) (powersetCard 2 X : Set (Finset G)) :=
    fun h ↦ hX (card_image_of_injOn h)
  rw [Set.InjOn] at this
  push Not at this
  obtain ⟨P, hP, Q, hQ, hsum, hPQ⟩ := this
  rw [mem_coe, mem_powersetCard, card_eq_two] at hP hQ
  obtain ⟨hPX, a, b, hab, rfl⟩ := hP
  obtain ⟨hQX, c, e, hce, rfl⟩ := hQ
  rw [sum_pair hab, sum_pair hce] at hsum
  have he : a + b - c = e := by rw [hsum]; abel
  refine ⟨a, b, c, ?_, ?_⟩
  · rw [he]
    have hac : a ≠ c := by rintro rfl; exact hPQ (by rw [add_left_cancel hsum])
    have hae : a ≠ e := by
      rintro rfl
      rw [add_comm c a, add_right_inj] at hsum
      exact hPQ (by rw [hsum, pair_comm])
    have hbc : b ≠ c := by
      rintro rfl
      rw [add_comm a b, add_right_inj] at hsum
      exact hPQ (by rw [hsum, pair_comm])
    have hbe : b ≠ e := by rintro rfl; exact hPQ (by rw [add_right_cancel hsum])
    simp [card_insert_of_notMem, hab, hac, hae, hbc, hbe, hce]
  · rw [he]
    exact insert_subset_iff.2 ⟨hPX (by simp), insert_subset_iff.2 ⟨hPX (by simp),
      insert_subset_iff.2 ⟨hQX (by simp), singleton_subset_iff.2 (hQX (by simp))⟩⟩⟩

variable [Fintype G]

/-- At most `(card G) ^ 3 * (card G).choose (k - 4)` many `k`-sets are not weak Sidon sets: each
is the union of some `{a, b, c, a + b - c}` and a `(k - 4)`-set. -/
lemma card_filter_card_restrictedSumset_ne_le [AddCommGroup G] (k : ℕ) :
    #{X ∈ powersetCard k (univ : Finset G) | #(restrictedSumset X) ≠ k.choose 2} ≤
      Fintype.card G ^ 3 * (Fintype.card G).choose (k - 4) := by
  calc #{X ∈ powersetCard k (univ : Finset G) | #(restrictedSumset X) ≠ k.choose 2}
      ≤ #((univ : Finset (G × G × G)).biUnion fun t ↦ (powersetCard (k - 4) univ).image
          ({t.1, t.2.1, t.2.2, t.1 + t.2.1 - t.2.2} ∪ ·)) := by
        refine card_le_card fun X hX ↦ ?_
        obtain ⟨hXk, hX⟩ := mem_filter.1 hX
        obtain ⟨-, hXk⟩ := mem_powersetCard.1 hXk
        obtain ⟨a, b, c, h4, hT⟩ := exists_card_eq_four_subset_of_card_restrictedSumset_ne
          (hXk ▸ hX)
        simp only [mem_biUnion, mem_univ, true_and, mem_image, mem_powersetCard, Prod.exists]
        exact ⟨a, b, c, X \ {a, b, c, a + b - c},
          ⟨subset_univ _, by rw [card_sdiff_of_subset hT, h4, hXk]⟩, union_sdiff_of_subset hT⟩
    _ ≤ ∑ t : G × G × G, #((powersetCard (k - 4) univ).image
          ({t.1, t.2.1, t.2.2, t.1 + t.2.1 - t.2.2} ∪ ·)) := card_biUnion_le
    _ ≤ ∑ _t : G × G × G, (Fintype.card G).choose (k - 4) :=
        sum_le_sum fun t _ ↦ card_image_le.trans (by rw [card_powersetCard, card_univ])
    _ = _ := by rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_prod, smul_eq_mul]; ring

/-- The number of `k`-sets that are not weak Sidon sets, times `(card G - k) ^ 4`, is at most
`(card G) ^ 3 * k ^ 4 * (card G).choose k`. -/
lemma sub_pow_mul_card_filter_card_restrictedSumset_ne_le [AddCommGroup G] (k : ℕ) :
    (Fintype.card G - k) ^ 4 *
        #{X ∈ powersetCard k (univ : Finset G) | #(restrictedSumset X) ≠ k.choose 2} ≤
      Fintype.card G ^ 3 * k ^ 4 * (Fintype.card G).choose k := by
  by_cases hk : 4 ≤ k
  · calc (Fintype.card G - k) ^ 4 *
          #{X ∈ powersetCard k (univ : Finset G) | #(restrictedSumset X) ≠ k.choose 2}
        ≤ (Fintype.card G - k) ^ 4 * (Fintype.card G ^ 3 * (Fintype.card G).choose (k - 4)) :=
          Nat.mul_le_mul_left _ (card_filter_card_restrictedSumset_ne_le k)
      _ = Fintype.card G ^ 3 * ((Fintype.card G - k) ^ 4 * (Fintype.card G).choose (k - 4)) := by
          ring
      _ ≤ Fintype.card G ^ 3 * (k ^ 4 * (Fintype.card G).choose k) :=
          Nat.mul_le_mul_left _ (sub_pow_mul_choose_sub_le hk)
      _ = _ := by ring
  · have : {X ∈ powersetCard k (univ : Finset G) | #(restrictedSumset X) ≠ k.choose 2} = ∅ := by
      refine filter_eq_empty_iff.2 fun X hX hne ↦ ?_
      obtain ⟨-, hXk⟩ := mem_powersetCard.1 hX
      obtain ⟨a, b, c, h4, hT⟩ := exists_card_eq_four_subset_of_card_restrictedSumset_ne
        (hXk ▸ hne)
      exact hk (h4 ▸ hXk ▸ card_le_card hT)
    simp [this]

/-- **Lemma 9.2**. If `32 * k ^ 4 ≤ card G` and `2 * k ≤ card G`, then at least half of the
`k`-subsets of `G` are weak Sidon sets. -/
lemma choose_le_two_mul_card_weakSidonSets [AddCommGroup G] {k : ℕ}
    (hk₄ : 32 * k ^ 4 ≤ Fintype.card G) (hk : 2 * k ≤ Fintype.card G) :
    (Fintype.card G).choose k ≤ 2 * #(weakSidonSets G k) := by
  have hsplit := card_filter_add_card_filter_not (s := powersetCard k (univ : Finset G))
    fun X ↦ #(restrictedSumset X) = k.choose 2
  simp_rw [← ne_eq] at hsplit
  rw [card_powersetCard, card_univ] at hsplit
  have hbad := sub_pow_mul_card_filter_card_restrictedSumset_ne_le (G := G) k
  have hn : 0 < Fintype.card G := Fintype.card_pos
  set n := Fintype.card G
  set N := #{X ∈ powersetCard k (univ : Finset G) | #(restrictedSumset X) ≠ k.choose 2}
  have h16 : n ^ 4 ≤ 16 * (n - k) ^ 4 := by
    rw [(by norm_num : 16 = 2 ^ 4), ← mul_pow]
    exact Nat.pow_le_pow_left (by omega) 4
  have : n ^ 4 * (2 * N) ≤ n ^ 4 * n.choose k := by
    calc n ^ 4 * (2 * N) ≤ 2 * (16 * (n - k) ^ 4) * N := by nlinarith
      _ = 32 * ((n - k) ^ 4 * N) := by ring
      _ ≤ 32 * (n ^ 3 * k ^ 4 * n.choose k) := Nat.mul_le_mul_left _ hbad
      _ = n ^ 3 * (32 * k ^ 4) * n.choose k := by ring
      _ ≤ n ^ 3 * n * n.choose k := by gcongr
      _ = n ^ 4 * n.choose k := by ring
  have := Nat.le_of_mul_le_mul_left this (by positivity)
  unfold weakSidonSets
  omega

end WeakSidon

section Variance

variable {G : Type*} [DecidableEq G] [AddCommGroup G] {q c : ℝ} {k : ℕ}

/-- If `S` and the restricted sumset `T` of the `k`-set `Y` both have `k.choose 2` elements, then
`q ^ #(S ∪ T) ≤ q ^ (2 * k.choose 2) * c ^ (k * (k - sumDomNum S Y))` whenever `1 ≤ c` and
`1 ≤ q * c ^ 2`, since `#(S ∪ T) = 2 * k.choose 2 - #(S ∩ T)` and Lemma 9.4 bounds `#(S ∩ T)`. -/
lemma pow_card_union_le (hq : 0 < q) (hc : 1 ≤ c) (hqc : 1 ≤ q * c ^ 2) {S Y : Finset G}
    (hS : #S = k.choose 2) (hY : #Y = k) (hY' : #(restrictedSumset Y) = k.choose 2) :
    q ^ #(S ∪ restrictedSumset Y) ≤
      q ^ (2 * k.choose 2) * c ^ (k * (k - sumDomNum S Y)) := by
  have h₁ := card_union_add_card_inter S (restrictedSumset Y)
  have h₂ := two_mul_card_inter_restrictedSumset_le S Y
  rw [hY] at h₂
  calc q ^ #(S ∪ restrictedSumset Y)
      ≤ q ^ #(S ∪ restrictedSumset Y) * (q * c ^ 2) ^ #(S ∩ restrictedSumset Y) :=
        le_mul_of_one_le_right (by positivity) (one_le_pow₀ hqc)
    _ = q ^ (2 * k.choose 2) * c ^ (2 * #(S ∩ restrictedSumset Y)) := by
        rw [mul_pow, ← pow_mul, ← mul_assoc, ← pow_add, h₁, hS, hY']
        ring
    _ ≤ q ^ (2 * k.choose 2) * c ^ (k * (k - sumDomNum S Y)) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hc h₂) (by positivity)

variable [Fintype G]

/-- **Lemma 9.3** for a fixed `X`. The sum of `q ^ #(restrictedSumset X ∪ restrictedSumset Y)`
over the weak Sidon `k`-sets `Y` whose restricted sumset meets that of `X` is at most
`q ^ (2 * k.choose 2) * ∑ s ∈ Icc 1 k, (card G).choose (k - s) * (k ^ 3) ^ s * c ^ (k * s)`.
Grouping the sets `Y` by `s = k - sumDomNum (restrictedSumset X) Y`, there are at most
`(card G).choose (k - s) * (k ^ 3) ^ s` of them for each `s`, and `1 ≤ s`. -/
lemma sum_filter_not_disjoint_pow_card_union_le (hq : 0 < q) (hc : 1 ≤ c)
    (hqc : 1 ≤ q * c ^ 2) {X : Finset G} (hX : #(restrictedSumset X) = k.choose 2) :
    ∑ Y ∈ weakSidonSets G k with ¬Disjoint (restrictedSumset X) (restrictedSumset Y),
        q ^ #(restrictedSumset X ∪ restrictedSumset Y) ≤
      q ^ (2 * k.choose 2) *
        ∑ s ∈ Icc 1 k, (Fintype.card G).choose (k - s) * (k ^ 3) ^ s * c ^ (k * s) := by
  set S := restrictedSumset X
  set 𝒴 := {Y ∈ weakSidonSets G k | ¬Disjoint S (restrictedSumset Y)}
  have hmem {Y : Finset G} (hY : Y ∈ 𝒴) : #Y = k ∧ #(restrictedSumset Y) = k.choose 2 ∧
      sumDomNum S Y < k := by
    obtain ⟨hY, hSY⟩ := mem_filter.1 hY
    obtain ⟨hYk, hY⟩ := mem_filter.1 hY
    obtain ⟨-, hYk⟩ := mem_powersetCard.1 hYk
    exact ⟨hYk, hY, hYk ▸ sumDomNum_lt_card hSY⟩
  calc ∑ Y ∈ 𝒴, q ^ #(S ∪ restrictedSumset Y)
      ≤ ∑ Y ∈ 𝒴, q ^ (2 * k.choose 2) * c ^ (k * (k - sumDomNum S Y)) := by
        refine sum_le_sum fun Y hY ↦ ?_
        obtain ⟨hYk, hY, -⟩ := hmem hY
        exact pow_card_union_le hq hc hqc hX hYk hY
    _ = ∑ s ∈ Icc 1 k, ∑ Y ∈ 𝒴 with k - sumDomNum S Y = s,
          q ^ (2 * k.choose 2) * c ^ (k * (k - sumDomNum S Y)) := by
        refine (sum_fiberwise_of_maps_to (fun Y hY ↦ ?_) _).symm
        have := (hmem hY).2.2
        rw [mem_Icc]
        omega
    _ ≤ ∑ s ∈ Icc 1 k,
          q ^ (2 * k.choose 2) * ((Fintype.card G).choose (k - s) * (k ^ 3) ^ s * c ^ (k * s)) := by
        refine sum_le_sum fun s hs ↦ ?_
        obtain ⟨-, hsk⟩ := mem_Icc.1 hs
        rw [sum_congr rfl fun Y hY ↦ by rw [(mem_filter.1 hY).2], sum_const, nsmul_eq_mul]
        have hcard : #{Y ∈ 𝒴 | k - sumDomNum S Y = s} ≤
            (Fintype.card G).choose (k - s) * (k ^ 3) ^ s := by
          refine (card_le_card fun Y hY ↦ ?_).trans ((card_filter_sumDomNum_eq_le S hsk).trans
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ s)))
          · obtain ⟨hY, hYs⟩ := mem_filter.1 hY
            obtain ⟨hYk, -, hYt⟩ := hmem hY
            exact mem_filter.2 ⟨mem_univ _, hYk, by omega⟩
          · rw [hX, pow_succ]
            exact Nat.mul_le_mul_right _ (Nat.choose_le_pow k 2)
        calc (#{Y ∈ 𝒴 | k - sumDomNum S Y = s} : ℝ) * (q ^ (2 * k.choose 2) * c ^ (k * s))
            ≤ ((Fintype.card G).choose (k - s) * (k ^ 3) ^ s : ℕ) *
                (q ^ (2 * k.choose 2) * c ^ (k * s)) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
          _ = _ := by push_cast; ring
    _ = _ := (mul_sum _ _ _).symm

/-- **The second moment bound** for weak Sidon independent sets. If `0 < 1 - p`, `1 ≤ c` and
`1 ≤ (1 - p) * c ^ 2`, and some weak Sidon `k`-set exists, then the Cayley sum graph of the
`p`-random subset of `G` has independence number less than `k` with probability at most
`1 / (#Z * (1 - p) ^ k.choose 2) + (∑ s ∈ Icc 1 k, (card G).choose (k - s) * (k ^ 3) ^ s *
c ^ (k * s)) / #Z`, where `Z = weakSidonSets G k`. -/
lemma setBernoulli_real_indepNum_lt_le (p : I) (hq : 0 < 1 - (p : ℝ)) (hc : 1 ≤ c)
    (hqc : 1 ≤ (1 - p) * c ^ 2) (hZ : (weakSidonSets G k).Nonempty) :
    setBer((Set.univ : Set G), p).real {A | (cayleySumGraph A).indepNum < k} ≤
      1 / (#(weakSidonSets G k) * (1 - p) ^ k.choose 2) +
        (∑ s ∈ Icc 1 k, (Fintype.card G).choose (k - s) * (k ^ 3) ^ s * c ^ (k * s)) /
          #(weakSidonSets G k) := by
  set Z := weakSidonSets G k
  set T := ∑ s ∈ Icc 1 k, ((Fintype.card G).choose (k - s) * (k ^ 3) ^ s * c ^ (k * s) : ℝ)
  rw [setBernoulli_real_eq_sum_setWeight]
  refine (sum_le_sum_of_subset_of_nonneg
    (t := univ.filter fun A ↦ ∀ X ∈ Z, ¬Disjoint A (restrictedSumset X)) (fun A hA ↦ ?_)
    fun A _ _ ↦ setWeight_nonneg p A).trans ?_
  · simp only [mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hA ⊢
    intro X hX hd
    exact hA.not_ge (le_indepNum_cayleySumGraph_iff.2
      ⟨X, (mem_powersetCard.1 (mem_filter.1 hX).1).2, by rw [disjoint_comm]; exact_mod_cast hd⟩)
  have h := sum_setWeight_forall_not_disjoint_mul_sq_le p Z restrictedSumset
  have hE : ∑ X ∈ Z, (1 - p : ℝ) ^ #(restrictedSumset X) = #Z * (1 - p) ^ k.choose 2 := by
    rw [sum_congr rfl fun X hX ↦ by rw [(mem_filter.1 hX).2], sum_const, nsmul_eq_mul]
  have hB : ∑ X ∈ Z, ∑ Y ∈ Z with ¬Disjoint (restrictedSumset X) (restrictedSumset Y),
      (1 - p : ℝ) ^ #(restrictedSumset X ∪ restrictedSumset Y) ≤
        #Z * ((1 - p) ^ (2 * k.choose 2) * T) := by
    refine (sum_le_sum fun X hX ↦ sum_filter_not_disjoint_pow_card_union_le hq hc hqc
      (mem_filter.1 hX).2).trans_eq ?_
    rw [sum_const, nsmul_eq_mul]
    rfl
  rw [hE] at h
  replace h := h.trans (add_le_add_right hB _)
  have hN : (0 : ℝ) < #Z := by exact_mod_cast hZ.card_pos
  have hqC : (0 : ℝ) < (1 - p) ^ k.choose 2 := pow_pos hq _
  rw [div_add_div _ _ (by positivity) hN.ne', le_div_iff₀ (by positivity)]
  refine le_of_mul_le_mul_right ?_ hqC
  calc (∑ A with ∀ X ∈ Z, ¬Disjoint A (restrictedSumset X), setWeight (p : ℝ) A) *
        (#Z * (1 - p) ^ k.choose 2 * #Z) * (1 - p) ^ k.choose 2
      = (∑ A with ∀ X ∈ Z, ¬Disjoint A (restrictedSumset X), setWeight (p : ℝ) A) *
        (#Z * (1 - p) ^ k.choose 2) ^ 2 := by ring
    _ ≤ #Z * (1 - p) ^ k.choose 2 + #Z * ((1 - p) ^ (2 * k.choose 2) * T) := by convert h
    _ = (1 * #Z + #Z * (1 - p) ^ k.choose 2 * T) * (1 - p) ^ k.choose 2 := by ring

omit [DecidableEq G] in
/-- The second moment bound in explicit form. If moreover `32 * k ^ 4 ≤ card G`,
`2 * k ≤ card G` and `k ^ 4 * c ^ k ≤ card G - k`, then the independence number is less than `k`
with probability at most `2 / ((card G).choose k * (1 - p) ^ k.choose 2) + 2 * k * r`, where
`r = k ^ 4 * c ^ k / (card G - k)`. -/
lemma setBernoulli_real_indepNum_lt_le_two_div_add (p : I) (hq : 0 < 1 - (p : ℝ))
    (hc : 1 ≤ c) (hqc : 1 ≤ (1 - p) * c ^ 2) (hk₄ : 32 * k ^ 4 ≤ Fintype.card G)
    (hk : 2 * k ≤ Fintype.card G) (hr : k ^ 4 * c ^ k ≤ (Fintype.card G - k : ℕ)) :
    setBer((Set.univ : Set G), p).real {A | (cayleySumGraph A).indepNum < k} ≤
      2 / ((Fintype.card G).choose k * (1 - p) ^ k.choose 2) +
        2 * k * (k ^ 4 * c ^ k / (Fintype.card G - k : ℕ)) := by
  classical
  have hZ := choose_le_two_mul_card_weakSidonSets hk₄ hk
  have hn : 0 < Fintype.card G := Fintype.card_pos
  have hC' : 0 < (Fintype.card G).choose k := Nat.choose_pos (by omega)
  have hnk : (0 : ℝ) < (Fintype.card G - k : ℕ) := by exact_mod_cast (by omega : 0 < _ - k)
  set n := Fintype.card G
  have hC : (0 : ℝ) < n.choose k := by exact_mod_cast hC'
  have hZ' : (n.choose k : ℝ) ≤ 2 * #(weakSidonSets G k) := by exact_mod_cast hZ
  have hZ0 : (0 : ℝ) < #(weakSidonSets G k) := by linarith
  have hqC : (0 : ℝ) < (1 - p) ^ k.choose 2 := pow_pos hq _
  have hc0 : 0 ≤ c := zero_le_one.trans hc
  set r := k ^ 4 * c ^ k / (n - k : ℕ)
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r ≤ 1 := (div_le_one hnk).2 hr
  refine (setBernoulli_real_indepNum_lt_le p hq hc hqc
    (card_pos.1 (by exact_mod_cast hZ0))).trans (add_le_add ?_ ?_)
  · rw [div_le_div_iff₀ (mul_pos hZ0 hqC) (mul_pos hC hqC), one_mul]
    nlinarith
  · calc (∑ s ∈ Icc 1 k, (n.choose (k - s) * (k ^ 3) ^ s * c ^ (k * s) : ℝ)) /
          #(weakSidonSets G k)
        ≤ (∑ s ∈ Icc 1 k, (n.choose (k - s) * (k ^ 3) ^ s * c ^ (k * s) : ℝ)) /
          (n.choose k / 2) :=
          div_le_div_of_nonneg_left (sum_nonneg fun _ _ ↦ by positivity) (by positivity)
            (by linarith)
      _ = 2 * ∑ s ∈ Icc 1 k, (n.choose (k - s) * (k ^ 3) ^ s * c ^ (k * s) / n.choose k : ℝ) := by
          rw [← sum_div]
          field_simp
      _ ≤ 2 * ∑ _s ∈ Icc 1 k, r := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun s hs ↦ ?_) zero_le_two
          obtain ⟨hs1, hsk⟩ := mem_Icc.1 hs
          refine le_trans ?_ (pow_le_of_le_one hr0 hr1 (by omega : s ≠ 0))
          have h : ((n - k : ℕ) : ℝ) ^ s * n.choose (k - s) ≤ k ^ s * n.choose k := by
            exact_mod_cast sub_pow_mul_choose_sub_le hsk
          rw [div_pow, div_le_div_iff₀ hC (pow_pos hnk s)]
          calc (n.choose (k - s) * (k ^ 3) ^ s * c ^ (k * s) : ℝ) * ((n - k : ℕ) : ℝ) ^ s
              = ((n - k : ℕ) : ℝ) ^ s * n.choose (k - s) * ((k ^ 3) ^ s * c ^ (k * s)) := by ring
            _ ≤ k ^ s * n.choose k * ((k ^ 3) ^ s * c ^ (k * s)) := by gcongr
            _ = (k ^ 4 * c ^ k) ^ s * n.choose k := by ring
      _ = 2 * k * r := by
          rw [sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
          ring

end Variance

section Thresholds

/-- `a * log x ^ 10 ≤ x ^ (20 * t)` if `a, t > 0`, `1 ≤ x` and
`log (a / t ^ 10) ≤ 10 * t * log x`. -/
lemma mul_log_pow_le_rpow {a t x : ℝ} (ha : 0 < a) (ht : 0 < t) (hx : 1 ≤ x)
    (h : log (a / t ^ 10) ≤ 10 * t * log x) : a * log x ^ 10 ≤ x ^ (20 * t) := by
  have hx0 : 0 < x := by linarith
  have hc : a / t ^ 10 ≤ x ^ (t * 10) :=
    (log_le_log_iff (by positivity) (by positivity)).1 (h.trans_eq (by rw [log_rpow hx0]; ring))
  calc a * log x ^ 10 ≤ a * (x ^ t / t) ^ 10 := by
        gcongr
        · exact log_nonneg hx
        · exact log_le_rpow_div hx0.le ht
    _ = a / t ^ 10 * x ^ (t * 10) := by
        rw [div_pow, ← rpow_mul_natCast hx0.le]
        push_cast
        ring
    _ ≤ x ^ (t * 10) * x ^ (t * 10) := by gcongr
    _ = x ^ (20 * t) := by
        rw [← rpow_add hx0]
        ring_nf

/-- `2 ^ 14 * log x ^ 10 ≤ η * x ^ (3 * ε / 8)` if `0 < ε ≤ 1`, `0 < η ≤ 1` and
`exp (10 ^ 4 / (ε ^ 2 * η)) ≤ x`. -/
lemma two_pow_mul_log_pow_le_mul_rpow {ε η x : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hη : 0 < η)
    (hη1 : η ≤ 1) (hx : exp (10 ^ 4 / (ε ^ 2 * η)) ≤ x) :
    2 ^ 14 * log x ^ 10 ≤ η * x ^ (3 * ε / 8) := by
  have hx1 : 1 ≤ x := (one_le_exp (by positivity)).trans hx
  have hu := log_le_sub_one_of_pos (inv_pos.2 hε)
  have hv := log_le_sub_one_of_pos (inv_pos.2 hη)
  have hu1 : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).2 hε1
  have hv1 : 1 ≤ η⁻¹ := (one_le_inv₀ hη).2 hη1
  rw [log_inv] at hu hv
  have h := mul_log_pow_le_rpow (by positivity : (0 : ℝ) < 2 ^ 14 / η)
    (by positivity : 0 < ε / 2 ^ 7) hx1 ?_
  · calc 2 ^ 14 * log x ^ 10 = η * (2 ^ 14 / η * log x ^ 10) := by field_simp
      _ ≤ η * x ^ (20 * (ε / 2 ^ 7)) := by gcongr
      _ ≤ η * x ^ (3 * ε / 8) :=
        mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hx1 (by linarith)) hη.le
  rw [log_div (by positivity) (by positivity), log_div (by positivity) hη.ne', log_pow, log_pow,
    log_div hε.ne' (by positivity), log_pow]
  push_cast
  calc _ ≤ 84 * (ε⁻¹ * η⁻¹) := by
        nlinarith [log_lt_sub_one_of_pos two_pos (by norm_num), mul_le_mul hu1 hv1 zero_le_one
          (by positivity), le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ ε⁻¹) hv1,
          le_mul_of_one_le_left (by positivity : (0 : ℝ) ≤ η⁻¹) hu1]
    _ ≤ 78125 / 100 * (ε⁻¹ * η⁻¹) := by nlinarith [mul_pos (inv_pos.2 hε) (inv_pos.2 hη)]
    _ = 10 * (ε / 2 ^ 7) * (10 ^ 4 / (ε ^ 2 * η)) := by
        field_simp
        ring
    _ ≤ 10 * (ε / 2 ^ 7) * log x := by
        gcongr
        exact (le_log_iff_exp_le (by linarith)).2 hx

variable {G : Type*} [Fintype G] [AddCommGroup G]

/-- The second moment bound with `k` chosen as in Theorem 9.1. Let `t = -log (1 - p)` and
`n = card G`. If `1 ≤ (1 - p) * a`, `1 ≤ k`, `(k - 1) * t ≤ (2 - ε) * log n`, `64 * k ^ 5 ≤ n`
and `32 * a * k ^ 5 ≤ min η 1 * n ^ (ε / 2)`, then the independence number is less than `k` with
probability at most `η`. -/
lemma setBernoulli_real_indepNum_lt_le_of_pow_le (p : I) {a : ℝ} (ha : 1 ≤ (1 - p) * a)
    {ε η : ℝ} (hη : 0 < η) {k : ℕ} (hk : 1 ≤ k)
    (hkt : (k - 1 : ℝ) * -log (1 - p) ≤ (2 - ε) * log (Fintype.card G))
    (h₁ : 64 * (k : ℝ) ^ 5 ≤ Fintype.card G)
    (h₂ : 32 * a * (k : ℝ) ^ 5 ≤ min η 1 * (Fintype.card G : ℝ) ^ (ε / 2)) :
    setBer((Set.univ : Set G), p).real {A | (cayleySumGraph A).indepNum < k} ≤ η := by
  classical
  have hN0 := Fintype.card_pos (α := G)
  generalize hN : Fintype.card G = N at hkt h₁ h₂ hN0
  have hp1 : (p : ℝ) ≤ 1 := p.2.2
  have hq : 0 < 1 - (p : ℝ) := by
    by_contra h
    rw [(by linarith : 1 - (p : ℝ) = 0), zero_mul] at ha
    linarith
  have ha0 : 0 < a := pos_of_mul_pos_right (by linarith : 0 < (1 - (p : ℝ)) * a) hq.le
  have ha1 : 1 ≤ a := by nlinarith [mul_nonneg p.2.1 ha0.le]
  have hn0 : (0 : ℝ) < N := by exact_mod_cast hN0
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk4 : (k : ℝ) ^ 4 ≤ k ^ 5 := pow_le_pow_right₀ hk1 (by norm_num)
  have hk5 : (k : ℝ) ≤ k ^ 5 := le_self_pow₀ hk1 (by norm_num)
  have hka : (k : ℝ) ^ 5 ≤ a * k ^ 5 := le_mul_of_one_le_left (by positivity) ha1
  have hy0 : 0 < (N : ℝ) ^ (ε / 2) := rpow_pos_of_pos hn0 _
  have hηa : 32 * a * (k : ℝ) ^ 5 ≤ η * (N : ℝ) ^ (ε / 2) :=
    h₂.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hy0.le)
  have h1a : 32 * a * (k : ℝ) ^ 5 ≤ (N : ℝ) ^ (ε / 2) :=
    h₂.trans (mul_le_of_le_one_left hy0.le (min_le_right _ _))
  have hηy : 32 * (k : ℝ) ^ 5 ≤ η * (N : ℝ) ^ (ε / 2) := by linarith
  have h1y : 32 * (k : ℝ) ^ 5 ≤ (N : ℝ) ^ (ε / 2) := by linarith
  set t := -log (1 - (p : ℝ)) with ht
  set y := (N : ℝ) ^ (ε / 2) with hy
  have hqt : 1 - (p : ℝ) = exp (-t) := by rw [ht, neg_neg, exp_log hq]
  have ht0 : 0 ≤ t := by linarith [log_nonpos hq.le (by linarith [p.2.1] : 1 - (p : ℝ) ≤ 1)]
  have hc : 1 ≤ exp (t / 2) := one_le_exp (by linarith)
  have hca : exp (t / 2) ≤ a := by
    refine (exp_le_exp.2 (by linarith : t / 2 ≤ t)).trans ?_
    rw [hqt] at ha
    have := mul_le_mul_of_nonneg_left ha (exp_pos t).le
    rwa [mul_one, ← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul] at this
  have hqc : 1 ≤ (1 - p) * exp (t / 2) ^ 2 := by
    rw [hqt, ← exp_nat_mul, ← exp_add]
    exact one_le_exp (by push_cast; linarith)
  have hcy : exp (t / 2) ^ k * y ≤ a * N := by
    rw [hy, rpow_def_of_pos hn0, ← exp_nat_mul, ← exp_add]
    calc exp (k * (t / 2) + log N * (ε / 2)) ≤ exp (log N + t / 2) :=
          exp_le_exp.2 (by linear_combination (1 / 2 : ℝ) * hkt)
      _ = N * exp (t / 2) := by rw [exp_add, exp_log hn0]
      _ ≤ a * N := by rw [mul_comm]; gcongr
  have hkn : (k : ℝ) ≤ N / 2 := by linarith
  have hnk : ((N - k : ℕ) : ℝ) = N - k :=
    Nat.cast_sub (by exact_mod_cast (by linarith : (k : ℝ) ≤ N))
  have hck : (k : ℝ) ^ 4 * exp (t / 2) ^ k ≤ N / 2 := by
    refine le_of_mul_le_mul_right ?_ hy0
    calc (k : ℝ) ^ 4 * exp (t / 2) ^ k * y = k ^ 4 * (exp (t / 2) ^ k * y) := by ring
      _ ≤ (k : ℝ) ^ 4 * (a * N) := by gcongr
      _ = N * (a * k ^ 4) := by ring
      _ ≤ N * (a * k ^ 5) := by gcongr
      _ ≤ (N : ℝ) / 2 * y := by
          nlinarith [mul_le_mul_of_nonneg_left h1a hn0.le, mul_pos hn0 hy0]
  have hchoose : ((N : ℝ) / (2 * k)) ^ k ≤ N.choose k := by
    refine le_trans ?_ (Nat.pow_le_choose (α := ℝ) k N)
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have hfact : (k.factorial : ℝ) ≤ k ^ k := by exact_mod_cast Nat.factorial_le_pow k
    have hsub : (N : ℝ) / 2 ≤ ((N + 1 - k : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by exact_mod_cast (by linarith : (k : ℝ) ≤ N + 1))]
      push_cast
      linarith
    calc (N : ℝ) ^ k * k.factorial ≤ N ^ k * k ^ k := by gcongr
      _ = (N / 2) ^ k * (2 * k) ^ k := by rw [← mul_pow, ← mul_pow]; ring
      _ ≤ ((N + 1 - k : ℕ) : ℝ) ^ k * (2 * k) ^ k := by gcongr
  have hqC : (y / N) ^ k ≤ (1 - p) ^ k.choose 2 := by
    have : y / N = exp (log N * (ε / 2) - log N) := by
      rw [exp_sub, exp_log hn0, ← rpow_def_of_pos hn0]
    rw [this, hqt, ← exp_nat_mul, ← exp_nat_mul, exp_le_exp, Nat.cast_choose_two]
    nlinarith [mul_le_mul_of_nonneg_left hkt (by positivity : (0 : ℝ) ≤ k / 2)]
  have hE : y / (2 * k) ≤ N.choose k * (1 - p) ^ k.choose 2 := by
    calc y / (2 * k) ≤ (y / (2 * k)) ^ k :=
          le_self_pow₀ ((one_le_div (by positivity)).2 (by linarith)) (by omega)
      _ = (N / (2 * k)) ^ k * (y / N) ^ k := by rw [← mul_pow]; field_simp
      _ ≤ _ := mul_le_mul hchoose hqC (by positivity) (by positivity)
  refine (setBernoulli_real_indepNum_lt_le_two_div_add p hq hc hqc ?_ ?_ ?_).trans ?_
  · rw [hN]
    exact_mod_cast (by linarith : (32 * k ^ 4 : ℝ) ≤ N)
  · rw [hN]
    exact_mod_cast (by linarith : (2 * k : ℝ) ≤ N)
  · rw [hN, hnk]
    linarith
  · rw [hN, hnk]
    have h₁' : (2 : ℝ) / (N.choose k * (1 - p) ^ k.choose 2) ≤ η / 2 := by
      refine (div_le_div_of_nonneg_left zero_le_two (by positivity) hE).trans ?_
      rw [div_div_eq_mul_div, div_le_iff₀ hy0]
      linarith
    have h₂' : 2 * k * (k ^ 4 * exp (t / 2) ^ k / (N - k)) ≤ η / 2 := by
      rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
      refine le_of_mul_le_mul_right ?_ hy0
      calc 2 * k * (k ^ 4 * exp (t / 2) ^ k) * y = 2 * k ^ 5 * (exp (t / 2) ^ k * y) := by ring
        _ ≤ 2 * (k : ℝ) ^ 5 * (a * N) := by gcongr
        _ = (N : ℝ) / 4 * (8 * a * k ^ 5) := by ring
        _ ≤ (N : ℝ) / 4 * (η * y) := mul_le_mul_of_nonneg_left
          (by linarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) k) 5]) (by positivity)
        _ ≤ η / 2 * (N - k) * y := by
          have e : η / 2 * (N - k) * y - N / 4 * (η * y) = η * y / 2 * (N / 2 - k) := by ring
          exact sub_nonneg.1 (e ▸ mul_nonneg (by positivity) (by linarith))
    linarith

end Thresholds

/-- **Theorem 9.1**. Let `ε, η > 0`. If `exp (10 ^ 4 / (min ε 1 ^ 2 * min η 1)) ≤ n` and
`(log n)⁻¹ ≤ p ≤ 1 / 2`, then the Cayley sum graph of a `p`-random subset of `ZMod n` has
independence number less than `(2 - ε) * logb (1 / (1 - p)) n` with probability at most `η`. -/
theorem setBernoulli_real_indepNum_lt_mul_logb_le {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) {n : ℕ}
    [NeZero n] (hn : exp (10 ^ 4 / (min ε 1 ^ 2 * min η 1)) ≤ n) (p : I) (hp : (log n)⁻¹ ≤ p)
    (hp2 : (p : ℝ) ≤ 1 / 2) : setBer((Set.univ : Set (ZMod n)), p).real
      {A | ((cayleySumGraph A).indepNum : ℝ) < (2 - ε) * logb (1 / (1 - p)) n} ≤ η := by
  have hm := lt_min hη one_pos
  have h₂ := two_pow_mul_log_pow_le_mul_rpow (lt_min hε one_pos) (min_le_right _ _) hm
    (min_le_right _ _) hn
  have hn1 : 1 ≤ (n : ℝ) := (one_le_exp (by positivity)).trans hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hℓ : 1 ≤ log n := by
    refine (le_log_iff_exp_le hn0).2 ((exp_le_exp.2 ?_).trans hn)
    rw [le_div_iff₀ (by positivity), one_mul]
    exact (mul_le_mul (pow_le_one₀ (lt_min hε one_pos).le (min_le_right _ _))
      (min_le_right _ _) hm.le zero_le_one).trans (by norm_num)
  have hε' : 0 < min ε 1 := lt_min hε one_pos
  have hε1 : min ε 1 ≤ 1 := min_le_right _ _
  have hεε : min ε 1 ≤ ε := min_le_left _ _
  generalize min ε 1 = ε' at hε' hε1 hεε h₂
  have hp0 : 0 < (p : ℝ) := (inv_pos.2 (by linarith)).trans_le hp
  have hq : 0 < 1 - (p : ℝ) := by linarith
  have ha : 1 ≤ (1 - (p : ℝ)) * 2 := by linarith
  set t := -log (1 - (p : ℝ)) with ht
  have hpt : (p : ℝ) ≤ t := by linarith [log_le_sub_one_of_pos hq]
  have ht0 : 0 < t := hp0.trans_le hpt
  have hL : logb (1 / (1 - p)) n = log n / t := by rw [logb, one_div, log_inv]
  rw [hL]
  set L := log n / t with hLdef
  have hL0 : 0 ≤ L := div_nonneg (by linarith) ht0.le
  have hLℓ : L ≤ log n ^ 2 := by
    rw [hLdef, div_le_iff₀ ht0]
    calc log n = log n ^ 2 * (log n)⁻¹ := by
          rw [sq, mul_assoc, mul_inv_cancel₀ (by linarith), mul_one]
      _ ≤ log n ^ 2 * t := mul_le_mul_of_nonneg_left (hp.trans hpt) (by positivity)
  set k := ⌈(2 - ε') * L⌉₊ with hk
  have hsub : {A : Set (ZMod n) | ((cayleySumGraph A).indepNum : ℝ) < (2 - ε) * L} ⊆
      {A | (cayleySumGraph A).indepNum < k} := by
    intro A hA
    rw [Set.mem_ofPred_eq] at hA ⊢
    exact_mod_cast hA.trans_le ((mul_le_mul_of_nonneg_right (by linarith) hL0).trans
      (Nat.le_ceil _))
  refine (MeasureTheory.measureReal_mono hsub).trans ?_
  rcases Nat.eq_zero_or_pos k with hk0 | hk0
  · simp [hk0, hη.le]
  have hx : 0 < (2 - ε') * L := Nat.ceil_pos.1 hk0
  have hkx : (k : ℝ) < (2 - ε') * L + 1 := Nat.ceil_lt_add_one hx.le
  have hkK : (k : ℝ) ≤ 3 * log n ^ 2 := by
    nlinarith [mul_nonneg hε'.le hL0, one_le_pow₀ (n := 2) hℓ]
  have hk5 : 64 * (k : ℝ) ^ 5 ≤ min η 1 * n ^ (ε' / 2) := by
    calc 64 * (k : ℝ) ^ 5 ≤ 64 * (3 * log n ^ 2) ^ 5 := by gcongr
      _ ≤ 2 ^ 14 * log n ^ 10 := by nlinarith [pow_nonneg (hℓ.trans' zero_le_one) 10]
      _ ≤ min η 1 * n ^ (3 * ε' / 8) := h₂
      _ ≤ min η 1 * n ^ (ε' / 2) :=
        mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hn1 (by linarith)) hm.le
  refine setBernoulli_real_indepNum_lt_le_of_pow_le (ε := ε') p ha hη hk0 ?_ ?_ ?_ <;>
    rw [ZMod.card]
  · calc ((k : ℝ) - 1) * t ≤ (2 - ε') * L * t :=
          mul_le_mul_of_nonneg_right (by linarith) ht0.le
      _ = (2 - ε') * log n := by rw [hLdef]; field_simp
  · calc 64 * (k : ℝ) ^ 5 ≤ min η 1 * n ^ (ε' / 2) := hk5
      _ ≤ 1 * n ^ (1 : ℝ) := by gcongr <;> linarith [min_le_right η 1]
      _ = n := by rw [one_mul, rpow_one]
  · linarith

/-- **Theorem 9.1** in the range of the paper, `n ^ (-o(1)) ≤ p ≤ 1 / 2`. Let `ε, η > 0`. If
`exp (10 ^ 4 / (min ε 1 ^ 2 * min η 1)) ≤ n` and `n ^ (-(min ε 1 / 40)) ≤ p ≤ 1 / 2`, then the
Cayley sum graph of a `p`-random subset of `ZMod n` has independence number less than
`(2 - ε) * logb (1 / (1 - p)) n` with probability at most `η`. -/
theorem setBernoulli_real_indepNum_lt_mul_logb_le_of_rpow_neg_le {ε η : ℝ} (hε : 0 < ε)
    (hη : 0 < η) {n : ℕ} [NeZero n] (hn : exp (10 ^ 4 / (min ε 1 ^ 2 * min η 1)) ≤ n) (p : I)
    (hp : (n : ℝ) ^ (-(min ε 1 / 40)) ≤ p) (hp2 : (p : ℝ) ≤ 1 / 2) :
    setBer((Set.univ : Set (ZMod n)), p).real
      {A | ((cayleySumGraph A).indepNum : ℝ) < (2 - ε) * logb (1 / (1 - p)) n} ≤ η := by
  have hm := lt_min hη one_pos
  have h₂ := two_pow_mul_log_pow_le_mul_rpow (lt_min hε one_pos) (min_le_right _ _) hm
    (min_le_right _ _) hn
  have hn1 : 1 ≤ (n : ℝ) := (one_le_exp (by positivity)).trans hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hℓ : 1 ≤ log n := by
    refine (le_log_iff_exp_le hn0).2 ((exp_le_exp.2 ?_).trans hn)
    rw [le_div_iff₀ (by positivity), one_mul]
    exact (mul_le_mul (pow_le_one₀ (lt_min hε one_pos).le (min_le_right _ _))
      (min_le_right _ _) hm.le zero_le_one).trans (by norm_num)
  have hε' : 0 < min ε 1 := lt_min hε one_pos
  have hε1 : min ε 1 ≤ 1 := min_le_right _ _
  have hεε : min ε 1 ≤ ε := min_le_left _ _
  generalize min ε 1 = ε' at hε' hε1 hεε h₂ hp
  have hp0 : 0 < (p : ℝ) := (rpow_pos_of_pos hn0 _).trans_le hp
  have hq : 0 < 1 - (p : ℝ) := by linarith
  have ha : 1 ≤ (1 - (p : ℝ)) * 2 := by linarith
  set t := -log (1 - (p : ℝ)) with ht
  have hpt : (p : ℝ) ≤ t := by linarith [log_le_sub_one_of_pos hq]
  have ht0 : 0 < t := hp0.trans_le hpt
  have hL : logb (1 / (1 - p)) n = log n / t := by rw [logb, one_div, log_inv]
  rw [hL]
  set L := log n / t with hLdef
  have hL0 : 0 ≤ L := div_nonneg (by linarith) ht0.le
  have hnδ : 1 ≤ (n : ℝ) ^ (ε' / 40) := one_le_rpow hn1 (by positivity)
  have hLℓ : L ≤ log n * (n : ℝ) ^ (ε' / 40) := by
    rw [hLdef, div_le_iff₀ ht0]
    calc log n = log n * (n : ℝ) ^ (ε' / 40) * (n : ℝ) ^ (-(ε' / 40)) := by
          rw [mul_assoc, ← rpow_add hn0, add_neg_cancel, rpow_zero, mul_one]
      _ ≤ log n * (n : ℝ) ^ (ε' / 40) * t := by gcongr; exact hp.trans hpt
  set k := ⌈(2 - ε') * L⌉₊ with hk
  have hsub : {A : Set (ZMod n) | ((cayleySumGraph A).indepNum : ℝ) < (2 - ε) * L} ⊆
      {A | (cayleySumGraph A).indepNum < k} := by
    intro A hA
    rw [Set.mem_ofPred_eq] at hA ⊢
    exact_mod_cast hA.trans_le ((mul_le_mul_of_nonneg_right (by linarith) hL0).trans
      (Nat.le_ceil _))
  refine (MeasureTheory.measureReal_mono hsub).trans ?_
  rcases Nat.eq_zero_or_pos k with hk0 | hk0
  · simp [hk0, hη.le]
  have hx : 0 < (2 - ε') * L := Nat.ceil_pos.1 hk0
  have hkx : (k : ℝ) < (2 - ε') * L + 1 := Nat.ceil_lt_add_one hx.le
  have hkK : (k : ℝ) ≤ 3 * (log n * (n : ℝ) ^ (ε' / 40)) := by
    nlinarith [mul_nonneg hε'.le hL0, mul_le_mul hℓ hnδ zero_le_one (by linarith)]
  have hk5 : 64 * (k : ℝ) ^ 5 ≤ min η 1 * n ^ (ε' / 2) := by
    calc 64 * (k : ℝ) ^ 5 ≤ 64 * (3 * (log n * (n : ℝ) ^ (ε' / 40))) ^ 5 := by gcongr
      _ = 15552 * log n ^ 5 * ((n : ℝ) ^ (ε' / 40)) ^ 5 := by ring
      _ ≤ 2 ^ 14 * log n ^ 10 * ((n : ℝ) ^ (ε' / 40)) ^ 5 := by
          gcongr <;> norm_num
      _ ≤ min η 1 * n ^ (3 * ε' / 8) * ((n : ℝ) ^ (ε' / 40)) ^ 5 := by gcongr
      _ = min η 1 * n ^ (ε' / 2) := by
          rw [← rpow_mul_natCast hn0.le, mul_assoc, ← rpow_add hn0]
          push_cast
          ring_nf
  refine setBernoulli_real_indepNum_lt_le_of_pow_le (ε := ε') p ha hη hk0 ?_ ?_ ?_ <;>
    rw [ZMod.card]
  · calc ((k : ℝ) - 1) * t ≤ (2 - ε') * L * t :=
          mul_le_mul_of_nonneg_right (by linarith) ht0.le
      _ = (2 - ε') * log n := by rw [hLdef]; field_simp
  · calc 64 * (k : ℝ) ^ 5 ≤ min η 1 * n ^ (ε' / 2) := hk5
      _ ≤ 1 * n ^ (1 : ℝ) := by gcongr <;> linarith [min_le_right η 1]
      _ = n := by rw [one_mul, rpow_one]
  · linarith

end IndepNumSparserRandomCayleyGraphs
