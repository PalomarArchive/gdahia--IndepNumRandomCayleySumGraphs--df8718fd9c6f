/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import CountingSetsWithSmallSumset.CayleySumGraph
public import IndepNumRandomCayleySumGraphs.WeakSidon.Basic
public import Mathlib.Probability.Distributions.SetBernoulli
import IndepNumRandomCayleySumGraphs.Analysis.Choose
import IndepNumRandomCayleySumGraphs.CayleySumGraph.Basic
import IndepNumRandomCayleySumGraphs.CayleySumGraph.Domination
import IndepNumRandomCayleySumGraphs.Probability.SecondMoment

/-!
# The second moment bound for weak Sidon sets

Let `G` be a finite abelian group. For weak Sidon `k`-sets `X` and `Y`, the sums of distinct pairs
of `Y` that lie in the restricted sumset `S` of `X` are the edges of the Cayley sum graph of `S` on
`Y`, so Lemma 9.4 bounds their number by `k * (k - sumDomNum S Y) / 2`. The set `Y` is determined
by a dominating set `D` and the set `Y \ D ⊆ S - D`, which bounds the number of such `Y`
(Lemma 9.3). Since at least half of the `k`-sets are weak Sidon sets (Lemma 9.2), the second moment
method applies to the number of independent weak Sidon `k`-sets. This bounds the probability that
the Cayley sum graph of a `p`-random subset of `G` has independence number less than `k`.

## Main statements

* `sum_filter_not_disjoint_pow_card_union_le`: Lemma 9.3.
* `setBernoulli_real_indepNum_lt_le_one_div_add_div`: the second moment bound in a finite abelian
  group.
* `setBernoulli_real_indepNum_lt_le_two_div_add`: the second moment bound in explicit form.
-/

public section

open Finset MeasureTheory Real ProbabilityTheory unitInterval CountingSetsWithSmallSumset

namespace IndepNumRandomCayleySumGraphs

variable {G : Type*} [DecidableEq G] [AddCommGroup G] {q c : ℝ} {k : ℕ}

/-- If `S` and the restricted sumset `T` of the `k`-set `Y` both have `k.choose 2` elements, then
`q ^ #(S ∪ T) ≤ q ^ (2 * k.choose 2) * c ^ (k * (k - sumDomNum S Y))` whenever `1 ≤ c` and
`1 ≤ q * c ^ 2`, since `#(S ∪ T) = 2 * k.choose 2 - #(S ∩ T)` and Lemma 9.4 bounds `#(S ∩ T)`. -/
private lemma pow_card_union_restrictedSumset_le (hq : 0 < q) (hc : 1 ≤ c) (hqc : 1 ≤ q * c ^ 2)
    {S Y : Finset G} (hS : #S = k.choose 2) (hY : #Y = k)
    (hY' : #(restrictedSumset Y) = k.choose 2) :
    q ^ #(S ∪ restrictedSumset Y) ≤ q ^ (2 * k.choose 2) * c ^ (k * (k - sumDomNum S Y)) := by
  calc q ^ #(S ∪ restrictedSumset Y)
      ≤ q ^ #(S ∪ restrictedSumset Y) * (q * c ^ 2) ^ #(S ∩ restrictedSumset Y) :=
        le_mul_of_one_le_right (by positivity) (one_le_pow₀ hqc)
    _ = q ^ (2 * k.choose 2) * c ^ (2 * #(S ∩ restrictedSumset Y)) := by
        rw [mul_pow, ← pow_mul, ← mul_assoc, ← pow_add, card_union_add_card_inter, hS, hY']
        ring
    _ ≤ q ^ (2 * k.choose 2) * c ^ (k * (k - sumDomNum S Y)) := by
        grw [two_mul_card_inter_restrictedSumset_le, hY]

variable [Fintype G]

/-- **Lemma 9.3** for a fixed `X`. The sum of `q ^ #(restrictedSumset X ∪ restrictedSumset Y)` over
the weak Sidon `k`-sets `Y` whose restricted sumset meets that of `X` is at most
`q ^ (2 * k.choose 2) * ∑ s ∈ Icc 1 k, (Fintype.card G).choose (k - s) * (k ^ 3) ^ s * c ^ (k * s)`.
Grouping the sets `Y` by `s = k - sumDomNum (restrictedSumset X) Y`, there are at most
`(Fintype.card G).choose (k - s) * (k ^ 3) ^ s` of them for each `s`, and `1 ≤ s`. -/
lemma sum_filter_not_disjoint_pow_card_union_le (hq : 0 < q) (hc : 1 ≤ c) (hqc : 1 ≤ q * c ^ 2)
    {X : Finset G} (hX : X ∈ weakSidonSets G k) :
    ∑ Y ∈ weakSidonSets G k with ¬Disjoint (restrictedSumset X) (restrictedSumset Y),
        q ^ #(restrictedSumset X ∪ restrictedSumset Y) ≤
      q ^ (2 * k.choose 2) *
        ∑ s ∈ Icc 1 k, (Fintype.card G).choose (k - s) * (k ^ 3) ^ s * c ^ (k * s) := by
  obtain ⟨-, hX⟩ := mem_weakSidonSets.1 hX
  set S := restrictedSumset X
  set 𝒴 := {Y ∈ weakSidonSets G k | ¬Disjoint S (restrictedSumset Y)}
  have hmem {Y : Finset G} (hY : Y ∈ 𝒴) :
      #Y = k ∧ #(restrictedSumset Y) = k.choose 2 ∧ sumDomNum S Y < k := by
    obtain ⟨hY, hSY⟩ := mem_filter.1 hY
    obtain ⟨hYk, hY⟩ := mem_weakSidonSets.1 hY
    exact ⟨hYk, hY, hYk ▸ sumDomNum_lt_card hSY⟩
  calc ∑ Y ∈ 𝒴, q ^ #(S ∪ restrictedSumset Y)
      ≤ ∑ Y ∈ 𝒴, q ^ (2 * k.choose 2) * c ^ (k * (k - sumDomNum S Y)) := by
        gcongr with Y hY
        obtain ⟨hYk, hY, -⟩ := hmem hY
        exact pow_card_union_restrictedSumset_le hq hc hqc hX hYk hY
    _ = ∑ s ∈ Icc 1 k, ∑ Y ∈ 𝒴 with k - sumDomNum S Y = s,
          q ^ (2 * k.choose 2) * c ^ (k * s) := by
        refine (sum_fiberwise_of_maps_to' (g := fun Y ↦ k - sumDomNum S Y) ?_
          fun s ↦ q ^ (2 * k.choose 2) * c ^ (k * s)).symm
        intro Y hY
        grind [hmem hY]
    _ ≤ ∑ s ∈ Icc 1 k, ((Fintype.card G).choose (k - s) * (k ^ 3) ^ s : ℕ) *
          (q ^ (2 * k.choose 2) * c ^ (k * s)) := by
        gcongr with s hs
        rw [sum_const, nsmul_eq_mul]
        gcongr
        obtain ⟨-, hsk⟩ := mem_Icc.1 hs
        grw [card_le_card (?_ : {Y ∈ 𝒴 | k - sumDomNum S Y = s} ⊆
            ({Y : Finset G | #Y = k ∧ sumDomNum S Y = k - s} : Finset (Finset G))),
          card_filter_sumDomNum_eq_le S hsk, hX, Nat.choose_le_pow k 2, ← pow_succ]
        intro Y hY
        obtain ⟨hY, hYs⟩ := mem_filter.1 hY
        grind [hmem hY]
    _ = _ := by
        rw [mul_sum]
        congr with s
        push_cast
        ring

/-- **Lemma 9.3**, summed over `X`. -/
private lemma sum_sum_filter_not_disjoint_pow_card_union_le (hq : 0 < q) (hc : 1 ≤ c)
    (hqc : 1 ≤ q * c ^ 2) :
    ∑ X ∈ weakSidonSets G k, ∑ Y ∈ weakSidonSets G k with
        ¬Disjoint (restrictedSumset X) (restrictedSumset Y),
        q ^ #(restrictedSumset X ∪ restrictedSumset Y) ≤
      #(weakSidonSets G k) * (q ^ (2 * k.choose 2) *
        ∑ s ∈ Icc 1 k, (Fintype.card G).choose (k - s) * (k ^ 3) ^ s * c ^ (k * s)) := by
  rw [← nsmul_eq_mul]
  apply sum_le_card_nsmul
  intro X hX
  exact sum_filter_not_disjoint_pow_card_union_le hq hc hqc hX

/-- The sum of `q ^ #(restrictedSumset X)` over the weak Sidon `k`-sets `X` is
`#(weakSidonSets G k) * q ^ k.choose 2`. -/
private lemma sum_pow_card_restrictedSumset_weakSidonSets (q : ℝ) (k : ℕ) :
    ∑ X ∈ weakSidonSets G k, q ^ #(restrictedSumset X) = #(weakSidonSets G k) * q ^ k.choose 2 := by
  rw [← nsmul_eq_mul, ← sum_const]
  congr! 1 with X hX
  grind [mem_weakSidonSets]

/-- A finite set `A` whose Cayley sum graph has independence number less than `k` meets the
restricted sumset of every weak Sidon `k`-set. -/
private lemma not_disjoint_restrictedSumset_of_indepNum_lt {A X : Finset G}
    (hX : X ∈ weakSidonSets G k) (hA : (cayleySumGraph (A : Set G)).indepNum < k) :
    ¬Disjoint A (restrictedSumset X) := by
  obtain ⟨rfl, -⟩ := mem_weakSidonSets.1 hX
  intro hd
  exact hA.not_ge (isIndepSet_cayleySumGraph_iff.2 (disjoint_coe.2 hd.symm)).card_le_indepNum

/-- **The second moment bound** for weak Sidon independent sets. If `0 < 1 - p`, `1 ≤ c` and
`1 ≤ (1 - p) * c ^ 2`, and some weak Sidon `k`-set exists, then the Cayley sum graph of the
`p`-random subset of `G` has independence number less than `k` with probability at most
`1 / (#Z * (1 - p) ^ k.choose 2) + B / #Z`, where `Z = weakSidonSets G k` and
`B = ∑ s ∈ Icc 1 k, (Fintype.card G).choose (k - s) * (k ^ 3) ^ s * c ^ (k * s)`. -/
lemma setBernoulli_real_indepNum_lt_le_one_div_add_div {p : I} (hq : 0 < 1 - (p : ℝ))
    (hc : 1 ≤ c) (hqc : 1 ≤ (1 - p) * c ^ 2) (hZ : (weakSidonSets G k).Nonempty) :
    setBer((Set.univ : Set G), p).real {A | (cayleySumGraph A).indepNum < k} ≤
      1 / (#(weakSidonSets G k) * (1 - p) ^ k.choose 2) +
        (∑ s ∈ Icc 1 k, (Fintype.card G).choose (k - s) * (k ^ 3) ^ s * c ^ (k * s)) /
          #(weakSidonSets G k) := by
  have hZ0 : (0 : ℝ) < #(weakSidonSets G k) := by exact_mod_cast hZ.card_pos
  have h := sum_setWeight_forall_not_disjoint_mul_sq_le p (weakSidonSets G k) restrictedSumset
  rw [sum_pow_card_restrictedSumset_weakSidonSets] at h
  grw [sum_sum_filter_not_disjoint_pow_card_union_le hq hc hqc] at h
  rw [setBernoulli_real_eq_sum_setWeight]
  grw [sum_le_sum_of_subset_of_nonneg
    (t := {A | ∀ X ∈ weakSidonSets G k, ¬Disjoint A (restrictedSumset X)}) ?_
    fun A _ _ ↦ setWeight_nonneg p A]
  swap
  · intro A hA
    simp only [mem_filter, mem_univ, true_and] at hA ⊢
    exact fun X hX ↦ not_disjoint_restrictedSumset_of_indepNum_lt hX hA
  rw [filter_congr_decidable] at h
  rw [div_add_div _ _ (by positivity) hZ0.ne', le_div_iff₀ (by positivity)]
  refine le_of_mul_le_mul_right ?_ (pow_pos hq (k.choose 2))
  linear_combination h

omit [DecidableEq G] in
/-- If `k ^ 4 * c ^ k ≤ n - k`, then `∑ s ∈ Icc 1 k, n.choose (k - s) * (k ^ 3) ^ s * c ^ (k * s)`
is at most `k * r * n.choose k`, where `r = k ^ 4 * c ^ k / (n - k)`. -/
private lemma sum_choose_sub_mul_pow_mul_pow_le {n : ℕ} (hc : 0 ≤ c) (hkn : k < n)
    (hr : k ^ 4 * c ^ k ≤ (n - k : ℕ)) :
    ∑ s ∈ Icc 1 k, n.choose (k - s) * (k ^ 3) ^ s * c ^ (k * s) ≤
      k * (k ^ 4 * c ^ k / (n - k : ℕ)) * n.choose k := by
  have hnk : (0 : ℝ) < (n - k : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hkn
  grw [sum_le_card_nsmul _ _ (k ^ 4 * c ^ k / (n - k : ℕ) * n.choose k), Nat.card_Icc,
    Nat.add_sub_cancel, nsmul_eq_mul, mul_assoc]
  intro s hs
  obtain ⟨hs1, hsk⟩ := mem_Icc.1 hs
  calc (n.choose (k - s) * (k ^ 3) ^ s * c ^ (k * s) : ℝ)
      ≤ (k ^ 4 * c ^ k / (n - k : ℕ)) ^ s * n.choose k := by
        rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        calc (n.choose (k - s) * (k ^ 3) ^ s * c ^ (k * s) : ℝ) * ((n - k : ℕ) : ℝ) ^ s
            = ((n - k : ℕ) : ℝ) ^ s * n.choose (k - s) * ((k ^ 3) ^ s * c ^ (k * s)) := by ring
          _ ≤ k ^ s * n.choose k * ((k ^ 3) ^ s * c ^ (k * s)) := by
              gcongr ?_ * _
              exact_mod_cast sub_pow_mul_choose_sub_le hsk
          _ = (k ^ 4 * c ^ k) ^ s * n.choose k := by ring
    _ ≤ k ^ 4 * c ^ k / (n - k : ℕ) * n.choose k := by
        gcongr
        exact pow_le_of_le_one (by positivity) ((div_le_one hnk).2 hr) (by grind)

omit [DecidableEq G] in
/-- The second moment bound in explicit form. If moreover `32 * k ^ 4 ≤ Fintype.card G`,
`2 * k ≤ Fintype.card G` and `k ^ 4 * c ^ k ≤ Fintype.card G - k`, then the independence number is
less than `k` with probability at most
`2 / ((Fintype.card G).choose k * (1 - p) ^ k.choose 2) + 2 * k * r`, where
`r = k ^ 4 * c ^ k / (Fintype.card G - k)`. -/
lemma setBernoulli_real_indepNum_lt_le_two_div_add {p : I} (hq : 0 < 1 - (p : ℝ))
    (hc : 1 ≤ c) (hqc : 1 ≤ (1 - p) * c ^ 2) (hk₄ : 32 * k ^ 4 ≤ Fintype.card G)
    (hk : 2 * k ≤ Fintype.card G) (hr : k ^ 4 * c ^ k ≤ (Fintype.card G - k : ℕ)) :
    setBer((Set.univ : Set G), p).real {A | (cayleySumGraph A).indepNum < k} ≤
      2 / ((Fintype.card G).choose k * (1 - p) ^ k.choose 2) +
        2 * k * (k ^ 4 * c ^ k / (Fintype.card G - k : ℕ)) := by
  classical
  have hZ : ((Fintype.card G).choose k : ℝ) ≤ 2 * #(weakSidonSets G k) := by
    exact_mod_cast choose_le_two_mul_card_weakSidonSets hk₄ hk
  have hC : (0 : ℝ) < (Fintype.card G).choose k := by
    exact_mod_cast Nat.choose_pos (by grind [Fintype.card_pos (α := G)])
  grw [setBernoulli_real_indepNum_lt_le_one_div_add_div hq hc hqc
    (card_pos.1 ((Nat.cast_pos (α := ℝ)).1 (by linarith)))]
  gcongr ?_ + ?_
  · rw [div_le_div_iff₀ (by nlinarith [pow_pos hq (k.choose 2)]) (by positivity), one_mul]
    nlinarith [pow_pos hq (k.choose 2)]
  · rw [div_le_iff₀ (by linarith)]
    grw [sum_choose_sub_mul_pow_mul_pow_le (by linarith) (by grind [Fintype.card_pos (α := G)]) hr]
    nlinarith [mul_le_mul_of_nonneg_left hZ (by positivity :
      (0 : ℝ) ≤ k * (k ^ 4 * c ^ k / (Fintype.card G - k : ℕ)))]

end IndepNumRandomCayleySumGraphs
