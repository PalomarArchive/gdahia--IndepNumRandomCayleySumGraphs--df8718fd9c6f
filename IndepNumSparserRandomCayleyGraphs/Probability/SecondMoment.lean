/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import IndepNumSparserRandomCayleyGraphs.Probability.RandomSet

/-!
# The second moment method for random subsets

Sums of the weights `setWeight p A` over the finite sets `A ⊆ α` are expectations for the `p`-random
subset of `α`. Chebyshev's inequality for these weights, applied to the number of indices `i ∈ s`
such that the random set misses `T i`, bounds the probability that the random set meets every `T i`
by `(μ + Δ) / μ ^ 2`. Here `μ = ∑ i ∈ s, (1 - p) ^ #(T i)` is the mean and `Δ` is the sum of
`(1 - p) ^ #(T i ∪ T j)` over the pairs of intersecting `T i` and `T j`.

## Main statements

* `sum_setWeight_filter_eq_zero_mul_sq_le`: Chebyshev's inequality for the weights.
* `sum_setWeight_forall_not_disjoint_mul_sq_le`: the second moment method for the events that the
  random set misses given finite sets.
-/

public section

open Finset unitInterval

namespace IndepNumSparserRandomCayleyGraphs

variable {α ι : Type*} [Fintype α]

/-- The variance of `f` under the weights `setWeight p` is its second moment minus the square of its
mean. -/
private lemma sum_setWeight_mul_sub_sq (p : ℝ) (f : Finset α → ℝ) :
    ∑ A, setWeight p A * (f A - ∑ B, setWeight p B * f B) ^ 2 =
      ∑ A, setWeight p A * f A ^ 2 - (∑ A, setWeight p A * f A) ^ 2 := by
  set E := ∑ B, setWeight p B * f B
  calc ∑ A, setWeight p A * (f A - E) ^ 2
      = ∑ A, (setWeight p A * f A ^ 2 - 2 * E * (setWeight p A * f A) + E ^ 2 * setWeight p A) := by
        congr with A
        ring
    _ = _ := by
        rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, sum_setWeight]
        ring

/-- **Chebyshev's inequality** for the weights `setWeight p`: the weight of the sets `A` with
`f A = 0` times the square of the mean of `f` is at most the variance of `f`. -/
lemma sum_setWeight_filter_eq_zero_mul_sq_le (p : I) (f : Finset α → ℝ) :
    (∑ A with f A = 0, setWeight p A) * (∑ A, setWeight p A * f A) ^ 2 ≤
      ∑ A, setWeight p A * f A ^ 2 - (∑ A, setWeight p A * f A) ^ 2 := by
  rw [← sum_setWeight_mul_sub_sq, sum_mul]
  grw [← sum_le_sum_of_subset_of_nonneg (filter_subset (fun A ↦ f A = 0) univ)
    fun A _ _ ↦ mul_nonneg (setWeight_nonneg p A) (sq_nonneg _)]
  apply sum_le_sum
  intro A hA
  obtain ⟨-, hA⟩ := mem_filter.1 hA
  simp [hA]

variable [DecidableEq α]

/-- The random set misses `T i` for `∑ i ∈ s, (1 - p) ^ #(T i)` indices `i ∈ s` on average. -/
private lemma sum_setWeight_mul_sum_ite_disjoint (p : I) (s : Finset ι) (T : ι → Finset α) :
    ∑ A, setWeight p A * ∑ i ∈ s, (if Disjoint A (T i) then (1 : ℝ) else 0) =
      ∑ i ∈ s, (1 - p : ℝ) ^ #(T i) := by
  simp_rw [mul_sum, mul_ite, mul_one, mul_zero]
  rw [sum_comm]
  congr with i
  rw [← sum_filter, sum_setWeight_disjoint]

/-- The second moment of the number of indices `i ∈ s` such that the random set misses `T i`. -/
private lemma sum_setWeight_mul_sum_ite_disjoint_sq (p : I) (s : Finset ι) (T : ι → Finset α) :
    ∑ A, setWeight p A * (∑ i ∈ s, (if Disjoint A (T i) then (1 : ℝ) else 0)) ^ 2 =
      ∑ i ∈ s, ∑ j ∈ s, (1 - p : ℝ) ^ #(T i ∪ T j) := by
  simp_rw [sq, sum_mul_sum, ite_zero_mul_ite_zero, mul_one, ← disjoint_union_right, mul_sum,
    mul_ite, mul_one, mul_zero]
  rw [sum_comm]
  congr with i
  rw [sum_comm]
  congr with j
  rw [← sum_filter, sum_setWeight_disjoint]

/-- **The second moment method**. The random set meets every `T i`, `i ∈ s`, with probability at
most `(μ + Δ) / μ ^ 2`, where `μ = ∑ i ∈ s, (1 - p) ^ #(T i)` and `Δ` is the sum of
`(1 - p) ^ #(T i ∪ T j)` over the pairs of intersecting `T i` and `T j`. -/
lemma sum_setWeight_forall_not_disjoint_mul_sq_le (p : I) (s : Finset ι) (T : ι → Finset α) :
    (∑ A with ∀ i ∈ s, ¬Disjoint A (T i), setWeight p A) * (∑ i ∈ s, (1 - p : ℝ) ^ #(T i)) ^ 2 ≤
      ∑ i ∈ s, (1 - p : ℝ) ^ #(T i) +
        ∑ i ∈ s, ∑ j ∈ s with ¬Disjoint (T i) (T j), (1 - p : ℝ) ^ #(T i ∪ T j) := by
  have h := sum_setWeight_filter_eq_zero_mul_sq_le p
    fun A ↦ ∑ i ∈ s, if Disjoint A (T i) then (1 : ℝ) else 0
  rw [sum_setWeight_mul_sum_ite_disjoint, sum_setWeight_mul_sum_ite_disjoint_sq] at h
  simp only [sum_boole, Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff] at h
  grw [h]
  refine le_add_of_nonneg_of_le (sum_nonneg fun i _ ↦ pow_nonneg (one_sub_nonneg p) _) ?_
  rw [sq, sum_mul_sum, ← sum_sub_distrib]
  gcongr with i
  rw [← sum_sub_distrib, sum_filter]
  gcongr with j
  by_cases hd : Disjoint (T i) (T j)
  · simp [hd, card_union_of_disjoint hd, pow_add]
  · simp only [hd, not_false_eq_true, ite_true, sub_le_self_iff]
    exact mul_nonneg (pow_nonneg (one_sub_nonneg p) _) (pow_nonneg (one_sub_nonneg p) _)

end IndepNumSparserRandomCayleyGraphs
