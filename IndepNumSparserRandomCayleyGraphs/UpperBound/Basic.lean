/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import CountingSetsWithSmallSumset.RestrictedSumsetCardSets
public import Mathlib.Probability.Distributions.SetBernoulli
import IndepNumSparserRandomCayleyGraphs.Probability.RandomSet

/-!
# Tools for the upper bound

The upper bound is a union bound over families of sets `X` whose restricted sumsets miss the
random set. This file collects the union bound for such families, the bound
`(1 - p) ^ m ≤ n ^ (-(c * m / k))` that follows from `(1 - p) ^ k ≤ n ^ (-c)`, the grouping of a
sum over sets by the size of their restricted sumset, and the decay of `x ^ s * exp (-c * x ^ a)`.

## Main statements

* `setBernoulli_real_exists_disjoint_restrictedSumset_le`: the union bound.
* `pow_le_rpow_neg_mul_div`: `(1 - p) ^ m ≤ n ^ (-(c * m / k))`.
* `sum_pow_card_restrictedSumset_le`: grouping by the size of the restricted sumset.
* `rpow_mul_exp_neg_mul_rpow_le`: an explicit bound `x ^ s * exp (-c * x ^ a) ≤ η`.
-/

@[expose] public section

open Finset Real MeasureTheory ProbabilityTheory unitInterval
  CountingSetsWithSmallSumset

namespace IndepNumSparserRandomCayleyGraphs

variable {G : Type*} [DecidableEq G] [Add G]

/-- **Union bound** for restricted sumsets. The random set misses the restricted sumset of some
member of `𝒳` with probability at most `∑ X ∈ 𝒳, (1 - p) ^ #(restrictedSumset X)`. -/
lemma setBernoulli_real_exists_disjoint_restrictedSumset_le (p : I) (𝒳 : Finset (Finset G)) :
    setBer((Set.univ : Set G), p).real
        {A | ∃ X ∈ 𝒳, Disjoint (restrictedSumset X : Set G) A} ≤
      ∑ X ∈ 𝒳, (1 - p : ℝ) ^ #(restrictedSumset X) := by
  refine (measureReal_mono ?_).trans
    ((setBernoulli_real_exists_disjoint_le p (𝒳.image restrictedSumset)).trans ?_)
  · rintro A ⟨X, hX, hXA⟩
    exact ⟨_, mem_image_of_mem _ hX, hXA⟩
  · exact sum_image_le_of_nonneg fun _ _ ↦ pow_nonneg (by simp [p.2.2]) _

/-- If `(1 - p) ^ k ≤ n ^ (-c)` with `k > 0`, then `(1 - p) ^ x ≤ n ^ (-(c * x / k))` for every
real `x ≥ 0`. -/
lemma rpow_le_rpow_neg_mul_div {q N c x : ℝ} {k : ℕ} (hq : 0 ≤ q) (hk : 0 < k) (hx : 0 ≤ x)
    (h : q ^ k ≤ N ^ (-c)) (hN : 0 ≤ N) : q ^ x ≤ N ^ (-(c * x / k)) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  calc q ^ x = (q ^ k) ^ (x / k) := by
        rw [← rpow_natCast, ← rpow_mul hq, mul_div_cancel₀ _ hk'.ne']
    _ ≤ (N ^ (-c)) ^ (x / k) := by gcongr
    _ = N ^ (-(c * x / k)) := by rw [← rpow_mul hN]; ring_nf

/-- If `(1 - p) ^ k ≤ n ^ (-c)` with `k > 0`, then `(1 - p) ^ m ≤ n ^ (-(c * m / k))`. -/
lemma pow_le_rpow_neg_mul_div {q N c : ℝ} {k : ℕ} (m : ℕ) (hq : 0 ≤ q) (hk : 0 < k)
    (h : q ^ k ≤ N ^ (-c)) (hN : 0 ≤ N) : q ^ m ≤ N ^ (-(c * m / k)) := by
  simpa using rpow_le_rpow_neg_mul_div hq hk (Nat.cast_nonneg m) h hN

variable [Fintype G]

/-- Grouping a sum over sets by the size of their restricted sumset: if every member of `𝒳` has
`k` elements and a restricted sumset whose size lies in `t`, then
`∑ X ∈ 𝒳, q ^ #(restrictedSumset X) ≤ ∑ m ∈ t, #(restrictedSumsetCardSets G k m) * q ^ m`. -/
lemma sum_pow_card_restrictedSumset_le {q : ℝ} (hq : 0 ≤ q) {k : ℕ} {𝒳 : Finset (Finset G)}
    {t : Finset ℕ} (h𝒳 : ∀ X ∈ 𝒳, #X = k ∧ #(restrictedSumset X) ∈ t) :
    ∑ X ∈ 𝒳, q ^ #(restrictedSumset X) ≤
      ∑ m ∈ t, (#(restrictedSumsetCardSets G k m) : ℝ) * q ^ m := by
  rw [← sum_fiberwise_of_maps_to (g := fun X ↦ #(restrictedSumset X)) fun X hX ↦ (h𝒳 X hX).2]
  gcongr with m
  rw [sum_congr rfl fun X hX ↦ by rw [(mem_filter.1 hX).2], sum_const, nsmul_eq_mul]
  gcongr
  intro X hX
  obtain ⟨hX, hXm⟩ := mem_filter.1 hX
  exact mem_restrictedSumsetCardSets.2 ⟨(h𝒳 X hX).1, hXm⟩

end IndepNumSparserRandomCayleyGraphs

namespace IndepNumSparserRandomCayleyGraphs

/-- `x ^ s * exp (-c * x ^ a) ≤ η` for `x ≥ ((s + 1) / (a * c)) ^ ((s + 1) / a) / η`, if
`s ≥ 0` and `a, c, η > 0`. -/
lemma rpow_mul_exp_neg_mul_rpow_le {s a c η x : ℝ} (hs : 0 ≤ s) (ha : 0 < a) (hc : 0 < c)
    (hη : 0 < η) (hx : ((s + 1) / (a * c)) ^ ((s + 1) / a) / η ≤ x) :
    x ^ s * exp (-c * x ^ a) ≤ η := by
  set r := (s + 1) / a with hr
  have hr0 : 0 < r := by positivity
  rw [(by rw [hr]; field_simp : (s + 1) / (a * c) = r / c)] at hx
  have hx0 : 0 < x := (by positivity : 0 < (r / c) ^ r / η).trans_le hx
  have hy : (c / r) ^ r * x ^ (s + 1) ≤ exp (c * x ^ a) := by
    calc (c / r) ^ r * x ^ (s + 1) = (c * x ^ a / r) ^ r := by
          rw [mul_div_right_comm, mul_rpow (by positivity) (by positivity), ← rpow_mul hx0.le,
            hr, mul_div_cancel₀ _ ha.ne']
      _ ≤ exp (c * x ^ a / r) ^ r :=
          rpow_le_rpow (by positivity) (by linarith [add_one_le_exp (c * x ^ a / r)]) hr0.le
      _ = exp (c * x ^ a) := by rw [← exp_mul, div_mul_cancel₀ _ hr0.ne']
  rw [div_le_iff₀ hη] at hx
  rw [neg_mul, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  have hcr : (c / r) ^ r * (r / c) ^ r = 1 := by
    rw [← mul_rpow (by positivity) (by positivity), div_mul_div_comm, mul_comm c r,
      div_self (by positivity), one_rpow]
  calc x ^ s = (c / r) ^ r * (r / c) ^ r * x ^ s := by rw [hcr, one_mul]
    _ ≤ (c / r) ^ r * (x * η) * x ^ s := by gcongr
    _ = η * ((c / r) ^ r * x ^ (s + 1)) := by rw [rpow_add hx0, rpow_one]; ring
    _ ≤ η * exp (c * x ^ a) := by gcongr

/-- `c * x ^ a ≤ x ^ b` for `x ≥ c ^ (1 / (b - a))`, if `a < b`, `c ≥ 0` and `x > 0`. -/
lemma mul_rpow_le_rpow {a b c x : ℝ} (hab : a < b) (hc : 0 ≤ c) (hx : 0 < x)
    (hcx : c ^ (1 / (b - a)) ≤ x) : c * x ^ a ≤ x ^ b := by
  have hc' : c ≤ x ^ (b - a) := by
    calc c = (c ^ (1 / (b - a))) ^ (b - a) := by
          rw [← rpow_mul hc, one_div_mul_cancel (sub_pos.2 hab).ne', rpow_one]
      _ ≤ x ^ (b - a) := rpow_le_rpow (by positivity) hcx (sub_pos.2 hab).le
  calc c * x ^ a ≤ x ^ (b - a) * x ^ a := by gcongr
    _ = x ^ b := by rw [← rpow_add hx, sub_add_cancel]

/-- If `k ^ (79 / 80) ≤ 6 * L` and `7 ^ 4 ≤ k`, then `k ≤ L ^ (3 / 2)`. -/
lemma le_rpow_three_div_two_of_rpow_le {k L : ℝ} (hk7 : 7 ^ 4 ≤ k) (hL : 0 ≤ L)
    (hkL : k ^ (79 / 80 : ℝ) ≤ 6 * L) : k ≤ L ^ (3 / 2 : ℝ) := by
  have hk0 : 0 < k := by linarith
  have hk : 7 * k ^ (2 / 3 : ℝ) ≤ k ^ (79 / 80 : ℝ) := by
    refine mul_rpow_le_rpow (by norm_num) (by norm_num) hk0 (le_trans ?_ hk7)
    rw [← rpow_natCast]
    exact rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  by_contra! h
  have : L < (k : ℝ) ^ (2 / 3 : ℝ) := by
    calc L = (L ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) := by
          rw [← rpow_mul hL]; norm_num
      _ < (k : ℝ) ^ (2 / 3 : ℝ) := by gcongr
  have : 0 < (k : ℝ) ^ (2 / 3 : ℝ) := by positivity
  linarith

end IndepNumSparserRandomCayleyGraphs
