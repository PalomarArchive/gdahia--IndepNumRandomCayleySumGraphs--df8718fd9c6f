/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Probability.Distributions.SetBernoulli
import CountingSetsWithSmallSumset.Probability.Distributions.SetBernoulli

/-!
# Random subsets of a finite set

The `p`-random subset of a finite type `α` has law `setBer(Set.univ, p)`. It equals a finite set `A`
with probability `setWeight p A = p ^ #A * (1 - p) ^ (Fintype.card α - #A)`, so the probability of
an event is a finite sum of weights. It misses a finite set `T` with probability `(1 - p) ^ #T`.

## Main definitions

* `setWeight p A`: the probability that the `p`-random subset of `α` is `A`.

## Main statements

* `setBernoulli_real_disjoint`: the random set misses `T` with probability `(1 - p) ^ #T`.
* `setBernoulli_real_eq_sum_setWeight`: probabilities as sums of weights.
* `sum_setWeight_disjoint`: the random set misses `T` with probability `(1 - p) ^ #T`.
* `setBernoulli_real_exists_disjoint_le`: the union bound for the events that the random set misses
  a member of a family.
-/

public section

open Finset MeasureTheory ProbabilityTheory unitInterval

namespace IndepNumRandomCayleySumGraphs

section General

variable {α : Type*}

/-- The random set misses a finite set `T` with probability `(1 - p) ^ #T`. -/
lemma setBernoulli_real_disjoint (p : I) (T : Finset α) :
    setBer((Set.univ : Set α), p).real {A | Disjoint (T : Set α) A} = (1 - p : ℝ) ^ #T := by
  have h := setBernoulli_real_setOf_forall_not_subset (u := Set.univ) (p := p)
    (t := fun x : T ↦ {x.val})
    (fun _ _ hxy ↦ disjoint_singleton.2 (Subtype.val_injective.ne hxy)) (by simp)
  simpa [Set.disjoint_left] using h

/-- The random set misses a member of `𝒯` with probability at most `∑ T ∈ 𝒯, (1 - p) ^ #T`. -/
lemma setBernoulli_real_exists_disjoint_le (p : I) (𝒯 : Finset (Finset α)) :
    setBer((Set.univ : Set α), p).real {A | ∃ T ∈ 𝒯, Disjoint (T : Set α) A} ≤
      ∑ T ∈ 𝒯, (1 - p : ℝ) ^ #T := by
  rw [(by simp [Set.ext_iff] : {A | ∃ T ∈ 𝒯, Disjoint (T : Set α) A} =
    ⋃ T ∈ 𝒯, {A | Disjoint (T : Set α) A})]
  grw [measureReal_biUnion_finset_le]
  simp [setBernoulli_real_disjoint]

end General

variable {α : Type*} [Fintype α]

/-- The probability `p ^ #A * (1 - p) ^ (Fintype.card α - #A)` that the `p`-random subset of `α` is
`A`. -/
@[expose]
noncomputable def setWeight (p : ℝ) (A : Finset α) : ℝ :=
  p ^ #A * (1 - p) ^ (Fintype.card α - #A)

/-- The weights are nonnegative. -/
lemma setWeight_nonneg (p : I) (A : Finset α) : 0 ≤ setWeight p A :=
  mul_nonneg (pow_nonneg (unitInterval.nonneg p) _) (pow_nonneg (unitInterval.one_sub_nonneg p) _)

/-- The weights sum to `1`. -/
lemma sum_setWeight (p : ℝ) : ∑ A : Finset α, setWeight p A = 1 := by
  simpa [setWeight] using Fintype.sum_pow_mul_eq_add_pow α p (1 - p)

/-- The random set misses `T` with probability `(1 - p) ^ #T`. -/
lemma sum_setWeight_disjoint [DecidableEq α] (p : ℝ) (T : Finset α) :
    ∑ A with Disjoint A T, setWeight p A = (1 - p) ^ #T := by
  rw [(by simp [Finset.ext_iff, subset_compl_iff_disjoint_right] :
      ({A | Disjoint A T} : Finset (Finset α)) = Tᶜ.powerset)]
  calc ∑ A ∈ Tᶜ.powerset, setWeight p A
      = ∑ A ∈ Tᶜ.powerset, (1 - p) ^ #T * (p ^ #A * (1 - p) ^ (#Tᶜ - #A)) := by
        congr! 1 with A hA
        rw [setWeight, mul_left_comm, ← pow_add, card_compl, (by
          grind [card_le_card (mem_powerset.1 hA), card_compl, card_le_univ T] :
          #T + (Fintype.card α - #T - #A) = Fintype.card α - #A)]
    _ = (1 - p) ^ #T := by simp [← mul_sum, sum_pow_mul_eq_add_pow]

open Classical in
/-- The probability of an event under `setBer(Set.univ, p)` is the sum of the weights of its
members. -/
lemma setBernoulli_real_eq_sum_setWeight (p : I) (S : Set (Set α)) :
    setBer((Set.univ : Set α), p).real S =
      ∑ A ∈ univ.filter fun A : Finset α ↦ (A : Set α) ∈ S, setWeight p A := by
  have hS : S = ↑((univ.filter fun A : Finset α ↦ (A : Set α) ∈ S).image
      fun A : Finset α ↦ (A : Set α)) := by
    ext s
    simpa using ⟨fun hs ↦ ⟨s.toFinite.toFinset, by simpa using hs, by simp⟩,
      fun ⟨_, hx, hxs⟩ ↦ hxs ▸ hx⟩
  conv_lhs => rw [hS]
  rw [← sum_measureReal_singleton, sum_image fun _ _ _ _ ↦ coe_inj.1]
  congr with A
  rw [setBernoulli_real_singleton p (Set.subset_univ _) Set.finite_univ, ← Set.compl_eq_univ_sdiff,
    ← coe_compl, Set.ncard_coe_finset, Set.ncard_coe_finset, card_compl, setWeight]

end IndepNumRandomCayleySumGraphs
