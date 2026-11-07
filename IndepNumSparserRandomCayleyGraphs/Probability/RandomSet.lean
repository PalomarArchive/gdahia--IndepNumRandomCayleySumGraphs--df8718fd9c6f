/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import CountingSetsWithSmallSumset.CayleySumGraph
public import Mathlib.Probability.Distributions.SetBernoulli
import CountingSetsWithSmallSumset.Probability.Distributions.SetBernoulli

/-!
# Random subsets of a finite set

The `p`-random subset of a finite type `α` has law `setBer(Set.univ, p)`. It equals a finite set
`A` with probability `setWeight p A = p ^ #A * (1 - p) ^ (#α - #A)`, so the probability of an
event is a finite sum of weights. It misses a finite set `T` with probability `(1 - p) ^ #T`.

A set `X` is independent in the Cayley sum graph of `A` exactly when its restricted sumset misses
`A`, so the independence number is at least `k` exactly when some `k`-set has restricted sumset
disjoint from `A`.

## Main definitions

* `setWeight p A`: the probability that the `p`-random subset of `α` is `A`.

## Main statements

* `setBernoulli_real_eq_sum_setWeight`: probabilities as sums of weights.
* `sum_setWeight_disjoint`: the random set misses `T` with probability `(1 - p) ^ #T`.
* `setBernoulli_real_exists_disjoint_le`: the union bound for the events that the random set
  misses a member of a family.
* `le_indepNum_cayleySumGraph_iff`: `k ≤ α(Γ_A)` iff some `k`-set has restricted sumset disjoint
  from `A`.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory unitInterval CountingSetsWithSmallSumset

namespace IndepNumSparserRandomCayleyGraphs

section General

variable {α : Type*}

/-- The random set misses a finite set `T` with probability `(1 - p) ^ #T`. -/
lemma setBernoulli_real_setOf_disjoint (p : I) (T : Finset α) :
    setBer((Set.univ : Set α), p).real {A | Disjoint (T : Set α) A} = (1 - p : ℝ) ^ #T := by
  have h := setBernoulli_real_setOf_forall_not_subset (u := Set.univ) (p := p) (κ := T)
    (t := fun k ↦ {k.1}) (fun _ _ hkl ↦ disjoint_singleton.2 fun h ↦ hkl (Subtype.ext h))
    fun _ ↦ Set.subset_univ _
  rw [(by ext; simp [Set.disjoint_left] : {A | Disjoint (T : Set α) A} =
    {s | ∀ k : T, ¬↑({k.1} : Finset α) ⊆ s}), h]
  simp

/-- **Union bound**. The random set misses some member of `𝒯` with probability at most
`∑ T ∈ 𝒯, (1 - p) ^ #T`. -/
lemma setBernoulli_real_exists_disjoint_le (p : I) (𝒯 : Finset (Finset α)) :
    setBer((Set.univ : Set α), p).real {A | ∃ T ∈ 𝒯, Disjoint (T : Set α) A} ≤
      ∑ T ∈ 𝒯, (1 - p : ℝ) ^ #T := by
  rw [(by ext; simp : {A | ∃ T ∈ 𝒯, Disjoint (T : Set α) A} =
    ⋃ T ∈ 𝒯, {A | Disjoint (T : Set α) A})]
  exact (measureReal_biUnion_finset_le _ _).trans_eq
    (sum_congr rfl fun T _ ↦ setBernoulli_real_setOf_disjoint p T)

/-- A finite set `X` is independent in the Cayley sum graph of `A` iff its restricted sumset is
disjoint from `A`. -/
lemma isIndepSet_cayleySumGraph_iff [DecidableEq α] [AddCommMagma α] {A : Set α}
    {X : Finset α} :
    (cayleySumGraph A).IsIndepSet (X : Set α) ↔ Disjoint (restrictedSumset X : Set α) A := by
  simp only [SimpleGraph.isIndepSet_iff, Set.Pairwise, mem_coe, cayleySumGraph_adj,
    Set.disjoint_left, mem_restrictedSumset]
  grind

/-- The independence number of the Cayley sum graph of `A` is at least `k` iff some `k`-set has
restricted sumset disjoint from `A`. -/
lemma le_indepNum_cayleySumGraph_iff [Finite α] [DecidableEq α] [AddCommMagma α] {A : Set α}
    {k : ℕ} :
    k ≤ (cayleySumGraph A).indepNum ↔
      ∃ X : Finset α, #X = k ∧ Disjoint (restrictedSumset X : Set α) A := by
  constructor
  · intro hk
    obtain ⟨s, hs⟩ := (cayleySumGraph A).exists_isNIndepSet_indepNum
    obtain ⟨X, hXs, rfl⟩ := exists_subset_card_eq (hk.trans_eq hs.card_eq.symm)
    exact ⟨X, rfl, isIndepSet_cayleySumGraph_iff.1 (hs.isIndepSet.mono (coe_subset.2 hXs))⟩
  · rintro ⟨X, rfl, hX⟩
    exact (isIndepSet_cayleySumGraph_iff.2 hX).card_le_indepNum

end General

variable {α : Type*} [Fintype α]

/-- The probability `p ^ #A * (1 - p) ^ (#α - #A)` that the `p`-random subset of `α` is `A`. -/
noncomputable def setWeight (p : ℝ) (A : Finset α) : ℝ :=
  p ^ #A * (1 - p) ^ (Fintype.card α - #A)

lemma setWeight_nonneg (p : I) (A : Finset α) : 0 ≤ setWeight p A := by
  unfold setWeight
  have := p.2.1
  have := p.2.2
  positivity

/-- The weights sum to `1`. -/
lemma sum_setWeight (p : ℝ) : ∑ A : Finset α, setWeight p A = 1 := by
  simpa [setWeight] using Fintype.sum_pow_mul_eq_add_pow α p (1 - p)

/-- The random set misses `T` with probability `(1 - p) ^ #T`. -/
lemma sum_setWeight_disjoint [DecidableEq α] (p : ℝ) (T : Finset α) :
    ∑ A ∈ univ.filter fun A ↦ Disjoint A T, setWeight p A = (1 - p) ^ #T := by
  rw [(by ext; simp [subset_compl_iff_disjoint_right] :
      univ.filter (fun A ↦ Disjoint A T) = Tᶜ.powerset)]
  calc ∑ A ∈ Tᶜ.powerset, setWeight p A
      = ∑ A ∈ Tᶜ.powerset, (1 - p) ^ #T * (p ^ #A * (1 - p) ^ (#Tᶜ - #A)) := by
        refine sum_congr rfl fun A hA ↦ ?_
        have hAT := card_le_card (mem_powerset.1 hA)
        have := card_le_univ T
        rw [card_compl] at hAT ⊢
        rw [setWeight, (by grind : Fintype.card α - #A = Fintype.card α - #T - #A + #T), pow_add]
        ring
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
  refine sum_congr rfl fun A _ ↦ ?_
  rw [setBernoulli_real_singleton p (Set.subset_univ _) Set.finite_univ, ← Set.compl_eq_univ_sdiff,
    ← coe_compl, Set.ncard_coe_finset, Set.ncard_coe_finset, card_compl, setWeight]

end IndepNumSparserRandomCayleyGraphs
