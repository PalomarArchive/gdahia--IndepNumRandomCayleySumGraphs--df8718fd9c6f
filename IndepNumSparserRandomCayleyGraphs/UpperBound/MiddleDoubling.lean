/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import CountingSetsWithSmallSumset.CyclicGroups.Unfolding
public import CountingSetsWithSmallSumset.RestrictedSumsetCardSets
public import Mathlib.Probability.Distributions.SetBernoulli
import CountingSetsWithSmallSumset.CyclicGroups.RestrictedSumsetCardBounds
import CountingSetsWithSmallSumset.FreimanLemma.RestrictedSumset
import IndepNumSparserRandomCayleyGraphs.Analysis.ExpExp
import IndepNumSparserRandomCayleyGraphs.Analysis.Rpow
import IndepNumSparserRandomCayleyGraphs.UpperBound.UnionBound
import Mathlib.Combinatorics.SimpleGraph.Init

/-!
# The upper bound for sets with restricted sumset of intermediate size

Section 8.2 of Campos, Dahia and Marciano, which applies Proposition 23 of Green, *Counting sets
with small sumset, and the clique number of random Cayley graphs* (Proposition 8.5 of the paper).
The unfolding `zmodLift A : Finset ℕ` of a set `A ⊆ ZMod n` with `k` elements and restricted sumset
of size `m ≤ δ * k ^ 2 / 10` has Freiman dimension at most `(2 + 2 * δ) * m / k`, by Lemmas 21 and
22 of Green. So at most `n ^ (1 + (2 + 2 * δ) * m / k) * k ^ (4 * k)` such sets exist. With
`δ = ε / 4`, `(1 - p) ^ k ≤ n ^ (-(2 + ε))`, `k ^ (79 / 80) ≤ 6 * log n` and `k ^ (41 / 40) < m`,
each term of the union bound is at most `exp (-(ε / 48) * k ^ (81 / 80))`.

## Main statements

* `freimanDim_zmodLift_le_mul_div`: the Freiman dimension of the unfolding.
* `card_restrictedSumsetCardSets_zmod_le_rpow`: the count of Proposition 8.5.
* `setBernoulli_real_exists_rpow_lt_card_restrictedSumset_lt_le`: the bound for sets with restricted
  sumset of size between `k ^ (41 / 40)` and `ε * k ^ 2 / 40`, for `k ≥ exp (exp (10 ^ 4 / ε))`.
-/

public section

open Finset Real MeasureTheory ProbabilityTheory unitInterval CountingSetsWithSmallSumset
  SumOfSetsInSeveralDimensions
open scoped Pointwise

namespace IndepNumSparserRandomCayleyGraphs

variable {N : ℕ} [NeZero N]

/-- If `A ⊆ ZMod N` has `k` elements and a restricted sumset of size `m ≤ δ * k ^ 2 / 10`, with
`0 < δ ≤ 1` and `5 ≤ 3 * δ * k`, then its unfolding has Freiman dimension at most
`(2 + 2 * δ) * m / k`. -/
lemma freimanDim_zmodLift_le_mul_div {A : Finset (ZMod N)} {k m : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hA : #A = k) (hAm : #(restrictedSumset A) = m) (hk : 5 ≤ 3 * δ * k)
    (hm : m ≤ δ * k ^ 2 / 10) : freimanDim (zmodLift A) ≤ (2 + 2 * δ) * m / k := by
  have hk0 : (0 : ℝ) < k := by nlinarith
  have h22 := freimanDim_zmodLift_le (card_pos.1 (by exact_mod_cast hA ▸ hk0))
  have h21 := (freimanDim_mul_le_card_restrictedSumset (zmodLift A)).trans
    (by exact_mod_cast hAm ▸ card_restrictedSumset_zmodLift_le A :
      (#(restrictedSumset (zmodLift A)) : ℝ) ≤ 2 * m)
  rw [card_zmodLift, hA] at h21
  rw [hA, hAm, le_div_iff₀ hk0] at h22
  have hdk : freimanDim (zmodLift A) * k * (1 - δ / 2) ≤ 2 * m := by
    nlinarith [mul_le_mul_of_nonneg_left hk
      (Nat.cast_nonneg (freimanDim (zmodLift A)) : (0 : ℝ) ≤ _)]
  rw [le_div_iff₀ hk0]
  by_contra! h
  nlinarith [mul_lt_mul_of_pos_right h (by linarith : (0 : ℝ) < 1 - δ / 2),
    mul_nonneg (mul_nonneg hδ.le (by linarith : (0 : ℝ) ≤ 1 - δ)) (Nat.cast_nonneg m :
      (0 : ℝ) ≤ m)]

variable (N) in
/-- **Proposition 8.5**, Green's count. If `0 < δ ≤ 1`, `5 ≤ 3 * δ * k` and `m ≤ δ * k ^ 2 / 10`,
then at most `N ^ (1 + (2 + 2 * δ) * m / k) * k ^ (4 * k)` sets `A ⊆ ZMod N` have `k` elements and a
restricted sumset of size `m`. -/
lemma card_restrictedSumsetCardSets_zmod_le_rpow {k m : ℕ} {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hk : 5 ≤ 3 * δ * k) (hm : m ≤ δ * k ^ 2 / 10) :
    #(restrictedSumsetCardSets (ZMod N) k m) ≤
      (N : ℝ) ^ (1 + (2 + 2 * δ) * m / k) * k ^ (4 * k) := by
  grw [card_restrictedSumsetCardSets_zmod_le_of_freimanDim_le N (r := ⌊(2 + 2 * δ) * m / k⌋₊)
    (by exact_mod_cast (by nlinarith : (0 : ℝ) < k))]
  · push_cast
    gcongr
    rw [← rpow_natCast]
    apply rpow_le_rpow_of_exponent_le (by exact_mod_cast NeZero.one_le)
    push_cast
    linarith [Nat.floor_le (by positivity : (0 : ℝ) ≤ (2 + 2 * δ) * m / k)]
  · intro A hA
    obtain ⟨hAk, hAm⟩ := mem_restrictedSumsetCardSets.1 hA
    exact Nat.le_floor (freimanDim_zmodLift_le_mul_div hδ hδ1 hAk hAm hk hm)

/-- A term of the sum over sizes of restricted sumsets: if
`S ≤ n ^ (1 + (2 + ε / 2) * m / k) * k ^ (4 * k)`, `q ^ k ≤ n ^ (-(2 + ε))` with `0 ≤ q`,
`k ^ (41 / 40) < m`, `k ^ (79 / 80) ≤ 6 * log n`, `4 ≤ ε * k ^ (1 / 40)` and
`4 * k * log k ≤ ε / 48 * k ^ (81 / 80)`, then `S * q ^ m ≤ exp (-(ε / 48) * k ^ (81 / 80))`. -/
private lemma mul_pow_le_exp_of_le_rpow_mul_pow {n k m : ℕ} {S q ε : ℝ} (hn : 1 ≤ n) (hk : 0 < k)
    (hε : 0 < ε) (hq : 0 ≤ q) (hS : S ≤ n ^ (1 + (2 + ε / 2) * m / k) * k ^ (4 * k))
    (hqk : q ^ k ≤ n ^ (-(2 + ε))) (hm : (k : ℝ) ^ (41 / 40 : ℝ) < m)
    (hkn : k ^ (79 / 80 : ℝ) ≤ 6 * log n) (hεk : 4 ≤ ε * k ^ (1 / 40 : ℝ))
    (hlog : 4 * k * log k ≤ ε / 48 * k ^ (81 / 80 : ℝ)) :
    S * q ^ m ≤ exp (-(ε / 48) * k ^ (81 / 80 : ℝ)) := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hk0 : (0 : ℝ) < k := by positivity
  have hmk : (k : ℝ) ^ (1 / 40 : ℝ) ≤ m / k := by
    rw [le_div_iff₀ hk0, ← rpow_add_one hk0.ne', (by norm_num : (1 / 40 : ℝ) + 1 = 41 / 40)]
    exact hm.le
  calc S * q ^ m ≤ (n : ℝ) ^ (1 + (2 + ε / 2) * m / k) * k ^ (4 * k) *
        (n : ℝ) ^ (-((2 + ε) * m / k)) := by
        grw [hS, pow_le_rpow_neg_mul_div m hq hk hqk hn0.le]
    _ = exp ((1 - ε / 2 * (m / k)) * log n + 4 * k * log k) := by
        rw [mul_right_comm, ← rpow_add hn0, rpow_def_of_pos hn0, ← exp_log (by positivity :
          (0 : ℝ) < (k : ℝ) ^ (4 * k)), ← exp_add, log_pow]
        push_cast
        ring_nf
    _ ≤ exp (-(ε / 48) * (k : ℝ) ^ (81 / 80 : ℝ)) := by
        rw [exp_le_exp]
        rw [← (by norm_num : (1 / 40 : ℝ) + 79 / 80 = 81 / 80), rpow_add hk0] at hlog ⊢
        have h₁ : 1 - ε / 2 * (m / k) ≤ -(ε / 4) * (k : ℝ) ^ (1 / 40 : ℝ) := by
          nlinarith [mul_le_mul_of_nonneg_left hmk hε.le]
        nlinarith [mul_le_mul_of_nonneg_right h₁ (log_nonneg (by exact_mod_cast hn : (1 : ℝ) ≤ n)),
          mul_le_mul_of_nonneg_left hkn
            (by positivity : 0 ≤ ε / 24 * (k : ℝ) ^ (1 / 40 : ℝ)),
          (by positivity : 0 ≤ (k : ℝ) ^ (1 / 40 : ℝ))]

/-- If `0 < ε ≤ 1` and `exp (exp (10 ^ 4 / ε)) ≤ k`, then `4 * k * log k ≤ ε / 48 * k ^ (81 / 80)`.
-/
private lemma four_mul_mul_log_le_rpow {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {k : ℕ}
    (hk : exp (exp (10 ^ 4 / ε)) ≤ k) : 4 * k * log k ≤ ε / 48 * k ^ (81 / 80 : ℝ) := by
  have hk0 : (0 : ℝ) < k := (exp_pos _).trans_le hk
  have hu := (div_le_iff₀ hε).1 (div_le_rpow_of_exp_exp_le (a := 1 / 160) (c := 30720) hε hε1
    (by norm_num) (by norm_num) (by norm_num) hk)
  have hsplit : (k : ℝ) ^ (81 / 80 : ℝ) = k * ((k : ℝ) ^ (1 / 160 : ℝ)) ^ 2 := by
    rw [← rpow_natCast, ← rpow_mul hk0.le, ← rpow_one_add' hk0.le (by norm_num)]
    norm_num
  rw [hsplit]
  nlinarith [mul_le_mul_of_nonneg_left (log_le_rpow_div hk0.le (by norm_num : (0 : ℝ) < 1 / 160))
      (by positivity : (0 : ℝ) ≤ 4 * k),
    mul_le_mul_of_nonneg_left hu (by positivity : (0 : ℝ) ≤ k * (k : ℝ) ^ (1 / 160 : ℝ)),
    (by positivity : 0 ≤ (k : ℝ) ^ (1 / 160 : ℝ))]

/-- If `0 < ε ≤ 1` and `exp (exp (10 ^ 4 / ε)) ≤ k`, then the at most `k ^ 2 + 1` terms of the sum
over sizes of restricted sumsets, each at most `exp (-(ε / 48) * k ^ (81 / 80))`, sum to at most
`1 / k`. -/
private lemma sq_add_one_mul_exp_le_one_div {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {k : ℕ}
    (hk : exp (exp (10 ^ 4 / ε)) ≤ k) :
    (k ^ 2 + 1) * exp (-(ε / 48) * k ^ (81 / 80 : ℝ)) ≤ 1 / k := by
  refine sq_add_one_mul_exp_neg_mul_rpow_le_one_div (by norm_num) (by positivity)
    (one_le_of_exp_exp_le hk) ?_
  calc 2 * (4 / (81 / 80 * (ε / 48))) ^ (4 / (81 / 80) : ℝ)
      = 2 * (15360 / 81 / ε) ^ (320 / 81 : ℝ) := by ring_nf
    _ ≤ k := (mul_rpow_le_exp_exp hε hε1 (by norm_num) (by norm_num) (by positivity)
        (by norm_num [field]) (by norm_num) (by norm_num)).trans hk

/-- Sets with restricted sumset of intermediate size. Let `0 < ε ≤ 1` and
`k ≥ exp (exp (10 ^ 4 / ε))`. If `n` is prime, `(1 - p) ^ k ≤ n ^ (-(2 + ε))` and
`k ^ (79 / 80) ≤ 6 * log n`, then with probability at most `1 / k` the restricted sumset of some
`k`-set `X ⊆ ZMod n` with `k ^ (41 / 40) < #(restrictedSumset X) < ε * k ^ 2 / 40` misses the
`p`-random set. -/
lemma setBernoulli_real_exists_rpow_lt_card_restrictedSumset_lt_le {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) {k : ℕ} (hk : exp (exp (10 ^ 4 / ε)) ≤ k) (n : ℕ) [Fact n.Prime] (p : I)
    (hqk : (1 - p : ℝ) ^ k ≤ n ^ (-(2 + ε))) (hkn : k ^ (79 / 80 : ℝ) ≤ 6 * log n) :
    setBer((Set.univ : Set (ZMod n)), p).real {A | ∃ X : Finset (ZMod n), #X = k ∧
      (k : ℝ) ^ (41 / 40 : ℝ) < #(restrictedSumset X) ∧ #(restrictedSumset X) < ε * k ^ 2 / 40 ∧
        Disjoint (restrictedSumset X : Set (ZMod n)) A} ≤ 1 / k := by
  have hεk : 4 ≤ ε * (k : ℝ) ^ (1 / 40 : ℝ) := (div_le_iff₀' hε).1
    (div_le_rpow_of_exp_exp_le hε hε1 (by norm_num) (by norm_num) (by norm_num) hk)
  have hk5 : 5 ≤ 3 * (ε / 4) * k := by
    linarith [(div_le_iff₀' hε).1 ((div_le_rpow_of_exp_exp_le (a := 1) (c := 20 / 3) hε hε1
      (by norm_num) (by norm_num) (by norm_num) hk).trans_eq (rpow_one _))]
  grw [← sq_add_one_mul_exp_le_one_div hε hε1 hk,
    ← setBernoulli_real_exists_card_restrictedSumset_disjoint_le (n := n) p
      (fun m : ℕ ↦ (k : ℝ) ^ (41 / 40 : ℝ) < m ∧ m < ε * k ^ 2 / 40) (exp_pos _).le ?_]
  · simp [and_assoc]
  · rintro m - ⟨hm₁, hm₂⟩
    exact mul_pow_le_exp_of_le_rpow_mul_pow (Fact.out : n.Prime).one_lt.le
      (by exact_mod_cast one_le_of_exp_exp_le hk) hε (unitInterval.one_sub_nonneg p)
      ((card_restrictedSumsetCardSets_zmod_le_rpow n (by positivity) (by linarith) hk5
        (by linarith)).trans_eq (by ring_nf)) hqk hm₁ hkn hεk (four_mul_mul_log_le_rpow hε hε1 hk)

end IndepNumSparserRandomCayleyGraphs
