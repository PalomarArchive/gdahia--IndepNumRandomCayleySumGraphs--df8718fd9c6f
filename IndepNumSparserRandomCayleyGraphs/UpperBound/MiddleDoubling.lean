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
import IndepNumSparserRandomCayleyGraphs.UpperBound.Basic
import Mathlib.Combinatorics.SimpleGraph.Init

/-!
# The upper bound for sets with restricted sumset of intermediate size

Section 8.2 of Campos, Dahia and Marciano, which applies Proposition 23 of Green, *Counting sets
with small sumset, and the clique number of random Cayley graphs* (Proposition 8.5 of the paper).
The unfolding `zmodLift A ⊆ ℕ` of a set `A ⊆ ZMod n` with `k` elements and restricted sumset of
size `m ≤ δ * k ^ 2 / 10` has Freiman dimension at most `(2 + 2 * δ) * m / k`, by Lemmas 21 and 22
of Green. So at most `n ^ (1 + (2 + 2 * δ) * m / k) * k ^ (4 * k)` such sets exist. With
`δ = ε / 4`, `(1 - p) ^ k ≤ n ^ (-(2 + ε))`, `k ^ (79 / 80) ≤ 6 * log n` and
`k ^ (41 / 40) < m`, each term of the union bound is at most `exp (-(ε / 48) * k ^ (81 / 80))`.

## Main statements

* `freimanDim_zmodLift_le_mul_div`: the Freiman dimension of the unfolding.
* `card_restrictedSumsetCardSets_zmod_le_rpow`: the count of Proposition 8.5.
* `setBernoulli_real_exists_rpow_lt_card_restrictedSumset_lt_le`: the bound for sets with
  restricted sumset of size between `k ^ (41 / 40)` and `ε * k ^ 2 / 40`, for
  `k ≥ exp (exp (10 ^ 4 / ε))`.
-/

@[expose] public section

open Finset Real MeasureTheory ProbabilityTheory unitInterval CountingSetsWithSmallSumset
  SumOfSetsInSeveralDimensions
open scoped Pointwise

namespace IndepNumSparserRandomCayleyGraphs

variable {N : ℕ} [NeZero N]

/-- If `A ⊆ ZMod N` has `k` elements and a restricted sumset of size `m ≤ δ * k ^ 2 / 10`, with
`0 < δ ≤ 1` and `3 * δ * k ≥ 5`, then its unfolding has Freiman dimension at most
`(2 + 2 * δ) * m / k`. -/
lemma freimanDim_zmodLift_le_mul_div {A : Finset (ZMod N)} {k m : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hA : #A = k) (hAm : #(restrictedSumset A) = m) (hk : 5 ≤ 3 * δ * k)
    (hm : m ≤ δ * k ^ 2 / 10) : freimanDim (zmodLift A) ≤ (2 + 2 * δ) * m / k := by
  have hk0 : (0 : ℝ) < k := by nlinarith
  have hAne : A.Nonempty := card_pos.1 (by exact_mod_cast hA ▸ hk0)
  have h22 := freimanDim_zmodLift_le hAne
  have h21 := freimanDim_mul_le_card_restrictedSumset (zmodLift A)
  have h2 : (#(restrictedSumset (zmodLift A)) : ℝ) ≤ 2 * m := by
    exact_mod_cast hAm ▸ card_restrictedSumset_zmodLift_le A
  rw [card_zmodLift, hA] at h21
  rw [hA, hAm] at h22
  set d : ℝ := (freimanDim (zmodLift A) : ℝ)
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  have hdk : d ≤ 2 / 5 * δ * k := by
    rw [le_div_iff₀ hk0] at h22
    nlinarith
  have hdk' : d * k * (1 - δ / 2) ≤ 2 * m := by
    nlinarith [mul_le_mul_of_nonneg_left hdk hd0, mul_le_mul_of_nonneg_left hk hd0]
  rw [le_div_iff₀ hk0]
  by_contra! h
  nlinarith [mul_lt_mul_of_pos_right h (by linarith : (0 : ℝ) < 1 - δ / 2),
    mul_nonneg (mul_nonneg hδ.le (by linarith : (0 : ℝ) ≤ 1 - δ)) (Nat.cast_nonneg m :
      (0 : ℝ) ≤ m)]

/-- **Proposition 8.5**, Green's count. If `0 < δ ≤ 1`, `3 * δ * k ≥ 5` and
`m ≤ δ * k ^ 2 / 10`, then at most `N ^ (1 + (2 + 2 * δ) * m / k) * k ^ (4 * k)` sets
`A ⊆ ZMod N` have `k` elements and a restricted sumset of size `m`. -/
lemma card_restrictedSumsetCardSets_zmod_le_rpow {k m : ℕ} {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hk : 5 ≤ 3 * δ * k) (hm : m ≤ δ * k ^ 2 / 10) :
    #(restrictedSumsetCardSets (ZMod N) k m) ≤
      (N : ℝ) ^ (1 + (2 + 2 * δ) * m / k) * k ^ (4 * k) := by
  have hk0 : 0 < k := by
    have : (0 : ℝ) < k := by nlinarith
    exact_mod_cast this
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.one_le
  refine (Nat.cast_le.2 (card_restrictedSumsetCardSets_zmod_le_of_freimanDim_le N
    (r := ⌊(2 + 2 * δ) * m / k⌋₊) hk0 fun A hA ↦ Nat.le_floor ?_)).trans ?_
  · obtain ⟨hAk, hAm⟩ := mem_restrictedSumsetCardSets.1 hA
    exact freimanDim_zmodLift_le_mul_div hδ hδ1 hAk hAm hk hm
  · push_cast
    gcongr
    rw [← rpow_natCast]
    exact rpow_le_rpow_of_exponent_le hN (by
      push_cast
      linarith [Nat.floor_le (by positivity : (0 : ℝ) ≤ (2 + 2 * δ) * m / k)])

/-- A term of the sum over sizes of restricted sumsets: if
`#S ≤ n ^ (1 + (2 + ε / 2) * m / k) * k ^ (4 * k)`, `(1 - p) ^ k ≤ n ^ (-(2 + ε))`,
`k ^ (41 / 40) < m`, `k ^ (79 / 80) ≤ 6 * log n`, `ε * k ^ (1 / 40) ≥ 4` and
`4 * k * log k ≤ (ε / 48) * k ^ (81 / 80)`, then
`#S * (1 - p) ^ m ≤ exp (-(ε / 48) * k ^ (81 / 80))`. -/
lemma mul_pow_le_exp_of_le_rpow_mul_pow {n k m : ℕ} {S q ε : ℝ} (hn : 1 ≤ n) (hk : 0 < k)
    (hε : 0 < ε) (hq : 0 ≤ q) (hS : S ≤ (n : ℝ) ^ (1 + (2 + ε / 2) * m / k) * k ^ (4 * k))
    (hqk : q ^ k ≤ (n : ℝ) ^ (-(2 + ε))) (hm : (k : ℝ) ^ (41 / 40 : ℝ) < m)
    (hkn : (k : ℝ) ^ (79 / 80 : ℝ) ≤ 6 * log n) (hεk : 4 ≤ ε * (k : ℝ) ^ (1 / 40 : ℝ))
    (hlog : 4 * k * log k ≤ ε / 48 * (k : ℝ) ^ (81 / 80 : ℝ)) :
    S * q ^ m ≤ exp (-(ε / 48) * (k : ℝ) ^ (81 / 80 : ℝ)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hL : 0 ≤ log n := log_nonneg (by exact_mod_cast hn)
  have hmk : (k : ℝ) ^ (1 / 40 : ℝ) ≤ m / k := by
    rw [le_div_iff₀ hk0, ← rpow_add_one hk0.ne']
    norm_num
    exact hm.le
  have hsplit : (k : ℝ) ^ (81 / 80 : ℝ) = (k : ℝ) ^ (1 / 40 : ℝ) * (k : ℝ) ^ (79 / 80 : ℝ) := by
    rw [← rpow_add hk0]
    norm_num
  calc S * q ^ m ≤ (n : ℝ) ^ (1 + (2 + ε / 2) * m / k) * k ^ (4 * k) *
        (n : ℝ) ^ (-((2 + ε) * m / k)) :=
        mul_le_mul hS (pow_le_rpow_neg_mul_div m hq hk hqk hn0.le) (pow_nonneg hq m)
          (by positivity)
    _ = exp ((1 - ε / 2 * (m / k)) * log n + 4 * k * log k) := by
        rw [mul_right_comm, ← rpow_add hn0, rpow_def_of_pos hn0, ← exp_log (by positivity :
          (0 : ℝ) < (k : ℝ) ^ (4 * k)), ← exp_add, log_pow]
        push_cast
        ring_nf
    _ ≤ exp (-(ε / 48) * (k : ℝ) ^ (81 / 80 : ℝ)) := by
        rw [exp_le_exp, hsplit]
        have h₁ : 1 - ε / 2 * (m / k) ≤ -(ε / 4) * (k : ℝ) ^ (1 / 40 : ℝ) := by
          nlinarith [mul_le_mul_of_nonneg_left hmk hε.le]
        have hk40 : 0 ≤ (k : ℝ) ^ (1 / 40 : ℝ) := by positivity
        nlinarith [mul_le_mul_of_nonneg_right h₁ hL, mul_le_mul_of_nonneg_left hkn
          (by positivity : 0 ≤ ε / 24 * (k : ℝ) ^ (1 / 40 : ℝ))]

/-- If `0 < ε ≤ 1`, `c * b ≤ 10 ^ 7 * a` and `x ≥ exp (exp (10 ^ 4 / ε))`, then
`(c / ε) ^ b ≤ x ^ a`. -/
lemma div_rpow_le_rpow_of_exp_exp_le {ε a b c x : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hb : 0 ≤ b)
    (hc : 0 < c) (hcb : c * b ≤ 10 ^ 7 * a) (hx : exp (exp (10 ^ 4 / ε)) ≤ x) :
    (c / ε) ^ b ≤ x ^ a := by
  have hx0 : 0 < x := (exp_pos _).trans_le hx
  have hL : 10 ^ 7 / ε ≤ log x := by
    calc 10 ^ 7 / ε ≤ (10 ^ 4 / ε) ^ 2 / 2 := by
          rw [div_pow, div_div, div_le_div_iff₀ hε (by positivity)]
          nlinarith
      _ ≤ exp (10 ^ 4 / ε) := by
          simpa using pow_div_factorial_le_exp (x := 10 ^ 4 / ε) (by positivity) 2
      _ ≤ log x := (le_log_iff_exp_le hx0).2 hx
  rw [← log_le_log_iff (by positivity) (by positivity), log_rpow (by positivity),
    log_rpow hx0]
  calc b * log (c / ε) ≤ b * (c / ε) := by
        grw [log_le_sub_one_of_pos (by positivity : 0 < c / ε)]
        linarith
    _ ≤ a * (10 ^ 7 / ε) := by
        rw [← mul_div_assoc, ← mul_div_assoc]
        exact div_le_div_of_nonneg_right (by linarith) hε.le
    _ ≤ a * log x := by
        have ha : 0 ≤ a := by nlinarith
        gcongr

/-- **Sets with restricted sumset of intermediate size**. Let `0 < ε ≤ 1` and
`k ≥ exp (exp (10 ^ 4 / ε))`. If `n` is prime, `(1 - p) ^ k ≤ n ^ (-(2 + ε))` and
`k ^ (79 / 80) ≤ 6 * log n`, then with probability at most `1 / k` the restricted sumset of some
`k`-set `X ⊆ ZMod n` with `k ^ (41 / 40) < #(restrictedSumset X) < ε * k ^ 2 / 40` misses the
`p`-random set. -/
theorem setBernoulli_real_exists_rpow_lt_card_restrictedSumset_lt_le {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) {k : ℕ} (hk : exp (exp (10 ^ 4 / ε)) ≤ k) :
    ∀ (n : ℕ) [Fact n.Prime] (p : I),
      (1 - p : ℝ) ^ k ≤ (n : ℝ) ^ (-(2 + ε)) → (k : ℝ) ^ (79 / 80 : ℝ) ≤ 6 * log n →
      setBer((Set.univ : Set (ZMod n)), p).real {A | ∃ X : Finset (ZMod n), #X = k ∧
        (k : ℝ) ^ (41 / 40 : ℝ) < #(restrictedSumset X) ∧
          #(restrictedSumset X) < ε * k ^ 2 / 40 ∧
            Disjoint (restrictedSumset X : Set (ZMod n)) A} ≤ 1 / k := by
  intro n _ p hqk hkn
  have hk0 : (0 : ℝ) < k := (exp_pos _).trans_le hk
  have hk₁ : 1 ≤ k := by exact_mod_cast (one_le_exp (exp_pos _).le).trans hk
  have hk_log : 4 * k * log k ≤ ε / 48 * (k : ℝ) ^ (81 / 80 : ℝ) := by
    have hu : (30720 / ε) ^ (1 : ℝ) ≤ (k : ℝ) ^ (1 / 160 : ℝ) :=
      div_rpow_le_rpow_of_exp_exp_le hε hε1 (by norm_num) (by norm_num) (by norm_num) hk
    rw [rpow_one, div_le_iff₀ hε] at hu
    have hlk := log_le_rpow_div hk0.le (by norm_num : (0 : ℝ) < 1 / 160)
    have hsplit : (k : ℝ) ^ (81 / 80 : ℝ) = k * ((k : ℝ) ^ (1 / 160 : ℝ)) ^ 2 := by
      rw [← rpow_natCast, ← rpow_mul hk0.le, ← rpow_one_add' hk0.le (by norm_num)]
      norm_num
    rw [hsplit]
    have hu0 : 0 ≤ (k : ℝ) ^ (1 / 160 : ℝ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hlk (by positivity : (0 : ℝ) ≤ 4 * k),
      mul_le_mul_of_nonneg_left hu (by positivity : (0 : ℝ) ≤ k * (k : ℝ) ^ (1 / 160 : ℝ))]
  have hεk : 4 ≤ ε * (k : ℝ) ^ (1 / 40 : ℝ) := by
    have h := div_rpow_le_rpow_of_exp_exp_le (a := 1 / 40) (b := 1) (c := 4) hε hε1
      (by norm_num) (by norm_num) (by norm_num) hk
    rw [rpow_one, div_le_iff₀ hε] at h
    linarith
  have hk5' : 5 ≤ 3 * (ε / 4) * k := by
    have h := div_rpow_le_rpow_of_exp_exp_le (a := 1) (b := 1) (c := 20 / 3) hε hε1
      (by norm_num) (by norm_num) (by norm_num) hk
    rw [rpow_one, rpow_one, div_le_iff₀ hε] at h
    linarith
  have hexp : (k : ℝ) ^ (3 : ℝ) * exp (-(ε / 48) * (k : ℝ) ^ (81 / 80 : ℝ)) ≤ 1 / 2 := by
    refine rpow_mul_exp_neg_mul_rpow_le (by norm_num) (by norm_num) (by positivity)
      (by norm_num) ?_
    calc ((3 + 1) / (81 / 80 * (ε / 48))) ^ ((3 + 1) / (81 / 80) : ℝ) / (1 / 2)
        = 2 * (15360 / 81 / ε) ^ (320 / 81 : ℝ) := by
          field_simp
          norm_num
      _ ≤ 2 ^ (320 / 81 : ℝ) * (15360 / 81 / ε) ^ (320 / 81 : ℝ) := by
          gcongr
          exact self_le_rpow_of_one_le (by norm_num) (by norm_num)
      _ = (30720 / 81 / ε) ^ (320 / 81 : ℝ) := by
          rw [← mul_rpow (by norm_num) (by positivity)]
          ring_nf
      _ ≤ (k : ℝ) ^ (1 : ℝ) :=
          div_rpow_le_rpow_of_exp_exp_le hε hε1 (by norm_num) (by norm_num) (by norm_num) hk
      _ = k := rpow_one _
  have hn : 1 ≤ n := (Fact.out : n.Prime).one_lt.le
  have hq : (0 : ℝ) ≤ 1 - p := by simp [p.2.2]
  set 𝒳 : Finset (Finset (ZMod n)) := {X | #X = k ∧
    (k : ℝ) ^ (41 / 40 : ℝ) < #(restrictedSumset X) ∧ #(restrictedSumset X) < ε * k ^ 2 / 40}
    with h𝒳
  set t : Finset ℕ := {m ∈ range (k ^ 2 + 1) |
    (k : ℝ) ^ (41 / 40 : ℝ) < m ∧ (m : ℝ) < ε * k ^ 2 / 40} with ht
  calc _ ≤ setBer((Set.univ : Set (ZMod n)), p).real
        {A | ∃ X ∈ 𝒳, Disjoint (restrictedSumset X : Set (ZMod n)) A} := by
        refine measureReal_mono ?_
        rintro A ⟨X, hXk, hXm, hXm', hXA⟩
        exact ⟨X, by simp [h𝒳, hXk, hXm, hXm'], hXA⟩
    _ ≤ ∑ X ∈ 𝒳, (1 - p : ℝ) ^ #(restrictedSumset X) :=
        setBernoulli_real_exists_disjoint_restrictedSumset_le p 𝒳
    _ ≤ ∑ m ∈ t, (#(restrictedSumsetCardSets (ZMod n) k m) : ℝ) * (1 - p) ^ m := by
        refine sum_pow_card_restrictedSumset_le hq fun X hX ↦ ?_
        obtain ⟨hXk, hXm⟩ := (mem_filter.1 hX).2
        refine ⟨hXk, mem_filter.2 ⟨mem_range.2 (Nat.lt_succ_of_le ?_), hXm⟩⟩
        calc #(restrictedSumset X) ≤ #(X + X) := card_restrictedSumset_le_card_add X
          _ ≤ #X * #X := card_add_le
          _ = k ^ 2 := by rw [hXk, sq]
    _ ≤ ∑ m ∈ t, exp (-(ε / 48) * (k : ℝ) ^ (81 / 80 : ℝ)) := by
        gcongr with m hm
        obtain ⟨hm₁, hm₂⟩ := (mem_filter.1 hm).2
        refine mul_pow_le_exp_of_le_rpow_mul_pow hn hk₁ hε hq ?_ hqk hm₁ hkn hεk hk_log
        refine (card_restrictedSumsetCardSets_zmod_le_rpow (by positivity) (by linarith) hk5'
          (by linarith)).trans_eq ?_
        ring_nf
    _ ≤ (k ^ 2 + 1) * exp (-(ε / 48) * (k : ℝ) ^ (81 / 80 : ℝ)) := by
        rw [sum_const, nsmul_eq_mul]
        gcongr
        exact_mod_cast (card_filter_le _ _).trans (card_range _).le
    _ ≤ 1 / k := by
        rw [le_div_iff₀ hk0]
        have h3 : (k : ℝ) ^ (3 : ℝ) = k ^ 3 := by exact_mod_cast rpow_natCast (k : ℝ) 3
        rw [h3] at hexp
        have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk₁
        nlinarith [exp_pos (-(ε / 48) * (k : ℝ) ^ (81 / 80 : ℝ)),
          mul_le_mul_of_nonneg_right (by nlinarith : (k : ℝ) ^ 2 + 1 ≤ 2 * k ^ 2)
            (exp_pos (-(ε / 48) * (k : ℝ) ^ (81 / 80 : ℝ))).le]

end IndepNumSparserRandomCayleyGraphs
