/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import IndepNumSparserRandomCayleyGraphs.UpperBound.Fingerprints
public import Mathlib.Probability.Distributions.SetBernoulli
import IndepNumSparserRandomCayleyGraphs.Analysis.ExpExp
import IndepNumSparserRandomCayleyGraphs.Analysis.Rpow
import IndepNumSparserRandomCayleyGraphs.UpperBound.Structure
import IndepNumSparserRandomCayleyGraphs.UpperBound.UnionBound
import Mathlib.Combinatorics.SimpleGraph.Init

/-!
# The upper bound for sets with small restricted sumset

Section 8.1 of Campos, Dahia and Marciano, with Nenadov's fingerprints. Every `k`-set `X ⊆ ZMod n`
with `#(restrictedSumset X) ≤ k ^ (41 / 40)` contains a fingerprint `F`: a subset of a proper
progression of dimension `d ≤ 8 * k ^ (1 / 40)` with at most `s = ⌊changBound k⌋₊` points, with at
most `f = ⌊20 * k ^ (11 / 20)⌋₊` elements and
`#(restrictedSumset F) ≥ (1 - ε / 8) * (d + 1) * k / 2`. If the restricted sumset of `X` misses the
random set, so does that of `F`. There are at most `n ^ (d + 1) * (s + 1) ^ (d + f)` fingerprints of
dimension `d`, and each restricted sumset misses the random set with probability at most
`n ^ (-(1 + ε / 4) * (d + 1))`. Since `log (changBound k + 1)` is at most `10 ^ 35 * k ^ (7 / 40)`
and `k ^ (79 / 80) ≤ 6 * log n`, the union bound is at most `1 / k`.

## Main statements

* `setBernoulli_real_exists_mem_fingerprints_disjoint_le`: the union bound over the fingerprints of
  dimension `d`.
* `setBernoulli_real_exists_card_restrictedSumset_le_rpow_le`: the bound for sets with restricted
  sumset of size at most `k ^ (41 / 40)`, for `k ≥ exp (exp (10 ^ 4 / ε))`.
-/

public section

open Finset Real MeasureTheory ProbabilityTheory unitInterval CountingSetsWithSmallSumset
open scoped Pointwise

namespace IndepNumSparserRandomCayleyGraphs

/-- `log (changBound k + 1) ≤ 10 ^ 35 * k ^ (7 / 40)` for `k ≥ 1`. -/
private lemma log_changBound_add_one_le {k : ℕ} (hk : 1 ≤ k) :
    log (changBound k + 1) ≤ 10 ^ 35 * k ^ (7 / 40 : ℝ) := by
  have hlogk := log_le_rpow_div (Nat.cast_nonneg k) (by norm_num : (0 : ℝ) < 7 / 40)
  rw [rpow_ofNat_div_eq_pow (Nat.cast_nonneg k)] at hlogk ⊢
  have hx : 1 ≤ (k : ℝ) ^ (1 / 40 : ℝ) := one_le_rpow (by exact_mod_cast hk) (by norm_num)
  calc log (changBound k + 1) ≤ log (2 * changBound k) :=
        log_le_log (by linarith [one_le_changBound hk]) (by linarith [one_le_changBound hk])
    _ = log 2 + (10 ^ 30 * (4 * (k : ℝ) ^ (1 / 40 : ℝ)) ^ 7 +
          7 * (4 * (k : ℝ) ^ (1 / 40 : ℝ)) ^ 2 * log 2) + log k := by
        rw [changBound, log_mul (by norm_num) (by positivity),
          log_mul (by positivity) (by positivity), log_exp]
        ring
    _ ≤ 10 ^ 35 * ((k : ℝ) ^ (1 / 40 : ℝ)) ^ 7 := by
        have hlog2 : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos two_pos]
        nlinarith [mul_le_mul (pow_le_pow_right₀ hx (by norm_num : 2 ≤ 7)) hlog2
          (log_nonneg one_le_two) (by positivity), one_le_pow₀ hx (n := 7)]

/-- If `0 < ε ≤ 1` and `exp (exp (10 ^ 4 / ε)) ≤ k`, then `max 8 (640 / ε) ^ 40 ≤ k`. -/
private lemma max_pow_forty_le_of_exp_exp_le {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {k : ℕ}
    (hk : exp (exp (10 ^ 4 / ε)) ≤ k) : max 8 (640 / ε) ^ 40 ≤ k := by
  rw [max_eq_right ((le_div_iff₀ hε).2 (by linarith))]
  grw [← hk]
  simpa using mul_rpow_le_exp_exp (C := 1) (B := 640 / ε) (b := 40) hε hε1 one_pos
    (by norm_num) (by positivity) ((div_mul_cancel₀ 640 hε.ne').trans_le (by norm_num))
    (by norm_num) (by norm_num)

/-- If `0 < ε ≤ 1` and `exp (exp (10 ^ 4 / ε)) ≤ k`, then
`log (changBound k + 1) ≤ k ^ (79 / 80) / 6`. -/
private lemma log_changBound_add_one_le_rpow_div_six {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {k : ℕ}
    (hk : exp (exp (10 ^ 4 / ε)) ≤ k) : log (changBound k + 1) ≤ k ^ (79 / 80 : ℝ) / 6 := by
  linarith [log_changBound_add_one_le (k := k) (by exact_mod_cast one_le_of_exp_exp_le hk),
    mul_rpow_le_rpow_of_exp_exp_le (c := 6 * 10 ^ 35) (a := 7 / 40) (b := 79 / 80) hε hε1
      (by norm_num) (by norm_num) (by norm_num) (by nlinarith) hk]

/-- If `0 < ε ≤ 1` and `exp (exp (10 ^ 4 / ε)) ≤ k`, then
`(8 * k ^ (1 / 40) + 20 * k ^ (11 / 20)) * log (changBound k + 1) ≤ (ε / 48) * k ^ (79 / 80)`. -/
private lemma mul_log_changBound_add_one_le {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {k : ℕ}
    (hk : exp (exp (10 ^ 4 / ε)) ≤ k) :
    (8 * k ^ (1 / 40 : ℝ) + 20 * k ^ (11 / 20 : ℝ)) * log (changBound k + 1) ≤
      ε / 48 * k ^ (79 / 80 : ℝ) := by
  have hk1 : (1 : ℝ) ≤ k := one_le_of_exp_exp_le hk
  calc (8 * (k : ℝ) ^ (1 / 40 : ℝ) + 20 * (k : ℝ) ^ (11 / 20 : ℝ)) * log (changBound k + 1)
      ≤ 28 * (k : ℝ) ^ (11 / 20 : ℝ) * (10 ^ 35 * (k : ℝ) ^ (7 / 40 : ℝ)) := by
        gcongr
        · exact log_nonneg (by linarith [one_le_changBound (k := k) (by exact_mod_cast hk1)])
        · linarith [rpow_le_rpow_of_exponent_le hk1 (by norm_num : (1 / 40 : ℝ) ≤ 11 / 20)]
        · exact log_changBound_add_one_le (by exact_mod_cast hk1)
    _ = ε / 48 * (48 / ε * (28 * 10 ^ 35) * (k : ℝ) ^ (29 / 40 : ℝ)) := by
        rw [mul_mul_mul_comm, ← rpow_add (by linarith)]
        field_simp
        norm_num
    _ ≤ ε / 48 * (k : ℝ) ^ (79 / 80 : ℝ) := by
        grw [mul_rpow_le_rpow_of_exp_exp_le (b := 79 / 80) hε hε1 (by norm_num) (by norm_num)
          (by positivity) (by norm_num [field]) hk]

/-- A term of the union bound over fingerprints of dimension `d`: if `e * log S ≤ ε / 8 * log n`
with `1 ≤ S` and `0 < ε ≤ 1`, then
`n ^ (d + 1) * S ^ e * n ^ (-((2 + ε) * ((1 - ε / 8) * k / 2 * (d + 1)) / k)) ≤ n ^ (-(ε / 8))`.
-/
private lemma pow_mul_pow_mul_rpow_le {n e k : ℕ} (d : ℕ) {S ε : ℝ} (hn : 1 ≤ n) (hk : 0 < k)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hS : 1 ≤ S) (hlog : e * log S ≤ ε / 8 * log n) :
    n ^ (d + 1) * S ^ e * n ^ (-((2 + ε) * ((1 - ε / 8) * k / 2 * (d + 1)) / k)) ≤
      n ^ (-(ε / 8)) := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hk0 : (0 : ℝ) < k := by positivity
  have hSe : S ^ e ≤ (n : ℝ) ^ (ε / 8) := by
    rw [← rpow_natCast, rpow_def_of_pos (by linarith), rpow_def_of_pos hn0, exp_le_exp]
    linarith
  rw [(by field_simp : (2 + ε) * ((1 - ε / 8) * k / 2 * (d + 1)) / k =
    (2 + ε) * (1 - ε / 8) / 2 * (d + 1))]
  grw [hSe, ← rpow_natCast, ← rpow_add hn0, ← rpow_add hn0]
  apply rpow_le_rpow_of_exponent_le (by exact_mod_cast hn)
  push_cast
  nlinarith [mul_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) hε.le,
    mul_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) (mul_nonneg hε.le (sub_nonneg.2 hε1))]

/-- The union bound over fingerprints of dimension `d`. If `(1 - p) ^ k ≤ n ^ (-(2 + ε))` with
`0 < k` and `0 ≤ ε`, then with probability at most
`n ^ (d + 1) * (s + 1) ^ (d + f) * n ^ (-((2 + ε) * (c * (d + 1)) / k))` the restricted sumset of
some member of `fingerprints (ZMod n) d s f c` misses the `p`-random set. -/
lemma setBernoulli_real_exists_mem_fingerprints_disjoint_le {n k : ℕ} [NeZero n] (d s f : ℕ) (c : ℝ)
    {ε : ℝ} (p : I) (hk : 0 < k) (hε : 0 ≤ ε) (hqk : (1 - p : ℝ) ^ k ≤ n ^ (-(2 + ε))) :
    setBer((Set.univ : Set (ZMod n)), p).real
        {A | ∃ F ∈ fingerprints (ZMod n) d s f c, Disjoint (restrictedSumset F : Set (ZMod n)) A} ≤
      n ^ (d + 1) * (s + 1) ^ (d + f) * n ^ (-((2 + ε) * (c * (d + 1)) / k)) := by
  grw [setBernoulli_real_exists_disjoint_restrictedSumset_le,
    sum_le_card_nsmul _ _ ((n : ℝ) ^ (-((2 + ε) * (c * (d + 1)) / k))), nsmul_eq_mul,
    card_fingerprints_le, ZMod.card]
  · push_cast
    rw [pow_add _ d f, mul_assoc ((n : ℝ) ^ (d + 1))]
  · intro F hF
    obtain ⟨-, -, hF⟩ := mem_fingerprints.1 hF
    grw [pow_le_rpow_neg_mul_div _ (unitInterval.one_sub_nonneg p) hk hqk (by positivity)]
    apply rpow_le_rpow_of_exponent_le (by exact_mod_cast NeZero.one_le)
    gcongr

/-- A term of the union bound over the dimension of fingerprints. Let `0 < ε ≤ 1` and
`exp (exp (10 ^ 4 / ε)) ≤ k`. If `n` is prime, `(1 - p) ^ k ≤ n ^ (-(2 + ε))`,
`k ^ (79 / 80) ≤ 6 * log n` and `d ≤ 8 * k ^ (1 / 40)`, then with probability at most
`exp (-(ε / 48) * k ^ (79 / 80))` the restricted sumset of some fingerprint of dimension `d` misses
the `p`-random set. -/
private lemma setBernoulli_real_exists_mem_fingerprints_disjoint_le_exp {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) {k : ℕ} (hk : exp (exp (10 ^ 4 / ε)) ≤ k) {n : ℕ} [Fact n.Prime] (p : I)
    (hqk : (1 - p : ℝ) ^ k ≤ n ^ (-(2 + ε))) (hkn : k ^ (79 / 80 : ℝ) ≤ 6 * log n) {d : ℕ}
    (hd : d ≤ 8 * (k : ℝ) ^ (1 / 40 : ℝ)) :
    setBer((Set.univ : Set (ZMod n)), p).real {A | ∃ F ∈ fingerprints (ZMod n) d
      ⌊changBound k⌋₊ ⌊20 * (k : ℝ) ^ (11 / 20 : ℝ)⌋₊ ((1 - ε / 8) * k / 2),
        Disjoint (restrictedSumset F : Set (ZMod n)) A} ≤ exp (-(ε / 48) * k ^ (79 / 80 : ℝ)) := by
  have hk1 : 1 ≤ k := by exact_mod_cast one_le_of_exp_exp_le hk
  have hn : 1 ≤ n := (Fact.out : n.Prime).one_lt.le
  grw [setBernoulli_real_exists_mem_fingerprints_disjoint_le d _ _ _ p hk1 hε.le hqk,
    pow_mul_pow_mul_rpow_le d hn hk1 hε hε1 (by simp)]
  · rw [rpow_def_of_pos (by positivity), exp_le_exp]
    nlinarith
  · have hs : log (⌊changBound k⌋₊ + 1) ≤ log (changBound k + 1) :=
      log_le_log (by positivity)
        (by linarith [Nat.floor_le (zero_le_one.trans (one_le_changBound hk1))])
    have hdf : (d : ℝ) + ⌊20 * (k : ℝ) ^ (11 / 20 : ℝ)⌋₊ ≤
        8 * (k : ℝ) ^ (1 / 40 : ℝ) + 20 * (k : ℝ) ^ (11 / 20 : ℝ) := by
      linarith [Nat.floor_le (by positivity : (0 : ℝ) ≤ 20 * (k : ℝ) ^ (11 / 20 : ℝ))]
    push_cast
    nlinarith [mul_le_mul hdf hs (log_nonneg (by simp)) (by positivity),
      mul_log_changBound_add_one_le hε hε1 hk]

/-- If `0 < ε ≤ 1` and `exp (exp (10 ^ 4 / ε)) ≤ k`, then the `⌊8 * k ^ (1 / 40)⌋₊ + 1` terms of the
union bound over the dimension, each at most `exp (-(ε / 48) * k ^ (79 / 80))`, sum to at most
`1 / k`. -/
private lemma floor_add_one_mul_exp_le_one_div {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {k : ℕ}
    (hk : exp (exp (10 ^ 4 / ε)) ≤ k) :
    (⌊8 * (k : ℝ) ^ (1 / 40 : ℝ)⌋₊ + 1) * exp (-(ε / 48) * k ^ (79 / 80 : ℝ)) ≤ 1 / k := by
  have hk1 : (1 : ℝ) ≤ k := one_le_of_exp_exp_le hk
  have hexp : (k : ℝ) ^ (2 : ℝ) * exp (-(ε / 48) * k ^ (79 / 80 : ℝ)) ≤ 1 / 9 := by
    refine rpow_mul_exp_neg_mul_rpow_le (by norm_num) (by norm_num) (by positivity)
      (by norm_num) ?_
    calc _ = 9 * ((2 + 1) / (79 / 80 * (ε / 48))) ^ ((2 + 1) / (79 / 80 : ℝ)) := by ring
      _ ≤ k := (mul_rpow_le_exp_exp hε hε1 (by norm_num) (by norm_num) (by positivity)
        (by norm_num [field]) (by norm_num) (by norm_num)).trans hk
  have hD : (⌊8 * (k : ℝ) ^ (1 / 40 : ℝ)⌋₊ : ℝ) + 1 ≤ 9 * k := by
    linarith [Nat.floor_le (by positivity : (0 : ℝ) ≤ 8 * (k : ℝ) ^ (1 / 40 : ℝ)),
      (rpow_le_rpow_of_exponent_le hk1 (by norm_num : (1 / 40 : ℝ) ≤ 1)).trans_eq (rpow_one _)]
  rw [rpow_two, le_div_iff₀ (by positivity)] at *
  nlinarith [mul_le_mul_of_nonneg_right hD
    (by positivity : 0 ≤ exp (-(ε / 48) * (k : ℝ) ^ (79 / 80 : ℝ)) * k)]

/-- Sets with small restricted sumset. Let `0 < ε ≤ 1` and `exp (exp (10 ^ 4 / ε)) ≤ k`. If `n` is
prime, `(1 - p) ^ k ≤ n ^ (-(2 + ε))` and `k ^ (79 / 80) ≤ 6 * log n`, then with probability at most
`1 / k` the restricted sumset of some `k`-set `X ⊆ ZMod n` with
`#(restrictedSumset X) ≤ k ^ (41 / 40)` misses the `p`-random set. -/
lemma setBernoulli_real_exists_card_restrictedSumset_le_rpow_le {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {k : ℕ} (hk : exp (exp (10 ^ 4 / ε)) ≤ k) (n : ℕ) [Fact n.Prime] (p : I)
    (hqk : (1 - p : ℝ) ^ k ≤ n ^ (-(2 + ε))) (hkn : k ^ (79 / 80 : ℝ) ≤ 6 * log n) :
    setBer((Set.univ : Set (ZMod n)), p).real {A | ∃ X : Finset (ZMod n), #X = k ∧
      #(restrictedSumset X) ≤ (k : ℝ) ^ (41 / 40 : ℝ) ∧
        Disjoint (restrictedSumset X : Set (ZMod n)) A} ≤ 1 / k := by
  have hcb : changBound k + 1 ≤ n := by
    have hk1 : 1 ≤ k := by exact_mod_cast one_le_of_exp_exp_le hk
    refine (log_le_log_iff (by linarith [one_le_changBound hk1])
      (by exact_mod_cast (Fact.out : n.Prime).pos)).1 ?_
    linarith [log_changBound_add_one_le_rpow_div_six hε hε1 hk]
  calc _ ≤ setBer((Set.univ : Set (ZMod n)), p).real
        (⋃ d ∈ range (⌊8 * (k : ℝ) ^ (1 / 40 : ℝ)⌋₊ + 1), {A | ∃ F ∈ fingerprints (ZMod n) d
          ⌊changBound k⌋₊ ⌊20 * (k : ℝ) ^ (11 / 20 : ℝ)⌋₊ ((1 - ε / 8) * k / 2),
            Disjoint (restrictedSumset F : Set (ZMod n)) A}) := by
        refine measureReal_mono ?_ (measure_ne_top _ _)
        rintro A ⟨X, hXk, hXm, hXA⟩
        obtain ⟨d, hd, F, hFX, hF⟩ := exists_subset_mem_fingerprints hε
          (max_pow_forty_le_of_exp_exp_le hε hε1 hk) (by linarith) hXk hXm
        exact Set.mem_biUnion (mem_range.2 (Nat.lt_succ_of_le hd))
          ⟨F, hF, hXA.mono_left (by exact_mod_cast restrictedSumset_mono hFX)⟩
    _ ≤ ∑ d ∈ range (⌊8 * (k : ℝ) ^ (1 / 40 : ℝ)⌋₊ + 1),
          setBer((Set.univ : Set (ZMod n)), p).real {A | ∃ F ∈ fingerprints (ZMod n) d
            ⌊changBound k⌋₊ ⌊20 * (k : ℝ) ^ (11 / 20 : ℝ)⌋₊ ((1 - ε / 8) * k / 2),
              Disjoint (restrictedSumset F : Set (ZMod n)) A} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _d ∈ range (⌊8 * (k : ℝ) ^ (1 / 40 : ℝ)⌋₊ + 1),
          exp (-(ε / 48) * (k : ℝ) ^ (79 / 80 : ℝ)) := by
        gcongr with d hd
        exact setBernoulli_real_exists_mem_fingerprints_disjoint_le_exp hε hε1 hk p hqk hkn
          ((Nat.le_floor_iff (by positivity)).1 (Nat.lt_succ_iff.1 (mem_range.1 hd)))
    _ ≤ 1 / k := by
        rw [sum_const, card_range, nsmul_eq_mul]
        push_cast
        exact floor_add_one_mul_exp_le_one_div hε hε1 hk

end IndepNumSparserRandomCayleyGraphs
