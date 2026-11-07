/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import IndepNumSparserRandomCayleyGraphs.UpperBound.Structure
public import Mathlib.Probability.Distributions.SetBernoulli
import IndepNumSparserRandomCayleyGraphs.UpperBound.Basic
import Mathlib.Combinatorics.SimpleGraph.Init

/-!
# The upper bound for sets with small restricted sumset

Section 8.1 of Campos, Dahia and Marciano, with Nenadov's fingerprints. Every `k`-set
`X ⊆ ZMod n` with `#(restrictedSumset X) ≤ k ^ (41 / 40)` contains a fingerprint `F`: a subset of
a proper progression of dimension `d ≤ 8 * k ^ (1 / 40)` with at most `changBound k` points, with
at most `20 * k ^ (11 / 20)` elements and `#(restrictedSumset F) ≥ (1 - ε / 8) * (d + 1) * k / 2`.
If the restricted sumset of `X` misses the random set, so does that of `F`. There are at most
`n ^ (d + 1) * (s + 1) ^ (d + f)` fingerprints, and each restricted sumset misses the random set
with probability at most `n ^ (-(1 + ε / 4) * (d + 1))`. Since `log (changBound k + 1)` is at most
`10 ^ 35 * k ^ (7 / 40)` and `k ^ (79 / 80) ≤ 6 * log n`, the union bound is at most `1 / k`.

## Main statements

* `setBernoulli_real_exists_card_restrictedSumset_le_rpow_le`: the bound for sets with restricted
  sumset of size at most `k ^ (41 / 40)`, for `k ≥ exp (exp (10 ^ 4 / ε))`.
-/

@[expose] public section

open Finset Real MeasureTheory ProbabilityTheory unitInterval CountingSetsWithSmallSumset
open scoped Pointwise

namespace IndepNumSparserRandomCayleyGraphs

/-- `log (changBound k + 1) ≤ 10 ^ 35 * k ^ (7 / 40)` for `k ≥ 1`. -/
lemma log_changBound_add_one_le {k : ℕ} (hk : 1 ≤ k) :
    log (changBound k + 1) ≤ 10 ^ 35 * (k : ℝ) ^ (7 / 40 : ℝ) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  set x : ℝ := (k : ℝ) ^ (1 / 40 : ℝ)
  have hx : 1 ≤ x := one_le_rpow hk1 (by norm_num)
  have h7 : (k : ℝ) ^ (7 / 40 : ℝ) = x ^ 7 := by
    rw [← rpow_natCast, ← rpow_mul hk0.le]
    norm_num
  have h2 : x ^ 2 ≤ x ^ 7 := pow_le_pow_right₀ hx (by norm_num)
  have hE : 1 ≤ exp (10 ^ 30 * (4 * x) ^ 7 + 7 * (4 * x) ^ 2 * log 2) :=
    one_le_exp (by positivity)
  have hlogk : log k ≤ (k : ℝ) ^ (7 / 40 : ℝ) / (7 / 40) := log_le_rpow_div hk0.le (by norm_num)
  have hlog2 : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlog2' : 0 ≤ log 2 := log_nonneg (by norm_num)
  have hcb : changBound k = exp (10 ^ 30 * (4 * x) ^ 7 + 7 * (4 * x) ^ 2 * log 2) * k := rfl
  calc log (changBound k + 1) ≤ log (2 * changBound k) := by
        rw [hcb]
        exact log_le_log (by positivity) (by nlinarith)
    _ = log 2 + (10 ^ 30 * (4 * x) ^ 7 + 7 * (4 * x) ^ 2 * log 2) + log k := by
        rw [hcb, log_mul (by norm_num) (by positivity),
          log_mul (by positivity) hk0.ne', log_exp]
        ring
    _ ≤ 10 ^ 35 * (k : ℝ) ^ (7 / 40 : ℝ) := by
        rw [h7] at hlogk ⊢
        have hx7 : 1 ≤ x ^ 7 := one_le_pow₀ hx
        nlinarith [mul_le_mul_of_nonneg_left hlog2 (by positivity : (0 : ℝ) ≤ 112 * x ^ 2)]

/-- The threshold `exp (exp (10 ^ 4 / ε))` dominates the polynomial thresholds in `1 / ε` of this
file: if `0 < ε ≤ 1`, `0 < C ≤ 10 ^ 200`, `0 < B` with `B * ε ≤ 10 ^ 200` and `0 ≤ b ≤ 200`, then
`C * B ^ b ≤ exp (exp (10 ^ 4 / ε))`. -/
lemma mul_rpow_le_exp_exp {ε C B b : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hC : 0 < C)
    (hC' : C ≤ 10 ^ 200) (hB : 0 < B) (hB' : B * ε ≤ 10 ^ 200) (hb : 0 ≤ b) (hb' : b ≤ 200) :
    C * B ^ b ≤ exp (exp (10 ^ 4 / ε)) := by
  have h10 : log (10 ^ 200 : ℝ) ≤ 1800 := by
    rw [log_pow, Nat.cast_ofNat]
    linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10)]
  have hlogB : log B ≤ 1800 + ε⁻¹ := by
    have := log_le_log (mul_pos hB hε) hB'
    rw [log_mul hB.ne' hε.ne'] at this
    linarith [log_le_sub_one_of_pos (inv_pos.2 hε), log_inv ε]
  have hu : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).2 hε1
  have hexp : 5 * 10 ^ 7 * (ε⁻¹ * ε⁻¹) ≤ exp (10 ^ 4 / ε) :=
    (pow_div_factorial_le_exp (x := 10 ^ 4 / ε) (by positivity) 2).trans_eq'
      (by rw [Nat.factorial_two]; push_cast; ring)
  rw [rpow_def_of_pos hB, ← exp_log hC, ← exp_add, exp_le_exp]
  linarith [log_le_log hC hC', mul_le_mul_of_nonneg_right hlogB hb,
    mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ ε⁻¹),
    mul_le_mul_of_nonneg_left hb' (by positivity : 0 ≤ 1800 + ε⁻¹)]

/-- If `0 < ε ≤ 1` and `exp (exp (10 ^ 4 / ε)) ≤ k`, then
`log (changBound k + 1) ≤ k ^ (79 / 80) / 6` and
`(8 * k ^ (1 / 40) + 20 * k ^ (11 / 20)) * log (changBound k + 1) ≤ (ε / 48) * k ^ (79 / 80)`. -/
lemma log_changBound_le {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {k : ℕ}
    (hk : exp (exp (10 ^ 4 / ε)) ≤ k) :
    log (changBound k + 1) ≤ (k : ℝ) ^ (79 / 80 : ℝ) / 6 ∧
      (8 * (k : ℝ) ^ (1 / 40 : ℝ) + 20 * (k : ℝ) ^ (11 / 20 : ℝ)) * log (changBound k + 1) ≤
        ε / 48 * (k : ℝ) ^ (79 / 80 : ℝ) := by
  have hk1 : (1 : ℝ) ≤ k := (one_le_exp (exp_pos _).le).trans hk
  have hk0 : (0 : ℝ) < k := by linarith
  have h₁ := mul_rpow_le_rpow (by norm_num : (7 / 40 : ℝ) < 79 / 80)
    (by norm_num : (0 : ℝ) ≤ 6 * 10 ^ 35) hk0 (by
      simpa using (mul_rpow_le_exp_exp (C := 1) (B := 6 * 10 ^ 35) (b := 1 / (79 / 80 - 7 / 40))
        hε hε1 (by norm_num) (by norm_num) (by norm_num) (by nlinarith) (by norm_num)
        (by norm_num)).trans hk)
  have h₂ := mul_rpow_le_rpow (by norm_num : (29 / 40 : ℝ) < 79 / 80)
    (by positivity : 0 ≤ 48 / ε * (28 * 10 ^ 35)) hk0 (by
      simpa using (mul_rpow_le_exp_exp (C := 1) (B := 48 / ε * (28 * 10 ^ 35))
        (b := 1 / (79 / 80 - 29 / 40)) hε hε1 (by norm_num) (by norm_num) (by positivity)
        (by field_simp; norm_num) (by norm_num) (by norm_num)).trans hk)
  have hL := log_changBound_add_one_le (by exact_mod_cast hk1)
  have hL0 : 0 ≤ log (changBound k + 1) :=
    log_nonneg (by linarith [(by unfold changBound; positivity : 0 ≤ changBound k)])
  have h40 : (k : ℝ) ^ (1 / 40 : ℝ) ≤ (k : ℝ) ^ (11 / 20 : ℝ) :=
    rpow_le_rpow_of_exponent_le hk1 (by norm_num)
  have h29 : (k : ℝ) ^ (11 / 20 : ℝ) * (k : ℝ) ^ (7 / 40 : ℝ) = (k : ℝ) ^ (29 / 40 : ℝ) := by
    rw [← rpow_add hk0]
    norm_num
  refine ⟨by linarith, ?_⟩
  calc (8 * (k : ℝ) ^ (1 / 40 : ℝ) + 20 * (k : ℝ) ^ (11 / 20 : ℝ)) * log (changBound k + 1)
      ≤ 28 * (k : ℝ) ^ (11 / 20 : ℝ) * (10 ^ 35 * (k : ℝ) ^ (7 / 40 : ℝ)) := by
        gcongr
        linarith
    _ = 28 * 10 ^ 35 * (k : ℝ) ^ (29 / 40 : ℝ) := by rw [← h29]; ring
    _ ≤ ε / 48 * (k : ℝ) ^ (79 / 80 : ℝ) := by
        rw [mul_assoc] at h₂
        rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num), mul_comm _ (48 : ℝ)]
        rw [div_mul_eq_mul_div, div_le_iff₀ hε] at h₂
        linarith

/-- A term of the union bound over fingerprints of dimension `d`: if `e * log S ≤ ε / 8 * log n`
with `S ≥ 1` and `0 < ε ≤ 1`, then
`n ^ (d + 1) * S ^ e * n ^ (-((2 + ε) * ((1 - ε / 8) * k / 2 * (d + 1)) / k)) ≤ n ^ (-(ε / 8))`.
-/
lemma rpow_mul_pow_mul_rpow_le {n d e k : ℕ} {S ε : ℝ} (hn : 1 ≤ n) (hk : 0 < k) (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hS : 1 ≤ S) (hlog : e * log S ≤ ε / 8 * log n) :
    (n : ℝ) ^ (d + 1) * S ^ e * (n : ℝ) ^ (-((2 + ε) * ((1 - ε / 8) * k / 2 * (d + 1)) / k)) ≤
      (n : ℝ) ^ (-(ε / 8)) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hSe : S ^ e ≤ (n : ℝ) ^ (ε / 8) := by
    rw [← rpow_natCast, rpow_def_of_pos (by linarith), rpow_def_of_pos hn0, exp_le_exp]
    linarith
  have hexp : (2 + ε) * ((1 - ε / 8) * k / 2 * (d + 1)) / k = (2 + ε) * (1 - ε / 8) / 2 * (d + 1) :=
    by field_simp
  calc (n : ℝ) ^ (d + 1) * S ^ e * (n : ℝ) ^ (-((2 + ε) * ((1 - ε / 8) * k / 2 * (d + 1)) / k))
      ≤ (n : ℝ) ^ ((d + 1 : ℕ) : ℝ) * (n : ℝ) ^ (ε / 8) *
          (n : ℝ) ^ (-((2 + ε) * (1 - ε / 8) / 2 * (d + 1))) := by
        rw [rpow_natCast, hexp]
        gcongr
    _ = (n : ℝ) ^ ((d + 1 : ℕ) + ε / 8 + -((2 + ε) * (1 - ε / 8) / 2 * (d + 1))) := by
        rw [rpow_add hn0, rpow_add hn0]
    _ ≤ (n : ℝ) ^ (-(ε / 8)) := by
        refine rpow_le_rpow_of_exponent_le hn1 ?_
        push_cast
        nlinarith [mul_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) hε.le,
          mul_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) (mul_nonneg hε.le (sub_nonneg.2 hε1))]

/-- **Sets with small restricted sumset**. Let `0 < ε ≤ 1` and `exp (exp (10 ^ 4 / ε)) ≤ k`. If
`n` is prime, `(1 - p) ^ k ≤ n ^ (-(2 + ε))` and `k ^ (79 / 80) ≤ 6 * log n`, then with
probability at most `1 / k` the restricted sumset of some `k`-set `X ⊆ ZMod n` with
`#(restrictedSumset X) ≤ k ^ (41 / 40)` misses the `p`-random set. -/
theorem setBernoulli_real_exists_card_restrictedSumset_le_rpow_le {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) {k : ℕ} (hk : exp (exp (10 ^ 4 / ε)) ≤ k) :
    ∀ (n : ℕ) [Fact n.Prime] (p : I),
      (1 - p : ℝ) ^ k ≤ (n : ℝ) ^ (-(2 + ε)) → (k : ℝ) ^ (79 / 80 : ℝ) ≤ 6 * log n →
      setBer((Set.univ : Set (ZMod n)), p).real {A | ∃ X : Finset (ZMod n), #X = k ∧
        (#(restrictedSumset X) : ℝ) ≤ (k : ℝ) ^ (41 / 40 : ℝ) ∧
          Disjoint (restrictedSumset X : Set (ZMod n)) A} ≤ 1 / k := by
  intro n _ p hqk hkn
  have hk1 : (1 : ℝ) ≤ k := (one_le_exp (exp_pos _).le).trans hk
  have hk₁ : 1 ≤ k := by exact_mod_cast hk1
  have hk0 : (0 : ℝ) < k := by linarith
  have hfp := exists_subset_mem_fingerprints hε (k := k) (by
    rw [max_eq_right (by rw [le_div_iff₀ hε]; linarith)]
    simpa using (mul_rpow_le_exp_exp (C := 1) (B := 640 / ε) (b := 40) hε hε1 (by norm_num)
      (by norm_num) (by positivity) (by field_simp; norm_num) (by norm_num) (by norm_num)).trans hk)
  have hlog := log_changBound_le hε hε1 hk
  have hexp := rpow_mul_exp_neg_mul_rpow_le (s := 2) (a := 79 / 80) (c := ε / 48) (η := 1 / 9)
    (by norm_num) (by norm_num) (by positivity) (by norm_num) (x := k) (by
      calc _ = 9 * ((2 + 1) / (79 / 80 * (ε / 48))) ^ ((2 + 1) / (79 / 80 : ℝ)) := by ring
        _ ≤ k := (mul_rpow_le_exp_exp hε hε1 (by norm_num) (by norm_num) (by positivity)
          (by field_simp; norm_num) (by norm_num) (by norm_num)).trans hk)
  have hn : 1 ≤ n := (Fact.out : n.Prime).one_lt.le
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hq : (0 : ℝ) ≤ 1 - p := by simp [p.2.2]
  have hcb0 : 0 < changBound k := by unfold changBound; positivity
  have hcb : changBound k ≤ n := by
    rw [← exp_log hcb0, ← exp_log hn0, exp_le_exp]
    linarith [hlog.1, log_le_log hcb0 (by linarith : changBound k ≤ changBound k + 1)]
  set D := ⌊8 * (k : ℝ) ^ (1 / 40 : ℝ)⌋₊
  set s := ⌊changBound k⌋₊
  set f := ⌊20 * (k : ℝ) ^ (11 / 20 : ℝ)⌋₊
  set c := (1 - ε / 8) * k / 2
  set E : ℕ → Set (Set (ZMod n)) := fun d ↦
    {A | ∃ F ∈ fingerprints (ZMod n) d s f c, Disjoint (restrictedSumset F : Set (ZMod n)) A}
  have hs : log (s + 1 : ℕ) ≤ log (changBound k + 1) := by
    push_cast
    exact log_le_log (by positivity) (by linarith [Nat.floor_le hcb0.le])
  have hterm : ∀ d ≤ D, setBer((Set.univ : Set (ZMod n)), p).real (E d) ≤
      exp (-(ε / 48) * (k : ℝ) ^ (79 / 80 : ℝ)) := by
    intro d hd
    have hdD : (d : ℝ) ≤ 8 * (k : ℝ) ^ (1 / 40 : ℝ) :=
      (Nat.cast_le.2 hd).trans (Nat.floor_le (by positivity))
    have hf : (f : ℝ) ≤ 20 * (k : ℝ) ^ (11 / 20 : ℝ) := Nat.floor_le (by positivity)
    calc _ ≤ ∑ F ∈ fingerprints (ZMod n) d s f c, (1 - p : ℝ) ^ #(restrictedSumset F) :=
          setBernoulli_real_exists_disjoint_restrictedSumset_le p _
      _ ≤ ∑ F ∈ fingerprints (ZMod n) d s f c,
            (n : ℝ) ^ (-((2 + ε) * ((1 - ε / 8) * k / 2 * (d + 1)) / k)) := by
          refine sum_le_sum fun F hF ↦ ?_
          refine (pow_le_rpow_neg_mul_div _ hq hk₁ hqk hn0.le).trans
            (rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) ?_)
          have := (mem_fingerprints.1 hF).2.2
          rw [neg_le_neg_iff]
          gcongr
      _ ≤ (n : ℝ) ^ (d + 1) * ((s + 1 : ℕ) : ℝ) ^ (d + f) *
            (n : ℝ) ^ (-((2 + ε) * ((1 - ε / 8) * k / 2 * (d + 1)) / k)) := by
          rw [sum_const, nsmul_eq_mul]
          gcongr
          exact_mod_cast (card_fingerprints_le (ZMod n) d s f c).trans_eq (by
            rw [ZMod.card]; ring)
      _ ≤ (n : ℝ) ^ (-(ε / 8)) := by
          refine rpow_mul_pow_mul_rpow_le hn hk₁ hε hε1 (by simp) ?_
          have hL0 : 0 ≤ log (s + 1 : ℕ) := log_nonneg (by simp)
          push_cast at hs hL0 ⊢
          nlinarith [mul_le_mul (by linarith : (d : ℝ) + f ≤ 8 * (k : ℝ) ^ (1 / 40 : ℝ) +
            20 * (k : ℝ) ^ (11 / 20 : ℝ)) hs hL0 (by positivity)]
      _ ≤ exp (-(ε / 48) * (k : ℝ) ^ (79 / 80 : ℝ)) := by
          rw [rpow_def_of_pos hn0, exp_le_exp]
          nlinarith
  calc _ ≤ setBer((Set.univ : Set (ZMod n)), p).real (⋃ d ∈ range (D + 1), E d) := by
        refine measureReal_mono ?_ (measure_ne_top _ _)
        rintro A ⟨X, hXk, hXm, hXA⟩
        obtain ⟨d, hd, F, hFX, hF⟩ := hfp n hcb X hXk hXm
        exact Set.mem_biUnion (mem_range.2 (Nat.lt_succ_of_le hd))
          ⟨F, hF, hXA.mono_left (by exact_mod_cast restrictedSumset_mono hFX)⟩
    _ ≤ ∑ d ∈ range (D + 1), setBer((Set.univ : Set (ZMod n)), p).real (E d) :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _d ∈ range (D + 1), exp (-(ε / 48) * (k : ℝ) ^ (79 / 80 : ℝ)) :=
        sum_le_sum fun d hd ↦ hterm d (Nat.lt_succ_iff.1 (mem_range.1 hd))
    _ ≤ 1 / k := by
        rw [sum_const, card_range, nsmul_eq_mul, le_div_iff₀ hk0]
        have h2 : (k : ℝ) ^ (2 : ℝ) = k ^ 2 := by exact_mod_cast rpow_natCast (k : ℝ) 2
        rw [h2] at hexp
        have hD : (D : ℝ) + 1 ≤ 9 * k := by
          have h40 : (k : ℝ) ^ (1 / 40 : ℝ) ≤ k := by
            simpa using rpow_le_rpow_of_exponent_le hk1 (by norm_num : (1 / 40 : ℝ) ≤ 1)
          linarith [Nat.floor_le (by positivity : (0 : ℝ) ≤ 8 * (k : ℝ) ^ (1 / 40 : ℝ))]
        push_cast
        nlinarith [mul_le_mul_of_nonneg_right hD (exp_pos (-(ε / 48) *
          (k : ℝ) ^ (79 / 80 : ℝ))).le]

end IndepNumSparserRandomCayleyGraphs
