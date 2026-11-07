/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import CountingSetsWithSmallSumset.RestrictedSumset
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import IndepNumSparserRandomCayleyGraphs.Dissociation.Count
import IndepNumSparserRandomCayleyGraphs.Dissociation.ZMod
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Counting sets with large restricted sumset in `ZMod n`

Proposition 8.6 of Campos, Dahia and Marciano, *On the independence number of sparser random
Cayley graphs*, proved in Appendix B: let `δ, η > 0` and let `n` be prime. If
`k ≤ (log n) ^ (2 - η)` and `m ≥ δ * k ^ 2 / 10`, then at most `n ^ ((2 + δ + o(1)) * m / k)`
sets `X ⊆ ZMod n` have `k` elements and a restricted sumset of size `m`, as `k → ∞`. The proof
gives the exponent `(2 + ε) * m / k` for every `ε > 0`, as soon as `k` is at least the threshold
of Lemma B.2 for `ε / 2` and at least `exp (max (exp ((5760 / (ε * δ)) ^ (1 / 3)))`
`(max (8 / ε + 2) 6))`.

Fix `M = LargeDoubling.M n`. By Lemma B.2 every `M`-dissociated subset of such a set `X` has at
most `d = (2 + ε / 2) * m / k` elements. Counting the sets by a maximal `M`-dissociated subset
gives at most `(n + 1) ^ d * (2 * k + 3) ^ ((M + 1) * k)` of them, and
`(M + 1) * k * log (2 * k + 3)` is small compared to `(m / k) * log n`.

## Main statements

* `card_filter_le_rpow_two_add`: the count with exponent `(2 + ε) * m / k`.
* `card_filter_le_rpow_two_add_add`: Proposition 8.6.
-/

@[expose] public section

open Finset Real CountingSetsWithSmallSumset

namespace IndepNumSparserRandomCayleyGraphs

/-- The final estimate: `(n + 1) ^ d * (2 * k + 3) ^ ((M + 1) * k) ≤ n ^ ((2 + ε) * q)` when
`d ≤ (2 + ε / 2) * q`, `M ≤ log n / log (log n) ^ 4`, `δ * k / 10 ≤ q` and `log n` is large. -/
lemma add_one_pow_mul_pow_le_rpow {n k d M : ℕ} {q δ ε θ : ℝ} (hn : 1 ≤ n) (hε : 0 < ε)
    (hδ : 0 < δ) (hθ : θ = ε * δ / 40) (hd : d ≤ (2 + ε / 2) * q) (hq : δ * k / 10 ≤ q)
    (hM : M ≤ log n / log (log n) ^ 4) (hkL : 2 * k + 3 ≤ log n ^ 3) (hL1 : 1 ≤ log n)
    (hlog : 1 ≤ log (log n)) (hL : 8 / ε + 2 ≤ log n)
    (hL₁ : 3 * log n / log (log n) ^ 3 + 3 * log (log n) ≤ θ * log n) :
    (((n + 1) ^ d * (2 * k + 3) ^ ((M + 1) * k) : ℕ) : ℝ) ≤ n ^ ((2 + ε) * q) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hL0 : 0 < log n := by linarith
  have hq0 : 0 ≤ q := (by positivity : 0 ≤ δ * k / 10).trans hq
  push_cast
  rw [rpow_def_of_pos hn0, ← exp_log (by positivity : (0 : ℝ) < (n + 1) ^ d *
    (2 * k + 3) ^ ((M + 1) * k)), exp_le_exp, log_mul (by positivity) (by positivity), log_pow,
    log_pow]
  have h₁ : log (n + 1) ≤ log n + 1 := by
    have h := log_le_log (by positivity) (by linarith [(by exact_mod_cast hn : (1 : ℝ) ≤ n)] :
      (n : ℝ) + 1 ≤ 2 * n)
    rw [log_mul two_ne_zero hn0.ne'] at h
    linarith [log_le_sub_one_of_pos (two_pos : (0 : ℝ) < 2)]
  have h₂ : log (2 * k + 3) ≤ 3 * log (log n) := by
    refine (log_le_log (by positivity) hkL).trans_eq ?_
    rw [log_pow]
    norm_num
  have h₃ : (M + 1) * (3 * log (log n)) ≤ θ * log n := by
    refine le_trans ?_ hL₁
    have : M * (3 * log (log n)) ≤ 3 * log n / log (log n) ^ 3 := by
      refine (mul_le_mul_of_nonneg_right hM (by positivity)).trans_eq ?_
      field_simp
    linarith
  have h₄ : (d : ℝ) ≤ ε / 4 * q * log n := by
    have : 2 + ε / 2 ≤ ε / 4 * log n :=
      calc 2 + ε / 2 = ε / 4 * (8 / ε + 2) := by field_simp; ring
        _ ≤ ε / 4 * log n := by gcongr
    nlinarith
  have hlogn : 0 ≤ log (log n) := by linarith
  have h₅ : (k : ℝ) * ((M + 1) * (3 * log (log n))) ≤ ε / 4 * q * log n := by
    refine (mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg k)).trans ?_
    rw [hθ]
    nlinarith [mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ ε / 4 * log n)]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg d),
    mul_le_mul_of_nonneg_left h₂ (by positivity : (0 : ℝ) ≤ (M + 1) * k),
    mul_le_mul_of_nonneg_right hd hL0.le]

/-- `3 * L / log L ^ 3 + 3 * log L ≤ θ * L` if `L > 0`, `log L ≥ 1` and
`θ * log L ^ 3 ≥ 144`. -/
lemma div_log_pow_add_le_of_le_mul_log_pow {θ L : ℝ} (hθ : 0 < θ) (hL : 0 < L)
    (hL1 : 1 ≤ log L) (h : 144 ≤ θ * log L ^ 3) : 3 * L / log L ^ 3 + 3 * log L ≤ θ * L := by
  have hLx : log L ^ 4 / 24 ≤ L := by
    have := pow_div_factorial_le_exp (by linarith) 4 (x := log L)
    rw [exp_log hL] at this
    simpa [Nat.factorial] using this
  have h₁ : 3 * L / log L ^ 3 ≤ θ * L / 48 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h hL.le]
  nlinarith [mul_le_mul_of_nonneg_left hLx hθ.le, mul_le_mul_of_nonneg_right h (by linarith :
    (0 : ℝ) ≤ log L)]

/-- Proposition 8.6 with exponent `(2 + ε) * m / k`. Let `δ, η, ε > 0` and let `k` be at least
`exp ((15 * (32 / min η 1) ^ 4) ^ (8 / min η 1))`, `(32 / ε + 4) ^ (4 / min η 1)`,
`10464 * (16 / ε + 4) ^ 9 * (10 / δ + 1) ^ 8` and
`exp (max (exp ((5760 / (ε * δ)) ^ (1 / 3))) (max (8 / ε + 2) 6))`. If `n` is prime,
`k ≤ (log n) ^ (2 - η)` and `δ * k ^ 2 / 10 ≤ m`, then at most `n ^ ((2 + ε) * m / k)` sets
`X ⊆ ZMod n` have `k` elements and a restricted sumset of size `m`. -/
theorem card_filter_le_rpow_two_add {δ η ε : ℝ} (hδ : 0 < δ) (hη : 0 < η) (hε : 0 < ε) {k : ℕ}
    (hk : max (max (exp ((15 * (32 / min η 1) ^ 4) ^ (8 / min η 1)))
        (max ((32 / ε + 4) ^ (4 / min η 1)) (10464 * (16 / ε + 4) ^ 9 * (10 / δ + 1) ^ 8)))
      (exp (max (exp ((5760 / (ε * δ)) ^ (1 / 3 : ℝ))) (max (8 / ε + 2) 6))) ≤ k)
    (n m : ℕ) [Fact n.Prime] (hkn : k ≤ log n ^ (2 - η)) (hm : δ * k ^ 2 / 10 ≤ m) :
    #{X : Finset (ZMod n) | #X = k ∧ #(restrictedSumset X) = m} ≤
      (n : ℝ) ^ ((2 + ε) * m / k) := by
  obtain ⟨hkB, hkL⟩ := max_le_iff.1 hk
  have hB := card_le_of_isMDissociated hδ hη (ε := ε / 2) (by positivity) (k := k)
    (by rwa [(by ring : 16 / (ε / 2) = 32 / ε), (by ring : 8 / (ε / 2) = 16 / ε)])
  have hn := (Fact.out : n.Prime).one_lt
  by_cases hnk : k ≤ n
  swap
  · have : ({X : Finset (ZMod n) | #X = k ∧ #(restrictedSumset X) = m} : Finset _) = ∅ := by
      refine filter_eq_empty_iff.2 fun X _ hX ↦ hnk ?_
      rw [← hX.1]
      exact (card_le_univ X).trans_eq (ZMod.card n)
    rw [this, card_empty, Nat.cast_zero]
    positivity
  have hk0 : (0 : ℝ) < k := (exp_pos _).trans_le hkL
  have hL : max (exp ((5760 / (ε * δ)) ^ (1 / 3 : ℝ))) (max (8 / ε + 2) 6) ≤ log n := by
    rw [le_log_iff_exp_le (by positivity)]
    exact hkL.trans (by exact_mod_cast hnk)
  obtain ⟨hc, hL₂, hL₃⟩ : _ ∧ _ ∧ _ := by simpa only [max_le_iff] using hL
  have hlog : 1 ≤ log (log n) := by
    rw [le_log_iff_exp_le (by linarith)]
    linarith [exp_one_lt_three]
  have h144 : 144 ≤ ε * δ / 40 * log (log n) ^ 3 := by
    have hc3 := pow_le_pow_left₀ (by positivity) ((le_log_iff_exp_le (by linarith)).2 hc) 3
    rw [← rpow_natCast, ← rpow_mul (by positivity)] at hc3
    norm_num at hc3
    calc (144 : ℝ) = ε * δ / 40 * (5760 / (ε * δ)) := by field_simp; norm_num
      _ ≤ _ := by gcongr
  have hM : (LargeDoubling.M n : ℝ) ≤ log n / log (log n) ^ 4 :=
    Nat.floor_le (div_nonneg (by linarith) (by positivity))
  have hMn : LargeDoubling.M n < n := by
    have : log n / log (log n) ^ 4 ≤ log n :=
      div_le_self (by linarith) (one_le_pow₀ hlog)
    have := log_le_sub_one_of_pos (by positivity : (0 : ℝ) < n)
    exact_mod_cast (hM.trans_lt (by linarith) : (LargeDoubling.M n : ℝ) < n)
  have hcount := card_le_of_forall_isMDissociated_card_le hMn
    (𝒳 := {X : Finset (ZMod n) | #X = k ∧ #(restrictedSumset X) = m}) (k := k)
    (d := min ⌊(2 + ε / 2) * m / k⌋₊ k) (fun X hX ↦ (mem_filter.1 hX).2.1.le) ?_
  · refine (Nat.cast_le.2 (hcount.trans (Nat.mul_le_mul_left _ ?_))).trans
      (add_one_pow_mul_pow_le_rpow (k := k) hn.le hε hδ rfl ?_ ?_ hM ?_ (by linarith) hlog hL₂
        (div_log_pow_add_le_of_le_mul_log_pow (by positivity) (by linarith) hlog h144)
        |>.trans_eq (by rw [mul_div_assoc]))
    · rw [pow_mul]
      refine Nat.pow_le_pow_left ?_ k
      have h₁ : 1 ≤ (2 * k + 3) ^ LargeDoubling.M n := Nat.one_le_pow _ _ (by grind)
      have h₂ := Nat.pow_le_pow_left (by grind : 2 * min ⌊(2 + ε / 2) * m / k⌋₊ k + 3 ≤ 2 * k + 3)
        (LargeDoubling.M n)
      rw [pow_succ]
      nlinarith
    · exact (Nat.cast_le.2 (min_le_left _ _)).trans (Nat.floor_le (by positivity)) |>.trans_eq
        (by rw [mul_div_assoc])
    · rw [le_div_iff₀ hk0]
      nlinarith
    · have : (k : ℝ) ≤ log n ^ 2 := hkn.trans (by
        simpa using rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ log n)
          (by linarith : 2 - η ≤ 2))
      nlinarith
  · intro X hX D hDX hD
    rw [mem_filter] at hX
    refine le_min (Nat.le_floor (hB n m X D hkn hm hX.2.1 hX.2.2 hDX hD)) ?_
    exact hX.2.1 ▸ card_le_card hDX

/-- **Proposition 8.6**. Let `δ, η, ε > 0` and let `k` satisfy the bound of
`card_filter_le_rpow_two_add`. If `n` is prime, `k ≤ (log n) ^ (2 - η)` and
`δ * k ^ 2 / 10 ≤ m`, then at most `n ^ ((2 + δ + ε) * m / k)` sets `X ⊆ ZMod n` have `k`
elements and a restricted sumset of size `m`. -/
theorem card_filter_le_rpow_two_add_add {δ η ε : ℝ} (hδ : 0 < δ) (hη : 0 < η) (hε : 0 < ε)
    {k : ℕ} (hk : max (max (exp ((15 * (32 / min η 1) ^ 4) ^ (8 / min η 1)))
        (max ((32 / ε + 4) ^ (4 / min η 1)) (10464 * (16 / ε + 4) ^ 9 * (10 / δ + 1) ^ 8)))
      (exp (max (exp ((5760 / (ε * δ)) ^ (1 / 3 : ℝ))) (max (8 / ε + 2) 6))) ≤ k)
    (n m : ℕ) [Fact n.Prime] (hkn : k ≤ log n ^ (2 - η)) (hm : δ * k ^ 2 / 10 ≤ m) :
    #{X : Finset (ZMod n) | #X = k ∧ #(restrictedSumset X) = m} ≤
      (n : ℝ) ^ ((2 + δ + ε) * m / k) := by
  refine (card_filter_le_rpow_two_add hδ hη hε hk n m hkn hm).trans (rpow_le_rpow_of_exponent_le
    (by exact_mod_cast (Fact.out : n.Prime).one_lt.le) ?_)
  gcongr
  linarith

end IndepNumSparserRandomCayleyGraphs
