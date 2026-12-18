/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import CountingSetsWithSmallSumset.RestrictedSumset
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import IndepNumRandomCayleySumGraphs.Analysis.ExpExp
import IndepNumRandomCayleySumGraphs.Dissociation.Count
import IndepNumRandomCayleySumGraphs.Dissociation.ZMod
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Counting sets with large sumset in `ZMod n`

Proposition 8.6 of Campos, Dahia and Marciano, *On the independence number of sparser random Cayley
graphs*, proved in Appendix B: let `0 < δ`, `0 < η` and `0 < ε`, and let `n` be prime. If
`k ≤ (log n) ^ (2 - η)`, `m ≥ δ * k ^ 2 / 10` and `k` is large, then at most
`n ^ ((2 + δ + ε) * m / k)` sets `X ⊆ ZMod n` have `k` elements and a restricted sumset of size `m`.
The proof gives the exponent `(2 + ε) * m / k` once `k` is at least `LargeSumset.k₀ δ η ε`, the
maximum of the threshold of Lemma B.2 for `ε / 2` and
`exp (max (exp ((5760 / (ε * δ)) ^ (1 / 3))) (max (8 / ε + 2) 6))`.

Fix `M = LargeSumset.M n`. By Lemma B.2 every `M`-dissociated subset of such a set `X` has at most
`d = (2 + ε / 2) * m / k` elements. Counting the sets by a maximal `M`-dissociated subset gives at
most `(n + 1) ^ d * (2 * k + 3) ^ ((M + 1) * k)` of them, and `(M + 1) * k * log (2 * k + 3)` is
small compared to `(m / k) * log n`.

## Main definitions

* `LargeSumset.k₀ δ η ε`: the lower bound on `k` in Proposition 8.6.

## Main statements

* `card_filter_le_rpow_two_add_mul_div`: Proposition 8.6 with exponent `(2 + ε) * m / k`.
-/

public section

open Finset Real CountingSetsWithSmallSumset

namespace IndepNumRandomCayleySumGraphs

/-- If `a ≤ b` and `2 ≤ b`, then `a ^ M + 1 ≤ b ^ (M + 1)`. -/
private lemma pow_add_one_le_pow_succ {a b : ℕ} (M : ℕ) (hab : a ≤ b) (hb : 2 ≤ b) :
    a ^ M + 1 ≤ b ^ (M + 1) := by
  rw [pow_succ]
  nlinarith [Nat.pow_le_pow_left hab M, Nat.one_le_pow M b (by grind)]

/-- If `1 ≤ x`, then `log (x + 1) ≤ log x + 1`. -/
private lemma log_add_one_le_log_add_one {x : ℝ} (hx : 1 ≤ x) : log (x + 1) ≤ log x + 1 := by
  grw [(by linarith : x + 1 ≤ 2 * x), log_mul two_ne_zero (by positivity)]
  linarith [log_two_lt_d9]

/-- The final estimate: `(n + 1) ^ d * (2 * k + 3) ^ ((M + 1) * k) ≤ n ^ ((2 + ε) * q)` when
`d ≤ (2 + ε / 2) * q`, `M ≤ log n / log (log n) ^ 4`, `δ * k / 10 ≤ q` and `log n` is large. -/
private lemma add_one_pow_mul_pow_le_rpow {n k d M : ℕ} {q δ ε : ℝ} (hn : 1 ≤ n) (hε : 0 < ε)
    (hδ : 0 < δ) (hd : d ≤ (2 + ε / 2) * q) (hq : δ * k / 10 ≤ q)
    (hM : M ≤ log n / log (log n) ^ 4) (hkL : 2 * k + 3 ≤ log n ^ 3) (hlog : 1 ≤ log (log n))
    (hL : 8 / ε + 2 ≤ log n)
    (hL₁ : 3 * log n / log (log n) ^ 3 + 3 * log (log n) ≤ ε * δ / 40 * log n) :
    (n + 1) ^ d * (2 * k + 3) ^ ((M + 1) * k) ≤ (n : ℝ) ^ ((2 + ε) * q) := by
  rw [rpow_def_of_pos (by positivity), ← exp_log (by positivity : (0 : ℝ) < (n + 1) ^ d *
    (2 * k + 3) ^ ((M + 1) * k)), exp_le_exp, log_mul (by positivity) (by positivity), log_pow,
    log_pow]
  have h₁ : (M + 1) * (3 * log (log n)) ≤ ε * δ / 40 * log n := by
    grw [hM, ← hL₁]
    field_simp
    linarith
  have h₂ : 2 + ε / 2 ≤ ε / 4 * log n := by
    grw [← hL]
    field_simp
    linarith
  grw [log_add_one_le_log_add_one (by exact_mod_cast hn), hkL, log_pow]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg k),
    mul_le_mul_of_nonneg_left h₂ ((by positivity : 0 ≤ δ * k / 10).trans hq),
    mul_le_mul_of_nonneg_right hd (log_natCast_nonneg n),
    mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ ε / 4 * log n)]

/-- `3 * L / log L ^ 3 + 3 * log L ≤ θ * L` if `L > 0`, `log L ≥ 1` and `θ * log L ^ 3 ≥ 144`. -/
private lemma div_log_pow_add_le_of_le_mul_log_pow {θ L : ℝ} (hθ : 0 < θ) (hL : 0 < L)
    (hL1 : 1 ≤ log L) (h : 144 ≤ θ * log L ^ 3) :
    3 * L / log L ^ 3 + 3 * log L ≤ θ * L := by
  have hLx : log L ^ 4 / 24 ≤ L := by
    simpa [exp_log hL, Nat.factorial] using pow_div_factorial_le_exp (x := log L) (by linarith) 4
  have h₁ : 3 * L / log L ^ 3 ≤ θ * L / 48 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h hL.le]
  nlinarith [mul_le_mul_of_nonneg_left hLx hθ.le,
    mul_le_mul_of_nonneg_right h (by linarith : 0 ≤ log L)]

/-- If `log L ≥ exp ((5760 / (ε * δ)) ^ (1 / 3))`, then `144 ≤ ε * δ / 40 * log (log L) ^ 3`. -/
private lemma le_mul_log_log_pow_of_exp_le {ε δ L : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (h : exp ((5760 / (ε * δ)) ^ (1 / 3 : ℝ)) ≤ log L) :
    144 ≤ ε * δ / 40 * log (log L) ^ 3 := by
  have h₃ := pow_le_pow_left₀ (by positivity)
    ((le_log_iff_exp_le ((exp_pos _).trans_le h)).2 h) 3
  rw [← rpow_natCast, ← rpow_mul (by positivity)] at h₃
  norm_num at h₃
  grw [← h₃]
  field_simp
  norm_num

/-- The lower bound on `k` in Proposition 8.6: the maximum of
`exp ((15 * (32 / min η 1) ^ 4) ^ (8 / min η 1))`, `(32 / ε + 4) ^ (4 / min η 1)`,
`10464 * (16 / ε + 4) ^ 9 * (10 / δ + 1) ^ 8` and
`exp (max (exp ((5760 / (ε * δ)) ^ (1 / 3))) (max (8 / ε + 2) 6))`. -/
noncomputable def LargeSumset.k₀ (δ η ε : ℝ) : ℝ :=
  max (max (exp ((15 * (32 / min η 1) ^ 4) ^ (8 / min η 1)))
      (max ((32 / ε + 4) ^ (4 / min η 1)) (10464 * (16 / ε + 4) ^ 9 * (10 / δ + 1) ^ 8)))
    (exp (max (exp ((5760 / (ε * δ)) ^ (1 / 3 : ℝ))) (max (8 / ε + 2) 6)))

/-- Proposition 8.6 with exponent `(2 + ε) * m / k`. Let `0 < δ`, `0 < η`, `0 < ε`, and let
`LargeSumset.k₀ δ η ε ≤ k`. If `n` is prime, `k ≤ (log n) ^ (2 - η)` and `δ * k ^ 2 / 10 ≤ m`, then
at most `n ^ ((2 + ε) * m / k)` sets `X ⊆ ZMod n` have `k` elements and a restricted sumset of size
`m`. -/
lemma card_filter_le_rpow_two_add_mul_div {δ η ε : ℝ} (hδ : 0 < δ) (hη : 0 < η) (hε : 0 < ε) {k : ℕ}
    (hk : LargeSumset.k₀ δ η ε ≤ k) {n m : ℕ} [Fact n.Prime] (hkn : k ≤ log n ^ (2 - η))
    (hm : δ * k ^ 2 / 10 ≤ m) :
    #{X : Finset (ZMod n) | #X = k ∧ #(restrictedSumset X) = m} ≤
      (n : ℝ) ^ ((2 + ε) * m / k) := by
  rw [LargeSumset.k₀] at hk
  obtain ⟨hkB, hkL⟩ := max_le_iff.1 hk
  have hn := (Fact.out : n.Prime).one_lt
  obtain hnk | hnk := lt_or_ge n k
  · rw [card_eq_zero.2 (filter_eq_empty_iff.2 ?_), Nat.cast_zero]
    · positivity
    rintro X - ⟨rfl, -⟩
    exact hnk.not_ge ((card_le_univ X).trans_eq (ZMod.card n))
  obtain ⟨hc, hL⟩ := max_le_iff.1
    ((le_log_iff_exp_le (by positivity)).2 (hkL.trans (by exact_mod_cast hnk : (k : ℝ) ≤ n)))
  obtain ⟨hL₂, hL₃⟩ := max_le_iff.1 hL
  have hlog : 1 ≤ log (log n) := by
    rw [le_log_iff_exp_le (by linarith)]
    linarith [exp_one_lt_three]
  grw [card_le_of_forall_isMDissociated_card_le (LargeSumset.M_lt hlog) (k := k)
    (d := min ⌊(2 + ε / 2) * m / k⌋₊ k) ?_ ?_,
    pow_add_one_le_pow_succ _ (by grind : 2 * min ⌊(2 + ε / 2) * m / k⌋₊ k + 3 ≤ 2 * k + 3)
      (by grind), ← pow_mul]
  · push_cast
    rw [mul_div_assoc (2 + ε)]
    refine add_one_pow_mul_pow_le_rpow hn.le hε hδ ?_ ?_ (LargeSumset.M_le n) ?_ hlog hL₂
      (div_log_pow_add_le_of_le_mul_log_pow (by positivity) (by linarith) hlog
        (le_mul_log_log_pow_of_exp_le hε hδ hc))
    · grw [min_le_left, Nat.floor_le (by positivity), mul_div_assoc]
    · rw [le_div_iff₀ ((exp_pos _).trans_le hkL)]
      nlinarith
    · have : k ≤ log n ^ 2 := by
        grw [hkn, rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ log n) (by linarith : 2 - η ≤ 2),
          rpow_two]
      nlinarith
  · intro X hX
    obtain ⟨-, hXk, -⟩ := mem_filter.1 hX
    exact hXk.le
  · intro X hX D hDX hD
    obtain ⟨-, rfl, hXm⟩ := mem_filter.1 hX
    refine le_min (Nat.le_floor ?_) (card_le_card hDX)
    rw [(by ring : 32 / ε = 16 / (ε / 2)), (by ring : 16 / ε = 8 / (ε / 2))] at hkB
    exact card_le_of_isMDissociated hδ hη (by positivity) hkB hkn hm rfl hXm hDX hD

/-- The threshold of Proposition 8.6 for `δ = ε / 4`, `η = 1 / 2` and `ε / 2` in place of `ε` is at
most `exp (exp (10 ^ 4 / ε))` if `0 < ε ≤ 1`. -/
lemma LargeSumset.k₀_le_exp_exp {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    LargeSumset.k₀ (ε / 4) (1 / 2) (ε / 2) ≤ exp (exp (10 ^ 4 / ε)) := by
  rw [LargeSumset.k₀]
  have hx : 10 ^ 4 ≤ 10 ^ 4 / ε := le_div_self (by norm_num) hε hε1
  refine max_le (max_le ?_ (max_le ?_ ?_)) ?_
  · rw [exp_le_exp, (by norm_num : (32 : ℝ) / min (1 / 2) 1 = 64),
      (by norm_num : (8 : ℝ) / min (1 / 2) 1 = (16 : ℕ)), rpow_natCast]
    grw [← hx, ← pow_div_factorial_le_exp (10 ^ 4) (by norm_num) 60]
    norm_num [Nat.factorial]
  · rw [(by norm_num : (4 : ℝ) / min (1 / 2) 1 = (8 : ℕ)), rpow_natCast]
    grw [← exp_le_exp_exp, ← div_pow_le_exp hε hε1 (j := 8) (c := 68 ^ 8) (by norm_num)
      (by norm_num), ← div_pow, div_div_add_le_div hε hε1 (c := 68) (by norm_num) (by norm_num)]
  · grw [← exp_le_exp_exp, ← div_pow_le_exp hε hε1 (j := 17) (c := 10464 * 36 ^ 9 * 41 ^ 8)
      (by norm_num) (by norm_num), div_div_add_le_div hε hε1 (a := 16) (d := 2) (c := 36)
      (by norm_num) (by norm_num), div_div_add_le_div hε hε1 (a := 10) (d := 4) (c := 41)
      (by norm_num) (by norm_num)]
    apply le_of_eq
    field_simp
  · rw [exp_le_exp]
    refine max_le ?_ (max_le ?_ ?_)
    · rw [exp_le_exp, one_div, rpow_inv_le_iff_of_pos (by positivity) (by positivity)
        (by norm_num), rpow_ofNat, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hε1 (sq_nonneg ε)]
    · grw [div_div_add_le_div hε hε1 (a := 8) (d := 2) (c := 18) (by norm_num) (by norm_num)]
      simpa using div_pow_le_exp hε hε1 (j := 1) (c := 18) (by norm_num) (by norm_num)
    · linarith [add_one_le_exp (10 ^ 4 / ε)]

end IndepNumRandomCayleySumGraphs
