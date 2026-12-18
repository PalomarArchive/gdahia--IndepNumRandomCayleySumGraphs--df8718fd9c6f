/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import IndepNumRandomCayleySumGraphs.UpperBound.Fingerprints
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import ChangFreimanRuzsa.Explicit
import IndepNumRandomCayleySumGraphs.Analysis.Rpow
import IndepNumRandomCayleySumGraphs.Fingerprint.Basic
import SumOfSetsInSeveralDimensions.FreimanDimensionSumsetBounds

/-!
# Fingerprints of sets with small sumset

Section 8.1 of Campos, Dahia and Marciano, with the fingerprint lemma of Nenadov, *A remark on the
independence number of sparse random Cayley sum graphs*. Let `X ⊆ ZMod n` have `k` elements and a
restricted sumset of size at most `k ^ (41 / 40)`, so `#(X + X) ≤ 2 * k ^ (41 / 40)`. A subset `X'`
with `#X' ≥ k / 2` has robust Freiman dimension `d = freimanDim X' ≤ 8 * k ^ (1 / 40)`, and Chang's
theorem with `κ = 4 * k ^ (1 / 40)` puts `X'` inside a proper progression of dimension at most `d`
with at most `changBound k` points. The fingerprint lemma then gives `F ⊆ X'` with at most
`20 * k ^ (11 / 20)` elements and `#(restrictedSumset F) ≥ (1 - ε / 8) * (d + 1) * k / 2`.

## Main definitions

* `changBound k`: the bound `exp (10 ^ 30 * κ ^ 7 + 7 * κ ^ 2 * log 2) * k` on the number of points
  of the progression of Chang's theorem, with `κ = 4 * k ^ (1 / 40)`.

## Main statements

* `exists_subset_mem_fingerprints`: for `k ≥ max 8 (640 / ε) ^ 40`, every `k`-set with small
  restricted sumset contains a fingerprint.
-/

public section

open Finset Real CountingSetsWithSmallSumset SumOfSetsInSeveralDimensions
open scoped Pointwise

namespace IndepNumRandomCayleySumGraphs

/-- The bound `exp (10 ^ 30 * κ ^ 7 + 7 * κ ^ 2 * log 2) * k` on the number of points of the
progression of Chang's theorem with `t = 2` and `κ = 4 * k ^ (1 / 40)`. -/
noncomputable def changBound (k : ℕ) : ℝ :=
  exp (10 ^ 30 * (4 * k ^ (1 / 40 : ℝ)) ^ 7 + 7 * (4 * k ^ (1 / 40 : ℝ)) ^ 2 * log 2) * k

/-- `1 ≤ changBound k` for `k ≥ 1`. -/
lemma one_le_changBound {k : ℕ} (hk : 1 ≤ k) : 1 ≤ changBound k :=
  one_le_mul_of_one_le_of_one_le (one_le_exp (by positivity)) (by exact_mod_cast hk)

/-- `log (changBound k)` for `k ≥ 1`. -/
lemma log_changBound {k : ℕ} (hk : 1 ≤ k) : log (changBound k) =
    10 ^ 30 * (4 * (k : ℝ) ^ (1 / 40 : ℝ)) ^ 7 + 7 * (4 * (k : ℝ) ^ (1 / 40 : ℝ)) ^ 2 * log 2 +
      log k := by
  rw [changBound, log_mul (by positivity) (by positivity), log_exp]

/-- A set with at least `(1 - 4 / r) * r ^ 40` elements has at least `r ^ 40 / 2` elements if
`8 ≤ r`. -/
private lemma pow_forty_div_two_le {r x : ℝ} (hr : 8 ≤ r) (hx : (1 - 4 / r) * r ^ 40 ≤ x) :
    r ^ 40 / 2 ≤ x := by
  grw [← hx]
  field_simp
  nlinarith [pow_pos (by linarith : 0 < r) 39]

/-- With `ℓ = ⌈r ^ 20⌉₊` and `d ≤ 8 * r - 1`, the size `ℓ * (d + 1)` of the first part of a
fingerprint is at most `16 * r ^ 21`. -/
private lemma ceil_pow_mul_le {r : ℝ} {d : ℕ} (hr : 8 ≤ r) (hd : d ≤ 8 * r - 1) :
    ⌈r ^ 20⌉₊ * (d + 1) ≤ 16 * r ^ 21 := by
  calc ⌈r ^ 20⌉₊ * (d + 1) ≤ (r ^ 20 + r ^ 20) * (8 * r) := by
        gcongr
        · linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ r ^ 20),
            one_le_pow₀ (by linarith : 1 ≤ r) (n := 20)]
        · linarith
    _ = 16 * r ^ 21 := by ring

/-- The product `(1 - 2 * (r ^ 2)⁻¹) * (1 - 4 / r)` is at least `1 - ε / 16` if `8 ≤ r` and
`640 / ε ≤ r`. -/
private lemma one_sub_div_sixteen_le_mul {ε r : ℝ} (hε : 0 < ε) (hr : 8 ≤ r)
    (hrε : 640 / ε ≤ r) : 1 - ε / 16 ≤ (1 - 2 * (r ^ 2)⁻¹) * (1 - 4 / r) := by
  rw [← inv_pow, div_eq_mul_inv 4 r]
  nlinarith [(inv_anti₀ (by positivity) hrε).trans_eq (inv_div 640 ε),
    inv_anti₀ (by norm_num) hr, inv_pos.2 (by linarith : 0 < r)]

/-- The loss `40 * r ^ 22` is at most `ε / 16 * r ^ 40 * (d + 1)` if `8 ≤ r` and `640 / ε ≤ r`. -/
private lemma forty_mul_pow_le {ε r : ℝ} {d : ℕ} (hε : 0 < ε) (hr : 8 ≤ r) (hrε : 640 / ε ≤ r) :
    40 * r ^ 22 ≤ ε / 16 * r ^ 40 * (d + 1) := by
  rw [div_le_iff₀ hε] at hrε
  calc 40 * r ^ 22 ≤ 40 * r ^ 39 := by gcongr <;> grind
    _ ≤ ε * r / 16 * r ^ 39 := by gcongr; linarith
    _ = ε / 16 * r ^ 40 * 1 := by ring
    _ ≤ ε / 16 * r ^ 40 * (d + 1) := by gcongr; simp

section Group

variable {G : Type*} [DecidableEq G] [AddCommGroup G]

/-- Steps 1 to 3 of the proof. Let `8 ≤ r` and let `X` have `r ^ 40` elements and a restricted
sumset of size at most `r ^ 41`. Then some `X' ⊆ X` with at least `(1 - 4 / r) * r ^ 40` elements
has `(r ^ 2)⁻¹`-robust Freiman dimension `freimanDim X' ≤ 8 * r - 1`, and
`#(X' + X') ≤ 4 * r * #X'`. -/
private lemma exists_subset_hasRobustFreimanDim_freimanDim_le {X : Finset G} {r : ℝ}
    (hr : 8 ≤ r) (hX : #X = r ^ 40) (hXX : #(restrictedSumset X) ≤ r ^ 41) :
    ∃ X' ⊆ X, (1 - 4 / r) * r ^ 40 ≤ #X' ∧ HasRobustFreimanDim (r ^ 2)⁻¹ (freimanDim X') X' ∧
      #(X' + X') ≤ 4 * r * #X' ∧ freimanDim X' ≤ 8 * r - 1 := by
  have hr0 : 0 < r := by linarith
  have hXX' : #(X + X) ≤ 2 * r * #X := by
    grw [card_add_le_card_restrictedSumset_add_card]
    push_cast
    rw [hX]
    linarith [pow_le_pow_right₀ (by linarith : 1 ≤ r) (by norm_num : 40 ≤ 41)]
  obtain ⟨X', hX'X, hX', hrob⟩ :=
    exists_subset_le_card_and_hasRobustFreimanDim (by positivity : 0 ≤ (r ^ 2)⁻¹) X
  have hX'lo : (1 - 4 / r) * r ^ 40 ≤ #X' := by
    grw [← hX', freimanDim_le_two_mul_sub_one_of_card_add_le
      (card_pos.1 (Nat.cast_pos.1 (hX ▸ pow_pos hr0 40))) hXX', hX]
    gcongr
    field_simp
    linarith
  have hX'X' : #(X' + X') ≤ 4 * r * #X' := by
    grw [add_subset_add hX'X hX'X, hXX', hX]
    nlinarith [pow_forty_div_two_le hr hX'lo]
  refine ⟨X', hX'X, hX'lo, hrob, hX'X', ?_⟩
  linarith [freimanDim_le_two_mul_sub_one_of_card_add_le (card_pos.1 (Nat.cast_pos.1
    ((pow_forty_div_two_le hr hX'lo).trans_lt' (by positivity)))) hX'X']

/-- `(1 - ε / 16) * r ^ 40 * (d + 1) ≤ (1 - 2 * (r ^ 2)⁻¹) * (d + 1) * x` if `0 < ε`, `8 ≤ r`,
`640 / ε ≤ r` and `(1 - 4 / r) * r ^ 40 ≤ x`. -/
private lemma one_sub_div_sixteen_mul_le {ε r x : ℝ} {d : ℕ} (hε : 0 < ε) (hr : 8 ≤ r)
    (hrε : 640 / ε ≤ r) (hlo : (1 - 4 / r) * r ^ 40 ≤ x) :
    (1 - ε / 16) * r ^ 40 * (d + 1) ≤ (1 - 2 * (r ^ 2)⁻¹) * (d + 1) * x := by
  have hr0 : 0 < r := by linarith
  grw [← hlo]
  · linarith [mul_le_mul_of_nonneg_right (one_sub_div_sixteen_le_mul hε hr hrε)
      (by positivity : 0 ≤ r ^ 40 * (d + 1))]
  · refine mul_nonneg ?_ (by positivity)
    rw [sub_nonneg, ← div_eq_mul_inv, div_le_one (by positivity)]
    nlinarith

/-- Steps 5 to 7 of the proof. Let `8 ≤ r` and `640 / ε ≤ r`. If `X'` has between
`(1 - 4 / r) * r ^ 40` and `r ^ 40` elements and `(r ^ 2)⁻¹`-robust Freiman dimension
`d ≤ 8 * r - 1`, then the fingerprint lemma with `ℓ = ⌈r ^ 20⌉₊` gives `F ⊆ X'` with at most
`20 * r ^ 22` elements and `#(restrictedSumset F) ≥ (1 - ε / 8) * r ^ 40 / 2 * (d + 1)`. -/
private lemma exists_subset_card_le_and_le_card_restrictedSumset {X' : Finset G} {ε r : ℝ}
    {d : ℕ} (hε : 0 < ε) (hr : 8 ≤ r) (hrε : 640 / ε ≤ r) (hlo : (1 - 4 / r) * r ^ 40 ≤ #X')
    (hhi : #X' ≤ r ^ 40) (hd : d ≤ 8 * r - 1) (hX' : HasRobustFreimanDim (r ^ 2)⁻¹ d X') :
    ∃ F ⊆ X', #F ≤ 20 * r ^ 22 ∧ (1 - ε / 8) * r ^ 40 / 2 * (d + 1) ≤ #(restrictedSumset F) := by
  have hr0 : 0 < r := by linarith
  have hℓ := ceil_pow_mul_le hr hd
  have hℓX : ⌈r ^ 20⌉₊ * (d + 1) ≤ (r ^ 2)⁻¹ * #X' := by
    grw [hℓ, ← pow_forty_div_two_le hr hlo]
    field_simp
    nlinarith [pow_le_pow_left₀ (by norm_num) hr 17, pow_pos hr0 21]
  obtain ⟨F, hFX, hF, hFF⟩ := exists_subset_card_le_and_mul_card_le_two_mul_card_add_self
    (by positivity) (Nat.ceil_pos.2 (by positivity)) hℓX hX'
  have hF' : #F ≤ 20 * r ^ 22 := by
    grw [hF, hℓ, hhi, ← Nat.le_ceil]
    field_simp
    nlinarith [pow_le_pow_right₀ (by linarith : 1 ≤ r) (by norm_num : 21 ≤ 22),
      one_le_pow₀ (by linarith : 1 ≤ r) (n := 22)]
  refine ⟨F, hFX, hF', ?_⟩
  grw [card_add_le_card_restrictedSumset_add_card] at hFF
  push_cast at hFF
  linarith [forty_mul_pow_le (d := d) hε hr hrε, one_sub_div_sixteen_mul_le (d := d) hε hr hrε hlo]

end Group

/-- The exponent `10 ^ 10 * κ ^ 2 * (1 + log κ) ^ 3 + 2 * κ * log 2` of Chang's theorem with `t = 2`
is at most `10 ^ 30 * κ ^ 7 + 7 * κ ^ 2 * log 2` if `1 ≤ κ`, since `1 + log κ ≤ κ`. -/
private lemma chang_exponent_le {κ : ℝ} (hκ : 1 ≤ κ) :
    10 ^ 10 * κ ^ 2 * (1 + log κ) ^ 3 + 2 * κ * log 2 ≤ 10 ^ 30 * κ ^ 7 + 7 * κ ^ 2 * log 2 := by
  grw [pow_le_pow_left₀ (by linarith [log_nonneg hκ])
    (by linarith [log_le_sub_one_of_pos (by linarith : 0 < κ)] : 1 + log κ ≤ κ) 3]
  nlinarith [pow_le_pow_right₀ hκ (by norm_num : 5 ≤ 7), pow_pos (by linarith : 0 < κ) 7,
    mul_le_mul_of_nonneg_right (by nlinarith : κ ≤ κ ^ 2) (log_nonneg one_le_two),
    mul_nonneg (sq_nonneg κ) (log_nonneg one_le_two)]

/-- Step 4 of the proof, Chang's theorem with `t = 2` and `κ = 4 * k ^ (1 / 40)`. Let
`8 ≤ k ^ (1 / 40)` and `changBound k ≤ n` for a prime `n`. A set `X' ⊆ ZMod n` with between `k / 2`
and `k` elements and `#(X' + X') ≤ 4 * k ^ (1 / 40) * #X'` lies in the points of a proper
progression of dimension at most `freimanDim X'` with at most `⌊changBound k⌋₊` points. -/
private lemma exists_mem_properGAPPointSets_subset {n k : ℕ} [Fact n.Prime]
    {X' : Finset (ZMod n)} (hr : 8 ≤ (k : ℝ) ^ (1 / 40 : ℝ)) (hn : changBound k ≤ n)
    (hlo : (k : ℝ) / 2 ≤ #X') (hhi : #X' ≤ k)
    (hXX : #(X' + X') ≤ 4 * (k : ℝ) ^ (1 / 40 : ℝ) * #X') :
    ∃ P ∈ properGAPPointSets (ZMod n) (freimanDim X') ⌊changBound k⌋₊, X' ⊆ P := by
  have hk := (rpow_one_div_ofNat_pow_ofNat (Nat.cast_nonneg k) 40).symm
  set r := (k : ℝ) ^ (1 / 40 : ℝ)
  have hb : exp (10 ^ 10 * (4 * r) ^ 2 * (1 + log (4 * r)) ^ 3 + 2 * (4 * r) * log ((2 : ℕ) : ℝ)) *
      #X' ≤ changBound k := by
    rw [changBound, Nat.cast_ofNat]
    gcongr exp ?_ * ?_
    · exact chang_exponent_le (by linarith)
    · exact_mod_cast hhi
  have hX' : 7 * 10 ^ 7 * (4 * r) ^ 2 ≤ #X' := by
    grw [← hlo, hk]
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hr 38) (sq_nonneg r),
      sq_nonneg r]
  obtain ⟨Q, hQ, hXQ, hdim, hcard⟩ :=
    ChangFreimanRuzsa.exists_tProperGAP_zmod_subset_dim_le_freimanDim_card_le (t := 2)
      (κ := 4 * r) X' Fact.out le_rfl (by linarith) hXX hX' (hb.trans hn)
  have hQ1 : Q.Proper 1 := by simpa using GAP.proper_natCast_mono (s := 1) (by norm_num) hQ
  exact ⟨Q.toFinset, mem_properGAPPointSets.2 ⟨Q, hQ1, hdim, Nat.le_floor (hcard.trans hb), rfl⟩,
    hXQ⟩

/-- Fingerprints of sets with small restricted sumset. Let `0 < ε` and `max 8 (640 / ε) ^ 40 ≤ k`.
If `n` is a prime with `changBound k ≤ n`, then every `X ⊆ ZMod n` with `k` elements and
`#(restrictedSumset X) ≤ k ^ (41 / 40)` contains a set of `fingerprints (ZMod n) d s f c` with
`d ≤ ⌊8 * k ^ (1 / 40)⌋₊`, `s = ⌊changBound k⌋₊`, `f = ⌊20 * k ^ (11 / 20)⌋₊` and
`c = (1 - ε / 8) * k / 2`. -/
lemma exists_subset_mem_fingerprints {ε : ℝ} (hε : 0 < ε) {k : ℕ} (hk : max 8 (640 / ε) ^ 40 ≤ k)
    {n : ℕ} [Fact n.Prime] (hn : changBound k ≤ n) {X : Finset (ZMod n)} (hX : #X = k)
    (hXr : #(restrictedSumset X) ≤ (k : ℝ) ^ (41 / 40 : ℝ)) :
    ∃ d ≤ ⌊8 * (k : ℝ) ^ (1 / 40 : ℝ)⌋₊, ∃ F ⊆ X, F ∈ fingerprints (ZMod n) d
      ⌊changBound k⌋₊ ⌊20 * (k : ℝ) ^ (11 / 20 : ℝ)⌋₊ ((1 - ε / 8) * k / 2) := by
  have hk40 := (rpow_one_div_ofNat_pow_ofNat (Nat.cast_nonneg k) 40).symm
  rw [rpow_ofNat_div_eq_pow (Nat.cast_nonneg k)] at hXr
  set r := (k : ℝ) ^ (1 / 40 : ℝ)
  obtain ⟨hr8, hrε⟩ := max_le_iff.1
    (le_of_pow_le_pow_left₀ (by norm_num) (by positivity) (hk40 ▸ hk))
  obtain ⟨X', hX'X, hlo, hrob, hX'X', hd⟩ :=
    exists_subset_hasRobustFreimanDim_freimanDim_le hr8 (hX ▸ hk40) hXr
  have hhi : #X' ≤ k := hX ▸ card_le_card hX'X
  obtain ⟨P, hP, hX'P⟩ := exists_mem_properGAPPointSets_subset hr8 hn
    (hk40 ▸ pow_forty_div_two_le hr8 hlo) hhi hX'X'
  obtain ⟨F, hFX', hF, hFr⟩ := exists_subset_card_le_and_le_card_restrictedSumset hε hr8 hrε hlo
    (hk40 ▸ Nat.cast_le.2 hhi) hd hrob
  refine ⟨freimanDim X', Nat.le_floor (by linarith), F, hFX'.trans hX'X, mem_fingerprints.2
    ⟨⟨P, hP, hFX'.trans hX'P⟩, Nat.le_floor ?_, hk40 ▸ hFr⟩⟩
  rwa [(by norm_num : (11 / 20 : ℝ) = 22 / 40), rpow_ofNat_div_eq_pow (Nat.cast_nonneg k)]

end IndepNumRandomCayleySumGraphs
