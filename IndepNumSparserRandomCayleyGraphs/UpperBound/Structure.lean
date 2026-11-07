/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import IndepNumSparserRandomCayleyGraphs.UpperBound.Fingerprints
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import ChangFreimanRuzsa.Explicit
import IndepNumSparserRandomCayleyGraphs.Fingerprint.Basic
import SumOfSetsInSeveralDimensions.FreimanDimensionSumsetBounds

/-!
# Fingerprints of sets with small restricted sumset

Section 8.1 of Campos, Dahia and Marciano, with the fingerprint lemma of Nenadov, *A remark on the
independence number of sparse random Cayley sum graphs*. Let `X ⊆ ZMod n` have `k` elements and a
restricted sumset of size at most `k ^ (41 / 40)`, so `#(X + X) ≤ 2 * k ^ (41 / 40)`. A subset
`X'` with `#X' ≥ k / 2` has robust Freiman dimension `d = freimanDim X' ≤ 8 * k ^ (1 / 40)`, and
Chang's theorem with `κ = 4 * k ^ (1 / 40)` puts `X'` inside a proper progression of dimension at
most `d` with at most `changBound k` points. The fingerprint lemma then gives `F ⊆ X'` with at
most `20 * k ^ (11 / 20)` elements and `#(restrictedSumset F) ≥ (1 - ε / 8) * (d + 1) * k / 2`.

## Main definitions

* `changBound k`: the bound `exp (10 ^ 30 * κ ^ 7 + 7 * κ ^ 2 * log 2) * k` of Chang's theorem,
  with `κ = 4 * k ^ (1 / 40)`.

## Main statements

* `exists_subset_mem_fingerprints`: for `k ≥ max 8 (640 / ε) ^ 40`, every `k`-set with small
  restricted sumset contains a fingerprint.
-/

@[expose] public section

open Finset Real CountingSetsWithSmallSumset SumOfSetsInSeveralDimensions
open scoped Pointwise

namespace IndepNumSparserRandomCayleyGraphs

/-- The bound `exp (10 ^ 30 * κ ^ 7 + 7 * κ ^ 2 * log 2) * k` on the number of points of the
progression of Chang's theorem with `t = 2` and `κ = 4 * k ^ (1 / 40)`. -/
noncomputable def changBound (k : ℕ) : ℝ :=
  exp (10 ^ 30 * (4 * (k : ℝ) ^ (1 / 40 : ℝ)) ^ 7 +
    7 * (4 * (k : ℝ) ^ (1 / 40 : ℝ)) ^ 2 * log 2) * k

/-- `x ^ (a / 40) = (x ^ (1 / 40)) ^ a` for `x ≥ 0`. -/
private lemma rpow_div_forty_eq_pow {x : ℝ} (hx : 0 ≤ x) (a : ℕ) :
    x ^ ((a : ℝ) / 40) = (x ^ (1 / 40 : ℝ)) ^ a := by
  rw [← rpow_natCast, ← rpow_mul hx]
  ring_nf

section Group

variable {G : Type*} [DecidableEq G] [AddCommGroup G]

/-- Steps 1 to 3 of the proof. Let `8 ≤ r` and let `X` have `r ^ 40` elements and a restricted
sumset of size at most `r ^ 41`. Then some `X' ⊆ X` with at least `(1 - 4 / r) * r ^ 40` elements
has `(r ^ 2)⁻¹`-robust Freiman dimension `freimanDim X' ≤ 8 * r - 1`, and
`#(X' + X') ≤ 4 * r * #X'`. -/
private lemma exists_subset_hasRobustFreimanDim_freimanDim_le {X : Finset G} {r : ℝ}
    (hr : 8 ≤ r) (hX : (#X : ℝ) = r ^ 40) (hXX : (#(restrictedSumset X) : ℝ) ≤ r ^ 41) :
    ∃ X' ⊆ X, (1 - 4 / r) * r ^ 40 ≤ #X' ∧
      HasRobustFreimanDim (r ^ 2)⁻¹ (freimanDim X') X' ∧ (#(X' + X') : ℝ) ≤ 4 * r * #X' ∧
      (freimanDim X' : ℝ) ≤ 8 * r - 1 := by
  have hr0 : 0 < r := by linarith
  have hr40 : r ^ 40 ≤ r ^ 41 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hXX' : (#(X + X) : ℝ) ≤ 2 * r * #X := by
    have := card_add_le_card_restrictedSumset_add_card X
    have : (#(X + X) : ℝ) ≤ #(restrictedSumset X) + #X := by exact_mod_cast this
    rw [hX]
    nlinarith
  have hXne : X.Nonempty := by
    rw [← card_pos, ← Nat.cast_pos (α := ℝ), hX]
    positivity
  have hdX := freimanDim_le_two_mul_sub_one_of_card_add_le hXne hXX'
  obtain ⟨X', hX'X, hX', hrob⟩ :=
    exists_subset_hasRobustFreimanDim (inv_nonneg.2 (sq_nonneg r)) X
  have hX'lo : (1 - 4 / r) * r ^ 40 ≤ #X' := by
    refine le_trans ?_ hX'
    rw [hX]
    gcongr
    calc (r ^ 2)⁻¹ * freimanDim X ≤ (r ^ 2)⁻¹ * (4 * r) := by gcongr; linarith
      _ = 4 / r := by field_simp
  have h4r : 4 / r ≤ 1 / 2 := by rw [div_le_iff₀ hr0]; linarith
  have hX'half : r ^ 40 / 2 ≤ #X' := by nlinarith [pow_pos hr0 40]
  have hX'X' : (#(X' + X') : ℝ) ≤ 4 * r * #X' := by
    have : (#(X' + X') : ℝ) ≤ #(X + X) := by
      exact_mod_cast card_le_card (add_subset_add hX'X hX'X)
    rw [hX] at hXX'
    nlinarith
  refine ⟨X', hX'X, hX'lo, hrob, hX'X', ?_⟩
  have hX'ne : X'.Nonempty := by
    rw [← card_pos, ← Nat.cast_pos (α := ℝ)]
    linarith [pow_pos hr0 40]
  linarith [freimanDim_le_two_mul_sub_one_of_card_add_le hX'ne hX'X']

/-- The product `(1 - 2 * (r ^ 2)⁻¹) * (1 - 4 / r)` is at least `1 - ε / 16` if `8 ≤ r` and
`640 / ε ≤ r`. -/
private lemma one_sub_div_sixteen_le_mul {ε r : ℝ} (hε : 0 < ε) (hr : 8 ≤ r)
    (hrε : 640 / ε ≤ r) : 1 - ε / 16 ≤ (1 - 2 * (r ^ 2)⁻¹) * (1 - 4 / r) := by
  have hr0 : 0 < r := by linarith
  have hw : 1 / r ≤ ε / 640 := by
    rw [div_le_iff₀ hr0, div_mul_eq_mul_div, le_div_iff₀ (by norm_num)]
    rw [div_le_iff₀ hε] at hrε
    linarith
  have hw8 : 1 / r ≤ 1 / 8 := by gcongr
  have hw0 : 0 < 1 / r := by positivity
  rw [show (r ^ 2)⁻¹ = 1 / r * (1 / r) by field_simp, show 4 / r = 4 * (1 / r) by ring]
  nlinarith

/-- Steps 5 to 7 of the proof. Let `8 ≤ r` and `640 / ε ≤ r`. If `X'` has between
`(1 - 4 / r) * r ^ 40` and `r ^ 40` elements and `(r ^ 2)⁻¹`-robust Freiman dimension
`d ≤ 8 * r - 1`, then the fingerprint lemma gives `F ⊆ X'` with at most `20 * r ^ 22` elements
and `#(restrictedSumset F) ≥ (1 - ε / 8) * r ^ 40 / 2 * (d + 1)`. -/
private lemma exists_subset_card_le_and_le_card_restrictedSumset {X' : Finset G} {ε r : ℝ}
    {d : ℕ} (hε : 0 < ε) (hr : 8 ≤ r) (hrε : 640 / ε ≤ r)
    (hlo : (1 - 4 / r) * r ^ 40 ≤ #X') (hhi : (#X' : ℝ) ≤ r ^ 40) (hd : (d : ℝ) ≤ 8 * r - 1)
    (hX' : HasRobustFreimanDim (r ^ 2)⁻¹ d X') :
    ∃ F ⊆ X', (#F : ℝ) ≤ 20 * r ^ 22 ∧
      (1 - ε / 8) * r ^ 40 / 2 * (d + 1) ≤ #(restrictedSumset F) := by
  have hr0 : 0 < r := by linarith
  have h4r : 4 / r ≤ 1 / 2 := by rw [div_le_iff₀ hr0]; linarith
  have hhalf : r ^ 40 / 2 ≤ #X' := by nlinarith [pow_pos hr0 40]
  have hr1 : 1 ≤ r ^ 20 := one_le_pow₀ (by linarith)
  have hℓlo : r ^ 20 ≤ ⌈r ^ 20⌉₊ := Nat.le_ceil _
  have hℓhi : (⌈r ^ 20⌉₊ : ℝ) ≤ 2 * r ^ 20 := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ r ^ 20 by positivity)]
  have hℓd : (⌈r ^ 20⌉₊ : ℝ) * (d + 1) ≤ 16 * r ^ 21 := by
    calc (⌈r ^ 20⌉₊ : ℝ) * (d + 1) ≤ 2 * r ^ 20 * (8 * r) := by gcongr; linarith
      _ = 16 * r ^ 21 := by ring
  have hr17 : 32 ≤ r ^ 17 := by
    calc (32 : ℝ) ≤ 8 ^ 17 := by norm_num
      _ ≤ r ^ 17 := by gcongr
  have hℓX : (⌈r ^ 20⌉₊ : ℝ) * (d + 1) ≤ (r ^ 2)⁻¹ * #X' := by
    calc (⌈r ^ 20⌉₊ : ℝ) * (d + 1) ≤ 16 * r ^ 21 := hℓd
      _ ≤ r ^ 17 * r ^ 21 / 2 := by nlinarith [pow_pos hr0 21]
      _ = (r ^ 2)⁻¹ * (r ^ 40 / 2) := by field_simp
      _ ≤ (r ^ 2)⁻¹ * #X' := by gcongr
  obtain ⟨F, hFX, hF, hFF⟩ := exists_subset_card_le_and_mul_card_le_two_mul_card_add_self
    (by positivity) (Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by positivity)).ne') hℓX hX'
  have hdiv : (#X' : ℝ) / (⌈r ^ 20⌉₊ * (r ^ 2)⁻¹) ≤ r ^ 22 := by
    calc (#X' : ℝ) / (⌈r ^ 20⌉₊ * (r ^ 2)⁻¹) ≤ r ^ 40 / (r ^ 20 * (r ^ 2)⁻¹) := by
          gcongr
      _ = r ^ 22 := by field_simp
  have hr21 : 16 * r ^ 21 ≤ 2 * r ^ 22 := by
    rw [show r ^ 22 = r * r ^ 21 by ring]
    nlinarith [pow_pos hr0 21]
  have hr22 : 1 ≤ r ^ 22 := one_le_pow₀ (by linarith)
  have hFcard : (#F : ℝ) ≤ 20 * r ^ 22 := by linarith
  refine ⟨F, hFX, hFcard, ?_⟩
  have hsum : (#(F + F) : ℝ) ≤ #(restrictedSumset F) + #F := by
    exact_mod_cast card_add_le_card_restrictedSumset_add_card F
  have ha : 0 ≤ 1 - 2 * (r ^ 2)⁻¹ := by
    have : (r ^ 2)⁻¹ ≤ 1 / 2 := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  have hD : (1 : ℝ) ≤ d + 1 := by simp
  have hA : (1 - ε / 16) * r ^ 40 * (d + 1) ≤ (1 - 2 * (r ^ 2)⁻¹) * (d + 1) * #X' := by
    calc (1 - ε / 16) * r ^ 40 * (d + 1) ≤
          (1 - 2 * (r ^ 2)⁻¹) * (1 - 4 / r) * r ^ 40 * (d + 1) := by
          gcongr
          exact one_sub_div_sixteen_le_mul hε hr hrε
      _ = (1 - 2 * (r ^ 2)⁻¹) * (d + 1) * ((1 - 4 / r) * r ^ 40) := by ring
      _ ≤ (1 - 2 * (r ^ 2)⁻¹) * (d + 1) * #X' := by gcongr
  have hB : 20 * r ^ 22 ≤ ε * r ^ 40 * (d + 1) / 32 := by
    have h18 : r ≤ r ^ 18 := le_self_pow₀ (by linarith) (by norm_num)
    have hεr : 640 ≤ ε * r := by rwa [div_le_iff₀ hε, mul_comm] at hrε
    rw [show r ^ 40 = r ^ 18 * r ^ 22 by ring]
    have : 640 * r ^ 22 ≤ ε * r ^ 18 * r ^ 22 := by
      gcongr
      nlinarith
    nlinarith [pow_pos hr0 22, pow_pos hr0 18]
  nlinarith

end Group

/-- Step 4 of the proof, **Chang's theorem** with `t = 2` and `κ = 4 * k ^ (1 / 40)`. Let
`8 ≤ k ^ (1 / 40)` and `changBound k ≤ n` for a prime `n`. A set `X' ⊆ ZMod n` with between
`k / 2` and `k` elements and `#(X' + X') ≤ 4 * k ^ (1 / 40) * #X'` lies in the points of a proper
progression of dimension at most `freimanDim X'` with at most `changBound k` points. -/
private lemma exists_mem_properGAPPointSets_subset {n k : ℕ} [Fact n.Prime]
    {X' : Finset (ZMod n)} (hr : 8 ≤ (k : ℝ) ^ (1 / 40 : ℝ))
    (hk : (k : ℝ) = ((k : ℝ) ^ (1 / 40 : ℝ)) ^ 40) (hn : changBound k ≤ n)
    (hlo : (k : ℝ) / 2 ≤ #X') (hhi : (#X' : ℝ) ≤ k)
    (hXX : (#(X' + X') : ℝ) ≤ 4 * (k : ℝ) ^ (1 / 40 : ℝ) * #X') :
    ∃ P ∈ properGAPPointSets (ZMod n) (freimanDim X') ⌊changBound k⌋₊, X' ⊆ P := by
  set r := (k : ℝ) ^ (1 / 40 : ℝ)
  have hb : exp (10 ^ 30 * (4 * r) ^ 7 + 7 * (4 * r) ^ 2 * log ((2 : ℕ) : ℝ)) * #X' ≤
      changBound k := by
    rw [changBound, Nat.cast_ofNat]
    gcongr
  have hr38 : 8 ^ 38 ≤ r ^ 38 := by gcongr
  obtain ⟨Q, hQ, hXQ, hdim, hcard⟩ :=
    ChangFreimanRuzsa.exists_tProperGAP_zmod_subset_dim_le_freimanDim_card_le (t := 2)
      (κ := 4 * r) X' Fact.out le_rfl (by linarith) hXX
      (by rw [hk, show r ^ 40 = r ^ 2 * r ^ 38 by ring] at hlo; nlinarith [pow_pos (by
        linarith : 0 < r) 2]) (hb.trans hn)
  exact ⟨Q.toFinset, mem_properGAPPointSets.2 ⟨Q, ChangFreimanRuzsa.GAP.Proper.of_nsmul
    (by norm_num) hQ, hdim, Nat.le_floor (hcard.trans hb), rfl⟩, hXQ⟩

/-- **Fingerprints of sets with small restricted sumset**. Let `ε > 0` and
`max 8 (640 / ε) ^ 40 ≤ k`. If `n` is a prime with `changBound k ≤ n`, then every `X ⊆ ZMod n`
with `k` elements and `#(restrictedSumset X) ≤ k ^ (41 / 40)` contains a set of
`fingerprints (ZMod n) d s f c` with `d ≤ 8 * k ^ (1 / 40)`, `s = changBound k`,
`f = 20 * k ^ (11 / 20)` and `c = (1 - ε / 8) * k / 2`. -/
theorem exists_subset_mem_fingerprints {ε : ℝ} (hε : 0 < ε) {k : ℕ}
    (hk : max 8 (640 / ε) ^ 40 ≤ (k : ℝ)) :
    ∀ (n : ℕ) [Fact n.Prime], changBound k ≤ n →
      ∀ X : Finset (ZMod n), #X = k → (#(restrictedSumset X) : ℝ) ≤ (k : ℝ) ^ (41 / 40 : ℝ) →
        ∃ d ≤ ⌊8 * (k : ℝ) ^ (1 / 40 : ℝ)⌋₊, ∃ F ⊆ X, F ∈ fingerprints (ZMod n) d
          ⌊changBound k⌋₊ ⌊20 * (k : ℝ) ^ (11 / 20 : ℝ)⌋₊ ((1 - ε / 8) * k / 2) := by
  intro n _ hn X hX hXr
  set r := (k : ℝ) ^ (1 / 40 : ℝ)
  have hk40 : (k : ℝ) = r ^ 40 := by
    rw [← rpow_div_forty_eq_pow (Nat.cast_nonneg k)]
    norm_num
  obtain ⟨hr8, hrε⟩ := max_le_iff.1
    (le_of_pow_le_pow_left₀ (by norm_num) (by positivity) (hk40 ▸ hk))
  rw [show (41 / 40 : ℝ) = (41 : ℕ) / 40 by norm_num,
    rpow_div_forty_eq_pow (Nat.cast_nonneg k)] at hXr
  obtain ⟨X', hX'X, hlo, hrob, hX'X', hd⟩ :=
    exists_subset_hasRobustFreimanDim_freimanDim_le hr8 (by rw [hX, hk40]) hXr
  have hhi : (#X' : ℝ) ≤ k := by rw [← hX]; exact_mod_cast card_le_card hX'X
  have h4r : 4 / r ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  obtain ⟨P, hP, hX'P⟩ := exists_mem_properGAPPointSets_subset hr8 hk40 hn
    (by rw [hk40]; nlinarith [pow_pos (by linarith : 0 < r) 40]) hhi hX'X'
  obtain ⟨F, hFX', hF, hFr⟩ :=
    exists_subset_card_le_and_le_card_restrictedSumset hε hr8 hrε hlo (hk40 ▸ hhi) hd hrob
  refine ⟨freimanDim X', Nat.le_floor (by linarith), F, hFX'.trans hX'X, mem_fingerprints.2
    ⟨⟨P, hP, hFX'.trans hX'P⟩, Nat.le_floor ?_, by rwa [hk40]⟩⟩
  rwa [show (11 / 20 : ℝ) = (22 : ℕ) / 40 by norm_num,
    rpow_div_forty_eq_pow (Nat.cast_nonneg k)]

end IndepNumSparserRandomCayleyGraphs
