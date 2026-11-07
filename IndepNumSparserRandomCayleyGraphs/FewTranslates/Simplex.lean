/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import SumOfSetsInSeveralDimensions.AffineDim
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Few translates from a simplex of maximum volume

Let `B ⊆ ℝ^r` be a finite set of affine dimension `r`. Choose `s₀, …, s_r ∈ B` so that the
simplex they span has maximum volume, and let `S = {s₀, …, s_r}`. Then
`(r + 2) * #B ≤ 2 * #(B + S)`.

The volume of the simplex is proportional to `|det (simplexMatrix s)|`, where column `j` of
`simplexMatrix s` is the point `s j` with a coordinate `1` prepended. The proof uses the
barycentric coordinates `λ = baryCoord s` of `ℝ^r` with respect to `s`. Replacing the vertices
`s j` with `y - s j ∈ B` for all `j` in a set `J` multiplies the determinant by
`± (1 - ∑ j ∈ J, (λ_j(y) + λ_j(0)))`, so this sum is at most `2` by maximality. Each sum
`b + s j` with `b ∈ B` then receives the weight `λ_j(b + s j) + λ_j(0) = λ_j(b) + 1`, the total
weight at each point of `B + S` is at most `2`, and the total weight is `(r + 2) * #B`.

## Main definitions

* `liftOne x`: the point `x ∈ ℝ^r` with a coordinate `1` prepended.
* `simplexMatrix s`: the matrix whose column `j` is `liftOne (s j)`.
* `baryCoord s x`: the barycentric coordinates of `x` with respect to the vertices `s j`.

## Main statements

* `exists_subset_card_le_and_add_two_mul_card_le_two_mul_card_add`: the bound for a set of full
  affine dimension.
-/

@[expose] public section

open Finset Matrix
open scoped Pointwise

namespace IndepNumSparserRandomCayleyGraphs

variable {r : ℕ}

/-- The point `x ∈ ℝ^r` with a coordinate `1` prepended. -/
noncomputable def liftOne (x : Fin r → ℝ) : Fin (r + 1) → ℝ :=
  Fin.cons 1 x

/-- The matrix whose column `j` is `liftOne (s j)`. Its determinant is `r!` times the signed
volume of the simplex with vertices `s j`. -/
noncomputable def simplexMatrix (s : Fin (r + 1) → Fin r → ℝ) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
  Matrix.of fun i j ↦ liftOne (s j) i

/-- The barycentric coordinates of `x` with respect to the vertices `s j`, when these are
affinely independent. -/
noncomputable def baryCoord (s : Fin (r + 1) → Fin r → ℝ) (x : Fin r → ℝ) : Fin (r + 1) → ℝ :=
  (simplexMatrix s)⁻¹ *ᵥ liftOne x

lemma liftOne_add (x y : Fin r → ℝ) : liftOne (x + y) = liftOne x + liftOne y - liftOne 0 := by
  ext i
  refine Fin.cases ?_ (fun k ↦ ?_) i <;> simp [liftOne]

lemma liftOne_sub (x y : Fin r → ℝ) : liftOne (x - y) = liftOne x - liftOne y + liftOne 0 := by
  ext i
  refine Fin.cases ?_ (fun k ↦ ?_) i <;> simp [liftOne]

lemma baryCoord_add (s : Fin (r + 1) → Fin r → ℝ) (x y : Fin r → ℝ) :
    baryCoord s (x + y) = baryCoord s x + baryCoord s y - baryCoord s 0 := by
  simp [baryCoord, liftOne_add, mulVec_add, mulVec_sub]

lemma baryCoord_sub (s : Fin (r + 1) → Fin r → ℝ) (x y : Fin r → ℝ) :
    baryCoord s (x - y) = baryCoord s x - baryCoord s y + baryCoord s 0 := by
  simp [baryCoord, liftOne_sub, mulVec_add, mulVec_sub]

lemma col_simplexMatrix (s : Fin (r + 1) → Fin r → ℝ) (j : Fin (r + 1)) :
    (simplexMatrix s).col j = liftOne (s j) :=
  rfl

lemma simplexMatrix_mulVec_baryCoord {s : Fin (r + 1) → Fin r → ℝ}
    (hs : (simplexMatrix s).det ≠ 0) (x : Fin r → ℝ) :
    simplexMatrix s *ᵥ baryCoord s x = liftOne x := by
  rw [baryCoord, mulVec_mulVec, mul_nonsing_inv _ hs.isUnit, one_mulVec]

/-- The barycentric coordinates of a point sum to `1`. -/
lemma sum_baryCoord {s : Fin (r + 1) → Fin r → ℝ} (hs : (simplexMatrix s).det ≠ 0)
    (x : Fin r → ℝ) : ∑ j, baryCoord s x j = 1 := by
  simpa [mulVec, dotProduct, simplexMatrix, liftOne] using
    congrFun (simplexMatrix_mulVec_baryCoord hs x) 0

/-- The barycentric coordinates of the vertex `s j` are those of the `j`-th unit vector. -/
lemma baryCoord_self {s : Fin (r + 1) → Fin r → ℝ} (hs : (simplexMatrix s).det ≠ 0)
    (j : Fin (r + 1)) : baryCoord s (s j) = Pi.single j 1 := by
  rw [baryCoord, ← col_simplexMatrix, ← mulVec_single_one, mulVec_mulVec,
    nonsing_inv_mul _ hs.isUnit, one_mulVec]

/-- A set of full affine dimension contains the vertices of a nondegenerate simplex. -/
lemma exists_mem_piFinset_det_simplexMatrix_ne_zero {B : Finset (Fin r → ℝ)} (hne : B.Nonempty)
    (hB : B.affineDim = r) : ∃ s ∈ Fintype.piFinset fun _ ↦ B, (simplexMatrix s).det ≠ 0 := by
  obtain ⟨t, htB, hspan, hind⟩ := exists_affineIndependent ℝ (Fin r → ℝ) (B : Set (Fin r → ℝ))
  have htop : affineSpan ℝ (B : Set (Fin r → ℝ)) = ⊤ := by
    rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty _ _ _
      (coe_nonempty.2 hne)]
    apply Submodule.eq_top_of_finrank_eq
    simp [← affineDim_eq_finrank_vectorSpan, hB]
  have : Fintype t := ((B.finite_toSet).subset htB).fintype
  have hcard : Fintype.card t = r + 1 := by
    rw [hind.affineSpan_eq_top_iff_card_eq_finrank_add_one.1 (by rwa [Subtype.range_coe, hspan]),
      Module.finrank_fin_fun]
  set e := Fintype.equivFinOfCardEq hcard
  refine ⟨fun j ↦ e.symm j, Fintype.mem_piFinset.2 fun j ↦ htB (e.symm j).2, ?_⟩
  rw [← isUnit_iff_ne_zero, ← isUnit_iff_isUnit_det, ← linearIndependent_col_iff_isUnit,
    Fintype.linearIndependent_iff]
  intro g hg
  have h₀ : ∑ i, g i = 0 := by simpa [col_simplexMatrix, liftOne] using congrFun hg 0
  have h₁ : ∑ i, g i • (e.symm i : Fin r → ℝ) = 0 := funext fun k ↦ by
    simpa [col_simplexMatrix, liftOne] using congrFun hg k.succ
  exact fun i ↦ (hind.comp_embedding e.symm.toEmbedding).eq_zero_of_sum_eq_zero h₀ h₁ i
    (mem_univ i)

/-- The coordinates of the vertices `fun j ↦ if j ∈ J then y - s j else s j` with respect to
`s`, written as a rank one update of a diagonal matrix. -/
lemma inv_mul_simplexMatrix_ite {s : Fin (r + 1) → Fin r → ℝ} (hs : (simplexMatrix s).det ≠ 0)
    (J : Finset (Fin (r + 1))) (y : Fin r → ℝ) :
    (simplexMatrix s)⁻¹ * simplexMatrix (fun j ↦ if j ∈ J then y - s j else s j) =
      (1 + replicateCol Unit (baryCoord s y + baryCoord s 0) *
        replicateRow Unit (fun j ↦ if j ∈ J then (-1 : ℝ) else 0)) *
      diagonal fun j ↦ if j ∈ J then -1 else 1 := by
  ext i j
  have h : ((simplexMatrix s)⁻¹ * simplexMatrix (fun j ↦ if j ∈ J then y - s j else s j)) i j =
      baryCoord s (if j ∈ J then y - s j else s j) i := by
    simp [baryCoord, Matrix.mul_apply, mulVec, dotProduct, simplexMatrix]
  rw [h, mul_diagonal]
  split_ifs with hj
  · simp [baryCoord_sub, baryCoord_self hs, Pi.single_apply, one_apply, Matrix.mul_apply, hj]
    ring
  · simp [baryCoord_self hs, Pi.single_apply, one_apply, Matrix.mul_apply, hj]

/-- Replacing the vertices `s j` with `y - s j` for `j ∈ J` multiplies the determinant by
`± (1 - ∑ j ∈ J, (baryCoord s y j + baryCoord s 0 j))`. -/
lemma abs_det_simplexMatrix_ite {s : Fin (r + 1) → Fin r → ℝ} (hs : (simplexMatrix s).det ≠ 0)
    (J : Finset (Fin (r + 1))) (y : Fin r → ℝ) :
    |(simplexMatrix fun j ↦ if j ∈ J then y - s j else s j).det| =
      |(simplexMatrix s).det| * |1 - ∑ j ∈ J, (baryCoord s y j + baryCoord s 0 j)| := by
  rw [← mul_nonsing_inv_cancel_left (A := simplexMatrix s)
    (simplexMatrix fun j ↦ if j ∈ J then y - s j else s j) hs.isUnit, det_mul,
    inv_mul_simplexMatrix_ite hs, det_mul, det_one_add_replicateCol_mul_replicateRow,
    det_diagonal, abs_mul, abs_mul, abs_prod]
  simp [dotProduct, sub_eq_add_neg, apply_ite, sum_add_distrib, add_comm]

/-- For a simplex of maximum volume, if `y - s j ∈ B` for all `j ∈ J`, then the weights
`baryCoord s y j + baryCoord s 0 j` with `j ∈ J` sum to at most `2`. -/
lemma sum_baryCoord_add_baryCoord_zero_le_two {B : Finset (Fin r → ℝ)}
    {s : Fin (r + 1) → Fin r → ℝ} (hs : s ∈ Fintype.piFinset fun _ ↦ B)
    (hdet : (simplexMatrix s).det ≠ 0)
    (hmax : ∀ s' ∈ Fintype.piFinset fun _ ↦ B, |(simplexMatrix s').det| ≤ |(simplexMatrix s).det|)
    {J : Finset (Fin (r + 1))} {y : Fin r → ℝ} (hJ : ∀ j ∈ J, y - s j ∈ B) :
    ∑ j ∈ J, (baryCoord s y j + baryCoord s 0 j) ≤ 2 := by
  have h := hmax (fun j ↦ if j ∈ J then y - s j else s j) (Fintype.mem_piFinset.2 fun j ↦ by
    split_ifs with hj
    exacts [hJ j hj, Fintype.mem_piFinset.1 hs j])
  rw [abs_det_simplexMatrix_ite hdet, mul_le_iff_le_one_right (abs_pos.2 hdet)] at h
  linarith [(abs_le.1 h).1]

/-- Double counting for a simplex of maximum volume: the weights of the sums `b + s j` add up to
`(r + 2) * #B`, and at most `2` at each point of `B + S`. -/
lemma add_two_mul_card_le_two_mul_card_add_image {B : Finset (Fin r → ℝ)}
    {s : Fin (r + 1) → Fin r → ℝ} (hs : s ∈ Fintype.piFinset fun _ ↦ B)
    (hdet : (simplexMatrix s).det ≠ 0)
    (hmax : ∀ s' ∈ Fintype.piFinset fun _ ↦ B, |(simplexMatrix s').det| ≤ |(simplexMatrix s).det|) :
    (r + 2) * #B ≤ 2 * #(B + univ.image s) := by
  have hrec (j : Fin (r + 1)) : ∑ b ∈ B, (baryCoord s (b + s j) j + baryCoord s 0 j) =
      ∑ y ∈ B + univ.image s, if y - s j ∈ B then baryCoord s y j + baryCoord s 0 j else 0 := by
    rw [← sum_filter]
    refine sum_nbij' (· + s j) (· - s j) (fun b hb ↦ ?_) (fun y hy ↦ ?_) (fun b _ ↦ ?_)
      (fun y _ ↦ ?_) (fun b _ ↦ rfl)
    · simpa [hb] using add_mem_add hb (mem_image_of_mem s (mem_univ j))
    · simpa using (mem_filter.1 hy).2
    · simp
    · simp
  have hsum : ∑ j, ∑ b ∈ B, (baryCoord s (b + s j) j + baryCoord s 0 j) = (r + 2) * #B := by
    simp_rw [baryCoord_add, baryCoord_self hdet]
    rw [sum_comm]
    simp [sum_add_distrib, sum_baryCoord hdet, mul_comm]
    ring
  have : ((r + 2) * #B : ℝ) ≤ 2 * #(B + univ.image s) := by
    rw [← hsum, sum_congr rfl fun j _ ↦ hrec j, sum_comm]
    refine (sum_le_sum fun y _ ↦ ?_).trans (sum_const (2 : ℝ)).le |>.trans_eq (by simp [mul_comm])
    rw [← sum_filter]
    exact sum_baryCoord_add_baryCoord_zero_le_two hs hdet hmax fun j hj ↦ (mem_filter.1 hj).2
  exact_mod_cast this

/-- **Few translates from a simplex of maximum volume**. If `B ⊆ ℝ^r` is a finite set of affine
dimension `r`, then some `S ⊆ B` with at most `r + 1` elements satisfies
`(r + 2) * #B ≤ 2 * #(B + S)`. -/
theorem exists_subset_card_le_and_add_two_mul_card_le_two_mul_card_add {r : ℕ}
    {B : Finset (Fin r → ℝ)} (hB : B.affineDim = r) :
    ∃ S ⊆ B, #S ≤ r + 1 ∧ (r + 2) * #B ≤ 2 * #(B + S) := by
  obtain rfl | hne := B.eq_empty_or_nonempty
  · exact ⟨∅, empty_subset _, by simp, by simp⟩
  obtain ⟨s₀, hs₀, hdet₀⟩ := exists_mem_piFinset_det_simplexMatrix_ne_zero hne hB
  obtain ⟨s, hs, hmax⟩ := (Fintype.piFinset fun _ ↦ B).exists_max_image
    (fun s ↦ |(simplexMatrix s).det|) ⟨s₀, hs₀⟩
  have hdet : (simplexMatrix s).det ≠ 0 := by
    have := hmax s₀ hs₀
    grind [abs_pos]
  refine ⟨univ.image s, image_subset_iff.2 fun j _ ↦ Fintype.mem_piFinset.1 hs j,
    card_image_le.trans (by simp), add_two_mul_card_le_two_mul_card_add_image hs hdet hmax⟩

end IndepNumSparserRandomCayleyGraphs
