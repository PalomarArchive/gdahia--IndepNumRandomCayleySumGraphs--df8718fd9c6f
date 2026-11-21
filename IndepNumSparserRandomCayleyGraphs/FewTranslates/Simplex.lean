/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import SumOfSetsInSeveralDimensions.AffineDim
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.AffineSpace.Matrix
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Few translates from a simplex of maximum volume

Let `B : Finset (Fin r → ℝ)` have affine dimension `r`, and fix an affine basis `b₀` of `Fin r → ℝ`
with values in `B`. Choose `s : Fin (r + 1) → Fin r → ℝ` with values in `B` so that
`|(b₀.toMatrix s).det|`, which is proportional to the volume of the simplex with vertices `s j`, is
maximum, and let `S = univ.image s`. Then `(r + 2) * #B ≤ 2 * #(B + S)`.

The family `s` is an affine basis `b`, and the proof uses its barycentric coordinates `b.coord j`.
Replacing the vertices `b j` with `y - b j ∈ B` for all `j ∈ J` multiplies `|(b₀.toMatrix b).det|`
by `|1 - ∑ j ∈ J, (b.coord j y + b.coord j 0)|`, so this sum is at most `2` by maximality. Each sum
`x + b j` with `x ∈ B` then receives the weight
`b.coord j (x + b j) + b.coord j 0 = b.coord j x + 1`, the total weight at each point of `B + S` is
at most `2`, and the total weight is `(r + 2) * #B`.

## Main statements

* `exists_subset_card_le_and_add_two_mul_card_le_two_mul_card_add`: the bound for a set of full
  affine dimension.
-/

public section

open Finset Matrix
open scoped Pointwise

namespace AffineMap

variable {k V W : Type*} [Ring k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- An affine map between vector spaces satisfies `f (x + y) = f x + f y - f 0`. -/
private lemma apply_add (f : V →ᵃ[k] W) (x y : V) : f (x + y) = f x + f y - f 0 := by
  rw [f.decomp]
  simp only [Pi.add_apply, map_add, map_zero]
  abel

/-- An affine map between vector spaces satisfies `f (x - y) = f x - f y + f 0`. -/
private lemma apply_sub (f : V →ᵃ[k] W) (x y : V) : f (x - y) = f x - f y + f 0 := by
  rw [f.decomp]
  simp only [Pi.add_apply, map_sub, map_zero]
  abel

end AffineMap

namespace AffineBasis

/-- Changing the background basis: the barycentric coordinates of `t` with respect to `b₀` are those
with respect to `b`, multiplied by the coordinates of `b` with respect to `b₀`. -/
private lemma toMatrix_mul_toMatrix_eq {ι ι' k V P : Type*} [Fintype ι] [Ring k] [AddCommGroup V]
    [Module k V] [AddTorsor V P] (b b₀ : AffineBasis ι k P) (t : ι' → P) :
    b.toMatrix t * b₀.toMatrix b = b₀.toMatrix t := by
  ext i j
  rw [toMatrix_apply, ← coords_apply, ← b₀.toMatrix_vecMul_coords b (t i)]
  rfl

/-- The barycentric coordinates of the vertices `fun j ↦ if j ∈ J then y - b j else b j` with
respect to `b`, written as a rank one update of a diagonal matrix. -/
private lemma toMatrix_ite {ι k V : Type*} [Fintype ι] [DecidableEq ι] [CommRing k] [AddCommGroup V]
    [Module k V] (b : AffineBasis ι k V) (J : Finset ι) (y : V) :
    b.toMatrix (fun j ↦ if j ∈ J then y - b j else b j) =
      diagonal (fun j ↦ if j ∈ J then -1 else 1) *
        (1 + replicateCol Unit (fun j ↦ if j ∈ J then (-1 : k) else 0) *
          replicateRow Unit fun k ↦ b.coord k y + b.coord k 0) := by
  ext i k
  rw [toMatrix_apply, diagonal_mul]
  by_cases hi : i ∈ J
  · simp only [hi, ↓reduceIte, AffineMap.apply_sub, coord_apply, Matrix.add_apply, Matrix.one_apply,
      Matrix.mul_apply, univ_unique, PUnit.default_eq_unit, replicateCol_apply, replicateRow_apply,
      sum_const, card_singleton, one_smul, eq_comm]
    ring
  · simp [hi, coord_apply, Matrix.one_apply, Matrix.mul_apply, eq_comm]

end AffineBasis

namespace IndepNumSparserRandomCayleyGraphs

/-- Double counting the sums `b + s i` with `b ∈ B`: summing over `i` and then over `b ∈ B` is
summing over the points `y ∈ B + univ.image s` and then over the `i` with `y - s i ∈ B`. -/
private lemma sum_sum_add_eq_sum_sum_sub_mem {ι G M : Type*} [Fintype ι] [DecidableEq G]
    [AddCommGroup G] [AddCommMonoid M] (B : Finset G) (s : ι → G) (f : ι → G → M) :
    ∑ i, ∑ b ∈ B, f i (b + s i) = ∑ y ∈ B + univ.image s, ∑ i with y - s i ∈ B, f i y := by
  simp_rw [sum_filter]
  rw [sum_comm (s := B + univ.image s)]
  congr 1 with i
  rw [← sum_filter]
  apply sum_nbij' (· + s i) (· - s i) <;> intro b hb
  · simpa [hb] using add_mem_add hb (mem_image_of_mem s (mem_univ i))
  all_goals simp_all

variable {r : ℕ}

/-- A finite set of full affine dimension spans the whole space. -/
private lemma affineSpan_eq_top_of_affineDim_eq {B : Finset (Fin r → ℝ)} (hne : B.Nonempty)
    (hB : B.affineDim = r) : affineSpan ℝ (B : Set (Fin r → ℝ)) = ⊤ := by
  rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty _ _ _
    (coe_nonempty.2 hne)]
  apply Submodule.eq_top_of_finrank_eq
  simp [← affineDim_eq_finrank_vectorSpan, hB]

/-- A set of full affine dimension contains the points of an affine basis indexed by `Fin (r + 1)`.
-/
private lemma exists_affineBasis_mem_piFinset {B : Finset (Fin r → ℝ)} (hne : B.Nonempty)
    (hB : B.affineDim = r) :
    ∃ b : AffineBasis (Fin (r + 1)) ℝ (Fin r → ℝ), ⇑b ∈ Fintype.piFinset fun _ ↦ B := by
  obtain ⟨s, hsB, b, hb⟩ :=
    AffineBasis.exists_affine_subbasis (affineSpan_eq_top_of_affineDim_eq hne hB)
  have : Fintype s := (B.finite_toSet.subset hsB).fintype
  refine ⟨b.reindex (Fintype.equivFinOfCardEq (by simp [b.card_eq_finrank_add_one])), ?_⟩
  rw [Fintype.mem_piFinset]
  intro j
  rw [AffineBasis.reindex_apply, hb]
  exact hsB (Subtype.prop _)

/-- Replacing the vertices `b j` with `y - b j` for `j ∈ J` multiplies the absolute value of the
determinant by `|1 - ∑ j ∈ J, (b.coord j y + b.coord j 0)|`. -/
private lemma abs_det_toMatrix_ite (b₀ b : AffineBasis (Fin (r + 1)) ℝ (Fin r → ℝ))
    (J : Finset (Fin (r + 1))) (y : Fin r → ℝ) :
    |(b₀.toMatrix fun j ↦ if j ∈ J then y - b j else b j).det| =
      |(b₀.toMatrix b).det| * |1 - ∑ j ∈ J, (b.coord j y + b.coord j 0)| := by
  rw [← b.toMatrix_mul_toMatrix_eq b₀ fun j ↦ if j ∈ J then y - b j else b j, det_mul,
    b.toMatrix_ite, det_mul, det_diagonal, det_one_add_replicateCol_mul_replicateRow, abs_mul,
    abs_mul, abs_prod]
  simp [dotProduct, sub_eq_add_neg, apply_ite, sum_add_distrib, add_comm, mul_comm]

/-- For a simplex of maximum volume, if `y - b j ∈ B` for all `j ∈ J`, then the weights
`b.coord j y + b.coord j 0` with `j ∈ J` sum to at most `2`. -/
private lemma sum_coord_add_coord_zero_le_two {B : Finset (Fin r → ℝ)}
    {b₀ b : AffineBasis (Fin (r + 1)) ℝ (Fin r → ℝ)} (hb : ⇑b ∈ Fintype.piFinset fun _ ↦ B)
    (hmax : ∀ s ∈ Fintype.piFinset fun _ ↦ B, |(b₀.toMatrix s).det| ≤ |(b₀.toMatrix b).det|)
    {J : Finset (Fin (r + 1))} {y : Fin r → ℝ} (hJ : ∀ j ∈ J, y - b j ∈ B) :
    ∑ j ∈ J, (b.coord j y + b.coord j 0) ≤ 2 := by
  have h := hmax (fun j ↦ if j ∈ J then y - b j else b j) (by grind)
  rw [abs_det_toMatrix_ite, mul_le_iff_le_one_right (abs_pos.2
    ((isUnit_iff_isUnit_det _).1 (b₀.isUnit_toMatrix b)).ne_zero), abs_le] at h
  grind

/-- The weights `b.coord j (x + b j) + b.coord j 0` of the sums `x + b j` with `x ∈ B` add up to
`(r + 2) * #B`. -/
private lemma sum_sum_coord_add_add_coord_zero (b : AffineBasis (Fin (r + 1)) ℝ (Fin r → ℝ))
    (B : Finset (Fin r → ℝ)) :
    ∑ j, ∑ x ∈ B, (b.coord j (x + b j) + b.coord j 0) = (r + 2) * #B := by
  simp_rw [AffineMap.apply_add, AffineBasis.coord_apply_eq]
  rw [sum_comm]
  simp only [sub_add_cancel, sum_add_distrib, AffineBasis.sum_coord_apply_eq_one, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_comm, one_mul]
  ring

/-- Double counting for a simplex of maximum volume: the weights of the sums `x + b j` add up to
`(r + 2) * #B`, and at most `2` at each point of `B + univ.image b`. -/
private lemma add_two_mul_card_le_two_mul_card_add_image {B : Finset (Fin r → ℝ)}
    {b₀ b : AffineBasis (Fin (r + 1)) ℝ (Fin r → ℝ)} (hb : ⇑b ∈ Fintype.piFinset fun _ ↦ B)
    (hmax : ∀ s ∈ Fintype.piFinset fun _ ↦ B, |(b₀.toMatrix s).det| ≤ |(b₀.toMatrix b).det|) :
    (r + 2) * #B ≤ 2 * #(B + univ.image b) := by
  rw [← Nat.cast_le (α := ℝ)]
  push_cast
  rw [← sum_sum_coord_add_add_coord_zero b B,
    sum_sum_add_eq_sum_sum_sub_mem B b fun j y ↦ b.coord j y + b.coord j 0]
  grw [sum_le_card_nsmul _ _ 2 fun y _ ↦ sum_coord_add_coord_zero_le_two hb hmax (by simp)]
  simp [mul_comm]

/-- If `B : Finset (Fin r → ℝ)` has affine dimension `r`, then some `S ⊆ B` with at most `r + 1`
elements satisfies `(r + 2) * #B ≤ 2 * #(B + S)`. -/
lemma exists_subset_card_le_and_add_two_mul_card_le_two_mul_card_add {B : Finset (Fin r → ℝ)}
    (hB : B.affineDim = r) : ∃ S ⊆ B, #S ≤ r + 1 ∧ (r + 2) * #B ≤ 2 * #(B + S) := by
  obtain rfl | hne := B.eq_empty_or_nonempty
  · exact ⟨∅, empty_subset _, by simp, by simp⟩
  obtain ⟨b₀, hb₀⟩ := exists_affineBasis_mem_piFinset hne hB
  obtain ⟨s, hs, hmax⟩ := (Fintype.piFinset fun _ ↦ B).exists_max_image
    (fun s ↦ |(b₀.toMatrix s).det|) ⟨b₀, hb₀⟩
  have hdet : IsUnit (b₀.toMatrix s) := by
    rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, ← abs_pos]
    grw [← hmax b₀ hb₀]
    simp
  obtain ⟨hind, htot⟩ := (b₀.isUnit_toMatrix_iff s).1 hdet
  exact ⟨univ.image s, image_subset_iff.2 fun j _ ↦ Fintype.mem_piFinset.1 hs j,
    card_image_le.trans (by simp),
    add_two_mul_card_le_two_mul_card_add_image (b := ⟨s, hind, htot⟩) hs hmax⟩

end IndepNumSparserRandomCayleyGraphs
