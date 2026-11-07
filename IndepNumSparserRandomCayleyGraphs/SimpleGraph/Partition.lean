/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith  -- shake: keep

/-!
# Partitioning a graph into balls

Lemma B.4, after Lemma 5.4 of Green and Morris: every finite graph `G` has a set `Z` of at most
`(Fintype.card V / (R + 1)) ^ 2` vertices and a map `c` to centers at distance at most `3 * R`
such that adjacent vertices outside `Z` have the same center.

Take a maximal set `Q` of vertices at pairwise distance more than `2 * R`, so every vertex is
within distance `2 * R` of `Q`. For each `q ∈ Q` pick a radius `r q ∈ [2 * R, 3 * R]` whose sphere
around `q` has at most `Fintype.card V / (R + 1)` points, and send each vertex to the first
`q ∈ Q` whose ball of radius `r q` contains it. Let `Z` consist of the vertices on the sphere
around their center. Adjacent vertices outside `Z` have the same center. The balls of radius `R`
around `Q` are disjoint, so at most `Fintype.card V / (R + 1)` points of `Q` have a nonempty
sphere of radius at least `R`.

This differs from the statement of Lemma B.4 in the paper, which bounds the diameter of the
parts. The appendix only uses that each part lies within bounded distance of a common point.

## Main definitions

* `sphere G q r`: the vertices at distance `r` from `q`.
* `IsSeparated G Q s`: distinct points of `Q` are at distance more than `s`.
* `center G Q r v`: the first `q ∈ Q` with `G.edist q v ≤ r q`.

## Main statements

* `exists_card_mul_sq_le_and_center_eq_of_adj`: Lemma B.4.
-/

@[expose] public section

open Finset

namespace IndepNumSparserRandomCayleyGraphs

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- The vertices at distance exactly `r` from `q`. -/
noncomputable def sphere (q : V) (r : ℕ) : Finset V :=
  {v | G.edist q v = r}

/-- Distinct points of `Q` are at distance more than `s`. -/
def IsSeparated (Q : Finset V) (s : ℕ) : Prop :=
  ∀ q ∈ Q, ∀ q' ∈ Q, q ≠ q' → s < G.edist q q'

/-- The first point `q` of `Q`, in the order of `Fintype.equivFin V`, with `edist q v ≤ r q`, or
`v` itself if there is none. -/
noncomputable def center (Q : Finset V) (r : V → ℕ) (v : V) : V :=
  if h : ({q ∈ Q | G.edist q v ≤ r q} : Finset V).Nonempty then
    (exists_min_image _ (Fintype.equivFin V) h).choose
  else v

variable {G}

lemma mem_sphere {q v : V} {r : ℕ} : v ∈ sphere G q r ↔ G.edist q v = r := by
  simp [sphere]

/-- A shortest walk from `q` to a point at distance `r` meets every sphere of smaller radius. -/
lemma sphere_nonempty_of_le {q : V} {r j : ℕ} (h : (sphere G q r).Nonempty) (hj : j ≤ r) :
    (sphere G q j).Nonempty := by
  obtain ⟨v, hv⟩ := h
  obtain ⟨p, hp⟩ := G.exists_walk_of_edist_eq_coe (mem_sphere.1 hv)
  refine ⟨p.getVert j, mem_sphere.2 (le_antisymm ?_ ?_)⟩
  · refine (G.edist_le (p.take j)).trans ?_
    simp [SimpleGraph.Walk.take_length, hp, hj]
  · have h₁ := G.edist_le (p.drop j)
    have h₂ : G.edist q v ≤ G.edist q (p.getVert j) + G.edist (p.getVert j) v :=
      G.edist_triangle
    rw [SimpleGraph.Walk.drop_length, hp] at h₁
    rw [mem_sphere.1 hv] at h₂
    by_contra hlt
    push Not at hlt
    have h₃ := ENat.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top (ENat.natCast_ne_top _) h₁) hlt h₁
    rw [← Nat.cast_add, Nat.add_sub_cancel' hj] at h₃
    exact (h₂.trans_lt h₃).false

lemma disjoint_sphere {q : V} {r s : ℕ} (h : r ≠ s) : Disjoint (sphere G q r) (sphere G q s) := by
  rw [disjoint_left]
  intro v hr hs
  rw [mem_sphere] at hr hs
  exact h (by exact_mod_cast hr.symm.trans hs)

/-- Some radius in `[2 * R, 3 * R]` has a sphere of at most `Fintype.card V / (R + 1)` points. -/
lemma exists_card_sphere_le (q : V) (R : ℕ) :
    ∃ r ∈ Icc (2 * R) (3 * R), (R + 1) * #(sphere G q r) ≤ Fintype.card V := by
  classical
  obtain ⟨r, hr, hmin⟩ := exists_min_image (Icc (2 * R) (3 * R)) (fun r ↦ #(sphere G q r))
    ⟨2 * R, by simp; grind⟩
  refine ⟨r, hr, ?_⟩
  have h := card_nsmul_le_sum _ _ _ hmin
  rw [← card_biUnion fun r _ s _ h ↦ disjoint_sphere h, Nat.card_Icc, smul_eq_mul] at h
  exact (h.trans_eq' (by grind)).trans (card_le_univ _)

omit [Fintype V] in
variable (G) in
/-- A maximal `s`-separated set is within distance `s` of every vertex. -/
lemma exists_isSeparated_forall_exists_edist_le [Finite V] (s : ℕ) :
    ∃ Q : Finset V, IsSeparated G Q s ∧ ∀ v, ∃ q ∈ Q, G.edist q v ≤ s := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨Q, hQ, hmax⟩ := exists_max_image ({Q | IsSeparated G Q s} : Finset (Finset V)) card
    ⟨∅, mem_filter.2 ⟨mem_univ _, fun q hq ↦ absurd hq (notMem_empty q)⟩⟩
  rw [mem_filter] at hQ
  refine ⟨Q, hQ.2, ?_⟩
  intro v
  by_contra! h
  have hv : v ∉ Q := fun hv ↦ by simpa using h v hv
  have := hmax (insert v Q) (mem_filter.2 ⟨mem_univ _, ?_⟩)
  · rw [card_insert_of_notMem hv] at this
    grind
  intro q hq q' hq' hne
  rw [mem_insert] at hq hq'
  rcases hq with rfl | hq <;> rcases hq' with rfl | hq'
  · exact absurd rfl hne
  · rw [SimpleGraph.edist_comm]
    exact h q' hq'
  · exact h q hq
  · exact hQ.2 q hq q' hq' hne

variable {Q : Finset V} {r : V → ℕ}

lemma center_mem_and_le {v : V} (h : ∃ q ∈ Q, G.edist q v ≤ r q) :
    center G Q r v ∈ Q ∧ G.edist (center G Q r v) v ≤ r (center G Q r v) ∧
      ∀ q ∈ Q, G.edist q v ≤ r q → Fintype.equivFin V (center G Q r v) ≤ Fintype.equivFin V q := by
  have hne : ({q ∈ Q | G.edist q v ≤ r q} : Finset V).Nonempty := by
    obtain ⟨q, hq, hqv⟩ := h
    exact ⟨q, mem_filter.2 ⟨hq, hqv⟩⟩
  have hc := (exists_min_image _ (Fintype.equivFin V) hne).choose_spec
  rw [center, dite_eq_left hne]
  rw [mem_filter] at hc
  exact ⟨hc.1.1, hc.1.2, fun q hq hqv ↦ hc.2 q (mem_filter.2 ⟨hq, hqv⟩)⟩

/-- Adjacent vertices strictly inside the balls of their centers have the same center. -/
lemma center_eq_of_adj {v w : V} (hv : ∃ q ∈ Q, G.edist q v ≤ r q)
    (hw : ∃ q ∈ Q, G.edist q w ≤ r q) (hv' : G.edist (center G Q r v) v < r (center G Q r v))
    (hw' : G.edist (center G Q r w) w < r (center G Q r w)) (hvw : G.Adj v w) :
    center G Q r v = center G Q r w := by
  obtain ⟨hcv, -, hminv⟩ := center_mem_and_le hv
  obtain ⟨hcw, -, hminw⟩ := center_mem_and_le hw
  have h₁ : G.edist (center G Q r v) w ≤ r (center G Q r v) := by
    refine (G.edist_triangle (v := v)).trans ?_
    rw [SimpleGraph.edist_eq_one_iff_adj.2 hvw]
    exact Order.add_one_le_of_lt hv'
  have h₂ : G.edist (center G Q r w) v ≤ r (center G Q r w) := by
    refine (G.edist_triangle (v := w)).trans ?_
    rw [SimpleGraph.edist_eq_one_iff_adj.2 hvw.symm]
    exact Order.add_one_le_of_lt hw'
  exact (Fintype.equivFin V).injective (le_antisymm (hminv _ hcw h₂) (hminw _ hcv h₁))

/-- The balls of radius `R` around the points of a `2 * R`-separated set are disjoint, so at most
`Fintype.card V / (R + 1)` of these points have a nonempty sphere of radius at least `R`. -/
lemma card_filter_sphere_nonempty_mul_le {R : ℕ} (hQ : IsSeparated G Q (2 * R))
    (hr : ∀ q, R ≤ r q) :
    #{q ∈ Q | (sphere G q (r q)).Nonempty} * (R + 1) ≤ Fintype.card V := by
  rw [← card_range (R + 1), ← card_product]
  refine card_le_card_of_injOn
    (fun x ↦ if h : (sphere G x.1 x.2).Nonempty then h.choose else x.1)
    (fun _ _ ↦ mem_coe.2 (mem_univ _)) ?_
  rintro ⟨q, j⟩ hx ⟨q', j'⟩ hx' heq
  simp only [coe_product, Set.mem_prod, coe_filter, Set.mem_ofPred_eq, coe_range,
    Set.mem_Iio] at hx hx'
  have hj := sphere_nonempty_of_le hx.1.2 ((Nat.lt_succ_iff.1 hx.2).trans (hr q))
  have hj' := sphere_nonempty_of_le hx'.1.2 ((Nat.lt_succ_iff.1 hx'.2).trans (hr q'))
  simp only [dite_eq_left hj, dite_eq_left hj'] at heq
  have hu := mem_sphere.1 hj.choose_spec
  have hu' := mem_sphere.1 hj'.choose_spec
  rw [heq] at hu
  obtain rfl : q = q' := by
    by_contra hne
    have := (hQ q hx.1.1 q' hx'.1.1 hne).trans_le (G.edist_triangle (v := hj'.choose))
    rw [hu, SimpleGraph.edist_comm, hu'] at this
    exact absurd this (not_lt.2 (by exact_mod_cast (by grind : j + j' ≤ 2 * R)))
  rw [hu'] at hu
  exact Prod.ext rfl (by exact_mod_cast hu.symm)

variable (G) in
/-- **Lemma B.4**, after Green and Morris. Every finite graph has a set `Z` of at most
`(Fintype.card V / (R + 1)) ^ 2` vertices and a map `c` to centers at distance at most `3 * R`
such that adjacent vertices outside `Z` have the same center. -/
theorem exists_card_mul_sq_le_and_center_eq_of_adj (R : ℕ) :
    ∃ (Z : Finset V) (c : V → V), #Z * (R + 1) ^ 2 ≤ Fintype.card V ^ 2 ∧
      (∀ v, G.edist (c v) v ≤ 3 * R) ∧ ∀ v w, v ∉ Z → w ∉ Z → G.Adj v w → c v = c w := by
  classical
  obtain ⟨Q, hQ, hcov⟩ := exists_isSeparated_forall_exists_edist_le G (2 * R)
  choose r hr hrV using fun q ↦ exists_card_sphere_le (G := G) q R
  have hcov' : ∀ v, ∃ q ∈ Q, G.edist q v ≤ r q := by
    intro v
    obtain ⟨q, hq, hqv⟩ := hcov v
    exact ⟨q, hq, hqv.trans (by exact_mod_cast (mem_Icc.1 (hr q)).1)⟩
  have hle (v : V) := (center_mem_and_le (G := G) (hcov' v)).2.1
  refine ⟨({v | G.edist (center G Q r v) v = r (center G Q r v)} : Finset V), center G Q r, ?_,
    ?_, ?_⟩
  · have hZ : #({v | G.edist (center G Q r v) v = r (center G Q r v)} : Finset V) * (R + 1) ≤
        #{q ∈ Q | (sphere G q (r q)).Nonempty} * Fintype.card V := by
      refine (Nat.mul_le_mul_right _ (card_le_card (t := ({q ∈ Q | (sphere G q (r q)).Nonempty} :
        Finset V).biUnion fun q ↦ sphere G q (r q)) ?_)).trans ?_
      · intro v hv
        rw [mem_filter] at hv
        rw [mem_biUnion]
        exact ⟨center G Q r v, mem_filter.2 ⟨(center_mem_and_le (hcov' v)).1, v,
          mem_sphere.2 hv.2⟩, mem_sphere.2 hv.2⟩
      · refine (Nat.mul_le_mul_right _ card_biUnion_le).trans ?_
        rw [sum_mul, ← smul_eq_mul]
        apply sum_le_card_nsmul
        intro q _
        rw [mul_comm]
        exact hrV q
    have hQ' := card_filter_sphere_nonempty_mul_le hQ
      fun q ↦ (by grind [mem_Icc.1 (hr q)] : R ≤ r q)
    nlinarith [Nat.mul_le_mul_right (R + 1) hZ, Nat.mul_le_mul_right (Fintype.card V) hQ']
  · intro v
    exact (hle v).trans (by exact_mod_cast (mem_Icc.1 (hr _)).2)
  · intro v w hv hw hvw
    rw [mem_filter, not_and] at hv hw
    exact center_eq_of_adj (hcov' v) (hcov' w) (lt_of_le_of_ne (hle v) (hv (mem_univ _)))
      (lt_of_le_of_ne (hle w) (hw (mem_univ _))) hvw

end IndepNumSparserRandomCayleyGraphs
