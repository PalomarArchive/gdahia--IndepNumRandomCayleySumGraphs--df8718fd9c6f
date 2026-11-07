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

Lemma B.4, after Lemma 5.4 of Green and Morris: every finite graph `G` has a set `Z` of vertices
with `#Z * (R + 1) ^ 2 ≤ Fintype.card V ^ 2` and a map `c` to centers at distance at most `3 * R`
such that adjacent vertices outside `Z` have the same center.

Take a maximal set `Q` of vertices at pairwise distance more than `2 * R`, so every vertex is within
distance `2 * R` of `Q`. For each `q ∈ Q` pick a radius `r q` with `2 * R ≤ r q ≤ 3 * R` whose
sphere around `q` has at most `Fintype.card V / (R + 1)` points, and send each vertex to the first
`q ∈ Q` whose ball of radius `r q` contains it. Let `Z` consist of the vertices on the sphere around
their center. Adjacent vertices outside `Z` have the same center. The balls of radius `R` around `Q`
are disjoint, so at most `Fintype.card V / (R + 1)` points of `Q` have a nonempty sphere of radius
at least `R`.

This differs from the statement of Lemma B.4 in the paper, which bounds the diameter of the parts.
The appendix only uses that each part lies within bounded distance of a common point.

## Main definitions

* `sphere G q r`: the vertices at distance `r` from `q`.
* `IsSeparated G Q s`: distinct points of `Q` are at distance more than `s`.
* `center G Q r v`: the first `q ∈ Q` with `G.edist q v ≤ r q`.

## Main statements

* `exists_card_mul_sq_le_and_edist_le_and_eq_of_adj`: Lemma B.4.
-/

public section

open Finset

namespace IndepNumSparserRandomCayleyGraphs

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- The vertices at distance exactly `r` from `q`. -/
noncomputable def sphere (q : V) (r : ℕ) : Finset V :=
  {v | G.edist q v = r}

/-- Distinct points of `Q` are at distance more than `s`. -/
def IsSeparated (Q : Finset V) (s : ℕ) : Prop :=
  (Q : Set V).Pairwise fun q q' ↦ s < G.edist q q'

/-- The first point `q` of `Q`, in the order of `Fintype.equivFin V`, with `G.edist q v ≤ r q`, or
`v` itself if there is none. -/
noncomputable def center (Q : Finset V) (r : V → ℕ) (v : V) : V :=
  if h : ({q ∈ Q | G.edist q v ≤ r q} : Finset V).Nonempty then
    (exists_min_image _ (Fintype.equivFin V) h).choose
  else v

variable {G}

/-- A vertex lies on `sphere G q r` if and only if it is at distance `r` from `q`. -/
private lemma mem_sphere {q v : V} {r : ℕ} : v ∈ sphere G q r ↔ G.edist q v = r := by
  simp [sphere]

/-- A shortest walk from `q` to a point at distance `r` meets every sphere of smaller radius. -/
private lemma sphere_nonempty_of_le {q : V} {r j : ℕ} (h : (sphere G q r).Nonempty) (hj : j ≤ r) :
    (sphere G q j).Nonempty := by
  obtain ⟨v, hv⟩ := h
  rw [mem_sphere] at hv
  obtain ⟨p, hp⟩ := G.exists_walk_of_edist_eq_coe hv
  refine ⟨p.getVert j, mem_sphere.2 ?_⟩
  rw [← (p.take j).reachable.coe_dist_eq_edist,
    ← G.length_eq_dist_of_subwalk (p₁ := p) ?_ (p.isSubwalk_take j)]
  · simp [SimpleGraph.Walk.take_length, hp, hj]
  · rw [← Nat.cast_inj (R := ℕ∞), p.reachable.coe_dist_eq_edist, hv, hp]

/-- Spheres of distinct radii around the same point are disjoint. -/
private lemma disjoint_sphere {q : V} {r s : ℕ} (h : r ≠ s) :
    Disjoint (sphere G q r) (sphere G q s) := by
  rw [disjoint_left]
  intro v hr hs
  rw [mem_sphere] at hr hs
  exact h (by exact_mod_cast hr.symm.trans hs)

/-- Some radius `r` with `2 * R ≤ r ≤ 3 * R` has a sphere of at most `Fintype.card V / (R + 1)`
points. -/
private lemma exists_card_sphere_le (q : V) (R : ℕ) :
    ∃ r, 2 * R ≤ r ∧ r ≤ 3 * R ∧ (R + 1) * #(sphere G q r) ≤ Fintype.card V := by
  classical
  obtain ⟨r, hr, hmin⟩ := exists_min_image (Icc (2 * R) (3 * R)) (fun r ↦ #(sphere G q r))
    ⟨2 * R, by grind⟩
  obtain ⟨hr₁, hr₂⟩ := mem_Icc.1 hr
  refine ⟨r, hr₁, hr₂, ?_⟩
  grw [← card_le_univ ((Icc (2 * R) (3 * R)).biUnion (sphere G q)),
    card_biUnion fun r _ s _ h ↦ disjoint_sphere h, ← card_nsmul_le_sum _ _ _ hmin]
  grind [Nat.card_Icc, smul_eq_mul]

omit [Fintype V] in
/-- Adding a point at distance more than `s` from every point of an `s`-separated set keeps it
`s`-separated. -/
lemma IsSeparated.insert [DecidableEq V] {Q : Finset V} {s : ℕ} {v : V} (hQ : IsSeparated G Q s)
    (hv : ∀ q ∈ Q, s < G.edist q v) : IsSeparated G (insert v Q) s := by
  rw [IsSeparated, coe_insert]
  refine Set.Pairwise.insert hQ ?_
  intro q hq _
  rw [SimpleGraph.edist_comm, and_self]
  exact hv q hq

omit [Fintype V] in
variable (G) in
/-- A maximal `s`-separated set is within distance `s` of every vertex. -/
private lemma exists_isSeparated_forall_exists_edist_le [Finite V] (s : ℕ) :
    ∃ Q : Finset V, IsSeparated G Q s ∧ ∀ v, ∃ q ∈ Q, G.edist q v ≤ s := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨Q, hQ, hmax⟩ := exists_max_image ({Q | IsSeparated G Q s} : Finset (Finset V)) card
    ⟨∅, mem_filter.2 ⟨mem_univ _, by simp [IsSeparated]⟩⟩
  simp only [mem_filter, mem_univ, true_and] at hQ
  refine ⟨Q, hQ, ?_⟩
  intro v
  by_contra! h
  have hv : v ∉ Q := fun hv ↦ by simpa using h v hv
  simpa [card_insert_of_notMem hv] using hmax _ (mem_filter.2 ⟨mem_univ _, hQ.insert h⟩)

/-- In a `2 * R`-separated set, spheres of radius at most `R` around distinct points are disjoint.
-/
private lemma IsSeparated.disjoint_sphere {Q : Finset V} {R j j' : ℕ} {q q' : V}
    (hQ : IsSeparated G Q (2 * R)) (hq : q ∈ Q) (hq' : q' ∈ Q) (hne : q ≠ q') (hj : j ≤ R)
    (hj' : j' ≤ R) : Disjoint (sphere G q j) (sphere G q' j') := by
  rw [disjoint_left]
  intro u hu hu'
  rw [mem_sphere] at hu hu'
  have h : ((2 * R : ℕ) : ℕ∞) < G.edist q q' := hQ hq hq' hne
  grw [G.edist_triangle (v := u), hu, SimpleGraph.edist_comm, hu'] at h
  norm_cast at h
  grind

omit [Fintype V] in
/-- A neighbor of a vertex at distance less than `n` from `q` is at distance at most `n` from `q`.
-/
private lemma edist_le_of_adj_of_edist_lt {q v w : V} {n : ℕ∞} (hvw : G.Adj v w)
    (h : G.edist q v < n) :
    G.edist q w ≤ n := by
  grw [G.edist_triangle (v := v), SimpleGraph.edist_eq_one_iff_adj.2 hvw]
  exact Order.add_one_le_of_lt h

variable {Q : Finset V} {r : V → ℕ} {v : V}

/-- If some `q ∈ Q` has `G.edist q v ≤ r q`, then `center G Q r v` is such a point, and it comes
first among them in the order of `Fintype.equivFin V`. -/
private lemma center_spec (h : ∃ q ∈ Q, G.edist q v ≤ r q) :
    center G Q r v ∈ {q ∈ Q | G.edist q v ≤ r q} ∧
      ∀ q ∈ {q ∈ Q | G.edist q v ≤ r q}, Fintype.equivFin V (center G Q r v) ≤
        Fintype.equivFin V q := by
  have hne : ({q ∈ Q | G.edist q v ≤ r q} : Finset V).Nonempty := by simpa [Finset.Nonempty]
  rw [center, dite_eq_left hne]
  exact (exists_min_image _ (Fintype.equivFin V) hne).choose_spec

/-- If some `q ∈ Q` has `G.edist q v ≤ r q`, then `center G Q r v ∈ Q`. -/
private lemma center_mem (h : ∃ q ∈ Q, G.edist q v ≤ r q) : center G Q r v ∈ Q := by
  grind [center_spec h]

/-- If some `q ∈ Q` has `G.edist q v ≤ r q`, then `v` lies in the ball of radius
`r (center G Q r v)` around `center G Q r v`. -/
private lemma edist_center_le (h : ∃ q ∈ Q, G.edist q v ≤ r q) :
    G.edist (center G Q r v) v ≤ r (center G Q r v) := by
  grind [center_spec h]

/-- `center G Q r v` comes before every `q ∈ Q` with `G.edist q v ≤ r q` in the order of
`Fintype.equivFin V`. -/
private lemma equivFin_center_le (h : ∃ q ∈ Q, G.edist q v ≤ r q) {q : V} (hq : q ∈ Q)
    (hqv : G.edist q v ≤ r q) : Fintype.equivFin V (center G Q r v) ≤ Fintype.equivFin V q := by
  grind [center_spec h]

/-- Adjacent vertices strictly inside the balls of their centers have the same center. -/
private lemma center_eq_of_adj {w : V} (hv : ∃ q ∈ Q, G.edist q v ≤ r q)
    (hw : ∃ q ∈ Q, G.edist q w ≤ r q) (hv' : G.edist (center G Q r v) v < r (center G Q r v))
    (hw' : G.edist (center G Q r w) w < r (center G Q r w)) (hvw : G.Adj v w) :
    center G Q r v = center G Q r w :=
  (Fintype.equivFin V).injective <| le_antisymm
    (equivFin_center_le hv (center_mem hw) (edist_le_of_adj_of_edist_lt hvw.symm hw'))
    (equivFin_center_le hw (center_mem hv) (edist_le_of_adj_of_edist_lt hvw hv'))

/-- The balls of radius `R` around the points of a `2 * R`-separated set are disjoint, so at most
`Fintype.card V / (R + 1)` of these points have a nonempty sphere of radius at least `R`. -/
private lemma card_filter_sphere_nonempty_mul_le {R : ℕ} (hQ : IsSeparated G Q (2 * R))
    (hr : ∀ q, R ≤ r q) :
    #{q ∈ Q | (sphere G q (r q)).Nonempty} * (R + 1) ≤ Fintype.card V := by
  classical
  rw [← card_range (R + 1), ← card_product]
  grw [card_le_card_biUnion (f := fun (q, j) ↦ sphere G q j), card_le_univ]
  · rintro ⟨q, j⟩ hx ⟨q', j'⟩ hx' hne
    simp only [coe_product, Set.mem_prod, coe_filter, Set.mem_ofPred_eq, coe_range,
      Set.mem_Iio] at hx hx'
    obtain ⟨⟨hq, -⟩, hj⟩ := hx
    obtain ⟨⟨hq', -⟩, hj'⟩ := hx'
    obtain rfl | hqq := eq_or_ne q q'
    · exact disjoint_sphere (by grind)
    · exact hQ.disjoint_sphere hq hq' hqq (by grind) (by grind)
  · rintro ⟨q, j⟩ hx
    simp only [mem_product, mem_filter, mem_range] at hx
    obtain ⟨⟨-, hqs⟩, hj⟩ := hx
    exact sphere_nonempty_of_le hqs (by grind [hr q])

/-- If every sphere `sphere G q (r q)` has at most `Fintype.card V / (R + 1)` points, the set `Z` of
vertices on the sphere around their center satisfies
`#Z * (R + 1) ≤ #{q ∈ Q | (sphere G q (r q)).Nonempty} * Fintype.card V`. -/
private lemma card_filter_edist_center_eq_mul_le {R : ℕ} (hcov : ∀ v, ∃ q ∈ Q, G.edist q v ≤ r q)
    (hrV : ∀ q, (R + 1) * #(sphere G q (r q)) ≤ Fintype.card V) :
    #({v | G.edist (center G Q r v) v = r (center G Q r v)} : Finset V) * (R + 1) ≤
      #{q ∈ Q | (sphere G q (r q)).Nonempty} * Fintype.card V := by
  classical
  grw [card_le_card (t := {q ∈ Q | (sphere G q (r q)).Nonempty}.biUnion fun q ↦ sphere G q (r q)),
    card_biUnion_le, sum_mul, sum_le_card_nsmul _ _ (Fintype.card V), smul_eq_mul]
  · intro q _
    grind [hrV q]
  · intro v hv
    simp only [mem_filter, mem_univ, true_and] at hv
    exact mem_biUnion.2 ⟨_, mem_filter.2 ⟨center_mem (hcov v), v, mem_sphere.2 hv⟩,
      mem_sphere.2 hv⟩

variable (G) in
/-- **Lemma B.4**, after Green and Morris. Every finite graph has a set `Z` of vertices with
`#Z * (R + 1) ^ 2 ≤ Fintype.card V ^ 2` and a map `c` to centers at distance at most `3 * R` such
that adjacent vertices outside `Z` have the same center. -/
lemma exists_card_mul_sq_le_and_edist_le_and_eq_of_adj (R : ℕ) :
    ∃ (Z : Finset V) (c : V → V), #Z * (R + 1) ^ 2 ≤ Fintype.card V ^ 2 ∧
      (∀ v, G.edist (c v) v ≤ 3 * R) ∧ ∀ v w, v ∉ Z → w ∉ Z → G.Adj v w → c v = c w := by
  classical
  obtain ⟨Q, hQ, hcov⟩ := exists_isSeparated_forall_exists_edist_le G (2 * R)
  choose r hr₁ hr₂ hrV using fun q ↦ exists_card_sphere_le (G := G) q R
  have hcov' (v : V) : ∃ q ∈ Q, G.edist q v ≤ r q := by
    obtain ⟨q, hq, hqv⟩ := hcov v
    exact ⟨q, hq, hqv.trans (by exact_mod_cast hr₁ q)⟩
  refine ⟨({v | G.edist (center G Q r v) v = r (center G Q r v)} : Finset V), center G Q r, ?_,
    ?_, ?_⟩
  · nlinarith [Nat.mul_le_mul_right (R + 1) (card_filter_edist_center_eq_mul_le hcov' hrV),
      Nat.mul_le_mul_right (Fintype.card V)
        (card_filter_sphere_nonempty_mul_le hQ fun q ↦ (by grind [hr₁ q] : R ≤ r q))]
  · intro v
    exact (edist_center_le (hcov' v)).trans (by exact_mod_cast hr₂ _)
  · intro v w hv hw hvw
    simp only [mem_filter, mem_univ, true_and] at hv hw
    exact center_eq_of_adj (hcov' v) (hcov' w) ((edist_center_le (hcov' v)).lt_of_ne hv)
      ((edist_center_le (hcov' w)).lt_of_ne hw) hvw

end IndepNumSparserRandomCayleyGraphs
