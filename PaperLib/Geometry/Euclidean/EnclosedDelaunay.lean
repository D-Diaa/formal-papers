module

public import PaperLib.Geometry.Euclidean.DelaunayEdges
public import PaperLib.Geometry.Euclidean.AnnulusTrilateration
public import Mathlib.LinearAlgebra.AffineSpace.Independent

import Mathlib.Analysis.Convex.Combination

/-!
# Enclosed Planar Point Sets and Delaunay Genericity

This module develops empty cocircular quadruples and Delaunay triangles in pseudo-metric and
inner-product spaces, together with enclosed planar point configurations inside an outer triangle,
all proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Empty cocircular quadruples and Delaunay triangles**
   (`PaperLib.EuclideanGeometry.IsEmptyCocircularQuad`,
   `PaperLib.EuclideanGeometry.IsDelaunayGeneric`,
   `PaperLib.EuclideanGeometry.IsDelaunayTriangle`,
   `PaperLib.EuclideanGeometry.delaunayTriangles`): every edge of a strict Delaunay triangle in a
   real inner product space is a strict Delaunay edge.
2. **Enclosed configurations** (`PaperLib.EuclideanGeometry.EnclosedConfig`): outer-boundary edges
   are strict Delaunay edges, genericity holds for `≤ 1` interior point, fails on a `2`-point
   witness, and holds for generic realizations of every finite size `n` in `ℝ²`.

## Main declarations

`PaperLib.EuclideanGeometry.IsEmptyCocircularQuad`,
`PaperLib.EuclideanGeometry.IsDelaunayGeneric`,
`PaperLib.EuclideanGeometry.IsDelaunayTriangle`,
`PaperLib.EuclideanGeometry.delaunayTriangles`,
`PaperLib.EuclideanGeometry.IsDelaunayTriangle.isDelaunayEdge`,
`PaperLib.EuclideanGeometry.EnclosedConfig`,
`PaperLib.EuclideanGeometry.EnclosedConfig.siteFinset`,
`PaperLib.EuclideanGeometry.EnclosedConfig.disjoint_range`,
`PaperLib.EuclideanGeometry.EnclosedConfig.outer_edge_isDelaunayEdge`,
`PaperLib.EuclideanGeometry.EnclosedConfig.isDelaunayGeneric_of_card_le_one`,
`PaperLib.EuclideanGeometry.mem_interior_convexHull_of_pos_bary`,
`PaperLib.EuclideanGeometry.exists_enclosedConfig_fin_two_not_isDelaunayGeneric`,
`PaperLib.EuclideanGeometry.EnclosedConfig.exists_isDelaunayGeneric`.
-/

public section

open _root_.EuclideanGeometry
open scoped Real InnerProductSpace

namespace PaperLib.EuclideanGeometry

universe u v

/-! ### Section 1: Empty Cocircular Quadruples, Genericity, and Delaunay Triangles -/

section GenericAndTriangles

variable {X : Type*} [PseudoMetricSpace X]

/-- Four sites `q ⊆ S` form an empty cocircular quadruple if there exists a positive-radius
empty ball whose boundary sphere contains all four sites of `q` and no site of `S` lies strictly
inside the open ball. -/
def IsEmptyCocircularQuad (S q : Finset X) : Prop :=
  q ⊆ S ∧ q.card = 4 ∧
    ∃ (c : X) (R : ℝ), 0 < R ∧ (∀ x ∈ q, dist c x = R) ∧ IsEmptyCircle S c R

/-- Equivalence unfolding of `IsEmptyCocircularQuad`. -/
theorem isEmptyCocircularQuad_iff {S q : Finset X} : IsEmptyCocircularQuad S q ↔
    q ⊆ S ∧ q.card = 4 ∧ ∃ (c : X) (R : ℝ),
      0 < R ∧ (∀ x ∈ q, dist c x = R) ∧ IsEmptyCircle S c R := Iff.rfl

/-- A finite site set `S` is Delaunay-generic if it contains no empty cocircular quadruple. -/
def IsDelaunayGeneric (S : Finset X) : Prop := ¬ ∃ q, IsEmptyCocircularQuad S q

/-- Equivalence unfolding of `IsDelaunayGeneric`. -/
theorem isDelaunayGeneric_iff {S : Finset X} :
    IsDelaunayGeneric S ↔ ∀ q, ¬ IsEmptyCocircularQuad S q := not_exists

/-- Any finite site set of cardinality at most `3` is trivially Delaunay-generic. -/
theorem isDelaunayGeneric_of_card_le_three {S : Finset X} (h : S.card ≤ 3) :
    IsDelaunayGeneric S := by
  rw [isDelaunayGeneric_iff]; rintro q ⟨hqS, hq4, -⟩; have := Finset.card_le_card hqS; omega

/-- Three sites `t ⊆ S` form a strict Delaunay triangle if there exists a positive-radius empty
ball whose boundary sphere contains `t` and no other site of `S`. -/
def IsDelaunayTriangle (S t : Finset X) : Prop :=
  t ⊆ S ∧ t.card = 3 ∧
    ∃ (c : X) (R : ℝ), 0 < R ∧ (∀ x ∈ t, dist c x = R) ∧ (∀ y ∈ S, y ∉ t → R < dist c y)

/-- Equivalence unfolding of `IsDelaunayTriangle`. -/
theorem isDelaunayTriangle_iff {S t : Finset X} : IsDelaunayTriangle S t ↔
    t ⊆ S ∧ t.card = 3 ∧ ∃ (c : X) (R : ℝ),
      0 < R ∧ (∀ x ∈ t, dist c x = R) ∧ (∀ y ∈ S, y ∉ t → R < dist c y) := Iff.rfl

/-- Any witnessing circle of `IsDelaunayTriangle` is an empty circle (`IsEmptyCircle`). -/
theorem IsDelaunayTriangle.isEmptyCircle {S t : Finset X} {c : X} {R : ℝ}
    (ht : ∀ x ∈ t, dist c x = R) (hstr : ∀ y ∈ S, y ∉ t → R < dist c y) :
    IsEmptyCircle S c R :=
  isEmptyCircle_iff.mpr fun y hy ↦ by
    by_cases hyt : y ∈ t; exacts [(ht y hyt).ge, (hstr y hy hyt).le]

/-- The finite set of strict Delaunay triangles of `S`. -/
noncomputable def delaunayTriangles (S : Finset X) : Finset (Finset X) := by
  classical exact (S.powersetCard 3).filter (IsDelaunayTriangle S)

/-- Membership characterization of `delaunayTriangles`. -/
@[simp, grind =] theorem mem_delaunayTriangles {S t : Finset X} :
    t ∈ delaunayTriangles S ↔ IsDelaunayTriangle S t := by
  classical simp only [delaunayTriangles, Finset.mem_filter, Finset.mem_powersetCard]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨⟨h.1, h.2.1⟩, h⟩⟩

/-- The empty site set has no strict Delaunay triangles. -/
@[simp] theorem delaunayTriangles_empty : delaunayTriangles (∅ : Finset X) = ∅ := by
  ext t; simp only [mem_delaunayTriangles, isDelaunayTriangle_iff, Finset.subset_empty,
    Finset.notMem_empty, iff_false, not_and]; rintro rfl h3; simp at h3

end GenericAndTriangles

section TriangleEdges

private lemma not_sub_eq_smul_of_dist_eq_three {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] {c u v w : W} {R : ℝ} (huv : u ≠ v) (hwu : w ≠ u) (hwv : w ≠ v)
    (hcu : dist c u = R) (hcv : dist c v = R) (hcw : dist c w = R) (α : ℝ)
    (hw_eq : w - u = α • (v - u)) : False := by
  let d : W := v - u
  have hd_pos : 0 < ‖d‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr huv.symm))
  have hsq : ∀ {z : W}, dist c z = R → ‖z - c‖ ^ 2 = R ^ 2 := fun h ↦ by
    rw [← dist_eq_norm, dist_comm, h]
  have h1 := hsq hcu; have h2 := hsq hcv; have h3 := hsq hcw
  have hv_exp : ‖v - c‖ ^ 2 = ‖u - c‖ ^ 2 + 2 * inner ℝ (u - c) d + ‖d‖ ^ 2 := by
    rw [show v - c = (u - c) + d by dsimp only [d]; abel, norm_add_sq_real]
  have hw_exp : ‖w - c‖ ^ 2 = ‖u - c‖ ^ 2 + 2 * α * inner ℝ (u - c) d + α ^ 2 * ‖d‖ ^ 2 := by
    rw [show w - c = (u - c) + α • d by rw [← hw_eq]; abel, norm_add_sq_real,
      inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  have hinner_uc : 2 * inner ℝ (u - c) d = -‖d‖ ^ 2 := by linarith
  have hquad : α * (α - 1) * ‖d‖ ^ 2 = 0 := by
    have : α ^ 2 * ‖d‖ ^ 2 + α * (2 * inner ℝ (u - c) d) = 0 := by linarith
    rw [hinner_uc] at this; linarith
  rcases mul_eq_zero.mp hquad with hα | hd0
  · rcases mul_eq_zero.mp hα with hα0 | hα1
    · rw [hα0, zero_smul] at hw_eq; exact hwu (sub_eq_zero.mp hw_eq)
    · rw [sub_eq_zero.mp hα1, one_smul] at hw_eq
      exact hwv (sub_eq_zero.mp (by rw [show w - v = (w - u) - (v - u) by abel, hw_eq, sub_self]))
  · exact hd_pos.ne' hd0

/-- Every pair of distinct vertices of a strict Delaunay triangle in a real inner product space
forms a strict Delaunay edge. -/
theorem IsDelaunayTriangle.isDelaunayEdge {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] {S t : Finset W} (ht : IsDelaunayTriangle S t)
    {u v : W} (hu : u ∈ t) (hv : v ∈ t) (huv : u ≠ v) : IsDelaunayEdge S u v := by
  classical
  rcases ht with ⟨htS, ht3, c, R, hR, htc, hstr⟩
  obtain ⟨w, hwt, hwnot⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (by rw [Finset.card_pair huv, ht3]; norm_num : ({u, v} : Finset W).card < t.card)
  have hwu : w ≠ u := fun h ↦ hwnot (by simp [h])
  have hwv : w ≠ v := fun h ↦ hwnot (by simp [h])
  have ht_eq : ({u, v, w} : Finset W) = t := Finset.eq_of_subset_of_card_le (fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption)
    (by rw [Finset.card_insert_of_notMem (by simp [huv, hwu.symm]), Finset.card_pair hwv.symm, ht3])
  let d : W := v - u
  have hd_pos : 0 < ‖d‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr huv.symm))
  let α : ℝ := inner ℝ (w - u) d / ‖d‖ ^ 2; let n : W := (w - u) - α • d
  have hnd : inner ℝ n d = 0 := by
    dsimp only [n, α]; rw [inner_sub_left, inner_smul_left, conj_trivial,
      real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hd_pos.ne', sub_self]
  have hdn : inner ℝ d n = 0 := (real_inner_comm n d).trans hnd
  have hn_pos : 0 < ‖n‖ := norm_pos_iff.mpr fun hn0 ↦ not_sub_eq_smul_of_dist_eq_three
    huv hwu hwv (htc u hu) (htc v hv) (htc w hwt) α (sub_eq_zero.mp hn0)
  have hwn : inner ℝ (w - u) n = ‖n‖ ^ 2 := by
    rw [show w - u = n + α • d by dsimp only [n]; abel, inner_add_left, inner_smul_left,
      conj_trivial, hdn, mul_zero, add_zero, real_inner_self_eq_norm_sq]
  let Sout : Finset W := S \ t
  let δ : ℝ := if hne : Sout.Nonempty then Sout.inf' hne (fun y ↦ dist c y - R) else R
  have hδ_pos : 0 < δ := by
    dsimp only [δ]; split_ifs with hne
    · rw [Finset.lt_inf'_iff hne]; intro y hy
      rcases Finset.mem_sdiff.mp hy with ⟨hyS, hyt⟩; linarith [hstr y hyS hyt]
    · exact hR
  let ε : ℝ := min R δ / (4 * ‖n‖)
  have hε_pos : 0 < ε := div_pos (lt_min hR hδ_pos) (by positivity)
  let c' : W := c - ε • n; let R' : ℝ := dist c' u
  have hdist_cc' : dist c c' = ε * ‖n‖ := by
    rw [dist_eq_norm, show c - c' = ε • n by dsimp only [c']; abel, norm_smul,
      Real.norm_of_nonneg hε_pos.le]
  have hε_norm : ε * ‖n‖ = min R δ / 4 := by dsimp only [ε]; field_simp [hn_pos.ne']
  have hR'_pos : 0 < R' := by
    have htri := dist_triangle c c' u; rw [htc u hu, hdist_cc'] at htri
    linarith [min_le_left R δ, lt_min hR hδ_pos]
  have hsq_exp : ∀ x : W,
      dist c' x ^ 2 = ‖c - x‖ ^ 2 - 2 * inner ℝ (c - x) (ε • n) + ‖ε • n‖ ^ 2 := fun x ↦ by
    rw [dist_eq_norm, show c' - x = (c - x) - ε • n by dsimp only [c']; abel, norm_sub_sq_real]
  have hcsq : ∀ {z : W}, z ∈ t → ‖c - z‖ ^ 2 = R ^ 2 := fun hz ↦ by rw [← dist_eq_norm, htc _ hz]
  have hR'_eq_v : dist c' v = R' := by
    have hsq : dist c' v ^ 2 = dist c' u ^ 2 := by
      have hv1 := hsq_exp v; have hu1 := hsq_exp u; have hcv := hcsq hv; have hcu := hcsq hu
      have hin : inner ℝ (c - v) (ε • n) = inner ℝ (c - u) (ε • n) := by
        rw [show c - v = (c - u) - d by dsimp only [d]; abel, inner_sub_left]
        simp only [inner_smul_right, hdn, mul_zero, sub_zero]
      linarith
    nlinarith [dist_nonneg (x := c') (y := v), hR'_pos]
  have hR'_lt_w : R' < dist c' w := by
    have hsq : R' ^ 2 < dist c' w ^ 2 := by
      have hw1 := hsq_exp w; have hu1 := hsq_exp u; have hcw := hcsq hwt; have hcu := hcsq hu
      have heq : inner ℝ (c - u) n - inner ℝ (c - w) n = inner ℝ (w - u) n := by
        rw [← inner_sub_left, show (c - u) - (c - w) = w - u by abel]
      have hdiff : dist c' w ^ 2 - dist c' u ^ 2 = 2 * ε * ‖n‖ ^ 2 := by
        rw [hw1, hu1, hcw, hcu, inner_smul_right, inner_smul_right]
        linear_combination 2 * ε * (heq.trans hwn)
      have := mul_pos (mul_pos zero_lt_two hε_pos) (sq_pos_of_pos hn_pos); linarith
    nlinarith [dist_nonneg (x := c') (y := w), hR'_pos]
  rw [isDelaunayEdge_iff]
  refine ⟨htS hu, htS hv, huv, c', R', hR'_pos, rfl, hR'_eq_v, fun y hyS hyu hyv ↦ ?_⟩
  by_cases hyt : y ∈ t
  · rw [← ht_eq] at hyt; simp only [Finset.mem_insert, Finset.mem_singleton] at hyt
    rcases hyt with rfl | rfl | rfl; exacts [absurd rfl hyu, absurd rfl hyv, hR'_lt_w]
  · have hy_out : y ∈ Sout := Finset.mem_sdiff.mpr ⟨hyS, hyt⟩
    have hδ_le : δ ≤ dist c y - R := by
      dsimp only [δ]; split_ifs with hne
      exacts [Finset.inf'_le (fun z ↦ dist c z - R) hy_out, absurd ⟨y, hy_out⟩ hne]
    have h1 := dist_triangle c' c u; rw [dist_comm c' c, hdist_cc', htc u hu] at h1
    have h2 := dist_triangle c c' y; rw [hdist_cc'] at h2
    linarith [min_le_right R δ, lt_min hR hδ_pos]

/-- Every edge of a strict Delaunay triangle in a real inner product space belongs to
`delaunayEdges`. -/
theorem IsDelaunayTriangle.mk_mem_delaunayEdges {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] {S t : Finset W} (ht : IsDelaunayTriangle S t)
    {u v : W} (hu : u ∈ t) (hv : v ∈ t) (huv : u ≠ v) : s(u, v) ∈ delaunayEdges S :=
  mk_mem_delaunayEdges_iff.mpr (ht.isDelaunayEdge hu hv huv)

end TriangleEdges

/-! ### Section 2: Enclosed Point Configurations Inside an Outer Triangle -/

section EnclosedConfigurations

/-- An enclosed configuration places an index set `I` injectively inside the open interior of
the convex hull of an outer triangle `p : Fin 3 → W`. -/
structure EnclosedConfig (W : Type u) (I : Type v)
    [NormedAddCommGroup W] [NormedSpace ℝ W] (p : Fin 3 → W) where
  /-- Injection assigning each interior label to a point in `W`. -/
  toFun : I → W
  /-- Distinct interior labels map to distinct sites. -/
  inj' : Function.Injective toFun
  /-- Every interior site lies in the open interior of the convex hull of `Set.range p`. -/
  mem_interior' : ∀ i, toFun i ∈ interior (convexHull ℝ (Set.range p))

instance instFunLikeEnclosedConfig {W : Type u} {I : Type v}
    [NormedAddCommGroup W] [NormedSpace ℝ W] {p : Fin 3 → W} :
    FunLike (EnclosedConfig W I p) I W where
  coe cfg := cfg.toFun
  coe_injective c₁ c₂ h := by cases c₁; cases c₂; simp_all

/-- Extensionality for `EnclosedConfig`. -/
@[ext] theorem EnclosedConfig.ext {W : Type u} {I : Type v} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {p : Fin 3 → W} {c₁ c₂ : EnclosedConfig W I p} (h : ∀ i, c₁ i = c₂ i) :
    c₁ = c₂ := DFunLike.ext c₁ c₂ h

/-- Coercion of `EnclosedConfig.toFun` agrees with function application. -/
@[simp] theorem EnclosedConfig.coe_toFun {W : Type u} {I : Type v} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {p : Fin 3 → W} (cfg : EnclosedConfig W I p) (i : I) :
    cfg.toFun i = cfg i := rfl

/-- The embedding of `I` in an `EnclosedConfig` is injective. -/
theorem EnclosedConfig.injective {W : Type u} {I : Type v} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {p : Fin 3 → W} (cfg : EnclosedConfig W I p) : Function.Injective cfg :=
  cfg.inj'

/-- Every point of an `EnclosedConfig` lies in `interior (convexHull ℝ (Set.range p))`. -/
theorem EnclosedConfig.mem_interior {W : Type u} {I : Type v} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {p : Fin 3 → W} (cfg : EnclosedConfig W I p) (i : I) :
    cfg i ∈ interior (convexHull ℝ (Set.range p)) := cfg.mem_interior' i

/-- The finite set of all sites (outer triangle vertices together with interior sites). -/
def EnclosedConfig.siteFinset {W : Type u} {I : Type v}
    [NormedAddCommGroup W] [NormedSpace ℝ W] {p : Fin 3 → W} [Fintype I] [DecidableEq W]
    (cfg : EnclosedConfig W I p) : Finset W :=
  Finset.univ.image p ∪ Finset.univ.image cfg

/-- Definitional unfolding of `EnclosedConfig.siteFinset`. -/
theorem EnclosedConfig.siteFinset_def {W : Type u} {I : Type v} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {p : Fin 3 → W} [Fintype I] [DecidableEq W] (cfg : EnclosedConfig W I p) :
    cfg.siteFinset = Finset.univ.image p ∪ Finset.univ.image cfg := by
  rw [EnclosedConfig.siteFinset]

/-- Membership characterization for `EnclosedConfig.siteFinset`. -/
@[simp, grind =] theorem EnclosedConfig.mem_siteFinset {W : Type u} {I : Type v}
    [NormedAddCommGroup W] [NormedSpace ℝ W] {p : Fin 3 → W} [Fintype I] [DecidableEq W]
    (cfg : EnclosedConfig W I p) {x : W} :
    x ∈ cfg.siteFinset ↔ (∃ a : Fin 3, p a = x) ∨ (∃ i : I, cfg i = x) := by
  simp [EnclosedConfig.siteFinset_def]

private lemma vertex_notMem_interior_convexHull {W : Type u}
    [NormedAddCommGroup W] [NormedSpace ℝ W] {p : Fin 3 → W} (hind : AffineIndependent ℝ p)
    (k : Fin 3) : p k ∉ interior (convexHull ℝ (Set.range p)) := by
  intro hmem; let j : Fin 3 := k + 1; have hjk : j ≠ k := by fin_cases k <;> decide
  have hpos : 0 < ‖p j - p k‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hind.injective.ne hjk))
  rcases Metric.isOpen_iff.mp isOpen_interior (p k) hmem with ⟨ε, hε, hball⟩
  let t : ℝ := ε / (2 * ‖p j - p k‖); have ht : 0 < t := div_pos hε (by positivity)
  let z : W := p k - t • (p j - p k)
  have hz_hull : z ∈ convexHull ℝ (Set.range p) := interior_subset <| hball <| by
    rw [Metric.mem_ball, dist_eq_norm, show z - p k = -(t • (p j - p k)) by dsimp only [z]; abel,
      norm_neg, norm_smul, Real.norm_of_nonneg ht.le,
      show t * ‖p j - p k‖ = ε / 2 by dsimp only [t]; field_simp [hpos.ne']]; linarith
  rw [convexHull_range_eq_exists_affineCombination] at hz_hull
  rcases hz_hull with ⟨s, w, hw_nonneg, hw_sum, hw_eq⟩
  let w0 : Fin 3 → ℝ := fun a ↦ (if a = k then 1 + t else 0) + (if a = j then -t else 0)
  have hw0_sum : ∑ a : Fin 3, w0 a = 1 := by
    dsimp only [w0]; rw [Finset.sum_add_distrib]; simp [Finset.mem_univ]
  have hw0_comb : (Finset.univ : Finset (Fin 3)).affineCombination ℝ p w0 = z := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw0_sum]; dsimp only [w0, z]
    simp only [add_smul, ite_smul, zero_smul, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]; module
  have hval := congrArg (fun f : Fin 3 → ℝ ↦ f j) (hind.indicator_eq_of_affineCombination_eq
    s Finset.univ w w0 hw_sum hw0_sum (hw_eq.trans hw0_comb.symm))
  have hlhs : 0 ≤ Set.indicator s w j := by by_cases hjs : j ∈ s <;> simp [hjs, hw_nonneg]
  simp only [Set.indicator_of_mem (Finset.mem_univ j), w0, hjk, ite_false, ite_true,
    zero_add] at hval
  linarith

/-- For an affinely independent outer triangle `p`, the outer vertices and interior sites of an
`EnclosedConfig` are disjoint. -/
theorem EnclosedConfig.disjoint_range {W : Type u} {I : Type v}
    [NormedAddCommGroup W] [NormedSpace ℝ W] {p : Fin 3 → W} (hind : AffineIndependent ℝ p)
    (cfg : EnclosedConfig W I p) : Disjoint (Set.range p) (Set.range cfg) := by
  rw [Set.disjoint_left]; rintro x ⟨k, rfl⟩ ⟨i, hi⟩
  exact vertex_notMem_interior_convexHull hind k (hi ▸ cfg.mem_interior i)

/-- Cardinality of `cfg.siteFinset` equals `3 + Fintype.card I` when `p` is affinely independent. -/
theorem EnclosedConfig.card_siteFinset {W : Type u} {I : Type v}
    [NormedAddCommGroup W] [NormedSpace ℝ W] {p : Fin 3 → W} [Fintype I] [DecidableEq W]
    (hind : AffineIndependent ℝ p) (cfg : EnclosedConfig W I p) :
    cfg.siteFinset.card = 3 + Fintype.card I := by
  have hdisj : Disjoint (Finset.univ.image p) (Finset.univ.image cfg) := by
    rw [Finset.disjoint_left]; rintro x hxp hxc
    rcases Finset.mem_image.mp hxp with ⟨k, -, rfl⟩; rcases Finset.mem_image.mp hxc with ⟨i, -, hi⟩
    exact Set.disjoint_left.mp (cfg.disjoint_range hind) ⟨k, rfl⟩ ⟨i, hi⟩
  rw [EnclosedConfig.siteFinset_def, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ hind.injective,
    Finset.card_image_of_injective _ cfg.injective, Finset.card_fin, Finset.card_univ]

/-- Every outer boundary edge of an `EnclosedConfig` on an affinely independent triangle is a
strict Delaunay edge of `cfg.siteFinset`. -/
theorem EnclosedConfig.outer_edge_isDelaunayEdge {W : Type u} {I : Type v}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] {p : Fin 3 → W} [Fintype I] [DecidableEq W]
    (hind : AffineIndependent ℝ p) (cfg : EnclosedConfig W I p) {a b : Fin 3} (hab : a ≠ b) :
    IsDelaunayEdge cfg.siteFinset (p a) (p b) := by
  obtain ⟨k, hka, hkb⟩ : ∃ k : Fin 3, k ≠ a ∧ k ≠ b := by
    fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | decide
  let d : W := p b - p a
  have hd_pos : 0 < ‖d‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hind.injective.ne hab.symm)))
  let α : ℝ := inner ℝ (p k - p a) d / ‖d‖ ^ 2; let n : W := (p k - p a) - α • d
  have hnd : inner ℝ n d = 0 := by
    dsimp only [n, α]; rw [inner_sub_left, inner_smul_left, conj_trivial,
      real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hd_pos.ne', sub_self]
  have hdn : inner ℝ d n = 0 := (real_inner_comm n d).trans hnd
  have hn_pos : 0 < ‖n‖ := norm_pos_iff.mpr fun hn0 ↦ by
    have hpk : p k - p a = α • d := sub_eq_zero.mp hn0
    let w : Fin 3 → ℝ := fun x ↦ (if x = a then 1 - α else 0) + (if x = b then α else 0)
    have hw_sum : ∑ x : Fin 3, w x = 1 := by
      dsimp only [w]; rw [Finset.sum_add_distrib]; simp [Finset.mem_univ]
    have hw_comb : (Finset.univ : Finset (Fin 3)).affineCombination ℝ p w = p k := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hw_sum]; dsimp only [w]
      simp only [add_smul, ite_smul, zero_smul, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
      rw [show (1 - α) • p a + α • p b = p a + α • d by dsimp only [d]; module, ← hpk]; abel
    have hval := congrArg (fun f : Fin 3 → ℝ ↦ f k) (hind.indicator_eq_of_affineCombination_eq
      Finset.univ Finset.univ w (Pi.single k 1) hw_sum (by simp)
      (hw_comb.trans (Finset.affineCombination_piSingle ℝ Finset.univ p (Finset.mem_univ k)).symm))
    simp [w, hka, hkb] at hval
  have hkn : inner ℝ (p k - p a) n = ‖n‖ ^ 2 := by
    rw [show p k - p a = n + α • d by dsimp only [n]; abel, inner_add_left, inner_smul_left,
      conj_trivial, hdn, mul_zero, add_zero, real_inner_self_eq_norm_sq]
  have h_cases : ∀ x y z w : Fin 3, y ≠ z → w ≠ y → w ≠ z → x = y ∨ x = z ∨ x = w := by decide
  have h_uniq : ∀ x y z w : Fin 3, y ≠ z → w ≠ y → w ≠ z → x ≠ y → x ≠ z → x = w := by decide
  have hconv_half : convexHull ℝ (Set.range p) ⊆ {x : W | 0 ≤ inner ℝ (x - p a) n} := by
    refine convexHull_min ?_ fun x hx y hy s t hs ht hst ↦ ?_
    · rintro _ ⟨i, rfl⟩; change 0 ≤ inner ℝ (p i - p a) n
      rcases h_cases i a b k hab hka hkb with hia | hib | hik
      exacts [by rw [hia, sub_self, inner_zero_left],
        by rw [hib, show p b - p a = d from rfl, hdn], by rw [hik, hkn]; exact sq_nonneg _]
    · change 0 ≤ inner ℝ (x - p a) n at hx; change 0 ≤ inner ℝ (y - p a) n at hy
      change 0 ≤ inner ℝ (s • x + t • y - p a) n
      rw [show s • x + t • y - p a = s • (x - p a) + t • (y - p a) by
          conv_lhs => rw [← one_smul ℝ (p a), ← hst]
          module,
        inner_add_left, inner_smul_left, inner_smul_left]; simp only [conj_trivial]; nlinarith
  have hint_pos : ∀ x ∈ interior (convexHull ℝ (Set.range p)), 0 < inner ℝ (x - p a) n := by
    intro x hx; rcases Metric.isOpen_iff.mp isOpen_interior x hx with ⟨ε, hε, hball⟩
    let δ : ℝ := ε / (2 * ‖n‖); have hδ : 0 < δ := div_pos hε (by positivity)
    have hle := hconv_half <| interior_subset <| hball <| by
      rw [Metric.mem_ball, dist_eq_norm, show x - δ • n - x = -(δ • n) by abel, norm_neg,
        norm_smul, Real.norm_of_nonneg hδ.le,
        show δ * ‖n‖ = ε / 2 by dsimp only [δ]; field_simp [hn_pos.ne']]; linarith
    rw [Set.mem_ofPred_eq, show x - δ • n - p a = (x - p a) - δ • n by abel, inner_sub_left,
      inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq] at hle
    linarith [mul_pos hδ (sq_pos_of_pos hn_pos)]
  let m : W := (1 / 2 : ℝ) • (p a + p b)
  let Sout : Finset W := (cfg.siteFinset.erase (p a)).erase (p b)
  have hy_pos : ∀ y ∈ Sout, 0 < inner ℝ (y - p a) n := fun y hy ↦ by
    have hyb := (Finset.mem_erase.mp hy).1
    have hy1 := Finset.mem_erase.mp (Finset.mem_erase.mp hy).2
    rcases cfg.mem_siteFinset.mp hy1.2 with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · rw [h_uniq i a b k hab hka hkb (fun h ↦ hy1.1 (h ▸ rfl)) (fun h ↦ hyb (h ▸ rfl)), hkn]
      exact sq_pos_of_pos hn_pos
    · exact hint_pos _ (cfg.mem_interior i)
  let f : W → ℝ := fun y ↦ |‖y - m‖ ^ 2 - ‖p a - m‖ ^ 2| / (2 * inner ℝ (y - p a) n)
  let t : ℝ := 1 + if hne : Sout.Nonempty then Sout.sup' hne f else 0
  have ht_pos : 0 < t := by
    dsimp only [t]; split_ifs with hne
    · obtain ⟨y0, hy0⟩ := hne
      linarith [(div_nonneg (abs_nonneg _) (by linarith [hy_pos y0 hy0]) : 0 ≤ f y0).trans
        (Finset.le_sup' f hy0)]
    · norm_num
  let c : W := m - t • n; let R : ℝ := dist c (p a)
  have hmid_sq : ∀ (x : W) (s : ℝ), x - m = s • d →
      dist c x ^ 2 = s ^ 2 * ‖d‖ ^ 2 + t ^ 2 * ‖n‖ ^ 2 := fun x s hxm ↦ by
    rw [dist_eq_norm, show c - x = -((x - m) + t • n) by dsimp only [c]; abel, norm_neg, hxm,
      norm_add_sq_real, inner_smul_left, inner_smul_right, conj_trivial, hdn, norm_smul, norm_smul,
      Real.norm_eq_abs, Real.norm_of_nonneg ht_pos.le, mul_pow, sq_abs]; ring
  have hca_sq : dist c (p a) ^ 2 = (1 / 4 : ℝ) * ‖d‖ ^ 2 + t ^ 2 * ‖n‖ ^ 2 := by
    rw [hmid_sq (p a) (-(1 / 2 : ℝ)) (by dsimp only [m, d]; module)]; norm_num
  have hcb_sq : dist c (p b) ^ 2 = (1 / 4 : ℝ) * ‖d‖ ^ 2 + t ^ 2 * ‖n‖ ^ 2 := by
    rw [hmid_sq (p b) (1 / 2 : ℝ) (by dsimp only [m, d]; module)]; norm_num
  have hR_pos : 0 < R := by
    have : 0 < R ^ 2 := by dsimp only [R]; rw [hca_sq]; positivity
    nlinarith [dist_nonneg (x := c) (y := p a)]
  have hcb_eq : dist c (p b) = R := by
    dsimp only [R]
    nlinarith [dist_nonneg (x := c) (y := p a), dist_nonneg (x := c) (y := p b), hca_sq, hcb_sq]
  rw [isDelaunayEdge_iff]
  refine ⟨cfg.mem_siteFinset.mpr (Or.inl ⟨a, rfl⟩), cfg.mem_siteFinset.mpr (Or.inl ⟨b, rfl⟩),
    hind.injective.ne hab, c, R, hR_pos, rfl, hcb_eq, fun y hyS hya hyb ↦ ?_⟩
  have hy_sout : y ∈ Sout := Finset.mem_erase.mpr ⟨hyb, Finset.mem_erase.mpr ⟨hya, hyS⟩⟩
  have ht_ge : 1 + f y ≤ t := by
    dsimp only [t]; split_ifs with hne
    exacts [by linarith [Finset.le_sup' f hy_sout], absurd ⟨y, hy_sout⟩ hne]
  have hyn : 0 < inner ℝ (y - p a) n := hy_pos y hy_sout
  have hdiff : dist c y ^ 2 - R ^ 2 =
      (‖y - m‖ ^ 2 - ‖p a - m‖ ^ 2) + 2 * t * inner ℝ (y - p a) n := by
    dsimp only [R]; rw [dist_eq_norm, dist_eq_norm,
      show c - y = -((y - m) + t • n) by dsimp only [c]; abel,
      show c - p a = -((p a - m) + t • n) by dsimp only [c]; abel,
      norm_neg, norm_neg, norm_add_sq_real, norm_add_sq_real, inner_smul_right, inner_smul_right]
    have hinner : inner ℝ (y - m) n - inner ℝ (p a - m) n = inner ℝ (y - p a) n := by
      rw [← inner_sub_left, show (y - m) - (p a - m) = y - p a by abel]
    linear_combination 2 * t * hinner
  have hbound : |‖y - m‖ ^ 2 - ‖p a - m‖ ^ 2| < 2 * t * inner ℝ (y - p a) n := by
    have h1 : f y * (2 * inner ℝ (y - p a) n) = |‖y - m‖ ^ 2 - ‖p a - m‖ ^ 2| := by
      dsimp only [f]; field_simp [hyn.ne']
    have := mul_le_mul_of_nonneg_right ht_ge (by linarith : 0 ≤ 2 * inner ℝ (y - p a) n); linarith
  have hsq_lt : R ^ 2 < dist c y ^ 2 := by linarith [neg_abs_le (‖y - m‖ ^ 2 - ‖p a - m‖ ^ 2)]
  nlinarith [dist_nonneg (x := c) (y := y), hR_pos]

/-- Every outer boundary edge of an `EnclosedConfig` on an affinely independent triangle belongs
to `delaunayEdges cfg.siteFinset`. -/
theorem EnclosedConfig.outer_edge_mem_delaunayEdges {W : Type u} {I : Type v}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] {p : Fin 3 → W} [Fintype I] [DecidableEq W]
    (hind : AffineIndependent ℝ p) (cfg : EnclosedConfig W I p) {a b : Fin 3} (hab : a ≠ b) :
    s(p a, p b) ∈ delaunayEdges cfg.siteFinset :=
  mk_mem_delaunayEdges_iff.mpr (cfg.outer_edge_isDelaunayEdge hind hab)

/-- Base case `n ≤ 1`: any `EnclosedConfig` with at most one interior point on an affinely
independent outer triangle is unconditionally Delaunay-generic. -/
theorem EnclosedConfig.isDelaunayGeneric_of_card_le_one {W : Type u} {I : Type v}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] {p : Fin 3 → W} [Fintype I] [DecidableEq W]
    (hind : AffineIndependent ℝ p) (hcard : Fintype.card I ≤ 1) (cfg : EnclosedConfig W I p) :
    IsDelaunayGeneric cfg.siteFinset := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
  · exact isDelaunayGeneric_of_card_le_three (by rw [cfg.card_siteFinset hind, h0])
  · rw [isDelaunayGeneric_iff]; rintro q ⟨hqS, hq4, c, R, hR, hqc, -⟩
    have hq_eq : q = cfg.siteFinset :=
      Finset.eq_of_subset_of_card_le hqS (by rw [cfg.card_siteFinset hind, h1, hq4])
    obtain ⟨i0⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card I); let x : W := cfg i0
    have hxd : dist c x = R := hqc x (hq_eq ▸ cfg.mem_siteFinset.mpr (Or.inr ⟨i0, rfl⟩))
    have hpd : ∀ k : Fin 3, dist c (p k) = R :=
      fun k ↦ hqc (p k) (hq_eq ▸ cfg.mem_siteFinset.mpr (Or.inl ⟨k, rfl⟩))
    have hmem : x ∈ convexHull ℝ (Set.range p) := interior_subset (cfg.mem_interior i0)
    rw [convexHull_range_eq_exists_affineCombination] at hmem
    rcases hmem with ⟨s, w, hw_nonneg, hw_sum, hw_eq⟩
    have hsum_vec : ∑ k ∈ s, w k • (p k - x) = 0 := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hw_sum] at hw_eq
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw_sum, one_smul, hw_eq,
        sub_self]
    have hid : ∑ k ∈ s, w k * ‖p k - c‖ ^ 2 - ‖x - c‖ ^ 2 = ∑ k ∈ s, w k * ‖p k - x‖ ^ 2 := by
      rw [Finset.sum_congr rfl (fun k _ ↦ show w k * ‖p k - c‖ ^ 2 = w k * ‖p k - x‖ ^ 2 +
            2 * inner ℝ (w k • (p k - x)) (x - c) + w k * ‖x - c‖ ^ 2 by
          rw [show p k - c = (p k - x) + (x - c) by abel, norm_add_sq_real, inner_smul_left,
            conj_trivial]; ring),
        Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hw_sum,
        one_mul, ← sum_inner, hsum_vec, inner_zero_left, mul_zero, add_zero, add_sub_cancel_right]
    have hlhs : ∑ k ∈ s, w k * ‖p k - c‖ ^ 2 - ‖x - c‖ ^ 2 = 0 := by
      rw [Finset.sum_congr rfl (fun k _ ↦ show w k * ‖p k - c‖ ^ 2 = w k * R ^ 2 by
          rw [← dist_eq_norm, dist_comm, hpd k]), ← Finset.sum_mul, hw_sum, one_mul,
        ← dist_eq_norm, dist_comm, hxd, sub_self]
    have htz := (Finset.sum_eq_zero_iff_of_nonneg (fun k hk ↦
      mul_nonneg (hw_nonneg k hk) (sq_nonneg _))).mp (hid.symm.trans hlhs)
    obtain ⟨k, hks, hwk⟩ : ∃ k ∈ s, w k ≠ 0 := by
      by_contra hn; push Not at hn; linarith [Finset.sum_eq_zero hn]
    exact Set.disjoint_left.mp (cfg.disjoint_range hind) ⟨k, sub_eq_zero.mp (norm_eq_zero.mp
      (sq_eq_zero_iff.mp ((mul_eq_zero.mp (htz k hks)).resolve_left hwk)))⟩ ⟨i0, rfl⟩

/-- Any strictly positive barycentric combination of a non-collinear planar triangle lies in the
open interior of its convex hull. -/
theorem mem_interior_convexHull_of_pos_bary {p : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hdet : planarCross (p 1 - p 0) (p 2 - p 0) ≠ 0) {w : Fin 3 → ℝ}
    (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i : Fin 3, w i = 1) :
    ∑ i : Fin 3, w i • p i ∈ interior (convexHull ℝ (Set.range p)) := by
  let d : ℝ := planarCross (p 1 - p 0) (p 2 - p 0)
  let fa : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ planarCross (z - p 0) (p 2 - p 0) / d
  let fb : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ planarCross (p 1 - p 0) (z - p 0) / d
  have hfa_c : Continuous fa := by
    rw [show fa = fun z ↦ ((z 0 - p 0 0) * (p 2 1 - p 0 1) -
        (z 1 - p 0 1) * (p 2 0 - p 0 0)) / d by ext z; simp [fa, planarCross_def]]; fun_prop
  have hfb_c : Continuous fb := by
    rw [show fb = fun z ↦ ((p 1 0 - p 0 0) * (z 1 - p 0 1) -
        (p 1 1 - p 0 1) * (z 0 - p 0 0)) / d by ext z; simp [fb, planarCross_def]]; fun_prop
  let U : Set (EuclideanSpace ℝ (Fin 2)) := {z | 0 < fa z} ∩ {z | 0 < fb z} ∩ {z | fa z + fb z < 1}
  have hU_open : IsOpen U := ((isOpen_lt continuous_const hfa_c).inter
    (isOpen_lt continuous_const hfb_c)).inter (isOpen_lt (hfa_c.add hfb_c) continuous_const)
  have hU_sub : U ⊆ convexHull ℝ (Set.range p) := fun z ⟨⟨ha, hb⟩, hab⟩ ↦ by
    change 0 < fa z at ha; change 0 < fb z at hb; change fa z + fb z < 1 at hab
    have hd_eq : d = (p 1 0 - p 0 0) * (p 2 1 - p 0 1) - (p 1 1 - p 0 1) * (p 2 0 - p 0 0) := by
      simp [d, planarCross_def]
    have hfam : fa z * d = (z 0 - p 0 0) * (p 2 1 - p 0 1) - (z 1 - p 0 1) * (p 2 0 - p 0 0) := by
      dsimp only [fa]; rw [planarCross_def, div_mul_cancel₀ _ hdet]; simp [PiLp.sub_apply]
    have hfbm : fb z * d = (p 1 0 - p 0 0) * (z 1 - p 0 1) - (p 1 1 - p 0 1) * (z 0 - p 0 0) := by
      dsimp only [fb]; rw [planarCross_def, div_mul_cancel₀ _ hdet]; simp [PiLp.sub_apply]
    have hcomb : (1 - fa z - fb z) • p 0 + fa z • p 1 + fb z • p 2 = z := by
      ext k; apply mul_right_cancel₀ hdet; fin_cases k
      · simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        linear_combination (p 1 0 - p 0 0) * hfam + (p 2 0 - p 0 0) * hfbm + (p 0 0 - z 0) * hd_eq
      · simp only [Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        linear_combination (p 1 1 - p 0 1) * hfam + (p 2 1 - p 0 1) * hfbm + (p 0 1 - z 1) * hd_eq
    let wz : Fin 3 → ℝ := ![1 - fa z - fb z, fa z, fb z]
    have hwz : (Finset.univ : Finset (Fin 3)).sum wz = 1 := by simp [wz, Fin.sum_univ_three]; ring
    rw [convexHull_range_eq_exists_affineCombination]
    refine ⟨Finset.univ, wz, fun i _ ↦ by fin_cases i <;> simp [wz] <;> linarith, hwz, ?_⟩
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hwz, Fin.sum_univ_three]
    simpa [wz, add_assoc] using hcomb
  let x : EuclideanSpace ℝ (Fin 2) := ∑ i : Fin 3, w i • p i
  have hs : w 0 + w 1 + w 2 = 1 := by simpa [Fin.sum_univ_three] using hw_sum
  have hx_sub : x - p 0 = w 1 • (p 1 - p 0) + w 2 • (p 2 - p 0) := by
    dsimp only [x]; rw [Fin.sum_univ_three]; conv_lhs => rhs; rw [← one_smul ℝ (p 0), ← hs]
    module
  have hfa_x : fa x = w 1 := by
    dsimp only [fa]; rw [hx_sub, planarCross_add_left, planarCross_smul_left,
      planarCross_smul_left, planarCross_self, mul_zero, add_zero, mul_div_cancel_right₀ _ hdet]
  have hfb_x : fb x = w 2 := by
    dsimp only [fb]; rw [hx_sub, planarCross_add_right, planarCross_smul_right,
      planarCross_smul_right, planarCross_self, mul_zero, zero_add, mul_div_cancel_right₀ _ hdet]
  exact interior_maximal hU_sub hU_open ⟨⟨by change 0 < fa x; rw [hfa_x]; exact hw_pos 1,
    by change 0 < fb x; rw [hfb_x]; exact hw_pos 2⟩,
    by change fa x + fb x < 1; rw [hfa_x, hfb_x]; linarith [hw_pos 0]⟩

private lemma planar_dist_sq (u v : EuclideanSpace ℝ (Fin 2)) :
    dist u v ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
  rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two, pow_two]

/-- Sharpness witness (`n = 2`): there exists an affinely independent outer triangle and a
two-point `EnclosedConfig` in `ℝ²` whose site set fails `IsDelaunayGeneric`. -/
theorem exists_enclosedConfig_fin_two_not_isDelaunayGeneric :
    ∃ (p : Fin 3 → EuclideanSpace ℝ (Fin 2))
      (cfg : EnclosedConfig (EuclideanSpace ℝ (Fin 2)) (Fin 2) p),
      AffineIndependent ℝ p ∧ ¬ IsDelaunayGeneric cfg.siteFinset := by
  let p : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![(-5 : ℝ), 0], WithLp.toLp 2 ![(5 : ℝ), 0], WithLp.toLp 2 ![(0 : ℝ), 15]]
  let α : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![(-3 : ℝ), 4], WithLp.toLp 2 ![(3 : ℝ), 4]]
  have hdet : planarCross (p 1 - p 0) (p 2 - p 0) ≠ 0 := by
    rw [planarCross_def]; simp only [p, PiLp.sub_apply, Fin.isValue]; norm_num
  have hind : AffineIndependent ℝ p := (planarCross_ne_zero_iff_affineIndependent (p 0) (p 1)
    (p 2)).mp ((by ext i; fin_cases i <;> rfl : ![p 0, p 1, p 2] = p) ▸ hdet)
  have hα_inj : Function.Injective α := fun i j hij ↦ by
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hij
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num [α] at h0
  have hα_int : ∀ i : Fin 2, α i ∈ interior (convexHull ℝ (Set.range p)) := fun i ↦ by
    have hmk : ∀ (w : Fin 3 → ℝ), (∀ j, 0 < w j) → ∑ j, w j = 1 →
        (∑ j : Fin 3, w j • p j = α i) → α i ∈ interior (convexHull ℝ (Set.range p)) :=
      fun w hp hs hc ↦ hc ▸ mem_interior_convexHull_of_pos_bary hdet hp hs
    fin_cases i
    · exact hmk ![10 / 15, 1 / 15, 4 / 15] (fun j ↦ by fin_cases j <;> norm_num)
        (by simp [Fin.sum_univ_three]; norm_num)
        (by ext j; fin_cases j <;> simp [p, α, Fin.sum_univ_three]; norm_num)
    · exact hmk ![1 / 15, 10 / 15, 4 / 15] (fun j ↦ by fin_cases j <;> norm_num)
        (by simp [Fin.sum_univ_three]; norm_num)
        (by ext j; fin_cases j <;> simp [p, α, Fin.sum_univ_three]; norm_num)
  let cfg : EnclosedConfig (EuclideanSpace ℝ (Fin 2)) (Fin 2) p := ⟨α, hα_inj, hα_int⟩
  refine ⟨p, cfg, hind, fun hgen ↦ ?_⟩; rw [isDelaunayGeneric_iff] at hgen
  let q : Finset (EuclideanSpace ℝ (Fin 2)) := {p 0, p 1, α 0, α 1}
  have hneq : ∀ (a : Fin 3) (i : Fin 2), a ≠ 2 → p a ≠ α i := fun a i ha h ↦ by
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) h
    fin_cases a <;> fin_cases i <;> first | exact absurd rfl ha | norm_num [p, α] at h1
  have hq4 : q.card = 4 := by
    dsimp only [q]
    rw [Finset.card_insert_of_notMem (by simp [hind.injective.ne (by decide : (0 : Fin 3) ≠ 1),
          hneq 0 0 (by decide), hneq 0 1 (by decide)]),
      Finset.card_insert_of_notMem (by simp [hneq 1 0 (by decide), hneq 1 1 (by decide)]),
      Finset.card_pair (hα_inj.ne (by decide))]
  have hqS : q ⊆ cfg.siteFinset := fun x hx ↦ by
    simp only [q, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [cfg.mem_siteFinset.mpr (Or.inl ⟨0, rfl⟩), cfg.mem_siteFinset.mpr (Or.inl ⟨1, rfl⟩),
      cfg.mem_siteFinset.mpr (Or.inr ⟨0, rfl⟩), cfg.mem_siteFinset.mpr (Or.inr ⟨1, rfl⟩)]
  have hd5 : ∀ x ∈ q, dist (0 : EuclideanSpace ℝ (Fin 2)) x = 5 := fun x hx ↦ by
    have hsq : dist (0 : EuclideanSpace ℝ (Fin 2)) x ^ 2 = 25 := by
      rw [planar_dist_sq]; simp only [q, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> norm_num [p, α]
    nlinarith [dist_nonneg (x := (0 : EuclideanSpace ℝ (Fin 2))) (y := x)]
  have hp2 : (5 : ℝ) < dist (0 : EuclideanSpace ℝ (Fin 2)) (p 2) := by
    have hsq : dist (0 : EuclideanSpace ℝ (Fin 2)) (p 2) ^ 2 = 225 := by
      rw [planar_dist_sq]; norm_num [p]
    nlinarith [dist_nonneg (x := (0 : EuclideanSpace ℝ (Fin 2))) (y := p 2)]
  refine hgen q ⟨hqS, hq4, 0, 5, by norm_num, hd5, isEmptyCircle_iff.mpr fun y hyS ↦ ?_⟩
  rcases cfg.mem_siteFinset.mp hyS with ⟨a, rfl⟩ | ⟨i, rfl⟩
  · fin_cases a
    · exact (hd5 _ (by simp [q])).ge
    · exact (hd5 _ (by simp [q])).ge
    · exact hp2.le
  · fin_cases i
    · exact (hd5 _ (by change α 0 ∈ q; simp [q])).ge
    · exact (hd5 _ (by change α 1 ∈ q; simp [q])).ge

/-- Regression witness: five cocircular sites on an empty circle fail `IsDelaunayGeneric`,
because deleting the strict `y ∉ q` condition via `IsEmptyCircle` detects every size-4 subset. -/
example : ¬ IsDelaunayGeneric
    ({ WithLp.toLp 2 ![(5 : ℝ), 0], WithLp.toLp 2 ![(0 : ℝ), 5], WithLp.toLp 2 ![(-5 : ℝ), 0],
       WithLp.toLp 2 ![(0 : ℝ), -5], WithLp.toLp 2 ![(3 : ℝ), 4] } :
      Finset (EuclideanSpace ℝ (Fin 2))) := by
  let a : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(5 : ℝ), 0]
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(0 : ℝ), 5]
  let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(-5 : ℝ), 0]
  let d : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(0 : ℝ), -5]
  let e : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(3 : ℝ), 4]
  let S : Finset (EuclideanSpace ℝ (Fin 2)) := {a, b, c, d, e}
  let q : Finset (EuclideanSpace ℝ (Fin 2)) := {a, b, c, d}
  have hdist : ∀ z : EuclideanSpace ℝ (Fin 2), z = a ∨ z = b ∨ z = c ∨ z = d ∨ z = e →
      dist (0 : EuclideanSpace ℝ (Fin 2)) z = 5 := fun z hz ↦ by
    have hsq : dist (0 : EuclideanSpace ℝ (Fin 2)) z ^ 2 = 25 := by
      rw [planar_dist_sq]
      rcases hz with rfl | rfl | rfl | rfl | rfl <;> norm_num [a, b, c, d, e]
    nlinarith [dist_nonneg (x := (0 : EuclideanSpace ℝ (Fin 2))) (y := z)]
  have hne : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;>
      have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z 0, z 1)) h <;>
      norm_num [a, b, c, d] at h0
  have hq4 : q.card = 4 := by
    dsimp only [q]
    rw [Finset.card_insert_of_notMem (by simp [hne.1, hne.2.1, hne.2.2.1]),
      Finset.card_insert_of_notMem (by simp [hne.2.2.2.1, hne.2.2.2.2.1]),
      Finset.card_pair hne.2.2.2.2.2]
  intro hgen
  rw [isDelaunayGeneric_iff] at hgen
  refine hgen q ⟨fun z hz ↦ ?_, hq4, 0, 5, by norm_num, fun z hz ↦ ?_,
    isEmptyCircle_iff.mpr fun z hz ↦ ?_⟩
  · simp only [q, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
    rcases hz with rfl | rfl | rfl | rfl <;> simp [a, b, c, d]
  · simp only [q, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact hdist _ (Or.inl rfl)
    · exact hdist _ (Or.inr (Or.inl rfl))
    · exact hdist _ (Or.inr (Or.inr (Or.inl rfl)))
    · exact hdist _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    exact (hdist z hz).ge

private lemma planarCross_ne_zero_of_dist_eq_three {a b d c : EuclideanSpace ℝ (Fin 2)} {R : ℝ}
    (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) (ha : dist c a = R) (hb : dist c b = R)
    (hd : dist c d = R) : planarCross (b - a) (d - a) ≠ 0 := by
  intro hcross; let u := b - a
  have hu : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hab.symm))
  let α : ℝ := inner ℝ (d - a) u / ‖u‖ ^ 2; let n : EuclideanSpace ℝ (Fin 2) := (d - a) - α • u
  have hnu : inner ℝ n u = 0 := by
    dsimp only [n, α]; rw [inner_sub_left, inner_smul_left, conj_trivial,
      real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hu.ne', sub_self]
  have hpn : planarCross u n = 0 := by
    dsimp only [n]
    rw [planarCross_sub_right, planarCross_smul_right, planarCross_self, hcross]; ring
  have hsq := planarCross_sq_add_inner_sq u n
  rw [hpn, (real_inner_comm n u).trans hnu] at hsq; norm_num at hsq
  exact not_sub_eq_smul_of_dist_eq_three hab had.symm hbd.symm ha hb hd α
    (sub_eq_zero.mp (hsq.resolve_left (sub_ne_zero.mpr hab.symm)))

private lemma center_eq_of_dist_eq_three {a b d c₁ c₂ : EuclideanSpace ℝ (Fin 2)} {R₁ R₂ : ℝ}
    (hcross : planarCross (b - a) (d - a) ≠ 0) (h1a : dist c₁ a = R₁) (h1b : dist c₁ b = R₁)
    (h1d : dist c₁ d = R₁) (h2a : dist c₂ a = R₂) (h2b : dist c₂ b = R₂)
    (h2d : dist c₂ d = R₂) : c₁ = c₂ := by
  have hd : ∀ (c x y : EuclideanSpace ℝ (Fin 2)) (R : ℝ), dist c x = R → dist c y = R →
      (c 0 - y 0) ^ 2 + (c 1 - y 1) ^ 2 = (c 0 - x 0) ^ 2 + (c 1 - x 1) ^ 2 :=
    fun c x y R hx hy ↦ by rw [← planar_dist_sq, ← planar_dist_sq, hx, hy]
  have h1ab := hd c₁ a b R₁ h1a h1b; have h1ad := hd c₁ a d R₁ h1a h1d
  have h2ab := hd c₂ a b R₂ h2a h2b; have h2ad := hd c₂ a d R₂ h2a h2d
  rw [planarCross_def] at hcross; simp only [PiLp.sub_apply] at hcross
  have h0 : 2 * ((b 0 - a 0) * (d 1 - a 1) - (b 1 - a 1) * (d 0 - a 0)) * (c₁ 0 - c₂ 0) = 0 := by
    linear_combination (d 1 - a 1) * (h2ab - h1ab) - (b 1 - a 1) * (h2ad - h1ad)
  have h1 : 2 * ((b 0 - a 0) * (d 1 - a 1) - (b 1 - a 1) * (d 0 - a 0)) * (c₁ 1 - c₂ 1) = 0 := by
    linear_combination (b 0 - a 0) * (h2ad - h1ad) - (d 0 - a 0) * (h2ab - h1ab)
  ext i; fin_cases i
  · exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (mul_ne_zero two_ne_zero hcross))
  · exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (mul_ne_zero two_ne_zero hcross))

private lemma interior_sphere_eq_empty (c : EuclideanSpace ℝ (Fin 2)) (R : ℝ) :
    interior (Metric.sphere c R) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]; intro x hx
  rcases Metric.isOpen_iff.mp isOpen_interior x hx with ⟨ε, hε, hball⟩
  have hx_sp : dist x c = R := Metric.mem_sphere.mp (interior_subset hx)
  by_cases hxc : x = c
  · subst hxc; let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    have hvn : ‖v‖ = 1 := by
      have : ‖v‖ ^ 2 = 1 := by rw [← dist_zero_right, planar_dist_sq]; simp [v]
      nlinarith [norm_nonneg v]
    have hyx : dist (x + (ε / 2) • v) x = ε / 2 := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hvn, mul_one,
        Real.norm_of_nonneg (by positivity)]
    have hy_sp : dist (x + (ε / 2) • v) x = R :=
      Metric.mem_sphere.mp (interior_subset (hball (by rw [Metric.mem_ball, hyx]; linarith)))
    rw [dist_self] at hx_sp; linarith
  · have hxn : 0 < ‖x - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxc)
    let t : ℝ := ε / (2 * ‖x - c‖); let y : EuclideanSpace ℝ (Fin 2) := x + t • (x - c)
    have hyx : dist y x = ε / 2 := by
      rw [dist_eq_norm, show y - x = t • (x - c) by dsimp only [y]; abel, norm_smul,
        Real.norm_of_nonneg (by positivity)]; dsimp only [t]; field_simp [hxn.ne']
    have hy_sp : dist y c = R :=
      Metric.mem_sphere.mp (interior_subset (hball (by rw [Metric.mem_ball, hyx]; linarith)))
    have hyc : dist y c = (1 + t) * ‖x - c‖ := by
      rw [dist_eq_norm, show y - c = (1 + t) • (x - c) by dsimp only [y]; module,
        norm_smul, Real.norm_of_nonneg (by positivity)]
    have h1 := dist_eq_norm x c
    have ht_pos : 0 < t * ‖x - c‖ := mul_pos (div_pos hε (by positivity)) hxn; nlinarith

private lemma open_sdiff_biUnion_nonempty {X : Type*} [TopologicalSpace X] {U : Set X}
    (hU_open : IsOpen U) (hU_ne : U.Nonempty) {ι : Type*} (s : Finset ι) (F : ι → Set X)
    (hF_closed : ∀ i ∈ s, IsClosed (F i)) (hF_int : ∀ i ∈ s, interior (F i) = ∅) :
    IsOpen (U \ ⋃ i ∈ s, F i) ∧ (U \ ⋃ i ∈ s, F i).Nonempty := by
  classical
  induction s using Finset.induction with
  | empty => simpa using ⟨hU_open, hU_ne⟩
  | @insert i s _ ih =>
    rcases ih (fun j hj ↦ hF_closed j (Finset.mem_insert_of_mem hj))
      (fun j hj ↦ hF_int j (Finset.mem_insert_of_mem hj)) with ⟨ho, hne⟩
    rw [show U \ ⋃ j ∈ insert i s, F j = (U \ ⋃ j ∈ s, F j) \ F i by
      ext x; simp [Finset.mem_insert]; tauto]
    refine ⟨ho.sdiff (hF_closed i (Finset.mem_insert_self i s)), ?_⟩
    by_contra h_emp; rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at h_emp
    obtain ⟨x, hx⟩ := hne
    exact (hF_int i (Finset.mem_insert_self i s) ▸ interior_maximal h_emp ho) hx

/-- For every non-collinear outer triangle `p` in `ℝ²` and every `n : ℕ`, there exists an
`n`-point enclosed configuration `cfg` whose site set `cfg.siteFinset` is Delaunay-generic. -/
theorem EnclosedConfig.exists_isDelaunayGeneric
    (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) (hind : AffineIndependent ℝ p) (n : ℕ) :
    ∃ cfg : EnclosedConfig (EuclideanSpace ℝ (Fin 2)) (Fin n) p,
      IsDelaunayGeneric cfg.siteFinset := by
  classical
  induction n with
  | zero => exact ⟨⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩,
      EnclosedConfig.isDelaunayGeneric_of_card_le_one hind (by simp) _⟩
  | succ n ih =>
    rcases ih with ⟨cfg, hgen⟩
    have hdet : planarCross (p 1 - p 0) (p 2 - p 0) ≠ 0 :=
      (planarCross_ne_zero_iff_affineIndependent (p 0) (p 1) (p 2)).mpr
        ((by ext i; fin_cases i <;> rfl : ![p 0, p 1, p 2] = p) ▸ hind)
    have hU_ne : (interior (convexHull ℝ (Set.range p))).Nonempty :=
      ⟨∑ i : Fin 3, (1 / 3 : ℝ) • p i,
        mem_interior_convexHull_of_pos_bary hdet (fun _ ↦ by norm_num) (by norm_num)⟩
    have h1 := open_sdiff_biUnion_nonempty isOpen_interior hU_ne cfg.siteFinset
      (fun y ↦ ({y} : Set (EuclideanSpace ℝ (Fin 2)))) (fun _ _ ↦ isClosed_singleton)
      (fun y _ ↦ (by ext z; simp : ({y} : Set (EuclideanSpace ℝ (Fin 2))) =
        Metric.sphere y 0) ▸ interior_sphere_eq_empty y 0)
    let C : Finset (EuclideanSpace ℝ (Fin 2)) → Set (EuclideanSpace ℝ (Fin 2)) := fun t ↦
      {z | ∃ (c : EuclideanSpace ℝ (Fin 2)) (R : ℝ),
        0 < R ∧ (∀ y ∈ t, dist c y = R) ∧ dist c z = R}
    have hC_prop : ∀ t ∈ cfg.siteFinset.powersetCard 3, IsClosed (C t) ∧ interior (C t) = ∅ := by
      intro t ht
      by_cases hex : ∃ (c₀ : EuclideanSpace ℝ (Fin 2)) (R₀ : ℝ), 0 < R₀ ∧ ∀ y ∈ t, dist c₀ y = R₀
      · rcases hex with ⟨c₀, R₀, hR₀, hc₀⟩
        rw [show C t = Metric.sphere c₀ R₀ by
          ext z; constructor
          · rintro ⟨c, R, -, hc, hcz⟩
            rcases Finset.card_eq_three.mp (Finset.mem_powersetCard.mp ht).2 with
              ⟨a, b, d, hab, had, hbd, rfl⟩
            have hcross := planarCross_ne_zero_of_dist_eq_three hab had hbd
              (hc₀ a (by simp)) (hc₀ b (by simp)) (hc₀ d (by simp))
            have hceq := center_eq_of_dist_eq_three hcross (hc a (by simp)) (hc b (by simp))
              (hc d (by simp)) (hc₀ a (by simp)) (hc₀ b (by simp)) (hc₀ d (by simp))
            rw [Metric.mem_sphere, dist_comm, ← hceq,
              ← (by rw [← hc a (by simp), hceq, hc₀ a (by simp)] : R = R₀), hcz]
          · intro hz; exact ⟨c₀, R₀, hR₀, hc₀, by rw [dist_comm]; exact Metric.mem_sphere.mp hz⟩]
        exact ⟨Metric.isClosed_sphere, interior_sphere_eq_empty c₀ R₀⟩
      · rw [show C t = ∅ from Set.eq_empty_iff_forall_notMem.mpr fun z ⟨c, R, hR, hc, _⟩ ↦
          hex ⟨c, R, hR, hc⟩]
        exact ⟨isClosed_empty, interior_empty⟩
    obtain ⟨x, hx1, hx2⟩ := (open_sdiff_biUnion_nonempty h1.1 h1.2 (cfg.siteFinset.powersetCard 3) C
      (fun t ht ↦ (hC_prop t ht).1) (fun t ht ↦ (hC_prop t ht).2)).2
    simp only [Set.mem_sdiff, Set.mem_iUnion, exists_prop, not_exists, not_and] at hx1 hx2
    have hx_not : ∀ i : Fin n, cfg i ≠ x := fun i heq ↦
      hx1.2 (cfg i) (cfg.mem_siteFinset.mpr (Or.inr ⟨i, rfl⟩)) (by simp [heq])
    let cfg' : EnclosedConfig (EuclideanSpace ℝ (Fin 2)) (Fin (n + 1)) p :=
      { toFun := fun i ↦ if h : i.1 < n then cfg ⟨i.1, h⟩ else x
        inj' := fun i j hij ↦ by
          change (if h : i.1 < n then cfg ⟨i.1, h⟩ else x) =
            (if h : j.1 < n then cfg ⟨j.1, h⟩ else x) at hij
          split_ifs at hij with hi hj
          exacts [Fin.ext (congrArg (Fin.val : Fin n → ℕ) (cfg.injective hij)),
            absurd hij (hx_not _), absurd hij.symm (hx_not _), Fin.ext (by omega)]
        mem_interior' := fun i ↦ by split_ifs <;> first | exact cfg.mem_interior _ | exact hx1.1 }
    have hS' : cfg'.siteFinset = insert x cfg.siteFinset := by
      ext y; simp only [EnclosedConfig.mem_siteFinset, Finset.mem_insert]
      suffices (∃ i : Fin (n + 1), cfg' i = y) ↔ y = x ∨ ∃ j : Fin n, cfg j = y by tauto
      refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun hy ↦ ?_⟩
      · change (if h : i.1 < n then cfg ⟨i.1, h⟩ else x) = y at hi
        split_ifs at hi with h <;> first | exact Or.inr ⟨⟨i.1, h⟩, hi⟩ | exact Or.inl hi.symm
      · rcases hy with hyx | ⟨j, hj⟩
        · exact ⟨Fin.last n, by change (if h : (Fin.last n).1 < n then _ else x) = _; simp [hyx]⟩
        · exact ⟨j.castSucc, by
            change (if h : j.castSucc.1 < n then cfg ⟨j.castSucc.1, h⟩ else x) = _
            simp [j.isLt, hj]⟩
    refine ⟨cfg', isDelaunayGeneric_iff.mpr fun q ⟨hqS, hq4, c, R, hR, hqc, hemp⟩ ↦ ?_⟩
    rw [hS'] at hqS hemp
    by_cases hxq : x ∈ q
    · exact hx2 (q.erase x) (Finset.mem_powersetCard.mpr ⟨fun y hy ↦ (Finset.mem_insert.mp
        (hqS (Finset.erase_subset _ _ hy))).resolve_left (Finset.mem_erase.mp hy).1,
        by rw [Finset.card_erase_of_mem hxq, hq4]⟩)
        ⟨c, R, hR, fun y hy ↦ hqc y (Finset.erase_subset _ _ hy), hqc x hxq⟩
    · exact (isDelaunayGeneric_iff.mp hgen) q ⟨fun y hy ↦ (Finset.mem_insert.mp
        (hqS hy)).resolve_left fun heq ↦ hxq (heq ▸ hy), hq4, c, R, hR, hqc,
        hemp.anti_sites (Finset.subset_insert x cfg.siteFinset)⟩

end EnclosedConfigurations

end PaperLib.EuclideanGeometry
