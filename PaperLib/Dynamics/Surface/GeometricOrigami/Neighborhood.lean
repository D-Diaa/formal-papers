/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Surface.GeometricOrigami.Complement
public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.SurfaceTopology.Defs

import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Thickened Regular Core Neighborhood of Origamis

Constructs the closed regular neighborhood `O.coreNeighborhood hconn` of the core skeleton
`O.coreSkeleton hconn` on the equilateral surface `O.Surface hconn`, proves that it is a compact
topological $2$-manifold with boundary (`TopologicalSpace.IsSurfaceWithBoundary`), identifies its
intrinsic manifold boundary (`TopologicalSpace.manifoldBoundary2`) with the pairwise disjoint union
of boundary circles `O.coreNeighborhoodBoundary hconn v ≃ₜ Circle`, and records non-vacuity
witnesses on `Origami.trivial` and `fiveSquareGenusThree`, all proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Dynamics.Origami.coreNeighborhood`: thickened regular neighborhood of the horizontal and
  vertical core curves on `O.Surface hconn`.
* `Dynamics.Origami.coreNeighborhoodBoundary`: $v$-th boundary circle of
  `O.coreNeighborhood hconn` at $L^\infty$-radius `1 / 2` in `O.vertexOpenDisc hconn v`.
* `Dynamics.Origami.coreNeighborhoodBoundaryEquivCircle`: explicit radial homeomorphism
  `O.coreNeighborhoodBoundary hconn v ≃ₜ Circle`.

## Main results

* `Dynamics.Origami.mem_coreNeighborhood_iff_squareMap`,
  `Dynamics.Origami.isClosed_coreNeighborhood`, `Dynamics.Origami.isCompact_coreNeighborhood`,
  `Dynamics.Origami.coreSkeleton_subset_coreNeighborhood`: square-coordinate membership, closedness,
  compactness, and inclusion of `O.coreSkeleton hconn`.
* `Dynamics.Origami.mem_coreNeighborhoodBoundary_iff`,
  `Dynamics.Origami.pairwise_disjoint_coreNeighborhoodBoundary`: square-coordinate boundary
  criterion and pairwise disjointness across vertices.
* `Dynamics.Origami.isSurfaceWithBoundary_coreNeighborhood`,
  `Dynamics.Origami.manifoldBoundary2_coreNeighborhood`: topological $2$-manifold-with-boundary
  structure and identification of `TopologicalSpace.manifoldBoundary2` with
  `⋃ v, O.coreNeighborhoodBoundary hconn v`.
* `Dynamics.Origami.witness_trivial`, `Dynamics.Origami.witness_fiveSquareGenusThree`: concrete
  non-vacuity witnesses on the $1$-square torus and a $5$-square genus-$3$ single-vertex origami.

## References

* M. W. Hirsch, *Differential Topology*, Graduate Texts in Mathematics, vol. 33, Springer, 1976,
  `doi:10.1007/978-1-4684-9449-5`.
* G. E. Bredon, *Topology and Geometry*, Graduate Texts in Mathematics, vol. 139, Springer, 1993,
  `doi:10.1007/978-1-4757-6848-0`.
* S. K. Lando and A. K. Zvonkin, *Graphs on Surfaces and Their Applications*, Encyclopaedia of
  Mathematical Sciences, vol. 141, Springer, 2004, `doi:10.1007/978-3-540-38361-1`.

## Tags

origami, square-tiled surface, core skeleton, regular neighborhood, manifold with boundary
-/

public section

noncomputable section

open Complex Real Set Topology
open scoped unitInterval

namespace Dynamics
namespace Origami

/-! ### 1. Thickened Regular Core Neighborhood -/

section CoreNeighborhood

private lemma cos_two_pi_eq_neg_cos_abs (x : ℝ) :
    Real.cos (2 * Real.pi * x) = -Real.cos (2 * Real.pi * |x - 1 / 2|) := by
  have hshift : 2 * Real.pi * x = 2 * Real.pi * (x - 1 / 2) + Real.pi := by ring
  rw [hshift, Real.cos_add_pi, ← Real.cos_abs (2 * Real.pi * (x - 1 / 2)),
    abs_mul, abs_of_pos Real.two_pi_pos]

private lemma cos_two_pi_le_zero_iff {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.cos (2 * Real.pi * x) ≤ 0 ↔ |x - 1 / 2| ≤ 1 / 4 := by
  have hpi := Real.pi_pos
  have ha : |x - 1 / 2| ∈ Set.Icc (0 : ℝ) (1 / 2) :=
    ⟨abs_nonneg _, abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩⟩
  have hmem : 2 * Real.pi * |x - 1 / 2| ∈ Set.Icc 0 Real.pi :=
    ⟨by nlinarith [ha.1], by nlinarith [ha.2]⟩
  have hpi2 : Real.pi / 2 ∈ Set.Icc 0 Real.pi := ⟨by linarith, by linarith⟩
  rw [cos_two_pi_eq_neg_cos_abs, neg_nonpos, ← Real.cos_pi_div_two]
  rw [Real.strictAntiOn_cos.le_iff_ge hpi2 hmem]
  constructor <;> intro h <;> nlinarith

private lemma cos_two_pi_lt_zero_iff {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.cos (2 * Real.pi * x) < 0 ↔ |x - 1 / 2| < 1 / 4 := by
  have hpi := Real.pi_pos
  have ha : |x - 1 / 2| ∈ Set.Icc (0 : ℝ) (1 / 2) :=
    ⟨abs_nonneg _, abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩⟩
  have hmem : 2 * Real.pi * |x - 1 / 2| ∈ Set.Icc 0 Real.pi :=
    ⟨by nlinarith [ha.1], by nlinarith [ha.2]⟩
  have hpi2 : Real.pi / 2 ∈ Set.Icc 0 Real.pi := ⟨by linarith, by linarith⟩
  rw [cos_two_pi_eq_neg_cos_abs, neg_lt_zero, ← Real.cos_pi_div_two]
  rw [Real.strictAntiOn_cos.lt_iff_gt hpi2 hmem]
  constructor <;> intro h <;> nlinarith

private lemma circle_exp_re (θ : ℝ) : (Circle.exp θ : ℂ).re = Real.cos θ := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]

variable {Sq : Type} [Fintype Sq] [DecidableEq Sq]

/-- Thickened regular neighborhood of the horizontal and vertical core curves on
`O.Surface hconn`. -/
@[expose] def coreNeighborhood (O : Origami Sq) (hconn : O.IsConnected) : Set (O.Surface hconn) :=
  {p | (O.horizCircleProj hconn p : ℂ).re ≤ 0 ∨ (O.vertCircleProj hconn p : ℂ).re ≤ 0}

/-- Definitional formula for `O.coreNeighborhood hconn`. -/
lemma coreNeighborhood_def (O : Origami Sq) (hconn : O.IsConnected) :
    O.coreNeighborhood hconn =
      {p | (O.horizCircleProj hconn p : ℂ).re ≤ 0 ∨ (O.vertCircleProj hconn p : ℂ).re ≤ 0} := rfl

/-- Membership characterization for `O.coreNeighborhood hconn`. -/
@[simp, grind =]
lemma mem_coreNeighborhood_iff (O : Origami Sq) (hconn : O.IsConnected) (p : O.Surface hconn) :
    p ∈ O.coreNeighborhood hconn ↔
      (O.horizCircleProj hconn p : ℂ).re ≤ 0 ∨ (O.vertCircleProj hconn p : ℂ).re ≤ 0 := Iff.rfl

/-- Square-coordinate characterization of `O.coreNeighborhood hconn`. -/
lemma mem_coreNeighborhood_iff_squareMap (O : Origami Sq) (hconn : O.IsConnected) (s : Sq)
    (u v : I) :
    O.squareMap hconn s (u, v) ∈ O.coreNeighborhood hconn ↔
      |(u : ℝ) - 1 / 2| ≤ 1 / 4 ∨ |(v : ℝ) - 1 / 2| ≤ 1 / 4 := by
  rw [mem_coreNeighborhood_iff, O.horizCircleProj_squareMap, O.vertCircleProj_squareMap,
    circle_exp_re, circle_exp_re, cos_two_pi_le_zero_iff u.2.1 u.2.2,
    cos_two_pi_le_zero_iff v.2.1 v.2.2]

/-- `O.coreNeighborhood hconn` is closed in `O.Surface hconn`. -/
theorem isClosed_coreNeighborhood (O : Origami Sq) (hconn : O.IsConnected) :
    IsClosed (O.coreNeighborhood hconn) := by
  have hcl : IsClosed {z : Circle | (z : ℂ).re ≤ 0} :=
    isClosed_le (Complex.continuous_re.comp continuous_subtype_val) continuous_const
  exact (hcl.preimage (O.horizCircleProj hconn).continuous).union
    (hcl.preimage (O.vertCircleProj hconn).continuous)

/-- `O.coreNeighborhood hconn` is compact. -/
theorem isCompact_coreNeighborhood (O : Origami Sq) (hconn : O.IsConnected) :
    IsCompact (O.coreNeighborhood hconn) :=
  (O.isClosed_coreNeighborhood hconn).isCompact

/-- `O.coreSkeleton hconn ⊆ O.coreNeighborhood hconn`. -/
theorem coreSkeleton_subset_coreNeighborhood (O : Origami Sq) (hconn : O.IsConnected) :
    O.coreSkeleton hconn ⊆ O.coreNeighborhood hconn := fun p hp ↦ by
  rw [mem_coreSkeleton_iff] at hp; rw [mem_coreNeighborhood_iff]
  rcases hp with h | h <;> [left; right] <;> simp [h]

/-- The `v`-th boundary circle of `O.coreNeighborhood hconn` at $L^\infty$-radius `1 / 2` in
`O.vertexOpenDisc hconn v`. -/
@[expose] def coreNeighborhoodBoundary (O : Origami Sq) (hconn : O.IsConnected)
    (v : O.Vertices) : Set (O.coreNeighborhood hconn) :=
  {p | ∃ hp : p.1 ∈ O.vertexOpenDisc hconn v,
    ‖((O.vertexOpenDiscHomeomorphBall hconn v ⟨p.1, hp⟩ : Metric.ball (0 : ℂ) 1) : ℂ)‖ = 1 / 2}

/-- Definitional formula for `O.coreNeighborhoodBoundary hconn v`. -/
lemma coreNeighborhoodBoundary_def (O : Origami Sq) (hconn : O.IsConnected) (v : O.Vertices) :
    O.coreNeighborhoodBoundary hconn v =
      {p | ∃ hp : p.1 ∈ O.vertexOpenDisc hconn v,
        ‖((O.vertexOpenDiscHomeomorphBall hconn v ⟨p.1, hp⟩ :
          Metric.ball (0 : ℂ) 1) : ℂ)‖ = 1 / 2} := rfl

/-- Norm characterization of `O.coreNeighborhoodBoundary hconn v`. -/
@[simp, grind =]
lemma mem_coreNeighborhoodBoundary_iff_norm (O : Origami Sq) (hconn : O.IsConnected)
    (v : O.Vertices) (p : O.coreNeighborhood hconn) :
    p ∈ O.coreNeighborhoodBoundary hconn v ↔
      ∃ hp : p.1 ∈ O.vertexOpenDisc hconn v,
        ‖((O.vertexOpenDiscHomeomorphBall hconn v ⟨p.1, hp⟩ :
          Metric.ball (0 : ℂ) 1) : ℂ)‖ = 1 / 2 := Iff.rfl

/-- Square-coordinate characterization of `O.coreNeighborhoodBoundary hconn v`. -/
lemma mem_coreNeighborhoodBoundary_iff (O : Origami Sq) (hconn : O.IsConnected)
    (v : O.Vertices) (s : Sq) (u v' : I)
    (hp : O.squareMap hconn s (u, v') ∈ O.coreNeighborhood hconn) :
    ⟨O.squareMap hconn s (u, v'), hp⟩ ∈ O.coreNeighborhoodBoundary hconn v ↔
      O.squareMap hconn s (u, v') ∈ O.vertexOpenDisc hconn v ∧
        min |(u : ℝ) - 1 / 2| |(v' : ℝ) - 1 / 2| = 1 / 4 := by
  rw [mem_coreNeighborhoodBoundary_iff_norm]
  refine ⟨fun ⟨hv, hn⟩ ↦ ⟨hv, by
    rw [O.norm_vertexOpenDiscHomeomorphBall_squareMap hconn v hv] at hn; linarith⟩,
    fun ⟨hv, hm⟩ ↦ ⟨hv, by
      rw [O.norm_vertexOpenDiscHomeomorphBall_squareMap hconn v hv, hm]; norm_num⟩⟩

/-- The boundary circles `O.coreNeighborhoodBoundary hconn v` are pairwise disjoint. -/
theorem pairwise_disjoint_coreNeighborhoodBoundary (O : Origami Sq) (hconn : O.IsConnected) :
    Pairwise (Function.onFun Disjoint (O.coreNeighborhoodBoundary hconn)) := by
  intro v₁ v₂ hne; rw [Function.onFun, disjoint_left]
  rintro p ⟨hp₁, -⟩ ⟨hp₂, -⟩; exact (O.pairwise_disjoint_vertexOpenDisc hconn hne).le_bot ⟨hp₁, hp₂⟩

private lemma norm_ball_ge_half_iff_mem_coreNeighborhood (O : Origami Sq) (hconn : O.IsConnected)
    (v : O.Vertices) (q : O.vertexOpenDisc hconn v) :
    1 / 2 ≤ ‖((O.vertexOpenDiscHomeomorphBall hconn v q : Metric.ball (0 : ℂ) 1) : ℂ)‖ ↔
      q.1 ∈ O.coreNeighborhood hconn := by
  obtain ⟨s, ⟨u, v'⟩, hs⟩ := O.squareMap_surjective hconn q.1
  have hpv : O.squareMap hconn s (u, v') ∈ O.vertexOpenDisc hconn v := hs.symm ▸ q.2
  have hq : q = ⟨O.squareMap hconn s (u, v'), hpv⟩ := Subtype.ext hs.symm
  have hn : ‖((O.vertexOpenDiscHomeomorphBall hconn v q : Metric.ball (0 : ℂ) 1) : ℂ)‖ =
      1 - 2 * min |(u : ℝ) - 1 / 2| |(v' : ℝ) - 1 / 2| := by
    rw [hq]; exact O.norm_vertexOpenDiscHomeomorphBall_squareMap hconn v hpv
  rw [hn, ← hs, O.mem_coreNeighborhood_iff_squareMap]
  rw [show (1 / 2 : ℝ) ≤ 1 - 2 * min |(u : ℝ) - 1 / 2| |(v' : ℝ) - 1 / 2| ↔
    min |(u : ℝ) - 1 / 2| |(v' : ℝ) - 1 / 2| ≤ 1 / 4 by constructor <;> intro <;> linarith]
  exact min_le_iff

private def halfCirclePoint (w : Circle) : Metric.ball (0 : ℂ) 1 :=
  ⟨(1 / 2 : ℝ) • (w : ℂ), by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by norm_num),
      Circle.norm_coe]
    norm_num⟩

/-- Every boundary component `O.coreNeighborhoodBoundary hconn v` is homeomorphic to `Circle`. -/
def coreNeighborhoodBoundaryEquivCircle (O : Origami Sq) (hconn : O.IsConnected)
    (v : O.Vertices) : O.coreNeighborhoodBoundary hconn v ≃ₜ Circle where
  toFun p :=
    ⟨(2 : ℝ) • ((O.vertexOpenDiscHomeomorphBall hconn v ⟨p.1.1, p.2.1⟩ :
        Metric.ball (0 : ℂ) 1) : ℂ),
      show _ ∈ Metric.sphere (0 : ℂ) 1 from mem_sphere_zero_iff_norm.2 (by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num), p.2.2]; norm_num)⟩
  invFun w :=
    let Φ := O.vertexOpenDiscHomeomorphBall hconn v
    let z := halfCirclePoint w
    have hnorm : ‖(z : ℂ)‖ = 1 / 2 := by
      simp [z, halfCirclePoint, Circle.norm_coe]
    have hmem := (norm_ball_ge_half_iff_mem_coreNeighborhood O hconn v (Φ.symm z)).mp (by
      rw [Φ.apply_symm_apply, hnorm])
    ⟨⟨(Φ.symm z).1, hmem⟩, (Φ.symm z).2, by rw [Φ.apply_symm_apply, hnorm]⟩
  left_inv p := Subtype.ext <| Subtype.ext <| by
    let Φ := O.vertexOpenDiscHomeomorphBall hconn v
    have hz : halfCirclePoint ⟨(2 : ℝ) • ((Φ ⟨p.1.1, p.2.1⟩ : Metric.ball (0 : ℂ) 1) : ℂ),
        mem_sphere_zero_iff_norm.2 (by
          rw [norm_smul, Real.norm_of_nonneg (by norm_num), p.2.2]; norm_num)⟩ =
        Φ ⟨p.1.1, p.2.1⟩ := by
      apply Subtype.ext
      dsimp only [halfCirclePoint]
      rw [smul_smul]; norm_num
    change (Φ.symm (halfCirclePoint _)).1 = p.1.1
    rw [hz]
    exact congrArg Subtype.val (Φ.symm_apply_apply _)
  right_inv w := Subtype.ext <| by
    let Φ := O.vertexOpenDiscHomeomorphBall hconn v
    change (2 : ℝ) • ((Φ (Φ.symm (halfCirclePoint w)) : Metric.ball (0 : ℂ) 1) : ℂ) = (w : ℂ)
    rw [Φ.apply_symm_apply]
    dsimp only [halfCirclePoint]
    rw [smul_smul]; norm_num
  continuous_toFun := continuous_induced_rng.2 <|
    (continuous_const (y := (2 : ℝ))).smul <| continuous_subtype_val.comp <|
      (O.vertexOpenDiscHomeomorphBall hconn v).continuous.comp <| Continuous.subtype_mk
        (continuous_subtype_val.comp continuous_subtype_val) _
  continuous_invFun := Continuous.subtype_mk (Continuous.subtype_mk (continuous_subtype_val.comp
    ((O.vertexOpenDiscHomeomorphBall hconn v).symm.continuous.comp (Continuous.subtype_mk
      ((continuous_const (y := (1 / 2 : ℝ))).smul continuous_subtype_val) _))) _) _

omit [Fintype Sq] [DecidableEq Sq] in
private def circleChart (w₀ : Circle) : OpenPartialHomeomorph Circle ℝ :=
  (chartAt (EuclideanSpace ℝ (Fin 1)) w₀).transHomeomorph
    ((EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans (Homeomorph.funUnique (Fin 1) ℝ))

omit [Fintype Sq] [DecidableEq Sq] in
private def openPosShiftToIci (c : ℝ) : OpenPartialHomeomorph ℝ (Set.Ici (0 : ℝ)) :=
  let e : Set.Ioi c ≃ₜ {y : Set.Ici (0 : ℝ) | 0 < (y : ℝ)} :=
    { toFun := fun x ↦ ⟨⟨x.1 - c, sub_nonneg.mpr x.2.le⟩, sub_pos.mpr x.2⟩
      invFun := fun y ↦ ⟨(y.1 : ℝ) + c, by
        have hy : (0 : ℝ) < (y.1 : ℝ) := y.2; change c < (y.1 : ℝ) + c; linarith⟩
      left_inv := fun x ↦ Subtype.ext (by ring)
      right_inv := fun y ↦ Subtype.ext (Subtype.ext (by ring))
      continuous_toFun := Continuous.subtype_mk (Continuous.subtype_mk
        (continuous_subtype_val.sub continuous_const) _) _
      continuous_invFun := Continuous.subtype_mk
        ((continuous_subtype_val.comp continuous_subtype_val).add continuous_const) _ }
  have _ : Nonempty (Set.Ioi c) := ⟨⟨c + 1, by change c < c + 1; linarith⟩⟩
  have _ : Nonempty {y : Set.Ici (0 : ℝ) | 0 < (y : ℝ)} :=
    ⟨e ⟨c + 1, by change c < c + 1; linarith⟩⟩
  have hopen : IsOpen {y : Set.Ici (0 : ℝ) | 0 < (y : ℝ)} :=
    isOpen_lt continuous_const continuous_subtype_val
  ((isOpen_Ioi.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val).symm.transHomeomorph
    e).trans (hopen.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val)

omit [Fintype Sq] [DecidableEq Sq] in
private def icoToIciChart : OpenPartialHomeomorph (Set.Ico (1 / 2 : ℝ) 1) (Set.Ici (0 : ℝ)) :=
  let e : Set.Ico (1 / 2 : ℝ) 1 ≃ₜ {y : Set.Ici (0 : ℝ) | (y : ℝ) < 1 / 2} :=
    { toFun := fun r ↦ ⟨⟨(r : ℝ) - 1 / 2, sub_nonneg.mpr r.2.1⟩, by
        have hr : (r : ℝ) < 1 := r.2.2; change (r : ℝ) - 1 / 2 < 1 / 2; linarith⟩
      invFun := fun y ↦ ⟨(y.1 : ℝ) + 1 / 2,
        by have hy0 : (0 : ℝ) ≤ (y.1 : ℝ) := y.1.2; linarith,
        by have hy1 : (y.1 : ℝ) < 1 / 2 := y.2; linarith⟩
      left_inv := fun r ↦ Subtype.ext (by ring)
      right_inv := fun y ↦ Subtype.ext (Subtype.ext (by ring))
      continuous_toFun := Continuous.subtype_mk (Continuous.subtype_mk
        (continuous_subtype_val.sub continuous_const) fun r ↦ sub_nonneg.mpr r.2.1)
        fun r ↦ show ((r : ℝ) - 1 / 2) < 1 / 2 by linarith [r.2.2]
      continuous_invFun := Continuous.subtype_mk
        ((continuous_subtype_val.comp continuous_subtype_val).add continuous_const) _ }
  have _ : Nonempty {y : Set.Ici (0 : ℝ) | (y : ℝ) < 1 / 2} := ⟨e ⟨1 / 2, le_rfl, by norm_num⟩⟩
  have hopen : IsOpen {y : Set.Ici (0 : ℝ) | (y : ℝ) < 1 / 2} :=
    isOpen_lt continuous_subtype_val continuous_const
  e.toOpenPartialHomeomorph.trans
    (hopen.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val)

omit [Fintype Sq] [DecidableEq Sq] in
private lemma mem_openPosShiftToIci_source {c x : ℝ} (hx : c < x) :
    x ∈ (openPosShiftToIci c).source := by
  dsimp only [openPosShiftToIci]
  have _ : Nonempty (Set.Ioi c) := ⟨⟨x, hx⟩⟩
  rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.transHomeomorph_source,
    OpenPartialHomeomorph.symm_source,
    Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]
  refine ⟨⟨⟨x, hx⟩, rfl⟩, ?_⟩
  rw [Set.mem_preimage, Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source]
  exact Set.mem_univ _

omit [Fintype Sq] [DecidableEq Sq] in
private def icoToIooChart : OpenPartialHomeomorph (Set.Ico (1 / 2 : ℝ) 1) ℝ :=
  let S : Set (Set.Ico (1 / 2 : ℝ) 1) := {r | 1 / 2 < (r : ℝ)}
  have hS : IsOpen S := isOpen_lt continuous_const continuous_subtype_val
  let e : S ≃ₜ Set.Ioo (1 / 2 : ℝ) 1 :=
    { toFun := fun r ↦ ⟨r.1.1, r.2, r.1.2.2⟩
      invFun := fun r ↦ ⟨⟨r.1, r.2.1.le, r.2.2⟩, r.2.1⟩
      left_inv := fun r ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun r ↦ Subtype.ext rfl
      continuous_toFun := Continuous.subtype_mk
        (continuous_subtype_val.comp continuous_subtype_val) _
      continuous_invFun :=
        Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _ }
  have _ : Nonempty S :=
    ⟨⟨⟨3 / 4, by norm_num, by norm_num⟩, by change (1 / 2 : ℝ) < 3 / 4; norm_num⟩⟩
  have _ : Nonempty (Set.Ioo (1 / 2 : ℝ) 1) := ⟨⟨3 / 4, by norm_num, by norm_num⟩⟩
  ((hS.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val).symm.transHomeomorph
    e).trans (isOpen_Ioo.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val)

omit [Fintype Sq] [DecidableEq Sq] in
private lemma mem_icoToIooChart_source {r : Set.Ico (1 / 2 : ℝ) 1} (hr : 1 / 2 < (r : ℝ)) :
    r ∈ icoToIooChart.source := by
  dsimp only [icoToIooChart]
  rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.transHomeomorph_source,
    OpenPartialHomeomorph.symm_source,
    Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]
  refine ⟨⟨⟨r, hr⟩, rfl⟩, ?_⟩
  rw [Set.mem_preimage, Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source]
  exact Set.mem_univ _

omit [Fintype Sq] [DecidableEq Sq] in
private lemma exists_planeChart_of_homeo {X : Type*} [TopologicalSpace X] {U : Set X}
    (hU : IsOpen U) {a b : ℝ} (hab : a < b) (e : U ≃ₜ Circle × Set.Ioo a b) {x : X}
    (hx : x ∈ U) : ∃ ψ : OpenPartialHomeomorph X (ℝ × ℝ), x ∈ ψ.source := by
  have _ : Nonempty U := ⟨⟨x, hx⟩⟩
  have _ : Nonempty (Set.Ioo a b) := ⟨⟨(a + b) / 2, by linarith, by linarith⟩⟩
  let w₀ := (e ⟨x, hx⟩).1
  let ψU := hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val
  let φU := ψU.symm.transHomeomorph e
  have hxφU : x ∈ φU.source := by
    rw [OpenPartialHomeomorph.transHomeomorph_source, OpenPartialHomeomorph.symm_source,
      Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]
    exact ⟨⟨x, hx⟩, rfl⟩
  have hφUx : φU x = e ⟨x, hx⟩ := by
    change e (ψU.symm (Subtype.val (⟨x, hx⟩ : U))) = e ⟨x, hx⟩
    rw [hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_left_inv]
  let φC := (circleChart w₀).prod
    ((isOpen_Ioo (a := a) (b := b)).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val)
  refine ⟨φU.trans φC, ⟨hxφU, ?_, Set.mem_univ _⟩⟩
  rw [OpenPartialHomeomorph.symm_symm, hφUx]
  exact mem_chart_source (EuclideanSpace ℝ (Fin 1)) w₀

private lemma exists_planeChart_of_bicollar (O : Origami Sq) (hconn : O.IsConnected)
    {C : Set (O.Surface hconn)} (b : TopologicalSpace.TransverseBicollar C) (φ : Circle ≃ₜ C)
    (hsub : b.interior ⊆ O.coreNeighborhood hconn) {p : O.coreNeighborhood hconn}
    (hp : p.1 ∈ b.interior) :
    ∃ ψ : OpenPartialHomeomorph (O.coreNeighborhood hconn) (ℝ × ℝ), p ∈ ψ.source := by
  let U : Set (O.coreNeighborhood hconn) := Subtype.val ⁻¹' b.interior
  have hU : IsOpen U := b.isOpen_interior'.preimage continuous_subtype_val
  let f : Circle × Set.Ioo (0 : ℝ) 1 → U := fun q ↦
    ⟨⟨b (φ q.1, ⟨q.2.1, q.2.2.1.le, q.2.2.2.le⟩),
      hsub (b.mem_interior_iff.mpr ⟨_, _, ⟨q.2.2.1, q.2.2.2⟩, rfl⟩)⟩,
      b.mem_interior_iff.mpr ⟨_, _, ⟨q.2.2.1, q.2.2.2⟩, rfl⟩⟩
  have hIoo : Topology.IsEmbedding
      (fun t : Set.Ioo (0 : ℝ) 1 ↦ (⟨t.1, t.2.1.le, t.2.2.le⟩ : I)) :=
    Topology.IsEmbedding.subtypeVal.of_comp_iff.mp Topology.IsEmbedding.subtypeVal
  have hf_emb : Topology.IsEmbedding f :=
    (Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal).of_comp_iff.mp
      (b.isClosedEmbedding.isEmbedding.comp (φ.isEmbedding.prodMap hIoo))
  have hf_surj : Function.Surjective f := fun ⟨⟨q, _⟩, hq⟩ ↦ by
    obtain ⟨c, r, hr, rfl⟩ := b.mem_interior_iff.mp hq
    exact ⟨(φ.symm c, ⟨r.1, hr⟩), Subtype.ext (Subtype.ext (by simp [f]))⟩
  exact exists_planeChart_of_homeo hU zero_lt_one (hf_emb.toHomeomorphOfSurjective hf_surj).symm hp

private lemma exists_planeChart_coreNeighborhood_of_re_lt (O : Origami Sq) (hconn : O.IsConnected)
    {p : O.coreNeighborhood hconn}
    (hlt : (O.horizCircleProj hconn p.1 : ℂ).re < 0 ∨ (O.vertCircleProj hconn p.1 : ℂ).re < 0) :
    ∃ ψ : OpenPartialHomeomorph (O.coreNeighborhood hconn) (ℝ × ℝ), p ∈ ψ.source := by
  obtain ⟨s, ⟨u, v'⟩, hs⟩ := O.squareMap_surjective hconn p.1
  rcases hlt with hre | hre
  · rw [← hs, O.horizCircleProj_squareMap, circle_exp_re, cos_two_pi_lt_zero_iff u.2.1 u.2.2,
      abs_sub_lt_iff] at hre
    refine exists_planeChart_of_bicollar O hconn (O.vertBicollar hconn s)
      (O.vertCoreCurveParam hconn s) (fun q hq ↦ ?_) ?_
    · obtain ⟨_, _, u', _, hu', rfl⟩ := (O.mem_vertBicollar_interior_iff hconn s q).mp hq
      rw [O.mem_coreNeighborhood_iff_squareMap]
      exact Or.inl (abs_sub_le_iff.mpr ⟨by linarith [hu'.2], by linarith [hu'.1]⟩)
    · rw [O.mem_vertBicollar_interior_iff]
      exact ⟨s, O.mem_vertStreet_self s, u, v', ⟨by linarith [hre.2], by linarith [hre.1]⟩, hs⟩
  · rw [← hs, O.vertCircleProj_squareMap, circle_exp_re, cos_two_pi_lt_zero_iff v'.2.1 v'.2.2,
      abs_sub_lt_iff] at hre
    refine exists_planeChart_of_bicollar O hconn (O.horizBicollar hconn s)
      (O.horizCoreCurveParam hconn s) (fun q hq ↦ ?_) ?_
    · obtain ⟨_, _, _, v'', hv', rfl⟩ := (O.mem_horizBicollar_interior_iff hconn s q).mp hq
      rw [O.mem_coreNeighborhood_iff_squareMap]
      exact Or.inr (abs_sub_le_iff.mpr ⟨by linarith [hv'.2], by linarith [hv'.1]⟩)
    · rw [O.mem_horizBicollar_interior_iff]
      exact ⟨s, O.mem_horizStreet_self s, u, v', ⟨by linarith [hre.2], by linarith [hre.1]⟩, hs⟩

private def vertexAnnulusHomeo (O : Origami Sq) (hconn : O.IsConnected) (v : O.Vertices) :
    ↥(Subtype.val ⁻¹' O.vertexOpenDisc hconn v : Set (O.coreNeighborhood hconn)) ≃ₜ
      Circle × Set.Ico (1 / 2 : ℝ) 1 where
  toFun p :=
    let Φ := O.vertexOpenDiscHomeomorphBall hconn v
    let z := (Φ ⟨p.1.1, p.2⟩ : Metric.ball (0 : ℂ) 1)
    have hz_ge := (norm_ball_ge_half_iff_mem_coreNeighborhood O hconn v ⟨p.1.1, p.2⟩).mpr p.1.2
    have hz_lt : ‖z.1‖ < 1 := by simpa [dist_zero_right] using Metric.mem_ball.mp z.2
    (⟨‖z.1‖⁻¹ • z.1, show _ ∈ Metric.sphere (0 : ℂ) 1 from
      mem_sphere_zero_iff_norm.2 (by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ (by linarith)])⟩,
      ⟨‖z.1‖, hz_ge, hz_lt⟩)
  invFun q :=
    let Φ := O.vertexOpenDiscHomeomorphBall hconn v
    let z : Metric.ball (0 : ℂ) 1 := ⟨(q.2.1 : ℝ) • (q.1 : ℂ), by
      rw [Metric.mem_ball, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (by linarith [q.2.2.1]), Circle.norm_coe, mul_one]; exact q.2.2.2⟩
    have hmem := (norm_ball_ge_half_iff_mem_coreNeighborhood O hconn v (Φ.symm z)).mp (by
      rw [Φ.apply_symm_apply]
      have hq0 : (0 : ℝ) < q.2.1 := by linarith [q.2.2.1]
      change 1 / 2 ≤ ‖(q.2.1 : ℝ) • (q.1 : ℂ)‖
      rw [norm_smul, Real.norm_of_nonneg hq0.le, Circle.norm_coe, mul_one]; exact q.2.2.1)
    ⟨⟨(Φ.symm z).1, hmem⟩, (Φ.symm z).2⟩
  left_inv p := Subtype.ext <| Subtype.ext <| by
    let Φ := O.vertexOpenDiscHomeomorphBall hconn v
    let z := (Φ ⟨p.1.1, p.2⟩ : Metric.ball (0 : ℂ) 1)
    have hz_ge := (norm_ball_ge_half_iff_mem_coreNeighborhood O hconn v ⟨p.1.1, p.2⟩).mpr p.1.2
    have hne : ‖z.1‖ ≠ 0 := by linarith
    have hz : ∀ h, (⟨‖z.1‖ • (‖z.1‖⁻¹ • z.1), h⟩ : Metric.ball (0 : ℂ) 1) = z :=
      fun _ ↦ Subtype.ext <| by
        dsimp only
        rw [smul_smul, mul_inv_cancel₀ hne, one_smul]
    change (Φ.symm ⟨‖z.1‖ • (‖z.1‖⁻¹ • z.1), _⟩).1 = p.1.1
    rw [hz]
    exact congrArg Subtype.val (Φ.symm_apply_apply ⟨p.1.1, p.2⟩)
  right_inv q := by
    let Φ := O.vertexOpenDiscHomeomorphBall hconn v
    have hpos : (0 : ℝ) < q.2.1 := by linarith [q.2.2.1]
    apply Prod.ext <;> apply Subtype.ext
    · change ‖((Φ (Φ.symm _) : Metric.ball (0 : ℂ) 1) : ℂ)‖⁻¹ •
        ((Φ (Φ.symm _) : Metric.ball (0 : ℂ) 1) : ℂ) = (q.1 : ℂ)
      rw [Φ.apply_symm_apply]; dsimp only
      rw [norm_smul, Real.norm_of_nonneg hpos.le, Circle.norm_coe, mul_one, smul_smul,
        inv_mul_cancel₀ hpos.ne', one_smul]
    · change ‖((Φ (Φ.symm _) : Metric.ball (0 : ℂ) 1) : ℂ)‖ = q.2.1
      rw [Φ.apply_symm_apply]; dsimp only
      rw [norm_smul, Real.norm_of_nonneg hpos.le, Circle.norm_coe, mul_one]
  continuous_toFun := by
    let Φ := O.vertexOpenDiscHomeomorphBall hconn v
    have hz : Continuous fun p : ↥(Subtype.val ⁻¹' O.vertexOpenDisc hconn v :
        Set (O.coreNeighborhood hconn)) ↦ ((Φ ⟨p.1.1, p.2⟩ : Metric.ball (0 : ℂ) 1) : ℂ) :=
      continuous_subtype_val.comp (Φ.continuous.comp
        (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _))
    have hnz : ∀ p : ↥(Subtype.val ⁻¹' O.vertexOpenDisc hconn v :
        Set (O.coreNeighborhood hconn)),
        ‖((Φ ⟨p.1.1, p.2⟩ : Metric.ball (0 : ℂ) 1) : ℂ)‖ ≠ 0 := fun p ↦ by
      linarith [(norm_ball_ge_half_iff_mem_coreNeighborhood O hconn v ⟨p.1.1, p.2⟩).mpr p.1.2]
    exact (Continuous.subtype_mk ((hz.norm.inv₀ hnz).smul hz) _).prodMk
      (Continuous.subtype_mk hz.norm _)
  continuous_invFun := Continuous.subtype_mk (Continuous.subtype_mk (continuous_subtype_val.comp
    ((O.vertexOpenDiscHomeomorphBall hconn v).symm.continuous.comp (Continuous.subtype_mk
      ((continuous_subtype_val.comp continuous_snd).smul
        (continuous_subtype_val.comp continuous_fst)) _))) _) _

private lemma exists_vertexDisc_of_not_re_lt (O : Origami Sq) (hconn : O.IsConnected)
    {p : O.coreNeighborhood hconn}
    (hge : ¬ ((O.horizCircleProj hconn p.1 : ℂ).re < 0 ∨
      (O.vertCircleProj hconn p.1 : ℂ).re < 0)) :
    ∃ v : O.Vertices, p.1 ∈ O.vertexOpenDisc hconn v := by
  push Not at hge
  have hnot_skel : p.1 ∉ O.coreSkeleton hconn := fun hmem ↦ by
    rw [mem_coreSkeleton_iff] at hmem
    rcases hmem with h | h <;> [linarith [hge.1, show (O.horizCircleProj hconn p.1 : ℂ).re = -1 by
      simp [h]]; linarith [hge.2, show (O.vertCircleProj hconn p.1 : ℂ).re = -1 by simp [h]]]
  change p.1 ∈ (O.coreSkeleton hconn)ᶜ at hnot_skel
  rwa [← O.iUnion_vertexOpenDisc_eq_compl hconn, mem_iUnion] at hnot_skel

/-- Local polar chart from `O.coreNeighborhood hconn ∩ O.vertexOpenDisc hconn v` onto
`Circle × Set.Ico (1 / 2) 1`, shared by both the half-plane boundary charts and the interior
annular plane charts. -/
private def vertexAnnulusPreChart (O : Origami Sq) (hconn : O.IsConnected) (v : O.Vertices)
    {p₀ : O.coreNeighborhood hconn} (hp₀v : p₀.1 ∈ O.vertexOpenDisc hconn v) :
    OpenPartialHomeomorph (O.coreNeighborhood hconn) (Circle × Set.Ico (1 / 2 : ℝ) 1) :=
  let hU : IsOpen (Subtype.val ⁻¹' O.vertexOpenDisc hconn v : Set (O.coreNeighborhood hconn)) :=
    (O.isOpen_vertexOpenDisc hconn v).preimage continuous_subtype_val
  have _ : Nonempty (Subtype.val ⁻¹' O.vertexOpenDisc hconn v : Set (O.coreNeighborhood hconn)) :=
    ⟨⟨p₀, hp₀v⟩⟩
  (hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val).symm.transHomeomorph
    (vertexAnnulusHomeo O hconn v)

private lemma mem_vertexAnnulusPreChart_source (O : Origami Sq) (hconn : O.IsConnected)
    (v : O.Vertices) {p₀ : O.coreNeighborhood hconn} (hp₀v : p₀.1 ∈ O.vertexOpenDisc hconn v)
    {p : O.coreNeighborhood hconn} (hpv : p.1 ∈ O.vertexOpenDisc hconn v) :
    p ∈ (vertexAnnulusPreChart O hconn v hp₀v).source := by
  dsimp only [vertexAnnulusPreChart]
  rw [OpenPartialHomeomorph.transHomeomorph_source, OpenPartialHomeomorph.symm_source,
    Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]
  exact ⟨⟨p, hpv⟩, rfl⟩

private lemma vertexAnnulusPreChart_apply (O : Origami Sq) (hconn : O.IsConnected)
    (v : O.Vertices) {p₀ : O.coreNeighborhood hconn} (hp₀v : p₀.1 ∈ O.vertexOpenDisc hconn v)
    {p : O.coreNeighborhood hconn} (hpv : p.1 ∈ O.vertexOpenDisc hconn v) :
    vertexAnnulusPreChart O hconn v hp₀v p = vertexAnnulusHomeo O hconn v ⟨p, hpv⟩ := by
  dsimp only [vertexAnnulusPreChart]
  have _ : Nonempty (Subtype.val ⁻¹' O.vertexOpenDisc hconn v : Set (O.coreNeighborhood hconn)) :=
    ⟨⟨p, hpv⟩⟩
  change vertexAnnulusHomeo O hconn v (((((O.isOpen_vertexOpenDisc hconn v).preimage
    continuous_subtype_val).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val).symm)
    (Subtype.val (⟨p, hpv⟩ : ↥(Subtype.val ⁻¹' O.vertexOpenDisc hconn v :
      Set (O.coreNeighborhood hconn))))) = vertexAnnulusHomeo O hconn v ⟨p, hpv⟩
  rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]

private lemma exists_vertexAnnulusBoundaryChart (O : Origami Sq) (hconn : O.IsConnected)
    (v : O.Vertices) {p : O.coreNeighborhood hconn} (hpv : p.1 ∈ O.vertexOpenDisc hconn v) :
    ∃ φ : OpenPartialHomeomorph (O.coreNeighborhood hconn) (ℝ × Set.Ici (0 : ℝ)),
      p ∈ φ.source ∧ (φ p).2.1 =
        ‖((O.vertexOpenDiscHomeomorphBall hconn v ⟨p.1, hpv⟩ : Metric.ball (0 : ℂ) 1) : ℂ)‖ -
          1 / 2 := by
  let φU := vertexAnnulusPreChart O hconn v hpv
  let w₀ := (vertexAnnulusHomeo O hconn v ⟨p, hpv⟩).1
  refine ⟨φU.trans ((circleChart w₀).prod icoToIciChart),
    ⟨mem_vertexAnnulusPreChart_source O hconn v hpv hpv, ?_, ?_⟩, ?_⟩
  · rw [OpenPartialHomeomorph.symm_symm, vertexAnnulusPreChart_apply O hconn v hpv hpv]
    exact mem_chart_source (EuclideanSpace ℝ (Fin 1)) w₀
  · simp [icoToIciChart, Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source]
  · change ((icoToIciChart (φU.symm.symm p).2 : Set.Ici (0 : ℝ)) : ℝ) = _
    rw [OpenPartialHomeomorph.symm_symm, vertexAnnulusPreChart_apply O hconn v hpv hpv]
    rfl

private lemma exists_vertexAnnulusPlaneChart (O : Origami Sq) (hconn : O.IsConnected)
    (v : O.Vertices) {p : O.coreNeighborhood hconn} (hpv : p.1 ∈ O.vertexOpenDisc hconn v)
    (hgt : 1 / 2 < ‖((O.vertexOpenDiscHomeomorphBall hconn v ⟨p.1, hpv⟩ :
      Metric.ball (0 : ℂ) 1) : ℂ)‖) :
    ∃ ψ : OpenPartialHomeomorph (O.coreNeighborhood hconn) (ℝ × ℝ), p ∈ ψ.source := by
  let φU := vertexAnnulusPreChart O hconn v hpv
  let w₀ := (vertexAnnulusHomeo O hconn v ⟨p, hpv⟩).1
  refine ⟨φU.trans ((circleChart w₀).prod icoToIooChart),
    ⟨mem_vertexAnnulusPreChart_source O hconn v hpv hpv, ?_, ?_⟩⟩
  · rw [OpenPartialHomeomorph.symm_symm, vertexAnnulusPreChart_apply O hconn v hpv hpv]
    exact mem_chart_source (EuclideanSpace ℝ (Fin 1)) w₀
  · rw [OpenPartialHomeomorph.symm_symm, vertexAnnulusPreChart_apply O hconn v hpv hpv]
    exact mem_icoToIooChart_source hgt

/-- `O.coreNeighborhood hconn` is a topological $2$-manifold with boundary. -/
theorem isSurfaceWithBoundary_coreNeighborhood (O : Origami Sq) (hconn : O.IsConnected) :
    TopologicalSpace.IsSurfaceWithBoundary (O.coreNeighborhood hconn) := by
  refine ⟨inferInstance, inferInstance, fun p ↦ ?_⟩
  by_cases hlt : (O.horizCircleProj hconn p.1 : ℂ).re < 0 ∨ (O.vertCircleProj hconn p.1 : ℂ).re < 0
  · -- Step 1 (Interior bicollar band): construct a half-plane chart from an open plane chart.
    obtain ⟨ψ, hpψ⟩ := exists_planeChart_coreNeighborhood_of_re_lt O hconn hlt
    exact ⟨ψ.trans ((OpenPartialHomeomorph.refl ℝ).prod (openPosShiftToIci ((ψ p).2 - 1))),
      hpψ, Set.mem_univ _, by simpa [OpenPartialHomeomorph.symm_symm] using
        mem_openPosShiftToIci_source (c := (ψ p).2 - 1) (x := (ψ p).2) (by linarith)⟩
  · -- Step 2 (Vertex disc annulus): use the radial boundary chart around `|Ψ_v(p)| ∈ [1/2, 1)`.
    obtain ⟨v, hpv⟩ := exists_vertexDisc_of_not_re_lt O hconn hlt
    obtain ⟨φ, hpφ, _⟩ := exists_vertexAnnulusBoundaryChart O hconn v hpv
    exact ⟨φ, hpφ⟩

/-- The manifold boundary of `O.coreNeighborhood hconn` equals
`⋃ v, O.coreNeighborhoodBoundary hconn v`. -/
theorem manifoldBoundary2_coreNeighborhood (O : Origami Sq) (hconn : O.IsConnected) :
    TopologicalSpace.manifoldBoundary2 (O.coreNeighborhood hconn) =
      ⋃ v : O.Vertices, O.coreNeighborhoodBoundary hconn v := by
  ext p; rw [TopologicalSpace.mem_manifoldBoundary2_iff, mem_iUnion]
  constructor
  · rintro ⟨φ, hpφ, hφ0⟩
    by_cases hlt :
        (O.horizCircleProj hconn p.1 : ℂ).re < 0 ∨ (O.vertCircleProj hconn p.1 : ℂ).re < 0
    · -- Step 1 (Forward, interior band): a bicollar plane chart rules out `p ∈ ∂N_O`.
      obtain ⟨ψ, hpψ⟩ := exists_planeChart_coreNeighborhood_of_re_lt O hconn hlt
      exact absurd ⟨φ, hpφ, hφ0⟩
        (TopologicalSpace.notMem_manifoldBoundary2_of_exists_planeChart ψ hpψ)
    · -- Step 2 (Forward, vertex annulus): `1/2 < |Ψ_v(p)|` yields an interior annular plane chart.
      obtain ⟨v, hpv⟩ := exists_vertexDisc_of_not_re_lt O hconn hlt
      refine ⟨v, hpv, ?_⟩
      have hge := (norm_ball_ge_half_iff_mem_coreNeighborhood O hconn v ⟨p.1, hpv⟩).mpr p.2
      by_contra hne
      obtain ⟨ψ, hpψ⟩ :=
        exists_vertexAnnulusPlaneChart O hconn v hpv (lt_of_le_of_ne hge (Ne.symm hne))
      exact absurd ⟨φ, hpφ, hφ0⟩
        (TopologicalSpace.notMem_manifoldBoundary2_of_exists_planeChart ψ hpψ)
  · -- Step 3 (Reverse): at `|Ψ_v(p)| = 1/2`, the radial annulus chart sends `p` to `ℝ × {0}`.
    rintro ⟨v, hpv, hnorm⟩
    obtain ⟨φ, hpφ, hval⟩ := exists_vertexAnnulusBoundaryChart O hconn v hpv
    exact ⟨φ, hpφ, by rw [hval, hnorm, sub_self]⟩

end CoreNeighborhood

/-! ### 2. Non-Vacuity Witnesses -/

section Witnesses

/-- Non-vacuity witness on `Origami.trivial` (`1` square, `1` vertex, genus `1`). -/
theorem witness_trivial :
    Nonempty (trivial.Surface isConnected_trivial ≃ₜ Circle × Circle) ∧
    Nonempty (↥((trivial.coreSkeleton isConnected_trivial)ᶜ) ≃ₜ Metric.ball (0 : ℂ) 1) ∧
    TopologicalSpace.IsSurfaceWithBoundary (trivial.coreNeighborhood isConnected_trivial) ∧
    TopologicalSpace.manifoldBoundary2 (trivial.coreNeighborhood isConnected_trivial) =
      ⋃ v : trivial.Vertices, trivial.coreNeighborhoodBoundary isConnected_trivial v :=
  ⟨trivial.surfaceHomeomorphTorus isConnected_trivial genus_trivial,
   ⟨trivial.complCoreSkeletonHomeomorphBall isConnected_trivial card_vertices_trivial⟩,
   trivial.isSurfaceWithBoundary_coreNeighborhood isConnected_trivial,
   trivial.manifoldBoundary2_coreNeighborhood isConnected_trivial⟩

/-- Non-vacuity witness on `fiveSquareGenusThree` (`5` squares, `1` vertex, genus `3`). -/
theorem witness_fiveSquareGenusThree :
    Nonempty (fiveSquareGenusThree.Surface isConnected_fiveSquareGenusThree ≃ₜ
      TopologicalSpace.HyperbolicSurface fiveSquareGenusThree.genus
        (fiveSquareGenusThree.two_le_genus_of_singleVertex card_vertices_fiveSquareGenusThree
          (by rw [Fintype.card_fin]; decide))) ∧
    Nonempty (↥((fiveSquareGenusThree.coreSkeleton isConnected_fiveSquareGenusThree)ᶜ) ≃ₜ
      Metric.ball (0 : ℂ) 1) ∧
    TopologicalSpace.IsSurfaceWithBoundary
      (fiveSquareGenusThree.coreNeighborhood isConnected_fiveSquareGenusThree) ∧
    TopologicalSpace.manifoldBoundary2
      (fiveSquareGenusThree.coreNeighborhood isConnected_fiveSquareGenusThree) =
      ⋃ v : fiveSquareGenusThree.Vertices,
        fiveSquareGenusThree.coreNeighborhoodBoundary isConnected_fiveSquareGenusThree v :=
  ⟨fiveSquareGenusThree.surfaceHomeomorphHyperbolicSurface_of_singleVertex
    isConnected_fiveSquareGenusThree card_vertices_fiveSquareGenusThree
    (by rw [Fintype.card_fin]; decide),
   ⟨fiveSquareGenusThree.complCoreSkeletonHomeomorphBall isConnected_fiveSquareGenusThree
    card_vertices_fiveSquareGenusThree⟩,
   fiveSquareGenusThree.isSurfaceWithBoundary_coreNeighborhood isConnected_fiveSquareGenusThree,
   fiveSquareGenusThree.manifoldBoundary2_coreNeighborhood isConnected_fiveSquareGenusThree⟩

end Witnesses

end Origami
end Dynamics

end
