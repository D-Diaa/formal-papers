module

public import PaperLib.NumericalAnalysis.SimplicialSobolev.WeakGradient

import PaperLib.NumericalAnalysis.FiniteElement.PolynomialInverse
import PaperLib.NumericalAnalysis.SimplicialSobolev.RTDualLift
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Discrete Weak-Gradient Norm, Broken $H^1$ Seminorm Equivalence, and $V_h^0$ Definiteness

Defines the discrete weak-gradient norm `weakGradNorm`
($\3bar v \3bar = \|\nabla_w v\|_{L^2(\Omega)}$)
and the jump-augmented broken $H^1$ seminorm `brokenH1Norm` ($\|v\|_{1, h}$) on conforming planar
triangulations, establishes the fundamental difference identity for $\nabla_w v|_T - \nabla(v|_T)$,
proves the uniform two-sided norm equivalence
$C_1 \|v\|_{1, h} \le \3bar v \3bar \le C_2 \|v\|_{1, h}$ with constants independent of mesh size,
and deduces definiteness of `weakGradNorm` on the boundary-vanishing broken space
`brokenZeroSpace` over connected regular-open planar domains.

## Main declarations

* `FiniteElement.SimplicialSobolev.weakGradNorm`,
  `FiniteElement.SimplicialSobolev.weakGradNorm_def`,
  `FiniteElement.SimplicialSobolev.weakGradNorm_sq_eq`,
  `FiniteElement.SimplicialSobolev.weakGradNorm_nonneg`,
  `FiniteElement.SimplicialSobolev.weakGradNorm_zero`,
  `FiniteElement.SimplicialSobolev.weakGradNorm_neg`,
  `FiniteElement.SimplicialSobolev.weakGradNorm_smul`,
  `FiniteElement.SimplicialSobolev.weakGradNorm_add_le`,
  `FiniteElement.SimplicialSobolev.weakGradNorm_sub_le`.
* `FiniteElement.SimplicialSobolev.diam_segment`,
  `FiniteElement.SimplicialSobolev.diam_triangleEdge`,
  `FiniteElement.SimplicialSobolev.brokenH1NormSq`,
  `FiniteElement.SimplicialSobolev.brokenH1Norm`,
  `FiniteElement.SimplicialSobolev.brokenH1Norm_nonneg`,
  `FiniteElement.SimplicialSobolev.brokenH1Norm_sq_eq`,
  `FiniteElement.SimplicialSobolev.brokenH1Norm_zero`,
  `FiniteElement.SimplicialSobolev.brokenH1Norm_smul`,
  `FiniteElement.SimplicialSobolev.brokenH1Norm_neg`.
* `FiniteElement.SimplicialSobolev.setIntegral_inner_weakGradElem_sub_grad`,
  `FiniteElement.SimplicialSobolev.exists_weakGradNorm_le_brokenH1Norm`,
  `FiniteElement.SimplicialSobolev.exists_brokenH1Norm_le_weakGradNorm`,
  `FiniteElement.SimplicialSobolev.exists_weakGradNorm_equiv_brokenH1Norm`,
  `FiniteElement.SimplicialSobolev.eq_zero_of_weakGradNorm_eq_zero`,
  `FiniteElement.SimplicialSobolev.weakGradNorm_eq_zero_iff`,
  `FiniteElement.SimplicialSobolev.weakGradNorm_eq_norm_gradient_of_mem_conformingLagrangeSpace`,
  `FiniteElement.SimplicialSobolev.brokenH1Norm_eq_norm_gradient_of_mem_conformingLagrangeSpace`.
-/

public section

noncomputable section

namespace FiniteElement.SimplicialSobolev

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace
open FiniteElement FiniteElement.TaylorHood
open PaperLib.FiniteElement.TaylorHood
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

/-! ### 1. Discrete Weak-Gradient Norm and Jump-Augmented Broken $H^1$ Seminorm -/

section DiscreteNormDefs

/-- Discrete weak-gradient seminorm `⦀v⦀ = ‖weakGradL hconf hreg k v‖` on
`brokenPolySpace Omega mesh k` (`\label{def:ss-weak-grad-broken-h1-norms}`). -/
def weakGradNorm {Omega : Opens Vec2} {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
    (hreg : IsRegularOpen (Omega : Set Vec2)) {k : ℕ}
    (v : brokenPolySpace Omega mesh k) : ℝ :=
  ‖weakGradL hconf hreg k v‖

theorem weakGradNorm_def {Omega : Opens Vec2} {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
    (hreg : IsRegularOpen (Omega : Set Vec2)) {k : ℕ}
    (v : brokenPolySpace Omega mesh k) :
    weakGradNorm hconf hreg v = ‖weakGradL hconf hreg k v‖ := by rfl

theorem weakGradNorm_sq_eq {Omega : Opens Vec2} {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
    (hreg : IsRegularOpen (Omega : Set Vec2)) {k : ℕ}
    (v : brokenPolySpace Omega mesh k) :
    weakGradNorm hconf hreg v ^ 2 = ∑ T ∈ mesh.attach,
      ∫ x in openTriangle T.1, ‖(weakGradElem v T.2 : Vec2 → Vec2) x‖ ^ 2 := by
  rw [weakGradNorm_def, ← real_inner_self_eq_norm_sq, setIntegral_inner_weakGradL_eq hconf hreg v v]
  refine Finset.sum_congr rfl fun T _ ↦ setIntegral_congr_fun
    (isOpen_openTriangle T.1).measurableSet fun x _ ↦ real_inner_self_eq_norm_sq _

theorem weakGradNorm_nonneg {Omega : Opens Vec2} {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
    (hreg : IsRegularOpen (Omega : Set Vec2)) {k : ℕ}
    (v : brokenPolySpace Omega mesh k) : 0 ≤ weakGradNorm hconf hreg v :=
  norm_nonneg _

@[simp]
theorem weakGradNorm_zero {Omega : Opens Vec2} {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
    (hreg : IsRegularOpen (Omega : Set Vec2)) (k : ℕ) :
    weakGradNorm hconf hreg (0 : brokenPolySpace Omega mesh k) = 0 := by
  rw [weakGradNorm_def, map_zero, norm_zero]

@[simp]
theorem weakGradNorm_neg {Omega : Opens Vec2} {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
    (hreg : IsRegularOpen (Omega : Set Vec2)) {k : ℕ}
    (v : brokenPolySpace Omega mesh k) :
    weakGradNorm hconf hreg (-v) = weakGradNorm hconf hreg v := by
  rw [weakGradNorm_def, map_neg, norm_neg, weakGradNorm_def]

theorem weakGradNorm_smul {Omega : Opens Vec2} {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
    (hreg : IsRegularOpen (Omega : Set Vec2)) {k : ℕ}
    (c : ℝ) (v : brokenPolySpace Omega mesh k) :
    weakGradNorm hconf hreg (c • v) = |c| * weakGradNorm hconf hreg v := by
  rw [weakGradNorm_def, map_smul, norm_smul, Real.norm_eq_abs, weakGradNorm_def]

theorem weakGradNorm_add_le {Omega : Opens Vec2} {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
    (hreg : IsRegularOpen (Omega : Set Vec2)) {k : ℕ}
    (u v : brokenPolySpace Omega mesh k) :
    weakGradNorm hconf hreg (u + v) ≤ weakGradNorm hconf hreg u + weakGradNorm hconf hreg v := by
  rw [weakGradNorm_def, map_add, weakGradNorm_def, weakGradNorm_def]; exact norm_add_le _ _

theorem weakGradNorm_sub_le {Omega : Opens Vec2} {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
    (hreg : IsRegularOpen (Omega : Set Vec2)) {k : ℕ}
    (u v : brokenPolySpace Omega mesh k) :
    weakGradNorm hconf hreg (u - v) ≤ weakGradNorm hconf hreg u + weakGradNorm hconf hreg v := by
  rw [sub_eq_add_neg]; exact (weakGradNorm_add_le hconf hreg u (-v)).trans_eq (by simp)

/-- Diameter of any Euclidean line segment `segment ℝ a b` in `Vec2` equals `‖b - a‖`. -/
@[simp]
theorem diam_segment (a b : Vec2) : Metric.diam (segment ℝ a b) = ‖b - a‖ := by
  have hcomp : IsCompact (segment ℝ a b) := by
    rw [segment_eq_image]
    exact isCompact_Icc.image (((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const))
  refine le_antisymm ?_ ?_
  · refine Metric.diam_le_of_forall_dist_le (norm_nonneg _) fun x hx y hy ↦ ?_
    rw [segment_eq_image] at hx hy
    obtain ⟨t, ht, rfl⟩ := hx; obtain ⟨s, hs, rfl⟩ := hy
    have hdiff : ((1 - t) • a + t • b) - ((1 - s) • a + s • b) = (t - s) • (b - a) := by module
    rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs]
    refine mul_le_of_le_one_left (norm_nonneg _) (abs_le.mpr ⟨?_, ?_⟩) <;>
      linarith [ht.1, ht.2, hs.1, hs.2]
  · rw [← norm_sub_rev a b, ← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem hcomp.isBounded (left_mem_segment ℝ a b)
      (right_mem_segment ℝ a b)

/-- Diameter of the `i`-th edge `triangleEdge T i` equals `triangleEdgeLength T i`. -/
@[simp]
theorem diam_triangleEdge (T : Affine.Triangle ℝ Vec2) (i : Fin 3) :
    Metric.diam (triangleEdge T i) = triangleEdgeLength T i := by
  rw [triangleEdge_def, diam_segment, triangleEdgeLength_def]

/-- Squared jump-augmented broken $H^1$ seminorm
`∑_{T ∈ mesh} ∫_T ‖∇ v|_T‖^2 + ∑_{e ∈ E_h^0} h_e⁻¹ ∫_e ‖[v]_e‖^2 ∂μHE[1]`
(`\label{def:ss-weak-grad-broken-h1-norms}`). -/
def brokenH1NormSq (Omega : Opens Vec2) (mesh : Finset (Affine.Triangle ℝ Vec2)) {k : ℕ}
    (v : brokenPolySpace Omega mesh k) : ℝ :=
  (∑ T ∈ mesh.attach, ∫ x in openTriangle T.1, ‖∇ (brokenPolyAt v T.2 : Vec2 → ℝ) x‖ ^ 2) +
    ∑ e ∈ interiorEdges (Omega : Set Vec2) mesh,
      (Metric.diam e)⁻¹ * ∫ y in e, ‖jumpBrokenEdge Omega mesh v e y‖ ^ 2 ∂(μHE[1] : Measure Vec2)

theorem brokenH1NormSq_def (Omega : Opens Vec2) (mesh : Finset (Affine.Triangle ℝ Vec2)) {k : ℕ}
    (v : brokenPolySpace Omega mesh k) :
    brokenH1NormSq Omega mesh v =
      (∑ T ∈ mesh.attach, ∫ x in openTriangle T.1, ‖∇ (brokenPolyAt v T.2 : Vec2 → ℝ) x‖ ^ 2) +
        ∑ e ∈ interiorEdges (Omega : Set Vec2) mesh,
          (Metric.diam e)⁻¹ *
            ∫ y in e, ‖jumpBrokenEdge Omega mesh v e y‖ ^ 2 ∂(μHE[1] : Measure Vec2) := by rfl

theorem brokenH1NormSq_nonneg (Omega : Opens Vec2) (mesh : Finset (Affine.Triangle ℝ Vec2)) {k : ℕ}
    (v : brokenPolySpace Omega mesh k) : 0 ≤ brokenH1NormSq Omega mesh v := by
  refine add_nonneg (Finset.sum_nonneg fun T _ ↦
    setIntegral_nonneg (isOpen_openTriangle T.1).measurableSet fun _ _ ↦ sq_nonneg _)
    (Finset.sum_nonneg fun e _ ↦ mul_nonneg (inv_nonneg.mpr Metric.diam_nonneg) ?_)
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Jump-augmented broken $H^1$ seminorm `‖v‖_{1, h} = √(brokenH1NormSq Omega mesh v)`
(`\label{def:ss-weak-grad-broken-h1-norms}`). -/
def brokenH1Norm (Omega : Opens Vec2) (mesh : Finset (Affine.Triangle ℝ Vec2)) {k : ℕ}
    (v : brokenPolySpace Omega mesh k) : ℝ :=
  Real.sqrt (brokenH1NormSq Omega mesh v)

theorem brokenH1Norm_def (Omega : Opens Vec2) (mesh : Finset (Affine.Triangle ℝ Vec2)) {k : ℕ}
    (v : brokenPolySpace Omega mesh k) :
    brokenH1Norm Omega mesh v = Real.sqrt (brokenH1NormSq Omega mesh v) := by rfl

theorem brokenH1Norm_nonneg (Omega : Opens Vec2) (mesh : Finset (Affine.Triangle ℝ Vec2)) {k : ℕ}
    (v : brokenPolySpace Omega mesh k) : 0 ≤ brokenH1Norm Omega mesh v :=
  Real.sqrt_nonneg _

theorem brokenH1Norm_sq_eq (Omega : Opens Vec2) (mesh : Finset (Affine.Triangle ℝ Vec2)) {k : ℕ}
    (v : brokenPolySpace Omega mesh k) :
    brokenH1Norm Omega mesh v ^ 2 = brokenH1NormSq Omega mesh v :=
  Real.sq_sqrt (brokenH1NormSq_nonneg Omega mesh v)

@[simp]
theorem brokenH1Norm_zero (Omega : Opens Vec2) (mesh : Finset (Affine.Triangle ℝ Vec2))
    (hsub : ∀ T ∈ mesh, openTriangle T ⊆ (Omega : Set Vec2)) (k : ℕ) :
    brokenH1Norm Omega mesh (0 : brokenPolySpace Omega mesh k) = 0 := by
  rw [brokenH1Norm_def, brokenH1NormSq_def]
  have h1 : (∑ T ∈ mesh.attach,
      ∫ x in openTriangle T.1,
        ‖∇ (brokenPolyAt (0 : brokenPolySpace Omega mesh k) T.2 : Vec2 → ℝ) x‖ ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun T _ ↦ ?_
    simp [brokenPolyAt_zero hsub T.2]
  have h2 : (∑ e ∈ interiorEdges (Omega : Set Vec2) mesh,
      (Metric.diam e)⁻¹ * ∫ y in e,
        ‖jumpBrokenEdge Omega mesh (0 : brokenPolySpace Omega mesh k) e y‖ ^ 2
          ∂(μHE[1] : Measure Vec2)) = 0 := by
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    simp [jumpBrokenEdge_zero _ _ hsub]
  rw [h1, h2, add_zero, Real.sqrt_zero]

theorem brokenH1Norm_smul (Omega : Opens Vec2) (mesh : Finset (Affine.Triangle ℝ Vec2))
    (hsub : ∀ T ∈ mesh, openTriangle T ⊆ (Omega : Set Vec2)) {k : ℕ}
    (c : ℝ) (v : brokenPolySpace Omega mesh k) :
    brokenH1Norm Omega mesh (c • v) = |c| * brokenH1Norm Omega mesh v := by
  have hsq : brokenH1NormSq Omega mesh (c • v) = c ^ 2 * brokenH1NormSq Omega mesh v := by
    simp only [brokenH1NormSq_def, mul_add, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun T _ ↦ ?_
      rw [← integral_const_mul]
      refine setIntegral_congr_fun (isOpen_openTriangle T.1).measurableSet fun x _ ↦ ?_
      have hc : (brokenPolyAt (c • v) T.2 : Vec2 → ℝ) = c • (brokenPolyAt v T.2 : Vec2 → ℝ) := by
        rw [brokenPolyAt_smul hsub]; rfl
      have hgrad : ∇ (c • (brokenPolyAt v T.2 : Vec2 → ℝ)) x =
          c • ∇ (brokenPolyAt v T.2 : Vec2 → ℝ) x := by
        have hd := (contDiff_of_mem_polyFunSubmodule (brokenPolyAt v T.2).2).differentiable
          (by simp) x
        exact (InnerProductSpace.toDual ℝ Vec2).injective <| by
          rw [← (hd.const_smul c).hasGradientAt.hasFDerivAt.fderiv,
            (hd.hasFDerivAt.const_smul c).fderiv, map_smul, ← hd.hasGradientAt.hasFDerivAt.fderiv]
      rw [hc, hgrad, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    · refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [mul_left_comm (c ^ 2)]; congr 1; rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp only
      rw [jumpBrokenEdge_smul hsub, Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [brokenH1Norm_def, brokenH1Norm_def, hsq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

@[simp]
theorem brokenH1Norm_neg (Omega : Opens Vec2) (mesh : Finset (Affine.Triangle ℝ Vec2))
    (hsub : ∀ T ∈ mesh, openTriangle T ⊆ (Omega : Set Vec2)) {k : ℕ}
    (v : brokenPolySpace Omega mesh k) :
    brokenH1Norm Omega mesh (-v) = brokenH1Norm Omega mesh v := by
  rw [← neg_one_smul ℝ v, brokenH1Norm_smul Omega mesh hsub, abs_neg, abs_one, one_mul]

end DiscreteNormDefs

/-! ### 2. Weak-Gradient Minus Classical-Gradient Difference Identity -/

section LocalHelpers

private lemma isBounded_openPolyhedron_triangle (T : Affine.Triangle ℝ Vec2) :
    IsBounded (TauCeti.openPolyhedron (triangleNormal T) (triangleOffset T)) := by
  rw [← openTriangle_eq_openPolyhedron]; exact isBounded_openTriangle T

private lemma measurableSet_triangleEdge (T : Affine.Triangle ℝ Vec2) (i : Fin 3) :
    MeasurableSet (triangleEdge T i) := by
  rw [triangleEdge_def, segment_eq_image]
  exact (isCompact_Icc.image (((continuous_const.sub continuous_id).smul continuous_const).add
    (continuous_id.smul continuous_const))).measurableSet

private lemma isCompact_triangleEdge (T : Affine.Triangle ℝ Vec2) (i : Fin 3) :
    IsCompact (triangleEdge T i) := by
  rw [triangleEdge_def, segment_eq_image]
  exact isCompact_Icc.image (((continuous_const.sub continuous_id).smul continuous_const).add
    (continuous_id.smul continuous_const))

private lemma integrableOn_tri_cont (T : Affine.Triangle ℝ Vec2) {f : Vec2 → ℝ}
    (hf : Continuous f) : IntegrableOn f (openTriangle T) volume :=
  (hf.continuousOn.integrableOn_compact (isBounded_openTriangle T).isCompact_closure).mono_set
    subset_closure

private lemma integrableOn_edge_cont (T : Affine.Triangle ℝ Vec2) (i : Fin 3)
    {f : Vec2 → ℝ} (hf : Continuous f) :
    IntegrableOn f (triangleEdge T i) (μHE[1] : Measure Vec2) := by
  have : IsFiniteMeasure ((μHE[1] : Measure Vec2).restrict (triangleEdge T i)) :=
    ⟨by rw [Measure.restrict_apply_univ, euclideanHausdorffMeasure_one_triangleEdge]
        exact ENNReal.ofReal_lt_top⟩
  obtain ⟨M, hM⟩ := (isCompact_triangleEdge T i).exists_bound_of_continuousOn hf.continuousOn
  exact (MemLp.of_bound hf.aestronglyMeasurable M
    ((ae_restrict_iff' (isCompact_triangleEdge T i).measurableSet).mpr
      (Eventually.of_forall hM))).integrable le_rfl

private lemma integrableOn_refOpenPolyhedron {f : Vec2 → ℝ} (hf : Continuous f) :
    IntegrableOn f (refOpenPolyhedron : Set Vec2) volume :=
  (hf.continuousOn.integrableOn_compact isBounded_refOpenPolyhedron.isCompact_closure).mono_set
    subset_closure

private lemma integrableOn_refFacet (i : Fin 3) {f : Vec2 → ℝ} (hf : Continuous f) :
    IntegrableOn f (refFacet i) (μHE[1] : Measure Vec2) := by
  have : IsFiniteMeasure ((μHE[1] : Measure Vec2).restrict (refFacet i)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact euclideanHausdorffMeasure_refFacet_lt_top i⟩
  obtain ⟨M, hM⟩ := (isCompact_refFacet i).exists_bound_of_continuousOn hf.continuousOn
  exact (MemLp.of_bound hf.aestronglyMeasurable M
    ((ae_restrict_iff' (measurableSet_refFacet i)).mpr (Eventually.of_forall hM))).integrable le_rfl

private lemma memLp_of_continuous {E : Type*} [NormedAddCommGroup E]
    (μ : Measure Vec2) {S : Set Vec2} (hS_meas : MeasurableSet S) (hS_bdd : IsBounded S)
    [IsFiniteMeasure (μ.restrict S)] (p : ℝ≥0∞) {f : Vec2 → E} (hf : Continuous f) :
    MemLp f p (μ.restrict S) := by
  obtain ⟨M, hM⟩ := hS_bdd.isCompact_closure.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable M
    ((ae_restrict_iff' hS_meas).mpr (Eventually.of_forall fun x hx ↦ hM x (subset_closure hx)))

private lemma norm_l2_real_sq {μ : Measure Vec2} (f : Lp ℝ 2 μ) :
    ‖f‖ ^ 2 = ∫ x, (f x) ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [sq])

private lemma norm_l2_vec2_sq {μ : Measure Vec2} (f : Lp Vec2 2 μ) :
    ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ real_inner_self_eq_norm_sq (f x))

private lemma contDiff_divVec2 {v : Vec2 → Vec2} (hv : ContDiff ℝ (⊤ : ℕ∞) v) :
    Continuous (divVec2 v) := by
  have hsum : divVec2 v = fun x ↦ ∑ i : Fin 2,
      ⟪EuclideanSpace.single i (1 : ℝ), fderiv ℝ v x (EuclideanSpace.single i (1 : ℝ))⟫_ℝ := by
    ext x; rw [divVec2_def, LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin 2) ℝ)]
    simp [EuclideanSpace.basisFun_apply]
  have hterm : ∀ i : Fin 2, Continuous fun x ↦
      ⟪EuclideanSpace.single i (1 : ℝ), fderiv ℝ v x (EuclideanSpace.single i (1 : ℝ))⟫_ℝ :=
    fun i ↦ continuous_const.inner ((hv.continuous_fderiv (by simp)).clm_apply continuous_const)
  rw [hsum]; simp_rw [Fin.sum_univ_two]; exact (hterm 0).add (hterm 1)

private lemma contDiff_gradient {p : Vec2 → ℝ} (hp : ContDiff ℝ (⊤ : ℕ∞) p) :
    ContDiff ℝ (⊤ : ℕ∞) (∇ p) :=
  (InnerProductSpace.toDual ℝ Vec2).symm.contDiff.comp (hp.fderiv_right (by simp))

private lemma setIntegral_openTriangle_grad_inner_eq (T : Affine.Triangle ℝ Vec2)
    {p : Vec2 → ℝ} (hp : ContDiff ℝ (⊤ : ℕ∞) p) {v : Vec2 → Vec2}
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) :
    ∫ x in openTriangle T, ⟪∇ p x, v x⟫_ℝ =
      -(∫ x in openTriangle T, p x * divVec2 v x) +
        ∑ i : Fin 3, ∫ y in triangleEdge T i,
          p y * ⟪v y, triangleNormal T i⟫_ℝ ∂(μHE[1] : Measure Vec2) := by
  have hgg := TauCeti.setIntegral_openPolyhedron_trace_fderiv (norm_triangleNormal T)
    (pairwise_ne_triangleNormal T) (triangleOffset T) (isBounded_openPolyhedron_triangle T)
    (Φ := fun x ↦ p x • v x) ((hp.of_le (by simp)).smul (hv.of_le (by simp)))
  rw [← openTriangle_eq_openPolyhedron, finrank_euclideanSpace_fin] at hgg
  have htr : ∀ x : Vec2,
      LinearMap.trace ℝ Vec2 (fderiv ℝ (fun y ↦ p y • v y) x : Vec2 →ₗ[ℝ] Vec2) =
        p x * divVec2 v x + ⟪∇ p x, v x⟫_ℝ := fun x ↦ by
    rw [trace_fderiv_smul (hp.of_le (by simp)) (hv.of_le (by simp)) x, real_inner_comm]
  have hgg' : ∫ x in openTriangle T, (p x * divVec2 v x + ⟪∇ p x, v x⟫_ℝ) =
      ∑ i : Fin 3, ∫ y in triangleEdge T i,
        p y * ⟪v y, triangleNormal T i⟫_ℝ ∂(μHE[1] : Measure Vec2) := by
    convert hgg using 1
    · exact setIntegral_congr_fun (isOpen_openTriangle T).measurableSet fun x _ ↦ (htr x).symm
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [polyhedronFacet_triangle_eq_triangleEdge]
      refine setIntegral_congr_fun (measurableSet_triangleEdge T i) fun y _ ↦ ?_
      rw [inner_smul_left, starRingEnd_apply, star_trivial]
  have hint1 : IntegrableOn (fun x ↦ p x * divVec2 v x) (openTriangle T) volume :=
    integrableOn_tri_cont T (hp.continuous.mul (contDiff_divVec2 hv))
  have hint2 : IntegrableOn (fun x ↦ ⟪∇ p x, v x⟫_ℝ) (openTriangle T) volume :=
    integrableOn_tri_cont T ((contDiff_gradient hp).continuous.inner hv.continuous)
  rw [integral_add hint1 hint2] at hgg'
  linarith

private lemma gradient_mem_physicalRTSpace {k : ℕ} {p : Vec2 → ℝ}
    (hp : p ∈ Module.polyFunSubmodule Vec2 k) : ∇ p ∈ physicalRTSpace k := by
  by_cases hk : 1 ≤ k
  · exact physicalRTSpace_mono (Nat.pred_le k)
      (physicalBDMSpace_le_physicalRTSpace (k - 1)
        (gradient_mem_physicalBDMSpace_pred_of_mem_polyFunSubmodule hk hp))
  · have hk0 : k = 0 := Nat.eq_zero_of_not_pos hk
    subst hk0; rw [gradient_eq_zero_of_mem_polyFunSubmodule_zero hp]; exact Submodule.zero_mem _

/-- **Weak-gradient minus classical-gradient identity**
(`\label{lem:ss-weak-grad-sub-grad-identity}`): for any `v : brokenPolySpace Omega mesh k`,
`T ∈ mesh`, and `τ ∈ physicalRTSpace k`,
`∫_T ⟪∇_w v|_T - ∇(v|_T), τ⟫ = ∑ i, ∫_{e_{T, i}} ({v}_{e_{T, i}} - v|_T) ⟪τ, n_{T, i}⟫ ∂μHE[1]`.
-/
theorem setIntegral_inner_weakGradElem_sub_grad {Omega : Opens Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)} {k : ℕ}
    (v : brokenPolySpace Omega mesh k) {T : Affine.Triangle ℝ Vec2} (hT : T ∈ mesh)
    (τ : physicalRTSpace k) :
    ∫ x in openTriangle T,
        ⟪(weakGradElem v hT : Vec2 → Vec2) x - ∇ (brokenPolyAt v hT : Vec2 → ℝ) x, τ.1 x⟫_ℝ =
      ∑ i : Fin 3, ∫ y in triangleEdge T i,
        (avgBrokenEdge Omega mesh v (triangleEdge T i) y - (brokenPolyAt v hT : Vec2 → ℝ) y) *
          ⟪τ.1 y, triangleNormal T i⟫_ℝ ∂(μHE[1] : Measure Vec2) := by
  let p : Vec2 → ℝ := (brokenPolyAt v hT : Vec2 → ℝ)
  have hp_cd := contDiff_of_mem_polyFunSubmodule (brokenPolyAt v hT).2
  have hw_cd := contDiff_of_mem_physicalRTSpace (weakGradElem v hT).2
  have ht_cd := contDiff_of_mem_physicalRTSpace τ.2
  have hsub_int : ∫ x in openTriangle T, ⟪(weakGradElem v hT : Vec2 → Vec2) x - ∇ p x, τ.1 x⟫_ℝ =
      (∫ x in openTriangle T, ⟪(weakGradElem v hT : Vec2 → Vec2) x, τ.1 x⟫_ℝ) -
        ∫ x in openTriangle T, ⟪∇ p x, τ.1 x⟫_ℝ := by
    have hfun : (fun x ↦ ⟪(weakGradElem v hT : Vec2 → Vec2) x - ∇ p x, τ.1 x⟫_ℝ) =
        fun x ↦ ⟪(weakGradElem v hT : Vec2 → Vec2) x, τ.1 x⟫_ℝ - ⟪∇ p x, τ.1 x⟫_ℝ :=
      funext fun x ↦ inner_sub_left _ _ _
    rw [hfun, integral_sub
      (integrableOn_tri_cont T (hw_cd.continuous.inner ht_cd.continuous))
      (integrableOn_tri_cont T ((contDiff_gradient hp_cd).continuous.inner ht_cd.continuous))]
  have hwg := setIntegral_inner_weakGradElem v hT τ
  have hgrad := setIntegral_openTriangle_grad_inner_eq T hp_cd ht_cd
  have hedg : (∑ i : Fin 3, ∫ y in triangleEdge T i,
        avgBrokenEdge Omega mesh v (triangleEdge T i) y *
          ⟪τ.1 y, triangleNormal T i⟫_ℝ ∂(μHE[1] : Measure Vec2)) -
      (∑ i : Fin 3, ∫ y in triangleEdge T i,
        p y * ⟪τ.1 y, triangleNormal T i⟫_ℝ ∂(μHE[1] : Measure Vec2)) =
      ∑ i : Fin 3, ∫ y in triangleEdge T i,
        (avgBrokenEdge Omega mesh v (triangleEdge T i) y - p y) *
          ⟪τ.1 y, triangleNormal T i⟫_ℝ ∂(μHE[1] : Measure Vec2) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have ha_cont := (contDiff_of_mem_polyFunSubmodule
      (avgBrokenEdge_mem_polyFunSubmodule Omega mesh v (triangleEdge T i))).continuous
    have hint1 : IntegrableOn (fun y ↦ avgBrokenEdge Omega mesh v (triangleEdge T i) y *
        ⟪τ.1 y, triangleNormal T i⟫_ℝ) (triangleEdge T i) (μHE[1] : Measure Vec2) :=
      integrableOn_edge_cont T i (ha_cont.mul (ht_cd.continuous.inner continuous_const))
    have hint2 : IntegrableOn (fun y ↦ p y * ⟪τ.1 y, triangleNormal T i⟫_ℝ)
        (triangleEdge T i) (μHE[1] : Measure Vec2) :=
      integrableOn_edge_cont T i (hp_cd.continuous.mul (ht_cd.continuous.inner continuous_const))
    rw [← integral_sub hint1 hint2]
    refine setIntegral_congr_fun (measurableSet_triangleEdge T i) fun y _ ↦ (sub_mul _ _ _).symm
  rw [hsub_int, hwg, hgrad]
  linarith

private lemma avg_sub_poly_mem_polyFunSubmodule {Omega : Opens Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)} {k : ℕ}
    (v : brokenPolySpace Omega mesh k) {T : Affine.Triangle ℝ Vec2} (hT : T ∈ mesh) (i : Fin 3) :
    (fun y ↦ avgBrokenEdge Omega mesh v (triangleEdge T i) y -
        (brokenPolyAt v hT : Vec2 → ℝ) y) ∈ Module.polyFunSubmodule Vec2 k :=
  Submodule.sub_mem _ (avgBrokenEdge_mem_polyFunSubmodule Omega mesh v (triangleEdge T i))
    (brokenPolyAt v hT).2

private lemma sq_avg_sub_poly_of_boundaryEdge {Omega : Opens Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
    (hreg : IsRegularOpen (Omega : Set Vec2)) {k : ℕ}
    (v : brokenPolySpace Omega mesh k) {T : Affine.Triangle ℝ Vec2} (hT : T ∈ mesh) (i : Fin 3)
    (hbd : triangleEdge T i ∈ boundaryEdges (Omega : Set Vec2) mesh) (y : Vec2) :
    (avgBrokenEdge Omega mesh v (triangleEdge T i) y -
      (brokenPolyAt v hT : Vec2 → ℝ) y) ^ 2 = 0 := by
  rw [avgBrokenEdge_boundaryEdge hconf hreg v hbd hT i rfl y, sub_self, sq, mul_zero]

private lemma four_mul_sq_avg_sub_poly_of_interiorEdge
    {Omega : Opens Vec2} {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
    (hreg : IsRegularOpen (Omega : Set Vec2)) {k : ℕ}
    (v : brokenPolySpace Omega mesh k) {T : Affine.Triangle ℝ Vec2} (hT : T ∈ mesh) (i : Fin 3)
    (hint : triangleEdge T i ∈ interiorEdges (Omega : Set Vec2) mesh) (y : Vec2) :
    4 * (avgBrokenEdge Omega mesh v (triangleEdge T i) y -
        (brokenPolyAt v hT : Vec2 → ℝ) y) ^ 2 =
      ‖jumpBrokenEdge Omega mesh v (triangleEdge T i) y‖ ^ 2 := by
  classical
  obtain ⟨T₁, hT₁, T₂, hT₂, i₁, i₂, hne, hpair, hi₁, hi₂, hopp, _⟩ :=
    exists_two_triangles_of_mem_interiorEdges hconf hreg hint
  have hjump : ‖jumpBrokenEdge Omega mesh v (triangleEdge T i) y‖ ^ 2 =
      ((brokenPolyAt v hT₁ : Vec2 → ℝ) y - (brokenPolyAt v hT₂ : Vec2 → ℝ) y) ^ 2 := by
    rw [jumpBrokenEdge_interiorEdge v hT₁ hT₂ hne hpair hi₁ hi₂ y, hopp, smul_neg,
      ← sub_eq_add_neg, ← sub_smul, norm_smul, Real.norm_eq_abs, norm_triangleNormal, mul_one,
      sq_abs]
  have hT_mem : T ∈ ({T₁, T₂} : Finset (Affine.Triangle ℝ Vec2)) := by
    rw [← hpair]; exact mem_incidentTriangles_iff.mpr ⟨hT, i, rfl⟩
  rw [avgBrokenEdge_interiorEdge v hT₁ hT₂ hne hpair y, hjump]
  rcases Finset.mem_insert.mp hT_mem with rfl | hT2
  · ring
  · obtain rfl := Finset.mem_singleton.mp hT2; ring

private lemma sq_avg_sub_poly_eq_quarter_jump_if {Omega : Opens Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
    (hreg : IsRegularOpen (Omega : Set Vec2)) {k : ℕ}
    (v : brokenPolySpace Omega mesh k) {T : Affine.Triangle ℝ Vec2} (hT : T ∈ mesh) (i : Fin 3) :
    ∀ y : Vec2,
      (avgBrokenEdge Omega mesh v (triangleEdge T i) y - (brokenPolyAt v hT : Vec2 → ℝ) y) ^ 2 =
        if triangleEdge T i ∈ interiorEdges (Omega : Set Vec2) mesh then
          (1 / 4 : ℝ) * ‖jumpBrokenEdge Omega mesh v (triangleEdge T i) y‖ ^ 2
        else 0 := fun y ↦ by
  classical
  split_ifs with hint
  · linarith [four_mul_sq_avg_sub_poly_of_interiorEdge hconf hreg v hT i hint y]
  · have he_mesh : triangleEdge T i ∈ meshEdges mesh := mem_meshEdges_iff.mpr ⟨T, hT, i, rfl⟩
    have hbd : triangleEdge T i ∈ boundaryEdges (Omega : Set Vec2) mesh := by
      by_contra hnot
      exact hint (mem_interiorEdges_iff.mpr ⟨he_mesh, fun hsub ↦
        hnot (mem_boundaryEdges_iff.mpr ⟨he_mesh, hsub⟩)⟩)
    exact sq_avg_sub_poly_of_boundaryEdge hconf hreg v hT i hbd y

end LocalHelpers

/-! ### 3. Upper Bound $\3bar v \3bar \le C_2 \|v\|_{1, h}$ -/

section UpperBound

private lemma mul_le_young_sq {r a b : ℝ} (hr : 0 < r) :
    a * b ≤ (r / 2) * a ^ 2 + (1 / (2 * r)) * b ^ 2 := by
  have h0 : 0 ≤ (r * a - b) ^ 2 := sq_nonneg _
  have h1 : 2 * r * (a * b) ≤ r ^ 2 * a ^ 2 + b ^ 2 := by nlinarith
  rw [← mul_le_mul_iff_right₀ (by positivity : 0 < 2 * r)]
  calc 2 * r * (a * b) ≤ r ^ 2 * a ^ 2 + b ^ 2 := h1
    _ = 2 * r * ((r / 2) * a ^ 2 + (1 / (2 * r)) * b ^ 2) := by field_simp [hr.ne']

private lemma setIntegral_weakGradElem_sub_grad_sq_le {Omega : Opens Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)} {k : ℕ} {C_tr : ℝ} (hC_tr : 0 < C_tr)
    (v : brokenPolySpace Omega mesh k) {T : Affine.Triangle ℝ Vec2} (hT : T ∈ mesh)
    (htr : ∀ (i : Fin 3) (w : Vec2 → Vec2), w ∈ physicalRTSpace k →
      ∫ y in triangleEdge T i, ⟪w y, triangleNormal T i⟫_ℝ ^ 2 ∂(μHE[1] : Measure Vec2) ≤
        (C_tr ^ 2 / triangleDiam T) * ∫ x in openTriangle T, ‖w x‖ ^ 2) :
    ∫ x in openTriangle T,
        ‖(weakGradElem v hT : Vec2 → Vec2) x - ∇ (brokenPolyAt v hT : Vec2 → ℝ) x‖ ^ 2 ≤
      (3 * C_tr ^ 2 / triangleDiam T) * ∑ i : Fin 3, ∫ y in triangleEdge T i,
        (avgBrokenEdge Omega mesh v (triangleEdge T i) y - (brokenPolyAt v hT : Vec2 → ℝ) y) ^ 2
          ∂(μHE[1] : Measure Vec2) := by
  let p : Vec2 → ℝ := (brokenPolyAt v hT : Vec2 → ℝ)
  let w_fun : Vec2 → Vec2 := fun x ↦ (weakGradElem v hT : Vec2 → Vec2) x - ∇ p x
  have hw_mem : w_fun ∈ physicalRTSpace k :=
    Submodule.sub_mem _ (weakGradElem v hT).2 (gradient_mem_physicalRTSpace (brokenPolyAt v hT).2)
  let w : physicalRTSpace k := ⟨w_fun, hw_mem⟩
  have hid := setIntegral_inner_weakGradElem_sub_grad v hT w
  have hlhs : ∫ x in openTriangle T, ⟪w_fun x, w.1 x⟫_ℝ =
      ∫ x in openTriangle T, ‖w_fun x‖ ^ 2 :=
    setIntegral_congr_fun (isOpen_openTriangle T).measurableSet fun x _ ↦
      real_inner_self_eq_norm_sq (w_fun x)
  have hdiam_pos := triangleDiam_pos T
  let r : ℝ := 3 * C_tr ^ 2 / triangleDiam T
  have hr : 0 < r := by positivity
  have hyoung : ∀ i : Fin 3,
      ∫ y in triangleEdge T i,
          (avgBrokenEdge Omega mesh v (triangleEdge T i) y - p y) *
            ⟪w.1 y, triangleNormal T i⟫_ℝ ∂(μHE[1] : Measure Vec2) ≤
        (r / 2) * (∫ y in triangleEdge T i,
            (avgBrokenEdge Omega mesh v (triangleEdge T i) y - p y) ^ 2
              ∂(μHE[1] : Measure Vec2)) +
          (1 / (2 * r)) * (∫ y in triangleEdge T i,
            ⟪w.1 y, triangleNormal T i⟫_ℝ ^ 2 ∂(μHE[1] : Measure Vec2)) := fun i ↦ by
    have ha_cont := ((contDiff_of_mem_polyFunSubmodule
      (avgBrokenEdge_mem_polyFunSubmodule Omega mesh v (triangleEdge T i))).continuous.sub
      (contDiff_of_mem_polyFunSubmodule (brokenPolyAt v hT).2).continuous)
    have hb_cont : Continuous (fun y ↦ ⟪w.1 y, triangleNormal T i⟫_ℝ) :=
      (continuous_inner (𝕜 := ℝ)).comp ((contDiff_of_mem_physicalRTSpace w.2).continuous.prodMk
        (continuous_const (y := triangleNormal T i)))
    have hint_lhs : IntegrableOn (fun y ↦
          (avgBrokenEdge Omega mesh v (triangleEdge T i) y - p y) * ⟪w.1 y, triangleNormal T i⟫_ℝ)
        (triangleEdge T i) (μHE[1] : Measure Vec2) :=
      integrableOn_edge_cont T i (ha_cont.mul hb_cont)
    have hint_a : IntegrableOn (fun y ↦
          (r / 2) * (avgBrokenEdge Omega mesh v (triangleEdge T i) y - p y) ^ 2)
        (triangleEdge T i) (μHE[1] : Measure Vec2) :=
      integrableOn_edge_cont T i ((continuous_const (y := r / 2)).mul (ha_cont.pow 2))
    have hint_b : IntegrableOn (fun y ↦ (1 / (2 * r)) * ⟪w.1 y, triangleNormal T i⟫_ℝ ^ 2)
        (triangleEdge T i) (μHE[1] : Measure Vec2) :=
      integrableOn_edge_cont T i ((continuous_const (y := 1 / (2 * r))).mul (hb_cont.pow 2))
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add hint_a hint_b]
    refine setIntegral_mono_on hint_lhs (hint_a.add hint_b) (measurableSet_triangleEdge T i)
      fun y _ ↦ ?_
    exact mul_le_young_sq hr
  have hsum_bd : ∫ x in openTriangle T, ‖w_fun x‖ ^ 2 ≤
      (r / 2) * (∑ i : Fin 3, ∫ y in triangleEdge T i,
          (avgBrokenEdge Omega mesh v (triangleEdge T i) y - p y) ^ 2
            ∂(μHE[1] : Measure Vec2)) +
        (1 / (2 * r)) * ∑ i : Fin 3, ∫ y in triangleEdge T i,
          ⟪w.1 y, triangleNormal T i⟫_ℝ ^ 2 ∂(μHE[1] : Measure Vec2) := by
    calc ∫ x in openTriangle T, ‖w_fun x‖ ^ 2
        = ∑ i : Fin 3, ∫ y in triangleEdge T i,
            (avgBrokenEdge Omega mesh v (triangleEdge T i) y - p y) *
              ⟪w.1 y, triangleNormal T i⟫_ℝ ∂(μHE[1] : Measure Vec2) := by rw [← hlhs, hid]
      _ ≤ ∑ i : Fin 3, ((r / 2) * (∫ y in triangleEdge T i,
              (avgBrokenEdge Omega mesh v (triangleEdge T i) y - p y) ^ 2
                ∂(μHE[1] : Measure Vec2)) +
            (1 / (2 * r)) * (∫ y in triangleEdge T i,
              ⟪w.1 y, triangleNormal T i⟫_ℝ ^ 2 ∂(μHE[1] : Measure Vec2))) :=
          Finset.sum_le_sum fun i _ ↦ hyoung i
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have htr_sum : ∑ i : Fin 3, ∫ y in triangleEdge T i,
        ⟪w.1 y, triangleNormal T i⟫_ℝ ^ 2 ∂(μHE[1] : Measure Vec2) ≤
      3 * ((C_tr ^ 2 / triangleDiam T) * ∫ x in openTriangle T, ‖w_fun x‖ ^ 2) := by
    have h3 : (3 : ℝ) * ((C_tr ^ 2 / triangleDiam T) * ∫ x in openTriangle T, ‖w_fun x‖ ^ 2) =
        ∑ _ : Fin 3, (C_tr ^ 2 / triangleDiam T) * ∫ x in openTriangle T, ‖w_fun x‖ ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
    rw [h3]; exact Finset.sum_le_sum fun i _ ↦ htr i w_fun hw_mem
  have hcoef : (1 / (2 * r)) * (3 * (C_tr ^ 2 / triangleDiam T)) = 1 / 2 := by
    dsimp only [r]; field_simp [hC_tr.ne', hdiam_pos.ne']
  have hle : ∫ x in openTriangle T, ‖w_fun x‖ ^ 2 ≤
      (r / 2) * (∑ i : Fin 3, ∫ y in triangleEdge T i,
          (avgBrokenEdge Omega mesh v (triangleEdge T i) y - p y) ^ 2
            ∂(μHE[1] : Measure Vec2)) +
        (1 / 2) * ∫ x in openTriangle T, ‖w_fun x‖ ^ 2 := by
    calc ∫ x in openTriangle T, ‖w_fun x‖ ^ 2
        ≤ (r / 2) * (∑ i : Fin 3, ∫ y in triangleEdge T i,
              (avgBrokenEdge Omega mesh v (triangleEdge T i) y - p y) ^ 2
                ∂(μHE[1] : Measure Vec2)) +
            (1 / (2 * r)) * ∑ i : Fin 3, ∫ y in triangleEdge T i,
              ⟪w.1 y, triangleNormal T i⟫_ℝ ^ 2 ∂(μHE[1] : Measure Vec2) := hsum_bd
      _ ≤ (r / 2) * (∑ i : Fin 3, ∫ y in triangleEdge T i,
              (avgBrokenEdge Omega mesh v (triangleEdge T i) y - p y) ^ 2
                ∂(μHE[1] : Measure Vec2)) +
            (1 / (2 * r)) * (3 * ((C_tr ^ 2 / triangleDiam T) *
              ∫ x in openTriangle T, ‖w_fun x‖ ^ 2)) := by gcongr
      _ = (r / 2) * (∑ i : Fin 3, ∫ y in triangleEdge T i,
              (avgBrokenEdge Omega mesh v (triangleEdge T i) y - p y) ^ 2
                ∂(μHE[1] : Measure Vec2)) +
            (1 / (2 * r) * (3 * (C_tr ^ 2 / triangleDiam T))) *
              ∫ x in openTriangle T, ‖w_fun x‖ ^ 2 := by ring
      _ = _ := by rw [hcoef]
  linarith

/-- **Upper bound** (`\label{thm:ss-weak-grad-broken-h1-equiv}`): for every `k : ℕ` and `σ > 0`,
there exists `C₂ > 0` depending only on `k` and `σ` such that on every `σ`-shape-regular
conforming triangulation, `weakGradNorm hconf hreg v ≤ C₂ * brokenH1Norm Omega mesh v`. -/
theorem exists_weakGradNorm_le_brokenH1Norm (k : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    ∃ C₂ > 0, ∀ {Omega : Opens Vec2} {mesh : Finset (Affine.Triangle ℝ Vec2)}
      (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
      (hreg : IsRegularOpen (Omega : Set Vec2)),
      IsShapeRegularMesh σ mesh →
      ∀ v : brokenPolySpace Omega mesh k,
        weakGradNorm hconf hreg v ≤ C₂ * brokenH1Norm Omega mesh v := by
  classical
  obtain ⟨C_tr, hC_tr, htr⟩ := exists_triangle_rt_normal_trace_bound k hσ
  let C₂ : ℝ := Real.sqrt (max 2 (3 * C_tr ^ 2))
  refine ⟨C₂, Real.sqrt_pos.mpr (lt_of_lt_of_le (by norm_num) (le_max_left 2 _)),
    fun {Omega mesh} hconf hreg hmesh v ↦ ?_⟩
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (brokenH1Norm_nonneg Omega mesh v))
  rw [mul_pow, Real.sq_sqrt (le_trans (by norm_num) (le_max_left 2 _)), brokenH1Norm_sq_eq,
    weakGradNorm_sq_eq]
  have htri_bd : ∀ T : mesh, ∫ x in openTriangle T.1, ‖(weakGradElem v T.2 : Vec2 → Vec2) x‖ ^ 2 ≤
      2 * (∫ x in openTriangle T.1, ‖∇ (brokenPolyAt v T.2 : Vec2 → ℝ) x‖ ^ 2) +
        (3 / 2) * C_tr ^ 2 * ∑ i : Fin 3,
          if triangleEdge T.1 i ∈ interiorEdges (Omega : Set Vec2) mesh then
            (Metric.diam (triangleEdge T.1 i))⁻¹ *
              ∫ y in triangleEdge T.1 i, ‖jumpBrokenEdge Omega mesh v (triangleEdge T.1 i) y‖ ^ 2
                ∂(μHE[1] : Measure Vec2)
          else 0 := fun T ↦ by
    let p : Vec2 → ℝ := (brokenPolyAt v T.2 : Vec2 → ℝ)
    have hw_cd := (contDiff_of_mem_physicalRTSpace (weakGradElem v T.2).2).continuous
    have hg_cd :=
      (contDiff_gradient (contDiff_of_mem_polyFunSubmodule (brokenPolyAt v T.2).2)).continuous
    have hdiff_cd := hw_cd.sub hg_cd
    have hpt_le : ∫ x in openTriangle T.1, ‖(weakGradElem v T.2 : Vec2 → Vec2) x‖ ^ 2 ≤
        2 * (∫ x in openTriangle T.1, ‖(weakGradElem v T.2 : Vec2 → Vec2) x - ∇ p x‖ ^ 2) +
          2 * ∫ x in openTriangle T.1, ‖∇ p x‖ ^ 2 := by
      have hint1 : IntegrableOn (fun x ↦ 2 * ‖(weakGradElem v T.2 : Vec2 → Vec2) x - ∇ p x‖ ^ 2)
          (openTriangle T.1) volume :=
        integrableOn_tri_cont T.1 (continuous_const.mul (hdiff_cd.norm.pow 2))
      have hint2 : IntegrableOn (fun x ↦ 2 * ‖∇ p x‖ ^ 2) (openTriangle T.1) volume :=
        integrableOn_tri_cont T.1 (continuous_const.mul (hg_cd.norm.pow 2))
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add hint1 hint2]
      refine setIntegral_mono_on (integrableOn_tri_cont T.1 (hw_cd.norm.pow 2))
        (hint1.add hint2) (isOpen_openTriangle T.1).measurableSet fun x _ ↦ ?_
      have hn : ‖(weakGradElem v T.2 : Vec2 → Vec2) x‖ ≤
          ‖(weakGradElem v T.2 : Vec2 → Vec2) x - ∇ p x‖ + ‖∇ p x‖ :=
        (norm_add_le _ _).trans_eq' (by rw [sub_add_cancel])
      have hsq : ‖(weakGradElem v T.2 : Vec2 → Vec2) x‖ ^ 2 ≤
          (‖(weakGradElem v T.2 : Vec2 → Vec2) x - ∇ p x‖ + ‖∇ p x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hn 2
      nlinarith [sq_nonneg (‖(weakGradElem v T.2 : Vec2 → Vec2) x - ∇ p x‖ - ‖∇ p x‖)]
    have hsub_le := setIntegral_weakGradElem_sub_grad_sq_le hC_tr v T.2
      (htr ((isShapeRegularMesh_iff σ mesh).mp hmesh T.1 T.2))
    have hedg_le : (3 * C_tr ^ 2 / triangleDiam T.1) * ∑ i : Fin 3,
          ∫ y in triangleEdge T.1 i,
            (avgBrokenEdge Omega mesh v (triangleEdge T.1 i) y - p y) ^ 2
              ∂(μHE[1] : Measure Vec2) ≤
        (3 / 4) * C_tr ^ 2 * ∑ i : Fin 3,
          if triangleEdge T.1 i ∈ interiorEdges (Omega : Set Vec2) mesh then
            (Metric.diam (triangleEdge T.1 i))⁻¹ *
              ∫ y in triangleEdge T.1 i,
                ‖jumpBrokenEdge Omega mesh v (triangleEdge T.1 i) y‖ ^ 2 ∂(μHE[1] : Measure Vec2)
          else 0 := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hcongr : ∫ y in triangleEdge T.1 i,
            (avgBrokenEdge Omega mesh v (triangleEdge T.1 i) y - p y) ^ 2
              ∂(μHE[1] : Measure Vec2) =
          if triangleEdge T.1 i ∈ interiorEdges (Omega : Set Vec2) mesh then
            (1 / 4 : ℝ) * ∫ y in triangleEdge T.1 i,
              ‖jumpBrokenEdge Omega mesh v (triangleEdge T.1 i) y‖ ^ 2 ∂(μHE[1] : Measure Vec2)
          else 0 := by
        split_ifs with hint
        · rw [← integral_const_mul]
          refine setIntegral_congr_fun (measurableSet_triangleEdge T.1 i) fun y _ ↦ ?_
          have h4 := sq_avg_sub_poly_eq_quarter_jump_if hconf hreg v T.2 i y
          simp only [hint, ↓reduceIte] at h4
          exact h4
        · refine setIntegral_eq_zero_of_forall_eq_zero fun y _ ↦ ?_
          have h4 := sq_avg_sub_poly_eq_quarter_jump_if hconf hreg v T.2 i y
          simp only [hint, ↓reduceIte] at h4
          exact h4
      rw [hcongr]
      split_ifs with hint
      · have hinv : (triangleDiam T.1)⁻¹ ≤ (Metric.diam (triangleEdge T.1 i))⁻¹ := by
          rw [diam_triangleEdge]
          exact inv_anti₀ (triangleEdgeLength_pos T.1 i) (triangleEdgeLength_le_triangleDiam T.1 i)
        have hint_nn : 0 ≤ ∫ y in triangleEdge T.1 i,
            ‖jumpBrokenEdge Omega mesh v (triangleEdge T.1 i) y‖ ^ 2 ∂(μHE[1] : Measure Vec2) :=
          integral_nonneg fun _ ↦ sq_nonneg _
        calc (3 * C_tr ^ 2 / triangleDiam T.1) * ((1 / 4 : ℝ) * ∫ y in triangleEdge T.1 i,
                ‖jumpBrokenEdge Omega mesh v (triangleEdge T.1 i) y‖ ^ 2 ∂(μHE[1] : Measure Vec2))
            = (3 / 4 : ℝ) * C_tr ^ 2 * ((triangleDiam T.1)⁻¹ * ∫ y in triangleEdge T.1 i,
                ‖jumpBrokenEdge Omega mesh v (triangleEdge T.1 i) y‖ ^ 2
                  ∂(μHE[1] : Measure Vec2)) := by ring
          _ ≤ (3 / 4 : ℝ) * C_tr ^ 2 * ((Metric.diam (triangleEdge T.1 i))⁻¹ *
                ∫ y in triangleEdge T.1 i,
                  ‖jumpBrokenEdge Omega mesh v (triangleEdge T.1 i) y‖ ^ 2
                    ∂(μHE[1] : Measure Vec2)) := by gcongr
      · simp
    calc ∫ x in openTriangle T.1, ‖(weakGradElem v T.2 : Vec2 → Vec2) x‖ ^ 2
        ≤ 2 * (∫ x in openTriangle T.1,
            ‖(weakGradElem v T.2 : Vec2 → Vec2) x - ∇ p x‖ ^ 2) +
            2 * ∫ x in openTriangle T.1, ‖∇ p x‖ ^ 2 := hpt_le
      _ ≤ 2 * ((3 * C_tr ^ 2 / triangleDiam T.1) * ∑ i : Fin 3, ∫ y in triangleEdge T.1 i,
            (avgBrokenEdge Omega mesh v (triangleEdge T.1 i) y - p y) ^ 2
              ∂(μHE[1] : Measure Vec2)) +
            2 * ∫ x in openTriangle T.1, ‖∇ p x‖ ^ 2 := by gcongr
      _ ≤ 2 * ((3 / 4) * C_tr ^ 2 * ∑ i : Fin 3,
            if triangleEdge T.1 i ∈ interiorEdges (Omega : Set Vec2) mesh then
              (Metric.diam (triangleEdge T.1 i))⁻¹ * ∫ y in triangleEdge T.1 i,
                ‖jumpBrokenEdge Omega mesh v (triangleEdge T.1 i) y‖ ^ 2 ∂(μHE[1] : Measure Vec2)
            else 0) +
            2 * ∫ x in openTriangle T.1, ‖∇ p x‖ ^ 2 := by gcongr
      _ = _ := by ring
  let F : Affine.Triangle ℝ Vec2 → Fin 3 → ℝ := fun T i ↦
    if triangleEdge T i ∈ interiorEdges (Omega : Set Vec2) mesh then
      (Metric.diam (triangleEdge T i))⁻¹ *
        ∫ y in triangleEdge T i, ‖jumpBrokenEdge Omega mesh v (triangleEdge T i) y‖ ^ 2
          ∂(μHE[1] : Measure Vec2)
    else 0
  have hsum_F : ∑ T ∈ mesh.attach, ∑ i : Fin 3, F T.1 i =
      2 * ∑ e ∈ interiorEdges (Omega : Set Vec2) mesh,
        (Metric.diam e)⁻¹ * ∫ y in e, ‖jumpBrokenEdge Omega mesh v e y‖ ^ 2
          ∂(μHE[1] : Measure Vec2) := by
    rw [Finset.sum_attach mesh (fun T ↦ ∑ i : Fin 3, F T i),
      sum_triangleEdge_eq_boundary_add_interior Omega mesh F]
    have hb0 : ∑ e ∈ boundaryEdges (Omega : Set Vec2) mesh,
        ∑ T ∈ incidentTriangles mesh e, F T (edgeIndexOf T e) = 0 := by
      refine Finset.sum_eq_zero fun e he ↦ Finset.sum_eq_zero fun T hT ↦ ?_
      have he_eq : triangleEdge T (edgeIndexOf T e) = e :=
        triangleEdge_edgeIndexOf (mem_incidentTriangles_iff.mp hT).2
      have hnot : e ∉ interiorEdges (Omega : Set Vec2) mesh := by
        rw [mem_interiorEdges_iff]; exact fun h ↦ h.2 (mem_boundaryEdges_iff.mp he).2
      dsimp only [F]; rw [he_eq]; simp only [hnot, ↓reduceIte]
    have hi2 : ∑ e ∈ interiorEdges (Omega : Set Vec2) mesh,
        ∑ T ∈ incidentTriangles mesh e, F T (edgeIndexOf T e) =
        ∑ e ∈ interiorEdges (Omega : Set Vec2) mesh, 2 * ((Metric.diam e)⁻¹ *
          ∫ y in e, ‖jumpBrokenEdge Omega mesh v e y‖ ^ 2 ∂(μHE[1] : Measure Vec2)) := by
      refine Finset.sum_congr rfl fun e he ↦ ?_
      obtain ⟨T₁, _, T₂, _, i₁, i₂, _, _, hi₁, hi₂, _, hadd⟩ :=
        sum_incidentTriangles_interiorEdge_eq_add hconf hreg F he
      rw [hadd]; dsimp only [F]; rw [hi₁, hi₂]; simp only [he, ↓reduceIte]; ring
    rw [hb0, zero_add, hi2, ← Finset.mul_sum]
  calc ∑ T ∈ mesh.attach, ∫ x in openTriangle T.1, ‖(weakGradElem v T.2 : Vec2 → Vec2) x‖ ^ 2
      ≤ ∑ T ∈ mesh.attach, (2 * (∫ x in openTriangle T.1,
            ‖∇ (brokenPolyAt v T.2 : Vec2 → ℝ) x‖ ^ 2) +
          (3 / 2) * C_tr ^ 2 * ∑ i : Fin 3, F T.1 i) :=
        Finset.sum_le_sum fun T _ ↦ htri_bd T
    _ = 2 * (∑ T ∈ mesh.attach, ∫ x in openTriangle T.1,
            ‖∇ (brokenPolyAt v T.2 : Vec2 → ℝ) x‖ ^ 2) +
          (3 * C_tr ^ 2) * ∑ e ∈ interiorEdges (Omega : Set Vec2) mesh,
            (Metric.diam e)⁻¹ * ∫ y in e, ‖jumpBrokenEdge Omega mesh v e y‖ ^ 2
              ∂(μHE[1] : Measure Vec2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum_F]; ring
    _ ≤ max 2 (3 * C_tr ^ 2) * brokenH1NormSq Omega mesh v := by
        rw [brokenH1NormSq_def, mul_add]
        refine add_le_add (mul_le_mul_of_nonneg_right (le_max_left 2 _)
          (Finset.sum_nonneg fun T _ ↦
            setIntegral_nonneg (isOpen_openTriangle T.1).measurableSet fun _ _ ↦ sq_nonneg _))
          (mul_le_mul_of_nonneg_right (le_max_right 2 _)
            (Finset.sum_nonneg fun e _ ↦ mul_nonneg (inv_nonneg.mpr Metric.diam_nonneg)
              (integral_nonneg fun _ ↦ sq_nonneg _)))

end UpperBound

/-! ### 4. Lower Bound $C_1 \|v\|_{1, h} \le \3bar v \3bar$ and $V_h^0$ Definiteness -/

section LowerBound

private lemma cauchy_schwarz_openTriangle (T : Affine.Triangle ℝ Vec2) {u v : Vec2 → Vec2}
    (hu : Continuous u) (hv : Continuous v) :
    |∫ x in openTriangle T, ⟪u x, v x⟫_ℝ| ≤
      Real.sqrt (∫ x in openTriangle T, ‖u x‖ ^ 2) *
        Real.sqrt (∫ x in openTriangle T, ‖v x‖ ^ 2) := by
  have : IsFiniteMeasure (volume.restrict (openTriangle T)) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact lt_of_le_of_lt (measure_mono subset_closure)
          (isBounded_openTriangle T).isCompact_closure.measure_lt_top⟩
  have hmu := memLp_of_continuous volume (isOpen_openTriangle T).measurableSet
    (isBounded_openTriangle T) 2 hu
  have hmv := memLp_of_continuous volume (isOpen_openTriangle T).measurableSet
    (isBounded_openTriangle T) 2 hv
  have h1 : |inner ℝ (hmu.toLp u) (hmv.toLp v)| ≤ ‖hmu.toLp u‖ * ‖hmv.toLp v‖ :=
    abs_real_inner_le_norm _ _
  have hinn : inner ℝ (hmu.toLp u) (hmv.toLp v) = ∫ x in openTriangle T, ⟪u x, v x⟫_ℝ := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hmu.coeFn_toLp, hmv.coeFn_toLp] with x hxu hxv
    rw [hxu, hxv, real_inner_comm]
  have hnu : ‖hmu.toLp u‖ = Real.sqrt (∫ x in openTriangle T, ‖u x‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_l2_vec2_sq]
    congr 1; refine integral_congr_ae ?_
    filter_upwards [hmu.coeFn_toLp] with x hx; rw [hx]
  have hnv : ‖hmv.toLp v‖ = Real.sqrt (∫ x in openTriangle T, ‖v x‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_l2_vec2_sq]
    congr 1; refine integral_congr_ae ?_
    filter_upwards [hmv.coeFn_toLp] with x hx; rw [hx]
  rwa [hinn, hnu, hnv] at h1

private lemma edge_avg_sub_poly_le_weakGradElem {Omega : Opens Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)} {k : ℕ} {σ C_lift : ℝ}
    (hC_lift : 0 < C_lift)
    (hlift : ∀ {T : Affine.Triangle ℝ Vec2}, IsShapeRegularTriangle σ T →
      ∀ (i₀ : Fin 3) {r : Vec2 → ℝ}, r ∈ Module.polyFunSubmodule Vec2 k →
        ∃ τ ∈ physicalRTSpace k,
          (∀ q ∈ Module.polyFunSubmodule Vec2 k,
            ∫ y in triangleEdge T i₀, ⟪τ y, triangleNormal T i₀⟫_ℝ * q y
              ∂(μHE[1] : Measure Vec2) =
              ∫ y in triangleEdge T i₀, r y * q y ∂(μHE[1] : Measure Vec2)) ∧
          (∀ i : Fin 3, i ≠ i₀ → ∀ q ∈ Module.polyFunSubmodule Vec2 k,
            ∫ y in triangleEdge T i, ⟪τ y, triangleNormal T i⟫_ℝ * q y
              ∂(μHE[1] : Measure Vec2) = 0) ∧
          (1 ≤ k → ∀ w ∈ physicalBDMSpace (k - 1),
            ∫ x in openTriangle T, ⟪τ x, w x⟫_ℝ = 0) ∧
          Real.sqrt (∫ x in openTriangle T, ‖τ x‖ ^ 2) ≤
            C_lift * Real.sqrt (triangleDiam T) *
              Real.sqrt (∫ y in triangleEdge T i₀, (r y) ^ 2 ∂(μHE[1] : Measure Vec2)))
    {T : Affine.Triangle ℝ Vec2} (hT : T ∈ mesh) (hregT : IsShapeRegularTriangle σ T)
    (v : brokenPolySpace Omega mesh k) (i₀ : Fin 3) :
    (triangleDiam T)⁻¹ * ∫ y in triangleEdge T i₀,
        (avgBrokenEdge Omega mesh v (triangleEdge T i₀) y -
          (brokenPolyAt v hT : Vec2 → ℝ) y) ^ 2 ∂(μHE[1] : Measure Vec2) ≤
      C_lift ^ 2 * ∫ x in openTriangle T, ‖(weakGradElem v hT : Vec2 → Vec2) x‖ ^ 2 := by
  let r_i : Vec2 → ℝ := fun y ↦
    avgBrokenEdge Omega mesh v (triangleEdge T i₀) y - (brokenPolyAt v hT : Vec2 → ℝ) y
  have hr_mem : r_i ∈ Module.polyFunSubmodule Vec2 k := avg_sub_poly_mem_polyFunSubmodule v hT i₀
  obtain ⟨τ_fun, hτ_mem, hτ_i0, hτ_ne, hτ_int, hτ_norm⟩ := hlift hregT i₀ hr_mem
  let τ : physicalRTSpace k := ⟨τ_fun, hτ_mem⟩
  have hwg_cd := (contDiff_of_mem_physicalRTSpace (weakGradElem v hT).2).continuous
  have htau_cd := (contDiff_of_mem_physicalRTSpace hτ_mem).continuous
  have hgrad_cd :=
    (contDiff_gradient (contDiff_of_mem_polyFunSubmodule (brokenPolyAt v hT).2)).continuous
  have hgrad_zero : ∫ x in openTriangle T,
      ⟪∇ (brokenPolyAt v hT : Vec2 → ℝ) x, τ_fun x⟫_ℝ = 0 := by
    by_cases hk : 1 ≤ k
    · have h0 := hτ_int hk _
        (gradient_mem_physicalBDMSpace_pred_of_mem_polyFunSubmodule hk (brokenPolyAt v hT).2)
      refine Eq.trans ?_ h0
      exact setIntegral_congr_fun (isOpen_openTriangle T).measurableSet fun _ _ ↦
        real_inner_comm _ _
    · have hk0 : k = 0 := Nat.eq_zero_of_not_pos hk
      subst hk0
      rw [gradient_eq_zero_of_mem_polyFunSubmodule_zero (brokenPolyAt v hT).2]
      simp
  have hid := setIntegral_inner_weakGradElem_sub_grad v hT τ
  have hsplit : ∫ x in openTriangle T,
        ⟪(weakGradElem v hT : Vec2 → Vec2) x - ∇ (brokenPolyAt v hT : Vec2 → ℝ) x, τ.1 x⟫_ℝ =
      (∫ x in openTriangle T, ⟪(weakGradElem v hT : Vec2 → Vec2) x, τ_fun x⟫_ℝ) -
        ∫ x in openTriangle T, ⟪∇ (brokenPolyAt v hT : Vec2 → ℝ) x, τ_fun x⟫_ℝ := by
    have hfn : (fun x ↦ ⟪(weakGradElem v hT : Vec2 → Vec2) x -
          ∇ (brokenPolyAt v hT : Vec2 → ℝ) x, τ.1 x⟫_ℝ) =
        fun x ↦ ⟪(weakGradElem v hT : Vec2 → Vec2) x, τ_fun x⟫_ℝ -
          ⟪∇ (brokenPolyAt v hT : Vec2 → ℝ) x, τ_fun x⟫_ℝ :=
      funext fun x ↦ inner_sub_left _ _ _
    rw [hfn, integral_sub (integrableOn_tri_cont T (hwg_cd.inner htau_cd))
      (integrableOn_tri_cont T (hgrad_cd.inner htau_cd))]
  have hedge_sum : ∑ i : Fin 3, ∫ y in triangleEdge T i,
        (avgBrokenEdge Omega mesh v (triangleEdge T i) y - (brokenPolyAt v hT : Vec2 → ℝ) y) *
          ⟪τ.1 y, triangleNormal T i⟫_ℝ ∂(μHE[1] : Measure Vec2) =
      ∫ y in triangleEdge T i₀, (r_i y) ^ 2 ∂(μHE[1] : Measure Vec2) := by
    rw [Finset.sum_eq_single i₀]
    · have hcongr : ∫ y in triangleEdge T i₀, r_i y * ⟪τ.1 y, triangleNormal T i₀⟫_ℝ
            ∂(μHE[1] : Measure Vec2) =
          ∫ y in triangleEdge T i₀, ⟪τ_fun y, triangleNormal T i₀⟫_ℝ * r_i y
            ∂(μHE[1] : Measure Vec2) :=
        setIntegral_congr_fun (measurableSet_triangleEdge T i₀) fun _ _ ↦ mul_comm _ _
      rw [hcongr, hτ_i0 r_i hr_mem]
      exact setIntegral_congr_fun (measurableSet_triangleEdge T i₀) fun y _ ↦ (sq _).symm
    · intro i _ hne
      have hcongr : ∫ y in triangleEdge T i,
            (avgBrokenEdge Omega mesh v (triangleEdge T i) y - (brokenPolyAt v hT : Vec2 → ℝ) y) *
              ⟪τ.1 y, triangleNormal T i⟫_ℝ ∂(μHE[1] : Measure Vec2) =
          ∫ y in triangleEdge T i, ⟪τ_fun y, triangleNormal T i⟫_ℝ *
            (avgBrokenEdge Omega mesh v (triangleEdge T i) y - (brokenPolyAt v hT : Vec2 → ℝ) y)
              ∂(μHE[1] : Measure Vec2) :=
        setIntegral_congr_fun (measurableSet_triangleEdge T i) fun _ _ ↦ mul_comm _ _
      rw [hcongr]
      exact hτ_ne i hne _ (avg_sub_poly_mem_polyFunSubmodule v hT i)
    · intro hnot; exact False.elim (hnot (Finset.mem_univ i₀))
  let I_edge : ℝ := ∫ y in triangleEdge T i₀, (r_i y) ^ 2 ∂(μHE[1] : Measure Vec2)
  let I_wg : ℝ := ∫ x in openTriangle T, ‖(weakGradElem v hT : Vec2 → Vec2) x‖ ^ 2
  have hI_edge_nn : 0 ≤ I_edge := integral_nonneg fun _ ↦ sq_nonneg _
  have hI_wg_nn : 0 ≤ I_wg :=
    setIntegral_nonneg (isOpen_openTriangle T).measurableSet fun _ _ ↦ sq_nonneg _
  have hI_eq : I_edge = ∫ x in openTriangle T,
      ⟪(weakGradElem v hT : Vec2 → Vec2) x, τ_fun x⟫_ℝ := by
    have h1 := hsplit.symm.trans (hid.trans hedge_sum)
    rw [hgrad_zero, sub_zero] at h1
    exact h1.symm
  have hcs : I_edge ≤ Real.sqrt I_wg * (C_lift * Real.sqrt (triangleDiam T) * Real.sqrt I_edge) :=
    calc I_edge ≤ |I_edge| := le_abs_self _
      _ = |∫ x in openTriangle T, ⟪(weakGradElem v hT : Vec2 → Vec2) x, τ_fun x⟫_ℝ| :=
          congrArg abs hI_eq
      _ ≤ Real.sqrt I_wg * Real.sqrt (∫ x in openTriangle T, ‖τ_fun x‖ ^ 2) :=
          cauchy_schwarz_openTriangle T hwg_cd htau_cd
      _ ≤ Real.sqrt I_wg * (C_lift * Real.sqrt (triangleDiam T) * Real.sqrt I_edge) :=
          mul_le_mul_of_nonneg_left hτ_norm (Real.sqrt_nonneg _)
  rcases eq_or_lt_of_le hI_edge_nn with h0 | hpos
  · have hz : I_edge = 0 := h0.symm
    change (triangleDiam T)⁻¹ * I_edge ≤ C_lift ^ 2 * I_wg
    rw [hz, mul_zero]
    exact mul_nonneg (sq_nonneg _) hI_wg_nn
  · have hrt_pos : 0 < Real.sqrt I_edge := Real.sqrt_pos.mpr hpos
    have hrt_le : Real.sqrt I_edge ≤ C_lift * Real.sqrt (triangleDiam T) * Real.sqrt I_wg := by
      have hmul : Real.sqrt I_edge * Real.sqrt I_edge ≤
          (C_lift * Real.sqrt (triangleDiam T) * Real.sqrt I_wg) * Real.sqrt I_edge := by
        calc Real.sqrt I_edge * Real.sqrt I_edge = I_edge := Real.mul_self_sqrt hI_edge_nn
          _ ≤ Real.sqrt I_wg * (C_lift * Real.sqrt (triangleDiam T) * Real.sqrt I_edge) := hcs
          _ = (C_lift * Real.sqrt (triangleDiam T) * Real.sqrt I_wg) * Real.sqrt I_edge := by ring
      exact le_of_mul_le_mul_right hmul hrt_pos
    have hsq : I_edge ≤ C_lift ^ 2 * triangleDiam T * I_wg := by
      have hp := pow_le_pow_left₀ hrt_pos.le hrt_le 2
      rw [Real.sq_sqrt hI_edge_nn, mul_pow, mul_pow, Real.sq_sqrt (triangleDiam_pos T).le,
        Real.sq_sqrt hI_wg_nn] at hp
      exact hp
    have hdiv := mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr (triangleDiam_pos T).le)
    refine hdiv.trans_eq ?_
    dsimp only [I_wg]; field_simp [(triangleDiam_pos T).ne']

private lemma neg_mul_le_young_sq {r a b : ℝ} (hr : 0 < r) :
    -(a * b) ≤ (r / 2) * a ^ 2 + (1 / (2 * r)) * b ^ 2 := by
  have h1 := mul_le_young_sq hr (a := -a) (b := b)
  simpa only [neg_mul, neg_sq] using h1

private lemma setIntegral_grad_sq_le_weakGradElem {Omega : Opens Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)} {k : ℕ} {σ C_tr C_lift : ℝ}
    (hC_tr : 0 < C_tr) (hC_lift : 0 < C_lift)
    (htr : ∀ {T : Affine.Triangle ℝ Vec2}, IsShapeRegularTriangle σ T →
      ∀ (i : Fin 3) (w : Vec2 → Vec2), w ∈ physicalRTSpace k →
        ∫ y in triangleEdge T i, ⟪w y, triangleNormal T i⟫_ℝ ^ 2 ∂(μHE[1] : Measure Vec2) ≤
          (C_tr ^ 2 / triangleDiam T) * ∫ x in openTriangle T, ‖w x‖ ^ 2)
    (hlift : ∀ {T : Affine.Triangle ℝ Vec2}, IsShapeRegularTriangle σ T →
      ∀ (i₀ : Fin 3) {r : Vec2 → ℝ}, r ∈ Module.polyFunSubmodule Vec2 k →
        ∃ τ ∈ physicalRTSpace k,
          (∀ q ∈ Module.polyFunSubmodule Vec2 k,
            ∫ y in triangleEdge T i₀, ⟪τ y, triangleNormal T i₀⟫_ℝ * q y
              ∂(μHE[1] : Measure Vec2) =
              ∫ y in triangleEdge T i₀, r y * q y ∂(μHE[1] : Measure Vec2)) ∧
          (∀ i : Fin 3, i ≠ i₀ → ∀ q ∈ Module.polyFunSubmodule Vec2 k,
            ∫ y in triangleEdge T i, ⟪τ y, triangleNormal T i⟫_ℝ * q y
              ∂(μHE[1] : Measure Vec2) = 0) ∧
          (1 ≤ k → ∀ w ∈ physicalBDMSpace (k - 1),
            ∫ x in openTriangle T, ⟪τ x, w x⟫_ℝ = 0) ∧
          Real.sqrt (∫ x in openTriangle T, ‖τ x‖ ^ 2) ≤
            C_lift * Real.sqrt (triangleDiam T) *
              Real.sqrt (∫ y in triangleEdge T i₀, (r y) ^ 2 ∂(μHE[1] : Measure Vec2)))
    {T : Affine.Triangle ℝ Vec2} (hT : T ∈ mesh) (hregT : IsShapeRegularTriangle σ T)
    (v : brokenPolySpace Omega mesh k) :
    ∫ x in openTriangle T, ‖∇ (brokenPolyAt v hT : Vec2 → ℝ) x‖ ^ 2 ≤
      2 * (1 + 9 * C_tr ^ 2 * C_lift ^ 2) *
        ∫ x in openTriangle T, ‖(weakGradElem v hT : Vec2 → Vec2) x‖ ^ 2 := by
  let p : Vec2 → ℝ := (brokenPolyAt v hT : Vec2 → ℝ)
  let w_fun : Vec2 → Vec2 := (weakGradElem v hT : Vec2 → Vec2)
  have hg_mem : ∇ p ∈ physicalRTSpace k := gradient_mem_physicalRTSpace (brokenPolyAt v hT).2
  let g : physicalRTSpace k := ⟨∇ p, hg_mem⟩
  have hw_cd := (contDiff_of_mem_physicalRTSpace (weakGradElem v hT).2).continuous
  have hg_cd :=
    (contDiff_gradient (contDiff_of_mem_polyFunSubmodule (brokenPolyAt v hT).2)).continuous
  have hsplit : ∫ x in openTriangle T, ⟪w_fun x - ∇ p x, g.1 x⟫_ℝ =
      (∫ x in openTriangle T, ⟪w_fun x, ∇ p x⟫_ℝ) -
        ∫ x in openTriangle T, ‖∇ p x‖ ^ 2 := by
    have h1 := integral_sub (integrableOn_tri_cont T (hw_cd.inner hg_cd))
      (integrableOn_tri_cont T (hg_cd.norm.pow 2))
    refine (setIntegral_congr_fun (isOpen_openTriangle T).measurableSet fun x _ ↦ ?_).trans h1
    change ⟪w_fun x - ∇ p x, ∇ p x⟫_ℝ = _
    rw [inner_sub_left, real_inner_self_eq_norm_sq]; rfl
  have hid := setIntegral_inner_weakGradElem_sub_grad v hT g
  have hgrad_eq : ∫ x in openTriangle T, ‖∇ p x‖ ^ 2 =
      (∫ x in openTriangle T, ⟪w_fun x, ∇ p x⟫_ℝ) +
        ∑ i : Fin 3, ∫ y in triangleEdge T i,
          -((avgBrokenEdge Omega mesh v (triangleEdge T i) y - p y) *
            ⟪∇ p y, triangleNormal T i⟫_ℝ) ∂(μHE[1] : Measure Vec2) := by
    have hneg : ∑ i : Fin 3, ∫ y in triangleEdge T i,
          -((avgBrokenEdge Omega mesh v (triangleEdge T i) y - p y) *
            ⟪∇ p y, triangleNormal T i⟫_ℝ) ∂(μHE[1] : Measure Vec2) =
        -(∑ i : Fin 3, ∫ y in triangleEdge T i,
          (avgBrokenEdge Omega mesh v (triangleEdge T i) y - p y) *
            ⟪g.1 y, triangleNormal T i⟫_ℝ ∂(μHE[1] : Measure Vec2)) := by
      simp_rw [integral_neg, Finset.sum_neg_distrib]; rfl
    rw [hneg]; linarith [hsplit.symm.trans hid]
  have hinner_bd : ∫ x in openTriangle T, ⟪w_fun x, ∇ p x⟫_ℝ ≤
      (∫ x in openTriangle T, ‖w_fun x‖ ^ 2) +
        (1 / 4 : ℝ) * ∫ x in openTriangle T, ‖∇ p x‖ ^ 2 := by
    have hint1 : IntegrableOn (fun x ↦ ‖w_fun x‖ ^ 2) (openTriangle T) volume :=
      integrableOn_tri_cont T (hw_cd.norm.pow 2)
    have hint2 : IntegrableOn (fun x ↦ (1 / 4 : ℝ) * ‖∇ p x‖ ^ 2) (openTriangle T) volume :=
      integrableOn_tri_cont T ((continuous_const (y := (1 / 4 : ℝ))).mul (hg_cd.norm.pow 2))
    rw [← integral_const_mul, ← integral_add hint1 hint2]
    refine setIntegral_mono_on (integrableOn_tri_cont T (hw_cd.inner hg_cd))
      (hint1.add hint2) (isOpen_openTriangle T).measurableSet fun x _ ↦ ?_
    have hcs := real_inner_le_norm (w_fun x) (∇ p x)
    nlinarith [sq_nonneg (‖w_fun x‖ - ‖∇ p x‖ / 2)]
  let r : ℝ := 6 * C_tr ^ 2 / triangleDiam T
  have hr_pos : 0 < r := by positivity [triangleDiam_pos T]
  have hedge_bd : ∑ i : Fin 3, ∫ y in triangleEdge T i,
        -((avgBrokenEdge Omega mesh v (triangleEdge T i) y - p y) *
          ⟪∇ p y, triangleNormal T i⟫_ℝ) ∂(μHE[1] : Measure Vec2) ≤
      9 * C_tr ^ 2 * C_lift ^ 2 * (∫ x in openTriangle T, ‖w_fun x‖ ^ 2) +
        (1 / 4 : ℝ) * ∫ x in openTriangle T, ‖∇ p x‖ ^ 2 := by
    have hterm : ∀ i : Fin 3, ∫ y in triangleEdge T i,
          -((avgBrokenEdge Omega mesh v (triangleEdge T i) y - p y) *
            ⟪∇ p y, triangleNormal T i⟫_ℝ) ∂(μHE[1] : Measure Vec2) ≤
        (r / 2) * (∫ y in triangleEdge T i,
            (avgBrokenEdge Omega mesh v (triangleEdge T i) y - p y) ^ 2
              ∂(μHE[1] : Measure Vec2)) +
          (1 / (2 * r)) * ∫ y in triangleEdge T i,
            ⟪∇ p y, triangleNormal T i⟫_ℝ ^ 2 ∂(μHE[1] : Measure Vec2) := fun i ↦ by
      have ha_cd := (contDiff_of_mem_polyFunSubmodule
        (avg_sub_poly_mem_polyFunSubmodule v hT i)).continuous
      have hb_cd : Continuous (fun y ↦ ⟪∇ p y, triangleNormal T i⟫_ℝ) :=
        (continuous_inner (𝕜 := ℝ)).comp
          (hg_cd.prodMk (continuous_const (y := triangleNormal T i)))
      have hint_lhs : IntegrableOn (fun y ↦ -((avgBrokenEdge Omega mesh v (triangleEdge T i) y -
            p y) * ⟪∇ p y, triangleNormal T i⟫_ℝ)) (triangleEdge T i) (μHE[1] : Measure Vec2) :=
        integrableOn_edge_cont T i (ha_cd.mul hb_cd).neg
      have hint_a : IntegrableOn (fun y ↦ (r / 2) *
            (avgBrokenEdge Omega mesh v (triangleEdge T i) y - p y) ^ 2)
          (triangleEdge T i) (μHE[1] : Measure Vec2) :=
        integrableOn_edge_cont T i ((continuous_const (y := r / 2)).mul (ha_cd.pow 2))
      have hint_b : IntegrableOn (fun y ↦ (1 / (2 * r)) * ⟪∇ p y, triangleNormal T i⟫_ℝ ^ 2)
          (triangleEdge T i) (μHE[1] : Measure Vec2) :=
        integrableOn_edge_cont T i ((continuous_const (y := 1 / (2 * r))).mul (hb_cd.pow 2))
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add hint_a hint_b]
      refine setIntegral_mono_on hint_lhs (hint_a.add hint_b) (measurableSet_triangleEdge T i)
        fun y _ ↦ ?_
      exact neg_mul_le_young_sq hr_pos
    have havg_term : ∀ i : Fin 3, (r / 2) * ∫ y in triangleEdge T i,
          (avgBrokenEdge Omega mesh v (triangleEdge T i) y - p y) ^ 2 ∂(μHE[1] : Measure Vec2) ≤
        3 * C_tr ^ 2 * C_lift ^ 2 * ∫ x in openTriangle T, ‖w_fun x‖ ^ 2 := fun i ↦ by
      have hed := edge_avg_sub_poly_le_weakGradElem hC_lift hlift hT hregT v i
      have hcoef : r / 2 = 3 * C_tr ^ 2 * (triangleDiam T)⁻¹ := by
        dsimp only [r]; ring
      rw [hcoef, mul_assoc]
      exact (mul_le_mul_of_nonneg_left hed (by positivity)).trans_eq (by ring)
    have htr_term : ∀ i : Fin 3, (1 / (2 * r)) * ∫ y in triangleEdge T i,
          ⟪∇ p y, triangleNormal T i⟫_ℝ ^ 2 ∂(μHE[1] : Measure Vec2) ≤
        (1 / 12 : ℝ) * ∫ x in openTriangle T, ‖∇ p x‖ ^ 2 := fun i ↦ by
      have ht := htr hregT i (∇ p) hg_mem
      have hcoef : (1 / (2 * r)) * (C_tr ^ 2 / triangleDiam T) = 1 / 12 := by
        dsimp only [r]; field_simp [hC_tr.ne', (triangleDiam_pos T).ne']; norm_num
      calc (1 / (2 * r)) * ∫ y in triangleEdge T i,
              ⟪∇ p y, triangleNormal T i⟫_ℝ ^ 2 ∂(μHE[1] : Measure Vec2)
          ≤ (1 / (2 * r)) * ((C_tr ^ 2 / triangleDiam T) *
              ∫ x in openTriangle T, ‖∇ p x‖ ^ 2) :=
            mul_le_mul_of_nonneg_left ht (by positivity)
        _ = (1 / 12 : ℝ) * ∫ x in openTriangle T, ‖∇ p x‖ ^ 2 := by rw [← mul_assoc, hcoef]
    calc ∑ i : Fin 3, ∫ y in triangleEdge T i,
            -((avgBrokenEdge Omega mesh v (triangleEdge T i) y - p y) *
              ⟪∇ p y, triangleNormal T i⟫_ℝ) ∂(μHE[1] : Measure Vec2)
        ≤ ∑ i : Fin 3, (3 * C_tr ^ 2 * C_lift ^ 2 * (∫ x in openTriangle T, ‖w_fun x‖ ^ 2) +
            (1 / 12 : ℝ) * ∫ x in openTriangle T, ‖∇ p x‖ ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ (hterm i).trans (add_le_add (havg_term i) (htr_term i))
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  linarith [hgrad_eq, hinner_bd, hedge_bd]

/-- **Lower bound** (`\label{thm:ss-weak-grad-broken-h1-equiv}`): for every `k : ℕ` and `σ > 0`,
there exists `C₁ > 0` depending only on `k` and `σ` such that on every `σ`-shape-regular
conforming triangulation, `C₁ * brokenH1Norm Omega mesh v ≤ weakGradNorm hconf hreg v`. -/
theorem exists_brokenH1Norm_le_weakGradNorm (k : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    ∃ C₁ > 0, ∀ {Omega : Opens Vec2} {mesh : Finset (Affine.Triangle ℝ Vec2)}
      (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
      (hreg : IsRegularOpen (Omega : Set Vec2)),
      IsShapeRegularMesh σ mesh →
      ∀ v : brokenPolySpace Omega mesh k,
        C₁ * brokenH1Norm Omega mesh v ≤ weakGradNorm hconf hreg v := by
  classical
  obtain ⟨C_tr, hC_tr, htr⟩ := exists_triangle_rt_normal_trace_bound k hσ
  obtain ⟨C_lift, hC_lift, hlift⟩ := exists_physicalRT_edge_trace_lift k hσ
  let K : ℝ := 2 * (1 + 9 * C_tr ^ 2 * C_lift ^ 2) + 3 * σ * C_lift ^ 2
  have hK_pos : 0 < K := by positivity
  let C₁ : ℝ := (Real.sqrt K)⁻¹
  refine ⟨C₁, inv_pos.mpr (Real.sqrt_pos.mpr hK_pos), fun {Omega mesh} hconf hreg hmesh v ↦ ?_⟩
  have hgrad_sum : ∑ T ∈ mesh.attach,
        ∫ x in openTriangle T.1, ‖∇ (brokenPolyAt v T.2 : Vec2 → ℝ) x‖ ^ 2 ≤
      2 * (1 + 9 * C_tr ^ 2 * C_lift ^ 2) * weakGradNorm hconf hreg v ^ 2 := by
    rw [weakGradNorm_sq_eq, Finset.mul_sum]
    exact Finset.sum_le_sum fun T _ ↦
      setIntegral_grad_sq_le_weakGradElem hC_tr hC_lift htr hlift T.2
        ((isShapeRegularMesh_iff σ mesh).mp hmesh T.1 T.2) v
  let G : Affine.Triangle ℝ Vec2 → Fin 3 → ℝ := fun T i ↦
    if triangleEdge T i ∈ interiorEdges (Omega : Set Vec2) mesh then
      (Metric.diam (triangleEdge T i))⁻¹ *
        ∫ y in triangleEdge T i, ‖jumpBrokenEdge Omega mesh v (triangleEdge T i) y‖ ^ 2
          ∂(μHE[1] : Measure Vec2)
    else 0
  have hsum_G : ∑ T ∈ mesh.attach, ∑ i : Fin 3, G T.1 i =
      2 * ∑ e ∈ interiorEdges (Omega : Set Vec2) mesh,
        (Metric.diam e)⁻¹ * ∫ y in e, ‖jumpBrokenEdge Omega mesh v e y‖ ^ 2
          ∂(μHE[1] : Measure Vec2) := by
    rw [Finset.sum_attach mesh (fun T ↦ ∑ i : Fin 3, G T i),
      sum_triangleEdge_eq_boundary_add_interior Omega mesh G]
    have hb0 : ∑ e ∈ boundaryEdges (Omega : Set Vec2) mesh,
        ∑ T ∈ incidentTriangles mesh e, G T (edgeIndexOf T e) = 0 := by
      refine Finset.sum_eq_zero fun e he ↦ Finset.sum_eq_zero fun T hT ↦ ?_
      have he_eq : triangleEdge T (edgeIndexOf T e) = e :=
        triangleEdge_edgeIndexOf (mem_incidentTriangles_iff.mp hT).2
      have hnot : e ∉ interiorEdges (Omega : Set Vec2) mesh := by
        rw [mem_interiorEdges_iff]; exact fun h ↦ h.2 (mem_boundaryEdges_iff.mp he).2
      dsimp only [G]; rw [he_eq]; simp only [hnot, ↓reduceIte]
    have hi2 : ∑ e ∈ interiorEdges (Omega : Set Vec2) mesh,
        ∑ T ∈ incidentTriangles mesh e, G T (edgeIndexOf T e) =
        ∑ e ∈ interiorEdges (Omega : Set Vec2) mesh, 2 * ((Metric.diam e)⁻¹ *
          ∫ y in e, ‖jumpBrokenEdge Omega mesh v e y‖ ^ 2 ∂(μHE[1] : Measure Vec2)) := by
      refine Finset.sum_congr rfl fun e he ↦ ?_
      obtain ⟨T₁, _, T₂, _, i₁, i₂, _, _, hi₁, hi₂, _, hadd⟩ :=
        sum_incidentTriangles_interiorEdge_eq_add hconf hreg G he
      rw [hadd]; dsimp only [G]; rw [hi₁, hi₂]; simp only [he, ↓reduceIte]; ring
    rw [hb0, zero_add, hi2, ← Finset.mul_sum]
  have hG_bd : ∀ (T : mesh) (i : Fin 3), G T.1 i ≤
      2 * σ * C_lift ^ 2 * ∫ x in openTriangle T.1, ‖(weakGradElem v T.2 : Vec2 → Vec2) x‖ ^ 2 :=
    fun T i ↦ by
    have hregT : IsShapeRegularTriangle σ T.1 := (isShapeRegularMesh_iff σ mesh).mp hmesh T.1 T.2
    dsimp only [G]
    split_ifs with hint
    · have hlen_le : (Metric.diam (triangleEdge T.1 i))⁻¹ ≤ (σ / 2) * (triangleDiam T.1)⁻¹ := by
        rw [diam_triangleEdge]
        have h1 : 2 * triangleDiam T.1 ≤ σ * triangleEdgeLength T.1 i := by
          have hdiv := hregT.two_div_mul_triangleDiam_le_edgeLength i
          rw [div_mul_eq_mul_div, div_le_iff₀ hσ] at hdiv
          linarith [mul_comm (triangleEdgeLength T.1 i) σ]
        have he_pos := triangleEdgeLength_pos T.1 i
        have hd_pos := triangleDiam_pos T.1
        rw [← one_div, ← div_eq_mul_inv, div_div, div_le_div_iff₀ he_pos (by positivity)]
        linarith
      have hj_eq : ∫ y in triangleEdge T.1 i,
            ‖jumpBrokenEdge Omega mesh v (triangleEdge T.1 i) y‖ ^ 2 ∂(μHE[1] : Measure Vec2) =
          4 * ∫ y in triangleEdge T.1 i,
            (avgBrokenEdge Omega mesh v (triangleEdge T.1 i) y -
              (brokenPolyAt v T.2 : Vec2 → ℝ) y) ^ 2 ∂(μHE[1] : Measure Vec2) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun (measurableSet_triangleEdge T.1 i) fun y _ ↦ ?_
        exact (four_mul_sq_avg_sub_poly_of_interiorEdge hconf hreg v T.2 i hint y).symm
      have hint_nn : 0 ≤ ∫ y in triangleEdge T.1 i,
          (avgBrokenEdge Omega mesh v (triangleEdge T.1 i) y -
            (brokenPolyAt v T.2 : Vec2 → ℝ) y) ^ 2 ∂(μHE[1] : Measure Vec2) :=
        integral_nonneg fun _ ↦ sq_nonneg _
      have hed := edge_avg_sub_poly_le_weakGradElem hC_lift hlift T.2 hregT v i
      calc (Metric.diam (triangleEdge T.1 i))⁻¹ * ∫ y in triangleEdge T.1 i,
              ‖jumpBrokenEdge Omega mesh v (triangleEdge T.1 i) y‖ ^ 2 ∂(μHE[1] : Measure Vec2)
          = (Metric.diam (triangleEdge T.1 i))⁻¹ * (4 * ∫ y in triangleEdge T.1 i,
              (avgBrokenEdge Omega mesh v (triangleEdge T.1 i) y -
                (brokenPolyAt v T.2 : Vec2 → ℝ) y) ^ 2 ∂(μHE[1] : Measure Vec2)) := by
              rw [hj_eq]
        _ ≤ ((σ / 2) * (triangleDiam T.1)⁻¹) * (4 * ∫ y in triangleEdge T.1 i,
              (avgBrokenEdge Omega mesh v (triangleEdge T.1 i) y -
                (brokenPolyAt v T.2 : Vec2 → ℝ) y) ^ 2 ∂(μHE[1] : Measure Vec2)) := by
              gcongr
        _ = 2 * σ * ((triangleDiam T.1)⁻¹ * ∫ y in triangleEdge T.1 i,
              (avgBrokenEdge Omega mesh v (triangleEdge T.1 i) y -
                (brokenPolyAt v T.2 : Vec2 → ℝ) y) ^ 2 ∂(μHE[1] : Measure Vec2)) := by ring
        _ ≤ 2 * σ * (C_lift ^ 2 * ∫ x in openTriangle T.1,
              ‖(weakGradElem v T.2 : Vec2 → Vec2) x‖ ^ 2) := by gcongr
        _ = _ := by ring
    · exact mul_nonneg (by positivity)
        (setIntegral_nonneg (isOpen_openTriangle T.1).measurableSet fun _ _ ↦ sq_nonneg _)
  have hj_sum : ∑ e ∈ interiorEdges (Omega : Set Vec2) mesh,
        (Metric.diam e)⁻¹ * ∫ y in e, ‖jumpBrokenEdge Omega mesh v e y‖ ^ 2
          ∂(μHE[1] : Measure Vec2) ≤
      3 * σ * C_lift ^ 2 * weakGradNorm hconf hreg v ^ 2 := by
    have h2le : 2 * ∑ e ∈ interiorEdges (Omega : Set Vec2) mesh,
          (Metric.diam e)⁻¹ * ∫ y in e, ‖jumpBrokenEdge Omega mesh v e y‖ ^ 2
            ∂(μHE[1] : Measure Vec2) ≤
        6 * σ * C_lift ^ 2 * weakGradNorm hconf hreg v ^ 2 := by
      rw [← hsum_G, weakGradNorm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun T _ ↦ ?_
      calc ∑ i : Fin 3, G T.1 i
          ≤ ∑ _ : Fin 3, 2 * σ * C_lift ^ 2 *
              ∫ x in openTriangle T.1, ‖(weakGradElem v T.2 : Vec2 → Vec2) x‖ ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ hG_bd T i
        _ = 6 * σ * C_lift ^ 2 *
              ∫ x in openTriangle T.1, ‖(weakGradElem v T.2 : Vec2 → Vec2) x‖ ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    linarith
  have hsq_le : brokenH1NormSq Omega mesh v ≤ K * weakGradNorm hconf hreg v ^ 2 := by
    rw [brokenH1NormSq_def]
    calc (∑ T ∈ mesh.attach, ∫ x in openTriangle T.1, ‖∇ (brokenPolyAt v T.2 : Vec2 → ℝ) x‖ ^ 2) +
          ∑ e ∈ interiorEdges (Omega : Set Vec2) mesh,
            (Metric.diam e)⁻¹ * ∫ y in e, ‖jumpBrokenEdge Omega mesh v e y‖ ^ 2
              ∂(μHE[1] : Measure Vec2)
        ≤ 2 * (1 + 9 * C_tr ^ 2 * C_lift ^ 2) * weakGradNorm hconf hreg v ^ 2 +
            3 * σ * C_lift ^ 2 * weakGradNorm hconf hreg v ^ 2 := add_le_add hgrad_sum hj_sum
      _ = K * weakGradNorm hconf hreg v ^ 2 := by dsimp only [K]; ring
  refine le_of_sq_le_sq ?_ (weakGradNorm_nonneg hconf hreg v)
  rw [mul_pow, inv_pow, Real.sq_sqrt hK_pos.le, brokenH1Norm_sq_eq]
  calc K⁻¹ * brokenH1NormSq Omega mesh v ≤ K⁻¹ * (K * weakGradNorm hconf hreg v ^ 2) :=
        mul_le_mul_of_nonneg_left hsq_le (inv_nonneg.mpr hK_pos.le)
    _ = weakGradNorm hconf hreg v ^ 2 := by field_simp [hK_pos.ne']

/-- **Two-sided discrete norm equivalence** (`\label{thm:ss-weak-grad-broken-h1-equiv}`):
for every `k : ℕ` and `σ > 0`, there exist `C₁ > 0` and `C₂ > 0` depending only on `k` and `σ`
such that `C₁ * brokenH1Norm Omega mesh v ≤ weakGradNorm hconf hreg v ≤
C₂ * brokenH1Norm Omega mesh v` on every `σ`-shape-regular conforming triangulation. -/
theorem exists_weakGradNorm_equiv_brokenH1Norm (k : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ {Omega : Opens Vec2} {mesh : Finset (Affine.Triangle ℝ Vec2)}
      (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
      (hreg : IsRegularOpen (Omega : Set Vec2)),
      IsShapeRegularMesh σ mesh →
      ∀ v : brokenPolySpace Omega mesh k,
        C₁ * brokenH1Norm Omega mesh v ≤ weakGradNorm hconf hreg v ∧
          weakGradNorm hconf hreg v ≤ C₂ * brokenH1Norm Omega mesh v := by
  obtain ⟨C₁, hC₁, hlo⟩ := exists_brokenH1Norm_le_weakGradNorm k hσ
  obtain ⟨C₂, hC₂, hhi⟩ := exists_weakGradNorm_le_brokenH1Norm k hσ
  exact ⟨C₁, hC₁, C₂, hC₂, fun hconf hreg hmesh v ↦
    ⟨hlo hconf hreg hmesh v, hhi hconf hreg hmesh v⟩⟩

private lemma poly_const_of_grad_eq_zero_openTriangle {T : Affine.Triangle ℝ Vec2} {k : ℕ}
    {p : Vec2 → ℝ} (hp : p ∈ Module.polyFunSubmodule Vec2 k)
    (hgrad : ∀ x ∈ openTriangle T, ∇ p x = 0) :
    ∃ c : ℝ, ∀ x : Vec2, p x = c := by
  obtain ⟨x₀, hx₀⟩ := nonempty_openTriangle T
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (isOpen_openTriangle T) x₀ hx₀
  have hp_cd := contDiff_of_mem_polyFunSubmodule hp
  have hp_diff : Differentiable ℝ p := hp_cd.differentiable (by simp)
  have hf_zero : ∀ x ∈ Metric.ball x₀ r, fderivWithin ℝ p (Metric.ball x₀ r) x = 0 := fun x hx ↦ by
    rw [((hp_diff x).hasFDerivAt.hasFDerivWithinAt).fderivWithin
      (Metric.isOpen_ball.uniqueDiffWithinAt hx)]
    have hg : fderiv ℝ p x = (InnerProductSpace.toDual ℝ Vec2) (∇ p x) :=
      (hp_diff x).hasGradientAt.hasFDerivAt.fderiv
    rw [hg, hgrad x (hball hx), map_zero]
  have hconst_ball : ∀ x ∈ Metric.ball x₀ r, p x - p x₀ = 0 := fun x hx ↦
    sub_eq_zero.mpr <| (convex_ball x₀ r).is_const_of_fderivWithin_eq_zero
      (fun y hy ↦ (hp_diff y).differentiableWithinAt) hf_zero
      hx (Metric.mem_ball_self hr)
  have hconst_mem : (fun _ : Vec2 ↦ p x₀) ∈ Module.polyFunSubmodule Vec2 k :=
    Module.mem_polyFunSubmodule_euclidean_iff.mpr ⟨MvPolynomial.C (p x₀),
      (MvPolynomial.mem_restrictTotalDegree (Fin 2) k _).mpr
        (by rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le k),
      fun _ ↦ by simp⟩
  have hsub_zero := FiniteElement.polyFunSubmodule_eq_zero_of_eqOn_zero
    (K := Metric.ball x₀ r)
    (by rw [Metric.isOpen_ball.interior_eq]; exact ⟨x₀, Metric.mem_ball_self hr⟩)
    (Submodule.sub_mem _ hp hconst_mem) hconst_ball
  exact ⟨p x₀, fun x ↦ sub_eq_zero.mp (congrFun hsub_zero x)⟩

private lemma exists_isShapeRegularMesh (mesh : Finset (Affine.Triangle ℝ Vec2))
    (hne : mesh.Nonempty) : ∃ σ > 0, IsShapeRegularMesh σ mesh := by
  let σ : ℝ := max 1 (mesh.sup' hne fun T ↦ triangleDiam T / triangleInradius T)
  have hσ : 0 < σ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨σ, hσ, (isShapeRegularMesh_iff σ mesh).mpr fun T hT ↦
    (isShapeRegularTriangle_iff σ T).mpr ⟨hσ, ?_⟩⟩
  have hle : triangleDiam T / triangleInradius T ≤ σ :=
    (Finset.le_sup' (fun T' ↦ triangleDiam T' / triangleInradius T') hT).trans (le_max_right _ _)
  exact (div_le_iff₀ (triangleInradius_pos T)).mp hle

private lemma eq_zero_on_openTriangle_of_continuous_sq_integral_zero
    (T : Affine.Triangle ℝ Vec2) {f : Vec2 → Vec2} (hf : Continuous f)
    (hint : ∫ x in openTriangle T, ‖f x‖ ^ 2 = 0) :
    ∀ x ∈ openTriangle T, f x = 0 := by
  have hf_ae : (fun x ↦ ‖f x‖ ^ 2) =ᵐ[volume.restrict (openTriangle T)] 0 := by
    rw [← setIntegral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (integrableOn_tri_cont T (hf.norm.pow 2))]
    exact hint
  intro x hx
  by_contra hne
  have hU_open : IsOpen (openTriangle T ∩ {y : Vec2 | ‖f y‖ ^ 2 ≠ 0}) :=
    (isOpen_openTriangle T).inter (isOpen_ne_fun (hf.norm.pow 2) continuous_const)
  have hU_pos : 0 < (volume : Measure Vec2) (openTriangle T ∩ {y : Vec2 | ‖f y‖ ^ 2 ≠ 0}) :=
    hU_open.measure_pos volume ⟨x, hx, pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)⟩
  have hae' : volume {y : Vec2 | ¬ (y ∈ openTriangle T → ‖f y‖ ^ 2 = 0)} = 0 :=
    ae_iff.mp ((ae_restrict_iff' (isOpen_openTriangle T).measurableSet).mp hf_ae)
  have hsub : openTriangle T ∩ {y : Vec2 | ‖f y‖ ^ 2 ≠ 0} ⊆
      {y : Vec2 | ¬ (y ∈ openTriangle T → ‖f y‖ ^ 2 = 0)} := fun _ hy hnot ↦ hy.2 (hnot hy.1)
  exact hU_pos.ne' (measure_mono_null hsub hae')

/-- **$V_h^0$ definiteness of `weakGradNorm`** (`\label{lem:ss-weak-grad-norm-definite}`): on a
connected regular-open planar domain equipped with a conforming triangulation `mesh`, if
`v ∈ brokenZeroSpace hconf hreg k` satisfies `weakGradNorm hconf hreg v = 0`, then `v = 0`. -/
theorem eq_zero_of_weakGradNorm_eq_zero {Omega : Opens Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
    (hreg : IsRegularOpen (Omega : Set Vec2))
    (hconn : IsConnected (Omega : Set Vec2)) {k : ℕ}
    {v : brokenPolySpace Omega mesh k} (hv_mem : v ∈ brokenZeroSpace hconf hreg k)
    (hnorm : weakGradNorm hconf hreg v = 0) : v = 0 := by
  classical
  obtain ⟨e₀, he₀⟩ := nonempty_boundaryEdges hconf hconn.nonempty hreg
  obtain ⟨T₀, hT₀, i₀, hi₀⟩ := mem_meshEdges_iff.mp (boundaryEdges_subset_meshEdges he₀)
  obtain ⟨σ, hσ, hmesh⟩ := exists_isShapeRegularMesh mesh ⟨T₀, hT₀⟩
  obtain ⟨C₁, hC₁, hlo⟩ := exists_brokenH1Norm_le_weakGradNorm k hσ
  have hbh_le : C₁ * brokenH1Norm Omega mesh v ≤ 0 := by
    simpa [hnorm] using hlo hconf hreg hmesh v
  have hbh_zero : brokenH1Norm Omega mesh v = 0 :=
    le_antisymm ((mul_le_mul_iff_right₀ hC₁).mp (by simpa using hbh_le))
      (brokenH1Norm_nonneg Omega mesh v)
  have hsq_zero : brokenH1NormSq Omega mesh v = 0 := by
    rw [← brokenH1Norm_sq_eq, hbh_zero]; ring
  rw [brokenH1NormSq_def] at hsq_zero
  have hsum1_nn : 0 ≤ ∑ T ∈ mesh.attach,
      ∫ x in openTriangle T.1, ‖∇ (brokenPolyAt v T.2 : Vec2 → ℝ) x‖ ^ 2 :=
    Finset.sum_nonneg fun T _ ↦
      setIntegral_nonneg (isOpen_openTriangle T.1).measurableSet fun _ _ ↦ sq_nonneg _
  have hsum2_nn : 0 ≤ ∑ e ∈ interiorEdges (Omega : Set Vec2) mesh,
      (Metric.diam e)⁻¹ * ∫ y in e, ‖jumpBrokenEdge Omega mesh v e y‖ ^ 2
        ∂(μHE[1] : Measure Vec2) :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (inv_nonneg.mpr Metric.diam_nonneg)
      (integral_nonneg fun _ ↦ sq_nonneg _)
  have hsum1_zero : ∑ T ∈ mesh.attach,
      ∫ x in openTriangle T.1, ‖∇ (brokenPolyAt v T.2 : Vec2 → ℝ) x‖ ^ 2 = 0 := by linarith
  have hsum2_zero : ∑ e ∈ interiorEdges (Omega : Set Vec2) mesh,
      (Metric.diam e)⁻¹ * ∫ y in e, ‖jumpBrokenEdge Omega mesh v e y‖ ^ 2
        ∂(μHE[1] : Measure Vec2) = 0 := by linarith
  have hgrad_tri_zero : ∀ (T : Affine.Triangle ℝ Vec2) (hT : T ∈ mesh),
      ∀ x ∈ openTriangle T, ∇ (brokenPolyAt v hT : Vec2 → ℝ) x = 0 := fun T hT ↦ by
    have hT_int := (Finset.sum_eq_zero_iff_of_nonneg fun T' _ ↦
      setIntegral_nonneg (isOpen_openTriangle T'.1).measurableSet fun _ _ ↦ sq_nonneg _).mp
      hsum1_zero ⟨T, hT⟩ (Finset.mem_attach mesh ⟨T, hT⟩)
    exact eq_zero_on_openTriangle_of_continuous_sq_integral_zero T
      (contDiff_gradient (contDiff_of_mem_polyFunSubmodule (brokenPolyAt v hT).2)).continuous
      hT_int
  have hconst_ex : ∀ T ∈ mesh, ∃ c : ℝ,
      ∀ (hT : T ∈ mesh) (x : Vec2), (brokenPolyAt v hT : Vec2 → ℝ) x = c := fun T hT ↦ by
    obtain ⟨c, hc⟩ := poly_const_of_grad_eq_zero_openTriangle (brokenPolyAt v hT).2
      (hgrad_tri_zero T hT)
    exact ⟨c, fun _ x ↦ hc x⟩
  let c : Affine.Triangle ℝ Vec2 → ℝ := fun T ↦
    if hT : T ∈ mesh then (hconst_ex T hT).choose else 0
  have hc_eq : ∀ {T : Affine.Triangle ℝ Vec2} (hT : T ∈ mesh) (x : Vec2),
      (brokenPolyAt v hT : Vec2 → ℝ) x = c T := fun {T} hT x ↦ by
    dsimp only [c]; rw [dite_eq_left hT]; exact (hconst_ex T hT).choose_spec hT x
  have hadj_eq : ∀ {T₁ T₂ : Affine.Triangle ℝ Vec2},
      MeshAdj Omega mesh T₁ T₂ → c T₁ = c T₂ := fun {T₁ T₂} hadj ↦ by
    rw [meshAdj_def] at hadj
    obtain ⟨hT₁, hT₂, hne, e, he, hpair⟩ := hadj
    obtain ⟨i₁, hi₁⟩ := (mem_incidentTriangles_iff.mp
      (hpair ▸ Finset.mem_insert_self T₁ {T₂})).2
    obtain ⟨i₂, hi₂⟩ := (mem_incidentTriangles_iff.mp
      (hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self T₂))).2
    have he_int_zero : (Metric.diam e)⁻¹ * ∫ y in e,
        ‖jumpBrokenEdge Omega mesh v e y‖ ^ 2 ∂(μHE[1] : Measure Vec2) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun e' _ ↦
        mul_nonneg (inv_nonneg.mpr Metric.diam_nonneg)
          (integral_nonneg fun _ ↦ sq_nonneg _)).mp hsum2_zero e he
    have hdiam_pos : 0 < Metric.diam e := by
      rw [← hi₁, diam_triangleEdge]; exact triangleEdgeLength_pos T₁ i₁
    have hint_zero : ∫ y in e, ‖jumpBrokenEdge Omega mesh v e y‖ ^ 2
        ∂(μHE[1] : Measure Vec2) = 0 :=
      (mul_eq_zero.mp he_int_zero).resolve_left (inv_pos.mpr hdiam_pos).ne'
    have hopp := opposite_triangleNormal_of_shared_edge hconf hT₁ hT₂ hne (hi₁.trans hi₂.symm)
    have hjump_const : ∀ y : Vec2,
        ‖jumpBrokenEdge Omega mesh v e y‖ ^ 2 = (c T₁ - c T₂) ^ 2 := fun y ↦ by
      rw [jumpBrokenEdge_interiorEdge v hT₁ hT₂ hne hpair hi₁ hi₂ y, hopp,
        hc_eq hT₁ y, hc_eq hT₂ y, smul_neg, ← sub_eq_add_neg, ← sub_smul, norm_smul,
        Real.norm_eq_abs, norm_triangleNormal, mul_one, sq_abs]
    have hconst_int : ∫ _ in e, (c T₁ - c T₂) ^ 2 ∂(μHE[1] : Measure Vec2) = 0 := by
      rw [← hint_zero]; exact setIntegral_congr_fun (hi₁ ▸ measurableSet_triangleEdge T₁ i₁)
        fun y _ ↦ (hjump_const y).symm
    rw [setIntegral_const, smul_eq_mul] at hconst_int
    have hmeas_pos : 0 < (μHE[1] : Measure Vec2).real e := by
      rw [measureReal_def, ← hi₁, euclideanHausdorffMeasure_one_triangleEdge,
        ENNReal.toReal_ofReal (triangleEdgeLength_pos T₁ i₁).le]
      exact triangleEdgeLength_pos T₁ i₁
    have hc_sq : (c T₁ - c T₂) ^ 2 = 0 := (mul_eq_zero.mp hconst_int).resolve_left hmeas_pos.ne'
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hc_sq)
  have hT₀_zero : c T₀ = 0 := by
    have hx₀_edge : T₀.points (i₀ + 1) ∈ e₀ := by
      rw [← hi₀, triangleEdge_def]; exact left_mem_segment ℝ _ _
    have hv0 := eqOn_zero_brokenPolyAt_of_mem_brokenZeroSpace hconf hreg hv_mem he₀ hT₀ i₀ hi₀
      hx₀_edge
    simpa [hc_eq hT₀ (T₀.points (i₀ + 1))] using hv0
  have hc_step : ∀ {A B : Affine.Triangle ℝ Vec2},
      Relation.ReflTransGen (MeshAdj Omega mesh) A B → c A = c B := fun hreach ↦ by
    induction hreach with
    | refl => rfl
    | tail _ hstep ih => exact ih.trans (hadj_eq hstep)
  have hc_all : ∀ {T : Affine.Triangle ℝ Vec2} (hT : T ∈ mesh), c T = 0 := fun {T} hT ↦
    (hc_step (dual_graph_connected hconf hreg hconn T₀ hT₀ T hT)).symm.trans hT₀_zero
  have hsub : ∀ T ∈ mesh, openTriangle T ⊆ (Omega : Set Vec2) :=
    fun _ hT ↦ openTriangle_subset_of_isConformingTriangulation2D hconf hreg hT
  refine brokenPolyEvalLM_injective hconf hreg k ?_
  ext T x
  simp only [brokenPolyEvalLM_apply, brokenPolyAt_zero hsub T.2, Submodule.coe_zero, Pi.zero_apply]
  rw [hc_eq T.2 x, hc_all T.2]

/-- `weakGradNorm` is a norm on `brokenZeroSpace hconf hreg k` over a connected regular-open
planar domain (`\label{lem:ss-weak-grad-norm-definite}`). -/
theorem weakGradNorm_eq_zero_iff {Omega : Opens Vec2} {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
    (hreg : IsRegularOpen (Omega : Set Vec2))
    (hconn : IsConnected (Omega : Set Vec2)) {k : ℕ}
    {v : brokenPolySpace Omega mesh k} (hv_mem : v ∈ brokenZeroSpace hconf hreg k) :
    weakGradNorm hconf hreg v = 0 ↔ v = 0 :=
  ⟨fun h ↦ eq_zero_of_weakGradNorm_eq_zero hconf hreg hconn hv_mem h,
   fun h ↦ by rw [h, weakGradNorm_zero]⟩

end LowerBound

/-! ### 5. Conforming Subspace Norm Identities -/

section ConformingNorms

/-- On `conformingLagrangeSpace`, `weakGradNorm` coincides with the $H^1$ seminorm
`‖TauCeti.W1p.gradient w.1‖`. -/
theorem weakGradNorm_eq_norm_gradient_of_mem_conformingLagrangeSpace {Omega : Opens Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
    (hreg : IsRegularOpen (Omega : Set Vec2)) {k : ℕ}
    (w : conformingLagrangeSpace Omega mesh k) :
    weakGradNorm hconf hreg ⟨TauCeti.W1p.value w.1, mem_conformingLagrangeSpace_iff.mp w.2⟩ =
      ‖TauCeti.W1p.gradient w.1‖ := by
  rw [weakGradNorm_def, weakGradL_eq_gradient_of_mem_conformingLagrangeSpace hconf hreg w]

/-- On `conformingLagrangeSpace`, `brokenH1Norm` coincides with the $H^1$ seminorm
`‖TauCeti.W1p.gradient w.1‖`. -/
theorem brokenH1Norm_eq_norm_gradient_of_mem_conformingLagrangeSpace {Omega : Opens Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
    (hreg : IsRegularOpen (Omega : Set Vec2)) {k : ℕ}
    (w : conformingLagrangeSpace Omega mesh k) :
    brokenH1Norm Omega mesh ⟨TauCeti.W1p.value w.1, mem_conformingLagrangeSpace_iff.mp w.2⟩ =
      ‖TauCeti.W1p.gradient w.1‖ := by
  let v : brokenPolySpace Omega mesh k :=
    ⟨TauCeti.W1p.value w.1, mem_conformingLagrangeSpace_iff.mp w.2⟩
  have hjump0 : ∑ e ∈ interiorEdges (Omega : Set Vec2) mesh,
      (Metric.diam e)⁻¹ * ∫ y in e, ‖jumpBrokenEdge Omega mesh v e y‖ ^ 2
        ∂(μHE[1] : Measure Vec2) = 0 := by
    refine Finset.sum_eq_zero fun e he ↦ ?_
    have hj : Set.EqOn (jumpBrokenEdge Omega mesh v e) 0 e :=
      jumpBrokenEdge_eq_zero_of_mem_conformingLagrangeSpace hconf hreg w he
    have hint0 : ∫ y in e, ‖jumpBrokenEdge Omega mesh v e y‖ ^ 2 ∂(μHE[1] : Measure Vec2) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by
        rw [hj hy, Pi.zero_apply, norm_zero, sq, mul_zero]
    rw [hint0, mul_zero]
  have hint_g : IntegrableOn (fun x ↦ ‖(TauCeti.W1p.gradient w.1 : Vec2 → Vec2) x‖ ^ 2)
      (Omega : Set Vec2) volume := by
    rw [IntegrableOn]
    simpa using (Lp.memLp (TauCeti.W1p.gradient w.1)).integrable_norm_rpow (by norm_num)
      ENNReal.ofNat_ne_top
  have hsq : brokenH1NormSq Omega mesh v = ‖TauCeti.W1p.gradient w.1‖ ^ 2 := by
    rw [brokenH1NormSq_def, hjump0, add_zero, norm_l2_vec2_sq (TauCeti.W1p.gradient w.1),
      setIntegral_openTriangle_sum_eq hconf hreg hint_g]
    have hsum_eq : ∑ T ∈ mesh, ∫ x in openTriangle T,
          ‖(TauCeti.W1p.gradient w.1 : Vec2 → Vec2) x‖ ^ 2 =
        ∑ T ∈ mesh.attach, ∫ x in openTriangle T.1,
          ‖(TauCeti.W1p.gradient w.1 : Vec2 → Vec2) x‖ ^ 2 := (Finset.sum_attach _ _).symm
    rw [hsum_eq]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    refine integral_congr_ae ?_
    exact (gradient_ae_eq_of_mem_conformingLagrangeSpace hconf hreg w.2 T.2).mono fun x hx ↦
      congrArg (‖·‖ ^ 2) hx.symm
  rw [brokenH1Norm_def, hsq, Real.sqrt_sq (norm_nonneg _)]

end ConformingNorms

end FiniteElement.SimplicialSobolev

end
