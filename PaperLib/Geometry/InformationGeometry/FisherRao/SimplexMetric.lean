module

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import PaperLib.Geometry.InformationGeometry.FisherRao.Simplex
public import TauCeti.Geometry.Manifold.Instances.Comap
public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Induced

import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Fisher–Rao Riemannian Metric, Sphere Isometry, Geodesic Distance, and Replicator Operator

Riemannian geometry of the open probability simplex `OpenSimplex c` in
`PaperLib.InformationGeometry`.

## Main definitions

- `simplexSphereMap`, `PositiveSphereOrthant`, `unitSpherePosOrthant`, `simplexSphereDiffeomorph`:
  the square-root sphere embedding onto the positive orthant $S^{c-1}_{>0}(2)$ of the radius-$2$
  sphere, with manifold structure pulled back via `TauCeti.Geometry.Manifold.Instances.Comap`.
- `fisherRaoMetric`, `instMetricSpaceOpenSimplex`, `positiveSphereOrthantMetric`: analytic
  Fisher–Rao Riemannian metric and induced metric space on `OpenSimplex c`.
- `replicatorOp`, `closedReplicatorOp`, `replicatorOpCLM`: the replicator operator on the open and
  closed probability simplices.

## Main results

- `inner_positiveSphereOrthant_mfderiv_simplexSphereDiffeomorph`: $\psi_c$ is a Riemannian isometry
  onto $S^{c-1}_{>0}(2)$.
- `dist_openSimplex_eq`: closed-form Fisher–Rao geodesic distance
  $d_{\mathrm{FR}}(p, q) = 2 \arccos\bigl(\sum_j \sqrt{p_j q_j}\bigr)$.
- `mgradient_eq_replicatorOp_of_hasFDerivAt`, `mgradient_eq_replicatorOp_gradient`,
  `mgradient_inner_eq_replicatorOp`, `ker_replicatorOpCLM`, `surjective_replicatorOp`,
  `norm_closedReplicatorOp_le_proj`, `norm_closedReplicatorOp_sub_le`, `mfderiv_simplexExp_apply`,
  `mfderiv_simplexExp_tangent_apply`, `lipschitzWith_simplexExp`.

## References

- S. Amari and H. Nagaoka, *Methods of Information Geometry*, AMS, 2007 (`10.1090/mmono/191`).
- N. Ay, J. Jost, H. V. Lê, and L. J. Schwachhöfer, *Information Geometry*, Springer, 2017
  (`10.1007/978-3-319-56478-4`).
- N. N. Chentsov, *Statistical Decision Rules and Optimal Inference*, AMS, 2000
  (`10.1090/mmono/053`).
- C. R. Rao, *Information and the Accuracy Attainable in the Estimation of Statistical Parameters*,
  Breakthroughs in Statistics, Springer, 1992 (`10.1007/978-1-4612-0919-5_16`).
-/

public section

open Bundle ChartedSpace IsManifold Manifold Metric Set Topology
open scoped ContDiff ENNReal Manifold NNReal Topology

noncomputable section

namespace PaperLib.InformationGeometry

section FisherRaoMetric

/-- Square-root sphere immersion `OpenSimplex c → EuclideanSpace ℝ (Fin c)`, mapping `p ↦ 2 √p`.
-/
@[expose] def simplexSphereMap (c : ℕ) (p : OpenSimplex c) : EuclideanSpace ℝ (Fin c) :=
  WithLp.toLp 2 fun j ↦ 2 * Real.sqrt (p j)

@[simp] theorem simplexSphereMap_apply (c : ℕ) (p : OpenSimplex c) (j : Fin c) :
    simplexSphereMap c p j = 2 * Real.sqrt (p j) := rfl

theorem norm_simplexSphereMap (c : ℕ) (p : OpenSimplex c) : ‖simplexSphereMap c p‖ = 2 := by
  have hsq : ‖simplexSphereMap c p‖ ^ 2 = 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ j : Fin c, ‖simplexSphereMap c p j‖ ^ 2 = 4 * p j := fun j ↦ by
      rw [simplexSphereMap_apply, Real.norm_of_nonneg (by positivity), mul_pow,
        Real.sq_sqrt (p.nonneg j)]; norm_num
    simp_rw [hterm, ← Finset.mul_sum, p.sum_eq_one]; norm_num
  nlinarith [norm_nonneg (simplexSphereMap c p)]

private theorem hasFDerivAt_ambientSphereMap {c : ℕ} (p : OpenSimplex c) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin c) ↦ WithLp.toLp 2 fun j ↦ 2 * Real.sqrt (x j))
      ((toEuclideanEquiv c).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun j : Fin c ↦ (1 / Real.sqrt (p j)) • coordProj c j))
      p.val := by
  refine (toEuclideanEquiv c).symm.hasFDerivAt.comp p.val (hasFDerivAt_pi.mpr fun j ↦ ?_)
  let g : ℝ → ℝ := fun t ↦ 2 * Real.sqrt t
  have hcoord : HasDerivAt g (1 / Real.sqrt (p j)) (p j) := by
    have hs := (Real.hasDerivAt_sqrt (p.ne_zero j)).const_mul 2
    have hsqrt : Real.sqrt (p j) ≠ 0 := (Real.sqrt_pos.2 (p.pos j)).ne'
    convert hs using 1; field_simp
  have hcomp := hcoord.comp_hasFDerivAt p.val (coordProj c j).hasFDerivAt
  exact hcomp

theorem contMDiff_simplexSphereMap (c : ℕ) [NeZero c] (r : ℕ∞ω) :
    ContMDiff 𝓘(ℝ, TangentSimplex c) 𝓘(ℝ, EuclideanSpace ℝ (Fin c)) r (simplexSphereMap c) := by
  let U : Set (EuclideanSpace ℝ (Fin c)) := {x | ∀ j : Fin c, 0 < x j}
  have hg : ContDiffOn ℝ r
      (fun x : EuclideanSpace ℝ (Fin c) ↦ WithLp.toLp 2 fun j ↦ 2 * Real.sqrt (x j)) U :=
    (toEuclideanEquiv c).symm.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun j x hx ↦
      (contDiffAt_const.mul ((Real.contDiffAt_sqrt (hx j).ne').comp x
        (coordProj c j).contDiff.contDiffAt)).contDiffWithinAt)
  exact hg.contMDiffOn.comp_contMDiff (OpenSimplex.contMDiff_val c r) fun p ↦ p.pos

theorem mvfderiv_simplexSphereMap_apply (c : ℕ) [NeZero c] (p : OpenSimplex c)
    (v : TangentSpace 𝓘(ℝ, TangentSimplex c) p) (j : Fin c) :
    mvfderiv 𝓘(ℝ, TangentSimplex c) (simplexSphereMap c) p v j = v.1 j / Real.sqrt (p j) := by
  have hf := hasFDerivAt_ambientSphereMap p
  have hval : MDifferentiableAt 𝓘(ℝ, TangentSimplex c) 𝓘(ℝ, EuclideanSpace ℝ (Fin c))
      OpenSimplex.val p := (OpenSimplex.contMDiff_val c 1).mdifferentiableAt one_ne_zero
  rw [show simplexSphereMap c =
      (fun x : EuclideanSpace ℝ (Fin c) ↦ WithLp.toLp 2 fun j ↦ 2 * Real.sqrt (x j)) ∘
        OpenSimplex.val from rfl,
    TauCeti.mvfderiv_comp_apply_of_differentiableAt hf.differentiableAt hval v,
    hf.fderiv, mvfderiv_openSimplex_val]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearEquiv.coe_coe,
    toEuclideanEquiv_symm_apply, ContinuousLinearMap.pi_apply, smul_apply, coordProj_apply,
    smul_eq_mul, one_div]
  rw [div_eq_inv_mul]; rfl

@[simp] theorem mfderiv_simplexSphereMap_apply (c : ℕ) [NeZero c] (p : OpenSimplex c)
    (v : TangentSpace 𝓘(ℝ, TangentSimplex c) p) (j : Fin c) :
    NormedSpace.fromTangentSpace (simplexSphereMap c p)
      (mfderiv 𝓘(ℝ, TangentSimplex c) 𝓘(ℝ, EuclideanSpace ℝ (Fin c))
        (simplexSphereMap c) p v) j = v.1 j / Real.sqrt (p j) :=
  (congrArg (fun x : EuclideanSpace ℝ (Fin c) ↦ x j)
    (mvfderiv_apply_eq_mfderiv_apply (simplexSphereMap c) p v).symm).trans
    (mvfderiv_simplexSphereMap_apply c p v j)

theorem injective_mvfderiv_simplexSphereMap (c : ℕ) [NeZero c] (p : OpenSimplex c) :
    Function.Injective (mvfderiv 𝓘(ℝ, TangentSimplex c) (simplexSphereMap c) p) := by
  rw [injective_iff_map_eq_zero]; intro v hv
  refine TangentSimplex.ext fun j ↦ ?_
  have hj := congrArg (fun x : EuclideanSpace ℝ (Fin c) ↦ x j) hv
  rw [mvfderiv_simplexSphereMap_apply, PiLp.zero_apply] at hj
  exact (div_eq_zero_iff.mp hj).resolve_right (Real.sqrt_pos.2 (p.pos j)).ne'

/-- Analytic Fisher–Rao Riemannian metric on `OpenSimplex c`, induced by `simplexSphereMap c`. -/
@[expose] def fisherRaoMetric (c : ℕ) [NeZero c] :
    ContMDiffRiemannianMetric 𝓘(ℝ, TangentSimplex c) ω (TangentSimplex c)
      (fun p : OpenSimplex c ↦ TangentSpace 𝓘(ℝ, TangentSimplex c) p) :=
  TauCeti.inducedRiemannianMetric (n := ω) (simplexSphereMap c)
    (contMDiff_simplexSphereMap c (ω + 1)) (injective_mvfderiv_simplexSphereMap c)

instance (c : ℕ) [NeZero c] :
    RiemannianBundle (fun p : OpenSimplex c ↦ TangentSpace 𝓘(ℝ, TangentSimplex c) p) :=
  ⟨(fisherRaoMetric c).toRiemannianMetric⟩

instance (c : ℕ) [NeZero c] :
    IsContMDiffRiemannianBundle 𝓘(ℝ, TangentSimplex c) ω (TangentSimplex c)
      (fun p : OpenSimplex c ↦ TangentSpace 𝓘(ℝ, TangentSimplex c) p) :=
  Bundle.instIsContMDiffRiemannianBundle (fisherRaoMetric c)

instance (c : ℕ) [NeZero c] :
    IsContinuousRiemannianBundle (TangentSimplex c)
      (fun p : OpenSimplex c ↦ TangentSpace 𝓘(ℝ, TangentSimplex c) p) :=
  Bundle.instIsContinuousRiemannianBundle (fisherRaoMetric c).toContinuousRiemannianMetric

instance instMetricSpaceOpenSimplex (c : ℕ) [NeZero c] : MetricSpace (OpenSimplex c) :=
  TauCeti.MetricSpace.ofRiemannianMetric 𝓘(ℝ, TangentSimplex c) (OpenSimplex c)

instance (c : ℕ) [NeZero c] :
    IsRiemannianManifold 𝓘(ℝ, TangentSimplex c) (OpenSimplex c) := inferInstance

/-- Coordinate formula for the Fisher–Rao inner product on `OpenSimplex c`. -/
theorem fisherRaoMetric_inner (c : ℕ) [NeZero c] (p : OpenSimplex c)
    (u v : TangentSpace 𝓘(ℝ, TangentSimplex c) p) :
    inner ℝ u v =
      ∑ j : Fin c, (u : TangentSimplex c).1 j * (v : TangentSimplex c).1 j / p j := by
  change (fisherRaoMetric c).inner p u v = _
  rw [fisherRaoMetric, TauCeti.inducedRiemannianMetric_inner, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mvfderiv_simplexSphereMap_apply, mvfderiv_simplexSphereMap_apply, RCLike.inner_apply,
    conj_trivial]
  have hsq : Real.sqrt (p j) * Real.sqrt (p j) = p j := Real.mul_self_sqrt (p.nonneg j)
  calc (v : TangentSimplex c).1 j / Real.sqrt (p j) *
        ((u : TangentSimplex c).1 j / Real.sqrt (p j))
      = (u : TangentSimplex c).1 j * (v : TangentSimplex c).1 j /
          (Real.sqrt (p j) * Real.sqrt (p j)) := by ring
    _ = (u : TangentSimplex c).1 j * (v : TangentSimplex c).1 j / p j := by rw [hsq]

theorem fisherRaoMetric_norm_sq (c : ℕ) [NeZero c] (p : OpenSimplex c)
    (u : TangentSpace 𝓘(ℝ, TangentSimplex c) p) :
    ‖u‖ ^ 2 = ∑ j : Fin c, (u : TangentSimplex c).1 j ^ 2 / p j :=
  calc ‖u‖ ^ 2 = inner ℝ u u := (real_inner_self_eq_norm_sq u).symm
    _ = ∑ j : Fin c, (u : TangentSimplex c).1 j * (u : TangentSimplex c).1 j / p j :=
      fisherRaoMetric_inner c p u u
    _ = ∑ j : Fin c, (u : TangentSimplex c).1 j ^ 2 / p j :=
      Finset.sum_congr rfl fun j _ ↦ by ring

theorem norm_eq_norm_mvfderiv_simplexSphereMap (c : ℕ) [NeZero c] (p : OpenSimplex c)
    (u : TangentSpace 𝓘(ℝ, TangentSimplex c) p) :
    ‖u‖ = ‖mvfderiv 𝓘(ℝ, TangentSimplex c) (simplexSphereMap c) p u‖ := by
  have hsq : ‖u‖ ^ 2 = ‖mvfderiv 𝓘(ℝ, TangentSimplex c) (simplexSphereMap c) p u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    exact TauCeti.inducedRiemannianMetric_inner (simplexSphereMap c)
      (contMDiff_simplexSphereMap c (ω + 1)) (injective_mvfderiv_simplexSphereMap c) p u u
  nlinarith [norm_nonneg u,
    norm_nonneg (mvfderiv 𝓘(ℝ, TangentSimplex c) (simplexSphereMap c) p u)]

end FisherRaoMetric

section PositiveSphereIsometry

/-- Positive orthant `S^{c-1}_{>0}(2) = {y ∈ ℝ^c | ‖y‖ = 2 ∧ ∀ j, 0 < y j}` of the radius-`2`
sphere in `EuclideanSpace ℝ (Fin c)`. -/
@[ext]
structure PositiveSphereOrthant (c : ℕ) where
  /-- Underlying vector in `EuclideanSpace ℝ (Fin c)`. -/
  val : EuclideanSpace ℝ (Fin c)
  /-- Radius-`2` sphere constraint. -/
  norm_eq_two' : ‖val‖ = 2
  /-- Every coordinate is strictly positive. -/
  pos' : ∀ j : Fin c, 0 < val j

instance (c : ℕ) : FunLike (PositiveSphereOrthant c) (Fin c) ℝ where
  coe y j := y.val j
  coe_injective _ _ h := PositiveSphereOrthant.ext (PiLp.ext (congrFun h))

@[ext] theorem PositiveSphereOrthant.ext_apply {c : ℕ} {x y : PositiveSphereOrthant c}
    (h : ∀ j : Fin c, x j = y j) : x = y := DFunLike.ext x y h

@[simp] theorem PositiveSphereOrthant.coe_val {c : ℕ} (y : PositiveSphereOrthant c) (j : Fin c) :
    y.val j = y j := rfl

theorem PositiveSphereOrthant.norm_eq_two {c : ℕ} (y : PositiveSphereOrthant c) :
    ‖y.val‖ = 2 := y.norm_eq_two'

theorem PositiveSphereOrthant.pos {c : ℕ} (y : PositiveSphereOrthant c) (j : Fin c) :
    0 < y j := y.pos' j

theorem PositiveSphereOrthant.nonneg {c : ℕ} (y : PositiveSphereOrthant c) (j : Fin c) :
    0 ≤ y j := (y.pos j).le

theorem PositiveSphereOrthant.ne_zero {c : ℕ} (y : PositiveSphereOrthant c) (j : Fin c) :
    y j ≠ 0 := (y.pos j).ne'

theorem PositiveSphereOrthant.sum_sq_eq_four {c : ℕ} (y : PositiveSphereOrthant c) :
    ∑ j : Fin c, y j ^ 2 = 4 := by
  have hsq : ‖y.val‖ ^ 2 = 4 := by rw [y.norm_eq_two]; norm_num
  rw [EuclideanSpace.norm_sq_eq] at hsq
  simpa only [PositiveSphereOrthant.coe_val, Real.norm_eq_abs, sq_abs] using hsq

instance (c : ℕ) : TopologicalSpace (PositiveSphereOrthant c) :=
  TopologicalSpace.induced PositiveSphereOrthant.val inferInstance

theorem PositiveSphereOrthant.isInducing_val (c : ℕ) :
    Topology.IsInducing
      (PositiveSphereOrthant.val : PositiveSphereOrthant c → EuclideanSpace ℝ (Fin c)) := ⟨rfl⟩

theorem PositiveSphereOrthant.val_injective (c : ℕ) :
    Function.Injective
      (PositiveSphereOrthant.val : PositiveSphereOrthant c → EuclideanSpace ℝ (Fin c)) :=
  fun _ _ h ↦ PositiveSphereOrthant.ext h

theorem PositiveSphereOrthant.isEmbedding_val (c : ℕ) :
    Topology.IsEmbedding
      (PositiveSphereOrthant.val : PositiveSphereOrthant c → EuclideanSpace ℝ (Fin c)) :=
  ⟨PositiveSphereOrthant.isInducing_val c, PositiveSphereOrthant.val_injective c⟩

@[continuity, fun_prop] theorem PositiveSphereOrthant.continuous_val (c : ℕ) :
    Continuous (PositiveSphereOrthant.val : PositiveSphereOrthant c → EuclideanSpace ℝ (Fin c)) :=
  continuous_induced_dom

instance (c : ℕ) : T3Space (PositiveSphereOrthant c) :=
  (PositiveSphereOrthant.isEmbedding_val c).t3Space

instance (c : ℕ) : SecondCountableTopology (PositiveSphereOrthant c) :=
  (PositiveSphereOrthant.isEmbedding_val c).secondCountableTopology

/-- Open positive orthant in the unit sphere `Metric.sphere (0 : EuclideanSpace ℝ (Fin c)) 1`. -/
@[expose] def unitSpherePosOrthant (c : ℕ) :
    TopologicalSpace.Opens (Metric.sphere (0 : EuclideanSpace ℝ (Fin c)) 1) where
  carrier := {x | ∀ j : Fin c, 0 < x.1 j}
  is_open' := by
    rw [show {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin c)) 1 | ∀ j : Fin c, 0 < x.1 j} =
        ⋂ j : Fin c, {x | 0 < x.1 j} by ext x; simp]
    exact isOpen_iInter_of_finite fun j ↦
      isOpen_lt continuous_const ((coordProj c j).continuous.comp continuous_subtype_val)

/-- Radial rescaling homeomorphism `y ↦ (1 / 2) • y` from `PositiveSphereOrthant c` onto
`unitSpherePosOrthant c`. -/
@[expose] def positiveSphereOrthantToUnitHomeomorph (c : ℕ) :
    PositiveSphereOrthant c ≃ₜ unitSpherePosOrthant c where
  toFun y := ⟨⟨(1 / 2 : ℝ) • y.val, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (by norm_num), y.norm_eq_two]
    norm_num⟩, fun j ↦ by
    change 0 < (1 / 2 : ℝ) * y j; exact mul_pos (by norm_num) (y.pos j)⟩
  invFun x :=
    { val := (2 : ℝ) • x.1.1
      norm_eq_two' := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num), mem_sphere_zero_iff_norm.mp x.1.2,
          mul_one]
      pos' := fun j ↦ by
        change 0 < (2 : ℝ) * x.1.1 j; exact mul_pos (by norm_num) (x.2 j) }
  left_inv y := by
    ext j; change (2 : ℝ) * ((1 / 2 : ℝ) * y j) = y j; ring
  right_inv x := by
    refine Subtype.ext (Subtype.ext ?_); ext j
    change (1 / 2 : ℝ) * ((2 : ℝ) * x.1.1 j) = x.1.1 j; ring
  continuous_toFun := by
    have h1 : Continuous (fun y : PositiveSphereOrthant c ↦ (1 / 2 : ℝ) • y.val) :=
      (PositiveSphereOrthant.continuous_val c).const_smul (1 / 2 : ℝ)
    have h2 : Continuous (fun y : PositiveSphereOrthant c ↦
        (⟨(1 / 2 : ℝ) • y.val, by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (by norm_num),
            y.norm_eq_two]; norm_num⟩ : Metric.sphere (0 : EuclideanSpace ℝ (Fin c)) 1)) :=
      h1.subtype_mk _
    exact h2.subtype_mk _
  continuous_invFun := by
    rw [(PositiveSphereOrthant.isInducing_val c).continuous_iff]
    exact (continuous_subtype_val.comp continuous_subtype_val).const_smul (2 : ℝ)

instance (c : ℕ) [NeZero c] :
    ChartedSpace (EuclideanSpace ℝ (Fin (c - 1))) (PositiveSphereOrthant c) :=
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin c)) = (c - 1) + 1) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact (Nat.succ_pred_eq_of_pos (NeZero.pos c)).symm⟩
  (positiveSphereOrthantToUnitHomeomorph c).isLocalHomeomorph.chartedSpaceComap

instance (c : ℕ) [NeZero c] (r : ℕ∞ω) :
    IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin (c - 1))) r (PositiveSphereOrthant c) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin c)) = (c - 1) + 1) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact (Nat.succ_pred_eq_of_pos (NeZero.pos c)).symm⟩
  exact (positiveSphereOrthantToUnitHomeomorph c).isLocalHomeomorph.isManifold_chartedSpaceComap

theorem PositiveSphereOrthant.contMDiff_val (c : ℕ) [NeZero c] (r : ℕ∞ω) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (c - 1))) 𝓘(ℝ, EuclideanSpace ℝ (Fin c)) r
      (PositiveSphereOrthant.val : PositiveSphereOrthant c → EuclideanSpace ℝ (Fin c)) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin c)) = (c - 1) + 1) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact (Nat.succ_pred_eq_of_pos (NeZero.pos c)).symm⟩
  have h1 : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (c - 1))) 𝓘(ℝ, EuclideanSpace ℝ (Fin (c - 1))) r
      (positiveSphereOrthantToUnitHomeomorph c) :=
    (positiveSphereOrthantToUnitHomeomorph c).isLocalHomeomorph.contMDiff_chartedSpaceComap
  have h2 : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (c - 1))) 𝓘(ℝ, EuclideanSpace ℝ (Fin (c - 1))) r
      (Subtype.val : unitSpherePosOrthant c → Metric.sphere (0 : EuclideanSpace ℝ (Fin c)) 1) :=
    contMDiff_subtype_val
  have h3 : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (c - 1))) 𝓘(ℝ, EuclideanSpace ℝ (Fin c)) r
      (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin c)) 1 → EuclideanSpace ℝ (Fin c)) :=
    contMDiff_coe_sphere
  have h4 : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin c)) 𝓘(ℝ, EuclideanSpace ℝ (Fin c)) r
      (fun x : EuclideanSpace ℝ (Fin c) ↦ (2 : ℝ) • x) :=
    (contDiff_id.const_smul (2 : ℝ)).contMDiff
  refine (h4.comp (h3.comp (h2.comp h1))).congr fun y ↦ ?_
  ext j; change y j = (2 : ℝ) * ((1 / 2 : ℝ) * y j); ring

private theorem contMDiff_toOpens_of_contMDiff_val
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {B : Type*} [TopologicalSpace B] [ChartedSpace H' B]
    {U : TopologicalSpace.Opens B} {r : ℕ∞ω} {f : M → U}
    (hf : ContMDiff I I' r (Subtype.val ∘ f)) : ContMDiff I I' r f := by
  intro x
  have hfx := hf x
  have hcont : ContinuousAt f x :=
    Topology.IsInducing.subtypeVal.continuousAt_iff.mpr hfx.continuousAt
  rw [contMDiffAt_iff] at hfx ⊢
  exact ⟨hcont, hfx.2⟩

theorem contMDiff_positiveSphereOrthant_of_val
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {c : ℕ} [NeZero c] {r : ℕ∞ω} [IsManifold I r M] {f : M → PositiveSphereOrthant c}
    (hf : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin c)) r (PositiveSphereOrthant.val ∘ f)) :
    ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin (c - 1))) r f := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin c)) = (c - 1) + 1) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact (Nat.succ_pred_eq_of_pos (NeZero.pos c)).symm⟩
  rw [(positiveSphereOrthantToUnitHomeomorph c).isLocalHomeomorph.contMDiff_chartedSpaceComap_iff]
  refine ⟨(PositiveSphereOrthant.isInducing_val c).continuous_iff.mpr hf.continuous, ?_⟩
  refine contMDiff_toOpens_of_contMDiff_val ?_
  have hscaled : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin c)) r
      (fun x : M ↦ (1 / 2 : ℝ) • (f x).val) :=
    (contDiff_id.const_smul (1 / 2 : ℝ)).contMDiff.comp hf
  exact hscaled.codRestrict_sphere fun x ↦ by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (by norm_num), (f x).norm_eq_two]
    norm_num

/-- Square-root sphere map `OpenSimplex c → PositiveSphereOrthant c`, sending `p ↦ 2 √p`. -/
@[expose] def simplexSphereMapToOrthant (c : ℕ) (p : OpenSimplex c) : PositiveSphereOrthant c where
  val := simplexSphereMap c p
  norm_eq_two' := norm_simplexSphereMap c p
  pos' j := by
    change 0 < 2 * Real.sqrt (p j)
    exact mul_pos (by norm_num) (Real.sqrt_pos.2 (p.pos j))

@[simp] theorem simplexSphereMapToOrthant_val (c : ℕ) (p : OpenSimplex c) :
    (simplexSphereMapToOrthant c p).val = simplexSphereMap c p := rfl

/-- Inverse map `PositiveSphereOrthant c → OpenSimplex c`, sending `y ↦ (1 / 4) y^2`. -/
@[expose] def positiveSphereOrthantToSimplex (c : ℕ) (y : PositiveSphereOrthant c) :
    OpenSimplex c where
  val := WithLp.toLp 2 fun j ↦ (1 / 4 : ℝ) * y j ^ 2
  sum_eq_one' := by
    change ∑ j : Fin c, (1 / 4 : ℝ) * y j ^ 2 = 1
    rw [← Finset.mul_sum, y.sum_sq_eq_four]; norm_num
  pos' j := by
    change 0 < (1 / 4 : ℝ) * y j ^ 2
    exact mul_pos (by norm_num) (sq_pos_of_pos (y.pos j))

@[simp] theorem positiveSphereOrthantToSimplex_apply (c : ℕ) (y : PositiveSphereOrthant c)
    (j : Fin c) : positiveSphereOrthantToSimplex c y j = (1 / 4 : ℝ) * y j ^ 2 := rfl

theorem contMDiff_simplexSphereMapToOrthant (c : ℕ) [NeZero c] (r : ℕ∞ω) :
    ContMDiff 𝓘(ℝ, TangentSimplex c) 𝓘(ℝ, EuclideanSpace ℝ (Fin (c - 1))) r
      (simplexSphereMapToOrthant c) :=
  contMDiff_positiveSphereOrthant_of_val (contMDiff_simplexSphereMap c r)

theorem contMDiff_positiveSphereOrthantToSimplex (c : ℕ) [NeZero c] (r : ℕ∞ω) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (c - 1))) 𝓘(ℝ, TangentSimplex c) r
      (positiveSphereOrthantToSimplex c) := by
  rw [contMDiff_openSimplex_iff]
  have hsq : ContDiff ℝ r (fun x : EuclideanSpace ℝ (Fin c) ↦
      (WithLp.toLp 2 fun j : Fin c ↦ (1 / 4 : ℝ) * x j ^ 2 : EuclideanSpace ℝ (Fin c))) :=
    (toEuclideanEquiv c).symm.contDiff.comp
      (contDiff_pi.mpr fun j ↦ contDiff_const.mul ((coordProj c j).contDiff.pow 2))
  exact hsq.contMDiff.comp (PositiveSphereOrthant.contMDiff_val c r)

/-- Smooth diffeomorphism `OpenSimplex c ≃ₘ^∞ PositiveSphereOrthant c`, mapping `p ↦ 2 √p` with
inverse `y ↦ (1 / 4) y^2`. -/
@[expose] def simplexSphereDiffeomorph (c : ℕ) [NeZero c] :
    Diffeomorph 𝓘(ℝ, TangentSimplex c) 𝓘(ℝ, EuclideanSpace ℝ (Fin (c - 1)))
      (OpenSimplex c) (PositiveSphereOrthant c) ∞ where
  toFun := simplexSphereMapToOrthant c
  invFun := positiveSphereOrthantToSimplex c
  left_inv p := by
    ext j; change (1 / 4 : ℝ) * (2 * Real.sqrt (p j)) ^ 2 = p j
    rw [mul_pow, Real.sq_sqrt (p.nonneg j)]; ring
  right_inv y := by
    ext j; change 2 * Real.sqrt ((1 / 4 : ℝ) * y j ^ 2) = y j
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 4), Real.sqrt_sq (y.nonneg j),
      show Real.sqrt (1 / 4 : ℝ) = 1 / 2 by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    ring
  contMDiff_toFun := contMDiff_simplexSphereMapToOrthant c ∞
  contMDiff_invFun := contMDiff_positiveSphereOrthantToSimplex c ∞

@[simp] theorem simplexSphereDiffeomorph_apply (c : ℕ) [NeZero c] (p : OpenSimplex c) :
    simplexSphereDiffeomorph c p = simplexSphereMapToOrthant c p := rfl

@[simp] theorem simplexSphereDiffeomorph_symm_apply (c : ℕ) [NeZero c]
    (y : PositiveSphereOrthant c) :
    (simplexSphereDiffeomorph c).symm y = positiveSphereOrthantToSimplex c y := rfl

theorem mvfderiv_positiveSphereOrthant_val_comp_simplexSphereDiffeomorph (c : ℕ) [NeZero c]
    (p : OpenSimplex c) (u : TangentSpace 𝓘(ℝ, TangentSimplex c) p) :
    mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (c - 1))) PositiveSphereOrthant.val
        (simplexSphereDiffeomorph c p)
        (mfderiv 𝓘(ℝ, TangentSimplex c) 𝓘(ℝ, EuclideanSpace ℝ (Fin (c - 1)))
          (simplexSphereDiffeomorph c) p u) =
      mvfderiv 𝓘(ℝ, TangentSimplex c) (simplexSphereMap c) p u := by
  have h1 : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (c - 1)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin c)) PositiveSphereOrthant.val (simplexSphereDiffeomorph c p) :=
    (PositiveSphereOrthant.contMDiff_val c 1).mdifferentiableAt one_ne_zero
  have h2 : MDifferentiableAt 𝓘(ℝ, TangentSimplex c) 𝓘(ℝ, EuclideanSpace ℝ (Fin (c - 1)))
      (simplexSphereDiffeomorph c) p :=
    (simplexSphereDiffeomorph c).contMDiff.mdifferentiable (by simp) p
  rw [mvfderiv_apply_eq_mfderiv_apply, mvfderiv_apply_eq_mfderiv_apply,
    ← ContinuousLinearMap.comp_apply, ← mfderiv_comp p h1 h2]
  rfl

theorem injective_mvfderiv_positiveSphereOrthant_val (c : ℕ) [NeZero c]
    (y : PositiveSphereOrthant c) :
    Function.Injective
      (mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (c - 1))) PositiveSphereOrthant.val y) := by
  obtain ⟨p, rfl⟩ : ∃ p : OpenSimplex c, simplexSphereDiffeomorph c p = y :=
    ⟨(simplexSphereDiffeomorph c).symm y, (simplexSphereDiffeomorph c).apply_symm_apply y⟩
  intro w₁ w₂ hw
  have hbij : Function.Surjective (mfderiv 𝓘(ℝ, TangentSimplex c)
      𝓘(ℝ, EuclideanSpace ℝ (Fin (c - 1))) (simplexSphereDiffeomorph c) p) := by
    intro w
    let ψ := simplexSphereDiffeomorph c
    have hcomp := mfderiv_comp (ψ p)
      (ψ.contMDiff.mdifferentiable (by simp) (ψ.symm (ψ p)))
      (ψ.symm.contMDiff.mdifferentiable (by simp) (ψ p))
    have hid : (ψ ∘ ψ.symm) = id := funext fun z ↦ ψ.apply_symm_apply z
    rw [hid, mfderiv_id] at hcomp
    have happ : (mfderiv 𝓘(ℝ, TangentSimplex c) 𝓘(ℝ, EuclideanSpace ℝ (Fin (c - 1)))
        ψ (ψ.symm (ψ p)))
        ((mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (c - 1))) 𝓘(ℝ, TangentSimplex c) ψ.symm (ψ p)) w) =
        w := congrArg (fun L ↦ L w) hcomp.symm
    have hsym : ψ.symm (ψ p) = p := ψ.symm_apply_apply p
    refine ⟨cast (congrArg (fun q : OpenSimplex c ↦ TangentSpace 𝓘(ℝ, TangentSimplex c) q) hsym)
      ((mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (c - 1))) 𝓘(ℝ, TangentSimplex c) ψ.symm (ψ p)) w), ?_⟩
    revert happ
    generalize ψ.symm (ψ p) = q at hsym ⊢
    subst hsym
    intro happ; exact happ
  obtain ⟨u₁, rfl⟩ := hbij w₁
  obtain ⟨u₂, rfl⟩ := hbij w₂
  rw [mvfderiv_positiveSphereOrthant_val_comp_simplexSphereDiffeomorph,
    mvfderiv_positiveSphereOrthant_val_comp_simplexSphereDiffeomorph] at hw
  exact congrArg _ (injective_mvfderiv_simplexSphereMap c p hw)

/-- Induced Euclidean Riemannian metric on `PositiveSphereOrthant c` (`S^{c-1}_{>0}(2)`). -/
@[expose] def positiveSphereOrthantMetric (c : ℕ) [NeZero c] :
    ContMDiffRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin (c - 1))) ω
      (EuclideanSpace ℝ (Fin (c - 1)))
      (fun y : PositiveSphereOrthant c ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (c - 1))) y) :=
  TauCeti.inducedRiemannianMetric (n := ω) PositiveSphereOrthant.val
    (PositiveSphereOrthant.contMDiff_val c (ω + 1))
    (injective_mvfderiv_positiveSphereOrthant_val c)

instance (c : ℕ) [NeZero c] :
    RiemannianBundle
      (fun y : PositiveSphereOrthant c ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (c - 1))) y) :=
  ⟨(positiveSphereOrthantMetric c).toRiemannianMetric⟩

/-- `simplexSphereDiffeomorph c` is a Riemannian isometry from `(OpenSimplex c, fisherRaoMetric c)`
onto `PositiveSphereOrthant c` equipped with the induced radius-`2` sphere metric. -/
theorem inner_positiveSphereOrthant_mfderiv_simplexSphereDiffeomorph (c : ℕ) [NeZero c]
    (p : OpenSimplex c) (u v : TangentSpace 𝓘(ℝ, TangentSimplex c) p) :
    inner ℝ
      (mfderiv 𝓘(ℝ, TangentSimplex c) 𝓘(ℝ, EuclideanSpace ℝ (Fin (c - 1)))
        (simplexSphereDiffeomorph c) p u)
      (mfderiv 𝓘(ℝ, TangentSimplex c) 𝓘(ℝ, EuclideanSpace ℝ (Fin (c - 1)))
        (simplexSphereDiffeomorph c) p v) = inner ℝ u v := by
  change (positiveSphereOrthantMetric c).inner (simplexSphereDiffeomorph c p) _ _ =
    (fisherRaoMetric c).inner p u v
  rw [positiveSphereOrthantMetric, fisherRaoMetric, TauCeti.inducedRiemannianMetric_inner,
    TauCeti.inducedRiemannianMetric_inner,
    mvfderiv_positiveSphereOrthant_val_comp_simplexSphereDiffeomorph,
    mvfderiv_positiveSphereOrthant_val_comp_simplexSphereDiffeomorph]

end PositiveSphereIsometry

section GeodesicDistance

private theorem sum_sqrt_mul_pos {c : ℕ} [NeZero c] (p q : OpenSimplex c) :
    0 < ∑ j : Fin c, Real.sqrt (p j * q j) :=
  lt_of_lt_of_le (Real.sqrt_pos.2 (mul_pos (p.pos 0) (q.pos 0)))
    (Finset.single_le_sum (f := fun j : Fin c ↦ Real.sqrt (p j * q j))
      (fun _ _ ↦ Real.sqrt_nonneg _) (Finset.mem_univ (0 : Fin c)))

private theorem sum_sqrt_mul_le_one {c : ℕ} (p q : OpenSimplex c) :
    ∑ j : Fin c, Real.sqrt (p j * q j) ≤ 1 := by
  have hsq : 0 ≤ ∑ j : Fin c, (Real.sqrt (p j) - Real.sqrt (q j)) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexp : ∑ j : Fin c, (Real.sqrt (p j) - Real.sqrt (q j)) ^ 2 =
      2 - 2 * ∑ j : Fin c, Real.sqrt (p j * q j) := by
    have hterm : ∀ j : Fin c, (Real.sqrt (p j) - Real.sqrt (q j)) ^ 2 =
        p j + q j - 2 * Real.sqrt (p j * q j) := fun j ↦ by
      rw [sub_sq, Real.sq_sqrt (p.nonneg j), Real.sq_sqrt (q.nonneg j),
        Real.sqrt_mul (p.nonneg j)]; ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      p.sum_eq_one, q.sum_eq_one]; ring
  linarith

private theorem sum_sqrt_mul_lt_one_of_ne {c : ℕ} {p q : OpenSimplex c} (hpq : p ≠ q) :
    ∑ j : Fin c, Real.sqrt (p j * q j) < 1 := by
  have hne : ∃ j : Fin c, Real.sqrt (p j) ≠ Real.sqrt (q j) := by
    by_contra hall; push Not at hall
    apply hpq; ext j
    have hsq := congrArg (· ^ 2) (hall j)
    rwa [Real.sq_sqrt (p.nonneg j), Real.sq_sqrt (q.nonneg j)] at hsq
  obtain ⟨j₀, hj₀⟩ := hne
  have hpos : 0 < ∑ j : Fin c, (Real.sqrt (p j) - Real.sqrt (q j)) ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_ne_zero (sub_ne_zero.mpr hj₀))
      (Finset.single_le_sum (f := fun j : Fin c ↦ (Real.sqrt (p j) - Real.sqrt (q j)) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j₀))
  have hexp : ∑ j : Fin c, (Real.sqrt (p j) - Real.sqrt (q j)) ^ 2 =
      2 - 2 * ∑ j : Fin c, Real.sqrt (p j * q j) := by
    have hterm : ∀ j : Fin c, (Real.sqrt (p j) - Real.sqrt (q j)) ^ 2 =
        p j + q j - 2 * Real.sqrt (p j * q j) := fun j ↦ by
      rw [sub_sq, Real.sq_sqrt (p.nonneg j), Real.sq_sqrt (q.nonneg j),
        Real.sqrt_mul (p.nonneg j)]; ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      p.sum_eq_one, q.sum_eq_one]; ring
  linarith

private theorem inner_simplexSphereMap_eq {c : ℕ} (p q : OpenSimplex c) :
    inner ℝ (simplexSphereMap c p) (simplexSphereMap c q) =
      4 * ∑ j : Fin c, Real.sqrt (p j * q j) := by
  rw [PiLp.inner_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [simplexSphereMap_apply, RCLike.inner_apply, conj_trivial,
    Real.sqrt_mul (p.nonneg j)]; ring

private theorem inner_simplexSphereMap_mvfderiv_eq_zero {c : ℕ} [NeZero c] (p : OpenSimplex c)
    (v : TangentSpace 𝓘(ℝ, TangentSimplex c) p) :
    inner ℝ (simplexSphereMap c p) (mvfderiv 𝓘(ℝ, TangentSimplex c) (simplexSphereMap c) p v) =
      0 := by
  let v' : TangentSimplex c := v
  rw [PiLp.inner_apply]
  have hterm : ∀ j : Fin c,
      mvfderiv 𝓘(ℝ, TangentSimplex c) (simplexSphereMap c) p v j * simplexSphereMap c p j =
        2 * v'.1 j := fun j ↦ by
    rw [mvfderiv_simplexSphereMap_apply, simplexSphereMap_apply]
    have hs : Real.sqrt (p j) ≠ 0 := (Real.sqrt_pos.2 (p.pos j)).ne'
    change (v'.1 j / Real.sqrt (p j)) * (2 * Real.sqrt (p j)) = 2 * v'.1 j
    field_simp [hs]
  simp only [RCLike.inner_apply, conj_trivial, hterm, ← Finset.mul_sum]
  rw [TangentSimplex.sum_coe v', mul_zero]

private theorem mvfderiv_real_one_eq_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} {v : E} {t : ℝ} (hg : HasDerivAt g v t) :
    mvfderiv 𝓘(ℝ, ℝ) g t 1 = v := by
  rw [mvfderiv_apply_eq_mfderiv_apply, mfderiv_eq_fderiv, hg.hasFDerivAt.fderiv]
  change (1 : ℝ) • v = v; exact one_smul ℝ v

private theorem riemannianEDist_openSimplex_le (c : ℕ) [NeZero c] (p q : OpenSimplex c) :
    Manifold.riemannianEDist 𝓘(ℝ, TangentSimplex c) p q ≤
      ENNReal.ofReal (2 * Real.arccos (∑ j : Fin c, Real.sqrt (p j * q j))) := by
  by_cases hpq : p = q
  · subst hpq; simp only [Manifold.riemannianEDist_self, zero_le]
  set S : ℝ := ∑ j : Fin c, Real.sqrt (p j * q j)
  have hS_pos : 0 < S := sum_sqrt_mul_pos p q
  have hS_lt : S < 1 := sum_sqrt_mul_lt_one_of_ne hpq
  set α : ℝ := Real.arccos S
  have hα_pos : 0 < α := Real.arccos_pos.mpr hS_lt
  have hα_lt_pi : α < Real.pi := by
    have hlt : Real.arccos S < Real.pi / 2 := Real.arccos_lt_pi_div_two.mpr hS_pos
    linarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα_pos hα_lt_pi
  have hcosα : Real.cos α = S := Real.cos_arccos (by linarith) hS_lt.le
  let A : ℝ → ℝ := fun t ↦ Real.sin (α * (1 - t)) / Real.sin α
  let B : ℝ → ℝ := fun t ↦ Real.sin (α * t) / Real.sin α
  let u : ℝ → EuclideanSpace ℝ (Fin c) :=
    fun t ↦ WithLp.toLp 2 fun j ↦ A t * Real.sqrt (p j) + B t * Real.sqrt (q j)
  have hu_norm : ∀ t : ℝ, ∑ j : Fin c, (u t j) ^ 2 = 1 := fun t ↦ by
    have hexp : ∑ j : Fin c, (u t j) ^ 2 = A t ^ 2 + 2 * A t * B t * S + B t ^ 2 := by
      have hterm : ∀ j : Fin c, (u t j) ^ 2 =
          A t ^ 2 * p j + 2 * A t * B t * Real.sqrt (p j * q j) + B t ^ 2 * q j := fun j ↦ by
        change (A t * Real.sqrt (p j) + B t * Real.sqrt (q j)) ^ 2 = _
        rw [add_sq, mul_pow, mul_pow, Real.sq_sqrt (p.nonneg j), Real.sq_sqrt (q.nonneg j),
          Real.sqrt_mul (p.nonneg j)]; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, p.sum_eq_one, q.sum_eq_one]; ring
    rw [hexp, ← hcosα]
    have htrig : Real.sin (α * (1 - t)) =
        Real.sin α * Real.cos (α * t) - Real.cos α * Real.sin (α * t) := by
      rw [mul_sub, mul_one, Real.sin_sub]
    have hpyth := Real.sin_sq_add_cos_sq (α * t)
    have hpythα := Real.sin_sq_add_cos_sq α
    simp only [A, B, htrig]; field_simp [hsin_pos.ne']; nlinarith
  have hu_pos_Icc : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ j : Fin c, 0 < u t j := fun t ht j ↦ by
    change 0 < A t * Real.sqrt (p j) + B t * Real.sqrt (q j)
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · simp only [A, B, sub_zero, mul_one, div_self hsin_pos.ne', mul_zero, Real.sin_zero, zero_div,
        one_mul, zero_mul, add_zero]
      exact Real.sqrt_pos.2 (p.pos j)
    · rcases eq_or_lt_of_le ht.2 with rfl | ht1
      · simp only [A, B, sub_self, mul_zero, Real.sin_zero, zero_div, mul_one,
          div_self hsin_pos.ne', zero_mul, one_mul, zero_add]
        exact Real.sqrt_pos.2 (q.pos j)
      · have hA : 0 < A t := div_pos (Real.sin_pos_of_pos_of_lt_pi (by nlinarith) (by nlinarith))
          hsin_pos
        have hB : 0 < B t := div_pos (Real.sin_pos_of_pos_of_lt_pi (by nlinarith) (by nlinarith))
          hsin_pos
        exact add_pos (mul_pos hA (Real.sqrt_pos.2 (p.pos j)))
          (mul_pos hB (Real.sqrt_pos.2 (q.pos j)))
  let U : Set ℝ := {t : ℝ | ∀ j : Fin c, 0 < u t j}
  have hU_open : IsOpen U := by
    rw [show U = ⋂ j : Fin c, {t : ℝ | 0 < u t j} by ext t; simp [U]]
    exact isOpen_iInter_of_finite fun j ↦ isOpen_lt continuous_const (by
      change Continuous (fun t : ℝ ↦ A t * Real.sqrt (p j) + B t * Real.sqrt (q j)); fun_prop)
  classical
  let γ : ℝ → OpenSimplex c := fun t ↦
    if ht : ∀ j : Fin c, 0 < u t j then
      { val := WithLp.toLp 2 fun j ↦ (u t j) ^ 2
        sum_eq_one' := hu_norm t
        pos' := fun j ↦ sq_pos_of_pos (ht j) }
    else p
  have hγ_eq : ∀ t ∈ U, (γ t).val = WithLp.toLp 2 fun j ↦ (u t j) ^ 2 := fun t ht ↦ by
    dsimp only [γ]; split_ifs with h
    · rfl
    · exact absurd ht h
  have hγ0 : γ 0 = p := by
    ext j; rw [← OpenSimplex.coe_val, hγ_eq 0 (hu_pos_Icc 0 (left_mem_Icc.mpr zero_le_one))]
    change (A 0 * Real.sqrt (p j) + B 0 * Real.sqrt (q j)) ^ 2 = p j
    simp only [A, B, sub_zero, mul_one, div_self hsin_pos.ne', mul_zero, Real.sin_zero, zero_div,
      one_mul, zero_mul, add_zero, Real.sq_sqrt (p.nonneg j)]
  have hγ1 : γ 1 = q := by
    ext j; rw [← OpenSimplex.coe_val, hγ_eq 1 (hu_pos_Icc 1 (right_mem_Icc.mpr zero_le_one))]
    change (A 1 * Real.sqrt (p j) + B 1 * Real.sqrt (q j)) ^ 2 = q j
    simp only [A, B, sub_self, mul_zero, Real.sin_zero, zero_div, mul_one, div_self hsin_pos.ne',
      zero_mul, one_mul, zero_add, Real.sq_sqrt (q.nonneg j)]
  have hu_cd : ContDiff ℝ 1 u := by
    refine (toEuclideanEquiv c).symm.contDiff.comp (contDiff_pi.mpr fun j ↦ ?_)
    have hA_cd : ContDiff ℝ 1 A :=
      (Real.contDiff_sin.comp (contDiff_const.mul (contDiff_const.sub contDiff_id))).div_const _
    have hB_cd : ContDiff ℝ 1 B :=
      (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).div_const _
    exact (hA_cd.mul contDiff_const).add (hB_cd.mul contDiff_const)
  have hγ_smooth : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentSimplex c) 1 γ (Set.Icc 0 1) := by
    rw [contMDiffOn_openSimplex_iff]
    have hsq_cd : ContDiff ℝ 1
        (fun t : ℝ ↦ (WithLp.toLp 2 fun j : Fin c ↦ (u t j) ^ 2 : EuclideanSpace ℝ (Fin c))) :=
      (toEuclideanEquiv c).symm.contDiff.comp
        (contDiff_pi.mpr fun j ↦ ((coordProj c j).contDiff.comp hu_cd).pow 2)
    intro t ht
    exact (hsq_cd.contMDiff t).contMDiffWithinAt.congr_of_eventuallyEq
      (nhdsWithin_le_nhds (Filter.eventually_of_mem (hU_open.mem_nhds (hu_pos_Icc t ht))
        fun s hs ↦ hγ_eq s hs)) (hγ_eq t (hu_pos_Icc t ht))
  refine (Manifold.riemannianEDist_le_pathELength hγ_smooth hγ0 hγ1 zero_le_one).trans ?_
  rw [Manifold.pathELength_eq_lintegral_mfderiv_Ioo]
  have hspeed : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentSimplex c) γ t 1‖ₑ = ENNReal.ofReal (2 * α) := by
    intro t ht
    have hψγ_ev : (simplexSphereMap c ∘ γ) =ᶠ[𝓝 t] fun s : ℝ ↦ (2 : ℝ) • u s := by
      filter_upwards [hU_open.mem_nhds (hu_pos_Icc t (Set.Ioo_subset_Icc_self ht))] with s hs
      ext j
      simp only [Function.comp_apply, simplexSphereMap_apply, ← OpenSimplex.coe_val, hγ_eq s hs,
        PiLp.smul_apply, smul_eq_mul]
      change 2 * Real.sqrt ((u s j) ^ 2) = 2 * u s j
      rw [Real.sqrt_sq (hs j).le]
    have hA' : HasDerivAt A (-(α * Real.cos (α * (1 - t))) / Real.sin α) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ α * (1 - s)) (-α) t := by
        simpa using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).const_mul α
      have h2 := h1.sin.div_const (Real.sin α)
      convert h2 using 1; ring
    have hB' : HasDerivAt B (α * Real.cos (α * t) / Real.sin α) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ α * s) α t := by
        simpa using (hasDerivAt_id t).const_mul α
      have h2 := h1.sin.div_const (Real.sin α)
      convert h2 using 1; ring
    let u' : EuclideanSpace ℝ (Fin c) := WithLp.toLp 2 fun j ↦
      (-(α * Real.cos (α * (1 - t))) / Real.sin α) * Real.sqrt (p j) +
        (α * Real.cos (α * t) / Real.sin α) * Real.sqrt (q j)
    have hu_deriv : HasDerivAt u u' t := by
      have hpi : HasFDerivAt
          (fun s : ℝ ↦ fun j : Fin c ↦ A s * Real.sqrt (p j) + B s * Real.sqrt (q j))
          (ContinuousLinearMap.pi fun j : Fin c ↦
            ((-(α * Real.cos (α * (1 - t))) / Real.sin α) * Real.sqrt (p j) +
              (α * Real.cos (α * t) / Real.sin α) * Real.sqrt (q j)) •
              ContinuousLinearMap.id ℝ ℝ) t :=
        hasFDerivAt_pi.mpr fun j ↦ by
          have hd := ((hA'.mul_const (Real.sqrt (p j))).add
            (hB'.mul_const (Real.sqrt (q j)))).hasFDerivAt
          convert hd using 1; ext; simp [mul_comm]
      have hf := ((toEuclideanEquiv c).symm.hasFDerivAt.comp t hpi).hasDerivAt
      refine (hf.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
      ext j; simp [u']
    have hψγ_deriv : HasDerivAt (simplexSphereMap c ∘ γ) ((2 : ℝ) • u') t :=
      (hu_deriv.const_smul (2 : ℝ)).congr_of_eventuallyEq hψγ_ev
    have hγ_mdiff : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentSimplex c) γ t :=
      ((hγ_smooth t (Set.Ioo_subset_Icc_self ht)).contMDiffAt
        (Icc_mem_nhds ht.1 ht.2)).mdifferentiableAt one_ne_zero
    have hmv : mvfderiv 𝓘(ℝ, TangentSimplex c) (simplexSphereMap c) (γ t)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentSimplex c) γ t 1) = (2 : ℝ) • u' := by
      have hcomp := mvfderiv_comp t
        ((contMDiff_simplexSphereMap c 1).mdifferentiableAt one_ne_zero) hγ_mdiff
      have h1 : mvfderiv 𝓘(ℝ, ℝ) (simplexSphereMap c ∘ γ) t 1 = (2 : ℝ) • u' :=
        mvfderiv_real_one_eq_deriv hψγ_deriv
      rw [← h1, hcomp]; rfl
    have hu'_norm : ‖u'‖ = α := by
      have hsq : ‖u'‖ ^ 2 = α ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        set cA := -(α * Real.cos (α * (1 - t))) / Real.sin α
        set cB := α * Real.cos (α * t) / Real.sin α
        have hexp : ∑ j : Fin c, ‖u' j‖ ^ 2 = cA ^ 2 + 2 * cA * cB * S + cB ^ 2 := by
          have hterm : ∀ j : Fin c, ‖u' j‖ ^ 2 =
              cA ^ 2 * p j + 2 * cA * cB * Real.sqrt (p j * q j) + cB ^ 2 * q j := fun j ↦ by
            rw [Real.norm_eq_abs, sq_abs]
            change (cA * Real.sqrt (p j) + cB * Real.sqrt (q j)) ^ 2 = _
            rw [add_sq, mul_pow, mul_pow, Real.sq_sqrt (p.nonneg j), Real.sq_sqrt (q.nonneg j),
              Real.sqrt_mul (p.nonneg j)]; ring
          simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, p.sum_eq_one, q.sum_eq_one]
          ring
        rw [hexp, ← hcosα]
        have htrig : Real.cos (α * (1 - t)) =
            Real.cos α * Real.cos (α * t) + Real.sin α * Real.sin (α * t) := by
          rw [mul_sub, mul_one, Real.cos_sub]
        have hpyth := Real.sin_sq_add_cos_sq (α * t)
        have hpythα := Real.sin_sq_add_cos_sq α
        simp only [cA, cB, htrig]; field_simp [hsin_pos.ne']; nlinarith
      nlinarith [norm_nonneg u', hα_pos]
    rw [← ofReal_norm, norm_eq_norm_mvfderiv_simplexSphereMap, hmv, norm_smul,
      Real.norm_of_nonneg (by norm_num), hu'_norm]
  rw [MeasureTheory.setLIntegral_congr_fun measurableSet_Ioo hspeed,
    MeasureTheory.setLIntegral_const, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one]

private theorem le_riemannianEDist_openSimplex (c : ℕ) [NeZero c] (p q : OpenSimplex c) :
    ENNReal.ofReal (2 * Real.arccos (∑ j : Fin c, Real.sqrt (p j * q j))) ≤
      Manifold.riemannianEDist 𝓘(ℝ, TangentSimplex c) p q := by
  have hstep : ∀ r : ℝ, 0 < r → r < 1 →
      ENNReal.ofReal (2 * Real.arccos (r * ∑ j : Fin c, Real.sqrt (p j * q j)) -
        2 * Real.arccos r) ≤ Manifold.riemannianEDist 𝓘(ℝ, TangentSimplex c) p q := by
    intro r hr0 hr1
    refine TauCeti.Manifold.le_riemannianEDist_of_forall_le_pathELength fun γ hγ0 hγ1 hγ ↦ ?_
    let ψγ : ℝ → EuclideanSpace ℝ (Fin c) := simplexSphereMap c ∘ γ
    have hψγ_cd : ContDiffOn ℝ 1 ψγ (Set.Icc 0 1) := by
      rw [← contMDiffOn_iff_contDiffOn]
      exact (contMDiff_simplexSphereMap c 1).comp_contMDiffOn hγ
    let σ : ℝ → ℝ := fun s ↦ ‖derivWithin ψγ (Set.Icc 0 1) s‖
    have hσ_cont : ContinuousOn σ (Set.Icc 0 1) :=
      (hψγ_cd.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl).norm
    let f : ℝ → ℝ := fun s ↦
      2 * Real.arccos ((r / 4 : ℝ) * inner ℝ (simplexSphereMap c p) (ψγ s))
    have hf_cont : ContinuousOn f (Set.Icc 0 1) :=
      continuousOn_const.mul (Real.continuous_arccos.comp_continuousOn
        (continuousOn_const.mul (continuousOn_const.inner hψγ_cd.continuousOn)))
    have hf_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∃ d : ℝ, HasDerivAt f d s ∧ |d| ≤ σ s := by
      intro s hs
      have hN : Set.Icc (0 : ℝ) 1 ∈ 𝓝 s := Icc_mem_nhds hs.1 hs.2
      have hγ_mdiff : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentSimplex c) γ s :=
        ((hγ s (Set.Ioo_subset_Icc_self hs)).contMDiffAt hN).mdifferentiableAt one_ne_zero
      have hψγ_diff : DifferentiableAt ℝ ψγ s :=
        (hψγ_cd.contDiffAt hN).differentiableAt one_ne_zero
      have hψγ_has : HasDerivAt ψγ (deriv ψγ s) s := hψγ_diff.hasDerivAt
      have hσ_eq : σ s = ‖deriv ψγ s‖ := by simp only [σ, derivWithin_of_mem_nhds hN]
      let v : TangentSpace 𝓘(ℝ, TangentSimplex c) (γ s) :=
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentSimplex c) γ s 1
      have hderiv_eq : deriv ψγ s =
          mvfderiv 𝓘(ℝ, TangentSimplex c) (simplexSphereMap c) (γ s) v := by
        have hcomp := mvfderiv_comp s
          ((contMDiff_simplexSphereMap c 1).mdifferentiableAt one_ne_zero) hγ_mdiff
        have h1 : mvfderiv 𝓘(ℝ, ℝ) ψγ s 1 = deriv ψγ s := mvfderiv_real_one_eq_deriv hψγ_has
        rw [← h1, hcomp]; rfl
      set S : ℝ := ∑ j : Fin c, Real.sqrt (p j * γ s j)
      have hS_pos : 0 < S := sum_sqrt_mul_pos p (γ s)
      have hS_le : S ≤ 1 := sum_sqrt_mul_le_one p (γ s)
      have hrS_pos : 0 < r * S := mul_pos hr0 hS_pos
      have hrS_lt : r * S < 1 := by nlinarith
      have h1_sub_rS : 0 < 1 - (r * S) ^ 2 := by nlinarith
      have h1_sub_S : 0 ≤ 1 - S ^ 2 := by nlinarith
      have harg_eq : (r / 4 : ℝ) * inner ℝ (simplexSphereMap c p) (ψγ s) = r * S := by
        change (r / 4 : ℝ) * inner ℝ (simplexSphereMap c p) (simplexSphereMap c (γ s)) = _
        rw [inner_simplexSphereMap_eq]; ring
      have hinner_has : HasDerivAt
          (fun t : ℝ ↦ (r / 4 : ℝ) * inner ℝ (simplexSphereMap c p) (ψγ t))
          ((r / 4 : ℝ) * inner ℝ (simplexSphereMap c p) (deriv ψγ s)) s :=
        ((innerSL ℝ (simplexSphereMap c p)).hasFDerivAt.comp_hasDerivAt s hψγ_has).const_mul
          (r / 4 : ℝ)
      have harc : HasDerivAt Real.arccos (-(1 / Real.sqrt (1 - (r * S) ^ 2))) (r * S) :=
        Real.hasDerivAt_arccos (by linarith) (by linarith)
      rw [← harg_eq] at harc
      have hf_has : HasDerivAt f
          (2 * (-(1 / Real.sqrt (1 - (r * S) ^ 2)) *
            ((r / 4 : ℝ) * inner ℝ (simplexSphereMap c p) (deriv ψγ s)))) s := by
        have hc := (harc.comp s hinner_has).const_mul 2
        refine (hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
        rw [harg_eq]
      refine ⟨_, hf_has, ?_⟩
      let y := simplexSphereMap c (γ s)
      let a := simplexSphereMap c p - S • y
      have horth : inner ℝ y (deriv ψγ s) = 0 := by
        rw [hderiv_eq]; exact inner_simplexSphereMap_mvfderiv_eq_zero (γ s) v
      have ha_inner : inner ℝ a (deriv ψγ s) = inner ℝ (simplexSphereMap c p) (deriv ψγ s) := by
        simp only [a, inner_sub_left, real_inner_smul_left, horth, mul_zero, sub_zero]
      have ha_norm_sq : ‖a‖ ^ 2 = 4 * (1 - S ^ 2) := by
        simp only [a, y, norm_sub_sq_real, norm_simplexSphereMap, norm_smul,
          Real.norm_of_nonneg hS_pos.le, real_inner_smul_right, inner_simplexSphereMap_eq]
        ring
      have ha_norm : ‖a‖ = 2 * Real.sqrt (1 - S ^ 2) := by
        have h1 : (2 * Real.sqrt (1 - S ^ 2)) ^ 2 = 4 * (1 - S ^ 2) := by
          rw [mul_pow, Real.sq_sqrt h1_sub_S]; norm_num
        nlinarith [norm_nonneg a, Real.sqrt_nonneg (1 - S ^ 2)]
      have hcs : |inner ℝ (simplexSphereMap c p) (deriv ψγ s)| ≤
          2 * Real.sqrt (1 - S ^ 2) * ‖deriv ψγ s‖ := by
        rw [← ha_inner, ← ha_norm]; exact abs_real_inner_le_norm a (deriv ψγ s)
      have hden_pos : 0 < Real.sqrt (1 - (r * S) ^ 2) := Real.sqrt_pos.2 h1_sub_rS
      have hnum_le : r * Real.sqrt (1 - S ^ 2) ≤ Real.sqrt (1 - (r * S) ^ 2) := by
        have hsq : (r * Real.sqrt (1 - S ^ 2)) ^ 2 ≤ (Real.sqrt (1 - (r * S) ^ 2)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt h1_sub_S, Real.sq_sqrt h1_sub_rS.le]; nlinarith
        nlinarith [mul_nonneg hr0.le (Real.sqrt_nonneg (1 - S ^ 2)), hden_pos]
      rw [hσ_eq, abs_mul, abs_mul, abs_neg, abs_mul,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2),
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt (1 - (r * S) ^ 2)),
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ r / 4)]
      calc 2 * (1 / Real.sqrt (1 - (r * S) ^ 2) *
            ((r / 4) * |inner ℝ (simplexSphereMap c p) (deriv ψγ s)|))
          ≤ 2 * (1 / Real.sqrt (1 - (r * S) ^ 2) *
              ((r / 4) * (2 * Real.sqrt (1 - S ^ 2) * ‖deriv ψγ s‖))) := by gcongr
        _ = (r * Real.sqrt (1 - S ^ 2) / Real.sqrt (1 - (r * S) ^ 2)) * ‖deriv ψγ s‖ := by ring
        _ ≤ 1 * ‖deriv ψγ s‖ :=
            mul_le_mul_of_nonneg_right ((div_le_one hden_pos).mpr hnum_le) (norm_nonneg _)
        _ = ‖deriv ψγ s‖ := one_mul _
    choose! d hd hdb using hf_deriv
    have hbound : f 1 - f 0 ≤ ∫ s in (0 : ℝ)..1, σ s := by
      have hderiv_le : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
          HasDerivAt (fun t ↦ f t - ∫ u in (0 : ℝ)..t, σ u) (d s - σ s) s := fun s hs ↦ by
        have hN : Set.Icc (0 : ℝ) 1 ∈ 𝓝 s := Icc_mem_nhds hs.1 hs.2
        have hftc : HasDerivAt (fun t ↦ ∫ u in (0 : ℝ)..t, σ u) (σ s) s :=
          intervalIntegral.integral_hasDerivAt_right
            ((hσ_cont.mono (Icc_subset_Icc_right hs.2.le)).intervalIntegrable_of_Icc hs.1.le)
            ((hσ_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs)
            (hσ_cont.continuousAt hN)
        exact (hd s hs).sub hftc
      have hcont_sub : ContinuousOn (fun t ↦ f t - ∫ u in (0 : ℝ)..t, σ u) (Set.Icc 0 1) := by
        refine hf_cont.sub ?_
        have hprim := intervalIntegral.continuousOn_primitive_interval'
          (μ := MeasureTheory.volume) (hσ_cont.intervalIntegrable_of_Icc zero_le_one) left_mem_uIcc
        simpa only [uIcc_of_le zero_le_one] using hprim
      have hanti : AntitoneOn (fun t ↦ f t - ∫ u in (0 : ℝ)..t, σ u) (Set.Icc 0 1) :=
        antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hcont_sub
          (fun s hs ↦ (hderiv_le s
            (by simpa [interior_Icc] using hs)).differentiableAt.differentiableWithinAt)
          (fun s hs ↦ by
            have hs' : s ∈ Set.Ioo (0 : ℝ) 1 := by simpa [interior_Icc] using hs
            rw [(hderiv_le s hs').deriv]; linarith [(abs_le.mp (hdb s hs')).2])
      have hle := hanti (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
      simp only [intervalIntegral.integral_same, sub_zero] at hle; linarith
    have hlen : Manifold.pathELength 𝓘(ℝ, TangentSimplex c) γ 0 1 =
        ENNReal.ofReal (∫ s in (0 : ℝ)..1, σ s) := by
      rw [Manifold.pathELength_eq_lintegral_mfderiv_Ioo,
        intervalIntegral.integral_of_le zero_le_one]
      have hint : MeasureTheory.IntegrableOn σ (Set.Ioc 0 1) MeasureTheory.volume :=
        (hσ_cont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
      rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _),
        ← MeasureTheory.setLIntegral_congr MeasureTheory.Ioo_ae_eq_Ioc]
      refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have hN : Set.Icc (0 : ℝ) 1 ∈ 𝓝 s := Icc_mem_nhds hs.1 hs.2
      have hγ_mdiff : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentSimplex c) γ s :=
        ((hγ s (Set.Ioo_subset_Icc_self hs)).contMDiffAt hN).mdifferentiableAt one_ne_zero
      have hψγ_diff : DifferentiableAt ℝ ψγ s :=
        (hψγ_cd.contDiffAt hN).differentiableAt one_ne_zero
      have hderiv_eq : deriv ψγ s = mvfderiv 𝓘(ℝ, TangentSimplex c) (simplexSphereMap c) (γ s)
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentSimplex c) γ s 1) := by
        have hcomp := mvfderiv_comp s
          ((contMDiff_simplexSphereMap c 1).mdifferentiableAt one_ne_zero) hγ_mdiff
        have h1 : mvfderiv 𝓘(ℝ, ℝ) ψγ s 1 = deriv ψγ s :=
          mvfderiv_real_one_eq_deriv hψγ_diff.hasDerivAt
        rw [← h1, hcomp]; rfl
      rw [← ofReal_norm, norm_eq_norm_mvfderiv_simplexSphereMap, ← hderiv_eq]
      simp only [σ, derivWithin_of_mem_nhds hN]
    have hf0 : f 0 = 2 * Real.arccos r := by
      simp only [f, ψγ, Function.comp_apply, hγ0, inner_simplexSphereMap_eq]
      have h1 : ∑ j : Fin c, Real.sqrt (p j * p j) = 1 := by
        simp_rw [← sq, Real.sqrt_sq (p.nonneg _), p.sum_eq_one]
      rw [h1]; ring_nf
    have hf1 : f 1 = 2 * Real.arccos (r * ∑ j : Fin c, Real.sqrt (p j * q j)) := by
      simp only [f, ψγ, Function.comp_apply, hγ1, inner_simplexSphereMap_eq]; ring_nf
    rw [hlen, ← hf0, ← hf1]; exact ENNReal.ofReal_le_ofReal hbound
  have hdist_le : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      2 * Real.arccos (r * ∑ j : Fin c, Real.sqrt (p j * q j)) - 2 * Real.arccos r ≤ dist p q := by
    intro r hr
    have h1 := hstep r hr.1 hr.2
    rw [← IsRiemannianManifold.out (I := 𝓘(ℝ, TangentSimplex c)) p q, edist_dist] at h1
    exact (ENNReal.ofReal_le_ofReal_iff dist_nonneg).mp h1
  have htend : Filter.Tendsto
      (fun r : ℝ ↦ 2 * Real.arccos (r * ∑ j : Fin c, Real.sqrt (p j * q j)) - 2 * Real.arccos r)
      (𝓝[<] (1 : ℝ)) (𝓝 (2 * Real.arccos (∑ j : Fin c, Real.sqrt (p j * q j)))) := by
    have hcont : Continuous (fun r : ℝ ↦
        2 * Real.arccos (r * ∑ j : Fin c, Real.sqrt (p j * q j)) - 2 * Real.arccos r) :=
      (continuous_const.mul (Real.continuous_arccos.comp (continuous_id.mul continuous_const))).sub
        (continuous_const.mul Real.continuous_arccos)
    have hlim :=
      (hcont.continuousAt (x := (1 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
    simpa [one_mul, Real.arccos_one] using hlim
  have hle_dist : 2 * Real.arccos (∑ j : Fin c, Real.sqrt (p j * q j)) ≤ dist p q :=
    le_of_tendsto htend (Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) hdist_le)
  rw [← IsRiemannianManifold.out (I := 𝓘(ℝ, TangentSimplex c)) p q, edist_dist]
  exact ENNReal.ofReal_le_ofReal hle_dist

/-- Closed-form Fisher–Rao geodesic distance on `OpenSimplex c`:
`dist p q = 2 * arccos (∑ j, √(p j * q j))`. -/
theorem dist_openSimplex_eq (c : ℕ) [NeZero c] (p q : OpenSimplex c) :
    dist p q = 2 * Real.arccos (∑ j : Fin c, Real.sqrt (p.val j * q.val j)) := by
  have hed : edist p q =
      ENNReal.ofReal (2 * Real.arccos (∑ j : Fin c, Real.sqrt (p j * q j))) := by
    rw [IsRiemannianManifold.out (I := 𝓘(ℝ, TangentSimplex c)) p q]
    exact le_antisymm (riemannianEDist_openSimplex_le c p q) (le_riemannianEDist_openSimplex c p q)
  rw [dist_edist, hed, ENNReal.toReal_ofReal (mul_nonneg (by norm_num) (Real.arccos_nonneg _))]
  rfl

end GeodesicDistance

section ReplicatorOperator

/-- Replicator operator on `OpenSimplex c`:
`(replicatorOp p x).1 j = p j * (x j - ∑ k, p k * x k)`. -/
@[expose] def replicatorOp {c : ℕ} (p : OpenSimplex c) (x : EuclideanSpace ℝ (Fin c)) :
    TangentSimplex c :=
  ⟨WithLp.toLp 2 fun j ↦ p j * (x j - ∑ k : Fin c, p k * x k), by
    rw [mem_tangentSimplex_iff]
    change ∑ j : Fin c, p j * (x j - ∑ k : Fin c, p k * x k) = 0
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, OpenSimplex.sum_eq_one, one_mul,
      sub_self]⟩

@[simp] theorem replicatorOp_apply {c : ℕ} (p : OpenSimplex c) (x : EuclideanSpace ℝ (Fin c))
    (j : Fin c) :
    (replicatorOp p x).1 j = p j * (x j - ∑ k : Fin c, p k * x k) := rfl

/-- Replicator operator extended to `ClosedSimplex c`:
`(closedReplicatorOp p x).1 j = p j * (x j - ∑ k, p k * x k)`. -/
@[expose] def closedReplicatorOp {c : ℕ} (p : ClosedSimplex c) (x : EuclideanSpace ℝ (Fin c)) :
    TangentSimplex c :=
  ⟨WithLp.toLp 2 fun j ↦ p j * (x j - ∑ k : Fin c, p k * x k), by
    rw [mem_tangentSimplex_iff]
    change ∑ j : Fin c, p j * (x j - ∑ k : Fin c, p k * x k) = 0
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ClosedSimplex.sum_eq_one,
      one_mul, sub_self]⟩

@[simp] theorem closedReplicatorOp_apply {c : ℕ} (p : ClosedSimplex c)
    (x : EuclideanSpace ℝ (Fin c)) (j : Fin c) :
    (closedReplicatorOp p x).1 j = p j * (x j - ∑ k : Fin c, p k * x k) := rfl

@[simp] theorem closedReplicatorOp_ofOpen {c : ℕ} (p : OpenSimplex c)
    (x : EuclideanSpace ℝ (Fin c)) :
    closedReplicatorOp (ClosedSimplex.ofOpen p) x = replicatorOp p x := by ext j; simp

/-- Continuous linear map `x ↦ replicatorOp p x` at a fixed point `p : OpenSimplex c`. -/
@[expose] def replicatorOpCLM {c : ℕ} (p : OpenSimplex c) :
    EuclideanSpace ℝ (Fin c) →L[ℝ] TangentSimplex c where
  toFun := replicatorOp p
  map_add' w₁ w₂ := by
    ext j; simp only [replicatorOp_apply, Submodule.coe_add, PiLp.add_apply]
    have hsum : ∑ k : Fin c, p k * (w₁ k + w₂ k) =
        (∑ k : Fin c, p k * w₁ k) + ∑ k : Fin c, p k * w₂ k := by
      simp_rw [mul_add, Finset.sum_add_distrib]
    rw [hsum]; ring
  map_smul' r w := by
    ext j; simp only [replicatorOp_apply, SetLike.val_smul, PiLp.smul_apply, smul_eq_mul,
      RingHom.id_apply]
    have hsum : ∑ k : Fin c, p k * (r * w k) = r * ∑ k : Fin c, p k * w k := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum]; ring
  cont := by
    refine Continuous.subtype_mk ((toEuclideanEquiv c).symm.continuous.comp
      (continuous_pi fun j ↦ continuous_const.mul ((coordProj c j).continuous.sub ?_))) _
    fun_prop

theorem closedReplicatorOp_add_const {c : ℕ} (p : ClosedSimplex c)
    (x : EuclideanSpace ℝ (Fin c)) (α : ℝ) :
    closedReplicatorOp p (x + WithLp.toLp 2 fun _ ↦ α) = closedReplicatorOp p x := by
  ext j; simp only [closedReplicatorOp_apply, PiLp.add_apply]
  have hsum : ∑ k : Fin c, p k * (x k + α) = (∑ k : Fin c, p k * x k) + α := by
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, p.sum_eq_one, one_mul]
  rw [hsum]; ring

@[simp] theorem closedReplicatorOp_tangentSimplexProjAmbient {c : ℕ} (p : ClosedSimplex c)
    (x : EuclideanSpace ℝ (Fin c)) :
    closedReplicatorOp p (tangentSimplexProjAmbient c x) = closedReplicatorOp p x := by
  have heq : x = tangentSimplexProjAmbient c x +
      WithLp.toLp 2 (fun _ ↦ (∑ k : Fin c, x k) * (c : ℝ)⁻¹) := by ext j; simp
  conv_rhs => rw [heq]
  exact (closedReplicatorOp_add_const p (tangentSimplexProjAmbient c x) _).symm

theorem closedReplicatorOp_tangentSimplexProj {c : ℕ} [NeZero c] (p : ClosedSimplex c)
    (x : EuclideanSpace ℝ (Fin c)) :
    closedReplicatorOp p (tangentSimplexProj c x).1 = closedReplicatorOp p x :=
  closedReplicatorOp_tangentSimplexProjAmbient p x

theorem replicatorOp_add_const {c : ℕ} (p : OpenSimplex c) (x : EuclideanSpace ℝ (Fin c))
    (α : ℝ) : replicatorOp p (x + WithLp.toLp 2 fun _ ↦ α) = replicatorOp p x := by
  simpa only [closedReplicatorOp_ofOpen] using
    closedReplicatorOp_add_const (ClosedSimplex.ofOpen p) x α

theorem replicatorOp_tangentSimplexProj {c : ℕ} [NeZero c] (p : OpenSimplex c)
    (x : EuclideanSpace ℝ (Fin c)) :
    replicatorOp p (tangentSimplexProj c x).1 = replicatorOp p x := by
  simpa only [closedReplicatorOp_ofOpen] using
    closedReplicatorOp_tangentSimplexProj (ClosedSimplex.ofOpen p) x

theorem ker_replicatorOpCLM (c : ℕ) [NeZero c] (p : OpenSimplex c) :
    LinearMap.ker (replicatorOpCLM p).toLinearMap = Submodule.span ℝ {barycenterVec c} := by
  ext x; rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
  change replicatorOp p x = 0 ↔ _
  refine ⟨fun hx ↦ ⟨(c : ℝ) * ∑ k : Fin c, p k * x k, ?_⟩, fun ⟨α, hα⟩ ↦ ?_⟩
  · ext j
    have hj := congrArg (fun v : TangentSimplex c ↦ v.1 j) hx
    rw [replicatorOp_apply, Submodule.coe_zero, PiLp.zero_apply] at hj
    have hsub : x j - ∑ k : Fin c, p k * x k = 0 := (mul_eq_zero.mp hj).resolve_left (p.ne_zero j)
    simp only [PiLp.smul_apply, barycenterVec_apply, smul_eq_mul]
    have hc : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne c)
    rw [mul_assoc, mul_comm (∑ k : Fin c, p k * x k) (c : ℝ)⁻¹, ← mul_assoc,
      mul_inv_cancel₀ hc, one_mul]; linarith
  · rw [← hα]
    have hzero : α • barycenterVec c = (0 : EuclideanSpace ℝ (Fin c)) +
        WithLp.toLp 2 (fun _ ↦ α * (c : ℝ)⁻¹) := by ext j; simp
    rw [hzero, replicatorOp_add_const]; ext j; simp

theorem surjective_replicatorOp (c : ℕ) (p : OpenSimplex c) :
    Function.Surjective (replicatorOp p) := fun v ↦ by
  refine ⟨WithLp.toLp 2 fun j ↦ v.1 j / p j, ?_⟩
  ext j; simp only [replicatorOp_apply]
  have hsum : ∑ k : Fin c, p k * (v.1 k / p k) = 0 := by
    have hterm : ∀ k : Fin c, p k * (v.1 k / p k) = v.1 k := fun k ↦
      mul_div_cancel₀ (v.1 k) (p.ne_zero k)
    simp_rw [hterm, TangentSimplex.sum_coe]
  change p j * (v.1 j / p j - ∑ k : Fin c, p k * (v.1 k / p k)) = v.1 j
  rw [hsum, sub_zero, mul_div_cancel₀ _ (p.ne_zero j)]

theorem range_replicatorOpCLM (c : ℕ) (p : OpenSimplex c) :
    LinearMap.range (replicatorOpCLM p).toLinearMap = ⊤ :=
  LinearMap.range_eq_top.mpr (surjective_replicatorOp c p)

/-- Riesz duality between the Fisher–Rao metric at `p` and the Euclidean inner product via
`replicatorOp p`. -/
theorem inner_fisherRao_replicatorOp (c : ℕ) [NeZero c] (p : OpenSimplex c)
    (x : EuclideanSpace ℝ (Fin c)) (v : TangentSpace 𝓘(ℝ, TangentSimplex c) p) :
    @inner ℝ (TangentSpace 𝓘(ℝ, TangentSimplex c) p) _ (replicatorOp p x) v =
      inner ℝ x (v : TangentSimplex c).1 := by
  let u : TangentSpace 𝓘(ℝ, TangentSimplex c) p := replicatorOp p x
  change inner ℝ u v = _; rw [fisherRaoMetric_inner, PiLp.inner_apply]
  have hsum : ∑ j : Fin c, (u : TangentSimplex c).1 j * (v : TangentSimplex c).1 j / p j =
      ∑ j : Fin c, (x j - ∑ k : Fin c, p k * x k) * (v : TangentSimplex c).1 j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change (replicatorOp p x).1 j * (v : TangentSimplex c).1 j / p j = _
    rw [replicatorOp_apply]; field_simp [p.ne_zero j]
  rw [hsum]
  simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
    TangentSimplex.sum_coe (v : TangentSimplex c), mul_zero, sub_zero, RCLike.inner_apply,
    conj_trivial, mul_comm]

/-- For any function `J : EuclideanSpace ℝ (Fin c) → ℝ` with Fréchet derivative `innerSL ℝ g` at
`p.val`, its Fisher–Rao Riemannian gradient on `OpenSimplex c` at `p` equals `replicatorOp p g`. -/
theorem mgradient_eq_replicatorOp_of_hasFDerivAt (c : ℕ) [NeZero c]
    {J : EuclideanSpace ℝ (Fin c) → ℝ} {g : EuclideanSpace ℝ (Fin c)} {p : OpenSimplex c}
    (hJ : HasFDerivAt J (innerSL ℝ g) p.val) :
    TauCeti.Manifold.mgradient 𝓘(ℝ, TangentSimplex c) (fun q : OpenSimplex c ↦ J q.val) p =
      replicatorOp p g := by
  refine (TauCeti.Manifold.eq_mgradient_iff.mpr fun v ↦ ?_).symm
  have hval : MDifferentiableAt 𝓘(ℝ, TangentSimplex c) 𝓘(ℝ, EuclideanSpace ℝ (Fin c))
      OpenSimplex.val p := (OpenSimplex.contMDiff_val c 1).mdifferentiableAt one_ne_zero
  have hmf : mvfderiv 𝓘(ℝ, TangentSimplex c) (fun q : OpenSimplex c ↦ J q.val) p v =
      inner ℝ g (v : TangentSimplex c).1 := by
    change mvfderiv 𝓘(ℝ, TangentSimplex c) (J ∘ OpenSimplex.val) p v = _
    rw [TauCeti.mvfderiv_comp_apply_of_differentiableAt hJ.differentiableAt hval v,
      hJ.fderiv, mvfderiv_openSimplex_val]; rfl
  rw [hmf]; exact inner_fisherRao_replicatorOp c p g v

/-- For any function `J : EuclideanSpace ℝ (Fin c) → ℝ` differentiable at `p.val`, its Fisher–Rao
Riemannian gradient on `OpenSimplex c` at `p` equals `replicatorOp p (gradient J p.val)`. -/
theorem mgradient_eq_replicatorOp_gradient (c : ℕ) [NeZero c]
    {J : EuclideanSpace ℝ (Fin c) → ℝ} {p : OpenSimplex c}
    (hJ : DifferentiableAt ℝ J p.val) :
    TauCeti.Manifold.mgradient 𝓘(ℝ, TangentSimplex c) (fun q : OpenSimplex c ↦ J q.val) p =
      replicatorOp p (gradient J p.val) :=
  mgradient_eq_replicatorOp_of_hasFDerivAt c hJ.hasGradientAt.hasFDerivAt

/-- The Fisher–Rao Riemannian gradient of `q ↦ ⟪x, q⟫` at `p` equals `replicatorOp p x`. -/
theorem mgradient_inner_eq_replicatorOp (c : ℕ) [NeZero c] (p : OpenSimplex c)
    (x : EuclideanSpace ℝ (Fin c)) :
    TauCeti.Manifold.mgradient 𝓘(ℝ, TangentSimplex c)
        (fun q : OpenSimplex c ↦ inner ℝ x q.val) p = replicatorOp p x :=
  mgradient_eq_replicatorOp_of_hasFDerivAt c (innerSL ℝ x).hasFDerivAt

/-- Variance formula for the Fisher–Rao squared norm of `replicatorOp p x`. -/
theorem norm_fisherRao_replicatorOp_sq (c : ℕ) [NeZero c] (p : OpenSimplex c)
    (x : EuclideanSpace ℝ (Fin c)) :
    @norm (TangentSpace 𝓘(ℝ, TangentSimplex c) p) _ (replicatorOp p x) ^ 2 =
      (∑ j : Fin c, p j * x j ^ 2) - (∑ k : Fin c, p k * x k) ^ 2 := by
  let u : TangentSpace 𝓘(ℝ, TangentSimplex c) p := replicatorOp p x
  change ‖u‖ ^ 2 = _; rw [fisherRaoMetric_norm_sq]
  set μ : ℝ := ∑ k : Fin c, p k * x k
  have hterm : ∀ j : Fin c, (u : TangentSimplex c).1 j ^ 2 / p j =
      p j * x j ^ 2 - 2 * μ * (p j * x j) + μ ^ 2 * p j := fun j ↦ by
    change (replicatorOp p x).1 j ^ 2 / p j = _
    rw [replicatorOp_apply]; field_simp [p.ne_zero j]; ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, p.sum_eq_one]
  change (∑ j : Fin c, p j * x j ^ 2) - 2 * μ * μ + μ ^ 2 * 1 =
    (∑ j : Fin c, p j * x j ^ 2) - μ ^ 2; ring

theorem norm_fisherRao_replicatorOp_le (c : ℕ) [NeZero c] (p : OpenSimplex c)
    (x : EuclideanSpace ℝ (Fin c)) :
    @norm (TangentSpace 𝓘(ℝ, TangentSimplex c) p) _ (replicatorOp p x) ≤ ‖x‖ := by
  let u : TangentSpace 𝓘(ℝ, TangentSimplex c) p := replicatorOp p x
  have hsq : ‖u‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_fisherRao_replicatorOp_sq, EuclideanSpace.norm_sq_eq]
    calc (∑ j : Fin c, p j * x j ^ 2) - (∑ k : Fin c, p k * x k) ^ 2
        ≤ ∑ j : Fin c, p j * x j ^ 2 := sub_le_self _ (sq_nonneg _)
      _ ≤ ∑ j : Fin c, ‖x j‖ ^ 2 := Finset.sum_le_sum fun j _ ↦ by
          rw [Real.norm_eq_abs, sq_abs]; exact mul_le_of_le_one_left (sq_nonneg _) (p.le_one j)
  nlinarith [norm_nonneg u, norm_nonneg x]

theorem norm_closedReplicatorOp_le {c : ℕ} (p : ClosedSimplex c) (x : EuclideanSpace ℝ (Fin c)) :
    ‖(closedReplicatorOp p x : TangentSimplex c).1‖ ≤ ‖x‖ := by
  have hsq : ‖(closedReplicatorOp p x : TangentSimplex c).1‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    set μ : ℝ := ∑ k : Fin c, p k * x k
    have h1 : ∑ j : Fin c, ‖(closedReplicatorOp p x).1 j‖ ^ 2 ≤
        ∑ j : Fin c, p j * (x j - μ) ^ 2 := Finset.sum_le_sum fun j _ ↦ by
      rw [Real.norm_eq_abs, sq_abs, closedReplicatorOp_apply, mul_pow]
      have hp2 : p j ^ 2 ≤ p j := by
        calc p j ^ 2 = p j * p j := sq _
          _ ≤ 1 * p j := mul_le_mul_of_nonneg_right (p.le_one j) (p.nonneg j)
          _ = p j := one_mul _
      exact mul_le_mul_of_nonneg_right hp2 (sq_nonneg _)
    have h2 : ∑ j : Fin c, p j * (x j - μ) ^ 2 = (∑ j : Fin c, p j * x j ^ 2) - μ ^ 2 := by
      have hterm : ∀ j : Fin c, p j * (x j - μ) ^ 2 =
          p j * x j ^ 2 - 2 * μ * (p j * x j) + μ ^ 2 * p j := fun j ↦ by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        p.sum_eq_one]
      change (∑ j : Fin c, p j * x j ^ 2) - 2 * μ * μ + μ ^ 2 * 1 =
        (∑ j : Fin c, p j * x j ^ 2) - μ ^ 2; ring
    have h3 : (∑ j : Fin c, p j * x j ^ 2) - μ ^ 2 ≤ ∑ j : Fin c, ‖x j‖ ^ 2 :=
      (sub_le_self _ (sq_nonneg _)).trans (Finset.sum_le_sum fun j _ ↦ by
        rw [Real.norm_eq_abs, sq_abs]; exact mul_le_of_le_one_left (sq_nonneg _) (p.le_one j))
    exact h1.trans (h2.le.trans h3)
  nlinarith [norm_nonneg (closedReplicatorOp p x : TangentSimplex c).1, norm_nonneg x]

theorem norm_closedReplicatorOp_le_proj (c : ℕ) [NeZero c] (p : ClosedSimplex c)
    (x : EuclideanSpace ℝ (Fin c)) :
    ‖(closedReplicatorOp p x : TangentSimplex c).1‖ ≤ ‖tangentSimplexProj c x‖ := by
  rw [← closedReplicatorOp_tangentSimplexProj p x]
  exact norm_closedReplicatorOp_le p (tangentSimplexProj c x).1

theorem norm_replicatorOp_le {c : ℕ} (p : OpenSimplex c) (x : EuclideanSpace ℝ (Fin c)) :
    ‖(replicatorOp p x : TangentSimplex c).1‖ ≤ ‖x‖ := by
  simpa only [closedReplicatorOp_ofOpen] using norm_closedReplicatorOp_le (ClosedSimplex.ofOpen p) x

theorem norm_replicatorOp_le_proj (c : ℕ) [NeZero c] (p : OpenSimplex c)
    (x : EuclideanSpace ℝ (Fin c)) :
    ‖(replicatorOp p x : TangentSimplex c).1‖ ≤ ‖tangentSimplexProj c x‖ := by
  simpa only [closedReplicatorOp_ofOpen] using
    norm_closedReplicatorOp_le_proj c (ClosedSimplex.ofOpen p) x

private theorem norm_closedSimplex_le_one {c : ℕ} (p : ClosedSimplex c) : ‖p.val‖ ≤ 1 := by
  have hsq : ‖p.val‖ ^ 2 ≤ 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, one_pow]
    calc ∑ j : Fin c, ‖p.val j‖ ^ 2
        ≤ ∑ j : Fin c, p j := Finset.sum_le_sum fun j _ ↦ by
          rw [ClosedSimplex.coe_val, Real.norm_of_nonneg (p.nonneg j), sq]
          exact mul_le_of_le_one_left (p.nonneg j) (p.le_one j)
      _ = 1 := p.sum_eq_one
  nlinarith [norm_nonneg p.val]

theorem norm_closedReplicatorOp_sub_le {c : ℕ} (p q : ClosedSimplex c)
    (x : EuclideanSpace ℝ (Fin c)) :
    ‖(closedReplicatorOp p x - closedReplicatorOp q x : TangentSimplex c).1‖ ≤
      3 * ‖x‖ * ‖p.val - q.val‖ := by
  let a : EuclideanSpace ℝ (Fin c) := WithLp.toLp 2 fun j ↦ (p j - q j) * x j
  let b : EuclideanSpace ℝ (Fin c) := (inner ℝ x p.val) • (p.val - q.val)
  let d : EuclideanSpace ℝ (Fin c) := (inner ℝ x (p.val - q.val)) • q.val
  have hdecomp : (closedReplicatorOp p x - closedReplicatorOp q x : TangentSimplex c).1 =
      a - b - d := by
    ext j
    have hpx : inner ℝ x p.val = ∑ k : Fin c, p k * x k := by
      rw [PiLp.inner_apply]; simp [RCLike.inner_apply, conj_trivial]
    have hqx : inner ℝ x (p.val - q.val) =
        (∑ k : Fin c, p k * x k) - ∑ k : Fin c, q k * x k := by
      rw [inner_sub_right, hpx, PiLp.inner_apply]; simp [RCLike.inner_apply, conj_trivial]
    simp only [Submodule.coe_sub, PiLp.sub_apply, closedReplicatorOp_apply, a, b, d,
      PiLp.smul_apply, smul_eq_mul, hpx, hqx, ClosedSimplex.coe_val]
    ring
  have ha : ‖a‖ ≤ ‖x‖ * ‖p.val - q.val‖ := by
    have hsq : ‖a‖ ^ 2 ≤ (‖x‖ * ‖p.val - q.val‖) ^ 2 := by
      rw [mul_pow, EuclideanSpace.norm_sq_eq a, EuclideanSpace.norm_sq_eq (p.val - q.val),
        Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hxj : ‖x j‖ ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖x k‖) (Finset.mem_univ j)
      change ‖(p j - q j) * x j‖ ^ 2 ≤ ‖x‖ ^ 2 * ‖p j - q j‖ ^ 2
      rw [norm_mul, mul_pow, mul_comm (‖p j - q j‖ ^ 2)]
      exact mul_le_mul_of_nonneg_right hxj (sq_nonneg _)
    nlinarith [norm_nonneg a, mul_nonneg (norm_nonneg x) (norm_nonneg (p.val - q.val))]
  have hb : ‖b‖ ≤ ‖x‖ * ‖p.val - q.val‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |inner ℝ x p.val| * ‖p.val - q.val‖
        ≤ (‖x‖ * ‖p.val‖) * ‖p.val - q.val‖ :=
          mul_le_mul_of_nonneg_right (abs_real_inner_le_norm x p.val) (norm_nonneg _)
      _ ≤ (‖x‖ * 1) * ‖p.val - q.val‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (norm_closedSimplex_le_one p) (norm_nonneg x))
            (norm_nonneg _)
      _ = ‖x‖ * ‖p.val - q.val‖ := by rw [mul_one]
  have hd : ‖d‖ ≤ ‖x‖ * ‖p.val - q.val‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |inner ℝ x (p.val - q.val)| * ‖q.val‖
        ≤ (‖x‖ * ‖p.val - q.val‖) * ‖q.val‖ :=
          mul_le_mul_of_nonneg_right (abs_real_inner_le_norm x (p.val - q.val)) (norm_nonneg _)
      _ ≤ (‖x‖ * ‖p.val - q.val‖) * 1 :=
          mul_le_mul_of_nonneg_left (norm_closedSimplex_le_one q)
            (mul_nonneg (norm_nonneg x) (norm_nonneg _))
      _ = ‖x‖ * ‖p.val - q.val‖ := mul_one _
  rw [hdecomp]
  calc ‖a - b - d‖ ≤ ‖a - b‖ + ‖d‖ := norm_sub_le _ _
    _ ≤ (‖a‖ + ‖b‖) + ‖d‖ := add_le_add_left (norm_sub_le _ _) _
    _ ≤ 3 * ‖x‖ * ‖p.val - q.val‖ := by linarith

private theorem hasFDerivAt_coe_simplexExp {c : ℕ} (p : OpenSimplex c)
    (v : EuclideanSpace ℝ (Fin c)) :
    HasFDerivAt (fun u : EuclideanSpace ℝ (Fin c) ↦ (simplexExp p u).val)
      ((TangentSimplex c).subtypeL.comp (replicatorOpCLM (simplexExp p v))) v := by
  have hnum : ∀ j : Fin c, HasFDerivAt (fun u : EuclideanSpace ℝ (Fin c) ↦ p j * Real.exp (u j))
      ((p j * Real.exp (v j)) • coordProj c j) v := fun j ↦ by
    have h1 := ((Real.hasDerivAt_exp (v j)).comp_hasFDerivAt v
      (coordProj c j).hasFDerivAt).const_mul (p j)
    simpa [smul_smul] using h1
  have hden : HasFDerivAt
      (fun u : EuclideanSpace ℝ (Fin c) ↦ ∑ k : Fin c, p k * Real.exp (u k))
      (∑ k : Fin c, (p k * Real.exp (v k)) • coordProj c k) v :=
    HasFDerivAt.fun_sum fun k _ ↦ hnum k
  set S : ℝ := ∑ k : Fin c, p k * Real.exp (v k)
  have hS : S ≠ 0 := (sum_mul_exp_pos p v).ne'
  have hinv : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin c) ↦ (∑ k : Fin c, p k * Real.exp (u k))⁻¹)
      (-(S ^ 2)⁻¹ • ∑ k : Fin c, (p k * Real.exp (v k)) • coordProj c k) v :=
    (hasDerivAt_inv hS).comp_hasFDerivAt v hden
  have hdiv : ∀ j : Fin c, HasFDerivAt
      (fun u : EuclideanSpace ℝ (Fin c) ↦
        p j * Real.exp (u j) / ∑ k : Fin c, p k * Real.exp (u k))
      ((p j * Real.exp (v j)) •
          (-(S ^ 2)⁻¹ • ∑ k : Fin c, (p k * Real.exp (v k)) • coordProj c k) +
        S⁻¹ • ((p j * Real.exp (v j)) • coordProj c j)) v := fun j ↦
    ((hnum j).mul hinv).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun u ↦ (div_eq_mul_inv _ _).symm)
  refine ((toEuclideanEquiv c).symm.hasFDerivAt.comp v (hasFDerivAt_pi.mpr hdiv)).congr_fderiv ?_
  ext w j
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearEquiv.coe_coe,
    toEuclideanEquiv_symm_apply, ContinuousLinearMap.pi_apply, add_apply, smul_apply,
    sum_apply, coordProj_apply, Submodule.coe_subtypeL, Submodule.coe_subtype, smul_eq_mul]
  change p j * Real.exp (v j) *
      ((-(S ^ 2)⁻¹) * ∑ k : Fin c, p k * Real.exp (v k) * w k) +
      S⁻¹ * (p j * Real.exp (v j) * w j) =
    (replicatorOp (simplexExp p v) w).1 j
  rw [replicatorOp_apply]; simp only [simplexExp_apply]
  have hsum_w : (∑ k : Fin c, p k * Real.exp (v k) / S * w k) =
      (∑ k : Fin c, p k * Real.exp (v k) * w k) / S := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  change p j * Real.exp (v j) *
      ((-(S ^ 2)⁻¹) * ∑ k : Fin c, p k * Real.exp (v k) * w k) +
      S⁻¹ * (p j * Real.exp (v j) * w j) =
    p j * Real.exp (v j) / S * (w j - ∑ k : Fin c, p k * Real.exp (v k) / S * w k)
  rw [hsum_w]; field_simp; ring

theorem fderiv_coe_simplexExp {c : ℕ} (p : OpenSimplex c) (v w : EuclideanSpace ℝ (Fin c)) :
    fderiv ℝ (fun u : EuclideanSpace ℝ (Fin c) ↦ (simplexExp p u).val) v w =
      (replicatorOp (simplexExp p v) w).1 := by
  rw [(hasFDerivAt_coe_simplexExp p v).fderiv]; rfl

theorem lipschitzWith_coe_simplexExp {c : ℕ} (p : OpenSimplex c) :
    LipschitzWith 1 (fun v : EuclideanSpace ℝ (Fin c) ↦ (simplexExp p v).val) := by
  refine lipschitzWith_of_nnNorm_fderiv_le
    (fun v ↦ (hasFDerivAt_coe_simplexExp p v).differentiableAt) fun v ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one,
    ContinuousLinearMap.opNorm_le_iff zero_le_one]
  intro w; rw [one_mul, fderiv_coe_simplexExp]; exact norm_replicatorOp_le (simplexExp p v) w

/-- Differential of `simplexExp p` on the ambient space `EuclideanSpace ℝ (Fin c)` equals the
replicator operator at `simplexExp p z`. -/
theorem mfderiv_simplexExp_apply {c : ℕ} [NeZero c] (p : OpenSimplex c)
    (z w : EuclideanSpace ℝ (Fin c)) :
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin c)) 𝓘(ℝ, TangentSimplex c)
      (simplexExp p) z ((NormedSpace.fromTangentSpace z).symm w) =
      replicatorOp (simplexExp p z) w := by
  have hval : MDifferentiableAt 𝓘(ℝ, TangentSimplex c) 𝓘(ℝ, EuclideanSpace ℝ (Fin c))
      OpenSimplex.val (simplexExp p z) :=
    (OpenSimplex.contMDiff_val c 1).mdifferentiableAt one_ne_zero
  have hexp : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin c)) 𝓘(ℝ, TangentSimplex c)
      (simplexExp p) z :=
    mdifferentiableAt_openSimplex_iff.mpr
      (hasFDerivAt_coe_simplexExp p z).differentiableAt.mdifferentiableAt
  let v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin c)) z :=
    (NormedSpace.fromTangentSpace z).symm w
  have hcomp : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin c)) 𝓘(ℝ, EuclideanSpace ℝ (Fin c))
      (OpenSimplex.val ∘ simplexExp p) z v =
      (TangentSimplex c).subtypeL
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin c)) 𝓘(ℝ, TangentSimplex c)
          (simplexExp p) z v) := by
    rw [mfderiv_comp z hval hexp, ContinuousLinearMap.comp_apply, mfderiv_openSimplex_val]; rfl
  have hfderiv : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin c)) 𝓘(ℝ, EuclideanSpace ℝ (Fin c))
      (OpenSimplex.val ∘ simplexExp p) z v =
      (NormedSpace.fromTangentSpace ((OpenSimplex.val ∘ simplexExp p) z)).symm
        (fderiv ℝ (fun u ↦ (simplexExp p u).val) z w) := by
    rw [mfderiv_eq_fderiv]; simp [v]; rfl
  refine Subtype.ext ?_
  have heq := hcomp.symm.trans hfderiv
  rw [fderiv_coe_simplexExp] at heq; exact heq

/-- Differential of the exponential lifting map `v ↦ simplexExp p v.1` on `TangentSimplex c`
equals the replicator operator `replicatorOp (simplexExp p v.1) w.1`. -/
theorem mfderiv_simplexExp_tangent_apply {c : ℕ} [NeZero c] (p : OpenSimplex c)
    (v w : TangentSimplex c) :
    mfderiv 𝓘(ℝ, TangentSimplex c) 𝓘(ℝ, TangentSimplex c)
      (fun u : TangentSimplex c ↦ simplexExp p u.1) v
      ((NormedSpace.fromTangentSpace v).symm w) =
      replicatorOp (simplexExp p v.1) w.1 := by
  have hexp : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin c)) 𝓘(ℝ, TangentSimplex c)
      (simplexExp p) v.1 :=
    mdifferentiableAt_openSimplex_iff.mpr
      (hasFDerivAt_coe_simplexExp p v.1).differentiableAt.mdifferentiableAt
  have hsub : MDifferentiableAt 𝓘(ℝ, TangentSimplex c) 𝓘(ℝ, EuclideanSpace ℝ (Fin c))
      (TangentSimplex c).subtypeL v :=
    (TangentSimplex c).subtypeL.contDiff.contMDiff.mdifferentiable one_ne_zero v
  have hcomp := mfderiv_comp v hexp hsub
  have happ := congrArg (fun L ↦ L ((NormedSpace.fromTangentSpace v).symm w)) hcomp
  rw [ContinuousLinearMap.comp_apply, mfderiv_eq_fderiv] at happ
  have hfsub : fderiv ℝ (Subtype.val : TangentSimplex c → EuclideanSpace ℝ (Fin c)) v =
      (TangentSimplex c).subtypeL := (TangentSimplex c).subtypeL.fderiv
  rw [hfsub] at happ
  exact happ.trans (mfderiv_simplexExp_apply p v.1 w.1)

theorem lipschitzWith_simplexExp (c : ℕ) [NeZero c] (p : OpenSimplex c) :
    LipschitzWith 1 (simplexExp p) := by
  have hcmd : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin c)) 𝓘(ℝ, TangentSimplex c) 1 (simplexExp p) :=
    ((contMDiff_simplexExp p 1).comp (tangentSimplexProj c).contDiff.contMDiff).congr
      fun z ↦ (simplexExp_tangentSimplexProj p z).symm
  intro a b; rw [ENNReal.coe_one]
  calc edist (simplexExp p a) (simplexExp p b)
      ≤ ENNReal.ofReal ‖b - a‖ :=
        TauCeti.IsRiemannianManifold.edist_le_of_norm_mfderiv_le
          (I := 𝓘(ℝ, TangentSimplex c)) (f := simplexExp p) (a := a) (b := b) (C := ‖b - a‖)
          (fun z _ ↦ hcmd z)
          fun z _ ↦ by
            change ‖mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin c)) 𝓘(ℝ, TangentSimplex c)
              (simplexExp p) z ((NormedSpace.fromTangentSpace z).symm (b - a))‖ ≤ ‖b - a‖
            rw [mfderiv_simplexExp_apply]
            exact norm_fisherRao_replicatorOp_le c (simplexExp p z) (b - a)
    _ = 1 * edist a b := by rw [one_mul, edist_dist, dist_eq_norm, norm_sub_rev]

theorem contDiff_replicatorOp {c : ℕ} (p : OpenSimplex c) (r : ℕ∞ω) :
    ContDiff ℝ r (replicatorOp p) := (replicatorOpCLM p).contDiff

theorem contDiff_replicatorOp_ambient (c : ℕ) (r : ℕ∞ω) :
    ContDiff ℝ r (fun q : EuclideanSpace ℝ (Fin c) × EuclideanSpace ℝ (Fin c) ↦
      (WithLp.toLp 2 fun j ↦ q.1 j * (q.2 j - ∑ k : Fin c, q.1 k * q.2 k) :
        EuclideanSpace ℝ (Fin c))) := by
  refine (toEuclideanEquiv c).symm.contDiff.comp (contDiff_pi.mpr fun j ↦ ?_)
  have h1 : ContDiff ℝ r (fun q : EuclideanSpace ℝ (Fin c) × EuclideanSpace ℝ (Fin c) ↦ q.1 j) :=
    (coordProj c j).contDiff.comp contDiff_fst
  have h2 : ContDiff ℝ r (fun q : EuclideanSpace ℝ (Fin c) × EuclideanSpace ℝ (Fin c) ↦ q.2 j) :=
    (coordProj c j).contDiff.comp contDiff_snd
  have hsum : ContDiff ℝ r
      (fun q : EuclideanSpace ℝ (Fin c) × EuclideanSpace ℝ (Fin c) ↦
        ∑ k : Fin c, q.1 k * q.2 k) :=
    ContDiff.sum fun k _ ↦
      ((coordProj c k).contDiff.comp contDiff_fst).mul ((coordProj c k).contDiff.comp contDiff_snd)
  exact h1.mul (h2.sub hsum)

theorem contMDiff_replicatorOp (c : ℕ) [NeZero c] (r : ℕ∞ω) :
    ContMDiff (𝓘(ℝ, TangentSimplex c).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin c)))
      𝓘(ℝ, TangentSimplex c) r
      (fun q : OpenSimplex c × EuclideanSpace ℝ (Fin c) ↦ replicatorOp q.1 q.2) := by
  let M := OpenSimplex c × EuclideanSpace ℝ (Fin c)
  let IM := 𝓘(ℝ, TangentSimplex c).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin c))
  have h1 : ∀ j : Fin c, ContMDiff IM 𝓘(ℝ) r (fun q : M ↦ q.1 j) := fun j ↦
    (coordProj c j).contDiff.contMDiff.comp ((OpenSimplex.contMDiff_val c r).comp contMDiff_fst)
  have h2 : ∀ j : Fin c, ContMDiff IM 𝓘(ℝ) r (fun q : M ↦ q.2 j) := fun j ↦
    (coordProj c j).contDiff.contMDiff.comp contMDiff_snd
  have hsum : ContMDiff IM 𝓘(ℝ) r (fun q : M ↦ ∑ k : Fin c, q.1 k * q.2 k) :=
    ContMDiff.sum fun k _ ↦ (h1 k).mul (h2 k)
  have hpi : ContMDiff IM 𝓘(ℝ, Fin c → ℝ) r
      (fun q : M ↦ fun j : Fin c ↦ q.1 j * (q.2 j - ∑ k : Fin c, q.1 k * q.2 k)) := by
    rw [contMDiff_pi_module_iff]; intro j; exact (h1 j).mul ((h2 j).sub hsum)
  exact ((tangentSimplexProj c).contDiff.contMDiff.comp
    ((toEuclideanEquiv c).symm.contDiff.contMDiff.comp hpi)).congr
    fun q ↦ (tangentSimplexProj_coe_tangent c (replicatorOp q.1 q.2)).symm

end ReplicatorOperator

section Examples

example :
    let p : OpenSimplex 2 :=
      { val := WithLp.toLp 2 ![(1 / 3 : ℝ), 2 / 3]
        sum_eq_one' := by
          change ∑ j : Fin 2, ![(1 / 3 : ℝ), 2 / 3] j = 1; rw [Fin.sum_univ_two]; norm_num
        pos' := fun j ↦ by fin_cases j <;> norm_num }
    let v : TangentSpace 𝓘(ℝ, TangentSimplex 2) p :=
      ⟨WithLp.toLp 2 ![(1 : ℝ), -1], by
        rw [mem_tangentSimplex_iff]; change ∑ j : Fin 2, ![(1 : ℝ), -1] j = 0
        rw [Fin.sum_univ_two]; norm_num⟩
    ‖v‖ ^ 2 = (9 / 2 : ℝ) := by
  intro p v; rw [fisherRaoMetric_norm_sq, Fin.sum_univ_two]
  change (1 : ℝ) ^ 2 / (1 / 3) + (-1) ^ 2 / (2 / 3) = 9 / 2; norm_num

example :
    let p : OpenSimplex 3 :=
      { val := WithLp.toLp 2 ![(1 / 2 : ℝ), 1 / 3, 1 / 6]
        sum_eq_one' := by
          change ∑ j : Fin 3, ![(1 / 2 : ℝ), 1 / 3, 1 / 6] j = 1
          rw [Fin.sum_univ_three]; norm_num
        pos' := fun j ↦ by fin_cases j <;> norm_num }
    let u : TangentSpace 𝓘(ℝ, TangentSimplex 3) p :=
      ⟨WithLp.toLp 2 ![(1 : ℝ), -1, 0], by
        rw [mem_tangentSimplex_iff]; change ∑ j : Fin 3, ![(1 : ℝ), -1, 0] j = 0
        rw [Fin.sum_univ_three]; norm_num⟩
    let v : TangentSpace 𝓘(ℝ, TangentSimplex 3) p :=
      ⟨WithLp.toLp 2 ![(0 : ℝ), 1, -1], by
        rw [mem_tangentSimplex_iff]; change ∑ j : Fin 3, ![(0 : ℝ), 1, -1] j = 0
        rw [Fin.sum_univ_three]; norm_num⟩
    inner ℝ u v = (-3 : ℝ) := by
  intro p u v; rw [fisherRaoMetric_inner, Fin.sum_univ_three]
  change (1 : ℝ) * 0 / (1 / 2) + (-1) * 1 / (1 / 3) + 0 * (-1) / (1 / 6) = -3; norm_num

end Examples

end PaperLib.InformationGeometry
