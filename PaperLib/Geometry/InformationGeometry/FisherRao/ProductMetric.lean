module

public import PaperLib.Geometry.InformationGeometry.FisherRao.Product
public import PaperLib.Geometry.InformationGeometry.FisherRao.SimplexMetric

import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Product Fisher–Rao Metric, Sphere Isometry, Geodesic Distance, and Replicator Operator

Riemannian geometry and replicator operator on the $n$-fold product probability simplex
`ProductSimplex n c` in `PaperLib.InformationGeometry`.

## Main definitions

- `productSphereMap`, `PositiveProductSphere`, `productSphereDiffeomorph`:
  the square-root sphere embedding onto $(S^{c-1}_{>0}(2))^n$ and its $C^\infty$ diffeomorphism.
- `productFisherRaoMetric`, `instMetricSpaceProductSimplex`, `positiveProductSphereMetric`:
  analytic product Fisher–Rao Riemannian metric and induced metric space on `ProductSimplex n c`.
- `productReplicatorOp`, `closedProductReplicatorOp`, `productReplicatorOpCLM`:
  the row-wise replicator operator on the open and closed product simplices.

## Main results

- `inner_positiveProductSphere_mfderiv_productSphereDiffeomorph`: $\Psi_{n,c}$ is a Riemannian
  isometry onto $(S^{c-1}_{>0}(2))^n$.
- `dist_productSimplex_eq_sqrt_sum_dist_sq`, `dist_productSimplex_eq`:
  $\ell^2$-product geodesic distance formula on `ProductSimplex n c`.
- `mgradient_eq_productReplicatorOp_of_hasFDerivAt`, `mgradient_eq_productReplicatorOp_gradient`,
  `mgradient_inner_eq_productReplicatorOp`, `ker_productReplicatorOpCLM`,
  `surjective_productReplicatorOp`, `norm_closedProductReplicatorOp_le_proj`,
  `norm_closedProductReplicatorOp_sub_le`, `mfderiv_productExp_apply`,
  `mfderiv_productExp_tangent_apply`, `lipschitzWith_productExp`.

## References

- S. Amari and H. Nagaoka, *Methods of Information Geometry*, AMS, 2007 (`10.1090/mmono/191`).
- S. Amari, *Information Geometry and Its Applications*, Springer, 2016
  (`10.1007/978-4-431-55978-8`).
- N. Ay, J. Jost, H. V. Lê, and L. J. Schwachhöfer, *Information Geometry*, Springer, 2017
  (`10.1007/978-3-319-56478-4`).
-/

public section

open Bundle ChartedSpace Filter IsManifold Manifold Metric Set Topology
open scoped ContDiff ENNReal Manifold NNReal Topology

noncomputable section

namespace PaperLib.InformationGeometry

section ProductFisherRaoMetric

instance (n c : ℕ) [NeZero c] (W : ProductSimplex n c) :
    CoeFun (TangentSpace 𝓘(ℝ, TangentProductSimplex n c) W) (fun _ ↦ Fin n → TangentSimplex c) :=
  ⟨fun U ↦ tangentSpaceCastModel 𝓘(ℝ, TangentProductSimplex n c) W U⟩

/-- Square-root sphere-product immersion
`ProductSimplex n c → EuclideanSpace ℝ (Fin n × Fin c)`, mapping `(i, j) ↦ 2 √(W i j)`. -/
@[expose] def productSphereMap (n c : ℕ) (W : ProductSimplex n c) :
    EuclideanSpace ℝ (Fin n × Fin c) := WithLp.toLp 2 fun ij ↦ 2 * Real.sqrt (W ij.1 ij.2)

@[simp] theorem productSphereMap_apply (n c : ℕ) (W : ProductSimplex n c)
    (i : Fin n) (j : Fin c) : productSphereMap n c W (i, j) = 2 * Real.sqrt (W i j) := rfl

theorem norm_productSphereMap (n c : ℕ) (W : ProductSimplex n c) :
    ‖productSphereMap n c W‖ = 2 * Real.sqrt n := by
  have hsq : ‖productSphereMap n c W‖ ^ 2 = (2 * Real.sqrt n) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    have hrow : ∀ i : Fin n, ∑ j : Fin c, ‖productSphereMap n c W (i, j)‖ ^ 2 = 4 := fun i ↦ by
      have hterm : ∀ j : Fin c, ‖productSphereMap n c W (i, j)‖ ^ 2 = 4 * W i j := fun j ↦ by
        rw [productSphereMap_apply, Real.norm_of_nonneg (by positivity), mul_pow,
          Real.sq_sqrt (W.nonneg i j)]; norm_num
      simp_rw [hterm, ← Finset.mul_sum, W.sum_row]; norm_num
    simp_rw [hrow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_pow,
      Real.sq_sqrt (Nat.cast_nonneg n)]; ring
  nlinarith [norm_nonneg (productSphereMap n c W), Real.sqrt_nonneg n]

private theorem hasFDerivAt_ambientProductSphereMap {n c : ℕ} (W : ProductSimplex n c) :
    HasFDerivAt
      (fun X : EuclideanSpace ℝ (Fin n × Fin c) ↦ WithLp.toLp 2 fun ij ↦ 2 * Real.sqrt (X ij))
      ((toProdEuclideanEquiv n c).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun ij : Fin n × Fin c ↦
          (1 / Real.sqrt (W ij.1 ij.2)) • coordProjProd n c ij))
      W.val := by
  refine (toProdEuclideanEquiv n c).symm.hasFDerivAt.comp W.val (hasFDerivAt_pi.mpr fun ij ↦ ?_)
  have hsqrt : Real.sqrt (W ij.1 ij.2) ≠ 0 := (Real.sqrt_pos.2 (W.pos ij.1 ij.2)).ne'
  have hcoord : HasDerivAt (fun t : ℝ ↦ 2 * Real.sqrt t)
      (1 / Real.sqrt (W ij.1 ij.2)) (W ij.1 ij.2) := by
    convert (Real.hasDerivAt_sqrt (W.ne_zero ij.1 ij.2)).const_mul 2 using 1; field_simp
  refine (hcoord.hasFDerivAt.comp W.val (coordProjProd n c ij).hasFDerivAt).congr_fderiv ?_
  ext X; simp [smul_eq_mul]; ring

theorem contMDiff_productSphereMap (n c : ℕ) [NeZero c] (r : ℕ∞ω) :
    ContMDiff 𝓘(ℝ, TangentProductSimplex n c) 𝓘(ℝ, EuclideanSpace ℝ (Fin n × Fin c)) r
      (productSphereMap n c) := by
  refine (toProdEuclideanEquiv n c).symm.contDiff.contMDiff.comp ?_
  rw [contMDiff_pi_module_iff]; rintro ⟨i, j⟩
  exact (coordProj c j).contDiff.contMDiff.comp
    ((contMDiff_simplexSphereMap c r).comp (contMDiff_productSimplex_eval n c r i))

theorem mvfderiv_productSphereMap_apply (n c : ℕ) [NeZero c]
    (W : ProductSimplex n c) (V : TangentSpace 𝓘(ℝ, TangentProductSimplex n c) W)
    (i : Fin n) (j : Fin c) :
    mvfderiv 𝓘(ℝ, TangentProductSimplex n c) (productSphereMap n c) W V (i, j) =
      (V i).1 j / Real.sqrt (W i j) := by
  have hf := hasFDerivAt_ambientProductSphereMap W; rw [show productSphereMap n c =
      (fun X : EuclideanSpace ℝ (Fin n × Fin c) ↦
        WithLp.toLp 2 fun ij ↦ 2 * Real.sqrt (X ij)) ∘ ProductSimplex.val from rfl,
    TauCeti.mvfderiv_comp_apply_of_differentiableAt hf.differentiableAt
      ((ProductSimplex.contMDiff_val n c 1).mdifferentiableAt one_ne_zero (x := W)) V,
    hf.fderiv, mvfderiv_productSimplex_val]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearEquiv.coe_coe,
    toProdEuclideanEquiv_symm_apply, ContinuousLinearMap.pi_apply, smul_apply,
    coordProjProd_apply, smul_eq_mul, one_div]
  rw [div_eq_inv_mul]; rfl

theorem injective_mvfderiv_productSphereMap (n c : ℕ) [NeZero c] (W : ProductSimplex n c) :
    Function.Injective (mvfderiv 𝓘(ℝ, TangentProductSimplex n c) (productSphereMap n c) W) := by
  intro U V hUV; refine TangentProductSimplex.ext fun i j ↦ ?_
  have hij := congrArg (fun X : EuclideanSpace ℝ (Fin n × Fin c) ↦ X (i, j)) hUV
  rwa [mvfderiv_productSphereMap_apply, mvfderiv_productSphereMap_apply,
    div_left_inj₀ (Real.sqrt_pos.2 (W.pos i j)).ne'] at hij

/-- Analytic product Fisher–Rao Riemannian metric on `ProductSimplex n c`, induced by
`productSphereMap n c`. -/
@[expose] def productFisherRaoMetric (n c : ℕ) [NeZero c] :
    ContMDiffRiemannianMetric 𝓘(ℝ, TangentProductSimplex n c) ω (TangentProductSimplex n c)
      (fun W : ProductSimplex n c ↦ TangentSpace 𝓘(ℝ, TangentProductSimplex n c) W) :=
  TauCeti.inducedRiemannianMetric (n := ω) (productSphereMap n c)
    (contMDiff_productSphereMap n c (ω + 1)) (injective_mvfderiv_productSphereMap n c)

instance (n c : ℕ) [NeZero c] : RiemannianBundle
    (fun W : ProductSimplex n c ↦ TangentSpace 𝓘(ℝ, TangentProductSimplex n c) W) :=
  ⟨(productFisherRaoMetric n c).toRiemannianMetric⟩

instance (n c : ℕ) [NeZero c] :
    IsContMDiffRiemannianBundle 𝓘(ℝ, TangentProductSimplex n c) ω (TangentProductSimplex n c)
      (fun W : ProductSimplex n c ↦ TangentSpace 𝓘(ℝ, TangentProductSimplex n c) W) :=
  Bundle.instIsContMDiffRiemannianBundle (productFisherRaoMetric n c)

instance (n c : ℕ) [NeZero c] : IsContinuousRiemannianBundle (TangentProductSimplex n c)
    (fun W : ProductSimplex n c ↦ TangentSpace 𝓘(ℝ, TangentProductSimplex n c) W) :=
  Bundle.instIsContinuousRiemannianBundle (productFisherRaoMetric n c).toContinuousRiemannianMetric

instance instMetricSpaceProductSimplex (n c : ℕ) [NeZero c] : MetricSpace (ProductSimplex n c) :=
  TauCeti.MetricSpace.ofRiemannianMetric 𝓘(ℝ, TangentProductSimplex n c) (ProductSimplex n c)

instance (n c : ℕ) [NeZero c] :
    IsRiemannianManifold 𝓘(ℝ, TangentProductSimplex n c) (ProductSimplex n c) := inferInstance

/-- Coordinate formula for the product Fisher–Rao inner product on `ProductSimplex n c`. -/
theorem productFisherRaoMetric_inner (n c : ℕ) [NeZero c] (W : ProductSimplex n c)
    (U V : TangentSpace 𝓘(ℝ, TangentProductSimplex n c) W) :
    inner ℝ U V = ∑ i : Fin n, ∑ j : Fin c, (U i).1 j * (V i).1 j / W i j := by
  change (productFisherRaoMetric n c).inner W U V = _
  rw [productFisherRaoMetric, TauCeti.inducedRiemannianMetric_inner, PiLp.inner_apply,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mvfderiv_productSphereMap_apply, mvfderiv_productSphereMap_apply, RCLike.inner_apply,
    conj_trivial]
  have hsq : Real.sqrt (W i j) * Real.sqrt (W i j) = W i j := Real.mul_self_sqrt (W.nonneg i j)
  calc (V i).1 j / Real.sqrt (W i j) * ((U i).1 j / Real.sqrt (W i j))
      = (U i).1 j * (V i).1 j / (Real.sqrt (W i j) * Real.sqrt (W i j)) := by ring
    _ = (U i).1 j * (V i).1 j / W i j := by rw [hsq]

/-- Row-wise decomposition of the product Fisher–Rao inner product on `ProductSimplex n c`. -/
theorem productFisherRaoMetric_inner_eq_sum (n c : ℕ) [NeZero c] (W : ProductSimplex n c)
    (U V : TangentSpace 𝓘(ℝ, TangentProductSimplex n c) W) : inner ℝ U V =
      ∑ i : Fin n, @inner ℝ (TangentSpace 𝓘(ℝ, TangentSimplex c) (W i)) _ (U i) (V i) := by
  rw [productFisherRaoMetric_inner]
  exact Finset.sum_congr rfl fun i _ ↦ (fisherRaoMetric_inner c (W i) _ _).symm

theorem productFisherRaoMetric_norm_sq (n c : ℕ) [NeZero c] (W : ProductSimplex n c)
    (U : TangentSpace 𝓘(ℝ, TangentProductSimplex n c) W) :
    ‖U‖ ^ 2 = ∑ i : Fin n, ∑ j : Fin c, (U i).1 j ^ 2 / W i j := by
  rw [← real_inner_self_eq_norm_sq, productFisherRaoMetric_inner]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

theorem productFisherRaoMetric_norm_sq_eq_sum (n c : ℕ) [NeZero c] (W : ProductSimplex n c)
    (U : TangentSpace 𝓘(ℝ, TangentProductSimplex n c) W) : ‖U‖ ^ 2 =
      ∑ i : Fin n, @norm (TangentSpace 𝓘(ℝ, TangentSimplex c) (W i)) _ (U i) ^ 2 := by
  rw [productFisherRaoMetric_norm_sq]
  exact Finset.sum_congr rfl fun i _ ↦ (fisherRaoMetric_norm_sq c (W i) _).symm

private theorem norm_eq_norm_mvfderiv_productSphereMap (n c : ℕ) [NeZero c]
    (W : ProductSimplex n c) (U : TangentSpace 𝓘(ℝ, TangentProductSimplex n c) W) :
    ‖U‖ = ‖mvfderiv 𝓘(ℝ, TangentProductSimplex n c) (productSphereMap n c) W U‖ := by
  have hsq : ‖U‖ ^ 2 =
      ‖mvfderiv 𝓘(ℝ, TangentProductSimplex n c) (productSphereMap n c) W U‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    exact TauCeti.inducedRiemannianMetric_inner (productSphereMap n c)
      (contMDiff_productSphereMap n c (ω + 1)) (injective_mvfderiv_productSphereMap n c) W U U
  nlinarith [norm_nonneg U,
    norm_nonneg (mvfderiv 𝓘(ℝ, TangentProductSimplex n c) (productSphereMap n c) W U)]

end ProductFisherRaoMetric

section PositiveProductSphereIsometry

/-- Positive product-sphere orthant `(S^{c-1}_{>0}(2))^n` in `(EuclideanSpace ℝ (Fin c))^n`. -/
@[ext]
structure PositiveProductSphere (n c : ℕ) where
  /-- Row points in `PositiveSphereOrthant c`. -/
  row : Fin n → PositiveSphereOrthant c

instance (n c : ℕ) : FunLike (PositiveProductSphere n c) (Fin n) (PositiveSphereOrthant c) where
  coe Y := Y.row; coe_injective _ _ h := PositiveProductSphere.ext h

@[ext] theorem PositiveProductSphere.ext_apply {n c : ℕ} {Y₁ Y₂ : PositiveProductSphere n c}
    (h : ∀ i : Fin n, Y₁ i = Y₂ i) : Y₁ = Y₂ := DFunLike.ext Y₁ Y₂ h

@[simp] theorem PositiveProductSphere.coe_mk {n c : ℕ} (row : Fin n → PositiveSphereOrthant c)
    (i : Fin n) : (⟨row⟩ : PositiveProductSphere n c) i = row i := rfl

@[simp] theorem PositiveProductSphere.row_apply {n c : ℕ} (Y : PositiveProductSphere n c)
    (i : Fin n) : Y.row i = Y i := rfl

/-- Underlying vector of `Y : PositiveProductSphere n c` in `EuclideanSpace ℝ (Fin n × Fin c)`. -/
@[expose] def PositiveProductSphere.val {n c : ℕ} (Y : PositiveProductSphere n c) :
    EuclideanSpace ℝ (Fin n × Fin c) :=
  WithLp.toLp 2 fun ij ↦ Y ij.1 ij.2

@[simp] theorem PositiveProductSphere.coe_val {n c : ℕ} (Y : PositiveProductSphere n c)
    (i : Fin n) (j : Fin c) : Y.val (i, j) = Y i j := rfl

instance (n c : ℕ) : TopologicalSpace (PositiveProductSphere n c) :=
  TopologicalSpace.induced PositiveProductSphere.row inferInstance

theorem PositiveProductSphere.isEmbedding_row (n c : ℕ) : Topology.IsEmbedding
    (PositiveProductSphere.row : PositiveProductSphere n c → Fin n → PositiveSphereOrthant c) :=
  ⟨⟨rfl⟩, fun _ _ h ↦ PositiveProductSphere.ext h⟩

/-- Canonical homeomorphism `PositiveProductSphere n c ≃ₜ (Fin n → PositiveSphereOrthant c)`. -/
@[expose] def PositiveProductSphere.rowHomeomorph (n c : ℕ) :
    PositiveProductSphere n c ≃ₜ (Fin n → PositiveSphereOrthant c) where
  toFun := PositiveProductSphere.row; invFun f := ⟨f⟩; left_inv _ := rfl; right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.2 continuous_id

@[continuity, fun_prop] theorem PositiveProductSphere.continuous_eval (n c : ℕ) (i : Fin n) :
    Continuous (fun Y : PositiveProductSphere n c ↦ Y i) :=
  (continuous_apply i).comp continuous_induced_dom

instance (n c : ℕ) : T3Space (PositiveProductSphere n c) :=
  (PositiveProductSphere.isEmbedding_row n c).t3Space

instance (n c : ℕ) : SecondCountableTopology (PositiveProductSphere n c) :=
  (PositiveProductSphere.isEmbedding_row n c).secondCountableTopology

/-- Hilbert model space `L²(Fin n, EuclideanSpace ℝ (Fin (c - 1)))` for `PositiveProductSphere`.
-/
abbrev ProdSphereModel (n c : ℕ) := PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin (c - 1)))

/-- Continuous linear equivalence between `ProdSphereModel n c` and the underlying `Pi` type. -/
@[expose] def prodSphereModelEquiv (n c : ℕ) :
    ProdSphereModel n c ≃L[ℝ] (Fin n → EuclideanSpace ℝ (Fin (c - 1))) :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin (c - 1)))

/-- Product coordinate chart on `PositiveProductSphere n c` around `Y₀`. -/
@[expose] def positiveProductSphereChart (n c : ℕ) [NeZero c] (Y₀ : PositiveProductSphere n c) :
    OpenPartialHomeomorph (PositiveProductSphere n c) (ProdSphereModel n c) :=
  let hpi := OpenPartialHomeomorph.pi (fun i : Fin n ↦
    chartAt (EuclideanSpace ℝ (Fin (c - 1))) (Y₀ i))
  (PositiveProductSphere.rowHomeomorph n c).toOpenPartialHomeomorph.trans
    (hpi.trans (prodSphereModelEquiv n c).symm.toHomeomorph.toOpenPartialHomeomorph)

private theorem positiveProductSphereChart_source (n c : ℕ) [NeZero c]
    (Y₀ : PositiveProductSphere n c) :
    (positiveProductSphereChart n c Y₀).source =
      {Y : PositiveProductSphere n c |
        ∀ i : Fin n, Y i ∈ (chartAt (EuclideanSpace ℝ (Fin (c - 1))) (Y₀ i)).source} := by
  ext Y
  simp only [positiveProductSphereChart, OpenPartialHomeomorph.trans_source,
    Homeomorph.toOpenPartialHomeomorph_source, OpenPartialHomeomorph.pi,
    PartialEquiv.pi_source, Set.mem_inter_iff, Set.mem_preimage, Set.mem_univ,
    Set.mem_pi, Set.mem_ofPred_eq, true_and, and_true, forall_true_left]
  rfl

private theorem positiveProductSphereChart_target (n c : ℕ) [NeZero c]
    (Y₀ : PositiveProductSphere n c) :
    (positiveProductSphereChart n c Y₀).target =
      {v : ProdSphereModel n c |
        ∀ i : Fin n, prodSphereModelEquiv n c v i ∈
          (chartAt (EuclideanSpace ℝ (Fin (c - 1))) (Y₀ i)).target} := by
  ext v
  simp [positiveProductSphereChart, OpenPartialHomeomorph.pi, PartialEquiv.pi_target]

instance (n c : ℕ) [NeZero c] :
    ChartedSpace (ProdSphereModel n c) (PositiveProductSphere n c) where
  atlas := Set.range (positiveProductSphereChart n c)
  chartAt := positiveProductSphereChart n c
  mem_chart_source Y₀ := by
    rw [positiveProductSphereChart_source]; intro i; exact mem_chart_source _ (Y₀ i)
  chart_mem_atlas Y₀ := ⟨Y₀, rfl⟩

instance (n c : ℕ) [NeZero c] (r : ℕ∞ω) :
    IsManifold 𝓘(ℝ, ProdSphereModel n c) r (PositiveProductSphere n c) where
  compatible := by
    rintro _ _ ⟨Y₁, rfl⟩ ⟨Y₂, rfl⟩
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
    have hdir : ∀ (A B : PositiveProductSphere n c),
        ContDiffOn ℝ r
          ((positiveProductSphereChart n c A).symm.trans (positiveProductSphereChart n c B))
          ((positiveProductSphereChart n c A).symm.trans
            (positiveProductSphereChart n c B)).source := fun A B ↦ by
      have hA : ∀ i : Fin n,
          ContDiffOn ℝ r
            ((chartAt (EuclideanSpace ℝ (Fin (c - 1))) (A i)).symm.trans
              (chartAt (EuclideanSpace ℝ (Fin (c - 1))) (B i)))
            ((chartAt (EuclideanSpace ℝ (Fin (c - 1))) (A i)).symm.trans
              (chartAt (EuclideanSpace ℝ (Fin (c - 1))) (B i))).source := fun i ↦ by
        have h := (mem_groupoid_of_pregroupoid.mp (HasGroupoid.compatible
          (G := contDiffGroupoid r 𝓘(ℝ, EuclideanSpace ℝ (Fin (c - 1))))
          (chart_mem_atlas _ (A i)) (chart_mem_atlas _ (B i)))).1
        simpa [contDiffPregroupoid] using h
      have hfun :
          (((positiveProductSphereChart n c A).symm.trans
            (positiveProductSphereChart n c B)) :
              ProdSphereModel n c → ProdSphereModel n c) =
            fun v ↦ (prodSphereModelEquiv n c).symm (fun i ↦
              ((chartAt (EuclideanSpace ℝ (Fin (c - 1))) (A i)).symm.trans
                (chartAt (EuclideanSpace ℝ (Fin (c - 1))) (B i)))
                (prodSphereModelEquiv n c v i)) :=
        funext fun _ ↦ rfl
      rw [hfun]
      refine (prodSphereModelEquiv n c).symm.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun i ↦ ?_)
      have hproj : ContDiffOn ℝ r (fun v : ProdSphereModel n c ↦ prodSphereModelEquiv n c v i)
          ((positiveProductSphereChart n c A).symm.trans
            (positiveProductSphereChart n c B)).source :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦
          EuclideanSpace ℝ (Fin (c - 1))) i).comp
          (prodSphereModelEquiv n c).toContinuousLinearMap).contDiff.contDiffOn
      refine (hA i).comp hproj fun v hv ↦ ?_
      rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
        positiveProductSphereChart_target, positiveProductSphereChart_source,
        Set.mem_inter_iff, Set.mem_preimage] at hv
      exact ⟨hv.1 i, hv.2 i⟩
    refine ⟨?_, ?_⟩
    · simpa [contDiffPregroupoid, mfld_simps] using hdir Y₁ Y₂
    · simpa [contDiffPregroupoid, mfld_simps] using hdir Y₂ Y₁

theorem PositiveProductSphere.contMDiff_eval (n c : ℕ) [NeZero c] (r : ℕ∞ω) (i : Fin n) :
    ContMDiff 𝓘(ℝ, ProdSphereModel n c) 𝓘(ℝ, EuclideanSpace ℝ (Fin (c - 1))) r
      (fun Y : PositiveProductSphere n c ↦ Y i) := by
  intro Y₀
  rw [contMDiffAt_iff]
  refine ⟨(PositiveProductSphere.continuous_eval n c i).continuousAt, ?_⟩
  have hmem : (chartAt (ProdSphereModel n c) Y₀) Y₀ ∈
      (chartAt (ProdSphereModel n c) Y₀).target :=
    (chartAt (ProdSphereModel n c) Y₀).map_source (mem_chart_source _ Y₀)
  have hev : (chartAt (EuclideanSpace ℝ (Fin (c - 1))) (Y₀ i) ∘
        (fun Y : PositiveProductSphere n c ↦ Y i) ∘
        (chartAt (ProdSphereModel n c) Y₀).symm) =ᶠ[𝓝 (chartAt (ProdSphereModel n c) Y₀ Y₀)]
      fun v : ProdSphereModel n c ↦ prodSphereModelEquiv n c v i := by
    filter_upwards [(chartAt (ProdSphereModel n c) Y₀).open_target.mem_nhds hmem] with v hv
    have hv' : ∀ j : Fin n, prodSphereModelEquiv n c v j ∈
        (chartAt (EuclideanSpace ℝ (Fin (c - 1))) (Y₀ j)).target := by
      change v ∈ (positiveProductSphereChart n c Y₀).target at hv
      rwa [positiveProductSphereChart_target] at hv
    exact (chartAt (EuclideanSpace ℝ (Fin (c - 1))) (Y₀ i)).right_inv (hv' i)
  have hlin : ContDiffWithinAt ℝ r (fun v : ProdSphereModel n c ↦ prodSphereModelEquiv n c v i)
      (Set.range (𝓘(ℝ, ProdSphereModel n c))) (chartAt (ProdSphereModel n c) Y₀ Y₀) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦
      EuclideanSpace ℝ (Fin (c - 1))) i).comp
      (prodSphereModelEquiv n c).toContinuousLinearMap).contDiff.contDiffWithinAt
  exact hlin.congr_of_eventuallyEq (nhdsWithin_le_nhds hev) hev.self_of_nhds

theorem PositiveProductSphere.contMDiff_val (n c : ℕ) [NeZero c] (r : ℕ∞ω) :
    ContMDiff 𝓘(ℝ, ProdSphereModel n c) 𝓘(ℝ, EuclideanSpace ℝ (Fin n × Fin c)) r
      (PositiveProductSphere.val :
        PositiveProductSphere n c → EuclideanSpace ℝ (Fin n × Fin c)) := by
  refine (toProdEuclideanEquiv n c).symm.contDiff.contMDiff.comp ?_
  rw [contMDiff_pi_module_iff]; rintro ⟨i, j⟩
  exact (coordProj c j).contDiff.contMDiff.comp
    ((PositiveSphereOrthant.contMDiff_val c r).comp (PositiveProductSphere.contMDiff_eval n c r i))

theorem contMDiff_positiveProductSphere_of_eval
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {n c : ℕ} [NeZero c] {r : ℕ∞ω} {f : M → PositiveProductSphere n c}
    (hf : ∀ i : Fin n, ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin (c - 1))) r (fun x ↦ f x i)) :
    ContMDiff I 𝓘(ℝ, ProdSphereModel n c) r f := by
  intro x₀
  have hcont : ContinuousAt f x₀ :=
    (PositiveProductSphere.isEmbedding_row n c).isInducing.continuousAt_iff.mpr
      (continuousAt_pi.mpr fun i ↦ (hf i x₀).continuousAt)
  rw [contMDiffAt_iff]
  refine ⟨hcont, ?_⟩
  have hrepr : ∀ i : Fin n,
      ContDiffWithinAt ℝ r (fun y : E ↦
        (chartAt (EuclideanSpace ℝ (Fin (c - 1))) (f x₀ i)) (f ((extChartAt I x₀).symm y) i))
        (Set.range I) (extChartAt I x₀ x₀) := fun i ↦ by
    have hfi := hf i x₀
    rw [contMDiffAt_iff] at hfi
    exact hfi.2
  have hpi : ContDiffWithinAt ℝ r (fun y : E ↦ (prodSphereModelEquiv n c).symm (fun i : Fin n ↦
      (chartAt (EuclideanSpace ℝ (Fin (c - 1))) (f x₀ i)) (f ((extChartAt I x₀).symm y) i)))
      (Set.range I) (extChartAt I x₀ x₀) :=
    (prodSphereModelEquiv n c).symm.contDiff.contDiffWithinAt.comp _
      (contDiffWithinAt_pi.mpr fun i ↦ hrepr i) (Set.mapsTo_univ _ _)
  have heq : (extChartAt 𝓘(ℝ, ProdSphereModel n c) (f x₀) ∘ f ∘ (extChartAt I x₀).symm) =
      fun y : E ↦ (prodSphereModelEquiv n c).symm (fun i : Fin n ↦
        (chartAt (EuclideanSpace ℝ (Fin (c - 1))) (f x₀ i))
          (f ((extChartAt I x₀).symm y) i)) := by
    ext y; rfl
  simpa only [heq] using hpi

/-- Product square-root sphere map `ProductSimplex n c → PositiveProductSphere n c`. -/
@[expose] def productSphereMapToOrthant (n c : ℕ) (W : ProductSimplex n c) :
    PositiveProductSphere n c where
  row i := simplexSphereMapToOrthant c (W i)

@[simp] theorem productSphereMapToOrthant_row (n c : ℕ) (W : ProductSimplex n c) (i : Fin n) :
    productSphereMapToOrthant n c W i = simplexSphereMapToOrthant c (W i) := rfl

/-- Inverse map `PositiveProductSphere n c → ProductSimplex n c`, sending
`(i, j) ↦ (1 / 4) Y_{i,j}^2`. -/
@[expose] def positiveProductSphereToSimplex (n c : ℕ) (Y : PositiveProductSphere n c) :
    ProductSimplex n c where
  row i := positiveSphereOrthantToSimplex c (Y i)

@[simp] theorem positiveProductSphereToSimplex_row (n c : ℕ) (Y : PositiveProductSphere n c)
    (i : Fin n) :
    positiveProductSphereToSimplex n c Y i = positiveSphereOrthantToSimplex c (Y i) := rfl

theorem contMDiff_productSphereMapToOrthant (n c : ℕ) [NeZero c] (r : ℕ∞ω) :
    ContMDiff 𝓘(ℝ, TangentProductSimplex n c) 𝓘(ℝ, ProdSphereModel n c) r
      (productSphereMapToOrthant n c) :=
  contMDiff_positiveProductSphere_of_eval fun i ↦
    (contMDiff_simplexSphereMapToOrthant c r).comp (contMDiff_productSimplex_eval n c r i)

theorem contMDiff_positiveProductSphereToSimplex (n c : ℕ) [NeZero c] (r : ℕ∞ω) :
    ContMDiff 𝓘(ℝ, ProdSphereModel n c) 𝓘(ℝ, TangentProductSimplex n c) r
      (positiveProductSphereToSimplex n c) := by
  rw [contMDiff_productSimplex_iff]
  exact fun i ↦ (contMDiff_positiveSphereOrthantToSimplex c r).comp
    (PositiveProductSphere.contMDiff_eval n c r i)

/-- Smooth diffeomorphism `ProductSimplex n c ≃ₘ^∞ PositiveProductSphere n c`, mapping
`W ↦ 2 √W` with inverse `Y ↦ (1 / 4) Y^2`. -/
@[expose] def productSphereDiffeomorph (n c : ℕ) [NeZero c] :
    Diffeomorph 𝓘(ℝ, TangentProductSimplex n c) 𝓘(ℝ, ProdSphereModel n c)
      (ProductSimplex n c) (PositiveProductSphere n c) ∞ where
  toFun := productSphereMapToOrthant n c
  invFun := positiveProductSphereToSimplex n c
  left_inv W := ProductSimplex.ext_apply fun i ↦ (simplexSphereDiffeomorph c).left_inv (W i)
  right_inv Y :=
    PositiveProductSphere.ext_apply fun i ↦ (simplexSphereDiffeomorph c).right_inv (Y i)
  contMDiff_toFun := contMDiff_productSphereMapToOrthant n c ∞
  contMDiff_invFun := contMDiff_positiveProductSphereToSimplex n c ∞

@[simp] theorem productSphereDiffeomorph_apply (n c : ℕ) [NeZero c] (W : ProductSimplex n c) :
    productSphereDiffeomorph n c W = productSphereMapToOrthant n c W := rfl

@[simp] theorem productSphereDiffeomorph_symm_apply (n c : ℕ) [NeZero c]
    (Y : PositiveProductSphere n c) :
    (productSphereDiffeomorph n c).symm Y = positiveProductSphereToSimplex n c Y := rfl

private theorem mvfderiv_positiveProductSphere_val_comp_productSphereDiffeomorph (n c : ℕ)
    [NeZero c] (W : ProductSimplex n c) (U : TangentSpace 𝓘(ℝ, TangentProductSimplex n c) W) :
    mvfderiv 𝓘(ℝ, ProdSphereModel n c) PositiveProductSphere.val
        (productSphereDiffeomorph n c W)
        (mfderiv 𝓘(ℝ, TangentProductSimplex n c) 𝓘(ℝ, ProdSphereModel n c)
          (productSphereDiffeomorph n c) W U) =
      mvfderiv 𝓘(ℝ, TangentProductSimplex n c) (productSphereMap n c) W U := by
  have h1 : MDifferentiableAt 𝓘(ℝ, ProdSphereModel n c) 𝓘(ℝ, EuclideanSpace ℝ (Fin n × Fin c))
      PositiveProductSphere.val (productSphereDiffeomorph n c W) :=
    (PositiveProductSphere.contMDiff_val n c 1).mdifferentiableAt one_ne_zero
  have h2 : MDifferentiableAt 𝓘(ℝ, TangentProductSimplex n c) 𝓘(ℝ, ProdSphereModel n c)
      (productSphereDiffeomorph n c) W :=
    (productSphereDiffeomorph n c).contMDiff.mdifferentiable (by simp) W
  rw [mvfderiv_apply_eq_mfderiv_apply, mvfderiv_apply_eq_mfderiv_apply,
    ← ContinuousLinearMap.comp_apply, ← mfderiv_comp W h1 h2]
  rfl

theorem injective_mvfderiv_positiveProductSphere_val (n c : ℕ) [NeZero c]
    (Y : PositiveProductSphere n c) :
    Function.Injective
      (mvfderiv 𝓘(ℝ, ProdSphereModel n c) PositiveProductSphere.val Y) := by
  obtain ⟨W, rfl⟩ : ∃ W : ProductSimplex n c, productSphereDiffeomorph n c W = Y :=
    ⟨(productSphereDiffeomorph n c).symm Y, (productSphereDiffeomorph n c).apply_symm_apply Y⟩
  intro w₁ w₂ hw
  have hbij : Function.Surjective (mfderiv 𝓘(ℝ, TangentProductSimplex n c)
      𝓘(ℝ, ProdSphereModel n c) (productSphereDiffeomorph n c) W) := by
    intro w
    let Ψ := productSphereDiffeomorph n c
    have hcomp := mfderiv_comp (Ψ W)
      (Ψ.contMDiff.mdifferentiable (by simp) (Ψ.symm (Ψ W)))
      (Ψ.symm.contMDiff.mdifferentiable (by simp) (Ψ W))
    have hid : (Ψ ∘ Ψ.symm) = id := funext fun z ↦ Ψ.apply_symm_apply z
    rw [hid, mfderiv_id] at hcomp
    have happ : (mfderiv 𝓘(ℝ, TangentProductSimplex n c) 𝓘(ℝ, ProdSphereModel n c)
        Ψ (Ψ.symm (Ψ W)))
        ((mfderiv 𝓘(ℝ, ProdSphereModel n c) 𝓘(ℝ, TangentProductSimplex n c) Ψ.symm (Ψ W)) w) =
        w := congrArg (fun L ↦ L w) hcomp.symm
    have hsym : Ψ.symm (Ψ W) = W := Ψ.symm_apply_apply W
    refine ⟨cast (congrArg (fun Q : ProductSimplex n c ↦
      TangentSpace 𝓘(ℝ, TangentProductSimplex n c) Q) hsym)
      ((mfderiv 𝓘(ℝ, ProdSphereModel n c) 𝓘(ℝ, TangentProductSimplex n c) Ψ.symm (Ψ W)) w), ?_⟩
    revert happ
    generalize Ψ.symm (Ψ W) = Q at hsym ⊢
    subst hsym
    intro happ; exact happ
  obtain ⟨u₁, rfl⟩ := hbij w₁
  obtain ⟨u₂, rfl⟩ := hbij w₂
  rw [mvfderiv_positiveProductSphere_val_comp_productSphereDiffeomorph,
    mvfderiv_positiveProductSphere_val_comp_productSphereDiffeomorph] at hw
  exact congrArg _ (injective_mvfderiv_productSphereMap n c W hw)

/-- Induced Euclidean Riemannian metric on `PositiveProductSphere n c`. -/
@[expose] def positiveProductSphereMetric (n c : ℕ) [NeZero c] :
    ContMDiffRiemannianMetric 𝓘(ℝ, ProdSphereModel n c) ω (ProdSphereModel n c)
      (fun Y : PositiveProductSphere n c ↦ TangentSpace 𝓘(ℝ, ProdSphereModel n c) Y) :=
  TauCeti.inducedRiemannianMetric (n := ω) PositiveProductSphere.val
    (PositiveProductSphere.contMDiff_val n c (ω + 1))
    (injective_mvfderiv_positiveProductSphere_val n c)

instance (n c : ℕ) [NeZero c] :
    RiemannianBundle
      (fun Y : PositiveProductSphere n c ↦ TangentSpace 𝓘(ℝ, ProdSphereModel n c) Y) :=
  ⟨(positiveProductSphereMetric n c).toRiemannianMetric⟩

/-- `productSphereDiffeomorph n c` is a Riemannian isometry from
`(ProductSimplex n c, productFisherRaoMetric n c)` onto `PositiveProductSphere n c`. -/
theorem inner_positiveProductSphere_mfderiv_productSphereDiffeomorph (n c : ℕ) [NeZero c]
    (W : ProductSimplex n c) (U V : TangentSpace 𝓘(ℝ, TangentProductSimplex n c) W) :
    inner ℝ
      (mfderiv 𝓘(ℝ, TangentProductSimplex n c) 𝓘(ℝ, ProdSphereModel n c)
        (productSphereDiffeomorph n c) W U)
      (mfderiv 𝓘(ℝ, TangentProductSimplex n c) 𝓘(ℝ, ProdSphereModel n c)
        (productSphereDiffeomorph n c) W V) = inner ℝ U V := by
  change (positiveProductSphereMetric n c).inner (productSphereDiffeomorph n c W) _ _ =
    (productFisherRaoMetric n c).inner W U V
  rw [positiveProductSphereMetric, productFisherRaoMetric, TauCeti.inducedRiemannianMetric_inner,
    TauCeti.inducedRiemannianMetric_inner,
    mvfderiv_positiveProductSphere_val_comp_productSphereDiffeomorph,
    mvfderiv_positiveProductSphere_val_comp_productSphereDiffeomorph]

end PositiveProductSphereIsometry

section ProductGeodesicDistance

private theorem continuousOn_sum_Icc {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, ContinuousOn (f i) (Set.Icc (0 : ℝ) 1)) :
    ContinuousOn (fun t ↦ ∑ i ∈ s, f i t) (Set.Icc (0 : ℝ) 1) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    have hsum : (fun t ↦ ∑ i ∈ insert a s, f i t) = fun t ↦ f a t + ∑ i ∈ s, f i t :=
      funext fun _ ↦ Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem intervalIntegral_sum_Icc {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume 0 1) :
    ∫ t in (0 : ℝ)..1, ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t in (0 : ℝ)..1, f i t := by
  classical
  have hint_all : ∀ s' : Finset ι,
      (∀ i ∈ s', IntervalIntegrable (f i) MeasureTheory.volume 0 1) →
      IntervalIntegrable (fun t ↦ ∑ i ∈ s', f i t) MeasureTheory.volume 0 1 := by
    intro s' hs'
    induction s' using Finset.induction with
    | empty => simp
    | insert a s' ha ih =>
      have hsum : (fun t ↦ ∑ i ∈ insert a s', f i t) = fun t ↦ f a t + ∑ i ∈ s', f i t :=
        funext fun _ ↦ Finset.sum_insert ha
      rw [hsum]
      exact (hs' a (Finset.mem_insert_self a s')).add
        (ih fun i hi ↦ hs' i (Finset.mem_insert_of_mem hi))
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hsum : (fun t ↦ ∑ i ∈ insert a s, f i t) = fun t ↦ f a t + ∑ i ∈ s, f i t :=
      funext fun _ ↦ Finset.sum_insert ha
    have hint_s : IntervalIntegrable (fun t ↦ ∑ i ∈ s, f i t) MeasureTheory.volume 0 1 :=
      hint_all s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [hsum, intervalIntegral.integral_add (hf a (Finset.mem_insert_self a s)) hint_s,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

private theorem sum_sqrt_mul_pos_row {c : ℕ} [NeZero c] (p q : OpenSimplex c) :
    0 < ∑ j : Fin c, Real.sqrt (p j * q j) :=
  lt_of_lt_of_le (Real.sqrt_pos.2 (mul_pos (p.pos 0) (q.pos 0)))
    (Finset.single_le_sum (f := fun j : Fin c ↦ Real.sqrt (p j * q j))
      (fun _ _ ↦ Real.sqrt_nonneg _) (Finset.mem_univ (0 : Fin c)))

private theorem sum_sqrt_mul_lt_one_row {c : ℕ} {p q : OpenSimplex c} (hpq : p ≠ q) :
    ∑ j : Fin c, Real.sqrt (p j * q j) < 1 := by
  have hne : ∃ j : Fin c, Real.sqrt (p j) ≠ Real.sqrt (q j) := by
    by_contra hall; push Not at hall; apply hpq; ext j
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

private theorem exists_row_geodesic (c : ℕ) [NeZero c] (p q : OpenSimplex c) :
    ∃ γ : ℝ → OpenSimplex c, γ 0 = p ∧ γ 1 = q ∧
      ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentSimplex c) 1 γ (Set.Icc 0 1) ∧
      ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentSimplex c) γ t 1‖ = dist p q := by
  by_cases hpq : p = q
  · subst hpq
    refine ⟨fun _ ↦ p, rfl, rfl, contMDiffOn_const, fun t _ ↦ ?_⟩
    rw [dist_self, mfderiv_const]
    simp only [zero_apply, norm_zero]
  set S : ℝ := ∑ j : Fin c, Real.sqrt (p j * q j)
  have hS_pos : 0 < S := sum_sqrt_mul_pos_row p q
  have hS_lt : S < 1 := sum_sqrt_mul_lt_one_row hpq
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
  refine ⟨γ, hγ0, hγ1, hγ_smooth, fun t ht ↦ ?_⟩
  rw [dist_openSimplex_eq]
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
    convert h1.sin.div_const (Real.sin α) using 1; ring
  have hB' : HasDerivAt B (α * Real.cos (α * t) / Real.sin α) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ α * s) α t := by
      simpa using (hasDerivAt_id t).const_mul α
    convert h1.sin.div_const (Real.sin α) using 1; ring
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
    have h1 : mvfderiv 𝓘(ℝ, ℝ) (simplexSphereMap c ∘ γ) t 1 = (2 : ℝ) • u' := by
      rw [mvfderiv_apply_eq_mfderiv_apply, mfderiv_eq_fderiv, hψγ_deriv.hasFDerivAt.fderiv]
      change (1 : ℝ) • ((2 : ℝ) • u') = (2 : ℝ) • u'; exact one_smul ℝ _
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
  rw [norm_eq_norm_mvfderiv_simplexSphereMap, hmv, norm_smul, Real.norm_of_nonneg (by norm_num),
    hu'_norm]; rfl

private theorem riemannianEDist_productSimplex_le (n c : ℕ) [NeZero c]
    (W₁ W₂ : ProductSimplex n c) :
    Manifold.riemannianEDist 𝓘(ℝ, TangentProductSimplex n c) W₁ W₂ ≤
      ENNReal.ofReal (Real.sqrt (∑ i : Fin n, dist (W₁ i) (W₂ i) ^ 2)) := by
  choose γ hγ0 hγ1 hγ_sm hγ_sp using fun i : Fin n ↦ exists_row_geodesic c (W₁ i) (W₂ i)
  let Γ : ℝ → ProductSimplex n c := fun t ↦ ⟨fun i ↦ γ i t⟩
  have hΓ0 : Γ 0 = W₁ := ProductSimplex.ext_apply fun i ↦ hγ0 i
  have hΓ1 : Γ 1 = W₂ := ProductSimplex.ext_apply fun i ↦ hγ1 i
  have hΓ_sm : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentProductSimplex n c) 1 Γ (Set.Icc 0 1) := by
    intro t ht; rw [contMDiffWithinAt_productSimplex_iff]; exact fun i ↦ hγ_sm i t ht
  refine (Manifold.riemannianEDist_le_pathELength hΓ_sm hΓ0 hΓ1 zero_le_one).trans ?_
  rw [Manifold.pathELength_eq_lintegral_mfderiv_Ioo]
  have hspeed : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentProductSimplex n c) Γ t 1‖ₑ =
        ENNReal.ofReal (Real.sqrt (∑ i : Fin n, dist (W₁ i) (W₂ i) ^ 2)) := fun t ht ↦ by
    have hN : Set.Icc (0 : ℝ) 1 ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    have hΓ_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentProductSimplex n c) Γ t :=
      ((hΓ_sm t (Set.Ioo_subset_Icc_self ht)).contMDiffAt hN).mdifferentiableAt one_ne_zero
    have hsq : ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentProductSimplex n c) Γ t 1‖ ^ 2 =
        Real.sqrt (∑ i : Fin n, dist (W₁ i) (W₂ i) ^ 2) ^ 2 := by
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        productFisherRaoMetric_norm_sq_eq_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hrow_eq : (fun y : ℝ ↦ Γ y i) = γ i := rfl
      rw [← mfderiv_comp_productSimplex_eval hΓ_md i 1, hrow_eq, hγ_sp i t ht]
    have hnorm : ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentProductSimplex n c) Γ t 1‖ =
        Real.sqrt (∑ i : Fin n, dist (W₁ i) (W₂ i) ^ 2) := by
      nlinarith [norm_nonneg (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentProductSimplex n c) Γ t 1),
        Real.sqrt_nonneg (∑ i : Fin n, dist (W₁ i) (W₂ i) ^ 2)]
    rw [← ofReal_norm, hnorm]
  rw [MeasureTheory.setLIntegral_congr_fun measurableSet_Ioo hspeed,
    MeasureTheory.setLIntegral_const, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one]

private theorem le_riemannianEDist_productSimplex (n c : ℕ) [NeZero c]
    (W₁ W₂ : ProductSimplex n c) :
    ENNReal.ofReal (Real.sqrt (∑ i : Fin n, dist (W₁ i) (W₂ i) ^ 2)) ≤
      Manifold.riemannianEDist 𝓘(ℝ, TangentProductSimplex n c) W₁ W₂ := by
  refine TauCeti.Manifold.le_riemannianEDist_of_forall_le_pathELength fun Γ hΓ0 hΓ1 hΓ ↦ ?_
  let u : Fin n → ℝ → EuclideanSpace ℝ (Fin c) :=
    fun i t ↦ derivWithin (fun τ ↦ (Γ τ i).val) (Set.Icc 0 1) t
  let w : Fin n → ℝ → ℝ :=
    fun i t ↦ Real.sqrt (∑ j : Fin c, u i t j ^ 2 / Γ t i j)
  let Wtot : ℝ → ℝ := fun t ↦ Real.sqrt (∑ i : Fin n, w i t ^ 2)
  have hu_cd : ∀ i : Fin n, ContDiffOn ℝ 1 (fun τ ↦ (Γ τ i).val) (Set.Icc 0 1) := fun i ↦ by
    rw [← contMDiffOn_iff_contDiffOn]
    exact (OpenSimplex.contMDiff_val c 1).comp_contMDiffOn
      ((contMDiff_productSimplex_eval n c 1 i).comp_contMDiffOn hΓ)
  have hu_cont : ∀ i : Fin n, ContinuousOn (u i) (Set.Icc 0 1) := fun i ↦
    (hu_cd i).continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  have hΓ_cont : ContinuousOn Γ (Set.Icc 0 1) := hΓ.continuousOn
  have hw_cont : ∀ i : Fin n, ContinuousOn (w i) (Set.Icc 0 1) := fun i ↦ by
    refine ContinuousOn.sqrt (continuousOn_sum_Icc Finset.univ _ fun j _ ↦ ?_)
    have hcoord_u : ContinuousOn (fun t ↦ u i t j) (Set.Icc 0 1) :=
      (coordProj c j).continuous.comp_continuousOn (hu_cont i)
    have hcoord_p : ContinuousOn (fun t ↦ Γ t i j) (Set.Icc 0 1) :=
      ((OpenSimplex.continuous_apply c j).comp
        (ProductSimplex.continuous_eval n c i)).comp_continuousOn hΓ_cont
    exact (hcoord_u.pow 2).div hcoord_p fun t _ ↦ (Γ t i).ne_zero j
  have hWtot_cont : ContinuousOn Wtot (Set.Icc 0 1) :=
    ContinuousOn.sqrt (continuousOn_sum_Icc Finset.univ _ fun i _ ↦ (hw_cont i).pow 2)
  have hrow_speed : ∀ i : Fin n, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      w i t = ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentSimplex c) (fun τ ↦ Γ τ i) t 1‖ := fun i t ht ↦ by
    have hN : Set.Icc (0 : ℝ) 1 ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    have hγi : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentSimplex c) (fun τ ↦ Γ τ i) t :=
      (((contMDiff_productSimplex_eval n c 1 i).comp_contMDiffOn hΓ) t
        (Set.Ioo_subset_Icc_self ht) |>.contMDiffAt hN).mdifferentiableAt one_ne_zero
    have hu_eq : u i t =
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentSimplex c) (fun τ ↦ Γ τ i) t 1 : TangentSimplex c).1 := by
      have hderiv_val : HasDerivAt (fun τ ↦ (Γ τ i).val) (u i t) t := by
        have hd := ((hu_cd i).contDiffAt hN).differentiableAt one_ne_zero |>.hasDerivAt
        simpa only [u, derivWithin_of_mem_nhds hN] using hd
      have hcomp := congrArg (fun L ↦ L (1 : ℝ))
        (mfderiv_comp_openSimplex_val (I := 𝓘(ℝ, ℝ)) (fun τ ↦ Γ τ i) t)
      have hmf_eq : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin c)) (fun τ ↦ (Γ τ i).val) t 1 =
          u i t := by
        rw [mfderiv_eq_fderiv, hderiv_val.hasFDerivAt.fderiv]; exact one_smul ℝ _
      have heq : ((TangentSimplex c).subtypeL
            (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentSimplex c) (fun τ ↦ Γ τ i) t 1)) =
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentSimplex c) (fun τ ↦ Γ τ i) t 1 : TangentSimplex c).1 :=
        rfl
      exact (hmf_eq.symm.trans hcomp).trans heq
    have hsq : w i t ^ 2 =
        ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentSimplex c) (fun τ ↦ Γ τ i) t 1‖ ^ 2 := by
      rw [Real.sq_sqrt (Finset.sum_nonneg fun j _ ↦ div_nonneg (sq_nonneg _) ((Γ t i).nonneg j)),
        fisherRaoMetric_norm_sq, hu_eq]
    nlinarith [Real.sqrt_nonneg (∑ j : Fin c, u i t j ^ 2 / Γ t i j),
      norm_nonneg (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentSimplex c) (fun τ ↦ Γ τ i) t 1)]
  have htot_speed : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      Wtot t = ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentProductSimplex n c) Γ t 1‖ := fun t ht ↦ by
    have hN : Set.Icc (0 : ℝ) 1 ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    have hΓ_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentProductSimplex n c) Γ t :=
      ((hΓ t (Set.Ioo_subset_Icc_self ht)).contMDiffAt hN).mdifferentiableAt one_ne_zero
    have hsq : Wtot t ^ 2 = ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentProductSimplex n c) Γ t 1‖ ^ 2 := by
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        productFisherRaoMetric_norm_sq_eq_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← mfderiv_comp_productSimplex_eval hΓ_md i 1, hrow_speed i t ht]
    nlinarith [Real.sqrt_nonneg (∑ i : Fin n, w i t ^ 2),
      norm_nonneg (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentProductSimplex n c) Γ t 1)]
  let a : Fin n → ℝ := fun i ↦ ∫ t in (0 : ℝ)..1, w i t
  have ha_nn : ∀ i : Fin n, 0 ≤ a i := fun i ↦
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ Real.sqrt_nonneg _
  have ha_ge : ∀ i : Fin n, dist (W₁ i) (W₂ i) ≤ a i := fun i ↦ by
    have hγi_sm : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentSimplex c) 1 (fun τ ↦ Γ τ i) (Set.Icc 0 1) :=
      (contMDiff_productSimplex_eval n c 1 i).comp_contMDiffOn hΓ
    have hed_le : edist (W₁ i) (W₂ i) ≤
        Manifold.pathELength 𝓘(ℝ, TangentSimplex c) (fun τ ↦ Γ τ i) 0 1 := by
      rw [IsRiemannianManifold.out (I := 𝓘(ℝ, TangentSimplex c)) (W₁ i) (W₂ i)]
      exact Manifold.riemannianEDist_le_pathELength hγi_sm (congrArg (· i) hΓ0)
        (congrArg (· i) hΓ1) zero_le_one
    have hlen : Manifold.pathELength 𝓘(ℝ, TangentSimplex c) (fun τ ↦ Γ τ i) 0 1 =
        ENNReal.ofReal (a i) := by
      rw [Manifold.pathELength_eq_lintegral_mfderiv_Ioo]
      dsimp only [a]; rw [intervalIntegral.integral_of_le zero_le_one]
      have hint : MeasureTheory.IntegrableOn (w i) (Set.Ioc 0 1) MeasureTheory.volume :=
        (hw_cont i).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
        (Filter.Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _),
        ← MeasureTheory.setLIntegral_congr MeasureTheory.Ioo_ae_eq_Ioc]
      refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      rw [← ofReal_norm, ← hrow_speed i t ht]
    rw [edist_dist, hlen] at hed_le
    exact (ENNReal.ofReal_le_ofReal_iff (ha_nn i)).mp hed_le
  have hmink : Real.sqrt (∑ i : Fin n, a i ^ 2) ≤ ∫ t in (0 : ℝ)..1, Wtot t := by
    have hcs : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ∑ i : Fin n, a i * w i t ≤ Real.sqrt (∑ i : Fin n, a i ^ 2) * Wtot t := fun t _ ↦ by
      have hsq : (∑ i : Fin n, a i * w i t) ^ 2 ≤
          (∑ i : Fin n, a i ^ 2) * (∑ i : Fin n, w i t ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a (fun i ↦ w i t)
      have hsq2 : (∑ i : Fin n, a i * w i t) ^ 2 ≤
          (Real.sqrt (∑ i : Fin n, a i ^ 2) * Wtot t) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        exact hsq
      exact
        (abs_le_of_sq_le_sq' hsq2 (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).2
    have hint_cs : ∫ t in (0 : ℝ)..1, ∑ i : Fin n, a i * w i t ≤
        ∫ t in (0 : ℝ)..1, Real.sqrt (∑ i : Fin n, a i ^ 2) * Wtot t :=
      intervalIntegral.integral_mono_on zero_le_one
        ((continuousOn_sum_Icc Finset.univ (fun i t ↦ a i * w i t)
          fun i _ ↦ continuousOn_const.mul (hw_cont i)).intervalIntegrable_of_Icc zero_le_one)
        ((continuousOn_const.mul hWtot_cont).intervalIntegrable_of_Icc zero_le_one)
        hcs
    have hlhs : ∫ t in (0 : ℝ)..1, ∑ i : Fin n, a i * w i t = ∑ i : Fin n, a i ^ 2 := by
      rw [intervalIntegral_sum_Icc Finset.univ (fun i t ↦ a i * w i t)
        fun i _ ↦ (continuousOn_const.mul (hw_cont i)).intervalIntegrable_of_Icc zero_le_one]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [intervalIntegral.integral_const_mul, sq]
    have hrhs : ∫ t in (0 : ℝ)..1, Real.sqrt (∑ i : Fin n, a i ^ 2) * Wtot t =
        Real.sqrt (∑ i : Fin n, a i ^ 2) * ∫ t in (0 : ℝ)..1, Wtot t :=
      intervalIntegral.integral_const_mul _ _
    rw [hlhs, hrhs] at hint_cs
    by_cases h0 : Real.sqrt (∑ i : Fin n, a i ^ 2) = 0
    · rw [h0]; exact intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ Real.sqrt_nonneg _
    · have hpos : 0 < Real.sqrt (∑ i : Fin n, a i ^ 2) :=
        lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0)
      have hsq_eq : ∑ i : Fin n, a i ^ 2 =
          Real.sqrt (∑ i : Fin n, a i ^ 2) * Real.sqrt (∑ i : Fin n, a i ^ 2) :=
        (Real.mul_self_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).symm
      conv_lhs at hint_cs => rw [hsq_eq]
      exact (mul_le_mul_iff_right₀ hpos).mp hint_cs
  have hdist_le_tot : Real.sqrt (∑ i : Fin n, dist (W₁ i) (W₂ i) ^ 2) ≤
      ∫ t in (0 : ℝ)..1, Wtot t := by
    refine le_trans (Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)) hmink
    exact pow_le_pow_left₀ dist_nonneg (ha_ge i) 2
  have hlen_tot : Manifold.pathELength 𝓘(ℝ, TangentProductSimplex n c) Γ 0 1 =
      ENNReal.ofReal (∫ t in (0 : ℝ)..1, Wtot t) := by
    rw [Manifold.pathELength_eq_lintegral_mfderiv_Ioo,
      intervalIntegral.integral_of_le zero_le_one]
    have hint : MeasureTheory.IntegrableOn Wtot (Set.Ioc 0 1) MeasureTheory.volume :=
      hWtot_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _),
      ← MeasureTheory.setLIntegral_congr MeasureTheory.Ioo_ae_eq_Ioc]
    refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    rw [← ofReal_norm, ← htot_speed t ht]
  rw [hlen_tot]
  exact ENNReal.ofReal_le_ofReal hdist_le_tot

/-- `ℓ²`-product Fisher–Rao geodesic distance formula on `ProductSimplex n c`. -/
theorem dist_productSimplex_eq_sqrt_sum_dist_sq (n c : ℕ) [NeZero c]
    (W₁ W₂ : ProductSimplex n c) :
    dist W₁ W₂ = Real.sqrt (∑ i : Fin n, dist (W₁ i) (W₂ i) ^ 2) := by
  have hed : edist W₁ W₂ = ENNReal.ofReal (Real.sqrt (∑ i : Fin n, dist (W₁ i) (W₂ i) ^ 2)) := by
    rw [IsRiemannianManifold.out (I := 𝓘(ℝ, TangentProductSimplex n c)) W₁ W₂]
    exact le_antisymm (riemannianEDist_productSimplex_le n c W₁ W₂)
      (le_riemannianEDist_productSimplex n c W₁ W₂)
  rw [dist_edist, hed, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]

/-- Closed-form Fisher–Rao geodesic distance on `ProductSimplex n c`:
`dist W₁ W₂ = 2 * √(∑ i, arccos (∑ j, √(W₁ i j * W₂ i j)) ^ 2)`. -/
theorem dist_productSimplex_eq (n c : ℕ) [NeZero c] (W₁ W₂ : ProductSimplex n c) :
    dist W₁ W₂ = 2 * Real.sqrt
      (∑ i : Fin n, Real.arccos (∑ j : Fin c, Real.sqrt (W₁ i j * W₂ i j)) ^ 2) := by
  rw [dist_productSimplex_eq_sqrt_sum_dist_sq]
  have hterm : ∀ i : Fin n, dist (W₁ i) (W₂ i) ^ 2 =
      4 * Real.arccos (∑ j : Fin c, Real.sqrt (W₁ i j * W₂ i j)) ^ 2 := fun i ↦ by
    rw [dist_openSimplex_eq]; simp only [OpenSimplex.coe_val]; ring
  simp_rw [hterm, ← Finset.mul_sum, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
    show Real.sqrt (4 : ℝ) = 2 by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]

end ProductGeodesicDistance

section ProductReplicatorOperator

/-- Product replicator operator on `ProductSimplex n c`:
`(productReplicatorOp W X i).1 j = W i j * (X (i, j) - ∑ k, W i k * X (i, k))`. -/
@[expose] def productReplicatorOp {n c : ℕ} (W : ProductSimplex n c)
    (X : EuclideanSpace ℝ (Fin n × Fin c)) : TangentProductSimplex n c :=
  WithLp.toLp 2 fun i ↦ replicatorOp (W i) (WithLp.toLp 2 fun j ↦ X (i, j))

@[simp] theorem productReplicatorOp_row {n c : ℕ} (W : ProductSimplex n c)
    (X : EuclideanSpace ℝ (Fin n × Fin c)) (i : Fin n) :
    productReplicatorOp W X i = replicatorOp (W i) (WithLp.toLp 2 fun j ↦ X (i, j)) := rfl

@[simp] theorem productReplicatorOp_apply {n c : ℕ} (W : ProductSimplex n c)
    (X : EuclideanSpace ℝ (Fin n × Fin c)) (i : Fin n) (j : Fin c) :
    (productReplicatorOp W X i).1 j = W i j * (X (i, j) - ∑ k : Fin c, W i k * X (i, k)) := rfl

/-- Product replicator operator extended to `ClosedProductSimplex n c`. -/
@[expose] def closedProductReplicatorOp {n c : ℕ} (W : ClosedProductSimplex n c)
    (X : EuclideanSpace ℝ (Fin n × Fin c)) : TangentProductSimplex n c :=
  WithLp.toLp 2 fun i ↦ closedReplicatorOp (W i) (WithLp.toLp 2 fun j ↦ X (i, j))

@[simp] theorem closedProductReplicatorOp_row {n c : ℕ} (W : ClosedProductSimplex n c)
    (X : EuclideanSpace ℝ (Fin n × Fin c)) (i : Fin n) : closedProductReplicatorOp W X i =
    closedReplicatorOp (W i) (WithLp.toLp 2 fun j ↦ X (i, j)) := rfl

@[simp] theorem closedProductReplicatorOp_apply {n c : ℕ} (W : ClosedProductSimplex n c)
    (X : EuclideanSpace ℝ (Fin n × Fin c)) (i : Fin n) (j : Fin c) :
    (closedProductReplicatorOp W X i).1 j =
      W i j * (X (i, j) - ∑ k : Fin c, W i k * X (i, k)) := rfl

@[simp] theorem closedProductReplicatorOp_ofOpen {n c : ℕ} (W : ProductSimplex n c)
    (X : EuclideanSpace ℝ (Fin n × Fin c)) :
    closedProductReplicatorOp (ClosedProductSimplex.ofOpen W) X = productReplicatorOp W X := by
  ext i j; simp

/-- Continuous linear map `X ↦ productReplicatorOp W X` at a fixed `W : ProductSimplex n c`. -/
@[expose] def productReplicatorOpCLM {n c : ℕ} (W : ProductSimplex n c) :
    EuclideanSpace ℝ (Fin n × Fin c) →L[ℝ] TangentProductSimplex n c :=
  (tangentProductSimplexEquiv n c).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin n ↦ (replicatorOpCLM (W i)).comp (rowSlice n c i))

@[simp] theorem productReplicatorOpCLM_apply {n c : ℕ} (W : ProductSimplex n c)
    (X : EuclideanSpace ℝ (Fin n × Fin c)) :
    productReplicatorOpCLM W X = productReplicatorOp W X := rfl

theorem closedProductReplicatorOp_add_const {n c : ℕ} (W : ClosedProductSimplex n c)
    (X : EuclideanSpace ℝ (Fin n × Fin c)) (α : Fin n → ℝ) :
    closedProductReplicatorOp W (X + WithLp.toLp 2 fun ij ↦ α ij.1) =
      closedProductReplicatorOp W X := by
  ext i j
  have hsum : (WithLp.toLp 2 fun k : Fin c ↦
        (X + WithLp.toLp 2 fun ij : Fin n × Fin c ↦ α ij.1) (i, k)) =
      (WithLp.toLp 2 fun k ↦ X (i, k)) + WithLp.toLp 2 fun _ ↦ α i := by ext k; rfl
  change (closedReplicatorOp (W i) (WithLp.toLp 2 fun k ↦
    (X + WithLp.toLp 2 fun ij : Fin n × Fin c ↦ α ij.1) (i, k))).1 j = _
  rw [hsum, closedReplicatorOp_add_const]; rfl

@[simp] theorem closedProductReplicatorOp_productTangentProjAmbient {n c : ℕ} [NeZero c]
    (W : ClosedProductSimplex n c) (X : EuclideanSpace ℝ (Fin n × Fin c)) :
    closedProductReplicatorOp W (productTangentProjAmbient n c X) =
      closedProductReplicatorOp W X := by
  ext i j
  change (closedReplicatorOp (W i) (tangentSimplexProj c (rowSlice n c i X)).1).1 j =
    (closedReplicatorOp (W i) (rowSlice n c i X)).1 j
  rw [closedReplicatorOp_tangentSimplexProj]

theorem closedProductReplicatorOp_productTangentProj {n c : ℕ} [NeZero c]
    (W : ClosedProductSimplex n c) (X : EuclideanSpace ℝ (Fin n × Fin c)) :
    closedProductReplicatorOp W (productTangentProj n c X).toAmbient =
      closedProductReplicatorOp W X :=
  closedProductReplicatorOp_productTangentProjAmbient W X

@[simp] theorem productReplicatorOp_productTangentProjAmbient {n c : ℕ} [NeZero c]
    (W : ProductSimplex n c) (X : EuclideanSpace ℝ (Fin n × Fin c)) :
    productReplicatorOp W (productTangentProjAmbient n c X) = productReplicatorOp W X := by
  simpa only [closedProductReplicatorOp_ofOpen] using
    closedProductReplicatorOp_productTangentProjAmbient (ClosedProductSimplex.ofOpen W) X

theorem productReplicatorOp_productTangentProj {n c : ℕ} [NeZero c]
    (W : ProductSimplex n c) (X : EuclideanSpace ℝ (Fin n × Fin c)) :
    productReplicatorOp W (productTangentProj n c X).toAmbient = productReplicatorOp W X :=
  productReplicatorOp_productTangentProjAmbient W X

theorem ker_productReplicatorOpCLM (n c : ℕ) [NeZero c] (W : ProductSimplex n c) :
    LinearMap.ker (productReplicatorOpCLM W).toLinearMap =
      ⨅ i : Fin n, (Submodule.span ℝ {barycenterVec c}).comap (rowSlice n c i).toLinearMap := by
  ext X
  simp only [LinearMap.mem_ker, Submodule.mem_iInf, Submodule.mem_comap,
    ContinuousLinearMap.coe_coe, productReplicatorOpCLM_apply]
  rw [show (productReplicatorOp W X = 0) ↔ ∀ i : Fin n, replicatorOp (W i) (rowSlice n c i X) = 0
    from ⟨fun h i ↦ congrArg (fun V : TangentProductSimplex n c ↦ V i) h,
      fun h ↦ PiLp.ext h⟩]
  refine forall_congr' fun i ↦ ?_
  rw [← ker_replicatorOpCLM c (W i), LinearMap.mem_ker]; rfl

theorem surjective_productReplicatorOp (n c : ℕ) (W : ProductSimplex n c) :
    Function.Surjective (productReplicatorOp W) := fun V ↦ by
  refine ⟨WithLp.toLp 2 fun ij ↦ (V ij.1).1 ij.2 / W ij.1 ij.2, ?_⟩
  ext i j
  change (replicatorOp (W i) (WithLp.toLp 2 fun k ↦ (V i).1 k / W i k)).1 j = (V i).1 j
  rw [replicatorOp_apply]
  have hsum : ∑ k : Fin c, W i k * ((V i).1 k / W i k) = 0 := by
    have hterm : ∀ k : Fin c, W i k * ((V i).1 k / W i k) = (V i).1 k := fun k ↦
      mul_div_cancel₀ ((V i).1 k) (W.ne_zero i k)
    simp_rw [hterm, TangentSimplex.sum_coe]
  change W i j * ((V i).1 j / W i j - ∑ k : Fin c, W i k * ((V i).1 k / W i k)) = (V i).1 j
  rw [hsum, sub_zero, mul_div_cancel₀ _ (W.ne_zero i j)]

theorem range_productReplicatorOpCLM (n c : ℕ) (W : ProductSimplex n c) :
    LinearMap.range (productReplicatorOpCLM W).toLinearMap = ⊤ :=
  LinearMap.range_eq_top.mpr (surjective_productReplicatorOp n c W)

/-- Riesz duality between the product Fisher–Rao metric at `W` and the Frobenius inner product via
`productReplicatorOp W`. -/
theorem inner_productFisherRao_replicatorOp (n c : ℕ) [NeZero c] (W : ProductSimplex n c)
    (X : EuclideanSpace ℝ (Fin n × Fin c)) (V : TangentSpace 𝓘(ℝ, TangentProductSimplex n c) W) :
    @inner ℝ (TangentSpace 𝓘(ℝ, TangentProductSimplex n c) W) _ (productReplicatorOp W X) V =
      inner ℝ X (tangentSpaceCastModel 𝓘(ℝ, TangentProductSimplex n c) W V).toAmbient := by
  let U : TangentSpace 𝓘(ℝ, TangentProductSimplex n c) W := productReplicatorOp W X
  change inner ℝ U V = _; rw [productFisherRaoMetric_inner_eq_sum]
  have hrow : ∀ i : Fin n, @inner ℝ (TangentSpace 𝓘(ℝ, TangentSimplex c) (W i)) _ (U i) (V i) =
      inner ℝ (rowSlice n c i X) (V i).1 :=
    fun i ↦ inner_fisherRao_replicatorOp c (W i) (rowSlice n c i X) (V i)
  simp_rw [hrow]; rw [PiLp.inner_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [RCLike.inner_apply, mul_comm]

/-- For any function `J : EuclideanSpace ℝ (Fin n × Fin c) → ℝ` with Fréchet derivative
`innerSL ℝ G` at `W.val`, its product Fisher–Rao Riemannian gradient on `ProductSimplex n c` at `W`
equals `productReplicatorOp W G`. -/
theorem mgradient_eq_productReplicatorOp_of_hasFDerivAt (n c : ℕ) [NeZero c]
    {J : EuclideanSpace ℝ (Fin n × Fin c) → ℝ} {G : EuclideanSpace ℝ (Fin n × Fin c)}
    {W : ProductSimplex n c} (hJ : HasFDerivAt J (innerSL ℝ G) W.val) :
    TauCeti.Manifold.mgradient 𝓘(ℝ, TangentProductSimplex n c)
        (fun W' : ProductSimplex n c ↦ J W'.val) W = productReplicatorOp W G := by
  refine (TauCeti.Manifold.eq_mgradient_iff.mpr fun V ↦ ?_).symm
  have hval : MDifferentiableAt 𝓘(ℝ, TangentProductSimplex n c)
      𝓘(ℝ, EuclideanSpace ℝ (Fin n × Fin c)) ProductSimplex.val W :=
    (ProductSimplex.contMDiff_val n c 1).mdifferentiableAt one_ne_zero
  have hmf : mvfderiv 𝓘(ℝ, TangentProductSimplex n c)
      (fun W' : ProductSimplex n c ↦ J W'.val) W V =
      inner ℝ G (tangentSpaceCastModel 𝓘(ℝ, TangentProductSimplex n c) W V).toAmbient := by
    change mvfderiv 𝓘(ℝ, TangentProductSimplex n c) (J ∘ ProductSimplex.val) W V = _
    rw [TauCeti.mvfderiv_comp_apply_of_differentiableAt hJ.differentiableAt hval V,
      hJ.fderiv, mvfderiv_productSimplex_val]; rfl
  rw [hmf]; exact inner_productFisherRao_replicatorOp n c W G V

/-- For any function `J : EuclideanSpace ℝ (Fin n × Fin c) → ℝ` differentiable at `W.val`, its
product Fisher–Rao Riemannian gradient on `ProductSimplex n c` at `W` equals
`productReplicatorOp W (gradient J W.val)`. -/
theorem mgradient_eq_productReplicatorOp_gradient (n c : ℕ) [NeZero c]
    {J : EuclideanSpace ℝ (Fin n × Fin c) → ℝ} {W : ProductSimplex n c}
    (hJ : DifferentiableAt ℝ J W.val) :
    TauCeti.Manifold.mgradient 𝓘(ℝ, TangentProductSimplex n c)
        (fun W' : ProductSimplex n c ↦ J W'.val) W =
      productReplicatorOp W (gradient J W.val) :=
  mgradient_eq_productReplicatorOp_of_hasFDerivAt n c hJ.hasGradientAt.hasFDerivAt

/-- The product Fisher–Rao Riemannian gradient of `W' ↦ ⟪X, W'.val⟫` at `W` equals
`productReplicatorOp W X`. -/
theorem mgradient_inner_eq_productReplicatorOp (n c : ℕ) [NeZero c]
    (W : ProductSimplex n c) (X : EuclideanSpace ℝ (Fin n × Fin c)) :
    TauCeti.Manifold.mgradient 𝓘(ℝ, TangentProductSimplex n c)
        (fun W' : ProductSimplex n c ↦ inner ℝ X W'.val) W = productReplicatorOp W X :=
  mgradient_eq_productReplicatorOp_of_hasFDerivAt n c (innerSL ℝ X).hasFDerivAt

theorem norm_productFisherRao_replicatorOp_le (n c : ℕ) [NeZero c]
    (W : ProductSimplex n c) (X : EuclideanSpace ℝ (Fin n × Fin c)) :
    @norm (TangentSpace 𝓘(ℝ, TangentProductSimplex n c) W) _ (productReplicatorOp W X) ≤ ‖X‖ := by
  let U : TangentSpace 𝓘(ℝ, TangentProductSimplex n c) W := productReplicatorOp W X
  have hsq : ‖U‖ ^ 2 ≤ ‖X‖ ^ 2 := by
    rw [productFisherRaoMetric_norm_sq_eq_sum, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    let ui : TangentSpace 𝓘(ℝ, TangentSimplex c) (W i) := replicatorOp (W i) (rowSlice n c i X)
    have hsq_i : ‖ui‖ ^ 2 ≤ ‖rowSlice n c i X‖ ^ 2 := by
      rw [sq_le_sq, abs_of_nonneg (norm_nonneg ui), abs_of_nonneg (norm_nonneg _)]
      exact norm_fisherRao_replicatorOp_le c (W i) (rowSlice n c i X)
    rwa [EuclideanSpace.norm_sq_eq] at hsq_i
  nlinarith [norm_nonneg U, norm_nonneg X]

theorem norm_closedProductReplicatorOp_le {n c : ℕ} (W : ClosedProductSimplex n c)
    (X : EuclideanSpace ℝ (Fin n × Fin c)) : ‖closedProductReplicatorOp W X‖ ≤ ‖X‖ := by
  have hsq : ‖closedProductReplicatorOp W X‖ ^ 2 ≤ ‖X‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    change ‖(closedReplicatorOp (W i) (rowSlice n c i X)).1‖ ^ 2 ≤ ∑ j : Fin c, ‖X (i, j)‖ ^ 2
    exact (by
      rw [sq_le_sq, abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
      exact norm_closedReplicatorOp_le (W i) (rowSlice n c i X) :
        ‖(closedReplicatorOp (W i) (rowSlice n c i X)).1‖ ^ 2 ≤ ‖rowSlice n c i X‖ ^ 2).trans
      (EuclideanSpace.norm_sq_eq _).le
  nlinarith [norm_nonneg (closedProductReplicatorOp W X), norm_nonneg X]

theorem norm_closedProductReplicatorOp_le_proj (n c : ℕ) [NeZero c]
    (W : ClosedProductSimplex n c) (X : EuclideanSpace ℝ (Fin n × Fin c)) :
    ‖closedProductReplicatorOp W X‖ ≤ ‖productTangentProj n c X‖ := by
  rw [← closedProductReplicatorOp_productTangentProj W X]
  exact (norm_closedProductReplicatorOp_le W (productTangentProj n c X).toAmbient).trans_eq
    (TangentProductSimplex.norm_toAmbient _)

theorem norm_productReplicatorOp_le {n c : ℕ} (W : ProductSimplex n c)
    (X : EuclideanSpace ℝ (Fin n × Fin c)) : ‖productReplicatorOp W X‖ ≤ ‖X‖ := by
  simpa only [closedProductReplicatorOp_ofOpen] using
    norm_closedProductReplicatorOp_le (ClosedProductSimplex.ofOpen W) X

theorem norm_productReplicatorOp_le_proj (n c : ℕ) [NeZero c]
    (W : ProductSimplex n c) (X : EuclideanSpace ℝ (Fin n × Fin c)) :
    ‖productReplicatorOp W X‖ ≤ ‖productTangentProj n c X‖ := by
  simpa only [closedProductReplicatorOp_ofOpen] using
    norm_closedProductReplicatorOp_le_proj n c (ClosedProductSimplex.ofOpen W) X

theorem norm_toAmbient_productReplicatorOp_le {n c : ℕ} (W : ProductSimplex n c)
    (X : EuclideanSpace ℝ (Fin n × Fin c)) : ‖(productReplicatorOp W X).toAmbient‖ ≤ ‖X‖ := by
  rw [TangentProductSimplex.norm_toAmbient]; exact norm_productReplicatorOp_le W X

theorem norm_closedProductReplicatorOp_sub_le {n c : ℕ}
    (W₁ W₂ : ClosedProductSimplex n c) (X : EuclideanSpace ℝ (Fin n × Fin c)) :
    ‖closedProductReplicatorOp W₁ X - closedProductReplicatorOp W₂ X‖ ≤
      3 * ‖X‖ * ‖W₁.val - W₂.val‖ := by
  have hsq : ‖closedProductReplicatorOp W₁ X - closedProductReplicatorOp W₂ X‖ ^ 2 ≤
      (3 * ‖X‖ * ‖W₁.val - W₂.val‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    have hrow : ∀ i : Fin n,
        ‖(closedProductReplicatorOp W₁ X - closedProductReplicatorOp W₂ X) i‖ ^ 2 ≤
          9 * ‖rowSlice n c i X‖ ^ 2 * ‖(W₁ i).val - (W₂ i).val‖ ^ 2 := fun i ↦ by
      have hsub := norm_closedReplicatorOp_sub_le (W₁ i) (W₂ i) (rowSlice n c i X)
      have hsq_i : ‖(closedReplicatorOp (W₁ i) (rowSlice n c i X) -
            closedReplicatorOp (W₂ i) (rowSlice n c i X) : TangentSimplex c).1‖ ^ 2 ≤
          (3 * ‖rowSlice n c i X‖ * ‖(W₁ i).val - (W₂ i).val‖) ^ 2 := by
        rw [sq_le_sq, abs_of_nonneg (norm_nonneg _),
          abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) (norm_nonneg _))]
        exact hsub
      change ‖(closedReplicatorOp (W₁ i) (rowSlice n c i X) -
          closedReplicatorOp (W₂ i) (rowSlice n c i X) : TangentSimplex c).1‖ ^ 2 ≤ _
      exact hsq_i.trans_eq (by ring)
    calc ∑ i : Fin n, ‖(closedProductReplicatorOp W₁ X - closedProductReplicatorOp W₂ X) i‖ ^ 2
        ≤ ∑ i : Fin n, 9 * ‖rowSlice n c i X‖ ^ 2 * ‖(W₁ i).val - (W₂ i).val‖ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ hrow i
      _ ≤ ∑ i : Fin n, 9 * ‖X‖ ^ 2 * ‖(W₁ i).val - (W₂ i).val‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hxi : ‖rowSlice n c i X‖ ^ 2 ≤ ‖X‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
            exact Finset.single_le_sum (f := fun k : Fin n ↦ ∑ j : Fin c, ‖X (k, j)‖ ^ 2)
              (fun k _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
          gcongr
      _ = 9 * ‖X‖ ^ 2 * ∑ i : Fin n, ‖(W₁ i).val - (W₂ i).val‖ ^ 2 := by
          rw [← Finset.mul_sum]
      _ = (3 * ‖X‖ * ‖W₁.val - W₂.val‖) ^ 2 := by
          have hterm : ∀ i : Fin n,
              ‖(W₁ i).val - (W₂ i).val‖ ^ 2 = ∑ j : Fin c, ‖(W₁.val - W₂.val) (i, j)‖ ^ 2 :=
            fun i ↦ by rw [EuclideanSpace.norm_sq_eq]; rfl
          have hw : ∑ i : Fin n, ‖(W₁ i).val - (W₂ i).val‖ ^ 2 = ‖W₁.val - W₂.val‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq (W₁.val - W₂.val), Fintype.sum_prod_type]
            exact Finset.sum_congr rfl fun i _ ↦ hterm i
          rw [hw]; ring
  nlinarith [norm_nonneg (closedProductReplicatorOp W₁ X - closedProductReplicatorOp W₂ X),
    mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (norm_nonneg X))
      (norm_nonneg (W₁.val - W₂.val))]

private theorem neZero_of_openSimplex {c : ℕ} (p : OpenSimplex c) : NeZero c :=
  ⟨fun h ↦ by subst h; have hs := p.sum_eq_one; simp at hs⟩

private theorem hasFDerivAt_coe_simplexExp_pub {c : ℕ} (p : OpenSimplex c)
    (v : EuclideanSpace ℝ (Fin c)) : HasFDerivAt
    (fun u : EuclideanSpace ℝ (Fin c) ↦ (simplexExp p u).val)
    ((TangentSimplex c).subtypeL.comp (replicatorOpCLM (simplexExp p v))) v := by
  have hc : NeZero c := neZero_of_openSimplex p
  have hcmd : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin c)) 𝓘(ℝ, TangentSimplex c) 1
      (fun u : EuclideanSpace ℝ (Fin c) ↦ simplexExp p u) :=
    ((contMDiff_simplexExp p 1).comp (tangentSimplexProj c).contDiff.contMDiff).congr
      fun u ↦ (simplexExp_tangentSimplexProj p u).symm
  refine (((contMDiff_openSimplex_iff.mp hcmd).contDiff.differentiable one_ne_zero)
    v).hasFDerivAt.congr_fderiv ?_
  ext w j; exact congrArg (fun x : EuclideanSpace ℝ (Fin c) ↦ x j) (fderiv_coe_simplexExp p v w)

theorem hasFDerivAt_coe_productExp {n c : ℕ} (W : ProductSimplex n c)
    (V : EuclideanSpace ℝ (Fin n × Fin c)) : HasFDerivAt
    (fun Z : EuclideanSpace ℝ (Fin n × Fin c) ↦ (productExp W Z).val)
    ((TangentProductSimplex.toAmbientCLM n c).comp (productReplicatorOpCLM (productExp W V)))
    V := by
  refine ((toProdEuclideanEquiv n c).symm.hasFDerivAt.comp V (hasFDerivAt_pi.mpr fun ij ↦
    (coordProj c ij.2).hasFDerivAt.comp V ((hasFDerivAt_coe_simplexExp_pub (W ij.1)
      (rowSlice n c ij.1 V)).comp V (rowSlice n c ij.1).hasFDerivAt))).congr_fderiv ?_
  ext U ⟨i, j⟩; rfl

theorem fderiv_coe_productExp {n c : ℕ} (W : ProductSimplex n c)
    (V U : EuclideanSpace ℝ (Fin n × Fin c)) :
    fderiv ℝ (fun Z : EuclideanSpace ℝ (Fin n × Fin c) ↦ (productExp W Z).val) V U =
      (productReplicatorOp (productExp W V) U).toAmbient := by
  rw [(hasFDerivAt_coe_productExp W V).fderiv]; rfl

theorem lipschitzWith_coe_productExp {n c : ℕ} (W : ProductSimplex n c) :
    LipschitzWith 1 (fun V : EuclideanSpace ℝ (Fin n × Fin c) ↦ (productExp W V).val) := by
  refine lipschitzWith_of_nnNorm_fderiv_le
    (fun V ↦ (hasFDerivAt_coe_productExp W V).differentiableAt) fun V ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one,
    ContinuousLinearMap.opNorm_le_iff zero_le_one]
  intro U; rw [one_mul, fderiv_coe_productExp]
  exact norm_toAmbient_productReplicatorOp_le (productExp W V) U

/-- Differential of `productExp W` on the ambient space `EuclideanSpace ℝ (Fin n × Fin c)` equals
the product replicator operator at `productExp W Z`. -/
theorem mfderiv_productExp_apply {n c : ℕ} [NeZero c] (W : ProductSimplex n c)
    (Z U : EuclideanSpace ℝ (Fin n × Fin c)) :
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n × Fin c)) 𝓘(ℝ, TangentProductSimplex n c)
      (productExp W) Z ((NormedSpace.fromTangentSpace Z).symm U) =
      productReplicatorOp (productExp W Z) U := by
  let V : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n × Fin c)) Z :=
    (NormedSpace.fromTangentSpace Z).symm U
  have hcomp : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n × Fin c))
      𝓘(ℝ, EuclideanSpace ℝ (Fin n × Fin c)) (ProductSimplex.val ∘ productExp W) Z V =
      (TangentProductSimplex.toAmbientCLM n c)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n × Fin c)) 𝓘(ℝ, TangentProductSimplex n c)
          (productExp W) Z V) := by
    rw [mfderiv_comp Z ((ProductSimplex.contMDiff_val n c 1).mdifferentiableAt one_ne_zero)
      (mdifferentiableAt_productSimplex_val_iff.mpr
        (hasFDerivAt_coe_productExp W Z).differentiableAt.mdifferentiableAt),
      ContinuousLinearMap.comp_apply, mfderiv_productSimplex_val]; rfl
  have hfderiv : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n × Fin c))
      𝓘(ℝ, EuclideanSpace ℝ (Fin n × Fin c)) (ProductSimplex.val ∘ productExp W) Z V =
      (NormedSpace.fromTangentSpace ((ProductSimplex.val ∘ productExp W) Z)).symm
        (fderiv ℝ (fun Z' ↦ (productExp W Z').val) Z U) := by rw [mfderiv_eq_fderiv]; simp [V]; rfl
  exact TangentProductSimplex.toAmbientCLM_injective n c
    (by have heq := hcomp.symm.trans hfderiv; rw [fderiv_coe_productExp] at heq; exact heq)

/-- Differential of the product exponential lifting `V ↦ productExp W V.toAmbient` on
`TangentProductSimplex n c` equals `productReplicatorOp (productExp W V.toAmbient) U.toAmbient`. -/
theorem mfderiv_productExp_tangent_apply {n c : ℕ} [NeZero c] (W : ProductSimplex n c)
    (V U : TangentProductSimplex n c) :
    mfderiv 𝓘(ℝ, TangentProductSimplex n c) 𝓘(ℝ, TangentProductSimplex n c)
      (fun Z : TangentProductSimplex n c ↦ productExp W Z.toAmbient) V
      ((NormedSpace.fromTangentSpace V).symm U) =
      productReplicatorOp (productExp W V.toAmbient) U.toAmbient := by
  have hexp : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n × Fin c))
      𝓘(ℝ, TangentProductSimplex n c) (productExp W) V.toAmbient :=
    mdifferentiableAt_productSimplex_val_iff.mpr
      (hasFDerivAt_coe_productExp W V.toAmbient).differentiableAt.mdifferentiableAt
  have hsub : MDifferentiableAt 𝓘(ℝ, TangentProductSimplex n c)
      𝓘(ℝ, EuclideanSpace ℝ (Fin n × Fin c)) (TangentProductSimplex.toAmbientCLM n c) V :=
    (TangentProductSimplex.toAmbientCLM n c).contDiff.contMDiff.mdifferentiable one_ne_zero V
  have hcomp := mfderiv_comp V hexp hsub
  have happ := congrArg (fun L ↦ L ((NormedSpace.fromTangentSpace V).symm U)) hcomp
  rw [ContinuousLinearMap.comp_apply, mfderiv_eq_fderiv] at happ
  have hfsub : fderiv ℝ (TangentProductSimplex.toAmbient :
        TangentProductSimplex n c → EuclideanSpace ℝ (Fin n × Fin c)) V =
      TangentProductSimplex.toAmbientCLM n c := (TangentProductSimplex.toAmbientCLM n c).fderiv
  rw [hfsub] at happ
  exact happ.trans (mfderiv_productExp_apply W V.toAmbient U.toAmbient)

theorem lipschitzWith_productExp (n c : ℕ) [NeZero c] (W : ProductSimplex n c) :
    LipschitzWith 1 (productExp W) := by
  have hcmd : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n × Fin c))
      𝓘(ℝ, TangentProductSimplex n c) 1 (productExp W) :=
    ((contMDiff_productExp W 1).comp (productTangentProj n c).contDiff.contMDiff).congr
      fun Z ↦ (productExp_productTangentProj W Z).symm
  intro A B; rw [ENNReal.coe_one]
  refine (TauCeti.IsRiemannianManifold.edist_le_of_norm_mfderiv_le
      (I := 𝓘(ℝ, TangentProductSimplex n c)) (f := productExp W)
      (a := A) (b := B) (C := ‖B - A‖) (fun Z _ ↦ hcmd Z) fun Z _ ↦ by
        change ‖mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n × Fin c)) 𝓘(ℝ, TangentProductSimplex n c)
          (productExp W) Z ((NormedSpace.fromTangentSpace Z).symm (B - A))‖ ≤ ‖B - A‖
        rw [mfderiv_productExp_apply]
        exact norm_productFisherRao_replicatorOp_le n c (productExp W Z) (B - A)).trans_eq
    (by rw [one_mul, edist_dist, dist_eq_norm, norm_sub_rev])

end ProductReplicatorOperator

section Examples

example :
    let w₀ : OpenSimplex 2 :=
      { val := WithLp.toLp 2 ![(1 / 3 : ℝ), 2 / 3]
        sum_eq_one' := by
          change ∑ j : Fin 2, ![(1 / 3 : ℝ), 2 / 3] j = 1; rw [Fin.sum_univ_two]; norm_num
        pos' := fun j ↦ by fin_cases j <;> norm_num }
    let W : ProductSimplex 2 2 := ⟨Fin.cases w₀ (fun _ ↦ barycenterSimplex 2)⟩
    let u0 : TangentSimplex 2 := ⟨WithLp.toLp 2 ![(1 : ℝ), -1], by
      rw [mem_tangentSimplex_iff]; change ∑ j : Fin 2, ![(1 : ℝ), -1] j = 0
      rw [Fin.sum_univ_two]; norm_num⟩
    let U : TangentSpace 𝓘(ℝ, TangentProductSimplex 2 2) W := WithLp.toLp 2 ![u0, u0]
    inner ℝ U U = (17 / 2 : ℝ) := by
  intro w₀ W u0 U
  have hU : tangentSpaceCastModel 𝓘(ℝ, TangentProductSimplex 2 2) W U =
      WithLp.toLp 2 ![u0, u0] := rfl
  rw [productFisherRaoMetric_inner]; change ∑ i : Fin 2, ∑ j : Fin 2,
    ((tangentSpaceCastModel 𝓘(ℝ, TangentProductSimplex 2 2) W U) i).1 j *
      ((tangentSpaceCastModel 𝓘(ℝ, TangentProductSimplex 2 2) W U) i).1 j / W i j = 17 / 2
  rw [hU, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  have hw00 : w₀ 0 = 1 / 3 := rfl
  have hw01 : w₀ (Fin.succ 0) = 2 / 3 := rfl
  simp only [W, ProductSimplex.coe_mk, Fin.cases_zero,
    show (1 : Fin 2) = Fin.succ 0 from rfl, Fin.cases_succ, barycenterSimplex_apply, u0]
  rw [hw00, hw01]
  norm_num

end Examples

end PaperLib.InformationGeometry
