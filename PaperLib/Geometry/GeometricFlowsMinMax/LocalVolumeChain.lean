/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.GeometricFlowsMinMax.CovFormLaplacian
public import PaperLib.Geometry.GeometricFlowsMinMax.LocalBishopGromov
public import PaperLib.Geometry.GeometricFlowsMinMax.MetricLimit
public import PaperLib.Geometry.RiemannianMetric.DistanceVolume
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Restriction
public import TauCeti.Geometry.Manifold.Riemannian.Restriction.Distance

import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Compact
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.HopfRinow
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Metric Curvature Norms, Bundled-Metric Doubling, and Subball Volume Chains

Establishes metric-indexed Riemann and Ricci curvature norms, constant and parabolic rescaling
identities, metric balls and ball volumes, bundled-metric local-ball Bishop–Gromov volume doubling
on compact boundaryless smooth manifolds without assuming connectedness (`PreconnectedSpace M`),
and the chain-of-balls subball volume lower-bound transfer on interior subballs
`B_g(x₀', s) ⊆ B_g(x₀, r₀)`.

## Mathematical overview

1. **Curvature norms and parabolic rescaling**: Defines `metricRiemannCLM`, `metricRiemannNormSq`,
   `metricRiemannNorm`, `metricRicciNorm`, `metricAbsScalarCurvature`, and `metricGradScalarNorm`,
   establishes their constant and parabolic rescaling laws (`g ↦ r⁻² g`), and proves the
   Cauchy–Schwarz contraction bounds `|Ric_g(w, w)| ≤ |Ric_g|_g ‖w‖_g²` and
   `|Ric_g|²_g ≤ (dim E) |Rm_g|²_g`.
2. **Metric balls and volumes**: Defines `metricBall` and `metricBallVolume`, proving exact
   transformation laws under constant and parabolic metric rescaling.
3. **Bundled-metric local doubling without connectedness**: On any compact boundaryless smooth
   manifold `M`, passing to the clopen connected component `U = {y | g.edist p y < ⊤}` as an open
   submanifold `Opens M` identifies `g.edist p` and `g.volume` on `U` with those of the complete
   connected Riemannian manifold `(U, g|_U)`, yielding local ball volume doubling for
   `{y : M | g.edist p y < ENNReal.ofReal R}` (`0 < r ≤ R ≤ R₀`).
4. **Chain-of-balls subball volume lower bound**: When curvature is controlled only on `B_g(x₀, r₀)`
   and `Vol_g(B_g(x₀, r₀)) ≥ v₀ r₀ⁿ`, subdividing a minimizing geodesic from `x₀` to
   `x₀' ∈ B_g(x₀, (1 - β) r₀)` (`β ∈ (0, 1)`) in `connectedComponent x₀` into `N = ⌊2 / β⌋ + 1`
   equal steps of length `< β r₀ / 2` produces balls
   `B_g(p_k, β r₀ / 2) ⊆ B_g(p_{k+1}, β r₀) ⊆ B_g(x₀, r₀)` along which local Bishop–Gromov doubling
   transfers the volume lower bound step-by-step to `B_g(x₀', s)` for all `s ∈ (0, β r₀]`.

## Main declarations

- `TauCeti.Manifold.metricRiemannCLM`, `TauCeti.Manifold.metricRiemannNormSq`,
  `TauCeti.Manifold.metricRiemannNorm`, `TauCeti.Manifold.metricRicciNorm`,
  `TauCeti.Manifold.metricAbsScalarCurvature`, `TauCeti.Manifold.metricGradScalarNorm`
- `TauCeti.Manifold.abs_ricciTensor_le_norm_mul_norm_sq`,
  `TauCeti.Manifold.ricciNormSq_le_finrank_mul_riemannNormSq`,
  `TauCeti.Manifold.abs_metricRicciCLM_le_sqrt_metricRicciNormSq`,
  `TauCeti.Manifold.metricRicciNormSq_le_finrank_mul_metricRiemannNormSq`
- `TauCeti.Manifold.metricBall`, `TauCeti.Manifold.metricBallVolume`
- `TauCeti.Manifold.metric_volume_ball_doubling_neg_of_ball`,
  `TauCeti.Manifold.metric_volume_ball_doubling_of_riemannNorm_le`
- `TauCeti.Manifold.subballVolumeChainConst`,
  `TauCeti.Manifold.ball_volume_lower_bound_on_subballs`,
  `TauCeti.Manifold.ball_volume_lower_bound_on_subballs_of_riemannNorm_le`
- `TauCeti.Manifold.localVolumeChain_euclideanSpace_witness`
-/

@[expose] public section
noncomputable section

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Module Set
  TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Manifold Matrix NNReal RealInnerProductSpace
  TauCeti Topology

namespace TauCeti.Manifold

/-! ### 1. Curvature Norms, Scaling Laws, and Ricci-by-Riemann Contraction Bounds -/

section CurvatureNormInequalities

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

section InstalledMetric

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Pointwise evaluation bound for the Ricci tensor: `|Ric(u, v)| ≤ |Ric| · ‖u‖ · ‖v‖`. -/
theorem abs_ricciTensor_le_norm_mul_norm (x : M) (u v : TangentSpace I x) :
    |(leviCivitaConnection I M).ricciTensor x u v| ≤
      Real.sqrt (bilinTensorNormSq I M (ricciTensorCLM I M x)) * (‖u‖ * ‖v‖) := by
  have h := abs_evalCov_le_covFormNorm_mul_prod I M 1 (ricciTensorCLM I M x) ![u, v]
  have hev : evalCov I M 1 (ricciTensorCLM I M x) ![u, v] =
      (leviCivitaConnection I M).ricciTensor x u v := by
    rw [evalCov_succ, evalCov_zero]
    exact ricciTensorCLM_apply I M x u v
  have hprod : (∏ j : Fin 2, ‖![u, v] j‖) = ‖u‖ * ‖v‖ := by simp [Fin.prod_univ_two]
  rw [hev, hprod, covFormNorm_def, covFormNormSq_one_eq_bilinTensorNormSq] at h
  exact h

/-- Quadratic evaluation bound for the Ricci tensor: `|Ric(w, w)| ≤ |Ric| · ‖w‖²`. -/
theorem abs_ricciTensor_le_norm_mul_norm_sq (x : M) (w : TangentSpace I x) :
    |(leviCivitaConnection I M).ricciTensor x w w| ≤
      Real.sqrt (bilinTensorNormSq I M (ricciTensorCLM I M x)) * ‖w‖ ^ 2 := by
  simpa only [sq] using abs_ricciTensor_le_norm_mul_norm (I := I) x w w

/-- Cauchy–Schwarz contraction bound `|Ric|² ≤ (dim E) · |Rm|²` between the squared Frobenius
norms of the Ricci `(0, 2)`-tensor and the full `(0, 4)`-Riemann curvature tensor. -/
theorem ricciNormSq_le_finrank_mul_riemannNormSq (x : M) :
    bilinTensorNormSq I M (ricciTensorCLM I M x) ≤
      (Module.finrank ℝ E : ℝ) * covFormNormSq I M 3 (riemannTensorCLM I M x) := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hcard : Fintype.card (Fin (Module.finrank ℝ (TangentSpace I x))) =
      Module.finrank ℝ E := by
    rw [Fintype.card_fin, TauCeti.finrank_tangentSpace (I := I) x]
  have hRic : bilinTensorNormSq I M (ricciTensorCLM I M x) =
      ∑ i, ∑ j, ((leviCivitaConnection I M).ricciTensor x (b i) (b j)) ^ 2 := by
    rw [bilinTensorNormSq_def, bilinTensorInner_eq_sum I M b]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ricciTensorCLM_apply, sq]
  have hRm : covFormNormSq I M 3 (riemannTensorCLM I M x) =
      ∑ k, ∑ i, ∑ j, ∑ l,
        ⟪(leviCivitaConnection I M).curvatureTensor x (b k) (b i) (b j), b l⟫_ℝ ^ 2 := by
    rw [covFormNormSq_def, covFormInner_succ_eq_sum I M 2 b]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [covFormInner_succ_eq_sum I M 1 b]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [covFormInner_succ_eq_sum I M 0 b]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [covFormInner_zero_eq_sum I M b]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [riemannTensorCLM_apply, sq]
  rw [hRic, hRm]
  have hterm : ∀ i j,
      ((leviCivitaConnection I M).ricciTensor x (b i) (b j)) ^ 2 ≤
        (Module.finrank ℝ E : ℝ) *
          ∑ k, ⟪(leviCivitaConnection I M).curvatureTensor x (b k) (b i) (b j), b k⟫_ℝ ^ 2 := by
    intro i j
    rw [(leviCivitaConnection I M).ricciTensor_eq_sum_inner x b (b i) (b j)]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ ↦ (1 : ℝ))
      (fun k ↦ ⟪b k, (leviCivitaConnection I M).curvatureTensor x (b k) (b i) (b j)⟫_ℝ)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul,
      mul_one] at hcs
    exact hcs.trans_eq (congrArg _ (Finset.sum_congr rfl fun k _ ↦ by rw [real_inner_comm]))
  calc ∑ i, ∑ j, ((leviCivitaConnection I M).ricciTensor x (b i) (b j)) ^ 2
      ≤ ∑ i, ∑ j, (Module.finrank ℝ E : ℝ) *
          ∑ k, ⟪(leviCivitaConnection I M).curvatureTensor x (b k) (b i) (b j), b k⟫_ℝ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
    _ = (Module.finrank ℝ E : ℝ) *
          ∑ k, ∑ i, ∑ j,
            ⟪(leviCivitaConnection I M).curvatureTensor x (b k) (b i) (b j), b k⟫_ℝ ^ 2 := by
        simp_rw [← Finset.mul_sum]
        congr 1
        trans ∑ i, ∑ k, ∑ j,
            ⟪(leviCivitaConnection I M).curvatureTensor x (b k) (b i) (b j), b k⟫_ℝ ^ 2
        · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
        · exact Finset.sum_comm
    _ ≤ (Module.finrank ℝ E : ℝ) *
          ∑ k, ∑ i, ∑ j, ∑ l,
            ⟪(leviCivitaConnection I M).curvatureTensor x (b k) (b i) (b j), b l⟫_ℝ ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun i _ ↦
          Finset.sum_le_sum fun j _ ↦ Finset.single_le_sum
            (f := fun l ↦
              ⟪(leviCivitaConnection I M).curvatureTensor x (b k) (b i) (b j), b l⟫_ℝ ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)

/-- Pointwise bound `|Ric(w, w)| ≤ √(dim E) · |Rm| · ‖w‖²`. -/
theorem abs_ricciTensor_le_sqrt_finrank_mul_riemannNorm (x : M) (w : TangentSpace I x) :
    |(leviCivitaConnection I M).ricciTensor x w w| ≤
      Real.sqrt (Module.finrank ℝ E : ℝ) *
        Real.sqrt (covFormNormSq I M 3 (riemannTensorCLM I M x)) * ‖w‖ ^ 2 := by
  refine (abs_ricciTensor_le_norm_mul_norm_sq (I := I) x w).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
  exact Real.sqrt_le_sqrt (ricciNormSq_le_finrank_mul_riemannNormSq (I := I) x)

end InstalledMetric

/-- Metric-parameterized `(0, 4)`-Riemann curvature tensor `Rm_g` as a `CovForm I M 3 x`. -/
def metricRiemannCLM
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (x : M) :
    CovForm I M 3 x :=
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  riemannTensorCLM I M x

theorem metricRiemannCLM_def
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (x : M) :
    metricRiemannCLM g x =
      (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
       riemannTensorCLM I M x) := rfl

theorem evalCov_metricRiemannCLM
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {x : M} (v : Fin 4 → TangentSpace I x) :
    evalCov I M 3 (metricRiemannCLM g x) v =
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
      ⟪(leviCivitaConnection I M).curvatureTensor x (v 0) (v 1) (v 2), v 3⟫_ℝ := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  exact evalCov_riemannTensorCLM I M v

theorem contMDiff_metricRiemannCLM
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
    ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E 3)) ∞
      (covFormSection I M 3 (metricRiemannCLM g)) := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  exact contMDiff_riemannTensorCLM I M

/-- Constant rescaling scales `metricRiemannCLM` linearly by `c`: `Rm_{c g} = c Rm_g`. -/
theorem metricRiemannCLM_metricRescaleConst
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {c : ℝ} (hc : 0 < c) (x : M) :
    metricRiemannCLM (metricRescaleConst g hc) x = c • metricRiemannCLM g x := by
  refine covForm_ext I M 3 fun v ↦ ?_
  rw [evalCov_smul, evalCov_metricRiemannCLM, evalCov_metricRiemannCLM]
  have hcurv_eq :
      (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
          ⟨(metricRescaleConst g hc).toRiemannianMetric⟩;
        (leviCivitaConnection I M).curvatureTensor x) =
      (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩;
        (leviCivitaConnection I M).curvatureTensor x) := by
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y) :=
      Bundle.instIsContMDiffRiemannianBundle g
    exact CovariantDerivative.curvatureTensor_congr _ (fun _ hσ y ↦
      ContinuousLinearMap.ext fun w ↦
        leviCivitaConnection_metricRescaleConst_apply g hc
          (hσ.mdifferentiable (by simp) y) w) x
  have hcurv := congrArg (fun T ↦ T (v 0) (v 1) (v 2)) hcurv_eq
  dsimp only at hcurv ⊢
  have hinner_resc : ∀ a b : TangentSpace I x,
      (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
          ⟨(metricRescaleConst g hc).toRiemannianMetric⟩;
        ⟪a, b⟫_ℝ) = (metricRescaleConst g hc).inner x a b := fun _ _ ↦ rfl
  have hinner_g : ∀ a b : TangentSpace I x,
      (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩;
        ⟪a, b⟫_ℝ) = g.inner x a b := fun _ _ ↦ rfl
  rw [hinner_resc, hinner_g, hcurv, metricRescaleConst_inner]

/-- Squared Frobenius norm `|Rm_g|²_g` at `x : M`. -/
def metricRiemannNormSq
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (x : M) : ℝ :=
  metricCovFormNormSq g 3 (metricRiemannCLM g) x

/-- Frobenius norm `|Rm_g|_g` at `x : M`. -/
def metricRiemannNorm
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (x : M) : ℝ :=
  Real.sqrt (metricRiemannNormSq g x)

theorem metricRiemannNormSq_def
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (x : M) :
    metricRiemannNormSq g x = metricCovFormNormSq g 3 (metricRiemannCLM g) x := rfl

theorem metricRiemannNorm_def
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (x : M) :
    metricRiemannNorm g x = Real.sqrt (metricRiemannNormSq g x) := rfl

theorem metricRiemannNormSq_nonneg
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (x : M) :
    0 ≤ metricRiemannNormSq g x :=
  metricCovFormNormSq_nonneg g 3 (metricRiemannCLM g) x

theorem metricRiemannNorm_nonneg
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (x : M) :
    0 ≤ metricRiemannNorm g x :=
  Real.sqrt_nonneg _

@[simp]
theorem metricRiemannNorm_sq
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (x : M) :
    metricRiemannNorm g x ^ 2 = metricRiemannNormSq g x :=
  Real.sq_sqrt (metricRiemannNormSq_nonneg g x)

/-- Frobenius norm `|Ric_g|_g` at `x : M`. -/
def metricRicciNorm
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (x : M) : ℝ :=
  Real.sqrt (metricRicciNormSq g x)

theorem metricRicciNorm_def
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (x : M) :
    metricRicciNorm g x = Real.sqrt (metricRicciNormSq g x) := rfl

theorem metricRicciNorm_nonneg
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (x : M) :
    0 ≤ metricRicciNorm g x :=
  Real.sqrt_nonneg _

@[simp]
theorem metricRicciNorm_sq
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (x : M) :
    metricRicciNorm g x ^ 2 = metricRicciNormSq g x := by
  have hnn : 0 ≤ metricRicciNormSq g x := by
    simpa only [metricIteratedRicciNormSq_zero] using metricIteratedRicciNormSq_nonneg g 0 x
  exact Real.sq_sqrt hnn

/-- Absolute scalar curvature `|R(g)|` at `x : M`. -/
def metricAbsScalarCurvature
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (x : M) : ℝ :=
  |metricScalarCurvature g x|

theorem metricAbsScalarCurvature_def
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (x : M) :
    metricAbsScalarCurvature g x = |metricScalarCurvature g x| := rfl

theorem metricAbsScalarCurvature_nonneg
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (x : M) :
    0 ≤ metricAbsScalarCurvature g x :=
  abs_nonneg _

/-- Norm `|∇_g R_g|_g` of the gradient of scalar curvature at `x : M`. -/
def metricGradScalarNorm
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (x : M) : ℝ :=
  Real.sqrt (metricGradScalarNormSq g x)

theorem metricGradScalarNorm_def
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (x : M) :
    metricGradScalarNorm g x = Real.sqrt (metricGradScalarNormSq g x) := rfl

theorem metricGradScalarNorm_nonneg
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (x : M) :
    0 ≤ metricGradScalarNorm g x :=
  Real.sqrt_nonneg _

/-- Scaling of `|Rm_{c g}|_{c g} = c⁻¹ |Rm_g|_g` for `c > 0`. -/
theorem metricRiemannNorm_metricRescaleConst
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {c : ℝ} (hc : 0 < c) (x : M) :
    metricRiemannNorm (metricRescaleConst g hc) x = c⁻¹ * metricRiemannNorm g x := by
  have hfun : metricRiemannCLM (metricRescaleConst g hc) = fun y ↦ c • metricRiemannCLM g y :=
    funext fun y ↦ metricRiemannCLM_metricRescaleConst g hc y
  rw [metricRiemannNorm_def, metricRiemannNormSq_def, hfun,
    metricCovFormNormSq_metricRescaleConst g hc 3]
  have hsmul : metricCovFormNormSq g 3 (fun y ↦ c • metricRiemannCLM g y) x =
      c ^ 2 * metricCovFormNormSq g 3 (metricRiemannCLM g) x := by
    rw [metricCovFormNormSq_eq, metricCovFormNormSq_eq]
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
    exact covFormNormSq_smul I M 3 c (metricRiemannCLM g x)
  have hcoeff : (c⁻¹) ^ (3 + 1) * c ^ 2 = (c⁻¹) ^ 2 := by
    rw [inv_pow, show (3 + 1 : ℕ) = 2 + 2 by rfl, pow_add]; field_simp [hc.ne']
  rw [hsmul, ← mul_assoc, hcoeff, Real.sqrt_mul (sq_nonneg c⁻¹),
    Real.sqrt_sq (inv_pos.mpr hc).le]
  rfl

/-- Scaling of `|Ric_{c g}|_{c g} = c⁻¹ |Ric_g|_g` for `c > 0`. -/
theorem metricRicciNorm_metricRescaleConst
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {c : ℝ} (hc : 0 < c) (x : M) :
    metricRicciNorm (metricRescaleConst g hc) x = c⁻¹ * metricRicciNorm g x := by
  rw [metricRicciNorm_def, metricRicciNorm_def]
  have h0 := metricIteratedRicciNormSq_metricRescaleConst g hc 0 x
  simp only [metricIteratedRicciNormSq_zero, zero_add] at h0
  rw [h0, Real.sqrt_mul (sq_nonneg c⁻¹), Real.sqrt_sq (inv_pos.mpr hc).le]

/-- Scaling of `|R(c g)| = c⁻¹ |R(g)|` for `c > 0`. -/
theorem metricAbsScalarCurvature_metricRescaleConst
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {c : ℝ} (hc : 0 < c) (x : M) :
    metricAbsScalarCurvature (metricRescaleConst g hc) x =
      c⁻¹ * metricAbsScalarCurvature g x := by
  rw [metricAbsScalarCurvature_def, metricAbsScalarCurvature_def,
    metricScalarCurvature_metricRescaleConst g hc x, abs_mul, abs_of_pos (inv_pos.mpr hc)]

/-- Parabolic rescaling law `|Rm_{r⁻² g}|_{r⁻² g} = r ^ 2 * |Rm_g|_g` (`0 < r`). -/
theorem metricRiemannNorm_parabolicRescale
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {r : ℝ} (hr2 : 0 < (r ^ 2)⁻¹) (x : M) :
    metricRiemannNorm (metricRescaleConst g hr2) x = r ^ 2 * metricRiemannNorm g x := by
  rw [metricRiemannNorm_metricRescaleConst g hr2 x, inv_inv]

/-- Parabolic rescaling law `|Ric_{r⁻² g}|_{r⁻² g} = r ^ 2 * |Ric_g|_g` (`0 < r`). -/
theorem metricRicciNorm_parabolicRescale
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {r : ℝ} (hr2 : 0 < (r ^ 2)⁻¹) (x : M) :
    metricRicciNorm (metricRescaleConst g hr2) x = r ^ 2 * metricRicciNorm g x := by
  rw [metricRicciNorm_metricRescaleConst g hr2 x, inv_inv]

/-- Bundled-metric quadratic Ricci bound:
`|Ric_g(w, w)| ≤ √(metricRicciNormSq g x) · g_x(w, w)`. -/
theorem abs_metricRicciCLM_le_sqrt_metricRicciNormSq
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (x : M) (w : TangentSpace I x) :
    |metricRicciCLM g x w w| ≤ Real.sqrt (metricRicciNormSq g x) * g.inner x w w := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  have h := abs_ricciTensor_le_norm_mul_norm_sq (I := I) x w
  have hw : ‖w‖ ^ 2 = g.inner x w w := by rw [← real_inner_self_eq_norm_sq]; rfl
  have hclm : metricRicciCLM g x w w = (leviCivitaConnection I M).ricciTensor x w w := by
    rw [metricRicciCLM_eq_ricciTensorCLM g (fun _ _ _ ↦ rfl) x, ricciTensorCLM_apply]
  have hnsq : metricRicciNormSq g x = bilinTensorNormSq I M (ricciTensorCLM I M x) :=
    metricRicciNormSq_eq_bilinTensorNormSq g (fun _ _ _ ↦ rfl) x
  rwa [hclm, hnsq, ← hw]

/-- Bundled-metric contraction inequality:
`metricRicciNormSq g x ≤ (dim E) · metricRiemannNormSq g x`. -/
theorem metricRicciNormSq_le_finrank_mul_metricRiemannNormSq
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (x : M) :
    metricRicciNormSq g x ≤ (Module.finrank ℝ E : ℝ) * metricRiemannNormSq g x := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  have hnsq : metricRicciNormSq g x = bilinTensorNormSq I M (ricciTensorCLM I M x) :=
    metricRicciNormSq_eq_bilinTensorNormSq g (fun _ _ _ ↦ rfl) x
  rw [hnsq, metricRiemannNormSq_def, metricCovFormNormSq_eq, metricRiemannCLM_def]
  exact ricciNormSq_le_finrank_mul_riemannNormSq (I := I) x

/-- Pointwise bound `|Ric_g(w, w)| ≤ √(dim E) · |Rm_g|_g · g_x(w, w)`. -/
theorem abs_metricRicciCLM_le_sqrt_finrank_mul_metricRiemannNorm
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (x : M) (w : TangentSpace I x) :
    |metricRicciCLM g x w w| ≤
      Real.sqrt (Module.finrank ℝ E : ℝ) * metricRiemannNorm g x * g.inner x w w := by
  have hnn : 0 ≤ g.inner x w w := by
    by_cases hw : w = 0
    · subst hw; simp
    · exact (g.pos x w hw).le
  refine (abs_metricRicciCLM_le_sqrt_metricRicciNormSq g x w).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ hnn
  rw [metricRiemannNorm_def, ← Real.sqrt_mul (Nat.cast_nonneg _)]
  exact Real.sqrt_le_sqrt (metricRicciNormSq_le_finrank_mul_metricRiemannNormSq g x)

end CurvatureNormInequalities

/-! ### 2. Metric Balls and Ball Volumes -/

section BallsAndVolumes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- Geodesic metric ball `B(x, t, r) := B_{g(t)}(x, r)` at time `t`. -/
def metricBall
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (t : ℝ) (x : M) (r : ℝ) : Set M :=
  {y : M | (g t).edist x y < ENNReal.ofReal r}

theorem metricBall_def
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (t : ℝ) (x : M) (r : ℝ) :
    metricBall g t x r = {y : M | (g t).edist x y < ENNReal.ofReal r} := rfl

@[simp, grind =]
theorem mem_metricBall_iff
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {t : ℝ} {x y : M} {r : ℝ} :
    y ∈ metricBall g t x r ↔ (g t).edist x y < ENNReal.ofReal r := Iff.rfl

@[simp]
theorem metricBall_nonpos_eq_empty
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (t : ℝ) (x : M) {r : ℝ} (hr : r ≤ 0) :
    metricBall g t x r = ∅ := by
  ext y; simp [ENNReal.ofReal_eq_zero.mpr hr]

theorem mem_metricBall_self
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (t : ℝ) (x : M) {r : ℝ} (hr : 0 < r) :
    x ∈ metricBall g t x r := by
  simp [ENNReal.ofReal_pos.mpr hr]

theorem metricBall_subset_metricBall
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (t : ℝ) (x : M) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    metricBall g t x r₁ ⊆ metricBall g t x r₂ :=
  fun _ hy ↦ lt_of_lt_of_le hy (ENNReal.ofReal_le_ofReal hr)

theorem isOpen_metricBall
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (t : ℝ) (x : M) (r : ℝ) :
    IsOpen (metricBall g t x r) := by
  rw [isOpen_iff_mem_nhds]
  intro y hy
  rw [mem_metricBall_iff] at hy
  let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨(g t).toRiemannianMetric⟩
  have _ : IsContinuousRiemannianBundle E (fun z : M ↦ TangentSpace I z) :=
    Bundle.instIsContinuousRiemannianBundle (g t).toContinuousRiemannianMetric
  have hy_top : (g t).edist x y < ⊤ := hy.trans_le le_top
  have hd_lt : ((g t).edist x y).toReal < r := ENNReal.toReal_lt_of_lt_ofReal hy
  have hr_pos : 0 < r := lt_of_le_of_lt ENNReal.toReal_nonneg hd_lt
  let ε : ℝ := (r - ((g t).edist x y).toReal) / 2
  have hε : 0 < ENNReal.ofReal ε := ENNReal.ofReal_pos.mpr (by dsimp [ε]; linarith)
  filter_upwards [eventually_riemannianEDist_lt I y hε] with z hz
  change (g t).edist x z < ENNReal.ofReal r
  have hz' : (g t).edist y z < ENNReal.ofReal ε := by
    rw [Bundle.ContMDiffRiemannianMetric.edist_def]; exact hz
  have hxy_eq : (g t).edist x y = ENNReal.ofReal ((g t).edist x y).toReal :=
    (ENNReal.ofReal_toReal hy_top.ne).symm
  have hsum : (g t).edist x y + (g t).edist y z < ENNReal.ofReal r := by
    calc (g t).edist x y + (g t).edist y z
        ≤ ENNReal.ofReal ((g t).edist x y).toReal + ENNReal.ofReal ε := by
          rw [← hxy_eq]; exact add_le_add_right hz'.le _
      _ = ENNReal.ofReal (((g t).edist x y).toReal + ε) :=
          (ENNReal.ofReal_add ENNReal.toReal_nonneg (by dsimp [ε]; linarith)).symm
      _ < ENNReal.ofReal r :=
          (ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr (by dsimp [ε]; linarith)
  exact ((g t).edist_triangle x y z).trans_lt hsum

section RescaleBall

variable [IsManifold I ∞ M]

/-- Constant metric rescaling scales `edist` by `√c`. -/
theorem edist_metricRescaleConst
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {c : ℝ} (hc : 0 < c) (x y : M) :
    (metricRescaleConst g hc).edist x y = ENNReal.ofReal (Real.sqrt c) * g.edist x y := by
  have hsq : (Real.sqrt c) ^ 2 = c := Real.sq_sqrt hc.le
  refine le_antisymm ?_ ?_
  · refine Bundle.ContMDiffRiemannianMetric.edist_le_mul_of_forall_inner_le
      (Real.sqrt_pos.mpr hc) (fun z v ↦ ?_) x y
    rw [metricRescaleConst_inner, hsq]
  · refine Bundle.ContMDiffRiemannianMetric.mul_edist_le_of_forall_inner_le
      (Real.sqrt_nonneg c) (fun z v ↦ ?_) x y
    rw [metricRescaleConst_inner, hsq]

/-- Metric ball scaling under `metricRescaleConst`:
`B_{c g}(x, r) = B_g(x, r / √c)` for `c > 0`. -/
theorem metricBall_metricRescaleConst
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {c : ℝ} (hc : 0 < c) (t : ℝ) (x : M) (r : ℝ) :
    metricBall (fun τ ↦ metricRescaleConst (g τ) hc) t x r =
      metricBall g t x (r / Real.sqrt c) := by
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  ext y
  rw [mem_metricBall_iff, mem_metricBall_iff, edist_metricRescaleConst (g t) hc x y]
  by_cases hr : 0 < r
  · rw [show ENNReal.ofReal r = ENNReal.ofReal (Real.sqrt c) * ENNReal.ofReal (r / Real.sqrt c) by
      rw [← ENNReal.ofReal_mul hsc.le, mul_div_cancel₀ r hsc.ne']]
    rw [ENNReal.mul_lt_mul_iff_right (ENNReal.ofReal_pos.mpr hsc).ne' ENNReal.ofReal_ne_top]
  · have hr_le : r ≤ 0 := not_lt.mp hr
    have hr_div : r / Real.sqrt c ≤ 0 := div_nonpos_of_nonpos_of_nonneg hr_le hsc.le
    simp [ENNReal.ofReal_eq_zero.mpr hr_le, ENNReal.ofReal_eq_zero.mpr hr_div]

/-- Parabolic rescaling law for metric balls (`r_s > 0`):
`B_{r_s⁻² g}(x, r) = B_g(x, r_s * r)`. -/
theorem metricBall_parabolicRescale
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {t₀ r_s : ℝ} (hr_s : 0 < r_s) (hr2 : 0 < (r_s ^ 2)⁻¹) (τ : ℝ) (x : M) (r : ℝ) :
    metricBall (fun u ↦ metricRescaleConst (g (t₀ + r_s ^ 2 * u)) hr2) τ x r =
      metricBall g (t₀ + r_s ^ 2 * τ) x (r_s * r) := by
  have h1 := metricBall_metricRescaleConst (fun u ↦ g (t₀ + r_s ^ 2 * u)) hr2 τ x r
  have hsqrt : Real.sqrt (r_s ^ 2)⁻¹ = r_s⁻¹ := by rw [Real.sqrt_inv, Real.sqrt_sq hr_s.le]
  rw [hsqrt, div_inv_eq_mul, mul_comm r r_s] at h1
  exact h1

end RescaleBall

section Volume

variable [FiniteDimensional ℝ E] [MeasurableSpace M] [LindelofSpace M]

/-- Riemannian volume `|B(x, t, r)|_{g(t)}` of the metric ball `metricBall g t x r`. -/
def metricBallVolume
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (t : ℝ) (x : M) (r : ℝ) : ℝ :=
  ((g t).volume (metricBall g t x r)).toReal

theorem metricBallVolume_def
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (t : ℝ) (x : M) (r : ℝ) :
    metricBallVolume g t x r = ((g t).volume (metricBall g t x r)).toReal := rfl

theorem metricBallVolume_eq_real
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (t : ℝ) (x : M) (r : ℝ) :
    metricBallVolume g t x r = (g t).volume.real (metricBall g t x r) := rfl

theorem metricBallVolume_nonneg
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (t : ℝ) (x : M) (r : ℝ) :
    0 ≤ metricBallVolume g t x r :=
  ENNReal.toReal_nonneg

@[simp]
theorem metricBallVolume_nonpos
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (t : ℝ) (x : M) {r : ℝ} (hr : r ≤ 0) :
    metricBallVolume g t x r = 0 := by
  simp [metricBallVolume_def, metricBall_nonpos_eq_empty g t x hr]

variable [BorelSpace M] [IsManifold I ∞ M]

/-- Constant-rescaling law for `(metricRescaleConst g hc).volume`. -/
theorem volume_metricRescaleConst
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {c : ℝ} (hc : 0 < c) :
    (metricRescaleConst g hc).volume =
      ENNReal.ofReal (c ^ ((Module.finrank ℝ E : ℝ) / 2)) • g.volume := by
  have hrat : ∀ x : M, g.volumeRatio (metricRescaleConst g hc) x =
      c ^ ((Module.finrank ℝ E : ℝ) / 2) := fun x ↦
    le_antisymm
      (g.volumeRatio_le_rpow_of_forall_inner_le hc
        (fun z v ↦ by rw [metricRescaleConst_inner]) x)
      (g.rpow_le_volumeRatio_of_forall_inner_le hc.le
        (fun z v ↦ by rw [metricRescaleConst_inner]) x)
  rw [g.volume_eq_withDensity_volumeRatio (metricRescaleConst g hc)]
  simp_rw [hrat, withDensity_const]

/-- Scaling of metric ball volume under constant metric rescaling:
`|B_{c g}(x, r)|_{c g} = c^{n/2} |B_g(x, r / √c)|_g`. -/
theorem metricBallVolume_metricRescaleConst
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {c : ℝ} (hc : 0 < c) (t : ℝ) (x : M) (r : ℝ) :
    metricBallVolume (fun τ ↦ metricRescaleConst (g τ) hc) t x r =
      c ^ ((Module.finrank ℝ E : ℝ) / 2) * metricBallVolume g t x (r / Real.sqrt c) := by
  rw [metricBallVolume_def, metricBallVolume_def, metricBall_metricRescaleConst g hc t x r,
    volume_metricRescaleConst (g t) hc, smul_apply, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hc.le _)]

/-- Parabolic rescaling law for metric ball volume under `g_resc(τ) = r_s⁻² g(t₀ + r_s² τ)`:
`|B_{g_resc}(x, r)| = r_s⁻ⁿ |B_g(x, t₀ + r_s² τ, r_s * r)|` (`r_s > 0`). -/
theorem metricBallVolume_parabolicRescale
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {t₀ r_s : ℝ} (hr_s : 0 < r_s) (hr2 : 0 < (r_s ^ 2)⁻¹) (τ : ℝ) (x : M) (r : ℝ) :
    metricBallVolume (fun u ↦ metricRescaleConst (g (t₀ + r_s ^ 2 * u)) hr2) τ x r =
      r_s ^ (-(Module.finrank ℝ E : ℝ)) *
        metricBallVolume g (t₀ + r_s ^ 2 * τ) x (r_s * r) := by
  have h1 := metricBallVolume_metricRescaleConst (fun u ↦ g (t₀ + r_s ^ 2 * u)) hr2 τ x r
  have hsqrt : Real.sqrt (r_s ^ 2)⁻¹ = r_s⁻¹ := by rw [Real.sqrt_inv, Real.sqrt_sq hr_s.le]
  have hpow : ((r_s ^ 2)⁻¹ : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2) =
      r_s ^ (-(Module.finrank ℝ E : ℝ)) := by
    rw [← Real.rpow_natCast r_s 2, ← Real.rpow_neg hr_s.le, ← Real.rpow_mul hr_s.le]
    congr 1; ring
  rw [hsqrt, div_inv_eq_mul, mul_comm r r_s, hpow] at h1
  exact h1

end Volume

end BallsAndVolumes

/-! ### 3. Bundled-Metric Doubling on Compact Manifolds (Without Connectedness) -/

section BundledMetricDoubling

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]

omit [I.Boundaryless] [T2Space M] [CompactSpace M] in
private theorem riemannianVolume_open_eq_comap
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (U : Opens M) [LindelofSpace U] :
    let _ : RiemannianBundle (fun x : U ↦ TangentSpace I x) :=
      ⟨(g.restrictOpenTangentSpace U).toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E (fun x : U ↦ TangentSpace I x) :=
      Bundle.instIsContinuousRiemannianBundle
        (g.restrictOpenTangentSpace U).toContinuousRiemannianMetric
    TauCeti.riemannianVolume I U = g.volume.comap (Subtype.val : U → M) := by
  let _ : RiemannianBundle (fun x : U ↦ TangentSpace I x) :=
    ⟨(g.restrictOpenTangentSpace U).toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun x : U ↦ TangentSpace I x) :=
    Bundle.instIsContinuousRiemannianBundle
      (g.restrictOpenTangentSpace U).toContinuousRiemannianMetric
  have hisom :
      let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
      IsLocalRiemannianIsometry I I (Subtype.val : U → M) :=
    g.isLocalRiemannianIsometry_restrictOpenTangentSpace U
  have hemb : MeasurableEmbedding (Subtype.val : U → M) :=
    MeasurableEmbedding.subtype_coe U.isOpen.measurableSet
  dsimp only
  refine (TauCeti.eq_riemannianVolume_iff.mpr fun x ↦ ?_).symm
  obtain ⟨t, ht, hcover⟩ := LindelofSpace.elim_nhds_subcover
    (fun y : M ↦ (chartAt H y).source) fun y ↦ chart_source_mem_nhds H y
  have hcoverU : (⋃ α ∈ t, (Subtype.val : U → M) ⁻¹' (chartAt H α).source) = univ := by
    ext z
    simp only [mem_iUnion, mem_preimage, mem_univ, iff_true]
    have hz : (z : M) ∈ ⋃ α ∈ t, (chartAt H α).source := by rw [hcover]; exact mem_univ _
    simpa only [mem_iUnion] using hz
  refine Measure.ext_of_biUnion_eq_univ ht hcoverU fun α _ ↦ ?_
  ext s hs
  have hopen_α : MeasurableSet ((Subtype.val : U → M) ⁻¹' (chartAt H α).source) :=
    (chartAt H α).open_source.measurableSet.preimage measurable_subtype_coe
  have hopen_x : MeasurableSet (chartAt H x).source := (chartAt H x).open_source.measurableSet
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs,
    Measure.restrict_apply (hs.inter hopen_α)]
  set A : Set U := s ∩ (Subtype.val : U → M) ⁻¹' (chartAt H α).source ∩ (chartAt H x).source
  have hA : MeasurableSet A := (hs.inter hopen_α).inter hopen_x
  have hA_x : A ⊆ (chartAt H x).source := inter_subset_right
  have hA_α : MapsTo (Subtype.val : U → M) A (chartAt H α).source := fun _ hy ↦ hy.1.2
  change (g.volume.comap (Subtype.val : U → M)) A = _
  rw [hemb.comap_apply, g.volume_eq_riemannianVolume]
  let gR : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  let gC : IsContinuousRiemannianBundle E (fun y : M ↦ TangentSpace I y) :=
    Bundle.instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
  have him : (TauCeti.riemannianVolume I M) (Subtype.val '' A) =
      TauCeti.chartRiemannianVolume (I := I) α (Subtype.val '' A) :=
    TauCeti.riemannianVolume_apply_of_subset hA_α.image_subset
  rw [him]
  have hrhs : TauCeti.chartRiemannianVolume (I := I) x
      (s ∩ (Subtype.val : U → M) ⁻¹' (chartAt H α).source) =
      TauCeti.chartRiemannianVolume (I := I) x A := by
    conv_lhs => rw [← TauCeti.chartRiemannianVolume_restrict_source (I := I) x]
    rw [Measure.restrict_apply (hs.inter hopen_α)]
  rw [hrhs]
  exact TauCeti.chartRiemannianVolume_image_of_inner_mfderiv hA
    Subtype.val_injective.injOn hA_x hA_α
    (fun y _ v w ↦ hisom.inner_mfderiv y v w)

/-- Clopen connected component `{y : M | g.edist p y < ⊤}` as an open submanifold `Opens M`. -/
private def connCompOpens
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (p : M) : Opens M :=
  ⟨{y : M | g.edist p y < ⊤},
    (g.isClopen_setOf_edist_lt_top.2.preimage (continuous_const.prodMk continuous_id))⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] in
private theorem mem_connCompOpens_iff
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) {p y : M} :
    y ∈ connCompOpens g p ↔ y ∈ connectedComponent p :=
  g.edist_lt_top_iff_mem_connectedComponent

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] in
private theorem isCompact_connCompOpens
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (p : M) :
    CompactSpace (connCompOpens g p) := by
  refine isCompact_iff_compactSpace.mp ?_
  have heq : (connCompOpens g p : Set M) = connectedComponent p :=
    Set.ext fun _ ↦ mem_connCompOpens_iff g
  rw [heq]
  exact isClosed_connectedComponent.isCompact

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] in
private theorem isPreconnected_connCompOpens
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (p : M) :
    PreconnectedSpace (connCompOpens g p) := by
  have heq : (connCompOpens g p : Set M) = connectedComponent p :=
    Set.ext fun _ ↦ mem_connCompOpens_iff g
  refine ⟨?_⟩
  rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, image_univ, Subtype.range_coe, heq]
  exact isPreconnected_connectedComponent

omit [I.Boundaryless] [T2Space M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] in
private theorem isLindelof_connCompOpens
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (p : M) :
    LindelofSpace (connCompOpens g p) := by
  have : SecondCountableTopology H := I.secondCountableTopology
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  have : SecondCountableTopology (connCompOpens g p) :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  infer_instance

omit [FiniteDimensional ℝ E] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M]
  [LindelofSpace M] in
private theorem riemannianEDist_connCompOpens_eq
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (p : M) (x y : connCompOpens g p) :
    (let _ : RiemannianBundle (fun z : connCompOpens g p ↦ TangentSpace I z) :=
        ⟨(g.restrictOpenTangentSpace (connCompOpens g p)).toRiemannianMetric⟩;
      riemannianEDist I x y) = g.edist x.1 y.1 := by
  dsimp only
  have _ : T3Space M := inferInstance
  let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun z : M ↦ TangentSpace I z) :=
    Bundle.instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
  let _ : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  have _ : IsRiemannianManifold I M := ⟨fun _ _ ↦ rfl⟩
  have hx_cc : connectedComponent x.1 = connectedComponent p :=
    (connectedComponent_eq ((mem_connCompOpens_iff g).mp x.2)).symm
  have hy_cc : y.1 ∈ connectedComponent x.1 := by
    rw [hx_cc]; exact (mem_connCompOpens_iff g).mp y.2
  have hxy : edist (x : M) (y : M) < ⊤ := by
    rw [IsRiemannianManifold.out (I := I) (M := M)]
    exact (riemannianEDist_lt_top_iff_mem_connectedComponent I).mpr hy_cc
  have hsub : Metric.eball (x : M) ⊤ ⊆ (connCompOpens g p : Set M) := by
    intro z hz
    rw [Metric.mem_eball, edist_comm, IsRiemannianManifold.out (I := I) (M := M)] at hz
    have hz_cc := (riemannianEDist_lt_top_iff_mem_connectedComponent I).mp hz
    rw [hx_cc] at hz_cc
    exact (mem_connCompOpens_iff g).mpr hz_cc
  have heq :=
    TopologicalSpace.Opens.riemannianEDist_open_eq_edist_of_eball_subset (I := I) (M := M)
      (connCompOpens g p) x y hsub hxy
  have hinner_eq :
      (g.restrictOpenTangentSpace (connCompOpens g p)).toRiemannianMetric =
      (instRiemannianBundleOpen (connCompOpens g p)).g :=
    (Bundle.ContMDiffRiemannianMetric.restrictOpenTangentSpace_toRiemannianMetric g
      (connCompOpens g p)).trans (riemannianBundleOpen_g (connCompOpens g p)).symm
  have hrb_eq :
      (⟨(g.restrictOpenTangentSpace (connCompOpens g p)).toRiemannianMetric⟩ :
        RiemannianBundle (fun z : connCompOpens g p ↦ TangentSpace I z)) =
      instRiemannianBundleOpen (connCompOpens g p) := by
    have h1 : ∀ (a : RiemannianMetric (fun z : connCompOpens g p ↦ TangentSpace I z))
        (B : RiemannianBundle (fun z : connCompOpens g p ↦ TangentSpace I z)),
        a = B.g → ({ g := a } : RiemannianBundle _) = B := by
      rintro a ⟨b⟩ (rfl : a = b); rfl
    exact h1 _ _ hinner_eq
  have heq' :
      (let _ : RiemannianBundle (fun z : connCompOpens g p ↦ TangentSpace I z) :=
          ⟨(g.restrictOpenTangentSpace (connCompOpens g p)).toRiemannianMetric⟩;
        riemannianEDist I x y) =
      (let _ : RiemannianBundle (fun z : connCompOpens g p ↦ TangentSpace I z) :=
          instRiemannianBundleOpen (connCompOpens g p);
        riemannianEDist I x y) := by
    rw [hrb_eq]
  exact heq'.trans (heq.trans (g.edist_def x.1 y.1).symm)

/-- **Bundled-metric local-ball Bishop–Gromov volume doubling** on a compact boundaryless smooth
manifold `M` (without assuming `PreconnectedSpace M`): if `dim E ≥ 2`, `0 ≤ κ`, and
`Ric_g(w, w) ≥ -(n - 1) κ g(w, w)` on `{y : M | g.edist p y < ENNReal.ofReal R₀}`, then for all
`0 < r ≤ R ≤ R₀`,
`g.volume.real {y | g.edist p y < ENNReal.ofReal R} ≤
  (R / r)^n * exp((n - 1) √κ R) * g.volume.real {y | g.edist p y < ENNReal.ofReal r}`. -/
theorem metric_volume_ball_doubling_neg_of_ball (hdim : 2 ≤ Module.finrank ℝ E)
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {κ R₀ : ℝ} (hκ : 0 ≤ κ) (p : M)
    (hRic : ∀ y, g.edist p y < ENNReal.ofReal R₀ → ∀ (w : TangentSpace I y),
      -(((Module.finrank ℝ E : ℝ) - 1) * κ) * g.inner y w w ≤ metricRicciCLM g y w w)
    {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hRR₀ : R ≤ R₀) :
    g.volume.real {y : M | g.edist p y < ENNReal.ofReal R} ≤
      (R / r) ^ Module.finrank ℝ E *
        Real.exp (((Module.finrank ℝ E : ℝ) - 1) * Real.sqrt κ * R) *
        g.volume.real {y : M | g.edist p y < ENNReal.ofReal r} := by
  let U := connCompOpens g p
  have _ : CompactSpace U := isCompact_connCompOpens g p
  have _ : PreconnectedSpace U := isPreconnected_connCompOpens g p
  have _ : LindelofSpace U := isLindelof_connCompOpens g p
  let pU : U := ⟨p, (mem_connCompOpens_iff g).mpr mem_connectedComponent⟩
  let gU := g.restrictOpenTangentSpace U
  let _ : RiemannianBundle (fun x : U ↦ TangentSpace I x) := ⟨gU.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I ∞ E (fun x : U ↦ TangentSpace I x) :=
    Bundle.instIsContMDiffRiemannianBundle gU
  let _ : IsContinuousRiemannianBundle E (fun x : U ↦ TangentSpace I x) :=
    Bundle.instIsContinuousRiemannianBundle gU.toContinuousRiemannianMetric
  let _ : T3Space U := inferInstance
  let _ : MetricSpace U := TauCeti.MetricSpace.ofRiemannianMetric I U
  have _ : IsRiemannianManifold I U := inferInstance
  have _ : CompleteSpace U := inferInstance
  have hdist_eq : ∀ q : U, dist q pU = (g.edist p q.1).toReal := fun q ↦ by
    rw [dist_comm, IsRiemannianManifold.dist_eq_toReal_riemannianEDist I pU q]
    exact congrArg ENNReal.toReal (riemannianEDist_connCompOpens_eq g p pU q)
  have hball_iff : ∀ (ρ : ℝ) (_ : 0 < ρ) (q : U),
      q ∈ Metric.ball pU ρ ↔ g.edist p q.1 < ENNReal.ofReal ρ := fun ρ hρ q ↦ by
    have hfin : g.edist p q.1 ≠ ⊤ := q.2.ne
    rw [Metric.mem_ball, hdist_eq q, ← ENNReal.ofReal_lt_ofReal_iff hρ,
      ENNReal.ofReal_toReal hfin]
  have himage_ball : ∀ (ρ : ℝ) (_ : 0 < ρ),
      (Subtype.val : U → M) '' Metric.ball pU ρ = {y : M | g.edist p y < ENNReal.ofReal ρ} :=
    fun ρ hρ ↦ by
      ext y
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact (hball_iff ρ hρ q).mp hq
      · intro hy
        have hyU : y ∈ U := lt_trans hy ENNReal.ofReal_lt_top
        exact ⟨⟨y, hyU⟩, (hball_iff ρ hρ ⟨y, hyU⟩).mpr hy, rfl⟩
  have hvol_ball : ∀ (ρ : ℝ) (_ : 0 < ρ),
      (TauCeti.riemannianVolume I U).real (Metric.ball pU ρ) =
        g.volume.real {y : M | g.edist p y < ENNReal.ofReal ρ} := fun ρ hρ ↦ by
    have hemb : MeasurableEmbedding (Subtype.val : U → M) :=
      MeasurableEmbedding.subtype_coe U.isOpen.measurableSet
    rw [Measure.real, Measure.real, riemannianVolume_open_eq_comap g U,
      hemb.comap_apply, himage_ball ρ hρ]
  have hRicU : ∀ x ∈ Metric.ball pU R₀, ∀ (w : TangentSpace I x),
      -(((Module.finrank ℝ E : ℝ) - 1) * κ) * ‖w‖ ^ 2 ≤
        (leviCivitaConnection I U).ricciTensor x w w := by
    intro x hx w
    have hR₀_pos : 0 < R₀ := (hr.trans_le hrR).trans_le hRR₀
    have hxM : g.edist p x.1 < ENNReal.ofReal R₀ := (hball_iff R₀ hR₀_pos x).mp hx
    let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle I ∞ E (fun z : M ↦ TangentSpace I z) :=
      Bundle.instIsContMDiffRiemannianBundle g
    have hisom := g.isLocalRiemannianIsometry_restrictOpenTangentSpace U
    have hric_eq : (leviCivitaConnection I U).ricciTensor x w w =
        metricRicciCLM g x.1 (mfderiv I I (Subtype.val : U → M) x w)
          (mfderiv I I (Subtype.val : U → M) x w) := by
      rw [metricRicciCLM_eq_ricciTensorCLM g (fun _ _ _ ↦ rfl), ricciTensorCLM_apply]
      exact (hisom.ricciTensor_mfderiv x w w).symm
    have hnorm_eq : ‖w‖ ^ 2 = g.inner x.1 (mfderiv I I (Subtype.val : U → M) x w)
        (mfderiv I I (Subtype.val : U → M) x w) := by
      rw [← real_inner_self_eq_norm_sq, ← hisom.inner_mfderiv x w w]; rfl
    rw [hric_eq, hnorm_eq]
    exact hRic x.1 hxM (mfderiv I I (Subtype.val : U → M) x w)
  rw [← hvol_ball R (hr.trans_le hrR), ← hvol_ball r hr]
  exact riemannianVolume_ball_doubling_neg_of_ball hdim hκ pU hRicU hr hrR hRR₀

/-- Corollary of `metric_volume_ball_doubling_neg_of_ball` under a local Riemann curvature norm
bound `metricRiemannNorm g y ≤ K₀` (`0 ≤ K₀`) on `{y | g.edist p y < ENNReal.ofReal R₀}`. -/
theorem metric_volume_ball_doubling_of_riemannNorm_le (hdim : 2 ≤ Module.finrank ℝ E)
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {K₀ R₀ : ℝ} (hK₀ : 0 ≤ K₀) (p : M)
    (hRm : ∀ y, g.edist p y < ENNReal.ofReal R₀ → metricRiemannNorm g y ≤ K₀)
    {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hRR₀ : R ≤ R₀) :
    g.volume.real {y : M | g.edist p y < ENNReal.ofReal R} ≤
      (R / r) ^ Module.finrank ℝ E *
        Real.exp (((Module.finrank ℝ E : ℝ) - 1) * Real.sqrt (2 * K₀) * R) *
        g.volume.real {y : M | g.edist p y < ENNReal.ofReal r} := by
  have hn2 : (2 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hdim
  have hsqrt_le : Real.sqrt (Module.finrank ℝ E : ℝ) ≤
      2 * ((Module.finrank ℝ E : ℝ) - 1) :=
    Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  refine metric_volume_ball_doubling_neg_of_ball hdim g (κ := 2 * K₀) (by positivity) p
    (fun y hy w ↦ ?_) hr hrR hRR₀
  have hnn : 0 ≤ g.inner y w w := by
    by_cases hw : w = 0
    · subst hw; simp
    · exact (g.pos y w hw).le
  have habs := abs_metricRicciCLM_le_sqrt_finrank_mul_metricRiemannNorm g y w
  have hle1 : Real.sqrt (Module.finrank ℝ E : ℝ) * metricRiemannNorm g y * g.inner y w w ≤
      (((Module.finrank ℝ E : ℝ) - 1) * (2 * K₀)) * g.inner y w w := by
    refine mul_le_mul_of_nonneg_right ?_ hnn
    calc Real.sqrt (Module.finrank ℝ E : ℝ) * metricRiemannNorm g y
        ≤ (2 * ((Module.finrank ℝ E : ℝ) - 1)) * K₀ :=
          mul_le_mul hsqrt_le (hRm y hy) (metricRiemannNorm_nonneg g y) (by linarith)
      _ = ((Module.finrank ℝ E : ℝ) - 1) * (2 * K₀) := by ring
  have hna := neg_abs_le (metricRicciCLM g y w w)
  have hle2 := habs.trans hle1
  linarith

end BundledMetricDoubling

/-! ### 4. Chain-of-Balls Subball Volume Lower-Bound Transfer -/

section SubballChain

/-- Explicit positive constant `c(n, K_ric, β) > 0` for the chain-of-balls subball volume lower
bound on `B_g(x₀, (1 - β) r₀)` with `s ∈ (0, β r₀]` when `Ric_g ≥ -(n - 1) (K_ric r₀⁻²) g` on
`B_g(x₀, r₀)`. -/
def subballVolumeChainConst (n : ℕ) (K_ric β : ℝ) : ℝ :=
  let N : ℕ := Nat.floor (2 / β) + 1
  let c₀ : ℝ := (β / 2) ^ n * Real.exp (-(((n : ℝ) - 1) * Real.sqrt K_ric))
  let c_step : ℝ := (1 / 2 : ℝ) ^ n * Real.exp (-(((n : ℝ) - 1) * Real.sqrt K_ric * β))
  c₀ * c_step ^ N * Real.exp (-(((n : ℝ) - 1) * Real.sqrt K_ric * β))

theorem subballVolumeChainConst_pos {n : ℕ} {K_ric β : ℝ} (hβ : 0 < β) :
    0 < subballVolumeChainConst n K_ric β := by
  dsimp only [subballVolumeChainConst]
  positivity

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]

/-- **Chain-of-balls subball volume lower-bound transfer**: on a compact boundaryless smooth
manifold `M` of dimension `n ≥ 2`, suppose `0 < r₀`, `0 ≤ v₀`, `0 ≤ K_ric`,
`g.volume.real {y | g.edist x₀ y < ENNReal.ofReal r₀} ≥ v₀ * r₀ ^ n`, and
`Ric_g ≥ -(n - 1) (K_ric * r₀⁻²) g` **only on `{y | g.edist x₀ y < ENNReal.ofReal r₀}`**.
Then for every `β ∈ (0, 1)`, every `x₀'` with `g.edist x₀ x₀' ≤ ENNReal.ofReal ((1 - β) * r₀)`,
and every `s ∈ (0, β * r₀]`, the subball `B_g(x₀', s) ⊆ B_g(x₀, r₀)` satisfies
`g.volume.real {y | g.edist x₀' y < ENNReal.ofReal s} ≥
  subballVolumeChainConst n K_ric β * v₀ * s ^ n`. -/
theorem ball_volume_lower_bound_on_subballs (hdim : 2 ≤ Module.finrank ℝ E)
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {x₀ : M} {r₀ v₀ K_ric β : ℝ} (hr₀ : 0 < r₀) (hv₀ : 0 ≤ v₀) (hK : 0 ≤ K_ric)
    (hβ0 : 0 < β) (hβ1 : β < 1)
    (hVol : v₀ * r₀ ^ Module.finrank ℝ E ≤
      g.volume.real {y : M | g.edist x₀ y < ENNReal.ofReal r₀})
    (hRic : ∀ y, g.edist x₀ y < ENNReal.ofReal r₀ → ∀ (w : TangentSpace I y),
      -(((Module.finrank ℝ E : ℝ) - 1) * (K_ric * r₀⁻¹ ^ 2)) * g.inner y w w ≤
        metricRicciCLM g y w w)
    {x₀' : M} (hx₀' : g.edist x₀ x₀' ≤ ENNReal.ofReal ((1 - β) * r₀))
    {s : ℝ} (hs0 : 0 < s) (hsβ : s ≤ β * r₀) :
    subballVolumeChainConst (Module.finrank ℝ E) K_ric β * v₀ * s ^ Module.finrank ℝ E ≤
      g.volume.real {y : M | g.edist x₀' y < ENNReal.ofReal s} := by
  let n : ℕ := Module.finrank ℝ E
  let κ : ℝ := K_ric * r₀⁻¹ ^ 2
  have hκ : 0 ≤ κ := mul_nonneg hK (sq_nonneg _)
  have hsqrt_κ : Real.sqrt κ = Real.sqrt K_ric * r₀⁻¹ := by
    rw [Real.sqrt_mul hK, Real.sqrt_sq (inv_nonneg.mpr hr₀.le)]
  have hβr₀ : 0 < β * r₀ := mul_pos hβ0 hr₀
  have hβr₀_le : β * r₀ ≤ r₀ := mul_le_of_le_one_left hr₀.le hβ1.le
  have hβr₀_half : 0 < β * r₀ / 2 := half_pos hβr₀
  have hstep0 :
      ((β / 2) ^ n * Real.exp (-(((n : ℝ) - 1) * Real.sqrt K_ric))) * (v₀ * r₀ ^ n) ≤
        g.volume.real {y : M | g.edist x₀ y < ENNReal.ofReal (β * r₀ / 2)} := by
    have hd0 := metric_volume_ball_doubling_neg_of_ball hdim g hκ x₀ hRic
      hβr₀_half (by linarith : β * r₀ / 2 ≤ r₀) le_rfl
    have hratio : r₀ / (β * r₀ / 2) = (β / 2)⁻¹ := by field_simp [hr₀.ne', hβ0.ne']
    have hexp_arg : ((n : ℝ) - 1) * Real.sqrt κ * r₀ = ((n : ℝ) - 1) * Real.sqrt K_ric := by
      rw [hsqrt_κ]; field_simp [hr₀.ne']
    rw [hratio, inv_pow, hexp_arg] at hd0
    have hpos_fac : 0 < (β / 2) ^ n * Real.exp (-(((n : ℝ) - 1) * Real.sqrt K_ric)) := by
      positivity
    calc ((β / 2) ^ n * Real.exp (-(((n : ℝ) - 1) * Real.sqrt K_ric))) * (v₀ * r₀ ^ n)
        ≤ ((β / 2) ^ n * Real.exp (-(((n : ℝ) - 1) * Real.sqrt K_ric))) *
            g.volume.real {y : M | g.edist x₀ y < ENNReal.ofReal r₀} :=
          mul_le_mul_of_nonneg_left hVol hpos_fac.le
      _ ≤ ((β / 2) ^ n * Real.exp (-(((n : ℝ) - 1) * Real.sqrt K_ric))) *
            (((β / 2) ^ n)⁻¹ * Real.exp (((n : ℝ) - 1) * Real.sqrt K_ric) *
              g.volume.real {y : M | g.edist x₀ y < ENNReal.ofReal (β * r₀ / 2)}) :=
          mul_le_mul_of_nonneg_left hd0 hpos_fac.le
      _ = g.volume.real {y : M | g.edist x₀ y < ENNReal.ofReal (β * r₀ / 2)} := by
          have hb_ne : (β / 2) ^ n ≠ 0 := pow_ne_zero n (half_pos hβ0).ne'
          calc ((β / 2) ^ n * Real.exp (-(((n : ℝ) - 1) * Real.sqrt K_ric))) *
                (((β / 2) ^ n)⁻¹ * Real.exp (((n : ℝ) - 1) * Real.sqrt K_ric) *
                  g.volume.real {y : M | g.edist x₀ y < ENNReal.ofReal (β * r₀ / 2)})
              = ((β / 2) ^ n * ((β / 2) ^ n)⁻¹) *
                  (Real.exp (-(((n : ℝ) - 1) * Real.sqrt K_ric)) *
                    Real.exp (((n : ℝ) - 1) * Real.sqrt K_ric)) *
                  g.volume.real {y : M | g.edist x₀ y < ENNReal.ofReal (β * r₀ / 2)} := by ring
            _ = g.volume.real {y : M | g.edist x₀ y < ENNReal.ofReal (β * r₀ / 2)} := by
                rw [mul_inv_cancel₀ hb_ne, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
                  one_mul, one_mul]
  let U := connCompOpens g x₀
  have _ : CompactSpace U := isCompact_connCompOpens g x₀
  have _ : PreconnectedSpace U := isPreconnected_connCompOpens g x₀
  have _ : LindelofSpace U := isLindelof_connCompOpens g x₀
  let p₀ : U := ⟨x₀, (mem_connCompOpens_iff g).mpr mem_connectedComponent⟩
  have hx₀'_mem : x₀' ∈ U := hx₀'.trans_lt ENNReal.ofReal_lt_top
  let q₀ : U := ⟨x₀', hx₀'_mem⟩
  let gU := g.restrictOpenTangentSpace U
  let _ : RiemannianBundle (fun x : U ↦ TangentSpace I x) := ⟨gU.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I ∞ E (fun x : U ↦ TangentSpace I x) :=
    Bundle.instIsContMDiffRiemannianBundle gU
  let _ : IsContinuousRiemannianBundle E (fun x : U ↦ TangentSpace I x) :=
    Bundle.instIsContinuousRiemannianBundle gU.toContinuousRiemannianMetric
  let _ : T3Space U := inferInstance
  let _ : MetricSpace U := TauCeti.MetricSpace.ofRiemannianMetric I U
  have _ : IsRiemannianManifold I U := inferInstance
  have _ : CompleteSpace U := inferInstance
  have hdist_U : ∀ a b : U, ENNReal.ofReal (dist a b) = g.edist a.1 b.1 := fun a b ↦ by
    have ha_cc : connectedComponent a.1 = connectedComponent x₀ :=
      (connectedComponent_eq ((mem_connCompOpens_iff g (p := x₀)).mp a.2)).symm
    have hb_cc : b.1 ∈ connectedComponent a.1 := by
      rw [ha_cc]; exact (mem_connCompOpens_iff g (p := x₀)).mp b.2
    have hab_fin : g.edist a.1 b.1 < ⊤ :=
      g.edist_lt_top_iff_mem_connectedComponent.mpr hb_cc
    rw [IsRiemannianManifold.dist_eq_toReal_riemannianEDist I a b,
      riemannianEDist_connCompOpens_eq g x₀ a b, ENNReal.ofReal_toReal hab_fin.ne]
  obtain ⟨v_min, hv_exp, hv_norm⟩ :=
    exists_riemannianExp_eq_and_norm_eq_dist
      (expDomain_eq_univ_of_completeSpace (I := I) (M := U) p₀) q₀
  have hL_le : dist p₀ q₀ ≤ (1 - β) * r₀ := by
    have h1 : ENNReal.ofReal (dist p₀ q₀) ≤ ENNReal.ofReal ((1 - β) * r₀) := by
      rw [hdist_U p₀ q₀]; exact hx₀'
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by linarith) hr₀.le)).mp h1
  let N : ℕ := Nat.floor (2 / β) + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  have hN_gt : 2 / β < (N : ℝ) := by
    dsimp only [N]; push_cast; exact Nat.lt_floor_add_one (2 / β)
  let pts : ℕ → U := fun k ↦ riemannianExp I U p₀ (((k : ℝ) / (N : ℝ)) • v_min)
  have hpts_N : pts N = q₀ := by
    have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast hN_pos.ne'
    dsimp only [pts]
    rw [div_self hN_ne, one_smul, hv_exp]
  have hmin_v : dist p₀ (riemannianExp I U p₀ v_min) = ‖v_min‖ := by rw [hv_exp, hv_norm]
  have hpts_dist_x₀ : ∀ k ≤ N, g.edist x₀ (pts k).1 ≤ ENNReal.ofReal ((1 - β) * r₀) := by
    intro k hk
    rw [← hdist_U p₀ (pts k)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hkI : (k : ℝ) / (N : ℝ) ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one (by exact_mod_cast hN_pos)).mpr (by exact_mod_cast hk)⟩
    have hd := dist_riemannianExp_smul_eq_norm hmin_v hkI
    rw [norm_smul, Real.norm_of_nonneg hkI.1, hv_norm] at hd
    exact hd.le.trans ((mul_le_of_le_one_left dist_nonneg hkI.2).trans hL_le)
  have hpts_step : ∀ k < N,
      g.edist (pts k).1 (pts (k + 1)).1 < ENNReal.ofReal (β * r₀ / 2) := by
    intro k hk
    rw [← hdist_U (pts k) (pts (k + 1))]
    refine (ENNReal.ofReal_lt_ofReal_iff hβr₀_half).mpr ?_
    have hkI : (k : ℝ) / (N : ℝ) ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one (by exact_mod_cast hN_pos)).mpr (by exact_mod_cast hk.le)⟩
    have hk1I : ((k + 1 : ℕ) : ℝ) / (N : ℝ) ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one (by exact_mod_cast hN_pos)).mpr (by exact_mod_cast hk)⟩
    have hd := dist_riemannianExp_smul_riemannianExp_smul hmin_v.ge hkI hk1I
    have hN_pos_r : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
    have hsub : |(k : ℝ) / (N : ℝ) - ((k + 1 : ℕ) : ℝ) / (N : ℝ)| = 1 / (N : ℝ) := by
      have halg : (k : ℝ) / (N : ℝ) - ((k + 1 : ℕ) : ℝ) / (N : ℝ) = -(1 / (N : ℝ)) := by
        push_cast; ring
      rw [halg, abs_neg, abs_of_pos (one_div_pos.mpr hN_pos_r)]
    rw [hd, hsub, hv_norm]
    have h1N : 1 / (N : ℝ) < β / 2 := by
      rw [div_lt_div_iff₀ hN_pos_r zero_lt_two]
      have h2 := (div_lt_iff₀ hβ0).mp hN_gt
      linarith
    have h1mβ : (1 - β) * r₀ ≤ r₀ := mul_le_of_le_one_left hr₀.le (by linarith)
    calc 1 / (N : ℝ) * dist p₀ q₀
        ≤ 1 / (N : ℝ) * ((1 - β) * r₀) := mul_le_mul_of_nonneg_left hL_le (by positivity)
      _ ≤ 1 / (N : ℝ) * r₀ := mul_le_mul_of_nonneg_left h1mβ (by positivity)
      _ < (β / 2) * r₀ := mul_lt_mul_of_pos_right h1N hr₀
      _ = β * r₀ / 2 := by ring
  have hsub_ball : ∀ z : M, g.edist x₀ z ≤ ENNReal.ofReal ((1 - β) * r₀) →
      ∀ y : M, g.edist z y < ENNReal.ofReal (β * r₀) → g.edist x₀ y < ENNReal.ofReal r₀ := by
    intro z hz y hy
    have hz_ne : g.edist x₀ z ≠ ⊤ := (hz.trans_lt ENNReal.ofReal_lt_top).ne
    calc g.edist x₀ y ≤ g.edist x₀ z + g.edist z y := g.edist_triangle x₀ z y
      _ < ENNReal.ofReal ((1 - β) * r₀) + ENNReal.ofReal (β * r₀) :=
          ENNReal.add_lt_add_of_le_of_lt hz_ne hz hy
      _ = ENNReal.ofReal r₀ := by
          rw [← ENNReal.ofReal_add (mul_nonneg (by linarith) hr₀.le) hβr₀.le]
          congr 1; ring
  let c₀ : ℝ := (β / 2) ^ n * Real.exp (-(((n : ℝ) - 1) * Real.sqrt K_ric))
  let c_step : ℝ := (1 / 2 : ℝ) ^ n * Real.exp (-(((n : ℝ) - 1) * Real.sqrt K_ric * β))
  have hc_step_pos : 0 < c_step := by positivity
  have hchain : ∀ k ≤ N,
      c₀ * c_step ^ k * (v₀ * r₀ ^ n) ≤
        g.volume.real {y : M | g.edist (pts k).1 y < ENNReal.ofReal (β * r₀ / 2)} := by
    intro k
    induction k with
    | zero =>
      intro _
      simpa [pts, pow_zero, mul_one, c₀] using hstep0
    | succ k ih =>
      intro hk1
      have hk_lt : k < N := hk1
      have ihk := ih hk_lt.le
      have hinc : {y : M | g.edist (pts k).1 y < ENNReal.ofReal (β * r₀ / 2)} ⊆
          {y : M | g.edist (pts (k + 1)).1 y < ENNReal.ofReal (β * r₀)} := by
        intro y hy
        calc g.edist (pts (k + 1)).1 y
            ≤ g.edist (pts (k + 1)).1 (pts k).1 + g.edist (pts k).1 y :=
              g.edist_triangle _ _ _
          _ = g.edist (pts k).1 (pts (k + 1)).1 + g.edist (pts k).1 y := by
              rw [g.edist_comm]
          _ < ENNReal.ofReal (β * r₀ / 2) + ENNReal.ofReal (β * r₀ / 2) :=
              ENNReal.add_lt_add (hpts_step k hk_lt) hy
          _ = ENNReal.ofReal (β * r₀) := by
              rw [← ENNReal.ofReal_add hβr₀_half.le hβr₀_half.le, add_halves]
      have hvol_mono :
          g.volume.real {y : M | g.edist (pts k).1 y < ENNReal.ofReal (β * r₀ / 2)} ≤
            g.volume.real {y : M | g.edist (pts (k + 1)).1 y < ENNReal.ofReal (β * r₀)} :=
        measureReal_mono hinc (measure_ne_top g.volume _)
      have hRic_k1 : ∀ y, g.edist (pts (k + 1)).1 y < ENNReal.ofReal (β * r₀) →
          ∀ (w : TangentSpace I y),
            -(((n : ℝ) - 1) * κ) * g.inner y w w ≤ metricRicciCLM g y w w :=
        fun y hy w ↦ hRic y (hsub_ball (pts (k + 1)).1 (hpts_dist_x₀ (k + 1) hk1) y hy) w
      have hdub := metric_volume_ball_doubling_neg_of_ball hdim g hκ (pts (k + 1)).1 hRic_k1
        hβr₀_half (by linarith : β * r₀ / 2 ≤ β * r₀) le_rfl
      have hrat : β * r₀ / (β * r₀ / 2) = 2 := by field_simp [hβr₀.ne']
      have hexp_k : ((n : ℝ) - 1) * Real.sqrt κ * (β * r₀) =
          ((n : ℝ) - 1) * Real.sqrt K_ric * β := by
        rw [hsqrt_κ]; field_simp [hr₀.ne']
      rw [hrat, hexp_k] at hdub
      have hpow_half : (1 / 2 : ℝ) ^ n * (2 : ℝ) ^ n = 1 := by
        rw [← mul_pow]; norm_num
      calc c₀ * c_step ^ (k + 1) * (v₀ * r₀ ^ n)
          = c_step * (c₀ * c_step ^ k * (v₀ * r₀ ^ n)) := by rw [pow_succ]; ring
        _ ≤ c_step *
              g.volume.real {y : M | g.edist (pts k).1 y < ENNReal.ofReal (β * r₀ / 2)} :=
            mul_le_mul_of_nonneg_left ihk hc_step_pos.le
        _ ≤ c_step *
              g.volume.real {y : M | g.edist (pts (k + 1)).1 y < ENNReal.ofReal (β * r₀)} :=
            mul_le_mul_of_nonneg_left hvol_mono hc_step_pos.le
        _ ≤ c_step * ((2 : ℝ) ^ n * Real.exp (((n : ℝ) - 1) * Real.sqrt K_ric * β) *
              g.volume.real {y : M | g.edist (pts (k + 1)).1 y < ENNReal.ofReal (β * r₀ / 2)}) :=
            mul_le_mul_of_nonneg_left hdub hc_step_pos.le
        _ = g.volume.real
              {y : M | g.edist (pts (k + 1)).1 y < ENNReal.ofReal (β * r₀ / 2)} := by
            dsimp only [c_step]
            calc ((1 / 2 : ℝ) ^ n * Real.exp (-(((n : ℝ) - 1) * Real.sqrt K_ric * β))) *
                  ((2 : ℝ) ^ n * Real.exp (((n : ℝ) - 1) * Real.sqrt K_ric * β) *
                    g.volume.real
                      {y : M | g.edist (pts (k + 1)).1 y < ENNReal.ofReal (β * r₀ / 2)})
                = ((1 / 2 : ℝ) ^ n * (2 : ℝ) ^ n) *
                    (Real.exp (-(((n : ℝ) - 1) * Real.sqrt K_ric * β)) *
                      Real.exp (((n : ℝ) - 1) * Real.sqrt K_ric * β)) *
                    g.volume.real
                      {y : M | g.edist (pts (k + 1)).1 y < ENNReal.ofReal (β * r₀ / 2)} := by
                  ring
              _ = g.volume.real
                    {y : M | g.edist (pts (k + 1)).1 y < ENNReal.ofReal (β * r₀ / 2)} := by
                  rw [hpow_half, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul,
                    one_mul]
  have hchainN := hchain N le_rfl
  rw [hpts_N] at hchainN
  have hRic_x₀' : ∀ y, g.edist x₀' y < ENNReal.ofReal (β * r₀) →
      ∀ (w : TangentSpace I y),
        -(((n : ℝ) - 1) * κ) * g.inner y w w ≤ metricRicciCLM g y w w :=
    fun y hy w ↦ hRic y (hsub_ball x₀' hx₀' y hy) w
  have hvol_β :
      c₀ * c_step ^ N * (v₀ * r₀ ^ n) ≤
        g.volume.real {y : M | g.edist x₀' y < ENNReal.ofReal (β * r₀)} := by
    refine hchainN.trans (measureReal_mono ?_ (measure_ne_top g.volume _))
    intro y hy
    exact hy.trans_le (ENNReal.ofReal_le_ofReal (by linarith))
  have hdub_s := metric_volume_ball_doubling_neg_of_ball hdim g hκ x₀' hRic_x₀'
    hs0 hsβ le_rfl
  have hexp_β : ((n : ℝ) - 1) * Real.sqrt κ * (β * r₀) =
      ((n : ℝ) - 1) * Real.sqrt K_ric * β := by
    rw [hsqrt_κ]; field_simp [hr₀.ne']
  rw [hexp_β] at hdub_s
  have hfac_s_pos :
      0 < (s / (β * r₀)) ^ n * Real.exp (-(((n : ℝ) - 1) * Real.sqrt K_ric * β)) := by
    positivity
  have hpow_s : (s / (β * r₀)) ^ n * (β * r₀ / s) ^ n = 1 := by
    rw [← mul_pow]
    have hmul1 : (s / (β * r₀)) * (β * r₀ / s) = 1 := by field_simp [hs0.ne', hβr₀.ne']
    rw [hmul1, one_pow]
  have hlow_s :
      (s / (β * r₀)) ^ n * Real.exp (-(((n : ℝ) - 1) * Real.sqrt K_ric * β)) *
          (c₀ * c_step ^ N * (v₀ * r₀ ^ n)) ≤
        g.volume.real {y : M | g.edist x₀' y < ENNReal.ofReal s} := by
    calc (s / (β * r₀)) ^ n * Real.exp (-(((n : ℝ) - 1) * Real.sqrt K_ric * β)) *
            (c₀ * c_step ^ N * (v₀ * r₀ ^ n))
        ≤ (s / (β * r₀)) ^ n * Real.exp (-(((n : ℝ) - 1) * Real.sqrt K_ric * β)) *
            g.volume.real {y : M | g.edist x₀' y < ENNReal.ofReal (β * r₀)} :=
          mul_le_mul_of_nonneg_left hvol_β hfac_s_pos.le
      _ ≤ (s / (β * r₀)) ^ n * Real.exp (-(((n : ℝ) - 1) * Real.sqrt K_ric * β)) *
            ((β * r₀ / s) ^ n * Real.exp (((n : ℝ) - 1) * Real.sqrt K_ric * β) *
              g.volume.real {y : M | g.edist x₀' y < ENNReal.ofReal s}) :=
          mul_le_mul_of_nonneg_left hdub_s hfac_s_pos.le
      _ = g.volume.real {y : M | g.edist x₀' y < ENNReal.ofReal s} := by
          calc (s / (β * r₀)) ^ n * Real.exp (-(((n : ℝ) - 1) * Real.sqrt K_ric * β)) *
                ((β * r₀ / s) ^ n * Real.exp (((n : ℝ) - 1) * Real.sqrt K_ric * β) *
                  g.volume.real {y : M | g.edist x₀' y < ENNReal.ofReal s})
              = ((s / (β * r₀)) ^ n * (β * r₀ / s) ^ n) *
                  (Real.exp (-(((n : ℝ) - 1) * Real.sqrt K_ric * β)) *
                    Real.exp (((n : ℝ) - 1) * Real.sqrt K_ric * β)) *
                  g.volume.real {y : M | g.edist x₀' y < ENNReal.ofReal s} := by ring
            _ = g.volume.real {y : M | g.edist x₀' y < ENNReal.ofReal s} := by
                rw [hpow_s, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, one_mul]
  have hβ_inv_ge : (1 : ℝ) ≤ (1 / β) ^ n :=
    one_le_pow₀ ((one_le_div hβ0).mpr hβ1.le)
  have hfinal_le :
      subballVolumeChainConst n K_ric β * v₀ * s ^ n ≤
        (s / (β * r₀)) ^ n * Real.exp (-(((n : ℝ) - 1) * Real.sqrt K_ric * β)) *
          (c₀ * c_step ^ N * (v₀ * r₀ ^ n)) := by
    have hsr : (s / (β * r₀)) ^ n * r₀ ^ n = (1 / β) ^ n * s ^ n := by
      rw [← mul_pow, ← mul_pow]
      congr 1
      field_simp [hr₀.ne', hβ0.ne']
    have hrewrite :
        (s / (β * r₀)) ^ n * Real.exp (-(((n : ℝ) - 1) * Real.sqrt K_ric * β)) *
          (c₀ * c_step ^ N * (v₀ * r₀ ^ n)) =
          subballVolumeChainConst n K_ric β * v₀ * ((1 / β) ^ n * s ^ n) := by
      dsimp only [subballVolumeChainConst, N, c₀, c_step]
      calc (s / (β * r₀)) ^ n * Real.exp (-(((n : ℝ) - 1) * Real.sqrt K_ric * β)) *
              (c₀ * c_step ^ N * (v₀ * r₀ ^ n))
          = c₀ * c_step ^ N * Real.exp (-(((n : ℝ) - 1) * Real.sqrt K_ric * β)) * v₀ *
              ((s / (β * r₀)) ^ n * r₀ ^ n) := by ring
        _ = c₀ * c_step ^ N * Real.exp (-(((n : ℝ) - 1) * Real.sqrt K_ric * β)) * v₀ *
              ((1 / β) ^ n * s ^ n) := by rw [hsr]
    rw [hrewrite]
    have hpos_lhs : 0 ≤ subballVolumeChainConst n K_ric β * v₀ :=
      mul_nonneg (subballVolumeChainConst_pos hβ0).le hv₀
    exact mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (pow_nonneg hs0.le n) hβ_inv_ge) hpos_lhs
  exact hfinal_le.trans hlow_s

/-- Specialization of `ball_volume_lower_bound_on_subballs` under a Riemann curvature norm bound
`metricRiemannNorm g y ≤ K₀ * r₀⁻²` (`0 ≤ K₀`) on `{y | g.edist x₀ y < ENNReal.ofReal r₀}`. -/
theorem ball_volume_lower_bound_on_subballs_of_riemannNorm_le (hdim : 2 ≤ Module.finrank ℝ E)
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {x₀ : M} {r₀ v₀ K₀ β : ℝ} (hr₀ : 0 < r₀) (hv₀ : 0 ≤ v₀) (hK₀ : 0 ≤ K₀)
    (hβ0 : 0 < β) (hβ1 : β < 1)
    (hVol : v₀ * r₀ ^ Module.finrank ℝ E ≤
      g.volume.real {y : M | g.edist x₀ y < ENNReal.ofReal r₀})
    (hRm : ∀ y, g.edist x₀ y < ENNReal.ofReal r₀ → metricRiemannNorm g y ≤ K₀ * r₀⁻¹ ^ 2)
    {x₀' : M} (hx₀' : g.edist x₀ x₀' ≤ ENNReal.ofReal ((1 - β) * r₀))
    {s : ℝ} (hs0 : 0 < s) (hsβ : s ≤ β * r₀) :
    subballVolumeChainConst (Module.finrank ℝ E) (2 * K₀) β * v₀ * s ^ Module.finrank ℝ E ≤
      g.volume.real {y : M | g.edist x₀' y < ENNReal.ofReal s} := by
  have hn2 : (2 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hdim
  have hsqrt_le : Real.sqrt (Module.finrank ℝ E : ℝ) ≤
      2 * ((Module.finrank ℝ E : ℝ) - 1) :=
    Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  refine ball_volume_lower_bound_on_subballs hdim g hr₀ hv₀ (mul_nonneg zero_le_two hK₀)
    hβ0 hβ1 hVol (fun y hy w ↦ ?_) hx₀' hs0 hsβ
  have hnn : 0 ≤ g.inner y w w := by
    by_cases hw : w = 0
    · subst hw; simp
    · exact (g.pos y w hw).le
  have habs := abs_metricRicciCLM_le_sqrt_finrank_mul_metricRiemannNorm g y w
  have hle1 : Real.sqrt (Module.finrank ℝ E : ℝ) * metricRiemannNorm g y * g.inner y w w ≤
      (((Module.finrank ℝ E : ℝ) - 1) * (2 * K₀ * r₀⁻¹ ^ 2)) * g.inner y w w := by
    refine mul_le_mul_of_nonneg_right ?_ hnn
    calc Real.sqrt (Module.finrank ℝ E : ℝ) * metricRiemannNorm g y
        ≤ (2 * ((Module.finrank ℝ E : ℝ) - 1)) * (K₀ * r₀⁻¹ ^ 2) :=
          mul_le_mul hsqrt_le (hRm y hy) (metricRiemannNorm_nonneg g y) (by linarith)
      _ = ((Module.finrank ℝ E : ℝ) - 1) * (2 * K₀ * r₀⁻¹ ^ 2) := by ring
  have hna := neg_abs_le (metricRicciCLM g y w w)
  have hle2 := habs.trans hle1
  linarith

end SubballChain

/-! ### 5. Non-Vacuity `[Nontrivial]` Witness on Euclidean Space -/

section NonVacuity

/-- Non-vacuity `[Nontrivial]` witness on `EuclideanSpace ℝ (Fin 7)`:
the flat Euclidean metric has vanishing `metricRiemannNorm`, nonempty positive-radius `metricBall`,
and strictly positive `subballVolumeChainConst`. -/
theorem localVolumeChain_euclideanSpace_witness :
    let E7 := EuclideanSpace ℝ (Fin 7)
    let g₀ := (riemannianMetricVectorSpace E7).ofLE (m := ∞) le_top
    Nontrivial E7 ∧
      (∀ x : E7, metricRiemannNorm g₀ x = 0) ∧
      (metricBall (fun _ ↦ g₀) 0 (0 : E7) 1).Nonempty ∧
      0 < subballVolumeChainConst 7 0 (1 / 2) := by
  let E7 := EuclideanSpace ℝ (Fin 7)
  let g₀ := (riemannianMetricVectorSpace E7).ofLE (m := ∞) le_top
  refine ⟨inferInstance, fun x ↦ ?_, ⟨0, mem_metricBall_self (fun _ ↦ g₀) 0 0 zero_lt_one⟩,
    subballVolumeChainConst_pos (by norm_num)⟩
  have hcurv :
      (let _ : RiemannianBundle (fun y : E7 ↦ TangentSpace 𝓘(ℝ, E7) y) := ⟨g₀.toRiemannianMetric⟩;
        (leviCivitaConnection 𝓘(ℝ, E7) E7).curvatureTensor x) = 0 := by
    have hm : (inferInstance : RiemannianBundle (fun y : E7 ↦ TangentSpace 𝓘(ℝ, E7) y)).g =
        g₀.toRiemannianMetric :=
      (ContMDiffRiemannianMetric.toRiemannianMetric_ofLE (riemannianMetricVectorSpace E7) _).symm
    exact (ContMDiffRiemannianMetric.curvatureTensor_leviCivitaConnection_eq_of_riemannianBundle_eq
      hm x).trans (curvatureTensor_leviCivitaConnection_model_space x)
  have hrm : metricRiemannCLM g₀ x = 0 := by
    refine covForm_ext 𝓘(ℝ, E7) E7 3 fun v ↦ ?_
    rw [evalCov_metricRiemannCLM, evalCov_zero_tensor]
    have hcv := congrArg (fun T ↦ T (v 0) (v 1) (v 2)) hcurv
    dsimp only at hcv ⊢
    rw [hcv]
    let _ : RiemannianBundle (fun y : E7 ↦ TangentSpace 𝓘(ℝ, E7) y) := ⟨g₀.toRiemannianMetric⟩
    exact inner_zero_left (v 3)
  rw [metricRiemannNorm_def, metricRiemannNormSq_def, metricCovFormNormSq_eq, hrm]
  let _ : RiemannianBundle (fun y : E7 ↦ TangentSpace 𝓘(ℝ, E7) y) := ⟨g₀.toRiemannianMetric⟩
  simp

end NonVacuity

end TauCeti.Manifold
