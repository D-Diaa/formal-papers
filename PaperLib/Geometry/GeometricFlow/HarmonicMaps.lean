/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.HyperkahlerHarmonicMorphisms.FugledeIshihara
public import PaperLib.Geometry.HyperkahlerHarmonicMorphisms.HorizontalConformality
public import PaperLib.Geometry.HyperkahlerHarmonicMorphisms.TensionField
public import PaperLib.Geometry.Riemannian.BiharmonicMap
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Bochner.Integral
public import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VariationField
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Conformal
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Total
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Sectional.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.BumpFunction
import TauCeti.Geometry.Manifold.ContMDiff.Prod
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.MFDeriv.Parametric.Basic
import TauCeti.Geometry.Manifold.Riemannian.Adjoint
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Frame.Basic
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Positivity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Hessian
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.SecondCovariantDerivative
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Trace
import TauCeti.Geometry.Manifold.VectorBundle.GramSchmidt
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Riesz
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Harmonic Maps, Energy Density, Stress–Energy, and First Variation

Riemannian variational theory of harmonic maps between finite-dimensional smooth manifolds under
standard Lean axioms:

1. **Energy density and Dirichlet energy**: pointwise energy density
   `e(φ) = ½ (mfderiv I J φ x).hilbertSchmidtNorm ^ 2` built on the canonical Hilbert–Schmidt norm
   `ContinuousLinearMap.hilbertSchmidtNorm`, scalar, Euclidean, isometric, and conformal formulas,
   global regularity, conformal rescaling, Dirichlet energy `E(φ)`, constancy iff zero energy on
   closed connected manifolds, and two-dimensional conformal invariance.
2. **Stress–energy tensor and first variation**: Baird–Eells stress–energy tensor `S_φ`, trace
   formula `tr(S_φ) = (m/2 - 1) ‖dφ‖²_HS`, vanishing for 2D conformal maps, and first variation
   `d/ds E(Φ_s) = -∫ ⟨τ(Φ_s), ∂_s Φ⟩ dV`, characterizing harmonic maps as critical points of `E`.

## Main declarations

* `CurvatureFlows.harmonicEnergyDensity`, `CurvatureFlows.contMDiff_harmonicEnergyDensity`,
  `CurvatureFlows.harmonicEnergyDensity_rescale`.
* `CurvatureFlows.harmonicEnergyOn`, `CurvatureFlows.harmonicEnergy`,
  `CurvatureFlows.harmonicEnergy_eq_zero_iff_const`,
  `CurvatureFlows.harmonicEnergy_rescale_of_finrank_eq_two`.
* `CurvatureFlows.harmonicStressEnergy`, `CurvatureFlows.sum_harmonicStressEnergy_eq`,
  `CurvatureFlows.harmonicStressEnergy_eq_zero_of_conformalAt`.
* `CurvatureFlows.hasDerivAt_harmonicEnergy_zero`, `CurvatureFlows.hasDerivAt_harmonicEnergy`,
  `CurvatureFlows.IsHarmonicMap.hasDerivAt_harmonicEnergy_eq_zero`,
  `CurvatureFlows.isHarmonicMap_iff_forall_hasDerivAt_harmonicEnergy_zero`.
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold MeasureTheory Module Set
open PaperLib.Geometry.Riemannian
open TauCeti.Manifold
open TauCeti (riemannianVolume)
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace PaperLib.CurvatureFlows

/-! ### 1. Energy density and Dirichlet energy -/

private lemma sq_hilbertSchmidtNorm_eq_sum {U V : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] [FiniteDimensional ℝ U] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (L : U →L[ℝ] V) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ U) :
    L.hilbertSchmidtNorm ^ 2 = ∑ i, ‖L (b i)‖ ^ 2 := by
  rw [ContinuousLinearMap.sq_hilbertSchmidtNorm L b.toHilbertBasis,
    ContinuousLinearMap.hilbertSchmidtEnergy_def, tsum_fintype,
    ENNReal.toReal_sum (fun i _ ↦ by simp)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [OrthonormalBasis.coe_toHilbertBasis, ENNReal.toReal_pow]

section EnergyDensityAndDirichlet

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H' : Type*} [TopologicalSpace H'] (J : ModelWithCorners ℝ F H')
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]

/-- Pointwise **energy density** $e(\varphi)(x) = \frac{1}{2} \|d\varphi_x\|_{\mathrm{HS}}^2$. -/
def harmonicEnergyDensity (φ : M → N) (x : M) : ℝ :=
  (1 / 2 : ℝ) * (mfderiv I J φ x).hilbertSchmidtNorm ^ 2

variable {I J}

/-- Definitional unfolding of `CurvatureFlows.harmonicEnergyDensity`. -/
theorem harmonicEnergyDensity_def (φ : M → N) (x : M) :
    harmonicEnergyDensity I J φ x = (1 / 2 : ℝ) * (mfderiv I J φ x).hilbertSchmidtNorm ^ 2 := by
  rw [harmonicEnergyDensity]

/-- Orthonormal-basis formula for `CurvatureFlows.harmonicEnergyDensity`. -/
theorem harmonicEnergyDensity_eq_sum (φ : M → N) (x : M) {ι : Type*}
    [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    harmonicEnergyDensity I J φ x = (1 / 2 : ℝ) * ∑ i, ‖mfderiv I J φ x (b i)‖ ^ 2 := by
  rw [harmonicEnergyDensity_def, sq_hilbertSchmidtNorm_eq_sum _ b]

/-- Nonnegativity of `CurvatureFlows.harmonicEnergyDensity`. -/
@[simp] theorem harmonicEnergyDensity_nonneg (φ : M → N) (x : M) :
    0 ≤ harmonicEnergyDensity I J φ x :=
  mul_nonneg (by positivity) (sq_nonneg _)

/-- Energy density of a constant map vanishes everywhere. -/
@[simp] theorem harmonicEnergyDensity_const (c : N) (x : M) :
    harmonicEnergyDensity I J (fun _ : M ↦ c) x = 0 := by
  simp [harmonicEnergyDensity_def, mfderiv_const, ContinuousLinearMap.hilbertSchmidtNorm_zero]

/-- Energy density of the identity map equals `(finrank ℝ E : ℝ) / 2`. -/
@[simp] theorem harmonicEnergyDensity_id (x : M) :
    harmonicEnergyDensity I I (id : M → M) x = (Module.finrank ℝ E : ℝ) / 2 := by
  rw [harmonicEnergyDensity_eq_sum _ _ (stdOrthonormalBasis ℝ (TangentSpace I x))]
  simp [(stdOrthonormalBasis ℝ (TangentSpace I x)).orthonormal.norm_eq_one,
    TauCeti.finrank_tangentSpace, mul_comm, div_eq_mul_inv]

/-- `harmonicEnergyDensity` vanishes at `x` iff `mfderiv` vanishes at `x`. -/
theorem harmonicEnergyDensity_eq_zero_iff (φ : M → N) (x : M) :
    harmonicEnergyDensity I J φ x = 0 ↔ mfderiv I J φ x = 0 := by
  rw [harmonicEnergyDensity_eq_sum _ _ (stdOrthonormalBasis ℝ (TangentSpace I x)), mul_eq_zero]
  simp only [one_div, inv_eq_zero, OfNat.ofNat_ne_zero, false_or]
  refine ⟨fun h ↦ ContinuousLinearMap.ext fun u ↦ ?_, fun h ↦ by simp [h]⟩
  have hz (i) : mfderiv I J φ x (stdOrthonormalBasis ℝ (TangentSpace I x) i) = 0 :=
    norm_eq_zero.mp <| sq_eq_zero_iff.mp <|
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp h i (Finset.mem_univ i)
  rw [← (stdOrthonormalBasis ℝ (TangentSpace I x)).sum_repr' u, map_sum]; simp [hz]

/-- Scalar reduction of energy density: `e(f)(x) = ½ ‖grad f(x)‖²`. -/
theorem harmonicEnergyDensity_scalar_eq [IsManifold I 1 M] (f : M → ℝ) (x : M) :
    harmonicEnergyDensity I 𝓘(ℝ) f x = (1 / 2 : ℝ) * ‖mgradient I f x‖ ^ 2 := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [harmonicEnergyDensity_eq_sum f x b, ← real_inner_self_eq_norm_sq,
    ← b.sum_inner_mul_inner (mgradient I f x) (mgradient I f x)]
  refine congrArg _ <| Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← real_inner_self_eq_norm_sq]
  change (mvfderiv I f x (b i) : ℝ) * (mvfderiv I f x (b i) : ℝ) = _
  rw [← inner_mgradient (b i), real_inner_comm (b i)]

/-- Euclidean / inner-product target reduction of `CurvatureFlows.harmonicEnergyDensity`. -/
theorem harmonicEnergyDensity_vectorSpace_eq_sum {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [IsManifold I 1 M] {f : M → V} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, V) f x) {κ : Type*} [Fintype κ]
    (bV : OrthonormalBasis κ ℝ V) :
    harmonicEnergyDensity I 𝓘(ℝ, V) f x =
      (1 / 2 : ℝ) * ∑ α, ‖mgradient I (fun y ↦ inner ℝ (f y) (bV α)) x‖ ^ 2 := by
  let bM := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [harmonicEnergyDensity_eq_sum f x bM]; congr 1
  have hterm (i) : ‖mfderiv I 𝓘(ℝ, V) f x (bM i)‖ ^ 2 =
      ∑ α, inner ℝ (mgradient I (fun y ↦ inner ℝ (f y) (bV α)) x) (bM i) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    change inner ℝ (mvfderiv I f x (bM i)) (mvfderiv I f x (bM i)) = _
    rw [← bV.sum_inner_mul_inner]; refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [show (fun y ↦ inner ℝ (f y) (bV α)) = (innerSL ℝ (bV α)) ∘ f from
      funext fun y ↦ real_inner_comm _ _, inner_mgradient (bM i),
      (innerSL ℝ (bV α)).mvfderiv_comp_apply hf (bM i), innerSL_apply_apply,
      real_inner_comm (mvfderiv I f x (bM i)), sq]
  simp_rw [hterm]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [← real_inner_self_eq_norm_sq, ← bM.sum_inner_mul_inner]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm (bM i), sq]

/-- Energy density of an isometric immersion equals half the domain dimension. -/
theorem harmonicEnergyDensity_of_isIsometricImmersion
    {φ : M → N} {n : ℕ∞ω} (hφ : IsIsometricImmersion I J n φ) (x : M) :
    harmonicEnergyDensity I J φ x = (Module.finrank ℝ E : ℝ) / 2 := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [harmonicEnergyDensity_eq_sum φ x b]
  have hnorm (i) : ‖mfderiv I J φ x (b i)‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, (isIsometricImmersion_iff.mp hφ).2 x (b i) (b i),
      real_inner_self_eq_norm_sq, b.orthonormal.norm_eq_one, one_pow]
  simp [hnorm, TauCeti.finrank_tangentSpace, mul_comm, div_eq_mul_inv]

/-- Energy density of a map horizontally weakly conformal at `x` with dilation `c`. -/
theorem harmonicEnergyDensity_of_isHorizontallyWeaklyConformalAtWith [FiniteDimensional ℝ F]
    {φ : M → N} {c : ℝ} {x : M}
    (hconf : TauCeti.IsHorizontallyWeaklyConformalAtWith I J φ c x) :
    harmonicEnergyDensity I J φ x = (Module.finrank ℝ F : ℝ) * c ^ 2 / 2 := by
  rw [harmonicEnergyDensity_eq_sum φ x (stdOrthonormalBasis ℝ (TangentSpace I x)),
    hconf.isHorizontallyWeaklyConformalWith_mfderiv.sum_norm_map_sq,
    TauCeti.finrank_tangentSpace, one_div, mul_comm, div_eq_mul_inv]

/-- Regularity of `harmonicEnergyDensity`: if `φ` is `C^(m + 1)` with `C^m` metrics, `e(φ)` is
`C^m`. -/
theorem contMDiff_harmonicEnergyDensity {m n : ℕ∞ω}
    [IsManifold I 1 M] [IsManifold J 1 N] [IsManifold I (m + 1) M]
    [IsContMDiffRiemannianBundle I m E (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle J m F (fun y : N ↦ TangentSpace J y)]
    {φ : M → N} (hφ : ContMDiff I J n φ) (hmn : m + 1 ≤ n) :
    ContMDiff I 𝓘(ℝ) m (harmonicEnergyDensity I J φ) := by
  classical
  have : ContMDiffVectorBundle m E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  intro x₀
  let eM := trivializationAt E (TangentSpace I : M → Type _) x₀; let bM := Module.finBasis ℝ E
  let E_f : Fin (Module.finrank ℝ E) → Π y : M, TangentSpace I y :=
    fun i y ↦ if hy : y ∈ eM.baseSet then eM.orthonormalBasis bM ⟨y, hy⟩ i else 0
  have hterm (i) : ContMDiffOn I 𝓘(ℝ) m
      (fun y ↦ inner ℝ (mfderiv I J φ y (E_f i y)) (mfderiv I J φ y (E_f i y))) eM.baseSet :=
    ContMDiffOn.inner_bundle (IB := J) (n := m) (F := F) (E := fun z : N ↦ TangentSpace J z)
      ((hφ.contMDiff_tangentMap hmn).comp_contMDiffOn (eM.contMDiffOn_orthonormalBasis bM i))
      ((hφ.contMDiff_tangentMap hmn).comp_contMDiffOn (eM.contMDiffOn_orthonormalBasis bM i))
  have hagree : ContMDiffOn I 𝓘(ℝ) m (harmonicEnergyDensity I J φ) eM.baseSet :=
    ((contMDiffOn_const (c := (1 / 2 : ℝ))).mul
      (contMDiffOn_finsetSum (t := Finset.univ) fun i _ ↦ hterm i)).congr fun y hy ↦ by
        rw [harmonicEnergyDensity_eq_sum φ y (eM.orthonormalBasis bM ⟨y, hy⟩)]
        exact congrArg ((1 / 2 : ℝ) * ·) <| Finset.sum_congr rfl fun i _ ↦ by simp [E_f, hy]
  exact hagree.contMDiffAt (eM.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' x₀))

/-- Continuity of `harmonicEnergyDensity` for `C¹` maps with continuous metrics. -/
theorem continuous_harmonicEnergyDensity
    [IsManifold I 1 M] [IsManifold J 1 N]
    [IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle J 0 F (fun y : N ↦ TangentSpace J y)]
    {φ : M → N} (hφ : ContMDiff I J 1 φ) : Continuous (harmonicEnergyDensity I J φ) := by
  have : IsManifold I (0 + 1) M := by simpa using ‹IsManifold I 1 M›
  have : IsManifold J (0 + 1) N := by simpa using ‹IsManifold J 1 N›
  exact (contMDiff_harmonicEnergyDensity (m := 0) hφ (by simp)).continuous

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
/-- Conformal rescaling law for `harmonicEnergyDensity`:
$e_{f g}(\varphi)(x) = f(x)^{-1} e_g(\varphi)(x)$. -/
theorem harmonicEnergyDensity_rescale [IsManifold I 1 M]
    (g : Bundle.ContMDiffRiemannianMetric I 1 E (fun x : M ↦ TangentSpace I x))
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 1 f) (hf_pos : ∀ x, 0 < f x) (φ : M → N) (x : M) :
    harmonicEnergyDensity I J (φ ∘ TauCeti.WithMetric.ofWithMetric)
        (TauCeti.WithMetric.toWithMetric (g.rescale f hf hf_pos) x) =
      (f x)⁻¹ * harmonicEnergyDensity I J (φ ∘ TauCeti.WithMetric.ofWithMetric)
        (TauCeti.WithMetric.toWithMetric g x) := by
  let bg := stdOrthonormalBasis ℝ (TangentSpace I (TauCeti.WithMetric.toWithMetric g x))
  let s : ℝ := (Real.sqrt (f x))⁻¹
  have hs_pos : 0 < s := inv_pos.2 (Real.sqrt_pos.2 (hf_pos x))
  have hss : s ^ 2 = (f x)⁻¹ := by dsimp [s]; rw [inv_pow, Real.sq_sqrt (hf_pos x).le]
  let e_lin : TangentSpace I (TauCeti.WithMetric.toWithMetric g x) ≃ₗ[ℝ]
      TangentSpace I (TauCeti.WithMetric.toWithMetric (g.rescale f hf hf_pos) x) :=
    { toFun := fun v ↦ s • v, invFun := fun w ↦ s⁻¹ • w, map_add' := smul_add s,
      map_smul' := smul_comm s, left_inv := inv_smul_smul₀ hs_pos.ne',
      right_inv := smul_inv_smul₀ hs_pos.ne' }
  let d1 := mfderiv I I TauCeti.WithMetric.ofWithMetric (TauCeti.WithMetric.toWithMetric g x)
  have h_e (u) : mfderiv I I TauCeti.WithMetric.ofWithMetric
      (TauCeti.WithMetric.toWithMetric (g.rescale f hf hf_pos) x) (e_lin u) = s • d1 u := by
    rw [TauCeti.WithMetric.mfderiv_ofWithMetric_apply,
      TauCeti.WithMetric.mfderiv_ofWithMetric_apply]; rfl
  let bg' := bg.map <| e_lin.isometryOfInner fun v w ↦ by
    rw [TauCeti.WithMetric.inner_rescale, TauCeti.WithMetric.inner_def, h_e v, h_e w,
      map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul,
      show f x * (s * (s * g.inner x (d1 v) (d1 w))) = (f x * s ^ 2) * g.inner x (d1 v) (d1 w)
        by ring,
      hss, mul_inv_cancel₀ (hf_pos x).ne', one_mul]
  rw [harmonicEnergyDensity_eq_sum _ _ bg', harmonicEnergyDensity_eq_sum _ _ bg,
    ← mul_assoc, mul_comm (f x)⁻¹ (1 / 2 : ℝ), mul_assoc]
  congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [DFunLike.congr_fun (TauCeti.WithMetric.mfderiv_comp_ofWithMetric (I' := J) φ
      (TauCeti.WithMetric.toWithMetric (g.rescale f hf hf_pos) x)) (bg' i),
    DFunLike.congr_fun (TauCeti.WithMetric.mfderiv_comp_ofWithMetric (I' := J) φ
      (TauCeti.WithMetric.toWithMetric g x)) (bg i)]
  simp only [ContinuousLinearMap.comp_apply]
  have hbg : mfderiv I I TauCeti.WithMetric.ofWithMetric
      (TauCeti.WithMetric.toWithMetric (g.rescale f hf hf_pos) x) (bg' i) = s • d1 (bg i) :=
    h_e (bg i)
  rw [hbg, map_smul, norm_smul, Real.norm_of_nonneg hs_pos.le, mul_pow, hss]

section DirichletEnergy

variable (I J)
variable [IsManifold I 1 M] [LindelofSpace M] [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- **Dirichlet energy on a subset** $E_s(\varphi) = \int_s e(\varphi)\, dV_g$. -/
def harmonicEnergyOn (φ : M → N) (s : Set M) : ℝ :=
  ∫ x in s, harmonicEnergyDensity I J φ x ∂riemannianVolume I M

/-- **Total Dirichlet energy** $E(\varphi) = \int_M e(\varphi)\, dV_g$. -/
def harmonicEnergy (φ : M → N) : ℝ :=
  ∫ x, harmonicEnergyDensity I J φ x ∂riemannianVolume I M

variable {I J}

/-- Definitional unfolding of `CurvatureFlows.harmonicEnergyOn`. -/
theorem harmonicEnergyOn_def (φ : M → N) (s : Set M) :
    harmonicEnergyOn I J φ s = ∫ x in s, harmonicEnergyDensity I J φ x ∂riemannianVolume I M := by
  rw [harmonicEnergyOn]

/-- Definitional unfolding of `CurvatureFlows.harmonicEnergy`. -/
theorem harmonicEnergy_def (φ : M → N) :
    harmonicEnergy I J φ = ∫ x, harmonicEnergyDensity I J φ x ∂riemannianVolume I M := by
  rw [harmonicEnergy]

/-- `harmonicEnergyOn` over `Set.univ` equals `harmonicEnergy`. -/
@[simp] theorem harmonicEnergyOn_univ (φ : M → N) :
    harmonicEnergyOn I J φ Set.univ = harmonicEnergy I J φ := by
  rw [harmonicEnergyOn_def, Measure.restrict_univ, harmonicEnergy_def]

/-- Nonnegativity of `CurvatureFlows.harmonicEnergy`. -/
@[simp] theorem harmonicEnergy_nonneg (φ : M → N) : 0 ≤ harmonicEnergy I J φ :=
  integral_nonneg fun x ↦ harmonicEnergyDensity_nonneg φ x

/-- Nonnegativity of `CurvatureFlows.harmonicEnergyOn`. -/
@[simp] theorem harmonicEnergyOn_nonneg (φ : M → N) (s : Set M) : 0 ≤ harmonicEnergyOn I J φ s :=
  integral_nonneg fun _ ↦ harmonicEnergyDensity_nonneg _ _

/-- Dirichlet energy of a constant map vanishes. -/
@[simp] theorem harmonicEnergy_const (c : N) : harmonicEnergy I J (fun _ : M ↦ c) = 0 := by
  simp [harmonicEnergy_def]

/-- Dirichlet energy of the identity map on a compact manifold equals
`(finrank ℝ E / 2) * riemannianTotalVolume I M`. -/
theorem harmonicEnergy_id [CompactSpace M] :
    harmonicEnergy I I (id : M → M) =
      ((Module.finrank ℝ E : ℝ) / 2) * TauCeti.riemannianTotalVolume I M := by
  simp only [harmonicEnergy_def, harmonicEnergyDensity_id, integral_const, smul_eq_mul,
    TauCeti.riemannianTotalVolume_def, Measure.real_def, mul_comm]

/-- On a closed connected Riemannian manifold, a `C¹` map has zero Dirichlet energy iff it is
constant. -/
theorem harmonicEnergy_eq_zero_iff_const
    [CompactSpace M] [PreconnectedSpace M] [Nonempty M] [IsManifold J 1 N]
    [IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle J 0 F (fun y : N ↦ TangentSpace J y)]
    {φ : M → N} (hφ : ContMDiff I J 1 φ) :
    harmonicEnergy I J φ = 0 ↔ ∃ c : N, ∀ x : M, φ x = c := by
  refine ⟨fun h0 ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
  · have hcont := continuous_harmonicEnergyDensity hφ
    have hint := hcont.integrable_of_hasCompactSupport (μ := riemannianVolume I M)
      (HasCompactSupport.of_compactSpace _)
    have hzero (x : M) : harmonicEnergyDensity I J φ x = 0 := by_contra fun hne ↦ by
      have hlin := TauCeti.lintegral_riemannianVolume_pos (I := I) hcont
        ⟨x, lt_of_le_of_ne (harmonicEnergyDensity_nonneg φ x) (Ne.symm hne)⟩
      rw [← ofReal_integral_eq_lintegral_ofReal hint
        (Filter.Eventually.of_forall (harmonicEnergyDensity_nonneg φ)), ← harmonicEnergy_def,
        h0, ENNReal.ofReal_zero] at hlin
      exact lt_irrefl _ hlin
    obtain ⟨x₀⟩ := ‹Nonempty M›
    exact ⟨φ x₀, fun x ↦ (hφ.mdifferentiable one_ne_zero).apply_eq_of_mfderiv_eq_zero
      (fun y ↦ (harmonicEnergyDensity_eq_zero_iff φ y).mp (hzero y)) x x₀⟩
  · rw [show φ = fun _ ↦ c from funext hc, harmonicEnergy_const]

end DirichletEnergy

end EnergyDensityAndDirichlet

section ConformalInvariance

/-- **Conformal invariance of Dirichlet energy in domain dimension two (`C¹` metric).** -/
theorem harmonicEnergy_rescale_of_finrank_eq_two
    {E H M F H' N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] [LindelofSpace M] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
    [TopologicalSpace N] [ChartedSpace H' N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)] (hdim : Module.finrank ℝ E = 2)
    (g : Bundle.ContMDiffRiemannianMetric I 1 E (fun x : M ↦ TangentSpace I x))
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 1 f) (hf_pos : ∀ x, 0 < f x) (φ : M → N) :
    harmonicEnergy I J (φ ∘ TauCeti.WithMetric.ofWithMetric :
        TauCeti.WithMetric (g.rescale f hf hf_pos) → N) =
      harmonicEnergy I J (φ ∘ TauCeti.WithMetric.ofWithMetric : TauCeti.WithMetric g → N) := by
  let ψ : M → ℝ := fun y ↦ (f y)⁻¹ * harmonicEnergyDensity I J
    (φ ∘ TauCeti.WithMetric.ofWithMetric) (TauCeti.WithMetric.toWithMetric g y)
  have hlhs : harmonicEnergy I J (φ ∘ TauCeti.WithMetric.ofWithMetric :
        TauCeti.WithMetric (g.rescale f hf hf_pos) → N) =
      ∫ x : TauCeti.WithMetric (g.rescale f hf hf_pos), ψ x.ofWithMetric
        ∂riemannianVolume I (TauCeti.WithMetric (g.rescale f hf hf_pos)) := by
    rw [harmonicEnergy_def]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦
      harmonicEnergyDensity_rescale g hf hf_pos φ x.ofWithMetric)
  rw [hlhs, TauCeti.WithMetric.integral_riemannianVolume_rescale (I := I) (g := g) (hf := hf)
    (hf_pos := hf_pos) ψ, harmonicEnergy_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only [ψ]; rw [smul_eq_mul, hdim]; norm_num
  rw [← mul_assoc, mul_inv_cancel₀ (hf_pos x.ofWithMetric).ne', one_mul]

end ConformalInvariance

/-! ### 2. Stress–energy tensor and first variation of Dirichlet energy -/

section StressEnergy

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H' : Type*} [TopologicalSpace H'] (J : ModelWithCorners ℝ F H')
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]

/-- The **Baird–Eells stress–energy tensor**
$S_\varphi(u, v) = e(\varphi)\langle u, v\rangle - \langle d\varphi(u), d\varphi(v)\rangle$. -/
def harmonicStressEnergy (φ : M → N) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  harmonicEnergyDensity I J φ x • (innerSL ℝ : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) -
    (innerSL ℝ : TangentSpace J (φ x) →L[ℝ] TangentSpace J (φ x) →L[ℝ] ℝ).bilinearComp
      (mfderiv I J φ x) (mfderiv I J φ x)

variable {I J}

/-- Definitional unfolding of `CurvatureFlows.harmonicStressEnergy`. -/
theorem harmonicStressEnergy_def (φ : M → N) (x : M) :
    harmonicStressEnergy I J φ x =
      harmonicEnergyDensity I J φ x •
          (innerSL ℝ : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) -
        (innerSL ℝ : TangentSpace J (φ x) →L[ℝ] TangentSpace J (φ x) →L[ℝ] ℝ).bilinearComp
          (mfderiv I J φ x) (mfderiv I J φ x) := by rw [harmonicStressEnergy]

/-- Pointwise evaluation of `CurvatureFlows.harmonicStressEnergy`. -/
@[simp, grind =] theorem harmonicStressEnergy_apply (φ : M → N) (x : M) (u v : TangentSpace I x) :
    harmonicStressEnergy I J φ x u v =
      harmonicEnergyDensity I J φ x * inner ℝ u v -
        inner ℝ (mfderiv I J φ x u) (mfderiv I J φ x v) := by
  rw [harmonicStressEnergy_def, sub_apply, sub_apply, smul_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply, innerSL_apply_apply]

/-- Symmetry of `CurvatureFlows.harmonicStressEnergy`. -/
theorem harmonicStressEnergy_symm (φ : M → N) (x : M) (u v : TangentSpace I x) :
    harmonicStressEnergy I J φ x u v = harmonicStressEnergy I J φ x v u := by
  simp only [harmonicStressEnergy_apply, real_inner_comm]

/-- Trace of the stress–energy tensor:
$\mathrm{tr}(S_\varphi)(x) = (\frac{m}{2} - 1)\|d\varphi_x\|_{\mathrm{HS}}^2$. -/
theorem sum_harmonicStressEnergy_eq (φ : M → N) (x : M) {ι : Type*}
    [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    ∑ i, harmonicStressEnergy I J φ x (b i) (b i) =
      ((Module.finrank ℝ E : ℝ) / 2 - 1) * (mfderiv I J φ x).hilbertSchmidtNorm ^ 2 := by
  have hcard : (Finset.univ : Finset ι).card = Module.finrank ℝ E := by
    rw [Finset.card_univ, ← Module.finrank_eq_card_basis b.toBasis, TauCeti.finrank_tangentSpace]
  have htr : ∑ i, inner ℝ (b i) (b i) = (Module.finrank ℝ E : ℝ) := by
    simp [b.orthonormal.norm_eq_one, hcard]
  have hhs : ∑ i, inner ℝ (mfderiv I J φ x (b i)) (mfderiv I J φ x (b i)) =
      (mfderiv I J φ x).hilbertSchmidtNorm ^ 2 := by
    rw [sq_hilbertSchmidtNorm_eq_sum _ b]; simp only [real_inner_self_eq_norm_sq]
  simp only [harmonicStressEnergy_apply, Finset.sum_sub_distrib, ← Finset.mul_sum, htr, hhs,
    harmonicEnergyDensity_def]; ring

/-- Vanishing of the stress–energy tensor for a conformal map on a two-dimensional domain. -/
theorem harmonicStressEnergy_eq_zero_of_conformalAt
    (hdim : Module.finrank ℝ E = 2) {φ : M → N} {x : M} {c : ℝ}
    (hconf : ∀ u v : TangentSpace I x, inner ℝ (mfderiv I J φ x u) (mfderiv I J φ x v) =
      c * inner ℝ u v) :
    harmonicStressEnergy I J φ x = 0 := by
  ext u v; let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have he : harmonicEnergyDensity I J φ x = c := by
    rw [harmonicEnergyDensity_eq_sum φ x b]
    have hnorm (i) : ‖mfderiv I J φ x (b i)‖ ^ 2 = c := by
      rw [← real_inner_self_eq_norm_sq, hconf, real_inner_self_eq_norm_sq,
        b.orthonormal.norm_eq_one, one_pow, mul_one]
    have hcard : (Finset.univ : Finset (Fin (Module.finrank ℝ (TangentSpace I x)))).card = 2 := by
      rw [Finset.card_univ, Fintype.card_fin, TauCeti.finrank_tangentSpace, hdim]
    simp only [hnorm, Finset.sum_const, nsmul_eq_mul, hcard, Nat.cast_ofNat]; ring
  simp [he, hconf]

/-- Vanishing of the stress–energy tensor for a horizontally weakly conformal map between
two-dimensional Riemannian manifolds. -/
theorem harmonicStressEnergy_eq_zero_of_isHorizontallyWeaklyConformalAtWith
    [FiniteDimensional ℝ F] (hdimE : Module.finrank ℝ E = 2) (hdimF : Module.finrank ℝ F = 2)
    {φ : M → N} {c : ℝ} {x : M}
    (hconf : TauCeti.IsHorizontallyWeaklyConformalAtWith I J φ c x) :
    harmonicStressEnergy I J φ x = 0 := by
  refine harmonicStressEnergy_eq_zero_of_conformalAt hdimE (c := c ^ 2) fun u v ↦ ?_
  have hmc := hconf.isHorizontallyWeaklyConformalWith_mfderiv
  rcases hmc.nonneg.eq_or_lt with rfl | hpos
  · simp [hmc.eq_zero_of_eq_zero rfl]
  · have hfd : Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ (TangentSpace J (φ x)) := by
      rw [TauCeti.finrank_tangentSpace, TauCeti.finrank_tangentSpace, hdimE, hdimF]
    have hker : (mfderiv I J φ x).ker = ⊥ := LinearMap.ker_eq_bot.mpr <|
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfd).mpr
        (hmc.surjective_of_pos hpos)
    exact hmc.inner_map_map (by simp [hker]) (by simp [hker])

end StressEnergy

section FirstVariation

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

omit [FiniteDimensional ℝ E] in
private lemma curveVelocity_prod_left
    {Φ : ℝ → M → N} {s₀ : ℝ} {x : M}
    (hΦ : ContMDiffAt (𝓘(ℝ).prod I) J 1 (Function.uncurry Φ) (s₀, x)) :
    curveVelocity J (fun r ↦ Φ r x) s₀ =
      mfderiv (𝓘(ℝ).prod I) J (Function.uncurry Φ) (s₀, x)
        (((1 : ℝ), (0 : E)) : TangentSpace (𝓘(ℝ).prod I) (s₀, x)) := by
  have hcomp := (hΦ.mdifferentiableAt one_ne_zero).hasMFDerivAt.comp s₀
    ((hasMFDerivAt_id s₀).prodMk (hasMFDerivAt_const x s₀))
  rw [curveVelocity_apply, show (fun r ↦ Φ r x) =
    Function.uncurry Φ ∘ fun y ↦ (id y, x) from rfl, hcomp.mfderiv]; rfl

omit [FiniteDimensional ℝ E] in
private lemma mfderiv_prod_right
    {Φ : ℝ → M → N} {s : ℝ} {x : M}
    (hΦ : ContMDiffAt (𝓘(ℝ).prod I) J 1 (Function.uncurry Φ) (s, x)) (v : TangentSpace I x) :
    mfderiv I J (Φ s) x v =
      mfderiv (𝓘(ℝ).prod I) J (Function.uncurry Φ) (s, x)
        (((0 : ℝ), (v : E)) : TangentSpace (𝓘(ℝ).prod I) (s, x)) := by
  have hcomp := (hΦ.mdifferentiableAt one_ne_zero).hasMFDerivAt.comp x
    ((hasMFDerivAt_const s x).prodMk (hasMFDerivAt_id x))
  rw [show Φ s = Function.uncurry Φ ∘ Prod.mk s from rfl, hcomp.mfderiv]; rfl

private lemma harmonicEnergyDensity_prod_reg [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    [IsManifold J 2 N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)]
    {Φ : ℝ → M → N} {U : Set ℝ} (hU : IsOpen U)
    (hΦ : ContMDiffOn (𝓘(ℝ).prod I) J 2 (Function.uncurry Φ) (U ×ˢ Set.univ)) :
    ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (fun p : ℝ × M ↦ harmonicEnergyDensity I J (Φ p.1) p.2)
        (U ×ˢ Set.univ) ∧
      ContinuousOn (fun p : ℝ × M ↦
        mvfderiv (𝓘(ℝ).prod I) (fun q : ℝ × M ↦ harmonicEnergyDensity I J (Φ q.1) q.2) p
          (((1 : ℝ), (0 : E)) : TangentSpace (𝓘(ℝ).prod I) p)) (U ×ˢ Set.univ) ∧
      ∀ s ∈ U, ∀ x : M, HasDerivAt (fun r ↦ harmonicEnergyDensity I J (Φ r) x)
        (mvfderiv (𝓘(ℝ).prod I)
          (fun q : ℝ × M ↦ harmonicEnergyDensity I J (Φ q.1) q.2) (s, x)
          (((1 : ℝ), (0 : E)) : TangentSpace (𝓘(ℝ).prod I) (s, x))) s := by
  classical
  have : IsManifold I (1 + 1) M := IsManifold.of_le (n := 2) (by norm_num)
  have : IsManifold J (1 + 1) N := IsManifold.of_le (n := 2) (by norm_num)
  have : IsManifold (𝓘(ℝ).prod I) (1 + 1) (ℝ × M) := inferInstance
  have : ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  let Hfun : ℝ × M → ℝ := fun p ↦ harmonicEnergyDensity I J (Φ p.1) p.2
  have hH : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) 1 Hfun (U ×ˢ Set.univ) := by
    rintro ⟨s₀, x₀⟩ ⟨hs₀, -⟩; refine ContMDiffAt.contMDiffWithinAt ?_
    let eM := trivializationAt E (TangentSpace I : M → Type _) x₀; let bM := Module.finBasis ℝ E
    let E_f : Fin (Module.finrank ℝ E) → Π y : M, TangentSpace I y :=
      fun i y ↦ if hy : y ∈ eM.baseSet then eM.orthonormalBasis bM ⟨y, hy⟩ i else 0
    have hnbhd : U ×ˢ eM.baseSet ∈ 𝓝 (s₀, x₀) :=
      (hU.prod eM.open_baseSet).mem_nhds ⟨hs₀, FiberBundle.mem_baseSet_trivializationAt' x₀⟩
    have hΦ_at := hΦ.contMDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hs₀, Set.mem_univ x₀⟩)
    have hterm (i) : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (fun p : ℝ × M ↦
        inner ℝ (mfderiv I J (Φ p.1) p.2 (E_f i p.2))
          (mfderiv I J (Φ p.1) p.2 (E_f i p.2))) (s₀, x₀) := by
      have hg₁ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ).tangent 1
          (fun p : ℝ × M ↦ (⟨p.1, (0 : ℝ)⟩ : TangentBundle 𝓘(ℝ) ℝ)) :=
        (Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ) : ℝ → Type _)).comp contMDiff_fst
      have hsec := (contMDiff_equivTangentBundleProd_symm.comp_contMDiffOn
        (hg₁.contMDiffOn.prodMk ((eM.contMDiffOn_orthonormalBasis bM i).comp
          (contMDiff_snd.contMDiffOn (s := U ×ˢ eM.baseSet)) fun _ hp ↦ hp.2))).contMDiffAt
            hnbhd
      have htan := hΦ_at.contMDiffAt_tangentMap (X := (⟨(s₀, x₀), (((0 : ℝ), (E_f i x₀ : E)) :
        TangentSpace (𝓘(ℝ).prod I) (s₀, x₀))⟩ : TangentBundle (𝓘(ℝ).prod I) (ℝ × M)))
        (m := 1) (by norm_num)
      have hpush : ContMDiffAt (𝓘(ℝ).prod I) J.tangent 1
          (fun p : ℝ × M ↦ TotalSpace.mk' F (E := TangentSpace J) (Φ p.1 p.2)
            (mfderiv I J (Φ p.1) p.2 (E_f i p.2))) (s₀, x₀) := by
        refine (htan.comp (s₀, x₀) hsec).congr_of_eventuallyEq ?_
        filter_upwards [hnbhd] with p hp
        have hΦp := (hΦ.contMDiffAt ((hU.prod isOpen_univ).mem_nhds
          ⟨hp.1, Set.mem_univ p.2⟩)).of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)
        exact congrArg (TotalSpace.mk' F (E := TangentSpace J) (Φ p.1 p.2))
          (mfderiv_prod_right hΦp (E_f i p.2))
      exact ContMDiffAt.inner_bundle (IB := J) (F := F) (E := fun z : N ↦ TangentSpace J z)
        hpush hpush
    refine ((contMDiffAt_const (c := (1 / 2 : ℝ))).mul
      (contMDiffAt_finsetSum (t := Finset.univ) fun i _ ↦ hterm i)).congr_of_eventuallyEq ?_
    filter_upwards [hnbhd] with p hp
    rw [show Hfun p = _ from harmonicEnergyDensity_eq_sum (Φ p.1) p.2
      (eM.orthonormalBasis bM ⟨p.2, hp.2⟩)]
    exact congrArg ((1 / 2 : ℝ) * ·) <| Finset.sum_congr rfl fun i _ ↦ by simp [E_f, hp.2]
  have hvec : ContMDiff (𝓘(ℝ).prod I) (𝓘(ℝ).prod I).tangent 0
      (fun p : ℝ × M ↦ (⟨p, (((1 : ℝ), (0 : E)) : TangentSpace (𝓘(ℝ).prod I) p)⟩ :
        TangentBundle (𝓘(ℝ).prod I) (ℝ × M))) :=
    contMDiff_equivTangentBundleProd_symm.comp
      (((contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const).comp contMDiff_fst).prodMk
        ((Bundle.contMDiff_zeroSection ℝ (TangentSpace I : M → Type _)).comp contMDiff_snd))
  refine ⟨hH, (hH.contMDiffOn_mvfderiv_apply (hU.prod isOpen_univ) hvec.contMDiffOn
    (by simp)).continuousOn, fun s hs x ↦ ?_⟩
  have hHs := hH.contMDiffAt (x := (s, x)) ((hU.prod isOpen_univ).mem_nhds ⟨hs, Set.mem_univ x⟩)
  have hmk : HasMFDerivAt 𝓘(ℝ) (𝓘(ℝ).prod I) (fun r : ℝ ↦ (r, x)) s
      ((1 : ℝ →L[ℝ] ℝ).smulRight (((1 : ℝ), (0 : E)) : TangentSpace (𝓘(ℝ).prod I) (s, x))) :=
    ((hasMFDerivAt_id s).prodMk (hasMFDerivAt_const x s)).congr_mfderiv
      (ContinuousLinearMap.ext_ring <| by
        change (1, (0 : E)) = (1 : ℝ) • ((1 : ℝ), (0 : E)); rw [one_smul])
  exact hasDerivAt_comp_curve (hHs.mdifferentiableAt one_ne_zero) hmk

private lemma inner_tensionField_curveVelocity_eq_zero
    [IsManifold I ∞ M] [I.Boundaryless] [T2Space M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    [FiniteDimensional ℝ F] [J.Boundaryless] [IsManifold J 2 N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)]
    {Φ : ℝ → M → N}
    (hΦ : ∀ x : M, ContMDiffAt (𝓘(ℝ).prod I) J 2 (Function.uncurry Φ) (0, x)) :
    ContMDiff I I.tangent 1
        (T% fun y ↦ (mfderiv I J (Φ 0) y).adjoint (curveVelocity J (fun r ↦ Φ r y) 0)) ∧
      ∀ x : M, HasDerivAt (fun r ↦ harmonicEnergyDensity I J (Φ r) x)
        (divergence I (fun y ↦ (mfderiv I J (Φ 0) y).adjoint
              (curveVelocity J (fun r ↦ Φ r y) 0)) x -
          inner ℝ (tensionField I J (Φ 0) x) (curveVelocity J (fun r ↦ Φ r x) 0)) 0 := by
  classical
  have : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold J (1 + 1) N := IsManifold.of_le (n := 2) (by norm_num)
  let φ₀ := Φ 0
  have hφ₀ : ContMDiff I J 2 φ₀ := fun x ↦ (hΦ x).comp x (contMDiffAt_const.prodMk contMDiffAt_id)
  let φ₀m : C^1⟮I, M; J, N⟯ := ⟨φ₀, hφ₀.of_le (by simp)⟩
  let V : (y : M) → TangentSpace J (φ₀ y) := fun y ↦ curveVelocity J (fun r ↦ Φ r y) 0
  have hV : ContMDiff I J.tangent 1
      (fun y ↦ TotalSpace.mk' F (E := TangentSpace J) (φ₀ y) (V y)) := fun y ↦ by
    have htan := (hΦ y).contMDiffAt_tangentMap (X := (⟨((0 : ℝ), y), (((1 : ℝ), (0 : E)) :
      TangentSpace (𝓘(ℝ).prod I) ((0 : ℝ), y))⟩ : TangentBundle (𝓘(ℝ).prod I) (ℝ × M)))
      (m := 1) (by norm_num)
    have hsec := (contMDiff_equivTangentBundleProd_symm (n := 1)).contMDiffAt.comp y <|
      (contMDiff_const (n := 1) (c := (⟨(0 : ℝ), (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ) ℝ)))
        |>.contMDiffAt.prodMk
          (Bundle.contMDiff_zeroSection (n := 1) ℝ (TangentSpace I : M → Type _)).contMDiffAt
    refine (htan.comp y hsec).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ ?_)
    exact congrArg (TotalSpace.mk' F (E := TangentSpace J) (φ₀ z))
      (curveVelocity_prod_left ((hΦ z).of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)))
  let X : (y : M) → TangentSpace I y := fun y ↦ (mfderiv I J φ₀ y).adjoint (V y)
  have hX : ContMDiff I I.tangent 1 (T% X) := fun y ↦ (hφ₀ y).mfderiv_adjoint_apply (n := 1) (hV y)
  refine ⟨hX, fun x ↦ ?_⟩
  have hcovM := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have hcovP := (isMetricCompatible_leviCivitaConnection (I := J) (M := N)).pullback φ₀m
    (φ₀m.contMDiff.mdifferentiable one_ne_zero)
  have hVm : MDifferentiable I (I.prod 𝓘(ℝ, F))
      (fun y ↦ TotalSpace.mk' F (E := (φ₀m : M → N) *ᵖ (TangentSpace J : N → Type _)) y (V y)) :=
    fun y ↦ ((Bundle.Pullback.contMDiffAt_iff φ₀m (φ₀m.contMDiff y)).mpr
      ⟨contMDiffAt_id, hV y⟩).mdifferentiableAt one_ne_zero
  have hXd : MDiffAt (T% X) x := (hX x).mdifferentiableAt one_ne_zero
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hterm (i) : inner ℝ (leviCivitaConnection I M X x (b i)) (b i) =
      inner ℝ ((leviCivitaConnection J N).pullback I φ₀m V x (b i)) (mfderiv I J φ₀ x (b i)) +
        inner ℝ (V x) (mapSecondFundamentalForm I J φ₀ x (b i) (b i)) := by
    obtain ⟨W, hWc, hWx⟩ := FiberBundle.exists_contMDiff_section_eq I E (1 : ℕ∞ω) (b i)
    have hWd : MDiffAt (T% W) x := (hWc x).mdifferentiableAt one_ne_zero
    let S : Π y : M, ((φ₀m : M → N) *ᵖ (TangentSpace J : N → Type _)) y :=
      fun y ↦ mfderiv I J φ₀m y (W y)
    have hSm : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
        (fun y ↦ TotalSpace.mk' F (E := (φ₀m : M → N) *ᵖ (TangentSpace J : N → Type _)) y (S y))
        x := ((Bundle.Pullback.contMDiffAt_iff φ₀m (φ₀m.contMDiff x)).mpr ⟨contMDiffAt_id,
      ((hφ₀.contMDiff_tangentMap (m := 1) (by norm_num)).comp hWc) x⟩).mdifferentiableAt one_ne_zero
    have hL := hcovM.mvfderiv_inner_eq (fun _ ↦ b i) hXd hWd
    have hR := hcovP.mvfderiv_inner_eq (fun _ ↦ b i) (hVm x) hSm
    rw [show (fun y ↦ inner ℝ (X y) (W y)) =
        fun y ↦ inner ℝ ((V y : ((φ₀m : M → N) *ᵖ (TangentSpace J : N → Type _)) y)) (S y) from
      funext fun y ↦ ContinuousLinearMap.adjoint_inner_left (mfderiv I J φ₀ y) (W y) (V y)] at hL
    have hsplit := pullback_leviCivitaConnection_mfderiv_eq_add_mapSecondFundamentalForm
      (I := I) (J := J) φ₀m (hφ₀ x) hWd (b i)
    have hcancel : inner ℝ ((V x : ((φ₀m : M → N) *ᵖ (TangentSpace J : N → Type _)) x))
        (mfderiv I J φ₀m x (leviCivitaConnection I M W x (b i))) =
        inner ℝ (X x) (leviCivitaConnection I M W x (b i)) :=
      (ContinuousLinearMap.adjoint_inner_left (mfderiv I J φ₀ x) _ (V x)).symm
    change _ = inner ℝ _ _ + inner ℝ (V x) (pullback I (leviCivitaConnection J N) φ₀m
      (fun y ↦ mfderiv I J φ₀m y (W y)) x (b i)) at hR
    rw [hsplit, inner_add_right, hcancel] at hR
    have heq := hL.symm.trans hR; dsimp only [S] at heq; rw [hWx] at heq
    change inner ℝ (leviCivitaConnection I M X x (b i)) (b i) + _ =
      inner ℝ ((leviCivitaConnection J N).pullback I φ₀m V x (b i)) (mfderiv I J φ₀ x (b i)) +
      (_ + inner ℝ (V x) (mapSecondFundamentalForm I J φ₀ x (b i) (b i))) at heq
    linarith
  have hdiv : divergence I X x =
      (∑ i, inner ℝ ((leviCivitaConnection J N).pullback I φ₀m V x (b i))
        (mfderiv I J φ₀ x (b i))) + inner ℝ (tensionField I J φ₀ x) (V x) := by
    rw [divergence_eq_sum_inner I X x b]
    simp_rw [hterm, Finset.sum_add_distrib, ← inner_sum, ← tensionField_eq_sum b,
      real_inner_comm (V x)]
  obtain ⟨uΦ, huΦ, hΦu⟩ := (contMDiffAt_iff_contMDiffOn_nhds (by simp)).mp (hΦ x)
  have hΦ_nhds : ∀ᶠ p in 𝓝 ((0 : ℝ), x), ContMDiffAt (𝓘(ℝ).prod I) J 2 (Function.uncurry Φ) p :=
    Filter.eventually_of_mem (interior_mem_nhds.mpr huΦ) fun _ hp ↦
      (hΦu.mono interior_subset).contMDiffAt (isOpen_interior.mem_nhds hp)
  have hderiv_i (i) : HasDerivAt (fun r ↦ ‖mfderiv I J (Φ r) x (b i)‖ ^ 2)
      (2 * inner ℝ ((leviCivitaConnection J N).pullback I φ₀m V x (b i))
        (mfderiv I J φ₀ x (b i))) 0 := by
    obtain ⟨γ, hγ0, hγc, hγv⟩ := exists_contMDiffAt_curveVelocity_eq (I := I)
      (n := 2) (by simp) x (b i) 0
    let G : ℝ → ℝ → N := fun s t ↦ Φ s (γ t)
    have hG : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) J 2 (fun z : ℝ × ℝ ↦ G z.1 z.2) (0, 0) :=
      ((show ((0 : ℝ), γ 0) = (0, x) by simp [hγ0]) ▸ hΦ x).comp (0, 0)
        (contDiff_fst.contDiffAt.contMDiffAt.prodMk
          (hγc.comp (0, 0) contDiff_snd.contDiffAt.contMDiffAt))
    have hvel := hasDerivAt_norm_sq_curveVelocity (I := J) (F := G) (t := 0) hG
    have hnorm_b {y₁ y₂ : N} (hy : y₁ = y₂) (u : F) :
        @norm (TangentSpace J y₁) _ u = @norm (TangentSpace J y₂) _ u := by cases hy; rfl
    have hinner_b {y₁ y₂ : N} (hy : y₁ = y₂) (u v : F) :
        @inner ℝ (TangentSpace J y₁) _ u v = @inner ℝ (TangentSpace J y₂) _ u v := by cases hy; rfl
    have hcurve_eq : ∀ᶠ s in 𝓝 (0 : ℝ),
        ‖curveVelocity J (G s) 0‖ ^ 2 = ‖mfderiv I J (Φ s) x (b i)‖ ^ 2 := by
      filter_upwards [(continuousAt_id.prodMk (continuousAt_const (y := x))).eventually hΦ_nhds]
        with s hs
      have hΦs :=
        (hs.comp x (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt two_ne_zero
      rw [← curveVelocityWithin_univ, show G s = Φ s ∘ γ from rfl,
        curveVelocityWithin_map (hγ0 ▸ hΦs) uniqueDiffWithinAt_univ
          (hγc.mdifferentiableAt two_ne_zero).mdifferentiableWithinAt,
        curveVelocityWithin_univ, hγ0, hγv]
      exact congrArg (· ^ 2) (hnorm_b (congrArg (Φ s) hγ0) _)
    have hG0 : curveVelocity J (G 0) 0 = mfderiv I J φ₀ x (b i) := by
      rw [← curveVelocityWithin_univ, show G 0 = φ₀ ∘ γ from rfl,
        curveVelocityWithin_map ((hφ₀ (γ 0)).mdifferentiableAt two_ne_zero)
          uniqueDiffWithinAt_univ (hγc.mdifferentiableAt two_ne_zero).mdifferentiableWithinAt,
        curveVelocityWithin_univ, hγ0, hγv]
    have halong :
        alongCurve (leviCivitaConnection J N) (G 0) (variationField J G) 0 =
        (leviCivitaConnection J N).pullback I φ₀m V x (b i) := by
      have hpb := pullback_apply_curveVelocity_eq_alongCurve
        (leviCivitaConnection J N) φ₀m (hγc.mdifferentiableAt two_ne_zero)
        ((hφ₀ (γ 0)).mdifferentiableAt two_ne_zero) (hγ0.symm ▸ hVm x)
      rw [hγ0, hγv] at hpb
      exact hpb ▸ alongCurve_congr (leviCivitaConnection J N) (G 0) (variationField J G)
        (Filter.Eventually.of_forall fun t ↦ variationField_apply G t)
    refine (hvel.congr_of_eventuallyEq (hcurve_eq.mono fun _ h ↦ h.symm)).congr_deriv ?_
    rw [halong, hG0]; exact congrArg (2 * ·) (hinner_b (congrArg φ₀ hγ0) _ _)
  have hhalf := (HasDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦ hderiv_i i).const_mul (1 / 2 : ℝ)
  have hfun_e : (fun y ↦ (1 / 2 : ℝ) * (∑ i, fun r ↦ ‖mfderiv I J (Φ r) x (b i)‖ ^ 2) y) =
      fun r ↦ harmonicEnergyDensity I J (Φ r) x :=
    funext fun r ↦ by simp only [Finset.sum_apply, ← harmonicEnergyDensity_eq_sum (Φ r) x b]
  rw [hfun_e] at hhalf; refine hhalf.congr_deriv ?_; rw [hdiv, ← Finset.mul_sum]
  change (1 / 2 : ℝ) * (2 * ∑ i, _) = _ + ⟪tensionField I J φ₀ x, V x⟫_ℝ -
    ⟪tensionField I J φ₀ x, V x⟫_ℝ; ring

private lemma hasDerivAt_integral_param (I : ModelWithCorners ℝ E H)
    [IsManifold I 1 M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (G G' : ℝ × M → ℝ) {U : Set ℝ} (hUo : IsOpen U) (h0U : 0 ∈ U)
    (hH_cont : ∀ s ∈ U, Continuous (fun x ↦ G (s, x)))
    (hH'_cont : ContinuousOn G' (U ×ˢ Set.univ))
    (hderiv : ∀ s ∈ U, ∀ x : M, HasDerivAt (fun r ↦ G (r, x)) (G' (s, x)) s) :
    Integrable (fun x ↦ G' (0, x)) (riemannianVolume I M) ∧
      HasDerivAt (fun s ↦ ∫ x, G (s, x) ∂riemannianVolume I M)
        (∫ x, G' (0, x) ∂riemannianVolume I M) 0 := by
  obtain ⟨δ, hδpos, hball⟩ := Metric.isOpen_iff.mp hUo 0 h0U
  have hcb_sub : Metric.closedBall 0 (δ / 2) ⊆ U :=
    (Metric.closedBall_subset_ball (half_lt_self hδpos)).trans hball
  obtain ⟨C, hC⟩ :=
    ((isCompact_closedBall 0 (δ / 2)).prod isCompact_univ).exists_bound_of_continuousOn
      (hH'_cont.mono (Set.prod_mono_left hcb_sub))
  have hH'_0_cont : Continuous (fun x ↦ G' (0, x)) := continuous_iff_continuousAt.mpr fun x ↦
    (hH'_cont.continuousAt ((hUo.prod isOpen_univ).mem_nhds ⟨h0U, Set.mem_univ x⟩)).comp
      ((continuousAt_const (y := (0 : ℝ))).prodMk continuousAt_id)
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := riemannianVolume I M)
    (F := fun s x ↦ G (s, x)) (F' := fun s x ↦ G' (s, x)) (bound := fun _ ↦ C)
    (Metric.ball_mem_nhds 0 (half_pos hδpos))
    (Filter.eventually_of_mem (hUo.mem_nhds h0U) fun s hs ↦ (hH_cont s hs).aestronglyMeasurable)
    ((hH_cont 0 h0U).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    hH'_0_cont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x s hs ↦ hC (s, x) ⟨Metric.ball_subset_closedBall hs, trivial⟩)
    (integrable_const C)
    (Filter.Eventually.of_forall fun x s hs ↦
      hderiv s (hcb_sub (Metric.ball_subset_closedBall hs)) x)

/-- First variation of Dirichlet energy at `s = 0`. -/
theorem hasDerivAt_harmonicEnergy_zero
    [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [FiniteDimensional ℝ F] [J.Boundaryless] [IsManifold J 2 N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)]
    {Φ : ℝ → M → N} (hΦ : ∀ x : M, ContMDiffAt (𝓘(ℝ).prod I) J 2 (Function.uncurry Φ) (0, x)) :
    HasDerivAt (fun s ↦ harmonicEnergy I J (Φ s))
      (-∫ x, inner ℝ (tensionField I J (Φ 0) x) (curveVelocity J (fun r ↦ Φ r x) 0)
        ∂riemannianVolume I M) 0 := by
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨U, V, hUo, -, h0U, hMV, hΦU⟩ := TauCeti.exists_isOpen_prod_contMDiffOn
    (I' := 𝓘(ℝ).prod I) (J := J) (f := Function.uncurry Φ) (x := (0 : ℝ)) (K := Set.univ)
    isCompact_univ (n := (2 : ℕ∞ω)) (by simp) fun x _ ↦ hΦ x
  obtain ⟨hH, hH'_cont, hderiv⟩ := harmonicEnergyDensity_prod_reg hUo
    (hΦU.mono (Set.prod_mono_right hMV))
  obtain ⟨hX, hpt⟩ := inner_tensionField_curveVelocity_eq_zero hΦ
  obtain ⟨hH'_int, hH_deriv⟩ := hasDerivAt_integral_param I
    (fun p : ℝ × M ↦ harmonicEnergyDensity I J (Φ p.1) p.2)
    (fun p : ℝ × M ↦ mvfderiv (𝓘(ℝ).prod I)
      (fun q : ℝ × M ↦ harmonicEnergyDensity I J (Φ q.1) q.2) p
      (((1 : ℝ), (0 : E)) : TangentSpace (𝓘(ℝ).prod I) p))
    hUo h0U
    (fun s hs ↦ continuousOn_univ.mp (hH.continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn fun _ _ ↦ ⟨hs, trivial⟩))
    hH'_cont hderiv
  have hX_supp : HasCompactSupport (β := E) (fun y ↦ (mfderiv I J (Φ 0) y).adjoint
      (curveVelocity J (fun r ↦ Φ r y) 0)) :=
    IsCompact.of_isClosed_subset isCompact_univ (isClosed_tsupport _) (Set.subset_univ _)
  have hdiv_int := integrable_divergence hX hX_supp
  have hdiv_zero := integral_divergence_eq_zero hX hX_supp
  have hint_pt (x : M) : mvfderiv (𝓘(ℝ).prod I)
      (fun q : ℝ × M ↦ harmonicEnergyDensity I J (Φ q.1) q.2) ((0 : ℝ), x)
      (((1 : ℝ), (0 : E)) : TangentSpace (𝓘(ℝ).prod I) ((0 : ℝ), x)) =
      divergence I (fun y ↦ (mfderiv I J (Φ 0) y).adjoint
        (curveVelocity J (fun r ↦ Φ r y) 0)) x -
      inner ℝ (tensionField I J (Φ 0) x) (curveVelocity J (fun r ↦ Φ r x) 0) :=
    (hderiv 0 h0U x).unique (hpt x)
  have hh_int : Integrable (fun x ↦ inner ℝ (tensionField I J (Φ 0) x)
      (curveVelocity J (fun r ↦ Φ r x) 0)) (riemannianVolume I M) :=
    (hdiv_int.sub hH'_int).congr <| Filter.Eventually.of_forall fun x ↦ by
      rw [Pi.sub_apply, hint_pt x, sub_sub_cancel]
  have hint_eq : ∫ x, mvfderiv (𝓘(ℝ).prod I)
      (fun q : ℝ × M ↦ harmonicEnergyDensity I J (Φ q.1) q.2) ((0 : ℝ), x)
      (((1 : ℝ), (0 : E)) : TangentSpace (𝓘(ℝ).prod I) ((0 : ℝ), x)) ∂riemannianVolume I M =
      -∫ x, inner ℝ (tensionField I J (Φ 0) x)
        (curveVelocity J (fun r ↦ Φ r x) 0) ∂riemannianVolume I M := by
    rw [integral_congr_ae (Filter.Eventually.of_forall hint_pt),
      integral_sub hdiv_int hh_int, hdiv_zero, zero_sub]
  rw [show (fun s ↦ harmonicEnergy I J (Φ s)) =
      fun s ↦ ∫ x, harmonicEnergyDensity I J (Φ s) x ∂riemannianVolume I M
    from funext fun s ↦ harmonicEnergy_def (Φ s)]
  exact hH_deriv.congr_deriv hint_eq

/-- **First variation formula for the Dirichlet energy** on a closed Riemannian manifold:
for any `C²` variation `Φ : ℝ → M → N` around `s₀`,
$\left.\frac{d}{ds}\right|_{s=s_0} E(\Phi_s) =
-\int_M \langle \tau(\Phi_{s_0}), \partial_s \Phi|_{s_0}\rangle\, dV_g$. -/
theorem hasDerivAt_harmonicEnergy
    [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [FiniteDimensional ℝ F] [J.Boundaryless] [IsManifold J 2 N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)]
    {Φ : ℝ → M → N} {s₀ : ℝ}
    (hΦ : ∀ x : M, ContMDiffAt (𝓘(ℝ).prod I) J 2 (Function.uncurry Φ) (s₀, x)) :
    HasDerivAt (fun s ↦ harmonicEnergy I J (Φ s))
      (-∫ x, inner ℝ (tensionField I J (Φ s₀) x) (curveVelocity J (fun r ↦ Φ r x) s₀)
        ∂riemannianVolume I M) s₀ := by
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold (𝓘(ℝ).prod I) 2 (ℝ × M) := inferInstance
  let Ψ : ℝ → M → N := fun s x ↦ Φ (s₀ + s) x
  have hΨ : ∀ x : M, ContMDiffAt (𝓘(ℝ).prod I) J 2 (Function.uncurry Ψ) (0, x) := fun x ↦
    ((show (s₀ + (0 : ℝ), x) = (s₀, x) by simp) ▸ hΦ x).comp (0, x) <|
      ((contDiff_const.add contDiff_id).contDiffAt.contMDiffAt.comp (0, x)
        (contMDiffAt_fst (I := 𝓘(ℝ)) (J := I))).prodMk (contMDiffAt_snd (I := 𝓘(ℝ)) (J := I))
  have h0 := (hasDerivAt_harmonicEnergy_zero hΨ).comp_of_eq s₀
    ((hasDerivAt_id s₀).sub_const s₀) (sub_self s₀).symm
  have hint :
      (∫ x, inner ℝ (tensionField I J (Ψ 0) x)
        (curveVelocity J (fun r ↦ Ψ r x) 0) ∂riemannianVolume I M) =
      ∫ x, inner ℝ (tensionField I J (Φ s₀) x)
        (curveVelocity J (fun r ↦ Φ r x) s₀) ∂riemannianVolume I M := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    have hΦx : MDifferentiableAt 𝓘(ℝ) J (fun r ↦ Φ r x) (s₀ + 0) := by
      rw [add_zero]
      exact ((hΦ x).comp s₀ (contMDiffAt_id.prodMk contMDiffAt_const)).mdifferentiableAt
        two_ne_zero
    have hadd : HasDerivAt (fun r : ℝ ↦ s₀ + r) 1 0 := by simpa using (hasDerivAt_id 0).const_add s₀
    dsimp only
    rw [show (fun r ↦ Ψ r x) = (fun r ↦ Φ r x) ∘ (fun r ↦ s₀ + r) from rfl,
      curveVelocity_comp hadd hΦx, one_smul]
    change inner ℝ (tensionField I J (Φ (s₀ + 0)) x)
      (curveVelocity J (fun r ↦ Φ r x) (s₀ + 0)) = _
    rw [add_zero]
  rw [show (fun s ↦ harmonicEnergy I J (Ψ s)) ∘ (fun x ↦ id x - s₀) =
    fun s ↦ harmonicEnergy I J (Φ s) from funext fun s ↦ by simp [Ψ], mul_one, hint] at h0
  exact h0

/-- Every harmonic map is a critical point of the Dirichlet energy for all `C²` variations. -/
theorem IsHarmonicMap.hasDerivAt_harmonicEnergy_eq_zero
    [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [FiniteDimensional ℝ F] [J.Boundaryless] [IsManifold J 2 N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)]
    {Φ : ℝ → M → N} {s₀ : ℝ} (hharm : IsHarmonicMap I J (Φ s₀))
    (hΦ : ∀ x : M, ContMDiffAt (𝓘(ℝ).prod I) J 2 (Function.uncurry Φ) (s₀, x)) :
    HasDerivAt (fun s ↦ harmonicEnergy I J (Φ s)) 0 s₀ := by
  simpa [(isHarmonicMap_iff.mp hharm).2] using hasDerivAt_harmonicEnergy hΦ

private lemma exists_bump_variation
    [IsManifold I ∞ M] [T2Space M]
    [IsManifold J 2 N]
    {φ : M → N} (hφ : ContMDiff I J 2 φ) {x₀ : M} (w₀ : F)
    {U : Set M} (hUo : IsOpen U) (hUφ : U ⊆ φ ⁻¹' (extChartAt J (φ x₀)).source)
    {δ : ℝ} (hδpos : 0 < δ)
    (hball : Metric.ball (extChartAt J (φ x₀) (φ x₀)) δ ⊆ (extChartAt J (φ x₀)).target)
    (hUball : ∀ x ∈ U,
      extChartAt J (φ x₀) (φ x) ∈ Metric.ball (extChartAt J (φ x₀) (φ x₀)) (δ / 2))
    (ρ : SmoothBumpFunction I x₀) (hρ : tsupport ρ ⊆ U) :
    ∃ Φ : ℝ → M → N, Φ 0 = φ ∧
      (∀ x : M, ContMDiffAt (𝓘(ℝ).prod I) J 2 (Function.uncurry Φ) (0, x)) ∧
      (∀ x ∈ U, curveVelocity J (fun r ↦ Φ r x) 0 =
        (trivializationAt F (TangentSpace J) (φ x₀)).symmL ℝ (φ x) (ρ x • w₀)) ∧
      (∀ x ∉ tsupport ρ, curveVelocity J (fun r ↦ Φ r x) 0 = 0) := by
  classical
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let cN := extChartAt J (φ x₀); let eN := trivializationAt F (TangentSpace J) (φ x₀)
  let ε : ℝ := δ / (4 * (‖w₀‖ + 1)); have hεpos : 0 < ε := div_pos hδpos (by positivity)
  let σ : ℝ → ℝ := fun s ↦ ε * Real.sin (s / ε)
  have hσd : HasDerivAt σ 1 0 := by
    simpa [σ, hεpos.ne'] using
      ((Real.hasDerivAt_sin (0 / ε)).comp 0 ((hasDerivAt_id 0).div_const ε)).const_mul ε
  have hσ_bd (s : ℝ) : |σ s| ≤ ε := by
    rw [show |σ s| = ε * |Real.sin (s / ε)| by simp [σ, abs_mul, abs_of_pos hεpos]]
    exact mul_le_of_le_one_right hεpos.le (Real.abs_sin_le_one _)
  let Φ : ℝ → M → N := fun s x ↦ if x ∈ U then cN.symm (cN (φ x) + (σ s * ρ x) • w₀) else φ x
  have h_in_ball (s : ℝ) {x : M} (hx : x ∈ U) :
      cN (φ x) + (σ s * ρ x) • w₀ ∈ Metric.ball (cN (φ x₀)) δ := by
    have h2 : ‖(σ s * ρ x) • w₀‖ < δ / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg ρ.nonneg]
      calc |σ s| * ρ x * ‖w₀‖ ≤ ε * 1 * ‖w₀‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (hσ_bd s) ρ.le_one ρ.nonneg hεpos.le) (norm_nonneg w₀)
        _ < δ / 2 := by
            dsimp [ε]
            rw [mul_one, div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
            nlinarith [norm_nonneg w₀]
    rw [mem_ball_iff_norm, add_sub_right_comm]
    exact (norm_add_le _ _).trans_lt
      ((add_lt_add (mem_ball_iff_norm.mp (hUball x hx)) h2).trans_eq (add_halves δ))
  have hΦ0 : Φ 0 = φ := by
    ext x; dsimp only [Φ]; split_ifs with hx
    · simp [σ, cN.left_inv (hUφ hx)]
    · rfl
  have hΦ_sm : ∀ x : M, ContMDiffAt (𝓘(ℝ).prod I) J 2 (Function.uncurry Φ) (0, x) := fun x ↦ by
    by_cases hx : x ∈ U
    · have hcN : ContMDiffOn J 𝓘(ℝ, F) 2 cN cN.source := fun _ hz ↦
        (contMDiffAt_extChartAt' (I := J) (n := 2)
          (by simpa [cN, extChartAt_source] using hz)).contMDiffWithinAt
      have hσ_c : ContDiff ℝ 2 σ :=
        contDiff_const.mul ((Real.contDiff_sin.of_le le_top).comp (contDiff_id.div_const ε))
      have harg : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ, F) 2
          (fun p : ℝ × M ↦ cN (φ p.2) + (σ p.1 * ρ p.2) • w₀) (Set.univ ×ˢ U) :=
        (hcN.comp ((hφ.comp contMDiff_snd).contMDiffOn (s := Set.univ ×ˢ U))
          fun _ hp ↦ hUφ hp.2).add
          (((hσ_c.contMDiff.comp contMDiff_fst).contMDiffOn.mul
            ((ρ.contMDiff.of_le (by simp)).comp contMDiff_snd).contMDiffOn).smul contMDiffOn_const)
      refine ((contMDiffOn_extChartAt_symm (I := J) (n := 2) (φ x₀)).comp harg
        (fun p hp ↦ hball (h_in_ball p.1 hp.2)) |>.contMDiffAt
          ((isOpen_univ.prod hUo).mem_nhds ⟨trivial, hx⟩)).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_univ.prod hUo).mem_nhds ⟨trivial, hx⟩] with p hp
      dsimp only [Φ, Function.uncurry, Function.comp_apply]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hp.2 h]
    · refine (hφ.comp contMDiff_snd).contMDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_univ.prod (isClosed_tsupport ρ).isOpen_compl).mem_nhds
        ⟨trivial, fun h ↦ hx (hρ h)⟩] with p hp
      have hρ0 := image_eq_zero_of_notMem_tsupport hp.2
      dsimp only [Φ, Function.uncurry]; split_ifs with hpU
      · simp [hρ0, cN.left_inv (hUφ hpU)]
      · rfl
  refine ⟨Φ, hΦ0, hΦ_sm, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hΦx0 : Φ 0 x = φ x := congrFun hΦ0 x
    have hcN_d : HasDerivAt (fun r ↦ cN (Φ r x)) (ρ x • w₀) 0 := by
      have heq : (fun r ↦ cN (Φ r x)) = fun r ↦ cN (φ x) + (σ r * ρ x) • w₀ := funext fun r ↦ by
        dsimp only [Φ]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx h), cN.right_inv (hball (h_in_ball r hx))]
      exact heq ▸
        ((hasDerivAt_const 0 (cN (φ x))).add ((hσd.mul_const (ρ x)).smul_const w₀)).congr_deriv
          (by simp)
    have hΦx :=
      ((hΦ_sm x).comp 0 (contMDiffAt_id.prodMk contMDiffAt_const)).mdifferentiableAt two_ne_zero
    have hcN_m : MDifferentiableAt J 𝓘(ℝ, F) cN (Φ 0 x) := hΦx0 ▸
      (contMDiffAt_extChartAt' (I := J) (n := 2) (by simpa [cN] using hUφ hx)).mdifferentiableAt
        two_ne_zero
    have hcomp_d := hasDerivAt_comp_curve hcN_m (hasMFDerivAt_curveVelocity hΦx)
    have hΦxb : Φ 0 x ∈ eN.baseSet := hΦx0.symm ▸ (by simpa [eN, cN] using hUφ hx)
    have hΦxs : Φ 0 x ∈ (chartAt H' (φ x₀)).source := hΦx0.symm ▸ (by simpa [cN] using hUφ hx)
    rw [← hΦx0]; apply (eN.continuousLinearEquivAt ℝ (Φ 0 x) hΦxb).injective
    rw [Bundle.Trivialization.coe_continuousLinearEquivAt_eq _ hΦxb,
      eN.continuousLinearMapAt_symmL hΦxb,
      TangentBundle.continuousLinearMapAt_trivializationAt hΦxs]
    exact hcomp_d.unique hcN_d
  · have hρ0 := image_eq_zero_of_notMem_tsupport hx
    rw [show (fun r ↦ Φ r x) = fun _ ↦ φ x from funext fun r ↦ by
      dsimp only [Φ]; split_ifs with hxU
      · simp [hρ0, cN.left_inv (hUφ hxU)]
      · rfl]
    exact curveVelocity_const (I := J) (φ x) (t := (0 : ℝ))

/-- **Variational characterization of harmonic maps:** on a closed Riemannian manifold, a `C²` map
`φ : M → N` is harmonic iff it is a critical point of the Dirichlet energy for every `C²`
variation. -/
theorem isHarmonicMap_iff_forall_hasDerivAt_harmonicEnergy_zero
    [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [FiniteDimensional ℝ F] [J.Boundaryless] [IsManifold J 2 N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)]
    {φ : M → N} (hφ : ContMDiff I J 2 φ) :
    IsHarmonicMap I J φ ↔
      ∀ (Φ : ℝ → M → N), Φ 0 = φ →
        (∀ x : M, ContMDiffAt (𝓘(ℝ).prod I) J 2 (Function.uncurry Φ) (0, x)) →
        HasDerivAt (fun s ↦ harmonicEnergy I J (Φ s)) 0 0 := by
  classical
  refine ⟨fun hharm Φ hΦ0 hΦ ↦ IsHarmonicMap.hasDerivAt_harmonicEnergy_eq_zero (hΦ0 ▸ hharm) hΦ,
    fun hcrit ↦ isHarmonicMap_iff.mpr ⟨hφ, fun x₀ ↦ by_contra fun hne ↦ ?_⟩⟩
  let cN := extChartAt J (φ x₀); let eN := trivializationAt F (TangentSpace J) (φ x₀)
  let w₀ : F := eN.continuousLinearMapAt ℝ (φ x₀) (tensionField I J φ x₀)
  obtain ⟨δ, hδpos, hball⟩ := Metric.mem_nhds_iff.mp (extChartAt_target_mem_nhds (I := J) (φ x₀))
  let U₀ : Set M := φ ⁻¹' ((chartAt H' (φ x₀)).source ∩ cN ⁻¹' Metric.ball (cN (φ x₀)) (δ / 2))
  have hU₀o : IsOpen U₀ :=
    (isOpen_extChartAt_preimage (φ x₀) Metric.isOpen_ball).preimage hφ.continuous
  have hx₀U₀ : x₀ ∈ U₀ := ⟨mem_chart_source H' (φ x₀), Metric.mem_ball_self (half_pos hδpos)⟩
  obtain ⟨ρ₁, -, hρ₁⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := I) x₀).mem_iff.mp (hU₀o.mem_nhds hx₀U₀)
  obtain ⟨Φ₁, hΦ₁0, hΦ₁sm, hvel₁, _⟩ := exists_bump_variation hφ w₀ hU₀o
    (fun _ hx ↦ extChartAt_source J (φ x₀) ▸ hx.1) hδpos hball (fun _ hx ↦ hx.2) ρ₁ hρ₁
  have hinner₁_cont : Continuous (fun x : M ↦ inner ℝ (tensionField I J φ x)
      (curveVelocity J (fun r ↦ Φ₁ r x) 0)) := by
    have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
    obtain ⟨U, V, hUo, -, h0U, hMV, hΦU⟩ := TauCeti.exists_isOpen_prod_contMDiffOn
      (I' := 𝓘(ℝ).prod I) (J := J) (f := Function.uncurry Φ₁) (x := (0 : ℝ)) (K := Set.univ)
      isCompact_univ (n := (2 : ℕ∞ω)) (by simp) fun x _ ↦ hΦ₁sm x
    obtain ⟨_, hH'_cont, hderiv⟩ := harmonicEnergyDensity_prod_reg hUo
      (hΦU.mono (Set.prod_mono_right hMV))
    obtain ⟨hX, hpt⟩ := inner_tensionField_curveVelocity_eq_zero hΦ₁sm
    have hX_c : Continuous (divergence I fun y ↦ (mfderiv I J (Φ₁ 0) y).adjoint
        (curveVelocity J (fun r ↦ Φ₁ r y) 0)) :=
      (contMDiff_divergence (n := 0) (m := ∞) (k := 1) (by simp) le_rfl hX).continuous
    have hG'_c : Continuous (fun x ↦ mvfderiv (𝓘(ℝ).prod I)
        (fun q : ℝ × M ↦ harmonicEnergyDensity I J (Φ₁ q.1) q.2) ((0 : ℝ), x)
        (((1 : ℝ), (0 : E)) : TangentSpace (𝓘(ℝ).prod I) ((0 : ℝ), x))) :=
      continuous_iff_continuousAt.mpr fun x ↦
        (hH'_cont.continuousAt ((hUo.prod isOpen_univ).mem_nhds ⟨h0U, Set.mem_univ x⟩)).comp
          ((continuousAt_const (y := (0 : ℝ))).prodMk continuousAt_id)
    rw [← hΦ₁0]; refine (hX_c.sub hG'_c).congr fun x ↦ ?_
    dsimp only [Pi.sub_apply]; linarith [(hderiv 0 h0U x).unique (hpt x)]
  have hpos₀ : 0 < inner ℝ (tensionField I J φ x₀)
      (curveVelocity J (fun r ↦ Φ₁ r x₀) 0) := by
    rw [hvel₁ x₀ hx₀U₀, ρ₁.eq_one, one_smul]
    have hy₀b := FiberBundle.mem_baseSet_trivializationAt F (TangentSpace J) (φ x₀)
    have hsymm : eN.symmL ℝ (φ x₀) w₀ = tensionField I J φ x₀ :=
      (eN.continuousLinearEquivAt ℝ (φ x₀) hy₀b).injective <| by
        rw [Bundle.Trivialization.coe_continuousLinearEquivAt_eq _ hy₀b,
          eN.continuousLinearMapAt_symmL hy₀b]
    rw [hsymm, real_inner_self_eq_norm_sq]; exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hne)
  have hW_nhds : {x : M | x ∈ U₀ ∧ ρ₁ x = 1 ∧ 0 < inner ℝ (tensionField I J φ x)
      (curveVelocity J (fun r ↦ Φ₁ r x) 0)} ∈ 𝓝 x₀ :=
    Filter.inter_mem (hU₀o.mem_nhds hx₀U₀) (Filter.inter_mem ρ₁.eventuallyEq_one
      (hinner₁_cont.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hpos₀)))
  obtain ⟨ρ₀, -, hρ₀⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x₀).mem_iff.mp hW_nhds
  obtain ⟨Φ₀, hΦ₀0, hΦ₀sm, hvel₀, hvel₀_out⟩ := exists_bump_variation hφ w₀ hU₀o
    (fun _ hx ↦ extChartAt_source J (φ x₀) ▸ hx.1) hδpos hball (fun _ hx ↦ hx.2) ρ₀
    (hρ₀.trans fun _ hx ↦ hx.1)
  have hinner_zero {y₁ y₂ : N} (hy : y₁ = y₂) (u : TangentSpace J y₁) (v : TangentSpace J y₂)
      (hv : v = 0) : @inner ℝ (TangentSpace J y₁) _ u v = 0 := by cases hy; simp [hv]
  have hint_zero : ∫ x, inner ℝ (tensionField I J φ x)
      (curveVelocity J (fun r ↦ Φ₀ r x) 0) ∂riemannianVolume I M = 0 := by
    have hv := hasDerivAt_harmonicEnergy_zero hΦ₀sm; rw [hΦ₀0] at hv
    linarith [(hcrit Φ₀ hΦ₀0 hΦ₀sm).unique hv]
  have hnonneg (x : M) : 0 ≤ inner ℝ (tensionField I J φ x)
      (curveVelocity J (fun r ↦ Φ₀ r x) 0) := by
    by_cases hx : x ∈ tsupport ρ₀
    · have hW := hρ₀ hx; have hpos_x := hW.2.2; rw [hvel₁ x hW.1, hW.2.1, one_smul] at hpos_x
      have hv0 : (curveVelocity J (fun r ↦ Φ₀ r x) 0 : TangentSpace J (φ x)) =
          ρ₀ x • eN.symmL ℝ (φ x) w₀ := by
        rw [hvel₀ x hW.1]; exact map_smul (eN.symmL ℝ (φ x)) (ρ₀ x) w₀
      rw [hv0, real_inner_smul_right]; exact mul_nonneg ρ₀.nonneg hpos_x.le
    · exact (hinner_zero (congrFun hΦ₀0 x).symm _ _ (hvel₀_out x hx)).ge
  have hcont₀ : Continuous (fun x : M ↦ inner ℝ (tensionField I J φ x)
      (curveVelocity J (fun r ↦ Φ₀ r x) 0)) :=
    (hinner₁_cont.mul ρ₀.continuous).congr fun x ↦ by
      by_cases hx : x ∈ tsupport ρ₀
      · have hW := hρ₀ hx
        have h1 : (curveVelocity J (fun r ↦ Φ₁ r x) 0 : TangentSpace J (φ x)) =
            eN.symmL ℝ (φ x) w₀ := by rw [hvel₁ x hW.1, hW.2.1, one_smul]
        have h0 : (curveVelocity J (fun r ↦ Φ₀ r x) 0 : TangentSpace J (φ x)) =
            ρ₀ x • eN.symmL ℝ (φ x) w₀ := by
          rw [hvel₀ x hW.1]; exact map_smul (eN.symmL ℝ (φ x)) (ρ₀ x) w₀
        dsimp only [Pi.mul_apply]; rw [h1, h0, real_inner_smul_right, mul_comm]
      · dsimp only [Pi.mul_apply]
        rw [hinner_zero (congrFun hΦ₀0 x).symm _ _ (hvel₀_out x hx),
          image_eq_zero_of_notMem_tsupport hx, mul_zero]
  have hx₀_pos : 0 < inner ℝ (tensionField I J φ x₀) (curveVelocity J (fun r ↦ Φ₀ r x₀) 0) := by
    have h1 : (curveVelocity J (fun r ↦ Φ₁ r x₀) 0 : TangentSpace J (φ x₀)) =
        eN.symmL ℝ (φ x₀) w₀ := by rw [hvel₁ x₀ hx₀U₀, ρ₁.eq_one, one_smul]
    have h0 : (curveVelocity J (fun r ↦ Φ₀ r x₀) 0 : TangentSpace J (φ x₀)) =
        eN.symmL ℝ (φ x₀) w₀ := by rw [hvel₀ x₀ hx₀U₀, ρ₀.eq_one, one_smul]
    rwa [h0, ← h1]
  have hlin := TauCeti.lintegral_riemannianVolume_pos (I := I) hcont₀ ⟨x₀, hx₀_pos⟩
  have hof := ofReal_integral_eq_lintegral_ofReal
    (hcont₀.integrable_of_hasCompactSupport (μ := riemannianVolume I M)
      (HasCompactSupport.of_compactSpace _)) (Filter.Eventually.of_forall hnonneg)
  rw [← hof, hint_zero, ENNReal.ofReal_zero] at hlin
  exact lt_irrefl _ hlin

end FirstVariation

end PaperLib.CurvatureFlows
