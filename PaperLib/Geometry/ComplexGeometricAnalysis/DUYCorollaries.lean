/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Complex.KahlerRicci.Models
public import PaperLib.Geometry.ComplexGeometricAnalysis.SlopeStability.HermitianEinstein
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Conformal

import PaperLib.Geometry.ComplexGeometricAnalysis.DonaldsonUhlenbeckYau.TrivialWitness
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Functorial Hermitian–Einstein Laws and Direct-Sum Bundle Metrics

Functorial Hermitian–Einstein laws under standard Lean axioms (Kähler scaling, positive constant
metric rescaling, and orthogonal direct sums `V₁ ×ᵇ V₂` of equal-factor bundles), together with
explicit witnesses on `GaussianComplexTorus` and `OnePoint ℂ`.

## Main declarations

- Kähler scaling and constant metric rescaling under standard Lean axioms:
  `ComplexGeometricAnalysis.kahlerCurvatureEnd_smul_of_pos`,
  `ComplexGeometricAnalysis.isHermitianEinsteinMetric_smul_of_pos_iff`,
  `ComplexGeometricAnalysis.admitsHermitianEinsteinMetric_smul_of_pos_iff`,
  `ComplexGeometricAnalysis.isBundleChernConnection_rescale_const`,
  `ComplexGeometricAnalysis.isHermitianEinsteinMetric_rescale_const`.
- Orthogonal direct-sum Hermitian–Einstein law under standard Lean axioms:
  `ComplexGeometricAnalysis.prodContMDiffRiemannianMetric`,
  `ComplexGeometricAnalysis.prodContMDiffRiemannianMetric_inner`,
  `ComplexGeometricAnalysis.prodCovariantDerivative`,
  `ComplexGeometricAnalysis.prodCovariantDerivative_apply`,
  `ComplexGeometricAnalysis.instContMDiffProdCovariantDerivative`,
  `ComplexGeometricAnalysis.curvatureTensor_prod`,
  `ComplexGeometricAnalysis.isBundleChernConnection_prod`,
  `ComplexGeometricAnalysis.kahlerCurvatureEnd_prod`,
  `ComplexGeometricAnalysis.isHermitianEinsteinMetric_prod_of_same_factor`,
  `ComplexGeometricAnalysis.admitsHermitianEinsteinMetric_prod_of_same_factor`.
- Witnesses under standard Lean axioms:
  `ComplexGeometricAnalysis.trivial_lineBundle_gaussianComplexTorus_functorial_he_witnesses`,
  `ComplexGeometricAnalysis.trivial_lineBundle_onePoint_functorial_he_witnesses`.
-/

public section

open Bornology Bundle ContinuousLinearMap CovariantDerivative FiberBundle MeasureTheory Set
  TauCeti VectorField
open scoped ContDiff InnerProductSpace Manifold Pointwise Topology TauCeti.ComplexManifold

noncomputable section

namespace ComplexGeometricAnalysis

open PaperLib.Geometry.Complex (GaussianComplexTorus isKahler_gaussianTorusKahlerForm)

/-! ### Part 1: Kähler scaling and constant metric rescaling under standard Lean axioms -/

section KahlerScalingAndRescaling

private theorem sum_symm_mul_skew_eq_zero {ι W : Type*} [Fintype ι] [AddCommGroup W]
    [Module ℝ W] (a : ι → ι → ℝ) (hsymm : ∀ i j, a i j = a j i) (B : ι → ι → W)
    (hskew : ∀ i j, B j i = -B i j) : ∑ i : ι, ∑ j : ι, a i j • B i j = 0 := by
  have hswap : ∑ i, ∑ j, a i j • B i j = -(∑ i, ∑ j, a i j • B i j) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hsymm i j, hskew j i, smul_neg]
  have h2 : (2 : ℝ) • (∑ i, ∑ j, a i j • B i j) = 0 := by
    rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr hswap
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

private theorem kahlerContraction_eq_of_orthonormalBasis
    {ι₁ ι₂ T W : Type*} [Fintype ι₁] [Fintype ι₂]
    [NormedAddCommGroup T] [InnerProductSpace ℂ T] [Module ℝ T] [IsScalarTower ℝ ℂ T]
    [AddCommGroup W] [Module ℂ W] [Module ℝ W] [IsScalarTower ℝ ℂ W]
    (J_T : T →ₗ[ℝ] T) (hJ : ∀ v : T, J_T v = Complex.I • v)
    (b₁ : OrthonormalBasis ι₁ ℂ T) (b₂ : OrthonormalBasis ι₂ ℂ T)
    (Ω : T →ₗ[ℝ] T →ₗ[ℝ] (W →ₗ[ℂ] W)) (hΩ : ∀ u v, Ω v u = -Ω u v) :
    LinearMap.kahlerContraction J_T b₁ Ω = LinearMap.kahlerContraction J_T b₂ Ω := by
  classical
  let c : ι₁ → ι₂ → ℂ := fun α β ↦ inner ℂ (b₁ α) (b₂ β)
  have hcs (z : ℂ) (v : T) : z • v = z.re • v + z.im • J_T v := by
    rw [hJ v, ← algebraMap_smul ℂ z.re v, ← algebraMap_smul ℂ z.im (Complex.I • v),
      smul_smul, ← add_smul, Complex.coe_algebraMap, Complex.re_add_im]
  have hb₂ (β : ι₂) :
      b₂ β = ∑ α, ((c α β).re • b₁ α + (c α β).im • J_T (b₁ α)) := by
    conv_lhs => rw [← b₁.sum_repr' (b₂ β)]
    exact Finset.sum_congr rfl fun α _ ↦ hcs (c α β) (b₁ α)
  have hJb₂ (β : ι₂) :
      J_T (b₂ β) = ∑ α, ((-(c α β).im) • b₁ α + (c α β).re • J_T (b₁ α)) := by
    rw [hJ]; conv_lhs => rw [← b₁.sum_repr' (b₂ β)]
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun α _ ↦ by
      rw [smul_smul, hcs]; simp [c, Complex.mul_re, Complex.mul_im]
  have hunit (α α' : ι₁) : ∑ β, c α β * star (c α' β) = if α = α' then 1 else 0 := by
    rw [← orthonormal_iff_ite.mp b₁.orthonormal α α',
      ← b₂.sum_inner_mul_inner (b₁ α) (b₁ α')]
    exact Finset.sum_congr rfl fun β _ ↦ by simp [c, inner_conj_symm]
  have hre (α α' : ι₁) :
      ∑ β, ((c α β).re * (c α' β).re + (c α β).im * (c α' β).im) =
        if α = α' then 1 else 0 := by
    have h := congrArg Complex.re (hunit α α'); rw [Complex.re_sum] at h
    convert h using 1
    · exact Finset.sum_congr rfl fun β _ ↦ by simp [Complex.mul_re]
    · split_ifs <;> simp
  have him (α α' : ι₁) :
      ∑ β, (c α β).im * (c α' β).re = ∑ β, (c α β).re * (c α' β).im := by
    have h := congrArg Complex.im (hunit α α'); rw [Complex.im_sum] at h
    have h0 : ∑ β, ((c α β).im * (c α' β).re - (c α β).re * (c α' β).im) = 0 := by
      convert h using 1
      · exact Finset.sum_congr rfl fun β _ ↦ by simp [Complex.mul_im]; ring
      · split_ifs <;> simp
    rwa [Finset.sum_sub_distrib, sub_eq_zero] at h0
  have hswap3 {f : ι₂ → ι₁ → ι₁ → (W →ₗ[ℂ] W)} :
      ∑ β, ∑ α, ∑ α', f β α α' = ∑ α, ∑ α', ∑ β, f β α α' := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  have hexp (β : ι₂) : Ω (b₂ β) (J_T (b₂ β)) =
      ∑ α, ∑ α', (((-((c α β).re * (c α' β).im)) • Ω (b₁ α) (b₁ α') +
          ((c α β).re * (c α' β).re) • Ω (b₁ α) (J_T (b₁ α'))) +
        ((-((c α β).im * (c α' β).im)) • Ω (J_T (b₁ α)) (b₁ α') +
          ((c α β).im * (c α' β).re) • Ω (J_T (b₁ α)) (J_T (b₁ α')))) := by
    rw [hJb₂ β, map_sum]; simp_rw [hb₂ β, map_sum, LinearMap.sum_apply]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun α' _ ↦ ?_
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply]; module
  have hsum : ∑ β, Ω (b₂ β) (J_T (b₂ β)) = ∑ α, Ω (b₁ α) (J_T (b₁ α)) := by
    simp_rw [hexp, Finset.sum_add_distrib, hswap3]
    have h1 : ∑ α, ∑ α', ∑ β,
        (-((c α β).re * (c α' β).im)) • Ω (b₁ α) (b₁ α') = 0 := by
      simp_rw [← Finset.sum_smul]
      exact sum_symm_mul_skew_eq_zero _ (fun α α' ↦ by
        simp only [Finset.sum_neg_distrib, ← him α α']
        congr 1; exact Finset.sum_congr rfl fun β _ ↦ mul_comm _ _) _ (fun _ _ ↦ hΩ _ _)
    have h4 : ∑ α, ∑ α', ∑ β,
        ((c α β).im * (c α' β).re) • Ω (J_T (b₁ α)) (J_T (b₁ α')) = 0 := by
      simp_rw [← Finset.sum_smul]
      exact sum_symm_mul_skew_eq_zero _ (fun α α' ↦ by
        rw [him α α']; exact Finset.sum_congr rfl fun β _ ↦ mul_comm _ _) _
        (fun _ _ ↦ hΩ _ _)
    have h3 : ∑ α, ∑ α', ∑ β,
        (-((c α β).im * (c α' β).im)) • Ω (J_T (b₁ α)) (b₁ α') =
        ∑ α, ∑ α', ∑ β,
          ((c α β).im * (c α' β).im) • Ω (b₁ α) (J_T (b₁ α')) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun α' _ ↦
        Finset.sum_congr rfl fun β _ ↦ by
          rw [hΩ (b₁ α) (J_T (b₁ α')), smul_neg, neg_smul, neg_neg, mul_comm]
    rw [h1, zero_add, h4, add_zero, h3, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    trans ∑ α', (∑ β, ((c α β).re * (c α' β).re + (c α β).im * (c α' β).im)) •
        Ω (b₁ α) (J_T (b₁ α'))
    · rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun α' _ ↦ by
        rw [← Finset.sum_add_distrib, Finset.sum_smul]
        exact Finset.sum_congr rfl fun β _ ↦ (add_smul _ _ _).symm
    · simp_rw [hre]; simp
  rw [LinearMap.kahlerContraction_def, LinearMap.kahlerContraction_def,
    ← Finset.smul_sum, ← Finset.smul_sum, hsum]

end KahlerScalingAndRescaling

section ManifoldBase

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]
  {σ : SmoothTwoForm 𝓘(ℝ, E) M}

section SingleBundle

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, ContinuousSMul ℂ (V x)] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle ℝ F V] [VectorBundle ℂ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]

omit [T2Space M] in
private theorem finrank_kahlerTangent (hσ : σ.IsKahler E) (x : M) :
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
      ⟨hσ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
    let _ : InnerProductSpace ℂ (TangentSpace 𝓘(ℝ, E) x) :=
      kahlerTangentInnerProductSpace hσ x
    Module.finrank ℂ (TangentSpace 𝓘(ℝ, E) x) = Module.finrank ℂ E := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    ⟨hσ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
  let _ : InnerProductSpace ℂ (TangentSpace 𝓘(ℝ, E) x) :=
    kahlerTangentInnerProductSpace hσ x
  have : IsScalarTower ℝ ℂ (TangentSpace 𝓘(ℝ, E) x) :=
    AlmostComplexStructure.complexInnerProductSpace_isScalarTower _ _
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have hE : Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x) = Module.finrank ℝ E :=
    ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).linearEquivAt ℝ x
      (mem_baseSet_trivializationAt E _ x)).finrank_eq
  have h1 := Module.finrank_mul_finrank ℝ ℂ (TangentSpace 𝓘(ℝ, E) x)
  have h2 := Module.finrank_mul_finrank ℝ ℂ E
  rw [Complex.finrank_real_complex] at h1 h2; omega

omit [∀ x, ContinuousSMul ℂ (V x)] [VectorBundle ℂ F V] in
/-- Kähler scaling law for `kahlerCurvatureEnd` under standard Lean axioms: scaling `σ` by
`c > 0` scales `i Λ_σ F_cov` by `c⁻¹`. -/
theorem kahlerCurvatureEnd_smul_of_pos (hσ : σ.IsKahler E) {c : ℝ} (hc : 0 < c)
    (cov : CovariantDerivative 𝓘(ℝ, E) F V) [ContMDiffCovariantDerivative cov ∞] (x : M) :
    kahlerCurvatureEnd (hσ.smul_of_pos hc) cov x =
      ((c⁻¹ : ℝ) : ℂ) • kahlerCurvatureEnd hσ cov x := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    ⟨hσ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
  let _ : InnerProductSpace ℂ (TangentSpace 𝓘(ℝ, E) x) :=
    kahlerTangentInnerProductSpace hσ x
  let _ : FiniteDimensional ℂ (TangentSpace 𝓘(ℝ, E) x) :=
    kahlerTangent_finiteDimensional hσ x
  let b := stdOrthonormalBasis ℂ (TangentSpace 𝓘(ℝ, E) x)
  have hfr : Module.finrank ℂ (TangentSpace 𝓘(ℝ, E) x) = Module.finrank ℂ E :=
    finrank_kahlerTangent hσ x
  have hsqrt : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hsc := hσ.toContMDiffRiemannianMetric_smul_of_pos hc
  have hb_in (α β) : inner ℂ (b α) (b β) = if α = β then 1 else 0 :=
    orthonormal_iff_ite.mp b.orthonormal α β
  have hb_re (α β) : hσ.toContMDiffRiemannianMetric.inner x (b α) (b β) =
      if α = β then 1 else 0 := by
    rw [← kahlerTangentInnerProductSpace_re_inner hσ x, hb_in]; split_ifs <;> simp
  have hb_J (α β) : hσ.toContMDiffRiemannianMetric.inner x
      (SmoothAlmostComplexStructure.ofComplexManifold E M x (b α)) (b β) = 0 := by
    rw [← kahlerTangentInnerProductSpace_re_inner hσ x,
      ← kahlerTangentInnerProductSpace_I_smul hσ x, inner_smul_left, hb_in]; split_ifs <;> simp
  have hsc_eq : kahlerCurvatureEnd (hσ.smul_of_pos hc) cov x =
      LinearMap.kahlerContraction
        ((SmoothAlmostComplexStructure.ofComplexManifold E M).toEndomorphism x).toLinearMap
        (fun α ↦ (Real.sqrt c)⁻¹ • b α) (curvatureComplexOp cov x) := by
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
      ⟨(hσ.smul_of_pos hc).toContMDiffRiemannianMetric.toRiemannianMetric⟩
    let _ : InnerProductSpace ℂ (TangentSpace 𝓘(ℝ, E) x) :=
      kahlerTangentInnerProductSpace (hσ.smul_of_pos hc) x
    let _ : FiniteDimensional ℂ (TangentSpace 𝓘(ℝ, E) x) :=
      kahlerTangent_finiteDimensional (hσ.smul_of_pos hc) x
    have : IsScalarTower ℝ ℂ (TangentSpace 𝓘(ℝ, E) x) :=
      AlmostComplexStructure.complexInnerProductSpace_isScalarTower _ _
    have hfr' := finrank_kahlerTangent (hσ.smul_of_pos hc) x; dsimp only at hfr'
    by_cases h0 : Module.finrank ℂ E = 0
    · rw [kahlerCurvatureEnd_def]; dsimp only
      rw [LinearMap.kahlerContraction_def, LinearMap.kahlerContraction_def]
      have h1 : IsEmpty (Fin (Module.finrank ℂ (TangentSpace 𝓘(ℝ, E) x))) := by
        rw [hfr', h0]; infer_instance
      have h2 :
          IsEmpty (Fin (let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
            ⟨hσ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
            let _ : InnerProductSpace ℂ (TangentSpace 𝓘(ℝ, E) x) :=
              kahlerTangentInnerProductSpace hσ x
            Module.finrank ℂ (TangentSpace 𝓘(ℝ, E) x))) := by rw [hfr, h0]; infer_instance
      rw [Finset.univ_eq_empty_iff.mpr h1, Finset.univ_eq_empty_iff.mpr h2,
        Finset.sum_empty, Finset.sum_empty]
    · have :
          Nonempty (Fin (let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
            ⟨hσ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
            let _ : InnerProductSpace ℂ (TangentSpace 𝓘(ℝ, E) x) :=
              kahlerTangentInnerProductSpace hσ x
            Module.finrank ℂ (TangentSpace 𝓘(ℝ, E) x))) :=
        Fin.pos_iff_nonempty.mp (by dsimp only; omega)
      have horth : Orthonormal ℂ (fun α ↦ (Real.sqrt c)⁻¹ • b α) := by
        rw [orthonormal_iff_ite]; intro α β; apply Complex.ext
        · rw [kahlerTangentInnerProductSpace_re_inner (hσ.smul_of_pos hc) x]
          simp only [hsc, Bundle.ContMDiffRiemannianMetric.rescale_inner, map_smul, smul_apply,
            smul_eq_mul, hb_re]
          split_ifs
          · field_simp [hsqrt.ne']; rw [Real.sq_sqrt hc.le]; simp
          · simp
        · have him : (inner ℂ ((Real.sqrt c)⁻¹ • b α) ((Real.sqrt c)⁻¹ • b β)).im =
              (inner ℂ (Complex.I • ((Real.sqrt c)⁻¹ • b α))
                ((Real.sqrt c)⁻¹ • b β)).re := by
            rw [inner_smul_left]; simp
          rw [him, kahlerTangentInnerProductSpace_I_smul (hσ.smul_of_pos hc) x,
            kahlerTangentInnerProductSpace_re_inner (hσ.smul_of_pos hc) x]
          simp only [hsc, Bundle.ContMDiffRiemannianMetric.rescale_inner, map_smul, smul_apply,
            smul_eq_mul, hb_J]
          split_ifs <;> simp
      let b' := (basisOfOrthonormalOfCardEqFinrank horth (by simp [hfr, hfr'])).toOrthonormalBasis
        (by rwa [coe_basisOfOrthonormalOfCardEqFinrank])
      have hb' :
          (⇑b' : _ → TangentSpace 𝓘(ℝ, E) x) = fun α ↦ (Real.sqrt c)⁻¹ • b α :=
        funext fun α ↦ by
          dsimp only [b']
          rw [Module.Basis.coe_toOrthonormalBasis, coe_basisOfOrthonormalOfCardEqFinrank]
      rw [kahlerCurvatureEnd_def]; dsimp only
      rw [kahlerContraction_eq_of_orthonormalBasis
        ((SmoothAlmostComplexStructure.ofComplexManifold E M).toEndomorphism x).toLinearMap
        (fun w ↦ (kahlerTangentInnerProductSpace_I_smul (hσ.smul_of_pos hc) x w).symm)
        (stdOrthonormalBasis ℂ (TangentSpace 𝓘(ℝ, E) x)) b'
        (curvatureComplexOp cov x) (curvatureComplexOp_antisymm cov x), hb']
  rw [hsc_eq, kahlerCurvatureEnd_def, LinearMap.kahlerContraction_def,
    LinearMap.kahlerContraction_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  simp only [map_smul, LinearMap.smul_apply, smul_smul]
  have hinv : (Real.sqrt c)⁻¹ * (Real.sqrt c)⁻¹ = c⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hc.le]
  rw [hinv, ← algebraMap_smul ℂ c⁻¹, Complex.coe_algebraMap, ← smul_smul,
    smul_comm Complex.I ((c⁻¹ : ℝ) : ℂ)]

/-- Kähler scaling law for Hermitian–Einstein metrics under standard Lean axioms: scaling `σ` by
`c > 0` scales the Einstein factor by `c⁻¹`. -/
theorem isHermitianEinsteinMetric_smul_of_pos_iff (hσ : σ.IsKahler E) {c : ℝ} (hc : 0 < c)
    {h : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V}
    {hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w}
    {γ : ℝ} :
    IsHermitianEinsteinMetric (hσ.smul_of_pos hc) h hI (c⁻¹ * γ) ↔
      IsHermitianEinsteinMetric hσ h hI γ := by
  have hc_ne : ((c⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero hc.ne')
  simp only [isHermitianEinsteinMetric_iff]
  refine exists_congr fun cov ↦ exists_congr fun _ ↦ and_congr_right fun _ ↦
    forall_congr' fun x ↦ ?_
  rw [kahlerCurvatureEnd_smul_of_pos hσ hc cov x, Complex.ofReal_mul, mul_smul]
  exact ⟨fun heq ↦ smul_right_injective _ hc_ne heq,
    fun heq ↦ congrArg (((c⁻¹ : ℝ) : ℂ) • ·) heq⟩

/-- Kähler scaling invariance of `AdmitsHermitianEinsteinMetric` under standard Lean axioms. -/
theorem admitsHermitianEinsteinMetric_smul_of_pos_iff (hσ : σ.IsKahler E) {c : ℝ} (hc : 0 < c) :
    AdmitsHermitianEinsteinMetric F V (hσ.smul_of_pos hc) ↔
      AdmitsHermitianEinsteinMetric F V hσ := by
  simp only [admitsHermitianEinsteinMetric_iff]
  exact ⟨fun ⟨h, hI, γ, he⟩ ↦ ⟨h, hI, c * γ,
      (isHermitianEinsteinMetric_smul_of_pos_iff hσ hc).mp (by simpa [hc.ne'] using he)⟩,
    fun ⟨h, hI, γ, he⟩ ↦ ⟨h, hI, c⁻¹ * γ,
      (isHermitianEinsteinMetric_smul_of_pos_iff hσ hc).mpr he⟩⟩

omit [FiniteDimensional ℂ E] [T2Space M] [FiniteDimensional ℂ F]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)] in
private theorem mvfderiv_real_inner_of_chern
    {h : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V}
    {hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w}
    {cov : CovariantDerivative 𝓘(ℝ, E) F V} (hC : IsBundleChernConnection E F V h hI cov)
    {x : M} {s t : Π y : M, V y}
    (hs : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (T% s) x)
    (ht : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (T% t) x)
    (v : TangentSpace 𝓘(ℝ, E) x) :
    mvfderiv 𝓘(ℝ, E) (fun y ↦ h.inner y (s y) (t y)) x v =
      h.inner x (cov s x v) (t x) + h.inner x (s x) (cov t x v) := by
  let _ : RiemannianBundle V := ⟨h.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ F V :=
    Bundle.instIsContMDiffRiemannianBundle h
  have h1 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) (fun y ↦ h.inner y (s y) (t y)) x := by
    simpa [Bundle.ContMDiffRiemannianMetric.inner_eq] using
      MDifferentiableAt.inner_bundle (IB := 𝓘(ℝ, E)) (IM := 𝓘(ℝ, E)) (F := F) (E := V)
        hs ht
  have h2 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ)
      (fun y ↦ h.inner y ((Complex.I • s) y) (t y)) x := by
    simpa [Bundle.ContMDiffRiemannianMetric.inner_eq] using
      MDifferentiableAt.inner_bundle (IB := 𝓘(ℝ, E)) (IM := 𝓘(ℝ, E)) (F := F) (E := V)
        (hs.const_smul_section Complex.I) ht
  have hmd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) (fun y ↦
      let _ := h.complexInnerProductSpace hI y; inner ℂ (s y) (t y)) x := by
    convert (Complex.ofRealCLM.mdifferentiableAt.comp x h1).add
      ((Complex.I • Complex.ofRealCLM).mdifferentiableAt.comp x h2) using 1
    ext y; change (let _ := h.complexInnerProductSpace hI y; inner ℂ (s y) (t y)) = _
    rw [h.complexInnerProductSpace_inner hI y]; simp [smul_eq_mul]
  rw [show (fun y ↦ h.inner y (s y) (t y)) = Complex.reCLM ∘ fun y ↦
      (let _ := h.complexInnerProductSpace hI y; inner ℂ (s y) (t y)) from
      funext fun y ↦ by simp [Bundle.ContMDiffRiemannianMetric.inner_eq],
    Complex.reCLM.mvfderiv_comp_apply hmd v, (isBundleChernConnection_iff.mp hC).2.1 hs ht v]
  simp [h.complexInnerProductSpace_inner hI x]

omit [FiniteDimensional ℂ E] [T2Space M] [FiniteDimensional ℂ F]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)] in
/-- Constant rescaling invariance of the Chern connection under standard Lean axioms. -/
theorem isBundleChernConnection_rescale_const
    {h : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V}
    {hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w}
    {cov : CovariantDerivative 𝓘(ℝ, E) F V} {c : ℝ} (hc : 0 < c)
    (hC : IsBundleChernConnection E F V h hI cov) :
    IsBundleChernConnection E F V (h.rescale (fun _ ↦ c) contMDiff_const (fun _ ↦ hc))
      (fun x u w ↦ by simp only [Bundle.ContMDiffRiemannianMetric.rescale_inner, hI]) cov := by
  refine isBundleChernConnection_of_real_metricCompatible hC.isComplexConnection ?_ hC.2.2
  intro x s t hs ht v
  let _ : RiemannianBundle V := ⟨h.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ F V :=
    Bundle.instIsContMDiffRiemannianBundle h
  have h1 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) (fun y ↦ h.inner y (s y) (t y)) x := by
    simpa [Bundle.ContMDiffRiemannianMetric.inner_eq] using
      MDifferentiableAt.inner_bundle (IB := 𝓘(ℝ, E)) (IM := 𝓘(ℝ, E)) (F := F) (E := V)
        hs ht
  have hfun : (fun y ↦ (h.rescale (fun _ ↦ c) contMDiff_const (fun _ ↦ hc)).inner y
      (s y) (t y)) = fun y ↦ c • h.inner y (s y) (t y) :=
    funext fun y ↦ by simp [smul_eq_mul]
  rw [hfun, mvfderiv_const_smul h1, smul_apply, smul_eq_mul,
    mvfderiv_real_inner_of_chern hC hs ht v]
  simp only [Bundle.ContMDiffRiemannianMetric.rescale_inner]; ring

/-- Constant rescaling invariance of `IsHermitianEinsteinMetric` under standard Lean axioms. -/
theorem isHermitianEinsteinMetric_rescale_const {hσ : σ.IsKahler E}
    {h : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V}
    {hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w}
    {γ c : ℝ} (hc : 0 < c) (he : IsHermitianEinsteinMetric hσ h hI γ) :
    IsHermitianEinsteinMetric hσ (h.rescale (fun _ ↦ c) contMDiff_const (fun _ ↦ hc))
      (fun x u w ↦ by simp only [Bundle.ContMDiffRiemannianMetric.rescale_inner, hI]) γ := by
  obtain ⟨cov, hcov, hC, hHE⟩ := he
  exact ⟨cov, hcov, isBundleChernConnection_rescale_const hc hC, hHE⟩

end SingleBundle

/-! ### Part 2: Direct sum `V₁ ×ᵇ V₂` of equal-factor HE bundles under standard Lean axioms -/

section DirectSumReal

variable {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℂ F₁]
  [FiniteDimensional ℂ F₁] {V₁ : M → Type*} [∀ x, AddCommGroup (V₁ x)]
  [∀ x, Module ℝ (V₁ x)] [∀ x, TopologicalSpace (V₁ x)]
  [∀ x, IsTopologicalAddGroup (V₁ x)] [∀ x, ContinuousSMul ℝ (V₁ x)]
  [TopologicalSpace (TotalSpace F₁ V₁)] [FiberBundle F₁ V₁]
  [VectorBundle ℝ F₁ V₁] [ContMDiffVectorBundle ∞ F₁ V₁ 𝓘(ℝ, E)]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℂ F₂]
  [FiniteDimensional ℂ F₂] {V₂ : M → Type*} [∀ x, AddCommGroup (V₂ x)]
  [∀ x, Module ℝ (V₂ x)] [∀ x, TopologicalSpace (V₂ x)]
  [∀ x, IsTopologicalAddGroup (V₂ x)] [∀ x, ContinuousSMul ℝ (V₂ x)]
  [TopologicalSpace (TotalSpace F₂ V₂)] [FiberBundle F₂ V₂]
  [VectorBundle ℝ F₂ V₂] [ContMDiffVectorBundle ∞ F₂ V₂ 𝓘(ℝ, E)]

/-- Smooth orthogonal direct-sum Riemannian metric on `V₁ ×ᵇ V₂`. -/
@[expose] def prodContMDiffRiemannianMetric
    (h₁ : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F₁ V₁)
    (h₂ : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F₂ V₂) :
    Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ (F₁ × F₂) (V₁ ×ᵇ V₂) where
  inner x :=
    (precomp ℝ (fst ℝ (V₁ x) (V₂ x))).comp
      ((h₁.inner x).comp (fst ℝ (V₁ x) (V₂ x))) +
    (precomp ℝ (snd ℝ (V₁ x) (V₂ x))).comp
      ((h₂.inner x).comp (snd ℝ (V₁ x) (V₂ x)))
  symm x u w := by
    change h₁.inner x u.1 w.1 + h₂.inner x u.2 w.2 = h₁.inner x w.1 u.1 + h₂.inner x w.2 u.2
    rw [h₁.symm, h₂.symm]
  pos x u hu := by
    change 0 < h₁.inner x u.1 u.1 + h₂.inner x u.2 u.2
    have h1 : 0 ≤ h₁.inner x u.1 u.1 := by
      by_cases h : u.1 = 0 <;> [simp [h]; exact (h₁.pos x u.1 h).le]
    have h2 : 0 ≤ h₂.inner x u.2 u.2 := by
      by_cases h : u.2 = 0 <;> [simp [h]; exact (h₂.pos x u.2 h).le]
    by_cases hu1 : u.1 = 0
    · linarith [h₂.pos x u.2 (fun hu2 ↦ hu (Prod.ext hu1 hu2))]
    · linarith [h₁.pos x u.1 hu1]
  isVonNBounded x := by
    refine (((h₁.isVonNBounded x).image (inl ℝ (V₁ x) (V₂ x))).add
      ((h₂.isVonNBounded x).image (inr ℝ (V₁ x) (V₂ x)))).subset fun u hu ↦ ?_
    have hlt : h₁.inner x u.1 u.1 + h₂.inner x u.2 u.2 < 1 := hu
    have h1 : 0 ≤ h₁.inner x u.1 u.1 := by
      by_cases h : u.1 = 0 <;> [simp [h]; exact (h₁.pos x u.1 h).le]
    have h2 : 0 ≤ h₂.inner x u.2 u.2 := by
      by_cases h : u.2 = 0 <;> [simp [h]; exact (h₂.pos x u.2 h).le]
    exact Set.mem_add.mpr ⟨(u.1, 0), ⟨u.1, by simp only [mem_ofPred_eq]; linarith, rfl⟩,
      (0, u.2), ⟨u.2, by simp only [mem_ofPred_eq]; linarith, rfl⟩, by ext <;> simp⟩
  contMDiff := by
    have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
    have : FiniteDimensional ℝ F₁ := FiniteDimensional.trans ℝ ℂ F₁
    have : FiniteDimensional ℝ F₂ := FiniteDimensional.trans ℝ ℂ F₂
    refine (TauCeti.Manifold.contMDiff_hom_iff _).mpr fun s hs ↦
      (TauCeti.Manifold.contMDiff_hom_iff _).mpr fun t ht ↦ fun y ↦ ?_
    rw [contMDiffAt_section_iff]
    have hsum : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞
        (fun z ↦ h₁.inner z (s z).1 (t z).1 + h₂.inner z (s z).2 (t z).2) :=
      (contMDiffOn_univ.mp (contMDiffOn_metric_inner h₁
        (fun z _ ↦ (Bundle.contMDiffAt_totalSpace_prod_iff.mp (hs z)).1.contMDiffWithinAt)
        (fun z _ ↦ (Bundle.contMDiffAt_totalSpace_prod_iff.mp (ht z)).1.contMDiffWithinAt))).add
      (contMDiffOn_univ.mp (contMDiffOn_metric_inner h₂
        (fun z _ ↦ (Bundle.contMDiffAt_totalSpace_prod_iff.mp (hs z)).2.contMDiffWithinAt)
        (fun z _ ↦ (Bundle.contMDiffAt_totalSpace_prod_iff.mp (ht z)).2.contMDiffWithinAt)))
    simpa [Trivial.fiberBundle_trivializationAt', Trivial.trivialization_apply] using hsum y

/-- Pointwise evaluation of `ComplexGeometricAnalysis.prodContMDiffRiemannianMetric`. -/
@[simp, grind =]
theorem prodContMDiffRiemannianMetric_inner
    (h₁ : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F₁ V₁)
    (h₂ : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F₂ V₂) (x : M)
    (u w : (V₁ ×ᵇ V₂) x) :
    (prodContMDiffRiemannianMetric h₁ h₂).inner x u w =
      h₁.inner x u.1 w.1 + h₂.inner x u.2 w.2 := rfl

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]
  [FiniteDimensional ℂ F₁] [∀ x, Module ℝ (V₁ x)] [∀ x, IsTopologicalAddGroup (V₁ x)]
  [∀ x, ContinuousSMul ℝ (V₁ x)] [VectorBundle ℝ F₁ V₁]
  [ContMDiffVectorBundle ∞ F₁ V₁ 𝓘(ℝ, E)] [FiniteDimensional ℂ F₂]
  [∀ x, Module ℝ (V₂ x)] [∀ x, IsTopologicalAddGroup (V₂ x)]
  [∀ x, ContinuousSMul ℝ (V₂ x)] [VectorBundle ℝ F₂ V₂]
  [ContMDiffVectorBundle ∞ F₂ V₂ 𝓘(ℝ, E)] in
private theorem mdifferentiableAt_prod_components {s : Π y : M, (V₁ ×ᵇ V₂) y} {x : M}
    (hs : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F₁ × F₂))
      (fun y ↦ TotalSpace.mk' (F₁ × F₂) (E := V₁ ×ᵇ V₂) y (s y)) x) :
    MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F₁)) (T% fun y ↦ (s y).1) x ∧
      MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F₂))
        (T% fun y ↦ (s y).2) x := by
  rw [mdifferentiableAt_section] at hs ⊢; rw [mdifferentiableAt_section]
  simp only [FiberBundle.prod_trivializationAt'] at hs
  exact ⟨(fst ℝ F₁ F₂).mdifferentiableAt.comp x hs,
    (snd ℝ F₁ F₂).mdifferentiableAt.comp x hs⟩

/-- Direct-sum covariant derivative `∇₁ ⊕ ∇₂` on `V₁ ×ᵇ V₂`. -/
@[expose] def prodCovariantDerivative (cov₁ : CovariantDerivative 𝓘(ℝ, E) F₁ V₁)
    (cov₂ : CovariantDerivative 𝓘(ℝ, E) F₂ V₂) :
    CovariantDerivative 𝓘(ℝ, E) (F₁ × F₂) (V₁ ×ᵇ V₂) where
  toFun s x := (cov₁ (fun y ↦ (s y).1) x).prod (cov₂ (fun y ↦ (s y).2) x)
  isCovariantDerivativeOnUniv :=
    { add := fun {s t x} hs ht _ ↦ by
        obtain ⟨hs₁, hs₂⟩ := mdifferentiableAt_prod_components hs
        obtain ⟨ht₁, ht₂⟩ := mdifferentiableAt_prod_components ht
        ext v
        · exact congrArg (· v) (cov₁.isCovariantDerivativeOnUniv.add hs₁ ht₁)
        · exact congrArg (· v) (cov₂.isCovariantDerivativeOnUniv.add hs₂ ht₂)
      leibniz := fun {s f x} hs hf _ ↦ by
        obtain ⟨hs₁, hs₂⟩ := mdifferentiableAt_prod_components hs
        ext v
        · exact congrArg (· v) (cov₁.isCovariantDerivativeOnUniv.leibniz hs₁ hf)
        · exact congrArg (· v) (cov₂.isCovariantDerivativeOnUniv.leibniz hs₂ hf) }

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]
  [FiniteDimensional ℂ F₁] [VectorBundle ℝ F₁ V₁]
  [ContMDiffVectorBundle ∞ F₁ V₁ 𝓘(ℝ, E)] [FiniteDimensional ℂ F₂]
  [VectorBundle ℝ F₂ V₂] [ContMDiffVectorBundle ∞ F₂ V₂ 𝓘(ℝ, E)] in
/-- Pointwise evaluation of `ComplexGeometricAnalysis.prodCovariantDerivative`. -/
@[simp, grind =]
theorem prodCovariantDerivative_apply (cov₁ : CovariantDerivative 𝓘(ℝ, E) F₁ V₁)
    (cov₂ : CovariantDerivative 𝓘(ℝ, E) F₂ V₂) (s : Π y : M, (V₁ ×ᵇ V₂) y)
    (x : M) (v : TangentSpace 𝓘(ℝ, E) x) :
    prodCovariantDerivative cov₁ cov₂ s x v =
      (cov₁ (fun y ↦ (s y).1) x v, cov₂ (fun y ↦ (s y).2) x v) := rfl

/-- The direct-sum connection of two smooth connections is smooth. -/
instance instContMDiffProdCovariantDerivative (cov₁ : CovariantDerivative 𝓘(ℝ, E) F₁ V₁)
    (cov₂ : CovariantDerivative 𝓘(ℝ, E) F₂ V₂)
    [ContMDiffCovariantDerivative cov₁ ∞] [ContMDiffCovariantDerivative cov₂ ∞] :
    ContMDiffCovariantDerivative (prodCovariantDerivative cov₁ cov₂) ∞ where
  contMDiff.contMDiff {s} hs := by
    have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
    rw [contMDiffOn_univ] at hs ⊢
    refine (TauCeti.Manifold.contMDiff_hom_iff _).mpr fun X hX y ↦
      Bundle.contMDiffAt_totalSpace_prod_iff.mpr
        ⟨cov₁.contMDiff_apply hX
          (fun z ↦ (Bundle.contMDiffAt_totalSpace_prod_iff.mp (hs z)).1) y,
         cov₂.contMDiff_apply hX
          (fun z ↦ (Bundle.contMDiffAt_totalSpace_prod_iff.mp (hs z)).2) y⟩

/-- Curvature tensor of `∇₁ ⊕ ∇₂` acts componentwise. -/
theorem curvatureTensor_prod (cov₁ : CovariantDerivative 𝓘(ℝ, E) F₁ V₁)
    (cov₂ : CovariantDerivative 𝓘(ℝ, E) F₂ V₂)
    [ContMDiffCovariantDerivative cov₁ ∞] [ContMDiffCovariantDerivative cov₂ ∞]
    (x : M) (u v : TangentSpace 𝓘(ℝ, E) x) (w : (V₁ ×ᵇ V₂) x) :
    have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
    have : FiniteDimensional ℝ F₁ := FiniteDimensional.trans ℝ ℂ F₁
    have : FiniteDimensional ℝ F₂ := FiniteDimensional.trans ℝ ℂ F₂
    (prodCovariantDerivative cov₁ cov₂).curvatureTensor x u v w =
      (cov₁.curvatureTensor x u v w.1, cov₂.curvatureTensor x u v w.2) := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have : FiniteDimensional ℝ F₁ := FiniteDimensional.trans ℝ ℂ F₁
  have : FiniteDimensional ℝ F₂ := FiniteDimensional.trans ℝ ℂ F₂
  dsimp only
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq 𝓘(ℝ, E) E ∞ u
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq 𝓘(ℝ, E) E ∞ v
  obtain ⟨s₁, hs₁, hw₁⟩ := exists_contMDiff_section_eq 𝓘(ℝ, E) F₁ ∞ w.1
  obtain ⟨s₂, hs₂, hw₂⟩ := exists_contMDiff_section_eq 𝓘(ℝ, E) F₂ ∞ w.2
  let s : Π y : M, (V₁ ×ᵇ V₂) y := fun y ↦ (s₁ y, s₂ y)
  have hs : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F₁ × F₂)) ∞
      (fun y ↦ TotalSpace.mk' (F₁ × F₂) (E := V₁ ×ᵇ V₂) y (s y)) := fun y ↦
    Bundle.contMDiffAt_totalSpace_prod_iff.mpr ⟨hs₁ y, hs₂ y⟩
  have hsw : s x = w := Prod.ext hw₁ hw₂
  conv_lhs => rw [← hsw]
  rw [← hw₁, ← hw₂,
    (prodCovariantDerivative cov₁ cov₂).curvatureTensor_apply x hX hY hs,
    cov₁.curvatureTensor_apply x hX hY hs₁, cov₂.curvatureTensor_apply x hX hY hs₂,
    curvatureOperator_apply, curvatureOperator_apply, curvatureOperator_apply]; rfl

end DirectSumReal

section DirectSumComplex

variable {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℂ F₁]
  [FiniteDimensional ℂ F₁] {V₁ : M → Type*} [∀ x, AddCommGroup (V₁ x)]
  [∀ x, Module ℂ (V₁ x)] [∀ x, Module ℝ (V₁ x)] [∀ x, IsScalarTower ℝ ℂ (V₁ x)]
  [∀ x, TopologicalSpace (V₁ x)] [∀ x, IsTopologicalAddGroup (V₁ x)]
  [∀ x, ContinuousSMul ℝ (V₁ x)] [∀ x, ContinuousSMul ℂ (V₁ x)]
  [TopologicalSpace (TotalSpace F₁ V₁)] [FiberBundle F₁ V₁] [VectorBundle ℝ F₁ V₁]
  [VectorBundle ℂ F₁ V₁] [ContMDiffVectorBundle ∞ F₁ V₁ 𝓘(ℝ, E)]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℂ F₂]
  [FiniteDimensional ℂ F₂] {V₂ : M → Type*} [∀ x, AddCommGroup (V₂ x)]
  [∀ x, Module ℂ (V₂ x)] [∀ x, Module ℝ (V₂ x)] [∀ x, IsScalarTower ℝ ℂ (V₂ x)]
  [∀ x, TopologicalSpace (V₂ x)] [∀ x, IsTopologicalAddGroup (V₂ x)]
  [∀ x, ContinuousSMul ℝ (V₂ x)] [∀ x, ContinuousSMul ℂ (V₂ x)]
  [TopologicalSpace (TotalSpace F₂ V₂)] [FiberBundle F₂ V₂] [VectorBundle ℝ F₂ V₂]
  [VectorBundle ℂ F₂ V₂] [ContMDiffVectorBundle ∞ F₂ V₂ 𝓘(ℝ, E)]

/-- Direct-sum Chern connection law on `V₁ ×ᵇ V₂`. -/
theorem isBundleChernConnection_prod
    {h₁ : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F₁ V₁}
    {hI₁ : ∀ x (u w : V₁ x),
      h₁.inner x (Complex.I • u) (Complex.I • w) = h₁.inner x u w}
    {cov₁ : CovariantDerivative 𝓘(ℝ, E) F₁ V₁}
    (hC₁ : IsBundleChernConnection E F₁ V₁ h₁ hI₁ cov₁)
    {h₂ : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F₂ V₂}
    {hI₂ : ∀ x (u w : V₂ x),
      h₂.inner x (Complex.I • u) (Complex.I • w) = h₂.inner x u w}
    {cov₂ : CovariantDerivative 𝓘(ℝ, E) F₂ V₂}
    (hC₂ : IsBundleChernConnection E F₂ V₂ h₂ hI₂ cov₂) :
    IsBundleChernConnection E (F₁ × F₂) (V₁ ×ᵇ V₂)
      (prodContMDiffRiemannianMetric h₁ h₂)
      (fun x u w ↦ by
        simp only [prodContMDiffRiemannianMetric_inner, Prod.smul_fst, Prod.smul_snd,
          hI₁, hI₂])
      (prodCovariantDerivative cov₁ cov₂) := by
  refine isBundleChernConnection_of_real_metricCompatible ?_ ?_ ?_
  · rw [CovariantDerivative.isComplexConnection_iff]
    intro s x hs; obtain ⟨hs₁, hs₂⟩ := mdifferentiableAt_prod_components hs
    exact ContinuousLinearMap.ext fun v ↦ Prod.ext
      (congrArg (· v) (hC₁.isComplexConnection.complex_I_smul hs₁))
      (congrArg (· v) (hC₂.isComplexConnection.complex_I_smul hs₂))
  · intro x s t hs ht v
    obtain ⟨hs₁, hs₂⟩ := mdifferentiableAt_prod_components hs
    obtain ⟨ht₁, ht₂⟩ := mdifferentiableAt_prod_components ht
    have hd1 :
        MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) (fun y ↦ h₁.inner y (s y).1 (t y).1) x := by
      let _ : RiemannianBundle V₁ := ⟨h₁.toRiemannianMetric⟩
      let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ F₁ V₁ :=
        Bundle.instIsContMDiffRiemannianBundle h₁
      simpa [Bundle.ContMDiffRiemannianMetric.inner_eq] using
        MDifferentiableAt.inner_bundle (IB := 𝓘(ℝ, E)) (IM := 𝓘(ℝ, E))
          (F := F₁) (E := V₁) hs₁ ht₁
    have hd2 :
        MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) (fun y ↦ h₂.inner y (s y).2 (t y).2) x := by
      let _ : RiemannianBundle V₂ := ⟨h₂.toRiemannianMetric⟩
      let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ F₂ V₂ :=
        Bundle.instIsContMDiffRiemannianBundle h₂
      simpa [Bundle.ContMDiffRiemannianMetric.inner_eq] using
        MDifferentiableAt.inner_bundle (IB := 𝓘(ℝ, E)) (IM := 𝓘(ℝ, E))
          (F := F₂) (E := V₂) hs₂ ht₂
    simp only [prodContMDiffRiemannianMetric_inner, prodCovariantDerivative_apply]
    have hadd : (fun y ↦ h₁.inner y (s y).1 (t y).1 + h₂.inner y (s y).2 (t y).2) =
        (fun y ↦ h₁.inner y (s y).1 (t y).1) + (fun y ↦ h₂.inner y (s y).2 (t y).2) := rfl
    rw [hadd, mvfderiv_add hd1 hd2, add_apply, mvfderiv_real_inner_of_chern hC₁ hs₁ ht₁ v,
      mvfderiv_real_inner_of_chern hC₂ hs₂ ht₂ v]; ring
  · intro s x hs
    obtain ⟨hs₁, hs₂⟩ := mdifferentiableAt_prod_components hs
    have hmd_c : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F₁ × F₂)
        (fun y ↦ (trivializationAt (F₁ × F₂) (V₁ ×ᵇ V₂) x ⟨y, s y⟩).2) x :=
      (mdifferentiableAt_section (IB := 𝓘(ℝ, E)) (s := s) (b₀ := x)).mp hs
    have hfst (v) :
        (mvfderiv 𝓘(ℝ, E)
          (fun y ↦ (trivializationAt (F₁ × F₂) (V₁ ×ᵇ V₂) x ⟨y, s y⟩).2) x v).1 =
          mvfderiv 𝓘(ℝ, E) (fun y ↦ (trivializationAt F₁ V₁ x ⟨y, (s y).1⟩).2) x v :=
      ((fst ℝ F₁ F₂).mvfderiv_comp_apply hmd_c v).symm
    have hsnd (v) :
        (mvfderiv 𝓘(ℝ, E)
          (fun y ↦ (trivializationAt (F₁ × F₂) (V₁ ×ᵇ V₂) x ⟨y, s y⟩).2) x v).2 =
          mvfderiv 𝓘(ℝ, E) (fun y ↦ (trivializationAt F₂ V₂ x ⟨y, (s y).2⟩).2) x v :=
      ((snd ℝ F₁ F₂).mvfderiv_comp_apply hmd_c v).symm
    have hsymm (w : F₁ × F₂) :
        (trivializationAt (F₁ × F₂) (V₁ ×ᵇ V₂) x).symmL ℂ x w =
          ((trivializationAt F₁ V₁ x).symmL ℂ x w.1,
           (trivializationAt F₂ V₂ x).symmL ℂ x w.2) := by
      rw [Trivialization.symmL_apply _ (mem_baseSet_trivializationAt _ _ x),
        Trivialization.symmL_apply _ (mem_baseSet_trivializationAt _ _ x),
        Trivialization.symmL_apply _ (mem_baseSet_trivializationAt _ _ x),
        Trivialization.symm_apply _ (mem_baseSet_trivializationAt _ _ x)]; rfl
    ext v
    · simpa only [SmoothAlmostComplexStructure.zeroOnePart_apply, holomorphicDbar_apply,
        prodCovariantDerivative_apply, hsymm, hfst, Prod.smul_fst, Prod.fst_add] using
        congrArg (· v) (hC₁.zeroOnePart_eq_holomorphicDbar hs₁)
    · simpa only [SmoothAlmostComplexStructure.zeroOnePart_apply, holomorphicDbar_apply,
        prodCovariantDerivative_apply, hsymm, hsnd, Prod.smul_snd, Prod.snd_add] using
        congrArg (· v) (hC₂.zeroOnePart_eq_holomorphicDbar hs₂)

omit [∀ x, ContinuousSMul ℂ (V₁ x)] [VectorBundle ℂ F₁ V₁]
  [∀ x, ContinuousSMul ℂ (V₂ x)] [VectorBundle ℂ F₂ V₂] in
/-- Kähler curvature endomorphism of `∇₁ ⊕ ∇₂` acts componentwise. -/
theorem kahlerCurvatureEnd_prod (hσ : σ.IsKahler E)
    (cov₁ : CovariantDerivative 𝓘(ℝ, E) F₁ V₁)
    (cov₂ : CovariantDerivative 𝓘(ℝ, E) F₂ V₂)
    [ContMDiffCovariantDerivative cov₁ ∞] [ContMDiffCovariantDerivative cov₂ ∞]
    (x : M) (w : (V₁ ×ᵇ V₂) x) :
    kahlerCurvatureEnd hσ (prodCovariantDerivative cov₁ cov₂) x w =
      (kahlerCurvatureEnd hσ cov₁ x w.1, kahlerCurvatureEnd hσ cov₂ x w.2) := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have : FiniteDimensional ℝ F₁ := FiniteDimensional.trans ℝ ℂ F₁
  have : FiniteDimensional ℝ F₂ := FiniteDimensional.trans ℝ ℂ F₂
  rw [kahlerCurvatureEnd_def, kahlerCurvatureEnd_def, kahlerCurvatureEnd_def,
    LinearMap.kahlerContraction_apply, LinearMap.kahlerContraction_apply,
    LinearMap.kahlerContraction_apply]
  apply Prod.ext
  · rw [Prod.fst_sum]; refine Finset.sum_congr rfl fun α _ ↦ ?_
    change (Complex.I • ((2⁻¹ : ℝ) •
      ((prodCovariantDerivative cov₁ cov₂).curvatureTensor x _ _ w -
      Complex.I • (prodCovariantDerivative cov₁ cov₂).curvatureTensor x _ _
        (Complex.I • w)))).1 = _
    rw [curvatureTensor_prod, curvatureTensor_prod]; rfl
  · rw [Prod.snd_sum]; refine Finset.sum_congr rfl fun α _ ↦ ?_
    change (Complex.I • ((2⁻¹ : ℝ) •
      ((prodCovariantDerivative cov₁ cov₂).curvatureTensor x _ _ w -
      Complex.I • (prodCovariantDerivative cov₁ cov₂).curvatureTensor x _ _
        (Complex.I • w)))).2 = _
    rw [curvatureTensor_prod, curvatureTensor_prod]; rfl

/-- Direct-sum Hermitian–Einstein law for equal-factor bundles under standard Lean axioms. -/
theorem isHermitianEinsteinMetric_prod_of_same_factor {hσ : σ.IsKahler E}
    {h₁ : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F₁ V₁}
    {hI₁ : ∀ x (u w : V₁ x),
      h₁.inner x (Complex.I • u) (Complex.I • w) = h₁.inner x u w}
    {h₂ : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F₂ V₂}
    {hI₂ : ∀ x (u w : V₂ x),
      h₂.inner x (Complex.I • u) (Complex.I • w) = h₂.inner x u w}
    {γ : ℝ} (he₁ : IsHermitianEinsteinMetric hσ h₁ hI₁ γ)
    (he₂ : IsHermitianEinsteinMetric hσ h₂ hI₂ γ) :
    IsHermitianEinsteinMetric hσ (prodContMDiffRiemannianMetric h₁ h₂)
      (fun x u w ↦ by
        simp only [prodContMDiffRiemannianMetric_inner, Prod.smul_fst, Prod.smul_snd,
          hI₁, hI₂]) γ := by
  obtain ⟨cov₁, _, hC₁, hHE₁⟩ := he₁; obtain ⟨cov₂, _, hC₂, hHE₂⟩ := he₂
  refine ⟨prodCovariantDerivative cov₁ cov₂, inferInstance,
    isBundleChernConnection_prod hC₁ hC₂, fun x ↦ LinearMap.ext fun w ↦ ?_⟩
  rw [kahlerCurvatureEnd_prod hσ cov₁ cov₂ x w, hHE₁ x, hHE₂ x]; rfl

/-- Direct-sum admission of Hermitian–Einstein metrics for equal-factor bundles under standard
Lean axioms. -/
theorem admitsHermitianEinsteinMetric_prod_of_same_factor {hσ : σ.IsKahler E} {γ : ℝ}
    (h₁ : ∃ (h : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F₁ V₁)
      (hI : ∀ x (u w : V₁ x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w),
      IsHermitianEinsteinMetric hσ h hI γ)
    (h₂ : ∃ (h : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F₂ V₂)
      (hI : ∀ x (u w : V₂ x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w),
      IsHermitianEinsteinMetric hσ h hI γ) :
    AdmitsHermitianEinsteinMetric (F₁ × F₂) (V₁ ×ᵇ V₂) hσ := by
  obtain ⟨m₁, hI₁, he₁⟩ := h₁; obtain ⟨m₂, hI₂, he₂⟩ := h₂
  exact ⟨prodContMDiffRiemannianMetric m₁ m₂, fun x u w ↦ by
      simp only [prodContMDiffRiemannianMetric_inner, Prod.smul_fst, Prod.smul_snd, hI₁, hI₂],
    γ, isHermitianEinsteinMetric_prod_of_same_factor he₁ he₂⟩


end DirectSumComplex

end ManifoldBase

/-! ### Part 3: Functorial witnesses on `GaussianComplexTorus` and `OnePoint ℂ` -/

/-- Witness 1 under standard Lean axioms: Kähler scaling, orthogonal direct-sum, and constant
metric rescaling Hermitian–Einstein laws instantiated explicitly with Einstein factor `γ = 0` on
`Bundle.Trivial GaussianComplexTorus ℂ`. -/
theorem trivial_lineBundle_gaussianComplexTorus_functorial_he_witnesses :
    (∃ (h : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
        (Bundle.Trivial GaussianComplexTorus ℂ))
      (hI : ∀ x u w, h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w),
      IsHermitianEinsteinMetric (isKahler_gaussianTorusKahlerForm.smul_of_pos (c := 2) two_pos)
        h hI 0) ∧
    (∃ (h : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ (ℂ × ℂ)
        (Bundle.Trivial GaussianComplexTorus ℂ ×ᵇ Bundle.Trivial GaussianComplexTorus ℂ))
      (hI : ∀ x u w, h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w),
      IsHermitianEinsteinMetric isKahler_gaussianTorusKahlerForm h hI 0) ∧
    (∃ (h : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
        (Bundle.Trivial GaussianComplexTorus ℂ))
      (hI : ∀ x u w, h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w),
      IsHermitianEinsteinMetric isKahler_gaussianTorusKahlerForm
        (h.rescale (fun _ ↦ (3 : ℝ)) contMDiff_const (fun _ ↦ by positivity))
        (fun x u w ↦ by simp only [Bundle.ContMDiffRiemannianMetric.rescale_inner, hI]) 0) := by
  obtain ⟨h, hI, he⟩ :=
    trivial_exists_isHermitianEinsteinMetric_zero (F := ℂ) isKahler_gaussianTorusKahlerForm
  refine ⟨⟨h, hI, ?_⟩, ⟨prodContMDiffRiemannianMetric h h, ?_, ?_⟩,
    ⟨h, hI, isHermitianEinsteinMetric_rescale_const (by positivity) he⟩⟩
  · simpa only [mul_zero] using
      (isHermitianEinsteinMetric_smul_of_pos_iff isKahler_gaussianTorusKahlerForm two_pos).mpr he
  · intro x u w; exact congrArg₂ (· + ·) (hI x u.1 w.1) (hI x u.2 w.2)
  · exact isHermitianEinsteinMetric_prod_of_same_factor he he

/-- Witness 2 under standard Lean axioms: Kähler scaling, orthogonal direct-sum, and constant
metric rescaling Hermitian–Einstein laws instantiated explicitly with Einstein factor `γ = 0` on
`Bundle.Trivial (OnePoint ℂ) ℂ`. -/
theorem trivial_lineBundle_onePoint_functorial_he_witnesses :
    (∃ (h : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
        (Bundle.Trivial (OnePoint ℂ) ℂ))
      (hI : ∀ x u w, h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w),
      IsHermitianEinsteinMetric (OnePoint.isKahler_fubiniStudyForm.smul_of_pos (c := 2) two_pos)
        h hI 0) ∧
    (∃ (h : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ (ℂ × ℂ)
        (Bundle.Trivial (OnePoint ℂ) ℂ ×ᵇ Bundle.Trivial (OnePoint ℂ) ℂ))
      (hI : ∀ x u w, h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w),
      IsHermitianEinsteinMetric OnePoint.isKahler_fubiniStudyForm h hI 0) ∧
    (∃ (h : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
        (Bundle.Trivial (OnePoint ℂ) ℂ))
      (hI : ∀ x u w, h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w),
      IsHermitianEinsteinMetric OnePoint.isKahler_fubiniStudyForm
        (h.rescale (fun _ ↦ (3 : ℝ)) contMDiff_const (fun _ ↦ by positivity))
        (fun x u w ↦ by simp only [Bundle.ContMDiffRiemannianMetric.rescale_inner, hI]) 0) := by
  obtain ⟨h, hI, he⟩ :=
    trivial_exists_isHermitianEinsteinMetric_zero (F := ℂ) OnePoint.isKahler_fubiniStudyForm
  refine ⟨⟨h, hI, ?_⟩, ⟨prodContMDiffRiemannianMetric h h, ?_, ?_⟩,
    ⟨h, hI, isHermitianEinsteinMetric_rescale_const (by positivity) he⟩⟩
  · simpa only [mul_zero] using
      (isHermitianEinsteinMetric_smul_of_pos_iff OnePoint.isKahler_fubiniStudyForm two_pos).mpr he
  · intro x u w; exact congrArg₂ (· + ·) (hI x u.1 w.1) (hI x u.2 w.2)
  · exact isHermitianEinsteinMetric_prod_of_same_factor he he

end ComplexGeometricAnalysis
end
