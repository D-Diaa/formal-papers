module

public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.PressureRiesz
public import TauCeti.Analysis.Sobolev.BesselPotential.Embedding
public import TauCeti.Analysis.Sobolev.Wkp.LineDeriv
public import TauCeti.MeasureTheory.Function.Lp.CastMeasure

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.Distribution.TestFunction.Approximation
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Distribution.TestFunction.Lp
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.Sobolev.W1p.DifferenceQuotient
import TauCeti.Analysis.Sobolev.WeakDeriv.Classical
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Translation Commutation of Riesz Multipliers and Sobolev $L^\infty$ Embedding

Establishes spatial translation commutation and weak-derivative commutation for the real
Calderón–Zygmund Hessian multiplier `hessianRealCLM` on $L^2(\mathbb{R}^3)$, the $L^p$
difference-quotient estimate for `hessianRealCLM` ($1 < p < \infty$), Fatou's lemma for classical
derivatives from uniform $L^p$ difference-quotient bounds, and the $W^{2,2}(\mathbb{R}^3)
\hookrightarrow L^\infty(\mathbb{R}^3)$ pointwise bound in terms of coordinate partial derivatives.

## Main declarations
* `IncompressibleNavierStokes.fourier_translateLp`
* `IncompressibleNavierStokes.fourierMultiplierCLM_translateLp`
* `IncompressibleNavierStokes.hessianRealCLM_translateLp`
* `IncompressibleNavierStokes.exists_eLpNorm_hessianRealCLM_translate_sub_le`
* `IncompressibleNavierStokes.hasWeakLineDerivOn_hessianRealCLM`
* `IncompressibleNavierStokes.derivCoord`
* `IncompressibleNavierStokes.eLpNorm_derivCoord_le_of_diffQuot`
* `IncompressibleNavierStokes.exists_sobolev_linfty_const`
-/

@[expose] public section

noncomputable section

namespace IncompressibleNavierStokes

open EuclideanSpace MeasureTheory Metric Set Filter TopologicalSpace Module
open scoped BoundedContinuousFunction ContDiff Distributions ENNReal FourierTransform
  InnerProductSpace NNReal RealInnerProductSpace SchwartzMap Topology

/-! ### Translation commutation of Fourier multipliers and `hessianRealCLM` -/

lemma memLp_fourierChar_inner (h : Vec3) :
    MemLp (fun ξ : Vec3 ↦ (𝐞 ⟪h, ξ⟫ : ℂ)) ∞ (volume : Measure Vec3) :=
  memLp_top_of_bound (Continuous.aestronglyMeasurable
    (continuous_subtype_val.comp (Real.continuous_fourierChar.comp
      (continuous_const.inner continuous_id)))) 1
    (Eventually.of_forall fun ξ ↦ by simp)

private lemma memLp_fourierChar_inner_coeFn (h : Vec3) :
    ((memLp_fourierChar_inner h).toLp (fun ξ : Vec3 ↦ (𝐞 ⟪h, ξ⟫ : ℂ)) : Vec3 → ℂ) =ᵐ[volume]
      fun ξ ↦ (𝐞 ⟪h, ξ⟫ : ℂ) :=
  (memLp_fourierChar_inner h).coeFn_toLp

private lemma fourier_comp_add_eq (f : 𝓢(Vec3, ℂ)) (h ξ : Vec3) :
    𝓕 (fun x ↦ f (x + h)) ξ = (𝐞 ⟪h, ξ⟫ : ℂ) • 𝓕 (f : Vec3 → ℂ) ξ := by
  simp only [Real.fourier_eq]
  have hcov : ∫ x : Vec3, 𝐞 (-⟪x, ξ⟫) • f (x + h) =
      ∫ y : Vec3, 𝐞 (-⟪y - h, ξ⟫) • f y := by
    simpa [sub_eq_add_neg] using
      (integral_add_right_eq_self (μ := volume) (fun y : Vec3 ↦ 𝐞 (-⟪y - h, ξ⟫) • f y) h)
  rw [hcov, ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  have hce : (𝐞 (-⟪y - h, ξ⟫) : ℂ) = (𝐞 ⟪h, ξ⟫ : ℂ) * (𝐞 (-⟪y, ξ⟫) : ℂ) := by
    rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul]
    congr 2
    rw [inner_sub_left]
    ring
  change (𝐞 (-⟪y - h, ξ⟫) : ℂ) • f y = (𝐞 ⟪h, ξ⟫ : ℂ) • ((𝐞 (-⟪y, ξ⟫) : ℂ) • f y)
  rw [hce, mul_smul]

theorem fourier_translateLp (h : Vec3) (f : Lp ℂ 2 (volume : Measure Vec3)) :
    𝓕 (Measure.translateLp volume 2 h f) =
      (memLp_fourierChar_inner h).toLp _ • 𝓕 f := by
  let _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let mh := (memLp_fourierChar_inner h).toLp (fun ξ : Vec3 ↦ (𝐞 ⟪h, ξ⟫ : ℂ))
  let L₁ : Lp ℂ 2 (volume : Measure Vec3) → Lp ℂ 2 (volume : Measure Vec3) :=
    fun g ↦ 𝓕 (Measure.translateLp volume 2 h g)
  let L₂ : Lp ℂ 2 (volume : Measure Vec3) → Lp ℂ 2 (volume : Measure Vec3) :=
    fun g ↦ mh • 𝓕 g
  have hC₁ : Continuous L₁ :=
    (Lp.fourierTransformₗᵢ Vec3 ℂ).continuous.comp
      (Measure.translateLp (F := ℂ) volume 2 h).continuous
  have hC₂ : Continuous L₂ := by
    let M : Lp ℂ 2 (volume : Measure Vec3) →L[ℂ] Lp ℂ 2 (volume : Measure Vec3) :=
      ((ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).holderL
        (volume : Measure Vec3) ∞ 2 2 mh).comp
        (FourierTransform.fourierCLM ℂ (Lp ℂ 2 (volume : Measure Vec3)))
    have hsm : L₂ = M := by
      ext1 g
      apply Lp.ext
      filter_upwards [(ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).coeFn_holder
          (r := 2) mh (𝓕 g), MeasureTheory.Lp.coeFn_lpSMul (r := 2) mh (𝓕 g)] with ξ h1 h2
      dsimp only [L₂, M, ContinuousLinearMap.comp_apply]
      rw [h2, Pi.smul_apply', FourierTransform.fourierCLM_apply,
        ContinuousLinearMap.holderL_apply_apply, h1]
      rfl
    rw [hsm]
    exact M.continuous
  have heq : L₁ = L₂ := by
    refine Continuous.ext_on (SchwartzMap.denseRange_toLpCLM (E := Vec3) (F := ℂ) (μ := volume)
      (p := 2) ENNReal.ofNat_ne_top) hC₁ hC₂ ?_
    rintro _ ⟨f, rfl⟩
    dsimp only [L₁, L₂, SchwartzMap.toLpCLM_apply]
    have hgf_int : Integrable (fun x : Vec3 ↦ f (x + h)) volume :=
      (f.integrable).comp_add_right h
    have hgf_lp : MemLp (fun x : Vec3 ↦ f (x + h)) 2 volume :=
      (f.memLp 2).comp_measurePreserving (measurePreserving_add_right volume h)
    have htr : Measure.translateLp volume 2 h (f.toLp 2) = hgf_lp.toLp _ := by
      apply Lp.ext
      filter_upwards [Measure.coeFn_translateLp h (f.toLp 2), f.coeFn_toLp 2,
        (measurePreserving_add_right volume h).quasiMeasurePreserving.ae_eq_comp
          (f.coeFn_toLp 2), hgf_lp.coeFn_toLp] with x h1 h2 h3 h4
      dsimp only [Function.comp_apply] at h1 h3
      rw [h1, h3, h4]
    rw [htr, SchwartzMap.toLp_fourier_eq]
    apply Lp.ext
    filter_upwards [hgf_int.coeFn_fourier_toLp hgf_lp,
      MeasureTheory.Lp.coeFn_lpSMul (r := 2) mh ((𝓕 f).toLp 2),
      memLp_fourierChar_inner_coeFn h, (𝓕 f).coeFn_toLp 2] with ξ h1 h2 h3 h4
    rw [h1, h2, Pi.smul_apply', h3, h4, fourier_comp_add_eq, SchwartzMap.fourier_coe]
  exact congrFun heq f

theorem fourierMultiplierCLM_translateLp (m : Lp ℂ ∞ (volume : Measure Vec3)) (h : Vec3)
    (f : Lp ℂ 2 (volume : Measure Vec3)) :
    Lp.fourierMultiplierCLM ℂ m (Measure.translateLp volume 2 h f) =
      Measure.translateLp volume 2 h (Lp.fourierMultiplierCLM ℂ m f) := by
  apply (Lp.fourierTransformₗᵢ Vec3 ℂ).injective
  have hL : 𝓕 (Lp.fourierMultiplierCLM ℂ m (Measure.translateLp volume 2 h f)) =
      m • ((memLp_fourierChar_inner h).toLp _ • 𝓕 f) := by
    rw [Lp.fourier_fourierMultiplierCLM, fourier_translateLp]
  have hR : 𝓕 (Measure.translateLp volume 2 h (Lp.fourierMultiplierCLM ℂ m f)) =
      (memLp_fourierChar_inner h).toLp _ • (m • 𝓕 f) := by
    rw [fourier_translateLp, Lp.fourier_fourierMultiplierCLM]
  change 𝓕 (Lp.fourierMultiplierCLM ℂ m (Measure.translateLp volume 2 h f)) =
    𝓕 (Measure.translateLp volume 2 h (Lp.fourierMultiplierCLM ℂ m f))
  rw [hL, hR]
  apply Lp.ext
  filter_upwards
    [MeasureTheory.Lp.coeFn_lpSMul (r := 2) m ((memLp_fourierChar_inner h).toLp _ • 𝓕 f),
    MeasureTheory.Lp.coeFn_lpSMul (r := 2) ((memLp_fourierChar_inner h).toLp _) (𝓕 f),
    MeasureTheory.Lp.coeFn_lpSMul (r := 2) ((memLp_fourierChar_inner h).toLp _) (m • 𝓕 f),
    MeasureTheory.Lp.coeFn_lpSMul (r := 2) m (𝓕 f)] with ξ h1 h2 h3 h4
  simp only [Pi.smul_apply', smul_eq_mul] at h1 h2 h3 h4 ⊢
  rw [h1, h2, h3, h4]
  ring

theorem hessianRealCLM_translateLp (i j : Fin 3) (h : Vec3)
    (f : Lp ℝ 2 (volume : Measure Vec3)) :
    hessianRealCLM i j (Measure.translateLp volume 2 h f) =
      Measure.translateLp volume 2 h (hessianRealCLM i j f) := by
  simp only [hessianRealCLM_apply]
  have h1 : Complex.ofRealCLM.compLpL 2 (volume : Measure Vec3)
      (Measure.translateLp volume 2 h f) =
      Measure.translateLp volume 2 h (Complex.ofRealCLM.compLpL 2 (volume : Measure Vec3) f) :=
    (Complex.ofRealCLM.restrictScalars ℝ).compLpL_translateLp h f
  have h2 := fourierMultiplierCLM_translateLp
    (TauCeti.hessianSymbolLp (single i (1 : ℝ)) (single j (1 : ℝ))) h
    (Complex.ofRealCLM.compLpL 2 (volume : Measure Vec3) f)
  have h3 : Complex.reCLM.compLpL 2 (volume : Measure Vec3)
      (Measure.translateLp volume 2 h (Lp.fourierMultiplierCLM ℂ
        (TauCeti.hessianSymbolLp (single i (1 : ℝ)) (single j (1 : ℝ)))
        (Complex.ofRealCLM.compLpL 2 (volume : Measure Vec3) f))) =
      Measure.translateLp volume 2 h (Complex.reCLM.compLpL 2 (volume : Measure Vec3)
        (Lp.fourierMultiplierCLM ℂ
          (TauCeti.hessianSymbolLp (single i (1 : ℝ)) (single j (1 : ℝ)))
          (Complex.ofRealCLM.compLpL 2 (volume : Measure Vec3) f))) :=
    (Complex.reCLM.restrictScalars ℝ).compLpL_translateLp h _
  rw [h1, h2, h3]

theorem exists_eLpNorm_hessianRealCLM_translate_sub_le {p : ℝ≥0∞}
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    ∃ C : ℝ≥0, ∀ (i j : Fin 3) (h : Vec3) (f : Lp ℝ 2 (volume : Measure Vec3)),
      eLpNorm (fun x ↦ hessianRealCLM i j f (x + h) - hessianRealCLM i j f x) p volume ≤
        C * eLpNorm (fun x ↦ f (x + h) - f x) p volume := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_hessianRealCLM_le hp hp_top
  refine ⟨C, fun i j h f ↦ ?_⟩
  let g : Lp ℝ 2 (volume : Measure Vec3) := Measure.translateLp volume 2 h f - f
  have hT : hessianRealCLM i j g =
      Measure.translateLp volume 2 h (hessianRealCLM i j f) - hessianRealCLM i j f := by
    simp only [g, map_sub, hessianRealCLM_translateLp]
  have hae_L : (hessianRealCLM i j g : Vec3 → ℝ) =ᵐ[volume]
      fun x ↦ hessianRealCLM i j f (x + h) - hessianRealCLM i j f x := by
    rw [hT]
    filter_upwards [Lp.coeFn_sub (Measure.translateLp volume 2 h (hessianRealCLM i j f))
      (hessianRealCLM i j f), Measure.coeFn_translateLp h (hessianRealCLM i j f)] with x h1 h2
    rw [h1, Pi.sub_apply, h2, Function.comp_apply]
  have hae_R : (g : Vec3 → ℝ) =ᵐ[volume] fun x ↦ f (x + h) - f x := by
    filter_upwards [Lp.coeFn_sub (Measure.translateLp volume 2 h f) f,
      Measure.coeFn_translateLp h f] with x h1 h2
    rw [h1, Pi.sub_apply, h2, Function.comp_apply]
  rw [← eLpNorm_congr_ae hae_L, ← eLpNorm_congr_ae hae_R]
  exact hC i j g

/-! ### Weak-derivative commutation for `hessianRealCLM` -/

private lemma inner_diffQuot_testFunction (g : Lp ℝ 2 (volume : Measure Vec3))
    (φ : 𝓓((⊤ : Opens Vec3), ℝ)) (v : Vec3) {t : ℝ} (_ht : t ≠ 0) :
    ⟪t⁻¹ • (Measure.translateLp volume 2 (t • v) g - g),
        TestFunction.ambientToLp 2 volume φ⟫_ℝ =
      -⟪g, (-t)⁻¹ • (Measure.translateLp volume 2 ((-t) • v) (TestFunction.ambientToLp 2 volume φ) -
          TestFunction.ambientToLp 2 volume φ)⟫_ℝ := by
  let φ_lp := TestFunction.ambientToLp 2 volume φ
  have hI0 : ⟪Measure.translateLp volume 2 (t • v) g, φ_lp⟫_ℝ =
      ∫ x, g (x + t • v) * φ x := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Measure.coeFn_translateLp (t • v) g,
      TestFunction.coeFn_ambientToLp (p := 2) φ] with x h1 h2
    rw [h1, Function.comp_apply, h2, RCLike.inner_apply, conj_trivial, mul_comm]
  have hI2 : ⟪g, φ_lp⟫_ℝ = ∫ y, g y * φ y := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [TestFunction.coeFn_ambientToLp (p := 2) φ] with y h2
    rw [h2, RCLike.inner_apply, conj_trivial, mul_comm]
  have hI1 : ⟪g, Measure.translateLp volume 2 ((-t) • v) φ_lp⟫_ℝ =
      ∫ y, g y * φ (y + (-t) • v) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Measure.coeFn_translateLp ((-t) • v) φ_lp,
      (measurePreserving_add_right volume ((-t) • v)).quasiMeasurePreserving.ae_eq_comp
        (TestFunction.coeFn_ambientToLp (p := 2) φ)] with y h1 h2
    dsimp only [Function.comp_apply, φ_lp] at h2
    rw [h1, Function.comp_apply, h2, RCLike.inner_apply, conj_trivial, mul_comm]
  have hcov : ∫ x, g (x + t • v) * φ x = ∫ y, g y * φ (y + (-t) • v) := by
    have hsub := integral_add_right_eq_self (μ := volume)
      (fun y : Vec3 ↦ g y * φ (y + (-t) • v)) (t • v)
    refine (integral_congr_ae (Eventually.of_forall fun x ↦ ?_)).trans hsub
    simp [add_assoc, neg_smul]
  have hL : ⟪t⁻¹ • (Measure.translateLp volume 2 (t • v) g - g), φ_lp⟫_ℝ =
      t⁻¹ * ((∫ y, g y * φ (y + (-t) • v)) - ∫ y, g y * φ y) := by
    rw [inner_smul_left, inner_sub_left, RCLike.conj_to_real, hI0, hI2, hcov]
  have hR : -⟪g, (-t)⁻¹ • (Measure.translateLp volume 2 ((-t) • v) φ_lp - φ_lp)⟫_ℝ =
      t⁻¹ * ((∫ y, g y * φ (y + (-t) • v)) - ∫ y, g y * φ y) := by
    rw [inner_smul_right, inner_sub_right, hI1, hI2]
    ring
  rw [hL, hR]

private lemma tendsto_diffQuot_ambientToLp (φ : 𝓓((⊤ : Opens Vec3), ℝ)) (v : Vec3) :
    Tendsto (fun s : ℝ ↦
        s⁻¹ • (Measure.translateLp volume 2 (s • v) (TestFunction.ambientToLp 2 volume φ) -
          TestFunction.ambientToLp 2 volume φ))
      (𝓝[≠] 0)
      (𝓝 (TestFunction.ambientToLp 2 volume
        (TestFunction.lineDerivCLM ℝ v φ : 𝓓((⊤ : Opens Vec3), ℝ)))) := by
  let dφ : 𝓓((⊤ : Opens Vec3), ℝ) := TestFunction.lineDerivCLM ℝ v φ
  let φ_lp := TestFunction.ambientToLp 2 (volume : Measure Vec3) φ
  let dφ_lp := TestFunction.ambientToLp 2 (volume : Measure Vec3) dφ
  rw [tendsto_iff_norm_sub_tendsto_zero]
  obtain ⟨R₁, hR₁⟩ := (φ.hasCompactSupport.isCompact).isBounded.subset_closedBall (0 : Vec3)
  obtain ⟨R₂, hR₂⟩ := (dφ.hasCompactSupport.isCompact).isBounded.subset_closedBall (0 : Vec3)
  let R : ℝ := max (max R₁ R₂) 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hφ_sub : tsupport (φ : Vec3 → ℝ) ⊆ closedBall (0 : Vec3) R :=
    hR₁.trans (closedBall_subset_closedBall ((le_max_left _ _).trans (le_max_left _ _)))
  have hdφ_sub : tsupport (dφ : Vec3 → ℝ) ⊆ closedBall (0 : Vec3) R :=
    hR₂.trans (closedBall_subset_closedBall ((le_max_right _ _).trans (le_max_left _ _)))
  let K : Set Vec3 := closedBall (0 : Vec3) (R + ‖v‖ + 1)
  have hK_meas : MeasurableSet K := isClosed_closedBall.measurableSet
  have hK_fin : volume K ≠ ⊤ := measure_closedBall_lt_top.ne
  have hcont_fd : Continuous fun x : Vec3 ↦ ‖fderiv ℝ (φ : Vec3 → ℝ) x‖ :=
    (φ.contDiff.continuous_fderiv (by simp)).norm
  obtain ⟨C₁, hC₁⟩ := isCompact_closedBall (0 : Vec3) (R + ‖v‖ + 1) |>.exists_bound_of_continuousOn
    hcont_fd.continuousOn
  have hC₁_all : ∀ y : Vec3, ‖fderiv ℝ (φ : Vec3 → ℝ) y‖ ≤ max C₁ 0 := fun y ↦ by
    by_cases hy : y ∈ K
    · exact le_trans (by simpa using hC₁ y hy) (le_max_left C₁ 0)
    · have hyR : y ∉ tsupport (φ : Vec3 → ℝ) := fun hmem ↦ hy <| hφ_sub hmem |> fun hdist ↦ by
        rw [mem_closedBall] at hdist ⊢; linarith [norm_nonneg v]
      have hzero : fderiv ℝ (φ : Vec3 → ℝ) y = 0 := by
        have hev : (φ : Vec3 → ℝ) =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp hyR
        exact hev.fderiv_eq.trans (by simp)
      simp [hzero]
  let M₁ : ℝ := max C₁ 0
  let M₂ : ℝ := ‖(dφ : Vec3 →ᵇ ℝ)‖
  let bound : Vec3 → ℝ := K.indicator (fun _ ↦ (M₁ * ‖v‖ + M₂) ^ 2)
  have hbound_int : Integrable bound volume :=
    integrableOn_const hK_fin |>.integrable_indicator hK_meas
  let q : ℝ → Vec3 → ℝ := fun s x ↦
    s⁻¹ * (φ (x + s • v) - φ x) - lineDeriv ℝ (φ : Vec3 → ℝ) x v
  have hnorm_sq : ∀ s : ℝ, s ≠ 0 →
      ‖s⁻¹ • (Measure.translateLp volume 2 (s • v) φ_lp - φ_lp) - dφ_lp‖ ^ 2 =
        ∫ x, ‖q s x‖ ^ 2 ∂volume := by
    intro s _
    rw [← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq]
    refine integral_congr_ae ?_
    have htr := Measure.coeFn_translateLp (mu := (volume : Measure Vec3)) (s • v) φ_lp
    have hae_tr : (Measure.translateLp volume 2 (s • v) φ_lp : Vec3 → ℝ) =ᵐ[volume]
        fun x ↦ φ (x + s • v) := by
      filter_upwards [htr,
        (measurePreserving_add_right volume (s • v)).quasiMeasurePreserving.ae_eq_comp
          (TestFunction.coeFn_ambientToLp (p := 2) φ)] with x h1 h2
      rw [h1, Function.comp_apply]
      dsimp only [φ_lp]
      exact h2
    filter_upwards [Lp.coeFn_sub (s⁻¹ • (Measure.translateLp volume 2 (s • v) φ_lp - φ_lp)) dφ_lp,
      Lp.coeFn_smul s⁻¹ (Measure.translateLp volume 2 (s • v) φ_lp - φ_lp),
      Lp.coeFn_sub (Measure.translateLp volume 2 (s • v) φ_lp) φ_lp,
      hae_tr, TestFunction.coeFn_ambientToLp (p := 2) φ,
      TestFunction.coeFn_ambientToLp (p := 2) dφ]
      with x h1 h2 h3 h4 h5 h6
    have hdφ : dφ x = lineDeriv ℝ (φ : Vec3 → ℝ) x v :=
      congrFun (TestFunction.coe_lineDerivCLM (Ω := (⊤ : Opens Vec3)) φ v) x
    rw [h1, Pi.sub_apply, h2, Pi.smul_apply, h3, Pi.sub_apply, h4, h5, h6, hdφ, smul_eq_mul]
  have h_tend_sq : Tendsto (fun s : ℝ ↦ ∫ x, ‖q s x‖ ^ 2 ∂volume) (𝓝[≠] 0) (𝓝 0) := by
    have h_zero : (0 : ℝ) = ∫ _ : Vec3, (0 : ℝ) ∂volume := by simp
    conv_rhs => rw [h_zero]
    have hq_cont : ∀ s : ℝ, Continuous fun x ↦ ‖q s x‖ ^ 2 := fun s ↦ by
      have hq_c : Continuous (q s) := by
        have h1 : Continuous fun x ↦ s⁻¹ * (φ (x + s • v) - φ x) - dφ x :=
          (continuous_const.mul ((φ.continuous.comp (continuous_id.add continuous_const)).sub
            φ.continuous)).sub dφ.continuous
        exact h1.congr fun x ↦ by
          dsimp only [q]
          rw [congrFun (TestFunction.coe_lineDerivCLM (Ω := (⊤ : Opens Vec3)) φ v) x]
      exact hq_c.norm.pow 2
    refine tendsto_integral_filter_of_dominated_convergence bound
      (Eventually.of_forall fun s ↦ (hq_cont s).aestronglyMeasurable)
      ?_ hbound_int ?_
    · have hev : Ioo (-1 : ℝ) 1 ∩ {(0 : ℝ)}ᶜ ∈ 𝓝[≠] (0 : ℝ) :=
        inter_mem (nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0)
          (by norm_num : (0 : ℝ) < 1))) self_mem_nhdsWithin
      refine Eventually.mono hev fun s hs ↦ Eventually.of_forall fun x ↦ ?_
      have hs_abs : |s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1.1], by linarith [hs.1.2]⟩
      have hs_ne : s ≠ 0 := hs.2
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      by_cases hxK : x ∈ K
      · dsimp only [bound]
        rw [indicator_of_mem hxK]
        have hmv := convex_univ.norm_image_sub_le_of_norm_fderiv_le
          (fun y _ ↦ φ.contDiff.differentiable (by simp) y)
          (fun y _ ↦ hC₁_all y) (mem_univ x) (mem_univ (x + s • v))
        have hdiff : ‖φ (x + s • v) - φ x‖ ≤ M₁ * (|s| * ‖v‖) := by
          simpa [norm_smul, Real.norm_eq_abs] using hmv
        have hq1 : ‖s⁻¹ * (φ (x + s • v) - φ x)‖ ≤ M₁ * ‖v‖ := by
          rw [norm_mul, norm_inv, Real.norm_eq_abs]
          calc |s|⁻¹ * ‖φ (x + s • v) - φ x‖
              ≤ |s|⁻¹ * (M₁ * (|s| * ‖v‖)) :=
                mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr (abs_nonneg s))
            _ = (|s|⁻¹ * |s|) * (M₁ * ‖v‖) := by ring
            _ = M₁ * ‖v‖ := by rw [inv_mul_cancel₀ (abs_ne_zero.mpr hs_ne), one_mul]
        have hdφ_apply : lineDeriv ℝ (φ : Vec3 → ℝ) x v = dφ x :=
          (congrFun (TestFunction.coe_lineDerivCLM (Ω := (⊤ : Opens Vec3)) φ v) x).symm
        have hq2 : ‖lineDeriv ℝ (φ : Vec3 → ℝ) x v‖ ≤ M₂ := by
          rw [hdφ_apply]
          exact BoundedContinuousFunction.norm_coe_le_norm (dφ : Vec3 →ᵇ ℝ) x
        have hq_le : ‖q s x‖ ≤ M₁ * ‖v‖ + M₂ :=
          (norm_sub_le _ _).trans (add_le_add hq1 hq2)
        exact pow_le_pow_left₀ (norm_nonneg _) hq_le 2
      · dsimp only [bound]
        rw [indicator_of_notMem hxK]
        have hx_norm : R + ‖v‖ + 1 < ‖x‖ := by
          simpa [K, mem_closedBall, dist_zero_right] using hxK
        have h1 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦ by
          have := hφ_sub hmem; simp only [mem_closedBall, dist_zero_right] at this
          linarith [norm_nonneg v]
        have h2 : φ (x + s • v) = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦ by
          have hball := hφ_sub hmem; simp only [mem_closedBall, dist_zero_right] at hball
          have htri : ‖x‖ ≤ ‖x + s • v‖ + ‖s • v‖ := by
            simpa [sub_eq_add_neg] using norm_sub_le (x + s • v) (s • v)
          have hsv : ‖s • v‖ ≤ ‖v‖ := by
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_of_le_one_left (norm_nonneg v) hs_abs
          linarith
        have h3 : lineDeriv ℝ (φ : Vec3 → ℝ) x v = 0 := by
          rw [(congrFun (TestFunction.coe_lineDerivCLM (Ω := (⊤ : Opens Vec3)) φ v) x).symm]
          exact image_eq_zero_of_notMem_tsupport fun hmem ↦ by
            have := hdφ_sub hmem; simp only [mem_closedBall, dist_zero_right] at this
            linarith [norm_nonneg v]
        simp [q, h1, h2, h3]
    · refine Eventually.of_forall fun x ↦ ?_
      have hfd_eq : lineDeriv ℝ (φ : Vec3 → ℝ) x v = fderiv ℝ (φ : Vec3 → ℝ) x v :=
        (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv
      have hderiv : HasDerivAt (fun s : ℝ ↦ φ (x + s • v)) (lineDeriv ℝ (φ : Vec3 → ℝ) x v) 0 := by
        rw [hfd_eq]
        have hlin : HasDerivAt (fun s : ℝ ↦ x + s • v) v 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
        have hf0 : HasFDerivAt (φ : Vec3 → ℝ) (fderiv ℝ (φ : Vec3 → ℝ) x) (x + (0 : ℝ) • v) := by
          simpa using (φ.contDiff.differentiable (by simp) x).hasFDerivAt
        simpa [Function.comp_def] using hf0.comp_hasDerivAt (0 : ℝ) hlin
      have hslope : Tendsto (fun s : ℝ ↦ s⁻¹ * (φ (x + s • v) - φ x)) (𝓝[≠] 0)
          (𝓝 (lineDeriv ℝ (φ : Vec3 → ℝ) x v)) := by
        simpa [slope, vsub_eq_sub, smul_eq_mul] using hderiv.tendsto_slope_zero
      have hsub : Tendsto (fun s : ℝ ↦ q s x) (𝓝[≠] 0) (𝓝 0) := by
        simpa [q, sub_self] using hslope.sub_const (lineDeriv ℝ (φ : Vec3 → ℝ) x v)
      simpa using (hsub.norm.pow 2)
  have hev_sq : (fun s : ℝ ↦ ‖s⁻¹ • (Measure.translateLp volume 2 (s • v) φ_lp - φ_lp) - dφ_lp‖ ^ 2)
      =ᶠ[𝓝[≠] 0] fun s : ℝ ↦ ∫ x, ‖q s x‖ ^ 2 ∂volume := by
    refine Eventually.mono self_mem_nhdsWithin fun s hs ↦ hnorm_sq s hs
  have hnorm_sq_tend : Tendsto
      (fun s : ℝ ↦ ‖s⁻¹ • (Measure.translateLp volume 2 (s • v) φ_lp - φ_lp) - dφ_lp‖ ^ 2)
      (𝓝[≠] 0) (𝓝 0) :=
    h_tend_sq.congr' hev_sq.symm
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hnorm_sq_tend
  simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hsqrt

private theorem denseRange_ambientToLp_vec3 :
    DenseRange (TestFunction.ambientToLp 2 (volume : Measure Vec3) :
      𝓓((⊤ : Opens Vec3), ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure Vec3)) := by
  intro f
  refine (Metric.mem_closure_iff).2 fun ε hε ↦ ?_
  have hε4 : (ENNReal.ofReal (ε / 4)) ≠ 0 := (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  obtain ⟨g, hgc, hfg, hg_cont, _⟩ :=
    (Lp.memLp f).exists_hasCompactSupport_eLpNorm_sub_le (by norm_num) hε4
  let K : Set Vec3 := tsupport g
  have hK : IsCompact K := hgc
  let M : ℝ := ((volume (cthickening (1 : ℝ) K)) ^ (1 / 2 : ℝ)).toReal
  have hvol_ne_top : volume (cthickening (1 : ℝ) K) ≠ ⊤ := hK.cthickening.measure_ne_top
  let η : ℝ := (ε / 4) / (M + 1)
  have hη_pos : 0 < η := div_pos (by linarith)
    (by linarith [ENNReal.toReal_nonneg (a := volume (cthickening (1 : ℝ) K) ^ (1 / 2 : ℝ))])
  obtain ⟨φ, hφK, hφdist⟩ := hg_cont.exists_testFunction_dist_le (Ω := (⊤ : Opens Vec3)) hK
    Subset.rfl one_pos (subset_univ _) hη_pos
  refine ⟨TestFunction.ambientToLp 2 (volume : Measure Vec3) φ, mem_range_self φ, ?_⟩
  have hφ_eLp : eLpNorm (g - ⇑φ) 2 (volume : Measure Vec3) ≤ ENNReal.ofReal (ε / 4) := by
    have hbd := eLpNorm_sub_le_of_dist_bdd (volume : Measure Vec3)
      (by norm_num : (2 : ℝ≥0∞) ≠ (∞ : ℝ≥0∞))
      isClosed_cthickening.measurableSet.nullMeasurableSet
      hη_pos.le (hg_cont.sub φ.continuous).aestronglyMeasurable
      (fun z ↦ by rw [dist_comm]; exact hφdist z)
      (fun z hz ↦ self_subset_cthickening K (subset_tsupport g hz))
      (fun z hz ↦ hφK (subset_tsupport φ hz))
    refine hbd.trans ?_
    have hM_eq : (volume (cthickening (1 : ℝ) K)) ^ (1 / (2 : ℝ≥0∞).toReal) =
        ENNReal.ofReal M := by
      simp only [ENNReal.toReal_ofNat, M]
      exact (ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_nonneg (by positivity) hvol_ne_top)).symm
    rw [hM_eq, ← ENNReal.ofReal_mul hη_pos.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hM_nn : 0 ≤ M := ENNReal.toReal_nonneg
    have hmul : η * M ≤ η * (M + 1) := mul_le_mul_of_nonneg_left (by linarith) hη_pos.le
    refine hmul.trans ?_
    simp [η, div_mul_cancel₀ _ (by linarith : M + 1 ≠ 0)]
  have htot : eLpNorm (⇑f - ⇑φ) 2 (volume : Measure Vec3) ≤ ENNReal.ofReal (ε / 2) := by
    have htri : ⇑f - ⇑φ = (⇑f - g) + (g - ⇑φ) := by ext z; simp
    rw [htri]
    refine (eLpNorm_add_le (by norm_num)).trans ?_
    refine (add_le_add hfg hφ_eLp).trans ?_
    rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hdist : dist f (TestFunction.ambientToLp 2 (volume : Measure Vec3) φ) ≤ ε / 2 := by
    rw [Lp.dist_edist, Lp.edist_def]
    have hcongr : eLpNorm (⇑f - ⇑(TestFunction.ambientToLp 2 (volume : Measure Vec3) φ))
        2 (volume : Measure Vec3) =
        eLpNorm (⇑f - ⇑φ) 2 (volume : Measure Vec3) := by
      refine eLpNorm_congr_ae ?_
      filter_upwards [TestFunction.coeFn_ambientToLp (p := 2)
        (ν := (volume : Measure Vec3)) φ] with z hz
      simp [hz]
    rw [hcongr]
    exact ENNReal.toReal_le_of_le_ofReal (half_pos hε).le htot
  linarith

/-- Weak directional derivatives commute with the real Calderón–Zygmund Hessian multiplier
`hessianRealCLM i j` on $W^{1,2}(\mathbb{R}^3)$. -/
theorem hasWeakLineDerivOn_hessianRealCLM (i j : Fin 3) (v : Vec3)
    (u : TauCeti.W1p (volume : Measure Vec3) ⊤ 2) (f' : Lp ℝ 2 (volume : Measure Vec3))
    (hd : TauCeti.HasWeakLineDerivOn (volume : Measure Vec3) ⊤
      (TauCeti.castLpₗᵢ (𝕜 := ℝ)
        (by simp : (volume : Measure Vec3).restrict ((⊤ : Opens Vec3) : Set Vec3) = volume)
        (TauCeti.W1p.value u) : Vec3 → ℝ)
      (f' : Vec3 → ℝ) v) :
    TauCeti.HasWeakLineDerivOn (volume : Measure Vec3) ⊤
      (hessianRealCLM i j (TauCeti.castLpₗᵢ (𝕜 := ℝ) (by simp) (TauCeti.W1p.value u)) : Vec3 → ℝ)
      (hessianRealCLM i j f' : Vec3 → ℝ) v := by
  let castIso := TauCeti.castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2)
    (by simp : (volume : Measure Vec3).restrict ((⊤ : Opens Vec3) : Set Vec3) = volume)
  let f : Lp ℝ 2 (volume : Measure Vec3) := castIso (TauCeti.W1p.value u)
  let q : ℝ → Lp ℝ 2 (volume : Measure Vec3) → Lp ℝ 2 (volume : Measure Vec3) :=
    fun t g ↦ t⁻¹ • (Measure.translateLp volume 2 (t • v) g - g)
  have hq_bd : ∀ t : ℝ, t ≠ 0 → ‖q t f‖ ≤ ‖v‖ * ‖TauCeti.W1p.gradient u‖ := by
    intro t _
    have hbd := TauCeti.W1p.norm_value_differenceQuotient_le (p := 2)
      (mu := (volume : Measure Vec3)) (by norm_num) v t u
    have heq_norm : ‖q t f‖ =
        ‖TauCeti.W1p.value (TauCeti.W1p.differenceQuotient le_rfl v t
          (Set.mapsTo_univ (· + t • v) _) u)‖ := by
      have hcast := castIso.norm_map (TauCeti.W1p.value
        (TauCeti.W1p.differenceQuotient le_rfl v t (Set.mapsTo_univ (· + t • v) _) u))
      rw [← hcast]
      congr 1
      apply Lp.ext
      filter_upwards [Lp.coeFn_smul t⁻¹ (Measure.translateLp volume 2 (t • v) f - f),
        Lp.coeFn_sub (Measure.translateLp volume 2 (t • v) f) f,
        Measure.coeFn_translateLp (t • v) f,
        (by
          have hae := TauCeti.W1p.value_differenceQuotient_ae (mu := (volume : Measure Vec3))
            (Omega := (⊤ : Opens Vec3)) (V := (⊤ : Opens Vec3)) le_rfl v t
            (Set.mapsTo_univ (· + t • v) _) u
          simpa only [Opens.coe_top, Measure.restrict_univ] using hae :
            (TauCeti.W1p.value (TauCeti.W1p.differenceQuotient le_rfl v t
              (Set.mapsTo_univ (· + t • v) _) u) : Vec3 → ℝ)
              =ᵐ[volume] fun x ↦ t⁻¹ * (TauCeti.W1p.value u (x + t • v) -
                TauCeti.W1p.value u x))]
        with x h1 h2 h3 h4
      rw [h1, Pi.smul_apply, h2, Pi.sub_apply, h3, Function.comp_apply,
        TauCeti.coeFn_castLpₗᵢ, TauCeti.coeFn_castLpₗᵢ, TauCeti.coeFn_castLpₗᵢ, h4, smul_eq_mul]
    rw [heq_norm]
    exact hbd
  have hq_test : ∀ ψ : 𝓓((⊤ : Opens Vec3), ℝ),
      Tendsto (fun t : ℝ ↦ ⟪q t f, TestFunction.ambientToLp 2 volume ψ⟫_ℝ)
        (𝓝[≠] 0) (𝓝 ⟪f', TestFunction.ambientToLp 2 volume ψ⟫_ℝ) := by
    intro ψ
    let dψ : 𝓓((⊤ : Opens Vec3), ℝ) := TestFunction.lineDerivCLM ℝ v ψ
    have heq_inner : (fun t : ℝ ↦ ⟪q t f, TestFunction.ambientToLp 2 volume ψ⟫_ℝ) =ᶠ[𝓝[≠] 0]
        fun t : ℝ ↦ -⟪f, q (-t) (TestFunction.ambientToLp 2 volume ψ)⟫_ℝ :=
      Eventually.mono self_mem_nhdsWithin fun t ht ↦ inner_diffQuot_testFunction f ψ v ht
    have hneg : Tendsto (fun t : ℝ ↦ -t) (𝓝[≠] 0) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds |>.trans (by simp))
        (Eventually.mono self_mem_nhdsWithin fun t ht ↦ neg_ne_zero.mpr ht)
    have hψ_tend := (tendsto_diffQuot_ambientToLp ψ v).comp hneg
    have hlim : Tendsto (fun t : ℝ ↦ -⟪f, q (-t) (TestFunction.ambientToLp 2 volume ψ)⟫_ℝ)
        (𝓝[≠] 0) (𝓝 (-⟪f, TestFunction.ambientToLp 2 volume dψ⟫_ℝ)) :=
      ((continuous_const.inner continuous_id).tendsto _).comp hψ_tend |>.neg
    have hibp : -⟪f, TestFunction.ambientToLp 2 volume dψ⟫_ℝ =
        ⟪f', TestFunction.ambientToLp 2 volume ψ⟫_ℝ := by
      have hhd := hd.integral_lineDeriv_smul_eq_neg_integral_smul ψ
      have hL : ⟪f, TestFunction.ambientToLp 2 volume dψ⟫_ℝ =
          ∫ x, lineDeriv ℝ (ψ : Vec3 → ℝ) x v * f x ∂volume := by
        rw [TestFunction.inner_ambientToLp]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only
        have hdψ := congrFun (TestFunction.coe_lineDerivCLM (Ω := (⊤ : Opens Vec3)) ψ v) x
        dsimp only [dψ] at *
        rw [hdψ, real_inner_comm, RCLike.inner_apply, conj_trivial, mul_comm]
      have hR : ⟪f', TestFunction.ambientToLp 2 volume ψ⟫_ℝ =
          ∫ x, (ψ : Vec3 → ℝ) x * f' x ∂volume := by
        rw [TestFunction.inner_ambientToLp]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [RCLike.inner_apply, conj_trivial, mul_comm]
      rw [hL, hR]
      simp only [smul_eq_mul] at hhd
      linarith
    rw [hibp] at hlim
    exact hlim.congr' heq_inner.symm
  have hq_all : ∀ g : Lp ℝ 2 (volume : Measure Vec3),
      Tendsto (fun t : ℝ ↦ ⟪q t f, g⟫_ℝ) (𝓝[≠] 0) (𝓝 ⟪f', g⟫_ℝ) := by
    intro g
    rw [Metric.tendsto_nhds]
    intro ε hε
    let M : ℝ := ‖v‖ * ‖TauCeti.W1p.gradient u‖ + ‖f'‖ + 1
    have hM_pos : 0 < M := by positivity
    obtain ⟨ψ, hψ_dist⟩ :=
      denseRange_ambientToLp_vec3.exists_dist_lt g (div_pos (half_pos hε) hM_pos)
    have hψ_tend := Metric.tendsto_nhds.mp (hq_test ψ) (ε / 2) (half_pos hε)
    refine Eventually.mono (inter_mem hψ_tend self_mem_nhdsWithin) fun t ⟨ht1, ht2⟩ ↦ ?_
    have hbd := hq_bd t ht2
    have ht1' : dist ⟪q t f, TestFunction.ambientToLp 2 volume ψ⟫_ℝ
        ⟪f', TestFunction.ambientToLp 2 volume ψ⟫_ℝ < ε / 2 := ht1
    rw [Real.dist_eq] at ht1' ⊢
    have hsplit : ⟪q t f, g⟫_ℝ - ⟪f', g⟫_ℝ =
        ⟪q t f - f', g - TestFunction.ambientToLp 2 volume ψ⟫_ℝ +
          (⟪q t f, TestFunction.ambientToLp 2 volume ψ⟫_ℝ -
            ⟪f', TestFunction.ambientToLp 2 volume ψ⟫_ℝ) := by
      simp only [inner_sub_left, inner_sub_right]
      ring
    rw [hsplit]
    have h1 : |⟪q t f - f', g - TestFunction.ambientToLp 2 volume ψ⟫_ℝ| ≤
        (‖q t f‖ + ‖f'‖) * ‖g - TestFunction.ambientToLp 2 volume ψ‖ := by
      calc |⟪q t f - f', g - TestFunction.ambientToLp 2 volume ψ⟫_ℝ|
          ≤ ‖q t f - f'‖ * ‖g - TestFunction.ambientToLp 2 volume ψ‖ := abs_real_inner_le_norm _ _
        _ ≤ (‖q t f‖ + ‖f'‖) * ‖g - TestFunction.ambientToLp 2 volume ψ‖ :=
          mul_le_mul_of_nonneg_right (norm_sub_le _ _) (norm_nonneg _)
    have h2 : (‖q t f‖ + ‖f'‖) * ‖g - TestFunction.ambientToLp 2 volume ψ‖ < ε / 2 := by
      have hle_M : ‖q t f‖ + ‖f'‖ ≤ M := by linarith
      have hdist_lt : ‖g - TestFunction.ambientToLp 2 volume ψ‖ < (ε / 2) / M := by
        simpa [dist_eq_norm] using hψ_dist
      calc (‖q t f‖ + ‖f'‖) * ‖g - TestFunction.ambientToLp 2 volume ψ‖
          ≤ M * ‖g - TestFunction.ambientToLp 2 volume ψ‖ :=
            mul_le_mul_of_nonneg_right hle_M (norm_nonneg _)
        _ < M * ((ε / 2) / M) := mul_lt_mul_of_pos_left hdist_lt hM_pos
        _ = ε / 2 := mul_div_cancel₀ _ hM_pos.ne'
    calc |⟪q t f - f', g - TestFunction.ambientToLp 2 volume ψ⟫_ℝ +
            (⟪q t f, TestFunction.ambientToLp 2 volume ψ⟫_ℝ -
              ⟪f', TestFunction.ambientToLp 2 volume ψ⟫_ℝ)|
        ≤ |⟪q t f - f', g - TestFunction.ambientToLp 2 volume ψ⟫_ℝ| +
            |⟪q t f, TestFunction.ambientToLp 2 volume ψ⟫_ℝ -
              ⟪f', TestFunction.ambientToLp 2 volume ψ⟫_ℝ| := abs_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add (h1.trans_lt h2) ht1'
      _ = ε := add_halves ε
  refine (TauCeti.hasWeakLineDerivOn_iff_testFunction).2 ⟨inferInstance,
    ((Lp.memLp (hessianRealCLM i j f)).locallyIntegrable (by norm_num)).locallyIntegrableOn _,
    ((Lp.memLp (hessianRealCLM i j f')).locallyIntegrable (by norm_num)).locallyIntegrableOn _,
    fun φ ↦ ?_⟩
  let dφ : 𝓓((⊤ : Opens Vec3), ℝ) := TestFunction.lineDerivCLM ℝ v φ
  let Tf := hessianRealCLM i j f
  let Tf' := hessianRealCLM i j f'
  have h1 := hq_all (hessianRealCLM i j (TestFunction.ambientToLp 2 volume φ))
  have h1' : Tendsto (fun t : ℝ ↦ ⟪q t Tf, TestFunction.ambientToLp 2 volume φ⟫_ℝ)
      (𝓝[≠] 0) (𝓝 ⟪Tf', TestFunction.ambientToLp 2 volume φ⟫_ℝ) := by
    have heq_fn : (fun t : ℝ ↦
          ⟪q t f, hessianRealCLM i j (TestFunction.ambientToLp 2 volume φ)⟫_ℝ) =
        fun t : ℝ ↦ ⟪q t Tf, TestFunction.ambientToLp 2 volume φ⟫_ℝ := by
      ext t
      rw [← inner_hessianRealCLM i j (q t f) (TestFunction.ambientToLp 2 volume φ)]
      congr 1
      simp only [q, map_smul, map_sub, hessianRealCLM_translateLp, Tf]
    rw [heq_fn, ← inner_hessianRealCLM i j f' (TestFunction.ambientToLp 2 volume φ)] at h1
    exact h1
  have h2 : Tendsto (fun t : ℝ ↦ ⟪q t Tf, TestFunction.ambientToLp 2 volume φ⟫_ℝ)
      (𝓝[≠] 0) (𝓝 (-⟪Tf, TestFunction.ambientToLp 2 volume dφ⟫_ℝ)) := by
    have heq_inner : (fun t : ℝ ↦ ⟪q t Tf, TestFunction.ambientToLp 2 volume φ⟫_ℝ) =ᶠ[𝓝[≠] 0]
        fun t : ℝ ↦ -⟪Tf, q (-t) (TestFunction.ambientToLp 2 volume φ)⟫_ℝ :=
      Eventually.mono self_mem_nhdsWithin fun t ht ↦ inner_diffQuot_testFunction Tf φ v ht
    have hneg : Tendsto (fun t : ℝ ↦ -t) (𝓝[≠] 0) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds |>.trans (by simp))
        (Eventually.mono self_mem_nhdsWithin fun t ht ↦ neg_ne_zero.mpr ht)
    have hlim : Tendsto (fun t : ℝ ↦ -⟪Tf, q (-t) (TestFunction.ambientToLp 2 volume φ)⟫_ℝ)
        (𝓝[≠] 0) (𝓝 (-⟪Tf, TestFunction.ambientToLp 2 volume dφ⟫_ℝ)) :=
      ((continuous_const.inner continuous_id).tendsto _).comp
        ((tendsto_diffQuot_ambientToLp φ v).comp hneg) |>.neg
    exact hlim.congr' heq_inner.symm
  have heq_lim := tendsto_nhds_unique h2 h1'
  have hL : ⟪Tf, TestFunction.ambientToLp 2 volume dφ⟫_ℝ =
      ∫ x, lineDeriv ℝ (φ : Vec3 → ℝ) x v • (Tf : Vec3 → ℝ) x ∂volume := by
    rw [TestFunction.inner_ambientToLp]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    have hdφ := congrFun (TestFunction.coe_lineDerivCLM (Ω := (⊤ : Opens Vec3)) φ v) x
    dsimp only [dφ] at *
    rw [hdφ, smul_eq_mul, real_inner_comm, RCLike.inner_apply, conj_trivial, mul_comm]
  have hR : ⟪Tf', TestFunction.ambientToLp 2 volume φ⟫_ℝ =
      ∫ x, (φ : Vec3 → ℝ) x • (Tf' : Vec3 → ℝ) x ∂volume := by
    rw [TestFunction.inner_ambientToLp]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp [smul_eq_mul]
  rw [← hL, ← hR]
  exact neg_eq_iff_eq_neg.mp heq_lim

/-! ### Coordinate derivatives, Fatou bound, and $W^{2,2} \hookrightarrow L^\infty$ -/

/-- Directional derivative along the $m$-th standard coordinate vector `single m 1`. -/
def derivCoord {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (m : Fin 3) (f : Vec3 → F) (x : Vec3) : F :=
  lineDeriv ℝ f x (single m 1)

@[simp]
theorem derivCoord_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (m : Fin 3) (f : Vec3 → F) (x : Vec3) :
    derivCoord m f x = lineDeriv ℝ f x (single m 1) := rfl

/-- Fatou's lemma for coordinate partial derivatives: uniform $L^p$ difference-quotient bounds on
a $C^1$ function yield the same $L^p$ bound on `derivCoord m f` ($1 \le p < \infty$). -/
theorem eLpNorm_derivCoord_le_of_diffQuot {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (m : Fin 3) {f : Vec3 → F} (hf : ContDiff ℝ 1 f) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) {C : ℝ≥0∞}
    (hbd : ∀ n : ℕ, eLpNorm (fun x : Vec3 ↦
        ((n : ℝ) + 1) • (f (x + ((n : ℝ) + 1)⁻¹ • single m 1) - f x)) p volume ≤ C) :
    eLpNorm (derivCoord m f) p volume ≤ C := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hcont_d : Continuous (derivCoord m f) := by
    have hfd : Continuous fun x : Vec3 ↦ fderiv ℝ f x (single m 1) :=
      (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
    refine hfd.congr fun x ↦ ?_
    exact ((hf.differentiable one_ne_zero x).lineDeriv_eq_fderiv).symm
  let q : ℕ → Vec3 → F := fun n x ↦
    ((n : ℝ) + 1) • (f (x + ((n : ℝ) + 1)⁻¹ • single m 1) - f x)
  have hq_cont : ∀ n : ℕ, Continuous (q n) := fun n ↦ by
    dsimp only [q]
    refine Continuous.const_smul ?_ _
    exact (hf.continuous.comp (continuous_id.add continuous_const)).sub hf.continuous
  have hfatou : ∫⁻ x : Vec3, ‖derivCoord m f x‖ₑ ^ p.toReal ∂volume ≤
      liminf (fun n ↦ ∫⁻ x : Vec3, ‖q n x‖ₑ ^ p.toReal ∂volume) atTop := by
    have hlim_pt : ∀ x : Vec3,
        liminf (fun n ↦ ‖q n x‖ₑ ^ p.toReal) atTop = ‖derivCoord m f x‖ₑ ^ p.toReal := by
      intro x
      have hfd_eq : derivCoord m f x = fderiv ℝ f x (single m 1) :=
        (hf.differentiable one_ne_zero x).lineDeriv_eq_fderiv
      have hd : HasDerivAt (fun t : ℝ ↦ f (x + t • single m 1)) (derivCoord m f x) 0 := by
        rw [hfd_eq]
        have hlin : HasDerivAt (fun t : ℝ ↦ x + t • single m 1) (single m 1) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (single m 1)).const_add x
        have hf0 : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • single m 1) := by
          simpa using (hf.differentiable one_ne_zero x).hasFDerivAt
        simpa [Function.comp_def] using hf0.comp_hasDerivAt (0 : ℝ) hlin
      have hslope := hd.tendsto_slope_zero
      have hseq : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝[≠] (0 : ℝ)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
          (Eventually.of_forall fun n ↦ inv_ne_zero (by positivity))
      have hqt : Tendsto (fun n : ℕ ↦ q n x) atTop (𝓝 (derivCoord m f x)) :=
        (hslope.comp hseq).congr (fun n ↦ by simp [q])
      have hen : Tendsto (fun n : ℕ ↦ ‖q n x‖ₑ ^ p.toReal) atTop
          (𝓝 (‖derivCoord m f x‖ₑ ^ p.toReal)) :=
        (ENNReal.continuous_rpow_const.tendsto _).comp hqt.eNorm
      exact hen.liminf_eq
    calc ∫⁻ x : Vec3, ‖derivCoord m f x‖ₑ ^ p.toReal ∂volume
        = ∫⁻ x : Vec3, liminf (fun n ↦ ‖q n x‖ₑ ^ p.toReal) atTop ∂volume := by
          congr 1; ext x; exact (hlim_pt x).symm
      _ ≤ liminf (fun n ↦ ∫⁻ x : Vec3, ‖q n x‖ₑ ^ p.toReal ∂volume) atTop := by
          refine lintegral_liminf_le' fun n ↦ ?_
          exact (ENNReal.continuous_rpow_const.comp (hq_cont n).eNorm).measurable.aemeasurable
  have hle_pow : ∀ n : ℕ, ∫⁻ x : Vec3, ‖q n x‖ₑ ^ p.toReal ∂volume ≤ C ^ p.toReal := by
    intro n
    have he := eLpNorm_eq_lintegral_rpow_eNorm_toReal (μ := (volume : Measure Vec3))
      hp0 hp_top (hq_cont n).aestronglyMeasurable
    have hbn := hbd n
    rw [he] at hbn
    have hpow := ENNReal.rpow_le_rpow hbn hp_pos.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one] at hpow
    exact hpow
  have hliminf_le :
      liminf (fun n ↦ ∫⁻ x : Vec3, ‖q n x‖ₑ ^ p.toReal ∂volume) atTop ≤ C ^ p.toReal :=
    liminf_le_of_frequently_le' (Eventually.of_forall hle_pow).frequently
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (μ := (volume : Measure Vec3))
    hp0 hp_top hcont_d.aestronglyMeasurable]
  calc (∫⁻ x : Vec3, ‖derivCoord m f x‖ₑ ^ p.toReal ∂volume) ^ (1 / p.toReal)
      ≤ (C ^ p.toReal) ^ (1 / p.toReal) :=
        ENNReal.rpow_le_rpow (hfatou.trans hliminf_le) (by positivity)
    _ = C := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]

/-- Translation increment estimate for a $C^1$ function in a coordinate direction. -/
theorem eLpNorm_translate_sub_le_derivCoord (m : Fin 3) {f : Vec3 → ℝ} (hf : ContDiff ℝ 1 f)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (t : ℝ) :
    eLpNorm (fun x : Vec3 ↦ f (x + t • single m 1) - f x) p volume ≤
      ‖t‖ₑ * eLpNorm (derivCoord m f) p volume := by
  have h1 := hf.eLpNorm_comp_add_sub_le_eLpNorm_fderiv_apply (mu := (volume : Measure Vec3))
    (K := univ) hp (t • single m 1) MeasurableSet.univ (fun _ _ _ _ ↦ mem_univ _)
  rw [Measure.restrict_univ] at h1
  have hfd : (fun x : Vec3 ↦ fderiv ℝ f x (t • single m 1)) = t • derivCoord m f := by
    ext x
    rw [Pi.smul_apply, map_smul, derivCoord_apply,
      (hf.differentiable one_ne_zero x).lineDeriv_eq_fderiv]
  rw [hfd] at h1
  refine h1.trans ?_
  rw [eLpNorm_const_smul t (derivCoord m f) p volume]

/-- Constant from the $W^{2,2}(\mathbb{R}^3) \hookrightarrow L^\infty(\mathbb{R}^3)$ Sobolev
embedding bounding $\|g\|_{L^\infty}$ by $L^2$ norms of coordinate derivatives up to order $2$. -/
theorem exists_sobolev_linfty_const :
    ∃ C : ℝ, 0 < C ∧ ∀ g : Vec3 → ℝ,
      ContDiff ℝ 2 g →
      MemLp g 2 (volume : Measure Vec3) →
      (∀ m : Fin 3, MemLp (derivCoord m g) 2 (volume : Measure Vec3)) →
      (∀ m₁ m₂ : Fin 3, MemLp (derivCoord m₁ (derivCoord m₂ g)) 2 (volume : Measure Vec3)) →
      ∀ x : Vec3, |g x| ≤ C *
        ((eLpNorm g 2 volume).toReal + ∑ m : Fin 3, (eLpNorm (derivCoord m g) 2 volume).toReal +
          ∑ m₁ : Fin 3, ∑ m₂ : Fin 3,
            (eLpNorm (derivCoord m₁ (derivCoord m₂ g)) 2 volume).toReal) := by
  let emb := TauCeti.Wkp.toZeroAtInfty (E := Vec3)
    (by simp : Module.finrank ℝ Vec3 < 2 * 2)
  let e : Fin 3 → Vec3 := fun i ↦ single i (1 : ℝ)
  let insert0 : Fin 3 → Vec3 →L[ℝ] (Vec3 →L[ℝ] Vec3) := fun i ↦
    LinearMap.toContinuousLinearMap
      { toFun := fun w : Vec3 ↦ (innerSL ℝ w).smulRight (e i)
        map_add' := fun w w' ↦ by ext h; simp [add_smul]
        map_smul' := fun c w ↦ by ext h; simp [smul_smul] }
  let ν := (volume : Measure Vec3).restrict ((⊤ : Opens Vec3) : Set Vec3)
  have hν_eq : ν = volume := by simp [ν]
  let C_comp1 : ℝ := Finset.univ.sup' Finset.univ_nonempty
    fun m : Fin 3 ↦ ‖(ContinuousLinearMap.toSpanSingleton ℝ (e m)).compLpL 2 ν‖
  let C_comp2 : ℝ := Finset.univ.sup' Finset.univ_nonempty
    fun j : Fin 3 ↦ ‖(insert0 j).compLpL 2 ν‖
  let C_tot : ℝ := max 1 ((C_comp2 + 1) * (C_comp1 + 1))
  refine ⟨(‖emb‖ + 1) * C_tot, by positivity, fun g hg hg_lp hg1_lp hg2_lp x ↦ ?_⟩
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hb_eq : ∀ i : Fin 3, b i = e i := fun i ↦ by
    ext j; simp [b, e]
  have hg_mem : MemLp g 2 ν := by simpa [hν_eq] using hg_lp
  have hg1_mem : ∀ m, MemLp (derivCoord m g) 2 ν := fun m ↦ by simpa [hν_eq] using hg1_lp m
  have hg2_mem : ∀ m₁ m₂, MemLp (derivCoord m₁ (derivCoord m₂ g)) 2 ν := fun m₁ m₂ ↦ by
    simpa [hν_eq] using hg2_lp m₁ m₂
  let gLp : Lp ℝ 2 ν := hg_mem.toLp g
  let d1Lp : Fin 3 → Lp ℝ 2 ν := fun m ↦ (hg1_mem m).toLp (derivCoord m g)
  let d2Lp : Fin 3 → Fin 3 → Lp ℝ 2 ν := fun m₁ m₂ ↦
    (hg2_mem m₁ m₂).toLp (derivCoord m₁ (derivCoord m₂ g))
  let grad1 : Lp Vec3 2 ν :=
    ∑ m : Fin 3, (ContinuousLinearMap.toSpanSingleton ℝ (e m)).compLp (d1Lp m)
  let G_i : Fin 3 → Lp Vec3 2 ν := fun j ↦
    ∑ m : Fin 3, (ContinuousLinearMap.toSpanSingleton ℝ (e m)).compLp (d2Lp m j)
  let w₁_i : Fin 3 → TauCeti.W1p (volume : Measure Vec3) ⊤ 2 := fun j ↦
    have hw_j : TauCeti.HasWeakFDerivOn volume ⊤ (d1Lp j : Vec3 → ℝ)
        (fun y ↦ innerSL ℝ (G_i j y)) := by
      refine b.toBasis.hasWeakFDerivOn_of_forall (Lp.locallyIntegrableOn (d1Lp j) Fact.out)
        fun m ↦ ?_
      have hd_m : TauCeti.HasWeakLineDerivOn volume ⊤ (derivCoord j g)
          (derivCoord m (derivCoord j g)) (e m) := by
        have hg_j : ContDiff ℝ 1 (derivCoord j g) := by
          have h1 : (derivCoord j g) = fun y ↦ fderiv ℝ g y (e j) := by
            ext y
            exact (hg.differentiable (by simp) y).lineDeriv_eq_fderiv
          rw [h1]
          exact (hg.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiff_const
        refine TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
          (hg_j.continuous.locallyIntegrable.locallyIntegrableOn _)
          (((hg2_lp m j).locallyIntegrable (by norm_num)).locallyIntegrableOn _)
          fun y _ ↦ ?_
        rw [derivCoord_apply, (hg_j.differentiable one_ne_zero y).lineDeriv_eq_fderiv]
        exact (hg_j.differentiable one_ne_zero y).hasFDerivAt.hasLineDerivAt (e m)
      have hae_G : (fun y ↦ innerSL ℝ (G_i j y) (e m)) =ᵐ[ν] derivCoord m (derivCoord j g) := by
        filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
            (fun i ↦ (ContinuousLinearMap.toSpanSingleton ℝ (e i)).compLp (d2Lp i j)),
          ae_all_iff.mpr fun i ↦
            (ContinuousLinearMap.toSpanSingleton ℝ (e i)).coeFn_compLp (d2Lp i j),
          ae_all_iff.mpr fun i ↦ (hg2_mem i j).coeFn_toLp] with y hsum hcomp hcoe
        rw [hsum, innerSL_apply_apply, sum_inner]
        simp only [hcomp, ContinuousLinearMap.toSpanSingleton_apply, inner_smul_left,
          starRingEnd_apply, star_trivial, e]
        have hkr : ∀ i : Fin 3, ⟪single i (1 : ℝ), single m (1 : ℝ)⟫_ℝ =
            if i = m then 1 else 0 := fun i ↦ by
          simpa [hb_eq] using b.inner_eq_ite i m
        have hsum_eq : ∑ i : Fin 3, (d2Lp i j y) * ⟪single i (1 : ℝ), single m (1 : ℝ)⟫_ℝ =
            d2Lp m j y := by
          simp [hkr]
        have hcoe_m : d2Lp m j y = derivCoord m (derivCoord j g) y := hcoe m
        simpa [mul_comm, hcoe_m] using hsum_eq
      simpa only [OrthonormalBasis.coe_toBasis, hb_eq] using
        ((hd_m.congr_ae (hg1_mem j).coeFn_toLp.symm).congr_ae_deriv (by
          filter_upwards [hae_G] with y hy; exact hy.symm))
    TauCeti.W1p.mk (d1Lp j) (G_i j) hw_j
  have hw₁ : TauCeti.HasWeakFDerivOn volume ⊤ (gLp : Vec3 → ℝ) (fun y ↦ innerSL ℝ (grad1 y)) := by
    refine b.toBasis.hasWeakFDerivOn_of_forall (Lp.locallyIntegrableOn gLp Fact.out) fun m ↦ ?_
    have hd_m : TauCeti.HasWeakLineDerivOn volume ⊤ g (derivCoord m g) (e m) := by
      refine TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
        (hg.continuous.locallyIntegrable.locallyIntegrableOn _)
        (((hg1_lp m).locallyIntegrable (by norm_num)).locallyIntegrableOn _)
        fun y _ ↦ ?_
      rw [derivCoord_apply, (hg.differentiable (by simp) y).lineDeriv_eq_fderiv]
      exact (hg.differentiable (by simp) y).hasFDerivAt.hasLineDerivAt (e m)
    have hae_G : (fun y ↦ innerSL ℝ (grad1 y) (e m)) =ᵐ[ν] derivCoord m g := by
      filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
          (fun i ↦ (ContinuousLinearMap.toSpanSingleton ℝ (e i)).compLp (d1Lp i)),
        ae_all_iff.mpr fun i ↦
          (ContinuousLinearMap.toSpanSingleton ℝ (e i)).coeFn_compLp (d1Lp i),
        ae_all_iff.mpr fun i ↦ (hg1_mem i).coeFn_toLp] with y hsum hcomp hcoe
      rw [hsum, innerSL_apply_apply, sum_inner]
      have hkr : ∀ i : Fin 3, ⟪e i, e m⟫_ℝ = if i = m then 1 else 0 := fun i ↦ by
        simpa [hb_eq] using b.inner_eq_ite i m
      have hcoe_m : d1Lp m y = derivCoord m g y := hcoe m
      simp [hcomp, inner_smul_left, hkr, hcoe_m]
    simpa only [OrthonormalBasis.coe_toBasis, hb_eq] using
      ((hd_m.congr_ae hg_mem.coeFn_toLp.symm).congr_ae_deriv (by
        filter_upwards [hae_G] with y hy; exact hy.symm))
  let w₁ : TauCeti.Wkp (volume : Measure Vec3) ⊤ 2 1 := TauCeti.W1p.mk gLp grad1 hw₁
  let D : Lp (Vec3 →L[ℝ] Vec3) 2 ν :=
    ∑ j : Fin 3, (insert0 j).compLp (TauCeti.W1p.gradient (w₁_i j))
  have hD : TauCeti.HasWeakFDerivOn volume ⊤ (TauCeti.Wkp.iteratedGradient 0 w₁) D := by
    have hsum := TauCeti.HasWeakFDerivOn.sum Finset.univ fun j _ ↦
      (TauCeti.W1p.hasWeakFDerivOn (w₁_i j)).clm_comp (ContinuousLinearMap.toSpanSingleton ℝ (e j))
    rw [TauCeti.Wkp.iteratedGradient_zero w₁, TauCeti.W1p.gradient_mk]
    have hae_L : (fun y ↦ ∑ j : Fin 3,
        (ContinuousLinearMap.toSpanSingleton ℝ (e j)) (TauCeti.W1p.value (w₁_i j) y))
        =ᵐ[ν] grad1 := by
      filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
          (fun j ↦ (ContinuousLinearMap.toSpanSingleton ℝ (e j)).compLp (d1Lp j)),
        ae_all_iff.mpr fun j ↦
          (ContinuousLinearMap.toSpanSingleton ℝ (e j)).coeFn_compLp (d1Lp j)] with y hsum hcomp
      rw [hsum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hcomp j]
      dsimp only [w₁_i]
      rw [TauCeti.W1p.value_mk]
    have hae_R : (fun y ↦ ∑ j : Fin 3, (ContinuousLinearMap.toSpanSingleton ℝ (e j)).comp
        (innerSL ℝ (TauCeti.W1p.gradient (w₁_i j) y))) =ᵐ[ν] D := by
      filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
          (fun j ↦ (insert0 j).compLp (TauCeti.W1p.gradient (w₁_i j))),
        ae_all_iff.mpr fun j ↦ (insert0 j).coeFn_compLp (TauCeti.W1p.gradient (w₁_i j))]
        with y hsum hcomp
      rw [hsum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ext h
      rw [hcomp j]
      simp [insert0, ContinuousLinearMap.smulRight_apply]
    exact (hsum.congr_ae hae_L).congr_ae_deriv hae_R
  let W : TauCeti.Wkp (volume : Measure Vec3) ⊤ 2 2 := TauCeti.Wkp.mk 0 w₁ D hD
  have hW_ae : g =ᵐ[volume] (emb W : Vec3 → ℝ) := by
    have hval := TauCeti.Wkp.value_ae_eq_toZeroAtInfty (by simp : Module.finrank ℝ Vec3 < 2 * 2) W
    have hWg : TauCeti.Wkp.value 2 W = gLp := by
      rw [TauCeti.Wkp.value_mk, TauCeti.Wkp.value_one, TauCeti.W1p.value_mk]
    rw [hWg] at hval
    have hg_coe : (gLp : Vec3 → ℝ) =ᵐ[volume] g := by simpa [hν_eq] using hg_mem.coeFn_toLp
    exact hg_coe.symm.trans hval
  have hW_eq : ∀ y : Vec3, g y = (emb W : Vec3 → ℝ) y :=
    congrFun ((hg.continuous.ae_eq_iff_eq (μ := volume) (emb W).continuous).mp hW_ae)
  have hpoint : |g x| ≤ ‖emb‖ * ‖W‖ := by
    rw [hW_eq x, ← Real.norm_eq_abs]
    calc ‖(emb W : Vec3 → ℝ) x‖ ≤ ‖(emb W : Vec3 →ᵇ ℝ)‖ :=
          BoundedContinuousFunction.norm_coe_le_norm (emb W : Vec3 →ᵇ ℝ) x
      _ ≤ ‖emb‖ * ‖W‖ := emb.le_opNorm W
  have hnorm_g : ‖gLp‖ = (eLpNorm g 2 volume).toReal := by
    rw [Lp.norm_toLp, hν_eq]
  have hnorm_d1 : ∀ m : Fin 3, ‖d1Lp m‖ = (eLpNorm (derivCoord m g) 2 volume).toReal := fun m ↦ by
    rw [Lp.norm_toLp, hν_eq]
  have hnorm_d2 : ∀ m₁ m₂ : Fin 3,
      ‖d2Lp m₁ m₂‖ = (eLpNorm (derivCoord m₁ (derivCoord m₂ g)) 2 volume).toReal := fun m₁ m₂ ↦ by
    rw [Lp.norm_toLp, hν_eq]
  have hgrad1 : ‖grad1‖ ≤ C_comp1 * ∑ m : Fin 3, ‖d1Lp m‖ := by
    calc ‖grad1‖ ≤ ∑ m : Fin 3,
          ‖(ContinuousLinearMap.toSpanSingleton ℝ (e m)).compLp (d1Lp m)‖ := norm_sum_le _ _
      _ ≤ ∑ m : Fin 3, C_comp1 * ‖d1Lp m‖ := Finset.sum_le_sum fun m _ ↦ by
          have h1 := ((ContinuousLinearMap.toSpanSingleton ℝ (e m)).compLpL 2 ν).le_opNorm (d1Lp m)
          have h2 : ‖(ContinuousLinearMap.toSpanSingleton ℝ (e m)).compLpL 2 ν‖ ≤ C_comp1 :=
            Finset.le_sup' (fun i : Fin 3 ↦
              ‖(ContinuousLinearMap.toSpanSingleton ℝ (e i)).compLpL 2 ν‖) (Finset.mem_univ m)
          exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
      _ = C_comp1 * ∑ m : Fin 3, ‖d1Lp m‖ := by rw [← Finset.mul_sum]
  have hD_norm : ‖D‖ ≤ C_comp2 * C_comp1 * ∑ j : Fin 3, ∑ m : Fin 3, ‖d2Lp m j‖ := by
    have hGj : ∀ j : Fin 3,
        ‖TauCeti.W1p.gradient (w₁_i j)‖ ≤ C_comp1 * ∑ m : Fin 3, ‖d2Lp m j‖ := by
      intro j
      rw [TauCeti.W1p.gradient_mk]
      calc ‖G_i j‖ ≤ ∑ m : Fin 3,
            ‖(ContinuousLinearMap.toSpanSingleton ℝ (e m)).compLp (d2Lp m j)‖ := norm_sum_le _ _
        _ ≤ ∑ m : Fin 3, C_comp1 * ‖d2Lp m j‖ := Finset.sum_le_sum fun m _ ↦ by
            have h1 :=
              ((ContinuousLinearMap.toSpanSingleton ℝ (e m)).compLpL 2 ν).le_opNorm (d2Lp m j)
            have h2 : ‖(ContinuousLinearMap.toSpanSingleton ℝ (e m)).compLpL 2 ν‖ ≤ C_comp1 :=
              Finset.le_sup' (fun i : Fin 3 ↦
                ‖(ContinuousLinearMap.toSpanSingleton ℝ (e i)).compLpL 2 ν‖) (Finset.mem_univ m)
            exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
        _ = C_comp1 * ∑ m : Fin 3, ‖d2Lp m j‖ := by rw [← Finset.mul_sum]
    calc ‖D‖ ≤ ∑ j : Fin 3, ‖(insert0 j).compLp (TauCeti.W1p.gradient (w₁_i j))‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin 3, C_comp2 * ‖TauCeti.W1p.gradient (w₁_i j)‖ := Finset.sum_le_sum fun j _ ↦ by
          have h1 := ((insert0 j).compLpL 2 ν).le_opNorm (TauCeti.W1p.gradient (w₁_i j))
          have h2 : ‖(insert0 j).compLpL 2 ν‖ ≤ C_comp2 :=
            Finset.le_sup' (fun i : Fin 3 ↦ ‖(insert0 i).compLpL 2 ν‖) (Finset.mem_univ j)
          exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
      _ ≤ ∑ j : Fin 3, C_comp2 * (C_comp1 * ∑ m : Fin 3, ‖d2Lp m j‖) :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hGj j) (by
            have : 0 ≤ ‖(insert0 (0 : Fin 3)).compLpL 2 ν‖ := norm_nonneg _
            exact this.trans (Finset.le_sup' (fun i : Fin 3 ↦ ‖(insert0 i).compLpL 2 ν‖)
              (Finset.mem_univ 0)))
      _ = C_comp2 * C_comp1 * ∑ j : Fin 3, ∑ m : Fin 3, ‖d2Lp m j‖ := by
          simp_rw [← mul_assoc, ← Finset.mul_sum]
  have hW_norm : ‖W‖ ≤ C_tot *
      ((eLpNorm g 2 volume).toReal + ∑ m : Fin 3, (eLpNorm (derivCoord m g) 2 volume).toReal +
        ∑ m₁ : Fin 3, ∑ m₂ : Fin 3,
          (eLpNorm (derivCoord m₁ (derivCoord m₂ g)) 2 volume).toReal) := by
    have h1 := TauCeti.Wkp.norm_le_norm_lowerOrder_add_norm_iteratedGradient 1 W
    rw [TauCeti.Wkp.lowerOrder_mk, TauCeti.Wkp.iteratedGradient_mk] at h1
    have h2 : ‖w₁‖ ≤ ‖gLp‖ + ‖grad1‖ := by
      have h2' := TauCeti.Wkp.norm_le_norm_lowerOrder_add_norm_iteratedGradient 0 w₁
      rw [TauCeti.Wkp.lowerOrder_zero, TauCeti.Wkp.iteratedGradient_zero] at h2'
      dsimp only [w₁] at h2'
      rw [TauCeti.W1p.value_mk, TauCeti.W1p.gradient_mk] at h2'
      exact h2'
    have hsum_swap : ∑ j : Fin 3, ∑ m : Fin 3, ‖d2Lp m j‖ =
        ∑ m₁ : Fin 3, ∑ m₂ : Fin 3,
          (eLpNorm (derivCoord m₁ (derivCoord m₂ g)) 2 volume).toReal := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m₁ _ ↦ Finset.sum_congr rfl fun m₂ _ ↦ hnorm_d2 m₁ m₂
    have h_C1_nn : 0 ≤ C_comp1 :=
      (norm_nonneg _).trans (Finset.le_sup' (fun i : Fin 3 ↦
        ‖(ContinuousLinearMap.toSpanSingleton ℝ (e i)).compLpL 2 ν‖) (Finset.mem_univ 0))
    have h_C2_nn : 0 ≤ C_comp2 :=
      (norm_nonneg _).trans (Finset.le_sup' (fun i : Fin 3 ↦
        ‖(insert0 i).compLpL 2 ν‖) (Finset.mem_univ 0))
    have hCtot1 : 1 ≤ C_tot := le_max_left _ _
    have hCtot2 : C_comp1 ≤ C_tot :=
      le_trans (by nlinarith) (le_max_right _ _)
    have hCtot3 : C_comp2 * C_comp1 ≤ C_tot :=
      le_trans (by nlinarith) (le_max_right _ _)
    have h_d1_nn : 0 ≤ ∑ m : Fin 3, (eLpNorm (derivCoord m g) 2 volume).toReal :=
      Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
    have h_d2_nn : 0 ≤ ∑ m₁ : Fin 3, ∑ m₂ : Fin 3,
        (eLpNorm (derivCoord m₁ (derivCoord m₂ g)) 2 volume).toReal :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
    calc ‖W‖ ≤ ‖gLp‖ + ‖grad1‖ + ‖D‖ := by linarith
      _ ≤ (eLpNorm g 2 volume).toReal +
            C_comp1 * ∑ m : Fin 3, (eLpNorm (derivCoord m g) 2 volume).toReal +
            C_comp2 * C_comp1 * ∑ m₁ : Fin 3, ∑ m₂ : Fin 3,
              (eLpNorm (derivCoord m₁ (derivCoord m₂ g)) 2 volume).toReal := by
          simp_rw [← hnorm_g, ← hnorm_d1, ← hsum_swap]
          linarith
      _ ≤ C_tot * (eLpNorm g 2 volume).toReal +
            C_tot * ∑ m : Fin 3, (eLpNorm (derivCoord m g) 2 volume).toReal +
            C_tot * ∑ m₁ : Fin 3, ∑ m₂ : Fin 3,
              (eLpNorm (derivCoord m₁ (derivCoord m₂ g)) 2 volume).toReal := by
          have hg_le : (eLpNorm g 2 volume).toReal ≤ C_tot * (eLpNorm g 2 volume).toReal :=
            le_mul_of_one_le_left ENNReal.toReal_nonneg hCtot1
          have hd1_le : C_comp1 * ∑ m : Fin 3, (eLpNorm (derivCoord m g) 2 volume).toReal ≤
              C_tot * ∑ m : Fin 3, (eLpNorm (derivCoord m g) 2 volume).toReal :=
            mul_le_mul_of_nonneg_right hCtot2 h_d1_nn
          have hd2_le : C_comp2 * C_comp1 * ∑ m₁ : Fin 3, ∑ m₂ : Fin 3,
                (eLpNorm (derivCoord m₁ (derivCoord m₂ g)) 2 volume).toReal ≤
              C_tot * ∑ m₁ : Fin 3, ∑ m₂ : Fin 3,
                (eLpNorm (derivCoord m₁ (derivCoord m₂ g)) 2 volume).toReal :=
            mul_le_mul_of_nonneg_right hCtot3 h_d2_nn
          linarith
      _ = C_tot * ((eLpNorm g 2 volume).toReal +
            ∑ m : Fin 3, (eLpNorm (derivCoord m g) 2 volume).toReal +
            ∑ m₁ : Fin 3, ∑ m₂ : Fin 3,
              (eLpNorm (derivCoord m₁ (derivCoord m₂ g)) 2 volume).toReal) := by ring
  calc |g x| ≤ ‖emb‖ * ‖W‖ := hpoint
    _ ≤ (‖emb‖ + 1) * ‖W‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ ≤ (‖emb‖ + 1) * (C_tot *
          ((eLpNorm g 2 volume).toReal + ∑ m : Fin 3, (eLpNorm (derivCoord m g) 2 volume).toReal +
            ∑ m₁ : Fin 3, ∑ m₂ : Fin 3,
              (eLpNorm (derivCoord m₁ (derivCoord m₂ g)) 2 volume).toReal)) :=
        mul_le_mul_of_nonneg_left hW_norm (by positivity)
    _ = ((‖emb‖ + 1) * C_tot) *
          ((eLpNorm g 2 volume).toReal + ∑ m : Fin 3, (eLpNorm (derivCoord m g) 2 volume).toReal +
            ∑ m₁ : Fin 3, ∑ m₂ : Fin 3,
              (eLpNorm (derivCoord m₁ (derivCoord m₂ g)) 2 volume).toReal) := by ring

end IncompressibleNavierStokes

