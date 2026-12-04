module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.FlatConeCharts

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Path

/-!
# Radial Primitives and Sphere Lower Bounds

Under standard Lean axioms, continuity and non-degeneracy tools for continuous families of
`Dynamics.TranslationStructure`s:

1. **Chart covectors and radial primitives**: defines `Dynamics.chartComplexCovector` and
   `Dynamics.radialPrimitive`, proves exactness (`Dynamics.radialPrimitive_sub`), Fréchet
   differentiability even at singularities (`Dynamics.hasFDerivAt_radialPrimitive`), fundamental
   theorem of calculus along `C^1` curves (`Dynamics.radialPrimitive_sub_eq_pathIntegral`), and
   joint continuity (`Dynamics.continuousOn_radialPrimitive_of_continuousFamily`).
2. **Uniform lower bounds on spheres**: `Dynamics.exists_radialPrimitive_sphere_pos` and
   `Dynamics.exists_uniform_radialPrimitive_sphere_pos_of_continuousFamily` bound the radial
   primitive uniformly away from zero on small spheres around any point (including singularities).
-/

@[expose] public section

noncomputable section

open Bundle Filter MeasureTheory Module Set Topology
open scoped ContDiff Dynamics ENNReal Manifold

namespace Dynamics

/-! ### 1. Chart covectors and radial primitives -/

section RadialPrimitive

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀]
  {m : ℕ} {p₀ : Fin m → S₀} {κ : Fin m → ℕ}

/-- Pullback of `α.complexCovector` into a base chart `c` of `S₀` as a real-linear map
`ℂ →L[ℝ] ℂ` at each chart coordinate `z`. -/
def chartComplexCovector (α : TranslationStructure S₀ p₀ κ)
    (c : OpenPartialHomeomorph S₀ ℂ) (z : ℂ) : ℂ →L[ℝ] ℂ :=
  (holomorphicRealCovector α.complexOneForm (toComplexSurface α (c.symm z))).comp
    ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (toComplexSurface α) (c.symm z)).comp
      ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c.symm z).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap))

lemma chartComplexCovector_apply (α : TranslationStructure S₀ p₀ κ)
    (c : OpenPartialHomeomorph S₀ ℂ) (z v : ℂ) :
    chartComplexCovector α c z v =
      α.complexCovector (c.symm z)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c.symm z
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)) := by
  simp only [chartComplexCovector, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, complexCovector_eq_holomorphicRealCovector]

private lemma complexCLM_decompose (L : ℂ →L[ℝ] ℂ) :
    L = Complex.reCLM.smulRight (L 1) + Complex.imCLM.smulRight (L Complex.I) := by
  ext v
  simp only [add_apply, ContinuousLinearMap.smulRight_apply,
    Complex.reCLM_apply, Complex.imCLM_apply]
  conv_lhs => rw [← Complex.re_add_im v]
  rw [map_add, show (v.re : ℂ) = v.re • (1 : ℂ) by simp [Complex.real_smul],
    ← Complex.real_smul, map_smul, map_smul]

/-- For a continuous family `β`, the chart covector `(t, z) ↦ chartComplexCovector (β t) c z` is
continuous in operator norm on `Set.univ ×ˢ c.target`. -/
theorem continuousOn_chartComplexCovector_of_continuousFamily {T : Type*} [TopologicalSpace T]
    {β : T → TranslationStructure S₀ p₀ κ} (hβ : TranslationStructure.IsContinuousFamily β)
    {c : OpenPartialHomeomorph S₀ ℂ} (hc : c ∈ atlas ℂ S₀) :
    ContinuousOn (fun tz : T × ℂ ↦ chartComplexCovector (β tz.1) c tz.2)
      (Set.univ ×ˢ c.target) := by
  have heval : ∀ v : ℂ, ContinuousOn (fun tz : T × ℂ ↦ chartComplexCovector (β tz.1) c tz.2 v)
      (Set.univ ×ˢ c.target) := fun v ↦ by
    have hre : ContinuousOn
        (fun tz : T × ℂ ↦ (chartComplexCovector (β tz.1) c tz.2 v).re) (Set.univ ×ˢ c.target) := by
      have h0 := (continuous_apply (0 : Fin 2)).comp_continuousOn (hβ c hc v)
      refine h0.congr fun tz _ ↦ ?_
      simp [chartComplexCovector_apply]
    have him : ContinuousOn
        (fun tz : T × ℂ ↦ (chartComplexCovector (β tz.1) c tz.2 v).im) (Set.univ ×ˢ c.target) := by
      have h1 := (continuous_apply (1 : Fin 2)).comp_continuousOn (hβ c hc v)
      refine h1.congr fun tz _ ↦ ?_
      simp [chartComplexCovector_apply]
    refine ((Complex.continuous_ofReal.comp_continuousOn hre).add
      ((Complex.continuous_ofReal.comp_continuousOn him).mul
        (continuousOn_const (c := Complex.I)))).congr fun tz _ ↦ ?_
    exact (Complex.re_add_im _).symm
  have hsmul : ∀ (φ : ℂ →L[ℝ] ℝ),
      Continuous (fun w : ℂ ↦ φ.smulRight w) := fun φ ↦
    (ContinuousLinearMap.smulRightL ℝ ℂ ℂ φ).continuous
  have h1 := (hsmul Complex.reCLM).comp_continuousOn (heval 1)
  have h2 := (hsmul Complex.imCLM).comp_continuousOn (heval Complex.I)
  exact (h1.add h2).congr fun tz _ ↦ complexCLM_decompose _

/-- For a single translation structure `α`, `chartComplexCovector α c` is continuous in operator
norm on `c.target`. -/
theorem continuousOn_chartComplexCovector (α : TranslationStructure S₀ p₀ κ)
    {c : OpenPartialHomeomorph S₀ ℂ} (hc : c ∈ atlas ℂ S₀) :
    ContinuousOn (chartComplexCovector α c) c.target := by
  intro z₀ hz₀
  let y₀ : ComplexSurface α := toComplexSurface α (c.symm z₀)
  let e := chartAt ℂ y₀
  let h : ℂ → ℂ := fun z ↦ e (toComplexSurface α (c.symm z))
  let U : Set ℂ := c.target ∩ (toComplexSurface α ∘ c.symm) ⁻¹' e.source
  have hU_open : IsOpen U :=
    ((toComplexSurface α).continuous.comp_continuousOn c.continuousOn_symm).isOpen_inter_preimage
      c.open_target e.open_source
  have hz₀U : z₀ ∈ U := ⟨hz₀, mem_chart_source ℂ y₀⟩
  have hsymm_cd : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 c.symm c.target :=
    (contMDiffOn_symm_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas hc) (n := ((⊤ : ℕ∞) : WithTop ℕ∞))).of_le (by simp)
  have hh_cd : ContDiffOn ℝ 1 h U := by
    have h1 : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (toComplexSurface α ∘ c.symm) U :=
      (contMDiff_toComplexSurface α).comp_contMDiffOn (hsymm_cd.mono Set.inter_subset_left)
    have h2 : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 e e.source :=
      contMDiffOn_chart (I := 𝓘(ℝ, ℂ)) (H := ℂ) (x := y₀) (n := (1 : WithTop ℕ∞))
    exact contMDiffOn_iff_contDiffOn.mp (h2.comp h1 Set.inter_subset_right)
  have hh_at : ContDiffAt ℝ 1 h z₀ := (hh_cd z₀ hz₀U).contDiffAt (hU_open.mem_nhds hz₀U)
  have heq : chartComplexCovector α c =ᶠ[𝓝 z₀]
      fun z ↦ (ContinuousLinearMap.mul ℝ ℂ (α.complexOneForm.coeff e (h z))).comp
        (fderiv ℝ h z) := by
    filter_upwards [hU_open.mem_nhds hz₀U] with z hz
    ext v
    simp only [chartComplexCovector_apply, complexCovector_eq_holomorphicRealCovector,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply']
    have hz2 : toComplexSurface α (c.symm z) ∈ e.source := hz.2
    rw [holomorphicRealCovector_eq_coeff_mul_mfderiv α.complexOneForm y₀ hz2]
    have he_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e (toComplexSurface α (c.symm z)) :=
      ((contMDiffOn_chart (I := 𝓘(ℝ, ℂ)) (H := ℂ) (x := y₀) (n := (1 : WithTop ℕ∞))
        _ hz.2).mdifferentiableWithinAt one_ne_zero).mdifferentiableAt
        (e.open_source.mem_nhds hz.2)
    have hto_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (toComplexSurface α) (c.symm z) :=
      ((contMDiff_toComplexSurface α).mdifferentiable one_ne_zero) (c.symm z)
    have hc_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c.symm z :=
      ((hsymm_cd z hz.1).mdifferentiableWithinAt one_ne_zero).mdifferentiableAt
        (c.open_target.mem_nhds hz.1)
    have hcomp1 := mfderiv_comp (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓘(ℝ, ℂ))
      z (he_md.comp (c.symm z) hto_md) hc_md
    have hcomp2 := mfderiv_comp (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓘(ℝ, ℂ))
      (c.symm z) he_md hto_md
    have hv_eq : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e (toComplexSurface α (c.symm z))
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (toComplexSurface α) (c.symm z)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c.symm z
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v))) =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h z ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v) := by
      have h1 := congrArg (fun L ↦ L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)) hcomp1
      have h2 := congrArg (fun L ↦ L (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c.symm z
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v))) hcomp2
      exact h2.symm.trans h1.symm
    change α.complexOneForm.coeff e (h z) *
        NormedSpace.fromTangentSpace (𝕜 := ℝ) (h z)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e (toComplexSurface α (c.symm z))
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (toComplexSurface α) (c.symm z)
              (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c.symm z
                ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)))) =
      α.complexOneForm.coeff e (h z) * fderiv ℝ h z v
    congr 1
    rw [hv_eq, mfderiv_eq_fderiv]
    simp
  have hcoeff_cont : ContinuousAt (fun z ↦ α.complexOneForm.coeff e (h z)) z₀ := by
    have he_max : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 (ComplexSurface α) :=
      IsManifold.chart_mem_maximalAtlas y₀
    have hana : AnalyticAt ℂ (α.complexOneForm.coeff e) (h z₀) :=
      (α.complexOneForm.holomorphicAt_iff_of_mem_maximalAtlas he_max (mem_chart_source ℂ y₀)).mp
        (α.complexOneForm_holomorphic y₀)
    exact hana.continuousAt.comp hh_at.continuousAt
  have hmul_cont : Continuous (ContinuousLinearMap.mul ℝ ℂ) :=
    (ContinuousLinearMap.mul ℝ ℂ).continuous
  have hfderiv_cont : ContinuousAt (fderiv ℝ h) z₀ := hh_at.continuousAt_fderiv one_ne_zero
  have hprod_cont : ContinuousAt
      (fun z ↦ (ContinuousLinearMap.mul ℝ ℂ (α.complexOneForm.coeff e (h z))).comp
        (fderiv ℝ h z)) z₀ :=
    ((ContinuousLinearMap.compL ℝ ℂ ℂ ℂ).continuous₂.continuousAt).comp
      ((hmul_cont.continuousAt.comp hcoeff_cont).prodMk hfderiv_cont)
  exact (hprod_cont.congr heq.symm).continuousWithinAt

/-- Radial line-integral primitive of `α.complexCovector` centered at `z₀` in a base chart `c` of
`S₀`. -/
def radialPrimitive (α : TranslationStructure S₀ p₀ κ)
    (c : OpenPartialHomeomorph S₀ ℂ) (z₀ z : ℂ) : ℂ :=
  ∫ s in (0 : ℝ)..1, chartComplexCovector α c (z₀ + (s : ℂ) * (z - z₀)) (z - z₀)

/-- `radialPrimitive` vanishes at its base point `z₀`. -/
@[simp] theorem radialPrimitive_self (α : TranslationStructure S₀ p₀ κ)
    (c : OpenPartialHomeomorph S₀ ℂ) (z₀ : ℂ) :
    radialPrimitive α c z₀ z₀ = 0 := by
  simp [radialPrimitive]

/-- Straight-line path in `S₀` between `c.symm z₁` and `c.symm z₂` inside a ball in `c.target`. -/
private def ballSegmentPath {c : OpenPartialHomeomorph S₀ ℂ} {z₀ z₁ z₂ : ℂ} {r : ℝ}
    (hball : Metric.ball z₀ r ⊆ c.target)
    (hz₁ : z₁ ∈ Metric.ball z₀ r) (hz₂ : z₂ ∈ Metric.ball z₀ r) :
    Path (c.symm z₁) (c.symm z₂) where
  toFun t := c.symm (z₁ + ((t : ℝ) : ℂ) * (z₂ - z₁))
  continuous_toFun := by
    refine c.continuousOn_symm.comp_continuous (by fun_prop) fun t ↦ hball ?_
    have h := (convex_ball z₀ r).add_smul_sub_mem hz₁ hz₂ t.2
    simpa [Complex.real_smul] using h
  source' := by simp
  target' := by simp

private lemma segmentIntegral_eq_translationPathPeriod (α : TranslationStructure S₀ p₀ κ)
    {c : OpenPartialHomeomorph S₀ ℂ} (hc : c ∈ atlas ℂ S₀) {z₀ z₁ z₂ : ℂ} {r : ℝ}
    (hball : Metric.ball z₀ r ⊆ c.target)
    (hz₁ : z₁ ∈ Metric.ball z₀ r) (hz₂ : z₂ ∈ Metric.ball z₀ r) :
    (∫ s in (0 : ℝ)..1, chartComplexCovector α c (z₁ + (s : ℂ) * (z₂ - z₁)) (z₂ - z₁)) =
      translationPathPeriod α (.mk (ballSegmentPath hball hz₁ hz₂)) := by
  let τ : ℝ → ℝ := Real.smoothTransition
  let φ : ℝ → ℂ := fun t ↦ z₁ + (τ t : ℂ) * (z₂ - z₁)
  let γ : ℝ → S₀ := fun t ↦ c.symm (φ t)
  have hφ_mem : ∀ t : ℝ, φ t ∈ Metric.ball z₀ r := fun t ↦ by
    have ht : τ t ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
    have h := (convex_ball z₀ r).add_smul_sub_mem hz₁ hz₂ ht
    simpa [φ, Complex.real_smul] using h
  have hτ_cd : ContDiff ℝ 1 τ := Real.smoothTransition.contDiff (n := (1 : ℕ∞))
  have hφ_cd : ContDiff ℝ 1 φ :=
    contDiff_const.add ((Complex.ofRealCLM.contDiff.comp hτ_cd).mul contDiff_const)
  have hsymm_cd : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 c.symm c.target :=
    (contMDiffOn_symm_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas hc) (n := ((⊤ : ℕ∞) : WithTop ℕ∞))).of_le (by simp)
  have hγ_cd : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ :=
    hsymm_cd.comp_contMDiff hφ_cd.contMDiff fun t ↦ hball (hφ_mem t)
  have hγ0 : γ 0 = c.symm z₁ := by
    simp [γ, φ, τ, Real.smoothTransition.zero_of_nonpos (le_refl 0)]
  have hγ1 : γ 1 = c.symm z₂ := by
    simp [γ, φ, τ, Real.smoothTransition.one_of_one_le (le_refl 1)]
  let γp' : Path (c.symm z₁) (c.symm z₂) :=
    { toFun := fun t ↦ γ t
      continuous_toFun := hγ_cd.continuous.comp continuous_subtype_val
      source' := hγ0
      target' := hγ1 }
  have hhom : (ballSegmentPath hball hz₁ hz₂).Homotopic γp' := by
    refine Nonempty.intro
      { toFun := fun p ↦ c.symm (z₁ +
          (((1 - (p.1 : ℝ)) * (p.2 : ℝ) + (p.1 : ℝ) * τ p.2 : ℝ) : ℂ) * (z₂ - z₁))
        continuous_toFun := by
          refine c.continuousOn_symm.comp_continuous
            (continuous_const.add ((Complex.continuous_ofReal.comp ?_).mul continuous_const))
            fun p ↦ hball ?_
          · exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
              (continuous_subtype_val.comp continuous_snd)).add
              ((continuous_subtype_val.comp continuous_fst).mul
                (hτ_cd.continuous.comp (continuous_subtype_val.comp continuous_snd)))
          · have hconv : (1 - (p.1 : ℝ)) * (p.2 : ℝ) + (p.1 : ℝ) * τ p.2 ∈ Set.Icc (0 : ℝ) 1 := by
              have hp1 := p.1.2
              have hp2 := p.2.2
              have hτ2 : τ p.2 ∈ Set.Icc (0 : ℝ) 1 :=
                ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
              exact ⟨by nlinarith [hp1.1, hp1.2, hp2.1, hτ2.1],
                by nlinarith [hp1.1, hp1.2, hp2.2, hτ2.2]⟩
            have h := (convex_ball z₀ r).add_smul_sub_mem hz₁ hz₂ hconv
            simpa [Complex.real_smul] using h
        map_zero_left := fun t ↦ by simp [ballSegmentPath]
        map_one_left := fun t ↦ by simp [γp', γ, φ]
        prop' := fun σ t ht ↦ by
          rcases ht with rfl | rfl
          · simp [ballSegmentPath, τ, Real.smoothTransition.zero_of_nonpos (le_refl 0)]
          · simp [ballSegmentPath, τ, Real.smoothTransition.one_of_one_le (le_refl 1)] }
  have hper_eq :
      translationPathPeriod α (.mk (ballSegmentPath hball hz₁ hz₂)) = α.pathPeriod γ := by
    rw [show (Path.Homotopic.Quotient.mk (ballSegmentPath hball hz₁ hz₂)) = .mk γp' from
      Quotient.sound hhom]
    exact translationPathPeriod_eq_pathPeriod α hγ_cd γp' fun _ ↦ rfl
  rw [hper_eq, TranslationStructure.pathPeriod_def]
  have hvel : ∀ t : ℝ,
      α.complexCovector (γ t)
        (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) γ t ((NormedSpace.fromTangentSpace t).symm 1)) =
      deriv τ t • chartComplexCovector α c (φ t) (z₂ - z₁) := fun t ↦ by
    have hc_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c.symm (φ t) :=
      ((hsymm_cd (φ t) (hball (hφ_mem t))).mdifferentiableWithinAt one_ne_zero).mdifferentiableAt
        (c.open_target.mem_nhds (hball (hφ_mem t)))
    have hφ_md : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℂ) φ t :=
      (hφ_cd.differentiable one_ne_zero t).mdifferentiableAt
    have hcomp := mfderiv_comp (I := 𝓘(ℝ)) (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓘(ℝ, ℂ)) t hc_md hφ_md
    have hτ_hd : HasDerivAt τ (deriv τ t) t := (hτ_cd.differentiable one_ne_zero t).hasDerivAt
    have hφ_hd : HasDerivAt φ (((deriv τ t : ℝ) : ℂ) * (z₂ - z₁)) t := by
      have h1 : HasDerivAt (fun s ↦ (τ s : ℂ)) ((deriv τ t : ℝ) : ℂ) t := hτ_hd.ofReal_comp
      simpa [φ] using (h1.mul_const (z₂ - z₁)).const_add z₁
    have hφ_vel : mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) φ t ((NormedSpace.fromTangentSpace t).symm 1) =
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (φ t)).symm (deriv τ t • (z₂ - z₁)) := by
      rw [mfderiv_eq_fderiv]
      simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.apply_symm_apply]
      congr 1
      rw [hφ_hd.hasFDerivAt.fderiv]
      simp [Complex.real_smul]
    have hγ_vel : mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) γ t ((NormedSpace.fromTangentSpace t).symm 1) =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c.symm (φ t)
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (φ t)).symm (deriv τ t • (z₂ - z₁))) := by
      have h1 := congrArg (fun L ↦ L ((NormedSpace.fromTangentSpace t).symm 1)) hcomp
      rw [ContinuousLinearMap.comp_apply, hφ_vel] at h1
      exact h1
    rw [hγ_vel, ← chartComplexCovector_apply, map_smul]
  simp_rw [hvel]
  let g : ℝ → ℂ := fun s ↦ chartComplexCovector α c (z₁ + (s : ℂ) * (z₂ - z₁)) (z₂ - z₁)
  have hg_cont : ContinuousOn g (τ '' Set.uIcc 0 1) := by
    have hsub : τ '' Set.uIcc (0 : ℝ) 1 ⊆ Set.Icc (0 : ℝ) 1 := by
      rintro _ ⟨t, _, rfl⟩
      exact ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
    refine (ContinuousOn.mono ?_ hsub)
    have hlin : ContinuousOn (fun s : ℝ ↦ z₁ + (s : ℂ) * (z₂ - z₁)) (Set.Icc (0 : ℝ) 1) :=
      by fun_prop
    have hmaps : Set.MapsTo (fun s : ℝ ↦ z₁ + (s : ℂ) * (z₂ - z₁)) (Set.Icc (0 : ℝ) 1) c.target :=
      fun s hs ↦ hball (by simpa [Complex.real_smul] using
        (convex_ball z₀ r).add_smul_sub_mem hz₁ hz₂ hs)
    exact ((continuousOn_chartComplexCovector α hc).comp hlin hmaps).clm_apply continuousOn_const
  have hchg := intervalIntegral.integral_deriv_smul_comp' (a := (0 : ℝ)) (b := 1)
    (f := τ) (f' := deriv τ) (g := g)
    (fun t _ ↦ (hτ_cd.differentiable one_ne_zero t).hasDerivAt)
    (hτ_cd.continuous_deriv le_rfl).continuousOn hg_cont
  have hτ0 : τ 0 = 0 := Real.smoothTransition.zero_of_nonpos (le_refl 0)
  have hτ1 : τ 1 = 1 := Real.smoothTransition.one_of_one_le (le_refl 1)
  rw [hτ0, hτ1] at hchg
  exact hchg.symm

/-- Increment formula for `radialPrimitive` inside any chart ball `Metric.ball z₀ r ⊆ c.target`. -/
theorem radialPrimitive_sub (α : TranslationStructure S₀ p₀ κ)
    {c : OpenPartialHomeomorph S₀ ℂ} (hc : c ∈ atlas ℂ S₀) {z₀ z₁ z₂ : ℂ} {r : ℝ}
    (hr : 0 < r) (hball : Metric.ball z₀ r ⊆ c.target)
    (hz₁ : z₁ ∈ Metric.ball z₀ r) (hz₂ : z₂ ∈ Metric.ball z₀ r) :
    radialPrimitive α c z₀ z₂ - radialPrimitive α c z₀ z₁ =
      ∫ s in (0 : ℝ)..1, chartComplexCovector α c (z₁ + (s : ℂ) * (z₂ - z₁)) (z₂ - z₁) := by
  have hz₀ : z₀ ∈ Metric.ball z₀ r := Metric.mem_ball_self hr
  let p₁ := ballSegmentPath hball hz₀ hz₁
  let p₁₂ := ballSegmentPath hball hz₁ hz₂
  let p₂ := ballSegmentPath hball hz₀ hz₂
  have hhom : (p₁.trans p₁₂).Homotopic p₂ := by
    let q : unitInterval → ℂ := fun t ↦
      if (t : ℝ) ≤ 1 / 2 then z₀ + ((2 * (t : ℝ) : ℝ) : ℂ) * (z₁ - z₀)
      else z₁ + ((2 * (t : ℝ) - 1 : ℝ) : ℂ) * (z₂ - z₁)
    have hq_cont : Continuous q := by
      refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_subtype_val continuous_const
        fun t ht ↦ ?_
      have ht' : (t : ℝ) = 1 / 2 := ht
      simp [ht']
    have hq_mem : ∀ t : unitInterval, q t ∈ Metric.ball z₀ r := fun t ↦ by
      dsimp only [q]
      split_ifs with h
      · have hI : 2 * (t : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [t.2.1], by linarith⟩
        simpa [Complex.real_smul] using (convex_ball z₀ r).add_smul_sub_mem hz₀ hz₁ hI
      · have hI : 2 * (t : ℝ) - 1 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [t.2.2]⟩
        simpa [Complex.real_smul] using (convex_ball z₀ r).add_smul_sub_mem hz₁ hz₂ hI
    have hq_eq : ∀ t : unitInterval, c.symm (q t) = (p₁.trans p₁₂) t := fun t ↦ by
      simp only [Path.trans_apply, q, p₁, p₁₂, ballSegmentPath, Path.coe_mk_mk]
      split_ifs <;> rfl
    refine Nonempty.intro
      { toFun := fun p ↦ c.symm (q p.2 +
          ((p.1 : ℝ) : ℂ) * ((z₀ + ((p.2 : ℝ) : ℂ) * (z₂ - z₀)) - q p.2))
        continuous_toFun := by
          refine c.continuousOn_symm.comp_continuous ?_ fun p ↦ hball ?_
          · exact (hq_cont.comp continuous_snd).add
              ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).mul
                ((continuous_const.add ((Complex.continuous_ofReal.comp
                  (continuous_subtype_val.comp continuous_snd)).mul continuous_const)).sub
                  (hq_cont.comp continuous_snd)))
          · have h2 : z₀ + ((p.2 : ℝ) : ℂ) * (z₂ - z₀) ∈ Metric.ball z₀ r := by
              simpa [Complex.real_smul] using (convex_ball z₀ r).add_smul_sub_mem hz₀ hz₂ p.2.2
            simpa [Complex.real_smul] using
              (convex_ball z₀ r).add_smul_sub_mem (hq_mem p.2) h2 p.1.2
        map_zero_left := fun t ↦ by simpa using hq_eq t
        map_one_left := fun t ↦ by simp [p₂, ballSegmentPath]
        prop' := fun σ t ht ↦ by
          rcases ht with rfl | rfl
          · have hq0 : q 0 = z₀ := by simp [q]
            simp [hq0, p₁, p₁₂, ballSegmentPath]
          · have hq1 : q 1 = z₂ := by norm_num [q]
            simp [hq1, p₁, p₁₂, ballSegmentPath] }
  rw [radialPrimitive, radialPrimitive,
    segmentIntegral_eq_translationPathPeriod α hc hball hz₀ hz₂,
    segmentIntegral_eq_translationPathPeriod α hc hball hz₀ hz₁,
    segmentIntegral_eq_translationPathPeriod α hc hball hz₁ hz₂]
  have htr : translationPathPeriod α (.mk p₁) + translationPathPeriod α (.mk p₁₂) =
      translationPathPeriod α (.mk p₂) := by
    rw [← translationPathPeriod_trans,
      show (Path.Homotopic.Quotient.mk p₁).trans (.mk p₁₂) = .mk (p₁.trans p₁₂) from rfl,
      show Path.Homotopic.Quotient.mk (p₁.trans p₁₂) = .mk p₂ from Quotient.sound hhom]
  exact (eq_sub_of_add_eq' htr).symm

/-- Fréchet differentiability of `radialPrimitive` everywhere on a chart ball
`Metric.ball z₀ r ⊆ c.target` (including at singularities `p₀ i`). -/
theorem hasFDerivAt_radialPrimitive (α : TranslationStructure S₀ p₀ κ)
    {c : OpenPartialHomeomorph S₀ ℂ} (hc : c ∈ atlas ℂ S₀) {z₀ z₁ : ℂ} {r : ℝ}
    (hball : Metric.ball z₀ r ⊆ c.target) (hz₁ : z₁ ∈ Metric.ball z₀ r) :
    HasFDerivAt (radialPrimitive α c z₀) (chartComplexCovector α c z₁) z₁ := by
  have hr : 0 < r := lt_of_le_of_lt dist_nonneg (Metric.mem_ball.mp hz₁)
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have hcont : ContinuousAt (chartComplexCovector α c) z₁ :=
    (continuousOn_chartComplexCovector α hc).continuousAt (c.open_target.mem_nhds (hball hz₁))
  have hev : ∀ᶠ w in 𝓝 z₁,
      w ∈ Metric.ball z₀ r ∧ ‖chartComplexCovector α c w - chartComplexCovector α c z₁‖ ≤ ε :=
    (show ∀ᶠ w in 𝓝 z₁, w ∈ Metric.ball z₀ r from Metric.isOpen_ball.mem_nhds hz₁).and
      ((hcont.tendsto.eventually (Metric.ball_mem_nhds _ hε)).mono fun w hw ↦ by
        simpa [Metric.mem_ball, dist_eq_norm] using hw.le)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff_ball.mp hev
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hδ_pos] with h hh
  have hh_norm : ‖h‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hh
  have hz₁h : z₁ + h ∈ Metric.ball z₀ r :=
    (hδ (z₁ + h) (by simpa [Metric.mem_ball, dist_eq_norm] using hh_norm)).1
  rw [radialPrimitive_sub α hc hr hball hz₁ hz₁h]
  simp only [add_sub_cancel_left]
  have hconst : chartComplexCovector α c z₁ h =
      ∫ _ in (0 : ℝ)..1, chartComplexCovector α c z₁ h := by
    simp
  have hint1 : IntervalIntegrable
      (fun s : ℝ ↦ chartComplexCovector α c (z₁ + (s : ℂ) * h) h) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    have hmaps : Set.MapsTo (fun s : ℝ ↦ z₁ + (s : ℂ) * h) (Set.uIcc 0 1) c.target := by
      intro s hs
      rw [Set.uIcc_of_le zero_le_one] at hs
      exact hball (by simpa [Complex.real_smul] using
        (convex_ball z₀ r).add_smul_sub_mem hz₁ hz₁h hs)
    exact ((continuousOn_chartComplexCovector α hc).comp (by fun_prop) hmaps).clm_apply
      continuousOn_const
  rw [hconst, ← intervalIntegral.integral_sub hint1 intervalIntegrable_const]
  have hbound : ∀ s ∈ Set.uIoc (0 : ℝ) 1,
      ‖chartComplexCovector α c (z₁ + (s : ℂ) * h) h - chartComplexCovector α c z₁ h‖ ≤
        ε * ‖h‖ := fun s hs ↦ by
    rw [Set.uIoc_of_le zero_le_one] at hs
    have hsw : z₁ + (s : ℂ) * h ∈ Metric.ball z₁ δ := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hs.1.le]
      exact (mul_le_of_le_one_left (norm_nonneg h) hs.2).trans_lt hh_norm
    rw [← sub_apply]
    exact (ContinuousLinearMap.le_opNorm _ h).trans
      (mul_le_mul_of_nonneg_right (hδ _ hsw).2 (norm_nonneg h))
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  simpa using hle

/-- Fundamental theorem of calculus for `radialPrimitive` along any $C^1$ curve staying inside
`c.symm '' Metric.ball z₀ r`. -/
theorem radialPrimitive_sub_eq_pathIntegral (α : TranslationStructure S₀ p₀ κ)
    {c : OpenPartialHomeomorph S₀ ℂ} (hc : c ∈ atlas ℂ S₀) {z₀ : ℂ} {r : ℝ}
    (hball : Metric.ball z₀ r ⊆ c.target) {γ : ℝ → S₀} (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ)
    {a b : ℝ} (hγ_mem : ∀ t ∈ Set.uIcc a b, γ t ∈ c.source ∧ c (γ t) ∈ Metric.ball z₀ r) :
    (∫ t in a..b, α.complexCovector (γ t)
        (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) γ t)) =
      radialPrimitive α c z₀ (c (γ b)) - radialPrimitive α c z₀ (c (γ a)) := by
  let g : ℝ → ℂ := fun t ↦ c (γ t)
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun s ↦ radialPrimitive α c z₀ (g s))
        (α.complexCovector (γ t) (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) γ t)) t := by
    intro t ht
    obtain ⟨hsrc, hbal⟩ := hγ_mem t ht
    have hg_cd : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 g t := by
      have hc_cd : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 c (γ t) :=
        ((contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc)
          (n := ((⊤ : ℕ∞) : WithTop ℕ∞))).of_le (by simp) (γ t) hsrc).contMDiffAt
          (c.open_source.mem_nhds hsrc)
      exact hc_cd.comp t (hγ t)
    have hg_diff : DifferentiableAt ℝ g t :=
      (contMDiffAt_iff_contDiffAt.mp hg_cd).differentiableAt one_ne_zero
    have hcomp := (hasFDerivAt_radialPrimitive α hc hball hbal).comp_hasDerivAt t hg_diff.hasDerivAt
    have hval : chartComplexCovector α c (g t) (deriv g t) =
        α.complexCovector (γ t) (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) γ t) := by
      rw [chartComplexCovector_apply, c.left_inv hsrc]
      congr 1
      have hsymm_cd : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 c.symm (g t) :=
        ((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc)
          (n := ((⊤ : ℕ∞) : WithTop ℕ∞))).of_le (by simp) (g t) (hball hbal)).contMDiffAt
          (c.open_target.mem_nhds (hball hbal))
      have hev : c.symm ∘ g =ᶠ[𝓝 t] γ := by
        filter_upwards [hγ.continuous.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hsrc)]
          with s hs
        exact c.left_inv hs
      have hchain := mfderiv_comp (I := 𝓘(ℝ)) (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓘(ℝ, ℂ)) t
        (hsymm_cd.mdifferentiableAt one_ne_zero) hg_diff.mdifferentiableAt
      have hvel : mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) g t ((NormedSpace.fromTangentSpace t).symm 1) =
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) (g t)).symm (deriv g t) := by
        rw [mfderiv_eq_fderiv]
        simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.comp_apply,
          ContinuousLinearEquiv.apply_symm_apply]
        exact congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) (g t)).symm
          fderiv_apply_one_eq_deriv
      have h1 := congrArg (fun L ↦ L ((NormedSpace.fromTangentSpace t).symm 1))
        (hev.mfderiv_eq.symm.trans hchain)
      simp only [ContinuousLinearMap.comp_apply, hvel] at h1
      rw [TauCeti.Manifold.curveVelocity_apply]
      exact h1.symm
    rwa [hval] at hcomp
  have hint : IntervalIntegrable
      (fun t ↦ α.complexCovector (γ t) (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) γ t))
      volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    have hcont : ContinuousOn (fun t ↦ chartComplexCovector α c (g t) (deriv g t))
        (Set.uIcc a b) := by
      have hg_cd : ContDiffOn ℝ 1 g (Set.uIcc a b) := fun t ht ↦ by
        have hsrc := (hγ_mem t ht).1
        have hc_cd : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 c (γ t) :=
          ((contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc)
            (n := ((⊤ : ℕ∞) : WithTop ℕ∞))).of_le (by simp) (γ t) hsrc).contMDiffAt
            (c.open_source.mem_nhds hsrc)
        exact (contMDiffAt_iff_contDiffAt.mp (hc_cd.comp t (hγ t))).contDiffWithinAt
      have hmaps : Set.MapsTo g (Set.uIcc a b) c.target := fun t ht ↦ hball (hγ_mem t ht).2
      have hderiv_cont : ContinuousOn (deriv g) (Set.uIcc a b) := fun t ht ↦ by
        have hsrc := (hγ_mem t ht).1
        have hc_cd : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 c (γ t) :=
          ((contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc)
            (n := ((⊤ : ℕ∞) : WithTop ℕ∞))).of_le (by simp) (γ t) hsrc).contMDiffAt
            (c.open_source.mem_nhds hsrc)
        have hf_cont : ContinuousAt (fun s ↦ fderiv ℝ g s (1 : ℝ)) t :=
          ((contMDiffAt_iff_contDiffAt.mp (hc_cd.comp t (hγ t))).continuousAt_fderiv
            one_ne_zero).clm_apply continuousAt_const
        exact (hf_cont.congr (Filter.Eventually.of_forall fun s ↦
          fderiv_apply_one_eq_deriv)).continuousWithinAt
      exact ((continuousOn_chartComplexCovector α hc).comp hg_cd.continuousOn hmaps).clm_apply
        hderiv_cont
    refine hcont.congr fun t ht ↦ ?_
    obtain ⟨hsrc, hbal⟩ := hγ_mem t ht
    have hg_cd : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 g t := by
      have hc_cd : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 c (γ t) :=
        ((contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc)
          (n := ((⊤ : ℕ∞) : WithTop ℕ∞))).of_le (by simp) (γ t) hsrc).contMDiffAt
          (c.open_source.mem_nhds hsrc)
      exact hc_cd.comp t (hγ t)
    have hg_diff : DifferentiableAt ℝ g t :=
      (contMDiffAt_iff_contDiffAt.mp hg_cd).differentiableAt one_ne_zero
    have hrad :=
      (hasFDerivAt_radialPrimitive α hc hball hbal).comp_hasDerivAt t hg_diff.hasDerivAt
    exact (hderiv t ht).unique hrad
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

/-- Joint continuity of `(t, z) ↦ radialPrimitive (β t) c z₀ z` for a continuous family `β`. -/
theorem continuousOn_radialPrimitive_of_continuousFamily {T : Type*} [TopologicalSpace T]
    {β : T → TranslationStructure S₀ p₀ κ} (hβ : TranslationStructure.IsContinuousFamily β)
    {c : OpenPartialHomeomorph S₀ ℂ} (hc : c ∈ atlas ℂ S₀) {z₀ : ℂ} {r : ℝ}
    (hr : 0 < r) (hball : Metric.ball z₀ r ⊆ c.target) :
    ContinuousOn (fun tz : T × ℂ ↦ radialPrimitive (β tz.1) c z₀ tz.2)
      (Set.univ ×ˢ Metric.ball z₀ r) := by
  let clamp : ℝ → ℝ := fun s ↦ max 0 (min 1 s)
  have hclamp_cont : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  have hclamp_mem : ∀ s : ℝ, clamp s ∈ Set.Icc (0 : ℝ) 1 := fun s ↦
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  let P := {tz : T × ℂ // tz ∈ Set.univ ×ˢ Metric.ball z₀ r}
  let F : P → ℝ → ℂ := fun p s ↦
    chartComplexCovector (β p.1.1) c (z₀ + (clamp s : ℂ) * (p.1.2 - z₀)) (p.1.2 - z₀)
  have hF_cont : Continuous F.uncurry := by
    have hcov := continuousOn_chartComplexCovector_of_continuousFamily hβ hc
    have harg_cont : Continuous (fun q : P × ℝ ↦
        (q.1.1.1, z₀ + (clamp q.2 : ℂ) * (q.1.1.2 - z₀))) := by
      refine Continuous.prodMk (continuous_fst.comp (continuous_subtype_val.comp continuous_fst)) ?_
      exact continuous_const.add
        ((Complex.continuous_ofReal.comp (hclamp_cont.comp continuous_snd)).mul
          ((continuous_snd.comp (continuous_subtype_val.comp continuous_fst)).sub continuous_const))
    have harg_mem : ∀ q : P × ℝ,
        (q.1.1.1, z₀ + (clamp q.2 : ℂ) * (q.1.1.2 - z₀)) ∈ Set.univ ×ˢ c.target := fun q ↦ by
      refine ⟨trivial, hball ?_⟩
      simpa [Complex.real_smul] using
        (convex_ball z₀ r).add_smul_sub_mem (Metric.mem_ball_self hr) q.1.2.2 (hclamp_mem q.2)
    have hL : Continuous (fun q : P × ℝ ↦
        chartComplexCovector (β q.1.1.1) c (z₀ + (clamp q.2 : ℂ) * (q.1.1.2 - z₀))) :=
      hcov.comp_continuous harg_cont harg_mem
    exact hL.clm_apply
      ((continuous_snd.comp (continuous_subtype_val.comp continuous_fst)).sub continuous_const)
  have hint_cont : Continuous (fun p : P ↦ ∫ s in (0 : ℝ)..1, F p s) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF_cont 0 1
  have heq : ∀ p : P,
      (∫ s in (0 : ℝ)..1, F p s) = radialPrimitive (β p.1.1) c z₀ p.1.2 := fun p ↦ by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hs
    simp [F, clamp, min_eq_right hs.2, max_eq_right hs.1]
  have hcont_sub : Continuous (fun p : P ↦ radialPrimitive (β p.1.1) c z₀ p.1.2) :=
    hint_cont.congr heq
  exact continuousOn_iff_continuous_domRestrict.mpr hcont_sub

end RadialPrimitive

/-! ### 2. Uniform lower bounds on small spheres -/

section SphereLowerBounds

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀]
  {m : ℕ} {p₀ : Fin m → S₀} {κ : Fin m → ℕ}

/-- At any point `x₀ : S₀` (regular or marked singularity), the radial primitive of `α` in
`chartAt ℂ x₀` is strictly nonzero on a small sphere around `chartAt ℂ x₀ x₀`. -/
theorem exists_radialPrimitive_sphere_pos (hp₀ : Function.Injective p₀)
    (α : TranslationStructure S₀ p₀ κ) (x₀ : S₀) {r_max : ℝ} (hr_max : 0 < r_max) :
    let c := chartAt ℂ x₀
    ∃ r₀ > 0, r₀ < r_max ∧ Metric.closedBall (c x₀) r₀ ⊆ c.target ∧
      ∃ R₀ > 0, ∀ z ∈ Metric.sphere (c x₀) r₀, R₀ ≤ ‖radialPrimitive α c (c x₀) z‖ := by
  intro c
  set z₀ : ℂ := c x₀
  have hc : c ∈ atlas ℂ S₀ := chart_mem_atlas ℂ x₀
  have hz₀_tgt : z₀ ∈ c.target := c.map_source (mem_chart_source ℂ x₀)
  obtain ⟨r₁, hr₁_pos, hr₁_ball⟩ := Metric.isOpen_iff.mp c.open_target z₀ hz₀_tgt
  let y₀ : ComplexSurface α := toComplexSurface α x₀
  let e := chartAt ℂ y₀
  set w₀ : ℂ := e y₀
  let φ : ℂ → ℂ := fun w ↦ c ((toComplexSurface α).symm (e.symm w))
  let V : Set ℂ := e.target ∩ (fun w ↦ (toComplexSurface α).symm (e.symm w)) ⁻¹'
    (c.source ∩ c ⁻¹' Metric.ball z₀ r₁)
  have hV_open : IsOpen V := by
    have hcont_inv : ContinuousOn (fun w ↦ (toComplexSurface α).symm (e.symm w)) e.target :=
      (toComplexSurface α).symm.continuous.comp_continuousOn e.continuousOn_symm
    have hU_open : IsOpen (c.source ∩ c ⁻¹' Metric.ball z₀ r₁) :=
      c.continuousOn.isOpen_inter_preimage c.open_source Metric.isOpen_ball
    exact hcont_inv.isOpen_inter_preimage e.open_target hU_open
  have hw₀V : w₀ ∈ V := by
    refine ⟨e.map_source (mem_chart_source ℂ y₀), ?_, ?_⟩
    · simp only [w₀, e.left_inv (mem_chart_source ℂ y₀), y₀,
        (toComplexSurface α).symm_apply_apply]
      exact mem_chart_source ℂ x₀
    · simp [w₀, e.left_inv (mem_chart_source ℂ y₀), y₀, z₀, Metric.mem_ball_self hr₁_pos]
  let P : ℂ → ℂ := fun w ↦ radialPrimitive α c z₀ (φ w)
  have hP_hasDeriv : ∀ w ∈ V, HasDerivAt P (α.complexOneForm.coeff e w) w := by
    intro w hw
    have hφ_bal : φ w ∈ Metric.ball z₀ r₁ := hw.2.2
    have hφ_src : (toComplexSurface α).symm (e.symm w) ∈ c.source := hw.2.1
    have hc_cd : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 c ((toComplexSurface α).symm (e.symm w)) :=
      ((contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc)
        (n := ((⊤ : ℕ∞) : WithTop ℕ∞))).of_le (by simp) _ hφ_src).contMDiffAt
        (c.open_source.mem_nhds hφ_src)
    have hinv_cd : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (toComplexSurface α).symm (e.symm w) :=
      contMDiff_fromComplexSurface α (e.symm w)
    have he_cd : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 e.symm w :=
      ((contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (H := ℂ) (x := y₀)
        (n := (1 : WithTop ℕ∞)) w hw.1)).contMDiffAt (e.open_target.mem_nhds hw.1)
    have hφ_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ w :=
      (hc_cd.comp w (hinv_cd.comp w he_cd)).mdifferentiableAt one_ne_zero
    have hφ_diff : DifferentiableAt ℝ φ w :=
      mdifferentiableAt_iff_differentiableAt.mp hφ_md
    have hrad := (hasFDerivAt_radialPrimitive α hc hr₁_ball hφ_bal).comp w hφ_diff.hasFDerivAt
    have hL_eq : (chartComplexCovector α c (φ w)).comp (fderiv ℝ φ w) =
        ContinuousLinearMap.mul ℝ ℂ (α.complexOneForm.coeff e w) := by
      ext v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply',
        chartComplexCovector_apply]
      have hx_eq : c.symm (φ w) = (toComplexSurface α).symm (e.symm w) := c.left_inv hφ_src
      have hev : (fun z ↦ toComplexSurface α (c.symm (φ z))) =ᶠ[𝓝 w] e.symm := by
        filter_upwards [hV_open.mem_nhds hw] with z hz
        simp [φ, c.left_inv hz.2.1]
      have hcsymm_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c.symm (φ w) :=
        (((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc)
          (n := ((⊤ : ℕ∞) : WithTop ℕ∞))).of_le (by simp) (φ w) (hr₁_ball hφ_bal)).contMDiffAt
          (c.open_target.mem_nhds (hr₁_ball hφ_bal))).mdifferentiableAt one_ne_zero
      have hto_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (toComplexSurface α) (c.symm (φ w)) :=
        ((contMDiff_toComplexSurface α).mdifferentiable one_ne_zero) _
      have hchain1 := mfderiv_comp (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓘(ℝ, ℂ)) w
        (hto_md.comp (φ w) hcsymm_md) hφ_md
      have hchain2 := mfderiv_comp (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓘(ℝ, ℂ)) (φ w)
        hto_md hcsymm_md
      rw [complexCovector_eq_holomorphicRealCovector α]
      have hmf_eq : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (toComplexSurface α) (c.symm (φ w))
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c.symm (φ w)
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (φ w)).symm (fderiv ℝ φ w v))) =
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.symm w ((NormedSpace.fromTangentSpace (𝕜 := ℝ) w).symm v) := by
        have hfv : (NormedSpace.fromTangentSpace (𝕜 := ℝ) (φ w)).symm (fderiv ℝ φ w v) =
            mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ w ((NormedSpace.fromTangentSpace (𝕜 := ℝ) w).symm v) := by
          rw [mfderiv_eq_fderiv]; simp
        rw [hfv]
        have h1 := congrArg (fun L ↦ L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) w).symm v))
          (hev.mfderiv_eq.symm.trans hchain1)
        have h2 := congrArg (fun L ↦ L (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ w
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) w).symm v))) hchain2
        exact h2.symm.trans h1.symm
      rw [hmf_eq, show toComplexSurface α (c.symm (φ w)) = e.symm w by simp [hx_eq],
        holomorphicRealCovector_eq_coeff_mul_mfderiv α.complexOneForm y₀ (e.map_target hw.1)]
      have he_id : (tangentSpaceCastModel 𝓘(ℝ, ℂ) (e (e.symm w)))
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e (e.symm w)
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.symm w
              ((NormedSpace.fromTangentSpace (𝕜 := ℝ) w).symm v))) = v := by
        have hev' : (e : ComplexSurface α → ℂ) ∘ (e.symm : ℂ → ComplexSurface α) =ᶠ[𝓝 w] id := by
          filter_upwards [e.open_target.mem_nhds hw.1] with z hz; exact e.right_inv hz
        have he_md' : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e (e.symm w) :=
          ((contMDiffOn_chart (I := 𝓘(ℝ, ℂ)) (H := ℂ) (x := y₀) (n := (1 : WithTop ℕ∞))
            (e.symm w) (e.map_target hw.1)).mdifferentiableWithinAt one_ne_zero).mdifferentiableAt
            (e.open_source.mem_nhds (e.map_target hw.1))
        have hc' := mfderiv_comp (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓘(ℝ, ℂ))
          (g := (e : ComplexSurface α → ℂ)) (f := (e.symm : ℂ → ComplexSurface α))
          w he_md' (he_cd.mdifferentiableAt one_ne_zero)
        have h1 := congrArg (fun L ↦ L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) w).symm v))
          (hc'.symm.trans (hev'.mfderiv_eq.trans mfderiv_id))
        simp only [ContinuousLinearMap.comp_apply] at h1
        exact h1
      rw [he_id, e.right_inv hw.1]
    rw [hL_eq] at hrad
    rw [hasFDerivAt_iff_isLittleO] at hrad
    rw [hasDerivAt_iff_isLittleO]
    simpa [P, mul_comm] using hrad
  have hP_diffOn : DifferentiableOn ℂ P V := fun w hw ↦
    (hP_hasDeriv w hw).differentiableAt.differentiableWithinAt
  have hP_ana : AnalyticAt ℂ P w₀ := hP_diffOn.analyticAt (hV_open.mem_nhds hw₀V)
  have hP_ne_zero : ∀ᶠ w in 𝓝[≠] w₀, P w ≠ 0 := by
    rcases hP_ana.eventually_eq_zero_or_eventually_ne_zero with hzero | hne
    · exfalso
      have hderiv0 : ∀ᶠ w in 𝓝 w₀, α.complexOneForm.coeff e w = 0 := by
        filter_upwards [hV_open.mem_nhds hw₀V, hzero.eventually_nhds] with w hw hzw
        have h1 : deriv P w = α.complexOneForm.coeff e w := (hP_hasDeriv w hw).deriv
        have h2 : deriv P w = 0 := by
          have heq0 : P =ᶠ[𝓝 w] fun _ ↦ (0 : ℂ) := hzw
          rw [heq0.deriv_eq]; simp
        exact h1.symm.trans h2
      have he_max : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 (ComplexSurface α) :=
        IsManifold.chart_mem_maximalAtlas y₀
      have hana_c : AnalyticAt ℂ (α.complexOneForm.coeff e) w₀ :=
        (α.complexOneForm.holomorphicAt_iff_of_mem_maximalAtlas he_max (mem_chart_source ℂ y₀)).mp
          (α.complexOneForm_holomorphic y₀)
      have hmer_ne : meromorphicOrderAt (α.complexOneForm.coeff e) w₀ ≠ ⊤ := by
        rw [← α.complexOneForm.order_eq_of_mem_maximalAtlas he_max (mem_chart_source ℂ y₀)]
        by_cases hx₀ : x₀ ∈ Set.range p₀
        · obtain ⟨i, rfl⟩ := hx₀
          rw [complexOneForm_order_at_marked hp₀ α i]; exact WithTop.coe_ne_top
        · rw [complexOneForm_order_eq_zero_of_notMem_range α hx₀]; exact WithTop.coe_ne_top
      have hord_top : analyticOrderAt (α.complexOneForm.coeff e) w₀ = ⊤ :=
        analyticOrderAt_eq_top.mpr hderiv0
      rw [hana_c.meromorphicOrderAt_eq, hord_top] at hmer_ne
      exact hmer_ne rfl
    · exact hne
  let ψ : ℂ → ℂ := fun z ↦ e (toComplexSurface α (c.symm z))
  have hmem_z₀ : toComplexSurface α (c.symm z₀) ∈ e.source := by
    have : c.symm z₀ = x₀ := c.left_inv (mem_chart_source ℂ x₀)
    rw [this]; exact mem_chart_source ℂ y₀
  have hUψ_open : IsOpen (c.target ∩ (toComplexSurface α ∘ c.symm) ⁻¹' e.source) :=
    ((toComplexSurface α).continuous.comp_continuousOn c.continuousOn_symm).isOpen_inter_preimage
      c.open_target e.open_source
  have hψ_cont : ContinuousAt ψ z₀ := by
    have hcont : ContinuousOn ψ (c.target ∩ (toComplexSurface α ∘ c.symm) ⁻¹' e.source) :=
      e.continuousOn.comp ((toComplexSurface α).continuous.comp_continuousOn
        (c.continuousOn_symm.mono Set.inter_subset_left)) Set.inter_subset_right
    exact hcont.continuousAt (hUψ_open.mem_nhds ⟨hz₀_tgt, hmem_z₀⟩)
  have hψ_z₀ : ψ z₀ = w₀ := by
    simp [ψ, z₀, c.left_inv (mem_chart_source ℂ x₀), y₀, w₀]
  have hrad_ne : ∀ᶠ z in 𝓝[≠] z₀, radialPrimitive α c z₀ z ≠ 0 := by
    have hmem : ∀ᶠ z in 𝓝 z₀, z ∈ c.target ∧ toComplexSurface α (c.symm z) ∈ e.source :=
      hUψ_open.mem_nhds ⟨hz₀_tgt, hmem_z₀⟩
    have hne_z : ∀ᶠ z in 𝓝[≠] z₀, ψ z ≠ w₀ := by
      filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with z ⟨hzt, hze⟩ hzne
      intro heq
      apply hzne
      have h1 : toComplexSurface α (c.symm z) = y₀ := by
        have := congrArg e.symm heq
        rwa [e.left_inv hze, e.left_inv (mem_chart_source ℂ y₀)] at this
      have h2 : c.symm z = x₀ := (toComplexSurface α).injective h1
      have := congrArg c h2
      rwa [c.right_inv hzt] at this
    have htend : Tendsto ψ (𝓝[≠] z₀) (𝓝[≠] w₀) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hψ_z₀ ▸ hψ_cont.tendsto.mono_left nhdsWithin_le_nhds) hne_z
    have hev_eq : ∀ᶠ z in 𝓝 z₀, P (ψ z) = radialPrimitive α c z₀ z := by
      filter_upwards [hmem] with z ⟨hzt, hze⟩
      simp [P, φ, ψ, e.left_inv hze, c.right_inv hzt]
    filter_upwards [htend.eventually hP_ne_zero, nhdsWithin_le_nhds hev_eq] with z hz heq
    rwa [← heq]
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff_ball] at hrad_ne
  obtain ⟨δ, hδ_pos, hδ⟩ := hrad_ne
  let r₀ : ℝ := min (r_max / 2) (min (r₁ / 2) (δ / 2))
  have hr₀_pos : 0 < r₀ := by positivity
  have hr₀_lt_max : r₀ < r_max := (min_le_left _ _).trans_lt (half_lt_self hr_max)
  have hr₀_lt_r₁ : r₀ < r₁ := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt
    (half_lt_self hr₁_pos)
  have hr₀_lt_δ : r₀ < δ := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt
    (half_lt_self hδ_pos)
  have hcl_sub : Metric.closedBall z₀ r₀ ⊆ c.target :=
    (Metric.closedBall_subset_ball hr₀_lt_r₁).trans hr₁_ball
  have hsph_cont : ContinuousOn (fun z ↦ ‖radialPrimitive α c z₀ z‖) (Metric.sphere z₀ r₀) := by
    have hrad_cont : ContinuousOn (radialPrimitive α c z₀) (Metric.ball z₀ r₁) := fun z hz ↦
      (hasFDerivAt_radialPrimitive α hc hr₁_ball hz).continuousAt.continuousWithinAt
    exact continuous_norm.comp_continuousOn
      (hrad_cont.mono (Metric.sphere_subset_closedBall.trans
        (Metric.closedBall_subset_ball hr₀_lt_r₁)))
  have hsph_ne : (Metric.sphere z₀ r₀).Nonempty :=
    ⟨z₀ + (r₀ : ℂ), by simp [abs_of_pos hr₀_pos]⟩
  obtain ⟨z_min, hz_min_sph, hz_min_le⟩ :=
    (isCompact_sphere z₀ r₀).exists_isMinOn hsph_ne hsph_cont
  have hz_min_ne : radialPrimitive α c z₀ z_min ≠ 0 := by
    refine hδ z_min ?_ ?_
    · rw [Metric.mem_ball, Metric.mem_sphere.mp hz_min_sph]; exact hr₀_lt_δ
    · intro h; rw [h, Metric.mem_sphere, dist_self] at hz_min_sph; linarith
  exact ⟨r₀, hr₀_pos, hr₀_lt_max, hcl_sub, ‖radialPrimitive α c z₀ z_min‖,
    norm_pos_iff.mpr hz_min_ne, fun z hz ↦ hz_min_le hz⟩

/-- For a continuous family `β` of translation structures, the radial primitive centered at `x₀`
is uniformly bounded below on a small sphere around `chartAt ℂ x₀ x₀` for `t` in an open
neighborhood of `t₀`. -/
theorem exists_uniform_radialPrimitive_sphere_pos_of_continuousFamily
    {T : Type*} [TopologicalSpace T] (hp₀ : Function.Injective p₀)
    {β : T → TranslationStructure S₀ p₀ κ} (hβ : TranslationStructure.IsContinuousFamily β)
    (t₀ : T) (x₀ : S₀) {r_max : ℝ} (hr_max : 0 < r_max) :
    let c := chartAt ℂ x₀
    ∃ r₀ > 0, r₀ < r_max ∧ Metric.closedBall (c x₀) r₀ ⊆ c.target ∧
      ∃ U_T : Set T, IsOpen U_T ∧ t₀ ∈ U_T ∧ ∃ R₀ > 0,
        ∀ t ∈ U_T, ∀ z ∈ Metric.sphere (c x₀) r₀, R₀ ≤ ‖radialPrimitive (β t) c (c x₀) z‖ := by
  intro c
  set z₀ : ℂ := c x₀
  have hc : c ∈ atlas ℂ S₀ := chart_mem_atlas ℂ x₀
  obtain ⟨r₀, hr₀_pos, hr₀_lt, hcl_sub, R₁, hR₁_pos, hR₁⟩ :=
    exists_radialPrimitive_sphere_pos hp₀ (β t₀) x₀ hr_max
  obtain ⟨r₁, hr₁_pos, hr₁_ball⟩ : ∃ r₁ > r₀, Metric.ball z₀ r₁ ⊆ c.target := by
    have hcomp : IsCompact (Metric.closedBall z₀ r₀) := isCompact_closedBall z₀ r₀
    obtain ⟨δ, hδ_pos, hδ⟩ := hcomp.exists_thickening_subset_open c.open_target hcl_sub
    refine ⟨r₀ + δ, by linarith, fun z hz ↦ hδ ?_⟩
    rw [Metric.mem_thickening_iff]
    by_cases hle : dist z z₀ ≤ r₀
    · exact ⟨z, hle, by simpa using hδ_pos⟩
    · push Not at hle
      let w : ℂ := z₀ + ((r₀ / dist z z₀ : ℝ) : ℂ) * (z - z₀)
      refine ⟨w, ?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul,
          Complex.norm_real, Real.norm_of_nonneg (div_nonneg hr₀_pos.le dist_nonneg),
          ← dist_eq_norm, div_mul_cancel₀ _ (hr₀_pos.trans hle).ne']
      · rw [dist_eq_norm]
        have hsub : z - w = ((1 - r₀ / dist z z₀ : ℝ) : ℂ) * (z - z₀) := by
          simp only [w, Complex.ofReal_sub, Complex.ofReal_one]; ring
        rw [hsub, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (sub_nonneg.mpr ((div_le_one (hr₀_pos.trans hle)).mpr hle.le)),
          ← dist_eq_norm, sub_mul, one_mul, div_mul_cancel₀ _ (hr₀_pos.trans hle).ne']
        have hz' : dist z z₀ < r₀ + δ := hz
        linarith
  have hjoint := continuousOn_radialPrimitive_of_continuousFamily hβ hc
    (hr₀_pos.trans hr₁_pos) hr₁_ball
  let good : Set (T × ℂ) :=
    Set.univ ×ˢ Metric.ball z₀ r₁ ∩ {p : T × ℂ | R₁ / 2 < ‖radialPrimitive (β p.1) c z₀ p.2‖}
  have hopen_good : IsOpen good := by
    have hnorm : ContinuousOn (fun p : T × ℂ ↦ ‖radialPrimitive (β p.1) c z₀ p.2‖)
        (Set.univ ×ˢ Metric.ball z₀ r₁) :=
      continuous_norm.comp_continuousOn hjoint
    exact hnorm.isOpen_inter_preimage (isOpen_univ.prod Metric.isOpen_ball)
      (isOpen_Ioi (a := R₁ / 2))
  have htube : {t₀} ×ˢ Metric.sphere z₀ r₀ ⊆ good := by
    rintro ⟨t, z⟩ ⟨rfl, hz⟩
    refine ⟨⟨trivial, Metric.sphere_subset_closedBall.trans
      (Metric.closedBall_subset_ball hr₁_pos) hz⟩, ?_⟩
    exact (half_lt_self hR₁_pos).trans_le (hR₁ z hz)
  obtain ⟨U_T, V, hU_T, _, ht₀U, hsphV, hprod⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_sphere z₀ r₀) hopen_good htube
  exact ⟨r₀, hr₀_pos, hr₀_lt, hcl_sub, U_T, hU_T, ht₀U (Set.mem_singleton t₀), R₁ / 2,
    half_pos hR₁_pos, fun t ht z hz ↦ (hprod (Set.mk_mem_prod ht (hsphV hz))).2.le⟩

end SphereLowerBounds

end Dynamics
