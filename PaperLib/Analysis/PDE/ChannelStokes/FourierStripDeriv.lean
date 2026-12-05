module

public import PaperLib.Analysis.PDE.ChannelStokes.FourierStrip
public import TauCeti.Analysis.Distribution.TestFunction.Lp

import PaperLib.Analysis.OrthogonalPolynomials.JacobiHilbertBasis
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv

/-!
# Fourier-Space Weak Derivatives on the Channel Strip

This module relates horizontal and vertical weak derivatives on the channel strip
`S = ℝ × (-1, 1)` to operations on the partial horizontal Fourier transform `stripRealFourierLI`.

## Main Declarations

* `TauCeti.PDE.ChannelStokes.stripRealFourierLI_partXL_ae`: horizontal weak differentiation
  `∂_x u` corresponds almost everywhere to multiplication by `i ξ`.
* `TauCeti.PDE.ChannelStokes.inner_stripRealFourierLI_partYL_ae`: vertical weak differentiation
  pairing identity against `𝓓(Ioo (-1) 1, ℝ)`.
-/

public section
noncomputable section

open MeasureTheory Filter Set TopologicalSpace Complex
open scoped ContDiff Distributions ENNReal FourierTransform InnerProductSpace Topology

namespace TauCeti.PDE.ChannelStokes

open PaperLib.Analysis.PDE.ChannelStokes

private abbrev μY : Measure ℝ := volume.restrict (Ioo (-1 : ℝ) 1)

private abbrev μStrip : Measure (EuclideanSpace ℝ (Fin 2)) :=
  volume.restrict (channelStrip : Set (EuclideanSpace ℝ (Fin 2)))

private abbrev Ioo1 : Opens ℝ := ⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩

private def prodToStripEquiv' : ℝ × ℝ ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
  MeasurableEquiv.finTwoArrow.symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

private theorem prodToStripEquiv'_apply (q : ℝ × ℝ) : prodToStripEquiv' q = pt2D q.1 q.2 := by
  ext i; fin_cases i <;> simp [prodToStripEquiv', pt2D_def]

private theorem measurePreserving_prodToStripEquiv' :
    MeasurePreserving prodToStripEquiv' (volume.prod μY) μStrip := by
  have hmp : MeasurePreserving prodToStripEquiv' (volume.prod volume) volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm.comp
      (volume_preserving_finTwoArrow ℝ).symm
  have hpre : prodToStripEquiv' ⁻¹' (channelStrip : Set (EuclideanSpace ℝ (Fin 2))) =
      univ ×ˢ Ioo (-1 : ℝ) 1 := by
    ext ⟨x, y⟩; simp [prodToStripEquiv'_apply, mem_channelStrip_iff]
  have hprod : (volume.prod μY : Measure (ℝ × ℝ)) =
      (volume.prod volume).restrict (univ ×ˢ Ioo (-1 : ℝ) 1) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [hprod]
  simpa only [hpre] using hmp.restrict_preimage measurableSet_channelStrip

private theorem measurePreserving_prodToStripEquiv'_symm :
    MeasurePreserving prodToStripEquiv'.symm μStrip (volume.prod μY) :=
  measurePreserving_prodToStripEquiv'.symm prodToStripEquiv'

section WeakDerivativesInFourier

/-- Canonical embedding of real-valued test functions `𝓓(Ioo (-1) 1, ℝ)` into
`CrossSectionL2 = L²((-1, 1); ℂ)`. -/
def testCrossToL2 (ψ : 𝓓(⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩, ℝ)) : CrossSectionL2 :=
  (Complex.ofRealCLM.compLpL 2 (volume.restrict (Ioo (-1 : ℝ) 1)))
    (TestFunction.ambientToLp 2 (volume.restrict (Ioo (-1 : ℝ) 1)) ψ)

/-- Definitional unfolding of `testCrossToL2`. -/
@[simp] theorem testCrossToL2_def (ψ : 𝓓(⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩, ℝ)) :
    testCrossToL2 ψ =
      (Complex.ofRealCLM.compLpL 2 (volume.restrict (Ioo (-1 : ℝ) 1)))
        (TestFunction.ambientToLp 2 (volume.restrict (Ioo (-1 : ℝ) 1)) ψ) := by
  unfold testCrossToL2; rfl

/-- Almost-everywhere evaluation formula for `testCrossToL2`. -/
theorem coeFn_testCrossToL2 (ψ : 𝓓(⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩, ℝ)) :
    (testCrossToL2 ψ : ℝ → ℂ) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] fun y ↦ (ψ y : ℂ) := by
  dsimp only [testCrossToL2]
  filter_upwards [Complex.ofRealCLM.coeFn_compLpL (TestFunction.ambientToLp 2 μY ψ),
    TestFunction.coeFn_ambientToLp (p := 2) (ν := μY) ψ] with y h1 h2
  rw [h1, h2]; rfl

private theorem bochnerFourier_deriv_schwartz (φ : SchwartzMap ℝ ℂ) (ξ : ℝ) :
    bochnerFourier (deriv (φ : ℝ → ℂ)) ξ =
      (I * (ξ : ℂ)) * bochnerFourier (φ : ℝ → ℂ) ξ := by
  have hf_diff : Differentiable ℝ (φ : ℝ → ℂ) := (φ.smooth ⊤).differentiable (by simp)
  have hf_int : Integrable (φ : ℝ → ℂ) volume := φ.integrable
  have hdf_int : Integrable (deriv (φ : ℝ → ℂ)) volume := by
    have hcd : deriv (φ : ℝ → ℂ) = (SchwartzMap.derivCLM ℝ ℂ φ : ℝ → ℂ) :=
      (funext (SchwartzMap.derivCLM_apply (𝕜 := ℝ) φ)).symm
    rw [hcd]; exact (SchwartzMap.derivCLM ℝ ℂ φ).integrable
  rw [bochnerFourier_eq_smul_fourier, bochnerFourier_eq_smul_fourier,
    congrFun (Real.fourier_deriv hf_int hf_diff hdf_int) ((2 * Real.pi)⁻¹ • ξ),
    Module.finrank_self ℝ]
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
  simp only [Nat.cast_one, neg_div, Complex.real_smul, smul_eq_mul]
  push_cast
  field_simp [hpi]

private def prodTestToStrip (φ : 𝓓((⊤ : Opens ℝ), ℝ)) (ψ : 𝓓(Ioo1, ℝ)) :
    𝓓(channelStrip, ℝ) where
  toFun p := φ (p 0) * ψ (p 1)
  contDiff' :=
    (φ.contDiff.comp (EuclideanSpace.proj (0 : Fin 2)).contDiff).mul
      (ψ.contDiff.comp (EuclideanSpace.proj (1 : Fin 2)).contDiff)
  hasCompactSupport' := by
    refine HasCompactSupport.of_support_subset_isCompact
      (K := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)) ''
        Set.univ.pi ![tsupport (φ : ℝ → ℝ), tsupport (ψ : ℝ → ℝ)])
      ((isCompact_univ_pi fun i ↦ by
        fin_cases i
        · exact φ.hasCompactSupport
        · exact ψ.hasCompactSupport).image
        (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous) ?_
    intro p hp
    rw [Function.mem_support, mul_ne_zero_iff] at hp
    refine ⟨![p 0, p 1], ?_, ?_⟩
    · simp [Fin.forall_fin_two, subset_tsupport _ (Function.mem_support.2 hp.1),
        subset_tsupport _ (Function.mem_support.2 hp.2)]
    · ext i; fin_cases i <;> rfl
  tsupport_subset' := by
    have hsub : Function.support (fun p : EuclideanSpace ℝ (Fin 2) ↦ φ (p 0) * ψ (p 1)) ⊆
        (EuclideanSpace.proj (1 : Fin 2)) ⁻¹' tsupport (ψ : ℝ → ℝ) := fun p hp ↦ by
      rw [Function.mem_support, mul_ne_zero_iff] at hp
      exact subset_tsupport _ (Function.mem_support.2 hp.2)
    refine (closure_minimal hsub (isClosed_tsupport _ |>.preimage
      (EuclideanSpace.proj (1 : Fin 2)).continuous)).trans fun p hp ↦ ?_
    simpa [mem_channelStrip_iff] using ψ.tsupport_subset hp

private theorem fderiv_prodTestToStrip (φ : 𝓓((⊤ : Opens ℝ), ℝ)) (ψ : 𝓓(Ioo1, ℝ))
    (p : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (prodTestToStrip φ ψ : EuclideanSpace ℝ (Fin 2) → ℝ) p =
      φ (p 0) • (deriv (ψ : ℝ → ℝ) (p 1) • EuclideanSpace.proj (1 : Fin 2)) +
        ψ (p 1) • (deriv (φ : ℝ → ℝ) (p 0) • EuclideanSpace.proj (0 : Fin 2)) := by
  let P₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let P₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have hd0 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ φ (q 0))
      ((deriv (φ : ℝ → ℝ) (p 0)) • P₀) p := by
    simpa [Function.comp_def, P₀] using
      (φ.contDiff.differentiable (by simp) (p 0)).hasDerivAt.comp_hasFDerivAt p P₀.hasFDerivAt
  have hd1 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ ψ (q 1))
      ((deriv (ψ : ℝ → ℝ) (p 1)) • P₁) p := by
    simpa [Function.comp_def, P₁] using
      (ψ.contDiff.differentiable (by simp) (p 1)).hasDerivAt.comp_hasFDerivAt p P₁.hasFDerivAt
  exact (hd0.mul hd1).fderiv

private theorem lineDeriv_prodTestToStrip_eX (φ : 𝓓((⊤ : Opens ℝ), ℝ)) (ψ : 𝓓(Ioo1, ℝ))
    (p : EuclideanSpace ℝ (Fin 2)) :
    _root_.lineDeriv ℝ (prodTestToStrip φ ψ : EuclideanSpace ℝ (Fin 2) → ℝ) p eX =
      deriv (φ : ℝ → ℝ) (p 0) * ψ (p 1) := by
  rw [((prodTestToStrip φ ψ).contDiff.differentiable (by simp) p).lineDeriv_eq_fderiv,
    fderiv_prodTestToStrip]
  simp [eX_zero, eX_one, mul_comm]

private theorem lineDeriv_prodTestToStrip_eY (φ : 𝓓((⊤ : Opens ℝ), ℝ)) (ψ : 𝓓(Ioo1, ℝ))
    (p : EuclideanSpace ℝ (Fin 2)) :
    _root_.lineDeriv ℝ (prodTestToStrip φ ψ : EuclideanSpace ℝ (Fin 2) → ℝ) p eY =
      φ (p 0) * deriv (ψ : ℝ → ℝ) (p 1) := by
  rw [((prodTestToStrip φ ψ).contDiff.differentiable (by simp) p).lineDeriv_eq_fderiv,
    fderiv_prodTestToStrip]
  simp [eY_zero, eY_one]

/-- Plancherel pairing between `stripFourierEquiv U` and a rank-one product `f(x) • g(y)`. -/
theorem inner_stripFourierEquiv_integrableProd
    (U : Lp ℂ 2 (volume.restrict (channelStrip : Set (EuclideanSpace ℝ (Fin 2)))))
    {f : ℝ → ℂ} (hf_int : Integrable f volume) (hf₂ : MemLp f 2 volume)
    (g : CrossSectionL2) :
    ∫ ξ : ℝ, star (bochnerFourier f ξ) * ⟪g, stripFourierEquiv U ξ⟫_ℂ =
      ∫ p, star (f (p 0) * (g : ℝ → ℂ) (p 1)) * (U : EuclideanSpace ℝ (Fin 2) → ℂ) p
        ∂(volume.restrict (channelStrip : Set (EuclideanSpace ℝ (Fin 2)))) := by
  let T : ℝ → CrossSectionL2 := fun x ↦ f x • g
  have hT_int : Integrable T volume := hf_int.smul_const g
  have hT₂ : MemLp T 2 volume :=
    (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) g).comp_memLp' hf₂
  have hbf_T (ξ : ℝ) : bochnerFourier T ξ = bochnerFourier f ξ • g := by
    rw [bochnerFourier_def, bochnerFourier_def]
    dsimp only [T]
    have hsmul : ∫ x : ℝ, Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * I) • (f x • g) =
        (∫ x : ℝ, Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * I) • f x) • g := by
      rw [← integral_smul_const]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      simp [smul_smul]
    have hsc : ((2 * Real.pi) ^ (-(Module.finrank ℝ ℝ : ℝ) / 2) : ℝ) •
        ∫ x : ℝ, Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * I) • (f x • g) =
        ((2 * Real.pi) ^ (-(Module.finrank ℝ ℝ : ℝ) / 2) : ℝ) •
          ((∫ x : ℝ, Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * I) • f x) • g) :=
      congrArg _ hsmul
    exact hsc.trans (smul_assoc _ _ _).symm
  have hplanch := Lp.inner_bochnerPlancherelEquiv (hT₂.toLp T) (stripSectionEquiv U)
  have heq_f : Lp.bochnerPlancherelEquiv ℝ CrossSectionL2 (stripSectionEquiv U) =
      stripFourierEquiv U := by rw [stripFourierEquiv_def]; rfl
  rw [heq_f] at hplanch
  have hL : ⟪Lp.bochnerPlancherelEquiv ℝ CrossSectionL2 (hT₂.toLp T), stripFourierEquiv U⟫_ℂ =
      ∫ ξ : ℝ, star (bochnerFourier f ξ) * ⟪g, stripFourierEquiv U ξ⟫_ℂ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hT_int.coeFn_bochnerPlancherelEquiv_toLp hT₂] with ξ hξ
    rw [hξ, hbf_T, inner_smul_left, Complex.star_def]
  have hR : ⟪hT₂.toLp T, stripSectionEquiv U⟫_ℂ =
      ∫ p, star (f (p 0) * (g : ℝ → ℂ) (p 1)) * (U : EuclideanSpace ℝ (Fin 2) → ℂ) p ∂μStrip := by
    have h1 : ⟪hT₂.toLp T, stripSectionEquiv U⟫_ℂ =
        ∫ x : ℝ, star (f x) * ⟪g, stripSectionEquiv U x⟫_ℂ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hT₂.coeFn_toLp] with x hx
      rw [hx]; dsimp only [T]; rw [inner_smul_left, Complex.star_def]
    rw [h1, inner_stripSectionEquiv_smul U hf₂ g]
  exact hL.symm.trans (hplanch.trans hR)

private theorem strip_test_integral_real_to_complex (χ : 𝓓(channelStrip, ℝ))
    (w : EuclideanSpace ℝ (Fin 2) → ℝ) :
    ∫ p, ((χ : _ → ℝ) p : ℂ) * (w p : ℂ) ∂μStrip =
      (((∫ p, (χ : _ → ℝ) p • w p ∂volume : ℝ) : ℂ)) := by
  have hset : ∫ p, (χ : _ → ℝ) p • w p ∂volume = ∫ p, (χ : _ → ℝ) p • w p ∂μStrip := by
    symm
    exact setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := (channelStrip : Set (EuclideanSpace ℝ (Fin 2)))) fun p hp ↦ by
        rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hp (χ.tsupport_subset hm), zero_smul]
  rw [hset]; simp_rw [smul_eq_mul, ← Complex.ofReal_mul]; exact integral_ofReal

private theorem strip_ibp_prod_complex {u u' : EuclideanSpace ℝ (Fin 2) → ℝ}
    {v : EuclideanSpace ℝ (Fin 2)} (hwd : HasWeakLineDerivOn volume channelStrip u u' v)
    (φ : 𝓓((⊤ : Opens ℝ), ℝ)) (ψ : 𝓓(Ioo1, ℝ)) :
    (∫ p, (φ (p 0) : ℂ) * (ψ (p 1) : ℂ) * (u' p : ℂ) ∂μStrip) +
      ∫ p, ((_root_.lineDeriv ℝ (prodTestToStrip φ ψ : EuclideanSpace ℝ (Fin 2) → ℝ) p v : ℝ) : ℂ) *
        (u p : ℂ) ∂μStrip = 0 := by
  let χ : 𝓓(channelStrip, ℝ) := prodTestToStrip φ ψ
  let dχ : 𝓓(channelStrip, ℝ) := TestFunction.lineDerivCLM ℝ v χ
  have h1 : ∫ p, (φ (p 0) : ℂ) * (ψ (p 1) : ℂ) * (u' p : ℂ) ∂μStrip =
      (((∫ p, (χ : _ → ℝ) p • u' p ∂volume : ℝ) : ℂ)) := by
    rw [← strip_test_integral_real_to_complex χ u']
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    change (φ (p 0) : ℂ) * (ψ (p 1) : ℂ) * (u' p : ℂ) = ((φ (p 0) * ψ (p 1) : ℝ) : ℂ) * (u' p : ℂ)
    rw [Complex.ofReal_mul]
  have h2 : ∫ p, ((_root_.lineDeriv ℝ (χ : _ → ℝ) p v : ℝ) : ℂ) * (u p : ℂ) ∂μStrip =
      (((∫ p, _root_.lineDeriv ℝ (χ : _ → ℝ) p v • u p ∂volume : ℝ) : ℂ)) := by
    have hdχ : (dχ : _ → ℝ) = fun p ↦ _root_.lineDeriv ℝ (χ : _ → ℝ) p v :=
      TestFunction.coe_lineDerivCLM χ v
    simpa only [hdχ] using strip_test_integral_real_to_complex dχ u
  rw [h1, h2, ← Complex.ofReal_add]
  have hibp := hwd.integral_lineDeriv_smul_eq_neg_integral_smul χ
  have h0 : (∫ p, (χ : _ → ℝ) p • u' p ∂volume) +
      ∫ p, _root_.lineDeriv ℝ (χ : _ → ℝ) p v • u p ∂volume = 0 := by linarith
  rw [h0, Complex.ofReal_zero]

private def stripTensorTest (ψ : 𝓓(Ioo1, ℝ)) : SchwartzMap ℝ ℂ →L[ℝ] Lp ℂ 2 μStrip :=
  ((stripSectionEquiv.symm.toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ).comp
    (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (testCrossToL2 ψ)).compLpL 2
      volume).restrictScalars ℝ)).comp
    ((SchwartzMap.toLpCLM ℂ (E := ℝ) (F := ℂ) 2 volume).restrictScalars ℝ)

private theorem coeFn_stripTensorTest (ψ : 𝓓(Ioo1, ℝ)) (Φ : SchwartzMap ℝ ℂ) :
    (stripTensorTest ψ Φ : _ → ℂ) =ᵐ[μStrip] fun p ↦ Φ (p 0) * (ψ (p 1) : ℂ) := by
  have hΦ_lp : MemLp (Φ : ℝ → ℂ) 2 volume := Φ.memLp 2 volume
  have hsmul_lp : MemLp (fun x ↦ Φ x • testCrossToL2 ψ) 2 volume :=
    (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (testCrossToL2 ψ)).comp_memLp' hΦ_lp
  have hto : SchwartzMap.toLpCLM ℂ (E := ℝ) (F := ℂ) 2 volume Φ = hΦ_lp.toLp (Φ : ℝ → ℂ) :=
    Lp.ext ((Φ.coeFn_toLp 2 volume).trans hΦ_lp.coeFn_toLp.symm)
  have hcomp : ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (testCrossToL2 ψ)).compLpL 2
      volume) (hΦ_lp.toLp (Φ : ℝ → ℂ)) = hsmul_lp.toLp (fun x ↦ Φ x • testCrossToL2 ψ) := by
    apply Lp.ext
    filter_upwards [(ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
        (testCrossToL2 ψ)).coeFn_compLpL (hΦ_lp.toLp (Φ : ℝ → ℂ)),
      hΦ_lp.coeFn_toLp, hsmul_lp.coeFn_toLp] with x h1 h2 h3
    rw [h1, h3]; simp [h2]
  have hψ_ae := measurePreserving_prodToStripEquiv'_symm.quasiMeasurePreserving
    |>.tendsto_ae.eventually
    ((Measure.quasiMeasurePreserving_snd (α := ℝ) (μ := volume)).tendsto_ae.eventually
      (coeFn_testCrossToL2 ψ))
  have hval : stripTensorTest ψ Φ = stripSectionEquiv.symm
      (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (testCrossToL2 ψ)).compLpL 2 volume)
        (SchwartzMap.toLpCLM ℂ (E := ℝ) (F := ℂ) 2 volume Φ)) := rfl
  rw [hval, hto, hcomp]
  filter_upwards [stripSectionEquiv_symm_smul hΦ_lp (testCrossToL2 ψ), hψ_ae] with p h1 h2
  have h2' : (testCrossToL2 ψ : ℝ → ℂ) (p 1) = (ψ (p 1) : ℂ) := h2
  rw [h1, h2']

private theorem inner_stripTensorTest (ψ : 𝓓(Ioo1, ℝ)) (Φ : SchwartzMap ℝ ℂ)
    {w : EuclideanSpace ℝ (Fin 2) → ℝ} (hw : MemLp w 2 μStrip) :
    ⟪realStripToComplexLI (hw.toLp w), stripTensorTest ψ Φ⟫_ℂ =
      star (∫ p, star (Φ (p 0)) * (ψ (p 1) : ℂ) * (w p : ℂ) ∂μStrip) := by
  have h : (∫ p, ⟪(realStripToComplexLI (hw.toLp w) : _ → ℂ) p,
        (stripTensorTest ψ Φ : _ → ℂ) p⟫_ℂ ∂μStrip) =
      ∫ p, star (star (Φ (p 0)) * (ψ (p 1) : ℂ) * (w p : ℂ)) ∂μStrip := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_realStripToComplexLI (hw.toLp w), hw.coeFn_toLp,
      coeFn_stripTensorTest ψ Φ] with p h1 h2 h3
    rw [RCLike.inner_apply', h1, h2, h3]
    simp only [Complex.star_def, map_mul, Complex.conj_ofReal, Complex.conj_conj]; ring
  rw [L2.inner_def, h]
  simp_rw [Complex.star_def, integral_conj]

private noncomputable def schwartzProjTest (L : ℂ →L[ℝ] ℝ) (Θ : SchwartzMap ℝ ℂ)
    (hΘc : HasCompactSupport (Θ : ℝ → ℂ)) : 𝓓((⊤ : Opens ℝ), ℝ) where
  toFun x := L (Θ x)
  contDiff' := L.contDiff.comp (Θ.smooth ⊤)
  hasCompactSupport' := hΘc.comp_left (map_zero L)
  tsupport_subset' := subset_univ _

private theorem integral_star_schwartz_mul_strip
    {w : EuclideanSpace ℝ (Fin 2) → ℝ} (hw : MemLp w 2 μStrip)
    (Θ : SchwartzMap ℝ ℂ) (hΘc : HasCompactSupport (Θ : ℝ → ℂ)) (ψ : 𝓓(Ioo1, ℝ)) :
    ∫ p, star (Θ (p 0)) * (ψ (p 1) : ℂ) * (w p : ℂ) ∂μStrip =
      (∫ p, ((schwartzProjTest Complex.reCLM Θ hΘc) (p 0) : ℂ) * (ψ (p 1) : ℂ) * (w p : ℂ)
          ∂μStrip) -
        I * ∫ p, ((schwartzProjTest Complex.imCLM Θ hΘc) (p 0) : ℂ) * (ψ (p 1) : ℂ) * (w p : ℂ)
          ∂μStrip := by
  let φre := schwartzProjTest Complex.reCLM Θ hΘc
  let φim := schwartzProjTest Complex.imCLM Θ hΘc
  have hint {h : ℝ → ℝ} (hh : MemLp (fun x ↦ (h x : ℂ)) 2 volume) :
      Integrable (fun p ↦ (h (p 0) : ℂ) * (ψ (p 1) : ℂ) * (w p : ℂ)) μStrip := by
    let L0 : Lp ℂ 2 μStrip := stripSectionEquiv.symm
      (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (testCrossToL2 ψ)).comp_memLp'
        hh).toLp (fun x ↦ (h x : ℂ) • testCrossToL2 ψ))
    have hψ_ae := measurePreserving_prodToStripEquiv'_symm.quasiMeasurePreserving
      |>.tendsto_ae.eventually
      ((Measure.quasiMeasurePreserving_snd (α := ℝ) (μ := volume)).tendsto_ae.eventually
        (coeFn_testCrossToL2 ψ))
    have hη : MemLp (fun p ↦ (h (p 0) : ℂ) * (ψ (p 1) : ℂ)) 2 μStrip := by
      refine (Lp.memLp L0).ae_eq ?_
      filter_upwards [stripSectionEquiv_symm_smul hh (testCrossToL2 ψ), hψ_ae] with p h1 h2
      have h2' : (testCrossToL2 ψ : ℝ → ℂ) (p 1) = (ψ (p 1) : ℂ) := h2
      rw [h1, h2']
    exact hη.integrable_mul hw.ofReal
  have hre_lp : MemLp (fun x ↦ (φre x : ℂ)) 2 volume :=
    (φre.continuous.memLp_of_hasCompactSupport φre.hasCompactSupport).ofReal
  have him_lp : MemLp (fun x ↦ (φim x : ℂ)) 2 volume :=
    (φim.continuous.memLp_of_hasCompactSupport φim.hasCompactSupport).ofReal
  rw [← integral_const_mul, ← integral_sub (hint hre_lp) ((hint him_lp).const_mul I)]
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  have hdec : star (Θ (p 0)) = (φre (p 0) : ℂ) - I * (φim (p 0) : ℂ) := by
    conv_lhs => rw [← Complex.re_add_im (Θ (p 0))]
    simp only [Complex.star_def, map_add, map_mul, Complex.conj_I, Complex.conj_ofReal]
    change ((Θ (p 0)).re : ℂ) + ((Θ (p 0)).im : ℂ) * (-I) =
      ((Θ (p 0)).re : ℂ) - I * ((Θ (p 0)).im : ℂ)
    ring
  dsimp only; rw [hdec]; ring

private theorem strip_ibp_eX_schwartz {u u' : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : MemLp u 2 μStrip) (hu' : MemLp u' 2 μStrip)
    (hwd : HasWeakLineDerivOn volume channelStrip u u' eX)
    (Φ : SchwartzMap ℝ ℂ) (ψ : 𝓓(Ioo1, ℝ)) :
    (∫ p, star (Φ (p 0)) * (ψ (p 1) : ℂ) * (u' p : ℂ) ∂μStrip) +
      ∫ p, star (deriv (Φ : ℝ → ℂ) (p 0)) * (ψ (p 1) : ℂ) * (u p : ℂ) ∂μStrip = 0 := by
  let L : SchwartzMap ℝ ℂ →L[ℝ] ℂ :=
    ((innerSL ℂ (realStripToComplexLI (hu'.toLp u'))).restrictScalars ℝ).comp
      (stripTensorTest ψ) +
    ((innerSL ℂ (realStripToComplexLI (hu.toLp u))).restrictScalars ℝ).comp
      ((stripTensorTest ψ).comp (SchwartzMap.derivCLM ℝ ℂ))
  have hL_eval (Θ : SchwartzMap ℝ ℂ) : L Θ =
      star ((∫ p, star (Θ (p 0)) * (ψ (p 1) : ℂ) * (u' p : ℂ) ∂μStrip) +
        ∫ p, star (deriv (Θ : ℝ → ℂ) (p 0)) * (ψ (p 1) : ℂ) * (u p : ℂ) ∂μStrip) := by
    have hd : deriv (Θ : ℝ → ℂ) = (SchwartzMap.derivCLM ℝ ℂ Θ : ℝ → ℂ) :=
      (funext (SchwartzMap.derivCLM_apply (𝕜 := ℝ) Θ)).symm
    change ⟪realStripToComplexLI (hu'.toLp u'), stripTensorTest ψ Θ⟫_ℂ +
      ⟪realStripToComplexLI (hu.toLp u), stripTensorTest ψ (SchwartzMap.derivCLM ℝ ℂ Θ)⟫_ℂ = _
    rw [inner_stripTensorTest ψ Θ hu', inner_stripTensorTest ψ (SchwartzMap.derivCLM ℝ ℂ Θ) hu,
      ← star_add]
    simp_rw [hd]
  have hL_zero : L Φ = 0 := by
    refine closure_minimal (s := {Θ : SchwartzMap ℝ ℂ | HasCompactSupport (Θ : ℝ → ℂ)})
      (fun Θ hΘc ↦ ?_) (isClosed_eq L.continuous continuous_const)
      (SchwartzMap.dense_hasCompactSupport Φ)
    rw [Set.mem_ofPred_eq, hL_eval]
    have hd : (SchwartzMap.derivCLM ℝ ℂ Θ : ℝ → ℂ) = deriv (Θ : ℝ → ℂ) :=
      funext (SchwartzMap.derivCLM_apply (𝕜 := ℝ) Θ)
    have hdc : HasCompactSupport (SchwartzMap.derivCLM ℝ ℂ Θ : ℝ → ℂ) := hd ▸ hΘc.deriv
    have hproj_deriv (P : ℂ →L[ℝ] ℝ) (x : ℝ) :
        schwartzProjTest P (SchwartzMap.derivCLM ℝ ℂ Θ) hdc x =
          deriv (schwartzProjTest P Θ hΘc : ℝ → ℝ) x := by
      have hdf := ((Θ.smooth ⊤).differentiable (by simp) x).hasDerivAt
      change P ((SchwartzMap.derivCLM ℝ ℂ Θ : ℝ → ℂ) x) = _
      rw [SchwartzMap.derivCLM_apply]
      exact ((P.hasFDerivAt.comp_hasDerivAt x hdf).deriv).symm
    have he1 := integral_star_schwartz_mul_strip hu' Θ hΘc ψ
    have he2 := integral_star_schwartz_mul_strip hu (SchwartzMap.derivCLM ℝ ℂ Θ) hdc ψ
    simp_rw [hd, hproj_deriv] at he2
    have h0 (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
        (∫ p, (φ (p 0) : ℂ) * (ψ (p 1) : ℂ) * (u' p : ℂ) ∂μStrip) +
          ∫ p, ((deriv (φ : ℝ → ℝ) (p 0) : ℝ) : ℂ) * (ψ (p 1) : ℂ) * (u p : ℂ) ∂μStrip = 0 := by
      simpa only [lineDeriv_prodTestToStrip_eX, Complex.ofReal_mul, mul_assoc] using
        strip_ibp_prod_complex hwd φ ψ
    have h0_re := h0 (schwartzProjTest Complex.reCLM Θ hΘc)
    have h0_im := h0 (schwartzProjTest Complex.imCLM Θ hΘc)
    rw [he1, he2, show ((∫ p, (schwartzProjTest Complex.reCLM Θ hΘc (p 0) : ℂ) * (ψ (p 1) : ℂ) *
        (u' p : ℂ) ∂μStrip) - I * ∫ p, (schwartzProjTest Complex.imCLM Θ hΘc (p 0) : ℂ) *
        (ψ (p 1) : ℂ) * (u' p : ℂ) ∂μStrip) + ((∫ p, ((deriv (schwartzProjTest Complex.reCLM
        Θ hΘc : ℝ → ℝ) (p 0) : ℝ) : ℂ) * (ψ (p 1) : ℂ) * (u p : ℂ) ∂μStrip) - I * ∫ p, ((deriv
        (schwartzProjTest Complex.imCLM Θ hΘc : ℝ → ℝ) (p 0) : ℝ) : ℂ) * (ψ (p 1) : ℂ) *
        (u p : ℂ) ∂μStrip) = 0 by linear_combination h0_re - I * h0_im, star_zero]
  exact star_eq_zero.1 (hL_eval Φ ▸ hL_zero)

private theorem strip_ibp_eY_schwartz {u u' : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : MemLp u 2 μStrip) (hu' : MemLp u' 2 μStrip)
    (hwd : HasWeakLineDerivOn volume channelStrip u u' eY)
    (Φ : SchwartzMap ℝ ℂ) (ψ : 𝓓(Ioo1, ℝ)) :
    (∫ p, star (Φ (p 0)) * (ψ (p 1) : ℂ) * (u' p : ℂ) ∂μStrip) +
      ∫ p, star (Φ (p 0)) * ((deriv (ψ : ℝ → ℝ) (p 1) : ℝ) : ℂ) * (u p : ℂ) ∂μStrip = 0 := by
  let dψ : 𝓓(Ioo1, ℝ) := TestFunction.lineDerivCLM ℝ 1 ψ
  have hdψ (y : ℝ) : (dψ : ℝ → ℝ) y = deriv (ψ : ℝ → ℝ) y := by
    rw [TestFunction.coe_lineDerivCLM]
    dsimp only
    rw [(ψ.contDiff.differentiable (by simp) y).lineDeriv_eq_fderiv, fderiv_apply_one_eq_deriv]
  let L : SchwartzMap ℝ ℂ →L[ℝ] ℂ :=
    ((innerSL ℂ (realStripToComplexLI (hu'.toLp u'))).restrictScalars ℝ).comp
      (stripTensorTest ψ) +
    ((innerSL ℂ (realStripToComplexLI (hu.toLp u))).restrictScalars ℝ).comp
      (stripTensorTest dψ)
  have hL_eval (Θ : SchwartzMap ℝ ℂ) : L Θ =
      star ((∫ p, star (Θ (p 0)) * (ψ (p 1) : ℂ) * (u' p : ℂ) ∂μStrip) +
        ∫ p, star (Θ (p 0)) * ((deriv (ψ : ℝ → ℝ) (p 1) : ℝ) : ℂ) * (u p : ℂ) ∂μStrip) := by
    change ⟪realStripToComplexLI (hu'.toLp u'), stripTensorTest ψ Θ⟫_ℂ +
      ⟪realStripToComplexLI (hu.toLp u), stripTensorTest dψ Θ⟫_ℂ = _
    rw [inner_stripTensorTest ψ Θ hu', inner_stripTensorTest dψ Θ hu, ← star_add]
    simp_rw [hdψ]
  have hL_zero : L Φ = 0 := by
    refine closure_minimal (s := {Θ : SchwartzMap ℝ ℂ | HasCompactSupport (Θ : ℝ → ℂ)})
      (fun Θ hΘc ↦ ?_) (isClosed_eq L.continuous continuous_const)
      (SchwartzMap.dense_hasCompactSupport Φ)
    rw [Set.mem_ofPred_eq, hL_eval]
    have he1 := integral_star_schwartz_mul_strip hu' Θ hΘc ψ
    have he2 := integral_star_schwartz_mul_strip hu Θ hΘc dψ
    simp_rw [hdψ] at he2
    have h0 (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
        (∫ p, (φ (p 0) : ℂ) * (ψ (p 1) : ℂ) * (u' p : ℂ) ∂μStrip) +
          ∫ p, (φ (p 0) : ℂ) * ((deriv (ψ : ℝ → ℝ) (p 1) : ℝ) : ℂ) * (u p : ℂ) ∂μStrip = 0 := by
      simpa only [lineDeriv_prodTestToStrip_eY, Complex.ofReal_mul, mul_assoc] using
        strip_ibp_prod_complex hwd φ ψ
    have h0_re := h0 (schwartzProjTest Complex.reCLM Θ hΘc)
    have h0_im := h0 (schwartzProjTest Complex.imCLM Θ hΘc)
    rw [he1, he2, show ((∫ p, (schwartzProjTest Complex.reCLM Θ hΘc (p 0) : ℂ) * (ψ (p 1) : ℂ) *
        (u' p : ℂ) ∂μStrip) - I * ∫ p, (schwartzProjTest Complex.imCLM Θ hΘc (p 0) : ℂ) *
        (ψ (p 1) : ℂ) * (u' p : ℂ) ∂μStrip) + ((∫ p, (schwartzProjTest Complex.reCLM Θ hΘc
        (p 0) : ℂ) * ((deriv (ψ : ℝ → ℝ) (p 1) : ℝ) : ℂ) * (u p : ℂ) ∂μStrip) - I * ∫ p,
        (schwartzProjTest Complex.imCLM Θ hΘc (p 0) : ℂ) * ((deriv (ψ : ℝ → ℝ) (p 1) : ℝ) : ℂ) *
        (u p : ℂ) ∂μStrip) = 0 by linear_combination h0_re - I * h0_im, star_zero]
  exact star_eq_zero.1 (hL_eval Φ ▸ hL_zero)

/-- A locally integrable function `H : ℝ → ℂ` orthogonal to all Schwartz Bochner–Fourier transforms
vanishes almost everywhere. -/
theorem ae_eq_zero_of_forall_schwartz_bochnerFourier_mul_eq_zero
    {H : ℝ → ℂ} (hH_loc : LocallyIntegrable H volume)
    (htest : ∀ Φ : SchwartzMap ℝ ℂ,
      ∫ ξ : ℝ, star (bochnerFourier (Φ : ℝ → ℂ) ξ) * H ξ = 0) :
    H =ᵐ[volume] 0 := by
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hH_loc fun χ hχ_diff hχ_supp ↦ ?_
  let η : ℝ → ℂ := fun ξ ↦ (χ ξ : ℂ)
  have hη_diff : ContDiff ℝ ∞ η := Complex.ofRealCLM.contDiff.comp hχ_diff
  have hη_supp : HasCompactSupport η := hχ_supp.comp_left Complex.ofReal_zero
  let Ψ : SchwartzMap ℝ ℂ := hη_supp.toSchwartzMap hη_diff
  have hΨ_coe (ξ : ℝ) : (Ψ : ℝ → ℂ) ξ = (χ ξ : ℂ) :=
    HasCompactSupport.toSchwartzMap_toFun hη_supp hη_diff ξ
  let c : ℝ := (2 * Real.pi) ^ (-(1 : ℝ) / 2)
  let c_neg : ℝ := -(2 * Real.pi)⁻¹
  have hc_neg : c_neg ≠ 0 := neg_ne_zero.2 (inv_ne_zero (by positivity))
  let linEquiv : ℝ ≃L[ℝ] ℝ :=
    { toFun := fun x ↦ c_neg * x
      invFun := fun x ↦ c_neg⁻¹ * x
      left_inv := fun x ↦ by field_simp [hc_neg]
      right_inv := fun x ↦ by field_simp [hc_neg]
      map_add' := fun x y ↦ mul_add _ _ _
      map_smul' := fun r x ↦ by simp only [RingHom.id_apply, smul_eq_mul]; ring
      continuous_toFun := continuous_const.mul continuous_id
      continuous_invFun := continuous_const.mul continuous_id }
  let Φ : SchwartzMap ℝ ℂ :=
    c • SchwartzMap.compCLMOfContinuousLinearEquiv ℂ linEquiv (𝓕 Ψ)
  have hΦ_coe (x : ℝ) : (Φ : ℝ → ℂ) x = bochnerFourier (Ψ : ℝ → ℂ) (-x) := by
    change c • ((𝓕 Ψ : SchwartzMap ℝ ℂ) : ℝ → ℂ) (c_neg * x) = _
    rw [bochnerFourier_eq_smul_fourier, Module.finrank_self ℝ]
    simp only [Nat.cast_one, neg_div, SchwartzMap.fourier_coe, Complex.real_smul, smul_eq_mul,
      c, c_neg, neg_mul]
    rw [mul_neg]
  have hbf_Φ (ξ : ℝ) : bochnerFourier (Φ : ℝ → ℂ) ξ = (χ ξ : ℂ) := by
    have hfun : (Φ : ℝ → ℂ) = fun x : ℝ ↦ bochnerFourier (Ψ : ℝ → ℂ) (-x) := funext hΦ_coe
    rw [hfun, Lp.bochnerFourier_bochnerFourier_neg_schwartz Ψ ξ, hΨ_coe]
  rw [← htest Φ]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  dsimp only; rw [hbf_Φ, Complex.star_def, Complex.conj_ofReal, Complex.real_smul]

/-- Inner product against `testCrossToL2 ψ` as an interval integral on `(-1, 1)`. -/
theorem inner_testCrossToL2 (ψ : 𝓓(⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩, ℝ)) (F : CrossSectionL2) :
    ⟪testCrossToL2 ψ, F⟫_ℂ = ∫ y in (-1 : ℝ)..1, (ψ y : ℂ) * (F : ℝ → ℂ) y := by
  rw [L2.inner_def, intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_testCrossToL2 ψ] with y hy
  rw [RCLike.inner_apply', hy, Complex.conj_ofReal]

private theorem denseRange_ambientToLp_Ioo :
    DenseRange (TestFunction.ambientToLp 2 μY : 𝓓(Ioo1, ℝ) →L[ℝ] Lp ℝ 2 μY) := by
  let T : 𝓓(Ioo1, ℝ) →L[ℝ] Lp ℝ 2 μY := TestFunction.ambientToLp 2 μY
  have htop : (LinearMap.range T.toLinearMap).topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro h hh
    apply Lp.ext
    have hloc : LocallyIntegrableOn (h : ℝ → ℝ) (Ioo1 : Set ℝ) volume := by
      have : IsFiniteMeasure μY := ⟨by simp [μY, Real.volume_Ioo]⟩
      have hi : IntegrableOn (h : ℝ → ℝ) (Ioo1 : Set ℝ) volume := (Lp.memLp h).integrable one_le_two
      exact hi.locallyIntegrableOn
    have hae : ∀ᵐ y ∂(volume.restrict (Ioo1 : Set ℝ)), (h : ℝ → ℝ) y = 0 := by
      rw [ae_restrict_iff' Ioo1.isOpen.measurableSet]
      refine Ioo1.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc fun g hg hgc hgs ↦ ?_
      let ψ : 𝓓(Ioo1, ℝ) := ⟨g, hg, hgc, hgs⟩
      have h0 : ⟪T ψ, h⟫_ℝ = 0 := (Submodule.mem_orthogonal _ h).1 hh (T ψ) ⟨ψ, rfl⟩
      rw [L2.inner_def] at h0
      have heq : ∫ y, g y • (h : ℝ → ℝ) y ∂volume = ∫ y, (T ψ : ℝ → ℝ) y * (h : ℝ → ℝ) y ∂μY := by
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (Ioo1 : Set ℝ)) fun y hy ↦ by
          rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hy (hgs hm), zero_smul]]
        refine integral_congr_ae ?_
        filter_upwards [TestFunction.coeFn_ambientToLp (p := 2) (ν := μY) ψ] with y hy
        have hy' : (T ψ : ℝ → ℝ) y = ψ y := hy
        rw [hy', smul_eq_mul]; rfl
      rw [heq]
      simpa only [RCLike.inner_apply', conj_trivial, mul_comm] using h0
    filter_upwards [hae, Lp.coeFn_zero ℝ 2 μY] with y h1 h2
    exact h1.trans h2.symm
  intro u; have hu : u ∈ (⊤ : Submodule ℝ (Lp ℝ 2 μY)) := Submodule.mem_top; rwa [← htop] at hu

/-- Any continuous function `ℝ → E` belongs to `L²((-1, 1); E)`. -/
theorem memLp_continuous_on_Ioo {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (hf : Continuous f) : MemLp f 2 (volume.restrict (Ioo (-1 : ℝ) 1)) := by
  have : IsFiniteMeasure μY := ⟨by simp [μY, Real.volume_Ioo]⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable C
    ((ae_restrict_iff' measurableSet_Ioo).2 (.of_forall fun y hy ↦ hC y (Ioo_subset_Icc_self hy)))

/-- A family `F : ℝ → CrossSectionL2` orthogonal a.e. to every `testCrossToL2 ψ` vanishes a.e. -/
theorem ae_eq_zero_of_inner_testCrossToL2_ae_zero {F : ℝ → CrossSectionL2}
    (hpair : ∀ ψ : 𝓓(⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩, ℝ),
      ∀ᵐ ξ : ℝ ∂volume, ⟪testCrossToL2 ψ, F ξ⟫_ℂ = 0) :
    ∀ᵐ ξ : ℝ ∂volume, F ξ = 0 := by
  let polyLp (n : ℕ) : Lp ℝ 2 μY :=
    (memLp_continuous_on_Ioo (Polynomial.jacobiPoly ℝ 0 0 n).continuous).toLp _
  have happrox : ∀ n k : ℕ, ∃ ψ : 𝓓(Ioo1, ℝ),
      ‖polyLp n - TestFunction.ambientToLp 2 μY ψ‖ < (1 : ℝ) / (k + 1) := by
    intro n k
    have hmem : polyLp n ∈ closure (range (TestFunction.ambientToLp 2 μY :
        𝓓(Ioo1, ℝ) →L[ℝ] Lp ℝ 2 μY)) := denseRange_ambientToLp_Ioo (polyLp n)
    rw [Metric.mem_closure_range_iff] at hmem
    obtain ⟨ψ, hψ⟩ := hmem ((1 : ℝ) / (k + 1)) (by positivity)
    exact ⟨ψ, by simpa only [dist_eq_norm] using hψ⟩
  let ψFam : ℕ × ℕ → 𝓓(Ioo1, ℝ) := fun p ↦ (happrox p.1 p.2).choose
  have hall : ∀ᵐ ξ : ℝ ∂volume, ∀ p : ℕ × ℕ, ⟪testCrossToL2 (ψFam p), F ξ⟫_ℂ = 0 :=
    ae_all_iff.2 fun p ↦ hpair (ψFam p)
  filter_upwards [hall] with ξ hξ
  have hpoly_zero (n : ℕ) :
      ∫ y in (-1 : ℝ)..1,
        (F ξ : ℝ → ℂ) y * (((Polynomial.jacobiPoly ℝ 0 0 n).eval y : ℝ) : ℂ) = 0 := by
    let mapR : Lp ℝ 2 μY →L[ℝ] CrossSectionL2 := Complex.ofRealCLM.compLpL 2 μY
    have hlim : Tendsto (fun k : ℕ ↦ ⟪testCrossToL2 (ψFam (n, k)), F ξ⟫_ℂ) atTop
        (𝓝 ⟪mapR (polyLp n), F ξ⟫_ℂ) := by
      have ht : Tendsto (fun k : ℕ ↦ TestFunction.ambientToLp 2 μY (ψFam (n, k))) atTop
          (𝓝 (polyLp n)) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
        refine ⟨N, fun k hk ↦ ?_⟩
        rw [dist_comm, dist_eq_norm]
        exact ((happrox n k).choose_spec).trans_le
          ((one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hk)).trans
            hN.le)
      exact ((continuous_inner.comp (mapR.continuous.prodMk continuous_const)).tendsto
        (polyLp n)).comp ht
    have h0 : ⟪mapR (polyLp n), F ξ⟫_ℂ = 0 :=
      tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun k ↦ (hξ (n, k)).symm)
    symm
    rw [← h0, L2.inner_def, intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    have hp_ae := (memLp_continuous_on_Ioo (Polynomial.jacobiPoly ℝ 0 0 n).continuous).coeFn_toLp
    filter_upwards [Complex.ofRealCLM.coeFn_compLpL (polyLp n), hp_ae] with y h1 h2
    have h1' : (mapR (polyLp n) : ℝ → ℂ) y = ((polyLp n : ℝ → ℝ) y : ℂ) := h1
    have h2' : (polyLp n : ℝ → ℝ) y = (Polynomial.jacobiPoly ℝ 0 0 n).eval y := h2
    rw [RCLike.inner_apply', h1', h2', Complex.conj_ofReal, mul_comm]
  have hf_int : ∀ n : ℕ, IntervalIntegrable
      (fun y : ℝ ↦ (F ξ : ℝ → ℂ) y * (((Polynomial.jacobiPoly ℝ 0 0 n).eval y : ℝ) : ℂ))
      volume (-1) 1 := fun n ↦ by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)]
    exact (Lp.memLp (F ξ)).integrable_mul (memLp_continuous_on_Ioo
      (Complex.continuous_ofReal.comp (Polynomial.jacobiPoly ℝ 0 0 n).continuous))
  have hcomp_zero {f : ℂ → ℝ} (hf_cont : Continuous f) (hbound : ∀ z : ℂ, |f z| ≤ ‖z‖)
      (hint_f : ∀ n : ℕ, ∫ y in (-1 : ℝ)..1,
        f ((F ξ : ℝ → ℂ) y) * (Polynomial.jacobiPoly ℝ 0 0 n).eval y = 0) :
      (fun y ↦ f ((F ξ : ℝ → ℂ) y)) =ᵐ[μY] 0 := by
    have hm : MemLp (fun y ↦ f ((F ξ : ℝ → ℂ) y)) 2 (Polynomial.jacobiMeasure 0 0) := by
      have haesm := hf_cont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (F ξ))
      rw [Polynomial.memLp_two_jacobiMeasure_iff 0 0 haesm]
      have hsq : IntegrableOn (fun y : ℝ ↦ ‖(F ξ : ℝ → ℂ) y‖ ^ 2) (Ioo (-1 : ℝ) 1) volume :=
        (Lp.memLp (F ξ)).integrable_norm_pow two_ne_zero
      have hw1 : (fun y ↦ Polynomial.jacobiWeight 0 0 y * f ((F ξ : ℝ → ℂ) y) ^ 2) =
          fun y ↦ f ((F ξ : ℝ → ℂ) y) ^ 2 := by ext y; simp [Polynomial.jacobiWeight_def]
      rw [hw1]
      refine hsq.mono' (haesm.pow 2) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with y _
      rw [Real.norm_eq_abs, abs_sq, ← sq_abs (f _)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hbound _) 2
    exact Polynomial.ae_eq_zero_on_Ioo_of_forall_intervalIntegral_jacobiPoly_mul_eq_zero
      (by norm_num : (-1 : ℝ) < 0) (by norm_num : (-1 : ℝ) < 0) hm fun n ↦ by
        simpa [Polynomial.jacobiWeight_def] using hint_f n
  have hproj (P : ℂ →L[ℝ] ℝ) (hPbd : ∀ z : ℂ, |P z| ≤ ‖z‖) :
      (fun y ↦ P ((F ξ : ℝ → ℂ) y)) =ᵐ[μY] 0 := hcomp_zero P.continuous hPbd fun n ↦ by
    have hc := congrArg P (hpoly_zero n)
    rw [map_zero, ← P.intervalIntegral_comp_comm (hf_int n)] at hc
    exact (intervalIntegral.integral_congr fun y _ ↦ by
      rw [mul_comm, ← Complex.real_smul, P.map_smul, smul_eq_mul, mul_comm]).symm.trans hc
  apply Lp.ext
  filter_upwards [hproj Complex.reCLM Complex.abs_re_le_norm,
    hproj Complex.imCLM Complex.abs_im_le_norm, Lp.coeFn_zero ℂ 2 μY] with y hre him hz
  simp only [Complex.reCLM_apply, Complex.imCLM_apply] at hre him
  rw [hz, Pi.zero_apply, ← Complex.re_add_im ((F ξ : ℝ → ℂ) y), hre, him]; simp

private theorem locallyIntegrable_inner_stripFourierEquiv (U : Lp ℂ 2 μStrip) (ψ : 𝓓(Ioo1, ℝ)) :
    LocallyIntegrable (fun ξ : ℝ ↦ ⟪testCrossToL2 ψ, stripFourierEquiv U ξ⟫_ℂ) volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  exact (((innerSL ℂ (testCrossToL2 ψ)).comp_memLp'
    (Lp.memLp (stripFourierEquiv U))).mono_measure Measure.restrict_le_self).integrable one_le_two

private theorem integral_bochnerFourier_star_inner_stripFourierEquiv
    (w : Lp ℝ 2 μStrip) (Φ : SchwartzMap ℝ ℂ) (ψ : 𝓓(Ioo1, ℝ)) :
    ∫ ξ : ℝ, star (bochnerFourier (Φ : ℝ → ℂ) ξ) *
        ⟪testCrossToL2 ψ, stripFourierEquiv (realStripToComplexLI w) ξ⟫_ℂ =
      ∫ p, star (Φ (p 0)) * (ψ (p 1) : ℂ) * ((w : _ → ℝ) p : ℂ) ∂μStrip := by
  rw [inner_stripFourierEquiv_integrableProd (realStripToComplexLI w) Φ.integrable
    (Φ.memLp 2 volume) (testCrossToL2 ψ)]
  have hψ_ae := measurePreserving_prodToStripEquiv'_symm.quasiMeasurePreserving
    |>.tendsto_ae.eventually
    ((Measure.quasiMeasurePreserving_snd (α := ℝ) (μ := volume)).tendsto_ae.eventually
      (coeFn_testCrossToL2 ψ))
  refine integral_congr_ae ?_
  filter_upwards [hψ_ae, coeFn_realStripToComplexLI w] with p h1 h2
  have h1' : (testCrossToL2 ψ : ℝ → ℂ) (p 1) = (ψ (p 1) : ℂ) := h1
  have h2' : (realStripToComplexLI w : _ → ℂ) p = ((w : _ → ℝ) p : ℂ) := h2
  rw [h1', h2', star_mul', Complex.star_def, Complex.conj_ofReal]

/-- Horizontal weak differentiation becomes multiplication by `i ξ` under `stripRealFourierLI`:
for every `u ∈ W^{k+1, 2}(S)`,
`stripRealFourierLI (Wkp.value k (partXL k u)) ξ =`
`(I * ξ) • stripRealFourierLI (Wkp.value (k+1) u) ξ` for almost every `ξ ∈ ℝ`. -/
theorem stripRealFourierLI_partXL_ae (k : ℕ) (u : Wkp volume channelStrip 2 (k + 1)) :
    ∀ᵐ ξ : ℝ ∂volume,
      stripRealFourierLI (Wkp.value k (partXL k u)) ξ =
        (I * (ξ : ℂ)) • stripRealFourierLI (Wkp.value (k + 1) u) ξ := by
  let U : Lp ℂ 2 μStrip := realStripToComplexLI (Wkp.value (k + 1) u)
  let dU : Lp ℂ 2 μStrip := realStripToComplexLI (Wkp.value k (partXL k u))
  have hwd : HasWeakLineDerivOn volume channelStrip (Wkp.value (k + 1) u)
      (Wkp.value k (partXL k u)) eX := by
    rw [partXL_def]; exact hasWeakLineDerivOn_wkpLineDerivL eX k u
  have hpair_zero : ∀ ψ : 𝓓(Ioo1, ℝ), ∀ᵐ ξ : ℝ ∂volume,
      ⟪testCrossToL2 ψ, stripFourierEquiv dU ξ - (I * (ξ : ℂ)) • stripFourierEquiv U ξ⟫_ℂ = 0 := by
    intro ψ
    let H : ℝ → ℂ := fun ξ ↦
      ⟪testCrossToL2 ψ, stripFourierEquiv dU ξ - (I * (ξ : ℂ)) • stripFourierEquiv U ξ⟫_ℂ
    have hH_loc : LocallyIntegrable H volume := by
      rw [locallyIntegrable_iff]
      intro K hK
      have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
      obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
        (continuous_const.mul Complex.continuous_ofReal).continuousOn
      have hxi : MemLp (fun ξ : ℝ ↦ I * (ξ : ℂ)) 2 (volume.restrict K) :=
        MemLp.of_bound (continuous_const.mul Complex.continuous_ofReal).aestronglyMeasurable C
          ((ae_restrict_iff' hK.measurableSet).2 (.of_forall hC))
      have h1 : IntegrableOn (fun ξ : ℝ ↦ ⟪testCrossToL2 ψ, stripFourierEquiv dU ξ⟫_ℂ) K volume :=
        (((innerSL ℂ (testCrossToL2 ψ)).comp_memLp'
          (Lp.memLp (stripFourierEquiv dU))).mono_measure Measure.restrict_le_self).integrable
          one_le_two
      have h2 : IntegrableOn (fun ξ : ℝ ↦ (I * (ξ : ℂ)) *
          ⟪testCrossToL2 ψ, stripFourierEquiv U ξ⟫_ℂ) K volume :=
        hxi.integrable_mul (((innerSL ℂ (testCrossToL2 ψ)).comp_memLp'
          (Lp.memLp (stripFourierEquiv U))).mono_measure Measure.restrict_le_self)
      refine (h1.sub h2).congr_fun (fun ξ _ ↦ ?_) hK.measurableSet
      simp only [Pi.sub_apply, H, inner_sub_right, inner_smul_right]
    refine ae_eq_zero_of_forall_schwartz_bochnerFourier_mul_eq_zero hH_loc fun Φ ↦ ?_
    have hdΦ : (SchwartzMap.derivCLM ℝ ℂ Φ : ℝ → ℂ) = deriv (Φ : ℝ → ℂ) :=
      funext (SchwartzMap.derivCLM_apply (𝕜 := ℝ) Φ)
    have hi1 : Integrable (fun ξ : ℝ ↦ star (bochnerFourier (Φ : ℝ → ℂ) ξ) *
        ⟪testCrossToL2 ψ, stripFourierEquiv dU ξ⟫_ℂ) volume :=
      (Φ.integrable.memLp_bochnerFourier_two (Φ.memLp 2 volume)).star.integrable_mul
        ((innerSL ℂ (testCrossToL2 ψ)).comp_memLp' (Lp.memLp (stripFourierEquiv dU)))
    have hi2 : Integrable (fun ξ : ℝ ↦ star (bochnerFourier (deriv (Φ : ℝ → ℂ)) ξ) *
        ⟪testCrossToL2 ψ, stripFourierEquiv U ξ⟫_ℂ) volume :=
      ((hdΦ ▸ (SchwartzMap.derivCLM ℝ ℂ Φ).integrable).memLp_bochnerFourier_two
        (hdΦ ▸ (SchwartzMap.derivCLM ℝ ℂ Φ).memLp 2 volume)).star.integrable_mul
        ((innerSL ℂ (testCrossToL2 ψ)).comp_memLp' (Lp.memLp (stripFourierEquiv U)))
    have hsplit : (∫ ξ : ℝ, star (bochnerFourier (Φ : ℝ → ℂ) ξ) * H ξ) =
        (∫ ξ : ℝ, star (bochnerFourier (Φ : ℝ → ℂ) ξ) *
          ⟪testCrossToL2 ψ, stripFourierEquiv dU ξ⟫_ℂ) +
        ∫ ξ : ℝ, star (bochnerFourier (deriv (Φ : ℝ → ℂ)) ξ) *
          ⟪testCrossToL2 ψ, stripFourierEquiv U ξ⟫_ℂ := by
      rw [← integral_add hi1 hi2]
      refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
      dsimp only [H]; rw [inner_sub_right, inner_smul_right, bochnerFourier_deriv_schwartz Φ ξ,
        star_mul']
      simp only [Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal]; ring
    rw [hsplit, integral_bochnerFourier_star_inner_stripFourierEquiv (Wkp.value k (partXL k u)) Φ ψ,
      ← hdΦ, integral_bochnerFourier_star_inner_stripFourierEquiv (Wkp.value (k + 1) u)
        (SchwartzMap.derivCLM ℝ ℂ Φ) ψ]
    simp_rw [hdΦ]
    exact strip_ibp_eX_schwartz (Lp.memLp (Wkp.value (k + 1) u))
      (Lp.memLp (Wkp.value k (partXL k u))) hwd Φ ψ
  filter_upwards [ae_eq_zero_of_inner_testCrossToL2_ae_zero hpair_zero] with ξ hξ
  simpa only [stripRealFourierLI_def] using sub_eq_zero.1 hξ

/-- Vertical weak differentiation pairing under `stripRealFourierLI`: for every `u ∈ W^{k+1, 2}(S)`
and `ψ ∈ 𝓓(Ioo (-1) 1, ℝ)`,
`∫ y in (-1)..1, ψ y * stripRealFourierLI (partYL k u) ξ y =
  -∫ y in (-1)..1, ψ' y * stripRealFourierLI u ξ y` for almost every `ξ ∈ ℝ`. -/
theorem inner_stripRealFourierLI_partYL_ae (k : ℕ) (u : Wkp volume channelStrip 2 (k + 1))
    (ψ : 𝓓(⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩, ℝ)) :
    ∀ᵐ ξ : ℝ ∂volume,
      ∫ y in (-1 : ℝ)..1,
          (ψ y : ℂ) * (stripRealFourierLI (Wkp.value k (partYL k u)) ξ : ℝ → ℂ) y =
        -∫ y in (-1 : ℝ)..1,
          ((deriv (ψ : ℝ → ℝ) y : ℝ) : ℂ) *
            (stripRealFourierLI (Wkp.value (k + 1) u) ξ : ℝ → ℂ) y := by
  let U : Lp ℂ 2 μStrip := realStripToComplexLI (Wkp.value (k + 1) u)
  let dU : Lp ℂ 2 μStrip := realStripToComplexLI (Wkp.value k (partYL k u))
  let dψ : 𝓓(Ioo1, ℝ) := TestFunction.lineDerivCLM ℝ 1 ψ
  have hdψ (y : ℝ) : (dψ : ℝ → ℝ) y = deriv (ψ : ℝ → ℝ) y := by
    rw [TestFunction.coe_lineDerivCLM]
    dsimp only
    rw [(ψ.contDiff.differentiable (by simp) y).lineDeriv_eq_fderiv, fderiv_apply_one_eq_deriv]
  have hwd : HasWeakLineDerivOn volume channelStrip (Wkp.value (k + 1) u)
      (Wkp.value k (partYL k u)) eY := by
    rw [partYL_def]; exact hasWeakLineDerivOn_wkpLineDerivL eY k u
  let H : ℝ → ℂ := fun ξ ↦
    ⟪testCrossToL2 ψ, stripFourierEquiv dU ξ⟫_ℂ + ⟪testCrossToL2 dψ, stripFourierEquiv U ξ⟫_ℂ
  have hzero : H =ᵐ[volume] 0 := by
    refine ae_eq_zero_of_forall_schwartz_bochnerFourier_mul_eq_zero
      ((locallyIntegrable_inner_stripFourierEquiv dU ψ).add
        (locallyIntegrable_inner_stripFourierEquiv U dψ)) fun Φ ↦ ?_
    have hi1 : Integrable (fun ξ : ℝ ↦ star (bochnerFourier (Φ : ℝ → ℂ) ξ) *
        ⟪testCrossToL2 ψ, stripFourierEquiv dU ξ⟫_ℂ) volume :=
      (Φ.integrable.memLp_bochnerFourier_two (Φ.memLp 2 volume)).star.integrable_mul
        ((innerSL ℂ (testCrossToL2 ψ)).comp_memLp' (Lp.memLp (stripFourierEquiv dU)))
    have hi2 : Integrable (fun ξ : ℝ ↦ star (bochnerFourier (Φ : ℝ → ℂ) ξ) *
        ⟪testCrossToL2 dψ, stripFourierEquiv U ξ⟫_ℂ) volume :=
      (Φ.integrable.memLp_bochnerFourier_two (Φ.memLp 2 volume)).star.integrable_mul
        ((innerSL ℂ (testCrossToL2 dψ)).comp_memLp' (Lp.memLp (stripFourierEquiv U)))
    have hsplit : (∫ ξ : ℝ, star (bochnerFourier (Φ : ℝ → ℂ) ξ) * H ξ) =
        (∫ ξ : ℝ, star (bochnerFourier (Φ : ℝ → ℂ) ξ) *
          ⟪testCrossToL2 ψ, stripFourierEquiv dU ξ⟫_ℂ) +
        ∫ ξ : ℝ, star (bochnerFourier (Φ : ℝ → ℂ) ξ) *
          ⟪testCrossToL2 dψ, stripFourierEquiv U ξ⟫_ℂ := by
      rw [← integral_add hi1 hi2]
      exact integral_congr_ae (.of_forall fun ξ ↦ by dsimp only [H]; ring)
    rw [hsplit, integral_bochnerFourier_star_inner_stripFourierEquiv (Wkp.value k (partYL k u)) Φ ψ,
      integral_bochnerFourier_star_inner_stripFourierEquiv (Wkp.value (k + 1) u) Φ dψ]
    simp_rw [hdψ]
    exact strip_ibp_eY_schwartz (Lp.memLp (Wkp.value (k + 1) u))
      (Lp.memLp (Wkp.value k (partYL k u))) hwd Φ ψ
  filter_upwards [hzero] with ξ hξ
  have hξ' : ⟪testCrossToL2 ψ, stripFourierEquiv dU ξ⟫_ℂ +
      ⟪testCrossToL2 dψ, stripFourierEquiv U ξ⟫_ℂ = 0 := hξ
  rw [inner_testCrossToL2, inner_testCrossToL2] at hξ'
  have h2 : ∫ y in (-1 : ℝ)..1, (dψ y : ℂ) * (stripFourierEquiv U ξ : ℝ → ℂ) y =
      ∫ y in (-1 : ℝ)..1, ((deriv (ψ : ℝ → ℝ) y : ℝ) : ℂ) *
        (stripFourierEquiv U ξ : ℝ → ℂ) y :=
    intervalIntegral.integral_congr fun y _ ↦ by rw [hdψ]
  rw [h2] at hξ'
  simpa only [stripRealFourierLI_def] using eq_neg_of_add_eq_zero_left hξ'

end WeakDerivativesInFourier

end TauCeti.PDE.ChannelStokes
