module

public import PaperLib.Analysis.PDE.ChannelStokes.FourierStripReconstruction
public import PaperLib.Analysis.PDE.ChannelStokes.StripPressure

import TauCeti.Analysis.Sobolev.Wkp.LineDeriv
import TauCeti.Analysis.Sobolev.Wkp.MeyersSerrin

/-!
# Strip Pressure Traces, Product Rules, and Vertical Poincaré Inequality

This module provides foundational trace, product-rule, and Poincaré infrastructure for the planar
channel strip `S = ℝ × (-1, 1)` connecting horizontal Fourier modes, `W₀^{1,2}(S)`, and the
homogeneous pressure space `StripDotH1Quotient`.

## Main declarations

* `DotH1Quotient.gradCoordL`, `DotH1Quotient.ofWkp1`: coordinate projections of `StripDotH1Quotient`
  gradients and the canonical continuous linear map `W^{1,2}(S) →L[ℝ] StripDotH1Quotient`.
* `stripH2ToH1Solenoidal`: continuous inclusion `StripH2Solenoidal →L[ℝ] StripH1Solenoidal`.
* `partX_partY_mul_sep`: Leibniz rule for `partXL 0` and `partYL 0` under separated smooth
  multipliers `f (p 0) * g (p 1)`.
* `strip_poincare_norm_sq`: sharp vertical Poincaré inequality `‖u‖_{L²(S)}² ≤ ‖∂_y u‖_{L²(S)}²`
  on `W₀^{1,2}(S)`.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TopologicalSpace intervalIntegral
open PaperLib.Analysis.PDE.ChannelStokes
open scoped ComplexConjugate ContDiff Distributions ENNReal Gradient InnerProductSpace LineDeriv
  NNReal Topology

namespace TauCeti.PDE.ChannelStokes

open PaperLib.Analysis.PDE.ChannelStokes

private abbrev μY : Measure ℝ := volume.restrict (Ioo (-1 : ℝ) 1)

private abbrev μStrip : Measure (EuclideanSpace ℝ (Fin 2)) :=
  volume.restrict (channelStrip : Set (EuclideanSpace ℝ (Fin 2)))

/-! ### Section 1: Pressure Gradient Coordinates, Inclusion, and Product Rule -/

section PressureAndProductRule

/-- The `i`-th coordinate (`∂_x` for `i = 0`, `∂_y` for `i = 1`) of the homogeneous pressure
gradient `PaperLib.Analysis.PDE.ChannelStokes.DotH1Quotient.gradₗᵢ` in `L²(S)`. -/
def DotH1Quotient.gradCoordL (i : Fin 2) :
    StripDotH1Quotient →L[ℝ]
      Lp ℝ 2 (volume.restrict (channelStrip : Set (EuclideanSpace ℝ (Fin 2)))) :=
  ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).compLpL 2
    (volume.restrict (channelStrip : Set (EuclideanSpace ℝ (Fin 2))))).comp
    (PaperLib.Analysis.PDE.ChannelStokes.DotH1Quotient.gradₗᵢ
      isOpenExhaustion_channelBox).toContinuousLinearMap

/-- Definitional unfolding of `DotH1Quotient.gradCoordL`. -/
theorem DotH1Quotient.gradCoordL_def (i : Fin 2) (q : StripDotH1Quotient) :
    DotH1Quotient.gradCoordL i q =
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).compLpL 2
        (volume.restrict (channelStrip : Set (EuclideanSpace ℝ (Fin 2)))))
        (PaperLib.Analysis.PDE.ChannelStokes.DotH1Quotient.gradₗᵢ
          isOpenExhaustion_channelBox q) := by
  unfold DotH1Quotient.gradCoordL
  rfl

/-- Almost-everywhere evaluation of `DotH1Quotient.gradCoordL i q`. -/
theorem DotH1Quotient.coeFn_gradCoordL (i : Fin 2) (q : StripDotH1Quotient) :
    (DotH1Quotient.gradCoordL i q : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (channelStrip : Set (EuclideanSpace ℝ (Fin 2)))]
      fun p ↦ (PaperLib.Analysis.PDE.ChannelStokes.DotH1Quotient.gradₗᵢ
        isOpenExhaustion_channelBox q p) i := by
  rw [DotH1Quotient.gradCoordL_def]
  exact ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).coeFn_compLpL
    (PaperLib.Analysis.PDE.ChannelStokes.DotH1Quotient.gradₗᵢ
      isOpenExhaustion_channelBox q)).trans (.of_forall fun _ ↦ rfl)

private lemma lp_norm_sq_eq_integral' {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (f : Lp E 2 μ) :
    ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    (Lp.aestronglyMeasurable f)]
  simp only [ENNReal.toReal_ofNat, one_div]
  rw [← ENNReal.toReal_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg,
    Nat.cast_ofNat, show (2 : ℝ)⁻¹ * 2 = 1 from by norm_num, Real.rpow_one,
    integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
      ((Lp.aestronglyMeasurable f).norm.pow 2)]
  congr 1
  refine lintegral_congr_ae (.of_forall fun p ↦ ?_)
  dsimp only
  rw [ENNReal.rpow_two, ← eNorm_norm, Real.eNorm_eq_ofReal (norm_nonneg _),
    ← ENNReal.ofReal_pow (norm_nonneg _)]

/-- Pythagoras identity `‖q‖² = ‖∂_x q‖² + ‖∂_y q‖²` for `q ∈ StripDotH1Quotient`. -/
theorem DotH1Quotient.norm_sq_eq_sum_gradCoordL (q : StripDotH1Quotient) :
    ‖q‖ ^ 2 = ‖DotH1Quotient.gradCoordL 0 q‖ ^ 2 + ‖DotH1Quotient.gradCoordL 1 q‖ ^ 2 := by
  rw [← PaperLib.Analysis.PDE.ChannelStokes.DotH1Quotient.norm_gradₗᵢ q, lp_norm_sq_eq_integral',
    lp_norm_sq_eq_integral', lp_norm_sq_eq_integral',
    ← integral_add ((Lp.memLp _).integrable_norm_pow two_ne_zero)
      ((Lp.memLp _).integrable_norm_pow two_ne_zero)]
  refine integral_congr_ae ?_
  filter_upwards [DotH1Quotient.coeFn_gradCoordL 0 q, DotH1Quotient.coeFn_gradCoordL 1 q]
    with p h0 h1
  rw [h0, h1, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]

private lemma wkp_gradient_coords_ae' {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (u : Wkp volume Ω 2 1) :
    ((fun p ↦ (Wkp.iteratedGradient 0 u p) 0) =ᵐ[volume.restrict (Ω : Set _)] partXL 0 u) ∧
      ((fun p ↦ (Wkp.iteratedGradient 0 u p) 1) =ᵐ[volume.restrict (Ω : Set _)] partYL 0 u) := by
  have hcoord (i : Fin 2) (v : EuclideanSpace ℝ (Fin 2))
      (hvi : ∀ w : EuclideanSpace ℝ (Fin 2), ⟪w, v⟫_ℝ = w i) :
      (fun p ↦ (Wkp.iteratedGradient 0 u p) i) =ᵐ[volume.restrict (Ω : Set _)]
        wkpLineDerivL v 0 u := by
    have h1 : HasWeakLineDerivOn volume Ω (Wkp.value 1 u)
        (fun p ↦ (Wkp.iteratedGradient 0 u p) i) v := by
      have hfd := (Wkp.hasWeakFDerivOn_value u).hasWeakLineDerivOn v
      refine hfd.congr_ae_deriv (.of_forall fun p ↦ ?_)
      simp only [innerSL_apply_apply]
      exact hvi _
    have h2 := hasWeakLineDerivOn_wkpLineDerivL v 0 u
    rw [Wkp.value_zero] at h2
    exact h1.ae_eq h2
  refine ⟨?_, ?_⟩
  · rw [partXL_def]
    exact hcoord 0 eX fun w ↦ by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [RCLike.inner_apply, conj_trivial]
  · rw [partYL_def]
    exact hcoord 1 eY fun w ↦ by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [RCLike.inner_apply, conj_trivial]

private lemma localGrad_eq_gradient_of_wkp1 (u : Wkp volume channelStrip 2 1)
    (hloc : IsInLocalWkp 1 (Wkp.value 1 u).1) :
    (stripLocalGrad hloc : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      =ᵐ[μStrip] W1p.gradient u := by
  refine (ae_restrict_iff' measurableSet_channelStrip).2 ?_
  have hbox (n : ℕ) : ∀ᵐ p ∂volume, p ∈ (channelBox (n + 1 : ℝ) : Set _) →
      (stripLocalGrad hloc : _ → _) p = W1p.gradient u p := by
    refine (ae_restrict_iff' (measurableSet_channelSlice _ _)).1 ?_
    have hs : sliceWkp hloc (-(n + 1 : ℝ)) (n + 1 : ℝ) =
        Wkp.restrictL (channelSlice_le_channelStrip (-(n + 1 : ℝ)) (n + 1 : ℝ)) 1 u :=
      sliceWkp_eq_of_value_ae_eq hloc (Wkp.value_restrictL_ae _ 1 u)
    have hg1 := localGrad_ae_slice hloc (-(n + 1 : ℝ)) (n + 1 : ℝ)
    rw [hs] at hg1
    have hi := Wkp.iteratedGradient_restrictL
      (channelSlice_le_channelStrip (-(n + 1 : ℝ)) (n + 1 : ℝ)) 0 u
    rw [Wkp.iteratedGradient_zero, Wkp.iteratedGradient_zero] at hi
    exact hg1.trans (hi ▸ Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top _ (W1p.gradient u))
  filter_upwards [ae_all_iff.2 hbox] with p hp hpS
  rw [← iUnion_channelBox_eq_channelStrip] at hpS
  obtain ⟨n, hn⟩ := mem_iUnion.1 hpS
  exact hp n hn

private lemma isInLocalWkp_of_wkp1 (u : Wkp volume channelStrip 2 1) :
    IsInLocalWkp 1 (Wkp.value 1 u).1 :=
  (isInLocalWkp_def 1 _).2 fun a b _ ↦
    ⟨Wkp.restrictL (channelSlice_le_channelStrip a b) 1 u, Wkp.value_restrictL_ae _ 1 u⟩

private lemma dotH1_mem_of_wkp1 (u : Wkp volume channelStrip 2 1) :
    (Wkp.value 1 u).1 ∈ dotH1Submodule isOpenExhaustion_channelBox :=
  (mem_dotH1Submodule_iff isOpenExhaustion_channelBox).2
    ⟨isInLocalWkp_toOn (isInLocalWkp_of_wkp1 u),
      (Lp.memLp (W1p.gradient u)).ae_eq
        (localGrad_eq_gradient_of_wkp1 u (isInLocalWkp_of_wkp1 u)).symm⟩

private lemma dotH1GradLinear_of_wkp1 (u : Wkp volume channelStrip 2 1) :
    dotH1GradLinear isOpenExhaustion_channelBox ⟨(Wkp.value 1 u).1, dotH1_mem_of_wkp1 u⟩ =
      W1p.gradient u := by
  apply Lp.ext
  exact (coeFn_dotH1GradLinear ⟨(Wkp.value 1 u).1, dotH1_mem_of_wkp1 u⟩
    (isInLocalWkp_toOn (isInLocalWkp_of_wkp1 u))).trans
    (localGrad_eq_gradient_of_wkp1 u (isInLocalWkp_of_wkp1 u))

private lemma norm_sq_w1p_gradient_eq_sum {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (u : Wkp volume Ω 2 1) :
    ‖W1p.gradient u‖ ^ 2 = ‖partXL 0 u‖ ^ 2 + ‖partYL 0 u‖ ^ 2 := by
  rw [lp_norm_sq_eq_integral', lp_norm_sq_eq_integral', lp_norm_sq_eq_integral',
    ← integral_add ((Lp.memLp _).integrable_norm_pow two_ne_zero)
      ((Lp.memLp _).integrable_norm_pow two_ne_zero)]
  refine integral_congr_ae ?_
  have h0 := (wkp_gradient_coords_ae' u).1
  have h1 := (wkp_gradient_coords_ae' u).2
  rw [Wkp.iteratedGradient_zero] at h0 h1
  filter_upwards [h0, h1] with p hp0 hp1
  rw [← hp0, ← hp1, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]

private lemma dotH1Quotient_mk_ofWkp1_add (u v : Wkp volume channelStrip 2 1) :
    PaperLib.Analysis.PDE.ChannelStokes.DotH1Quotient.mk isOpenExhaustion_channelBox
        ⟨(Wkp.value 1 (u + v)).1, dotH1_mem_of_wkp1 (u + v)⟩ =
      PaperLib.Analysis.PDE.ChannelStokes.DotH1Quotient.mk isOpenExhaustion_channelBox
          ⟨(Wkp.value 1 u).1, dotH1_mem_of_wkp1 u⟩ +
        PaperLib.Analysis.PDE.ChannelStokes.DotH1Quotient.mk isOpenExhaustion_channelBox
          ⟨(Wkp.value 1 v).1, dotH1_mem_of_wkp1 v⟩ := by
  refine PaperLib.Analysis.PDE.ChannelStokes.DotH1Quotient.gradLinear_injective
    isOpenExhaustion_channelBox ?_
  rw [map_add, PaperLib.Analysis.PDE.ChannelStokes.DotH1Quotient.gradLinear_mk,
    PaperLib.Analysis.PDE.ChannelStokes.DotH1Quotient.gradLinear_mk,
    PaperLib.Analysis.PDE.ChannelStokes.DotH1Quotient.gradLinear_mk, dotH1GradLinear_of_wkp1,
    dotH1GradLinear_of_wkp1, dotH1GradLinear_of_wkp1, ← Wkp.iteratedGradient_zero,
    ← Wkp.iteratedGradient_zero, ← Wkp.iteratedGradient_zero, ← Wkp.iteratedGradientL_apply,
    ← Wkp.iteratedGradientL_apply, ← Wkp.iteratedGradientL_apply, map_add]

private lemma dotH1Quotient_mk_ofWkp1_smul (c : ℝ) (u : Wkp volume channelStrip 2 1) :
    PaperLib.Analysis.PDE.ChannelStokes.DotH1Quotient.mk isOpenExhaustion_channelBox
        ⟨(Wkp.value 1 (c • u)).1, dotH1_mem_of_wkp1 (c • u)⟩ =
      c • PaperLib.Analysis.PDE.ChannelStokes.DotH1Quotient.mk isOpenExhaustion_channelBox
        ⟨(Wkp.value 1 u).1, dotH1_mem_of_wkp1 u⟩ := by
  refine PaperLib.Analysis.PDE.ChannelStokes.DotH1Quotient.gradLinear_injective
    isOpenExhaustion_channelBox ?_
  rw [map_smul, PaperLib.Analysis.PDE.ChannelStokes.DotH1Quotient.gradLinear_mk,
    PaperLib.Analysis.PDE.ChannelStokes.DotH1Quotient.gradLinear_mk, dotH1GradLinear_of_wkp1,
    dotH1GradLinear_of_wkp1, ← Wkp.iteratedGradient_zero, ← Wkp.iteratedGradient_zero,
    ← Wkp.iteratedGradientL_apply, ← Wkp.iteratedGradientL_apply, map_smul]

private def dotH1QuotientOfWkp1Linear : Wkp volume channelStrip 2 1 →ₗ[ℝ] StripDotH1Quotient where
  toFun u :=
    PaperLib.Analysis.PDE.ChannelStokes.DotH1Quotient.mk isOpenExhaustion_channelBox
      ⟨(Wkp.value 1 u).1, dotH1_mem_of_wkp1 u⟩
  map_add' := dotH1Quotient_mk_ofWkp1_add
  map_smul' c u := by simpa only [RingHom.id_apply] using dotH1Quotient_mk_ofWkp1_smul c u

private lemma norm_dotH1QuotientOfWkp1Linear_le (u : Wkp volume channelStrip 2 1) :
    ‖dotH1QuotientOfWkp1Linear u‖ ≤ 1 * ‖u‖ := by
  rw [one_mul, ← PaperLib.Analysis.PDE.ChannelStokes.DotH1Quotient.norm_gradₗᵢ]
  change ‖PaperLib.Analysis.PDE.ChannelStokes.DotH1Quotient.gradₗᵢ isOpenExhaustion_channelBox
    (PaperLib.Analysis.PDE.ChannelStokes.DotH1Quotient.mk isOpenExhaustion_channelBox
      ⟨(Wkp.value 1 u).1, dotH1_mem_of_wkp1 u⟩)‖ ≤ ‖u‖
  rw [PaperLib.Analysis.PDE.ChannelStokes.DotH1Quotient.gradₗᵢ_mk, dotH1GradLinear_of_wkp1]
  have hsq : ‖u‖ ^ 2 = ‖Wkp.value 1 u‖ ^ 2 + ‖partXL 0 u‖ ^ 2 + ‖partYL 0 u‖ ^ 2 :=
    norm_sq_wkp1_eq_sum u
  have hgsq : ‖W1p.gradient u‖ ^ 2 = ‖partXL 0 u‖ ^ 2 + ‖partYL 0 u‖ ^ 2 :=
    norm_sq_w1p_gradient_eq_sum u
  nlinarith [norm_nonneg (W1p.gradient u), norm_nonneg u, sq_nonneg ‖Wkp.value 1 u‖]

/-- Canonical continuous linear map sending `u ∈ W^{1,2}(S)` to its equivalence class in
`StripDotH1Quotient`. -/
def DotH1Quotient.ofWkp1 : Wkp volume channelStrip 2 1 →L[ℝ] StripDotH1Quotient :=
  LinearMap.mkContinuous dotH1QuotientOfWkp1Linear 1 norm_dotH1QuotientOfWkp1Linear_le

theorem DotH1Quotient.gradₗᵢ_ofWkp1 (u : Wkp volume channelStrip 2 1) :
    PaperLib.Analysis.PDE.ChannelStokes.DotH1Quotient.gradₗᵢ isOpenExhaustion_channelBox
      (DotH1Quotient.ofWkp1 u) = W1p.gradient u := by
  rw [DotH1Quotient.ofWkp1, LinearMap.mkContinuous_apply]
  change PaperLib.Analysis.PDE.ChannelStokes.DotH1Quotient.gradₗᵢ isOpenExhaustion_channelBox
    (PaperLib.Analysis.PDE.ChannelStokes.DotH1Quotient.mk isOpenExhaustion_channelBox
      ⟨(Wkp.value 1 u).1, dotH1_mem_of_wkp1 u⟩) = _
  rw [PaperLib.Analysis.PDE.ChannelStokes.DotH1Quotient.gradₗᵢ_mk, dotH1GradLinear_of_wkp1]

theorem DotH1Quotient.gradCoordL_ofWkp1_zero (u : Wkp volume channelStrip 2 1) :
    DotH1Quotient.gradCoordL 0 (DotH1Quotient.ofWkp1 u) = partXL 0 u := by
  apply Lp.ext
  have h0 := (wkp_gradient_coords_ae' u).1
  rw [Wkp.iteratedGradient_zero] at h0
  filter_upwards [DotH1Quotient.coeFn_gradCoordL 0 (DotH1Quotient.ofWkp1 u), h0] with p h1 h2
  rw [h1, DotH1Quotient.gradₗᵢ_ofWkp1, h2]

theorem DotH1Quotient.gradCoordL_ofWkp1_one (u : Wkp volume channelStrip 2 1) :
    DotH1Quotient.gradCoordL 1 (DotH1Quotient.ofWkp1 u) = partYL 0 u := by
  apply Lp.ext
  have h1 := (wkp_gradient_coords_ae' u).2
  rw [Wkp.iteratedGradient_zero] at h1
  filter_upwards [DotH1Quotient.coeFn_gradCoordL 1 (DotH1Quotient.ofWkp1 u), h1] with p hp1 hp2
  rw [hp1, DotH1Quotient.gradₗᵢ_ofWkp1, hp2]

/-- Canonical continuous inclusion `StripH2Solenoidal →L[ℝ] StripH1Solenoidal`. -/
def stripH2ToH1Solenoidal : StripH2Solenoidal →L[ℝ] StripH1Solenoidal :=
  ((ContinuousLinearMap.pi fun i : Fin 2 ↦
      (Wkp.lowerOrderL 1).comp (ContinuousLinearMap.proj i)).comp
    stripH2SolenoidalSubmodule.toSubmodule.subtypeL).codRestrict
    stripH1SolenoidalSubmodule.toSubmodule fun v ↦ by
      obtain ⟨hv0, hdiv⟩ := mem_stripH2Solenoidal_iff.1 v.2
      have hfn : ((ContinuousLinearMap.pi fun i : Fin 2 ↦
            (Wkp.lowerOrderL 1).comp (ContinuousLinearMap.proj i)) v.1) =
          fun i ↦ Wkp.lowerOrder 1 (v.1 i) := by
        ext i
        change Wkp.lowerOrderL 1 (v.1 i) = Wkp.lowerOrder 1 (v.1 i)
        exact Wkp.lowerOrderL_apply 1 (v.1 i)
      refine mem_stripH1Solenoidal_iff.2 ⟨fun i ↦ ?_, ?_⟩
      · simpa only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, hfn] using hv0 i
      · simpa only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, hfn] using hdiv

@[simp] theorem coe_stripH2ToH1Solenoidal (v : StripH2Solenoidal) (i : Fin 2) :
    (stripH2ToH1Solenoidal v).1 i = Wkp.lowerOrder 1 (v.1 i) := by
  change Wkp.lowerOrderL 1 (v.1 i) = Wkp.lowerOrder 1 (v.1 i)
  exact Wkp.lowerOrderL_apply 1 (v.1 i)

/-- Leibniz rule for `partXL 0` and `partYL 0` under a separated smooth multiplier
`f (p 0) * g (p 1)` on any open planar domain `Ω`. -/
theorem partX_partY_mul_sep {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {u w : Wkp volume Ω 2 1}
    (hw : (Wkp.value 1 w : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
      fun p ↦ f (p 0) * g (p 1) * Wkp.value 1 u p) :
    ((partXL 0 w : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
      fun p ↦ f (p 0) * g (p 1) * partXL 0 u p + deriv f (p 0) * g (p 1) * Wkp.value 1 u p) ∧
    ((partYL 0 w : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
      fun p ↦ f (p 0) * g (p 1) * partYL 0 u p + f (p 0) * deriv g (p 1) * Wkp.value 1 u p) := by
  let P0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let P1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  let ζ : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ f (P0 p) * g (P1 p)
  have hζ : ContDiff ℝ ∞ ζ := (hf.comp P0.contDiff).mul (hg.comp P1.contDiff)
  have hgrad := Wkp.iteratedGradient_zero_ae_eq_of_value_ae_eq_mul hζ hw
  have hgradζ (p : EuclideanSpace ℝ (Fin 2)) :
      (∇ ζ p) 0 = deriv f (p 0) * g (p 1) ∧ (∇ ζ p) 1 = f (p 0) * deriv g (p 1) := by
    have hP0 : HasFDerivAt (fun q ↦ f (P0 q)) (deriv f (P0 p) • P0) p :=
      (hf.differentiable (by simp) (P0 p)).hasDerivAt.comp_hasFDerivAt p P0.hasFDerivAt
    have hP1 : HasFDerivAt (fun q ↦ g (P1 q)) (deriv g (P1 p) • P1) p :=
      (hg.differentiable (by simp) (P1 p)).hasDerivAt.comp_hasFDerivAt p P1.hasFDerivAt
    have hfd : fderiv ℝ ζ p =
        f (P0 p) • (deriv g (P1 p) • P1) + g (P1 p) • (deriv f (P0 p) • P0) := (hP0.mul hP1).fderiv
    refine ⟨?_, ?_⟩
    · have h0 : (∇ ζ p) 0 = ⟪∇ ζ p, eX⟫_ℝ := by
        rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [RCLike.inner_apply, conj_trivial]
      rw [h0, inner_gradient_left, hfd]
      simp [P0, P1, eX_zero, eX_one, mul_comm]
    · have h1 : (∇ ζ p) 1 = ⟪∇ ζ p, eY⟫_ℝ := by
        rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [RCLike.inner_apply, conj_trivial]
      rw [h1, inner_gradient_left, hfd]
      simp [P0, P1, eY_zero, eY_one]
  refine ⟨?_, ?_⟩
  · filter_upwards [(wkp_gradient_coords_ae' w).1, (wkp_gradient_coords_ae' u).1, hgrad]
      with p hpw hpu hgr
    rw [← hpw, hgr, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
      hpu, (hgradζ p).1]
    change f (p 0) * g (p 1) * partXL 0 u p + Wkp.value 1 u p * (deriv f (p 0) * g (p 1)) = _
    ring
  · filter_upwards [(wkp_gradient_coords_ae' w).2, (wkp_gradient_coords_ae' u).2, hgrad]
      with p hpw hpu hgr
    rw [← hpw, hgr, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
      hpu, (hgradζ p).2]
    change f (p 0) * g (p 1) * partYL 0 u p + Wkp.value 1 u p * (f (p 0) * deriv g (p 1)) = _
    ring

end PressureAndProductRule

/-! ### Section 2: Strip Poincaré Inequality and Converse Fourier Trace Characterization -/

section StripPoincareAndTrace

/-- Sharp vertical Poincaré inequality on `W₀^{1,2}(S)`: `‖u‖_{L²(S)}² ≤ ‖∂_y u‖_{L²(S)}²`. -/
theorem strip_poincare_norm_sq (u : Wkp volume channelStrip 2 1)
    (hu : u ∈ wkp0Submodule volume channelStrip 2 1) :
    ‖Wkp.value 1 u‖ ^ 2 ≤ ‖partYL 0 u‖ ^ 2 := by
  have h1 : ‖Wkp.value 1 u‖ ^ 2 = ∫ ξ : ℝ, ‖stripRealFourierLI (Wkp.value 1 u) ξ‖ ^ 2 := by
    rw [← stripRealFourierLI.norm_map, lp_norm_sq_eq_integral']
  have h2 : ‖partYL 0 u‖ ^ 2 = ∫ ξ : ℝ, ‖stripRealFourierLI (partYL 0 u) ξ‖ ^ 2 := by
    rw [← stripRealFourierLI.norm_map, lp_norm_sq_eq_integral']
  rw [h1, h2]
  refine MeasureTheory.integral_mono_ae ((Lp.memLp _).integrable_norm_pow two_ne_zero)
    ((Lp.memLp _).integrable_norm_pow two_ne_zero) ?_
  filter_upwards [exists_h1Zero_stripRealFourierLI_ae 0 u hu] with ξ ⟨w, hw_ae, hdw_ae⟩
  have hn1 : ‖stripRealFourierLI (Wkp.value 1 u) ξ‖ ^ 2 = ∫ y in (-1 : ℝ)..1, ‖w.1 y‖ ^ 2 := by
    rw [lp_norm_sq_eq_integral', intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae (hw_ae.symm.mono fun y hy ↦ by dsimp only; rw [hy])
  have hn2 : ‖stripRealFourierLI (partYL 0 u) ξ‖ ^ 2 = ∫ y in (-1 : ℝ)..1, ‖deriv w.1 y‖ ^ 2 := by
    rw [lp_norm_sq_eq_integral', intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      integral_Ioc_eq_integral_Ioo]
    rw [Wkp.value_zero] at hdw_ae
    exact integral_congr_ae (hdw_ae.symm.mono fun y hy ↦ by dsimp only; rw [hy])
  rw [hn1, hn2]
  exact integral_norm_sq_le_integral_deriv_sq_of_h1Zero w.2


end StripPoincareAndTrace

end TauCeti.PDE.ChannelStokes
