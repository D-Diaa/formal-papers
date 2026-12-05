module

public import PaperLib.Analysis.PDE.ChannelStokes.StreamModes

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv

/-!
# `H²` Stream-Function / Fourier-Mode Correspondence on the Channel Strip

This module builds on `StreamModes` to establish the `H²` solenoidal velocity / `H³ ∩ H₀²`
stream-function mode correspondence on `StripH2Solenoidal`:

* `exists_stripH2Solenoidal_of_streamModes`
* `exists_streamModes_of_stripH2Solenoidal`
-/

@[expose] public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TopologicalSpace intervalIntegral
open scoped ComplexConjugate ContDiff Distributions ENNReal InnerProductSpace NNReal Topology

namespace TauCeti.PDE.ChannelStokes

open PaperLib.Analysis.PDE.ChannelStokes

private abbrev μY : Measure ℝ := volume.restrict (Ioo (-1 : ℝ) 1)

private abbrev μStrip : Measure (EuclideanSpace ℝ (Fin 2)) :=
  volume.restrict (channelStrip : Set (EuclideanSpace ℝ (Fin 2)))

private abbrev I1 : Set ℝ := Set.Icc (-1 : ℝ) 1

private lemma neg_one_le_one : (-1 : ℝ) ≤ 1 := by norm_num

private lemma lp_norm_sq_eq_integral' {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (f : Lp E 2 μ) :
    ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    (Lp.aestronglyMeasurable f)]
  simp only [ENNReal.toReal_ofNat, one_div]
  rw [← ENNReal.toReal_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg,
    Nat.cast_ofNat, show (2 : ℝ)⁻¹ * 2 = 1 from by norm_num, Real.rpow_one]
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
    ((Lp.aestronglyMeasurable f).norm.pow 2)]
  congr 1
  refine lintegral_congr_ae (.of_forall fun p ↦ ?_)
  dsimp only
  rw [ENNReal.rpow_two, ← eNorm_norm, Real.eNorm_eq_ofReal (norm_nonneg _),
    ← ENNReal.ofReal_pow (norm_nonneg _)]

private lemma crossSectionL2_norm_sq (f : CrossSectionL2) :
    ‖f‖ ^ 2 = ∫ y in (-1 : ℝ)..1, ‖(f : ℝ → ℂ) y‖ ^ 2 := by
  rw [lp_norm_sq_eq_integral', intervalIntegral.integral_of_le neg_one_le_one,
    integral_Ioc_eq_integral_Ioo]

private def crossL2OfMemLp {f : ℝ → ℂ} (hf : TauCeti.IsInL2Interval (-1) 1 f) : CrossSectionL2 :=
  (TauCeti.isInL2Interval_iff.1 hf).toLp f

private lemma coeFn_crossL2OfMemLp {f : ℝ → ℂ} (hf : TauCeti.IsInL2Interval (-1) 1 f) :
    (crossL2OfMemLp hf : ℝ → ℂ) =ᵐ[μY] f :=
  (TauCeti.isInL2Interval_iff.1 hf).coeFn_toLp

private lemma norm_sq_smul_crossL2 (c : ℂ) (F : CrossSectionL2) :
    ‖c • F‖ ^ 2 = ‖c‖ ^ 2 * ‖F‖ ^ 2 := by
  rw [norm_smul, mul_pow]

private lemma norm_sq_crossL2OfMemLp {f : ℝ → ℂ} (hf : TauCeti.IsInL2Interval (-1) 1 f) :
    ‖crossL2OfMemLp hf‖ ^ 2 = ∫ y in (-1 : ℝ)..1, ‖f y‖ ^ 2 := by
  rw [crossSectionL2_norm_sq, intervalIntegral.integral_of_le neg_one_le_one,
    intervalIntegral.integral_of_le neg_one_le_one, integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_crossL2OfMemLp hf] with y hy
  rw [hy]

private lemma intervalIntegrable_norm_sq {f : ℝ → ℂ} (hf : TauCeti.IsInL2Interval (-1) 1 f) :
    IntervalIntegrable (fun y ↦ ‖f y‖ ^ 2) volume (-1) 1 :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le neg_one_le_one).2
    (TauCeti.isInL2Interval_iff_integrableOn_norm_sq.1 hf).2

private lemma memLp_of_aestronglyMeasurable_bound {F : ℝ → CrossSectionL2}
    (hF : AEStronglyMeasurable F volume) {g : ℝ → ℝ} (hg : Integrable g volume)
    (hbd : ∀ᵐ ξ : ℝ ∂volume, ‖F ξ‖ ^ 2 ≤ g ξ) :
    MemLp F 2 volume := by
  refine (memLp_two_iff_integrable_sq_norm hF).2 (hg.mono' (hF.norm.pow 2) ?_)
  filter_upwards [hbd] with ξ hξ
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact hξ

private lemma aestronglyMeasurable_smul_poly (p : ℝ → ℂ) (hp : Continuous p)
    {F : ℝ → CrossSectionL2} (hF : AEStronglyMeasurable F volume) :
    AEStronglyMeasurable (fun ξ : ℝ ↦ p ξ • F ξ) volume :=
  hp.aestronglyMeasurable.smul hF

private lemma conjCrossL2_smul_c (z : ℂ) (g : CrossSectionL2) :
    conjCrossL2 (z • g) = star z • conjCrossL2 g := by
  apply Lp.ext
  filter_upwards [coeFn_conjCrossL2 (z • g), Lp.coeFn_smul z g,
    Lp.coeFn_smul (star z) (conjCrossL2 g), coeFn_conjCrossL2 g] with y h1 h2 h3 h4
  rw [h1, h2, h3, Pi.smul_apply, Pi.smul_apply, h4, smul_eq_mul, smul_eq_mul, star_mul']

private lemma conjCrossL2_smul_ae {c : ℝ → ℂ} (hc : ∀ ξ : ℝ, star (c (-ξ)) = c ξ)
    {F G : Lp (α := ℝ) CrossSectionL2 2 volume}
    (hconjF : ∀ᵐ ξ : ℝ ∂volume, conjCrossL2 (F (-ξ)) = F ξ)
    (hG : ∀ᵐ ξ : ℝ ∂volume, G ξ = c ξ • F ξ) :
    ∀ᵐ ξ : ℝ ∂volume, conjCrossL2 (G (-ξ)) = G ξ := by
  have hqmp : QuasiMeasurePreserving (fun ξ : ℝ ↦ (-1 : ℝ) * ξ) volume volume :=
    Measure.quasiMeasurePreserving_smul volume (by norm_num : (-1 : ℝ) ≠ 0)
  have hG_neg : ∀ᵐ ξ : ℝ ∂volume, G (-ξ) = c (-ξ) • F (-ξ) := by
    filter_upwards [hqmp.ae_eq_comp hG] with ξ hξ
    simpa only [Function.comp_apply, neg_one_mul] using hξ
  filter_upwards [hconjF, hG, hG_neg] with ξ h1 h2 h3
  rw [h3, h2, conjCrossL2_smul_c, hc ξ, h1]

private lemma lp_neg_apply_ae {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (f : Lp E 2 μ) :
    ∀ᵐ ξ : α ∂μ, (-f : Lp E 2 μ) ξ = -(f ξ) := by
  filter_upwards [Lp.coeFn_neg f] with ξ hξ
  exact hξ

private lemma h1Zero_of_derivWithin_h2Zero (φ : H2ZeroComplex) :
    ∃ w : H1ZeroComplex, w.1 =ᵐ[μY] deriv φ.1 := by
  classical
  let wFun : ℝ → ℂ := fun y ↦ if y ∈ I1 then derivWithin φ.1 I1 y else 0
  have heq : EqOn (derivWithin φ.1 I1) wFun I1 := fun y hy ↦ by simp only [wFun, hy, ↓reduceIte]
  obtain ⟨hcu, u', hwd, hlp⟩ := TauCeti.isInH1Interval_iff.1 φ.2.isInH2Interval.2
  have hloc : derivWithin φ.1 I1 =ᵐ[μY] wFun := by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    exact Eventually.of_forall fun y hy ↦ heq (Ioo_subset_Icc_self hy)
  have hw_h1 : TauCeti.IsInH1Interval (-1) 1 wFun :=
    TauCeti.isInH1Interval_iff.2 ⟨hcu.congr heq.symm, u', hwd.congr_ae hloc, hlp⟩
  have hw_h1z : TauCeti.IsInH1ZeroInterval (-1) 1 wFun :=
    TauCeti.isInH1ZeroInterval_iff.2 ⟨hw_h1,
      by simp only [wFun, show (-1 : ℝ) ∈ I1 from ⟨le_rfl, neg_one_le_one⟩, ↓reduceIte,
        φ.2.2.2.2.1],
      by simp only [wFun, show (1 : ℝ) ∈ I1 from ⟨neg_one_le_one, le_rfl⟩, ↓reduceIte,
        φ.2.2.2.2.2]⟩
  refine ⟨⟨wFun, hw_h1z, fun y hy ↦ by simp only [wFun, hy, ↓reduceIte]⟩, ?_⟩
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  exact Eventually.of_forall fun y hy ↦ by
    change wFun y = deriv φ.1 y
    rw [← heq (Ioo_subset_Icc_self hy)]
    exact derivWithin_of_mem_nhds
      (Filter.mem_of_superset (Ioo_mem_nhds hy.1 hy.2) Ioo_subset_Icc_self)

private lemma derivWithin_I1_eq_deriv_ae (u : ℝ → ℂ) :
    derivWithin u I1 =ᵐ[μY] deriv u := by
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  exact Eventually.of_forall fun y hy ↦ derivWithin_of_mem_nhds
    (Filter.mem_of_superset (Ioo_mem_nhds hy.1 hy.2) Ioo_subset_Icc_self)

private lemma deriv_derivWithin_I1_eq_deriv2_ae (u : ℝ → ℂ) :
    deriv (derivWithin u I1) =ᵐ[μY] deriv (deriv u) := by
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  exact Eventually.of_forall fun y hy ↦ Filter.EventuallyEq.deriv_eq <|
    Filter.eventually_of_mem (Ioo_mem_nhds hy.1 hy.2) fun t ht ↦
      derivWithin_of_mem_nhds (Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) Ioo_subset_Icc_self)

private lemma deriv2Within_I1_eq_deriv2_ae (u : ℝ → ℂ) :
    derivWithin (derivWithin u I1) I1 =ᵐ[μY] deriv (deriv u) := by
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  exact Eventually.of_forall fun y hy ↦ by
    rw [derivWithin_of_mem_nhds
      (Filter.mem_of_superset (Ioo_mem_nhds hy.1 hy.2) Ioo_subset_Icc_self)]
    exact Filter.EventuallyEq.deriv_eq <|
      Filter.eventually_of_mem (Ioo_mem_nhds hy.1 hy.2) fun t ht ↦
        derivWithin_of_mem_nhds
          (Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) Ioo_subset_Icc_self)

private lemma deriv_deriv2Within_I1_eq_deriv3_ae (u : ℝ → ℂ) :
    deriv (derivWithin (derivWithin u I1) I1) =ᵐ[μY] deriv (deriv (deriv u)) := by
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  exact Eventually.of_forall fun y hy ↦ Filter.EventuallyEq.deriv_eq <|
    Filter.eventually_of_mem (Ioo_mem_nhds hy.1 hy.2) fun t ht ↦ by
      rw [derivWithin_of_mem_nhds
        (Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) Ioo_subset_Icc_self)]
      exact Filter.EventuallyEq.deriv_eq <|
        Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦
          derivWithin_of_mem_nhds
            (Filter.mem_of_superset (Ioo_mem_nhds hs.1 hs.2) Ioo_subset_Icc_self)

private lemma ae_deriv_smul_const {c : ℂ} {u : ℝ → ℂ} (hu : TauCeti.IsInH1Interval (-1) 1 u) :
    deriv (c • u) =ᵐ[μY] fun y ↦ c * deriv u y := by
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hu.ae_hasDerivAt neg_one_le_one] with y hu' hy
  have hI : y ∈ uIoc (-1 : ℝ) 1 := by rw [uIoc_of_le neg_one_le_one]; exact Ioo_subset_Ioc_self hy
  exact ((hu' hI).const_smul c).deriv

private lemma ae_deriv2_smul_const {c : ℂ} {u : ℝ → ℂ} (hu : IsInH2Interval u) :
    deriv (deriv (c • u)) =ᵐ[μY] fun y ↦ c * deriv (deriv u) y := by
  have hcongr : EqOn (derivWithin (c • u) I1) (c • derivWithin u I1) I1 := fun t ht ↦
    ((hu.hasDerivWithinAt ht).const_smul c).derivWithin (uniqueDiffOn_Icc (by norm_num) t ht)
  have hd : deriv (derivWithin (c • u) I1) =ᵐ[μY] c • deriv (derivWithin u I1) := by
    have hloc : deriv (derivWithin (c • u) I1) =ᵐ[μY] deriv (c • derivWithin u I1) := by
      rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
      exact Eventually.of_forall fun y hy ↦ Filter.EventuallyEq.deriv_eq <|
        Filter.eventually_of_mem (Ioo_mem_nhds hy.1 hy.2) fun t ht ↦
          hcongr (Ioo_subset_Icc_self ht)
    exact hloc.trans (ae_deriv_smul_const hu.2)
  filter_upwards [deriv_derivWithin_I1_eq_deriv2_ae (c • u), hd,
    deriv_derivWithin_I1_eq_deriv2_ae u] with y h1 h2 h3
  rw [← h1, h2, Pi.smul_apply, smul_eq_mul, h3]

private lemma crossL2_smul_ae {c : ℂ} {F : CrossSectionL2} {f : ℝ → ℂ}
    (hF : (F : ℝ → ℂ) =ᵐ[μY] f) :
    ((c • F : CrossSectionL2) : ℝ → ℂ) =ᵐ[μY] fun y ↦ c * f y := by
  filter_upwards [Lp.coeFn_smul c F, hF] with y h1 h2
  rw [h1, Pi.smul_apply, smul_eq_mul, h2]

private lemma intervalIntegral_norm_sq_h2ZeroToCrossL2 (φ : H2ZeroComplex) :
    ‖h2ZeroToCrossL2 φ‖ ^ 2 = ∫ y in (-1 : ℝ)..1, ‖φ.1 y‖ ^ 2 := by
  rw [crossSectionL2_norm_sq, intervalIntegral.integral_of_le neg_one_le_one,
    intervalIntegral.integral_of_le neg_one_le_one, integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_h2ZeroToCrossL2 φ] with y hy
  rw [hy]

private lemma deriv_h1_eq_ae_of_eq_ae {u v : ℝ → ℂ}
    (hu : TauCeti.IsInH1Interval (-1) 1 u) (hv : TauCeti.IsInH1Interval (-1) 1 v)
    (hae : u =ᵐ[μY] v) : deriv u =ᵐ[μY] deriv v := by
  have heq : EqOn u v I1 := by
    have hst := hae
    dsimp only [μY] at hst
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hst
    exact Measure.eqOn_Icc_of_ae_eq volume (by norm_num) hst hu.continuousOn hv.continuousOn
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  exact Eventually.of_forall fun y hy ↦ Filter.EventuallyEq.deriv_eq <|
    Filter.eventually_of_mem (Ioo_mem_nhds hy.1 hy.2) fun t ht ↦ heq (Ioo_subset_Icc_self ht)

/-! ### `H²` Solenoidal / `H³ ∩ H₀²` Stream-Mode Correspondence -/

section StreamH2Correspondence

private lemma partXL_zero_lowerOrder (u : Wkp volume channelStrip 2 2) :
    partXL 0 (Wkp.lowerOrder 1 u) = Wkp.lowerOrder 0 (partXL 1 u) := by
  apply Wkp.ext 0; apply Lp.ext
  have ha := hasWeakLineDerivOn_wkpLineDerivL eX 0 (Wkp.lowerOrder 1 u)
  have hb := hasWeakLineDerivOn_wkpLineDerivL eX 1 u
  rw [← partXL_def, ← Wkp.value_succ 1 u, Wkp.value_zero] at ha
  rw [← partXL_def, Wkp.value_succ 0 (partXL 1 u), Wkp.value_zero] at hb
  simpa only [Wkp.value_zero] using ha.ae_eq hb

private lemma partYL_zero_lowerOrder' (u : Wkp volume channelStrip 2 2) :
    partYL 0 (Wkp.lowerOrder 1 u) = Wkp.lowerOrder 0 (partYL 1 u) := by
  apply Wkp.ext 0; apply Lp.ext
  have ha := hasWeakLineDerivOn_wkpLineDerivL eY 0 (Wkp.lowerOrder 1 u)
  have hb := hasWeakLineDerivOn_wkpLineDerivL eY 1 u
  rw [← partYL_def, ← Wkp.value_succ 1 u, Wkp.value_zero] at ha
  rw [← partYL_def, Wkp.value_succ 0 (partYL 1 u), Wkp.value_zero] at hb
  simpa only [Wkp.value_zero] using ha.ae_eq hb

private lemma norm_sq_partials_le_wkp2 (u : Wkp volume channelStrip 2 2) :
    ‖Wkp.value 1 (partXL 1 u)‖ ^ 2 + ‖Wkp.value 1 (partYL 1 u)‖ ^ 2 +
      ‖partXL 0 (partXL 1 u)‖ ^ 2 + ‖partYL 0 (partXL 1 u)‖ ^ 2 +
      ‖partXL 0 (partYL 1 u)‖ ^ 2 + ‖partYL 0 (partYL 1 u)‖ ^ 2 ≤
      2 * ‖u‖ ^ 2 := by
  have heq := Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 1 u
  have h1 := norm_sq_wkp1_eq_sum (Wkp.lowerOrder 1 u)
  rw [partXL_zero_lowerOrder, partYL_zero_lowerOrder', Wkp.lowerOrder_zero, Wkp.lowerOrder_zero,
    ← Wkp.value_one (partXL 1 u), ← Wkp.value_one (partYL 1 u)] at h1
  have hcoords (w : Wkp volume channelStrip 2 1) :
      ((fun x ↦ (Wkp.iteratedGradient 0 w x) 0) =ᵐ[μStrip] partXL 0 w) ∧
      ((fun x ↦ (Wkp.iteratedGradient 0 w x) 1) =ᵐ[μStrip] partYL 0 w) := by
    have hc (v : EuclideanSpace ℝ (Fin 2)) (d : Wkp volume channelStrip 2 0)
        (hd : HasWeakLineDerivOn volume channelStrip (Wkp.value 1 w) (Wkp.value 0 d) v) :
        (fun x ↦ ⟪Wkp.iteratedGradient 0 w x, v⟫_ℝ) =ᵐ[μStrip] Wkp.value 0 d := by
      have hgrad := (Wkp.hasWeakFDerivOn_value w).hasWeakLineDerivOn v
      exact (hgrad.congr_ae_deriv (.of_forall fun p ↦ by
        simp only [innerSL_apply_apply, real_inner_comm])).ae_eq hd
    have hx := hc eX (partXL 0 w)
      (by rw [partXL_def]; exact hasWeakLineDerivOn_wkpLineDerivL eX 0 w)
    have hy := hc eY (partYL 0 w)
      (by rw [partYL_def]; exact hasWeakLineDerivOn_wkpLineDerivL eY 0 w)
    rw [Wkp.value_zero] at hx hy
    refine ⟨?_, ?_⟩
    · filter_upwards [hx] with x h
      rw [PiLp.inner_apply, Fin.sum_univ_two] at h
      simpa only [eX_zero, eX_one, RCLike.inner_apply, conj_trivial, one_mul, zero_mul,
        add_zero] using h
    · filter_upwards [hy] with x h
      rw [PiLp.inner_apply, Fin.sum_univ_two] at h
      simpa only [eY_zero, eY_one, RCLike.inner_apply, conj_trivial, one_mul, zero_mul,
        zero_add] using h
  have hH_dir (v : EuclideanSpace ℝ (Fin 2)) (d : Wkp volume channelStrip 2 1)
      (hv : (fun x ↦ ⟪v, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x⟫_ℝ) =ᵐ[μStrip]
        Wkp.value 1 d) :
      (fun x ↦ (Wkp.iteratedGradient 1 u x).adjoint v) =ᵐ[μStrip]
        Wkp.iteratedGradient 0 d := by
    have hH := Wkp.hasWeakFDerivOn_iteratedGradient 0 u
    have hfd : HasWeakFDerivOn volume channelStrip (Wkp.value 1 d)
        (fun x ↦ innerSL ℝ ((Wkp.iteratedGradient 1 u x).adjoint v)) :=
      ((hH.clm_comp (innerSL ℝ v)).congr_ae hv).congr_ae_deriv (.of_forall fun x ↦ by
        ext w; simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply,
          ContinuousLinearMap.adjoint_inner_left])
    filter_upwards [hfd.ae_eq (Wkp.hasWeakFDerivOn_value d)] with x hx
    exact ext_inner_right ℝ fun w ↦ by
      simpa only [innerSL_apply_apply] using ContinuousLinearMap.ext_iff.1 hx w
  have hv_x : (fun x ↦ ⟪eX, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x⟫_ℝ) =ᵐ[μStrip]
      Wkp.value 1 (partXL 1 u) := by
    filter_upwards [(hcoords (Wkp.lowerOrder 1 u)).1] with x hx
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [eX_zero, eX_one, RCLike.inner_apply, conj_trivial, mul_one, mul_zero, add_zero]
    rw [hx, partXL_zero_lowerOrder, Wkp.lowerOrder_zero, Wkp.value_one]
  have hv_y : (fun x ↦ ⟪eY, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x⟫_ℝ) =ᵐ[μStrip]
      Wkp.value 1 (partYL 1 u) := by
    filter_upwards [(hcoords (Wkp.lowerOrder 1 u)).2] with x hx
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [eY_zero, eY_one, RCLike.inner_apply, conj_trivial, mul_one, mul_zero, zero_add]
    rw [hx, partYL_zero_lowerOrder', Wkp.lowerOrder_zero, Wkp.value_one]
  have hHx := hH_dir eX (partXL 1 u) hv_x
  have hHy := hH_dir eY (partYL 1 u) hv_y
  have norm_eX : ‖eX‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [eX_zero, eX_one]
  have norm_eY : ‖eY‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [eY_zero, eY_one]
  have hle_ig (d : Wkp volume channelStrip 2 1) (v : EuclideanSpace ℝ (Fin 2)) (hnv : ‖v‖ = 1)
      (hH : (fun x ↦ (Wkp.iteratedGradient 1 u x).adjoint v) =ᵐ[μStrip]
        Wkp.iteratedGradient 0 d) :
      ‖Wkp.iteratedGradient 0 d‖ ^ 2 ≤ ‖Wkp.iteratedGradient 1 u‖ ^ 2 := by
    rw [lp_norm_sq_eq_integral', lp_norm_sq_eq_integral']
    refine integral_mono_ae ((Lp.memLp _).integrable_norm_pow two_ne_zero)
      ((Lp.memLp _).integrable_norm_pow two_ne_zero) ?_
    filter_upwards [hH] with x hx
    have h1 : ‖Wkp.iteratedGradient 0 d x‖ ≤ ‖Wkp.iteratedGradient 1 u x‖ := by
      rw [← hx]
      calc ‖(Wkp.iteratedGradient 1 u x).adjoint v‖
          ≤ ‖(Wkp.iteratedGradient 1 u x).adjoint‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖Wkp.iteratedGradient 1 u x‖ := by
            rw [ContinuousLinearMap.adjoint.norm_map, hnv, mul_one]
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hgx_sq : ‖Wkp.iteratedGradient 0 (partXL 1 u)‖ ^ 2 =
      ‖partXL 0 (partXL 1 u)‖ ^ 2 + ‖partYL 0 (partXL 1 u)‖ ^ 2 := by
    rw [lp_norm_sq_eq_integral', lp_norm_sq_eq_integral', lp_norm_sq_eq_integral',
      ← integral_add ((Lp.memLp _).integrable_norm_pow two_ne_zero)
        ((Lp.memLp _).integrable_norm_pow two_ne_zero)]
    refine integral_congr_ae ?_
    filter_upwards [(hcoords (partXL 1 u)).1, (hcoords (partXL 1 u)).2] with x hx0 hx1
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs, hx0, hx1]
  have hgy_sq : ‖Wkp.iteratedGradient 0 (partYL 1 u)‖ ^ 2 =
      ‖partXL 0 (partYL 1 u)‖ ^ 2 + ‖partYL 0 (partYL 1 u)‖ ^ 2 := by
    rw [lp_norm_sq_eq_integral', lp_norm_sq_eq_integral', lp_norm_sq_eq_integral',
      ← integral_add ((Lp.memLp _).integrable_norm_pow two_ne_zero)
        ((Lp.memLp _).integrable_norm_pow two_ne_zero)]
    refine integral_congr_ae ?_
    filter_upwards [(hcoords (partYL 1 u)).1, (hcoords (partYL 1 u)).2] with x hx0 hx1
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs, hx0, hx1]
  have hbx := hle_ig (partXL 1 u) eX norm_eX hHx
  have hby := hle_ig (partYL 1 u) eY norm_eY hHy
  have hnn : 0 ≤ ‖Wkp.value (1 + 1) u‖ ^ 2 := sq_nonneg _
  have hnx1 : 0 ≤ ‖Wkp.value 1 (partXL 1 u)‖ ^ 2 := sq_nonneg _
  have hny1 : 0 ≤ ‖Wkp.value 1 (partYL 1 u)‖ ^ 2 := sq_nonneg _
  rw [← Wkp.value_succ 1 u] at h1
  linarith [heq, h1, hgx_sq, hgy_sq, hbx, hby, hnn, hnx1, hny1]

private lemma deriv3_l2_of_h3 {u : ℝ → ℂ} (hu : IsInH3ZeroInterval u) :
    TauCeti.IsInL2Interval (-1) 1 (deriv (deriv (deriv u))) :=
  (TauCeti.isInL2Interval_iff.2 hu.1.2.memLp_deriv).congr_ae
    (deriv_deriv2Within_I1_eq_deriv3_ae u)

private lemma streamH2_energy_split (ξ : ℝ) (ψ : H2ZeroComplex)
    (h : IsInH3ZeroInterval ψ.1) :
    ∫ y in (-1 : ℝ)..1,
        (‖deriv (deriv (deriv ψ.1)) y‖ ^ 2 +
          (1 + ξ ^ 2) * ‖deriv (deriv ψ.1) y‖ ^ 2 +
          (ξ ^ 2 + ξ ^ 4) * ‖deriv ψ.1 y‖ ^ 2 +
          (ξ ^ 4 + ξ ^ 6) * ‖ψ.1 y‖ ^ 2) =
      (∫ y in (-1 : ℝ)..1, ‖deriv (deriv (deriv ψ.1)) y‖ ^ 2) +
        (1 + ξ ^ 2) * (∫ y in (-1 : ℝ)..1, ‖deriv (deriv ψ.1) y‖ ^ 2) +
        (ξ ^ 2 + ξ ^ 4) * (∫ y in (-1 : ℝ)..1, ‖deriv ψ.1 y‖ ^ 2) +
        (ξ ^ 4 + ξ ^ 6) * ∫ y in (-1 : ℝ)..1, ‖ψ.1 y‖ ^ 2 := by
  have i3 := intervalIntegrable_norm_sq (deriv3_l2_of_h3 h)
  have i2 := intervalIntegrable_norm_sq ψ.2.isInH2Interval.isInL2Interval_deriv2
  have i1 := intervalIntegrable_norm_sq
    (TauCeti.isInL2Interval_iff.2 ψ.2.isInH2Interval.isInH1Interval.memLp_deriv)
  have i0 := intervalIntegrable_norm_sq ψ.2.isInH2Interval.isInH1Interval.isInL2Interval
  rw [intervalIntegral.integral_add ((i3.add (i2.const_mul _)).add (i1.const_mul _))
      (i0.const_mul _),
    intervalIntegral.integral_add (i3.add (i2.const_mul _)) (i1.const_mul _),
    intervalIntegral.integral_add i3 (i2.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]

/-- **Converse stream-function / mode reconstruction in `StripH2Solenoidal`**: every measurable,
conjugate-symmetric family `φ : ℝ → H2ZeroComplex` with `φ ξ ∈ H³ ∩ H₀²` a.e. and finite
3rd-order modal energy reconstructs a global solenoidal velocity field `v ∈ StripH2Solenoidal`. -/
theorem exists_stripH2Solenoidal_of_streamModes (φ : ℝ → H2ZeroComplex)
    (hmeas : AEStronglyMeasurable (fun ξ : ℝ ↦ h2ZeroToCrossL2 (φ ξ)) volume)
    (hconj : ∀ᵐ ξ : ℝ ∂volume,
      conjCrossL2 (h2ZeroToCrossL2 (φ (-ξ))) = h2ZeroToCrossL2 (φ ξ))
    (hh3 : ∀ᵐ ξ : ℝ ∂volume, IsInH3ZeroInterval (φ ξ).1)
    (hint : Integrable (fun ξ : ℝ ↦
      ∫ y in (-1 : ℝ)..1,
        (‖deriv (deriv (deriv (φ ξ).1)) y‖ ^ 2 +
          (1 + ξ ^ 2) * ‖deriv (deriv (φ ξ).1) y‖ ^ 2 +
          (ξ ^ 2 + ξ ^ 4) * ‖deriv (φ ξ).1 y‖ ^ 2 +
          (ξ ^ 4 + ξ ^ 6) * ‖(φ ξ).1 y‖ ^ 2)) volume) :
    ∃ v : StripH2Solenoidal,
      (∀ᵐ ξ : ℝ ∂volume,
        (stripRealFourierLI (Wkp.value 2 (v.1 0)) ξ : ℝ → ℂ) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)]
          deriv (φ ξ).1) ∧
      (∀ᵐ ξ : ℝ ∂volume,
        (stripRealFourierLI (Wkp.value 2 (v.1 1)) ξ : ℝ → ℂ) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)]
          fun y ↦ -(Complex.I * (ξ : ℂ)) * (φ ξ).1 y) ∧
      ‖v.1 0‖ ^ 2 + ‖v.1 1‖ ^ 2 ≤
        3 * ∫ ξ : ℝ, ∫ y in (-1 : ℝ)..1,
          (‖deriv (deriv (deriv (φ ξ).1)) y‖ ^ 2 +
            (1 + ξ ^ 2) * ‖deriv (deriv (φ ξ).1) y‖ ^ 2 +
            (ξ ^ 2 + ξ ^ 4) * ‖deriv (φ ξ).1 y‖ ^ 2 +
            (ξ ^ 4 + ξ ^ 6) * ‖(φ ξ).1 y‖ ^ 2) := by
  classical
  let E3 (ξ : ℝ) : ℝ :=
    ∫ y in (-1 : ℝ)..1,
      (‖deriv (deriv (deriv (φ ξ).1)) y‖ ^ 2 +
        (1 + ξ ^ 2) * ‖deriv (deriv (φ ξ).1) y‖ ^ 2 +
        (ξ ^ 2 + ξ ^ 4) * ‖deriv (φ ξ).1 y‖ ^ 2 +
        (ξ ^ 4 + ξ ^ 6) * ‖(φ ξ).1 y‖ ^ 2)
  let F₀ : ℝ → CrossSectionL2 := fun ξ ↦ h2ZeroToCrossL2 (φ ξ)
  let F₁ : ℝ → CrossSectionL2 := fun ξ ↦
    crossL2OfMemLp (TauCeti.isInL2Interval_iff.2
      (φ ξ).2.isInH2Interval.isInH1Interval.memLp_deriv)
  let F₂ : ℝ → CrossSectionL2 := fun ξ ↦ h2ZeroToL2 (φ ξ)
  let F₃ : ℝ → CrossSectionL2 := fun ξ ↦
    if h : IsInH3ZeroInterval (φ ξ).1 then crossL2OfMemLp (deriv3_l2_of_h3 h) else 0
  have hF₁_meas : AEStronglyMeasurable F₁ volume := by
    refine aestronglyMeasurable_deriv_crossSectionL2 hmeas (.of_forall fun ξ ↦ ?_)
    exact ⟨(φ ξ).1, (φ ξ).2.isInH2Interval.isInH1Interval,
      (coeFn_h2ZeroToCrossL2 (φ ξ)).symm, (coeFn_crossL2OfMemLp _).symm⟩
  have hF₂_meas : AEStronglyMeasurable F₂ volume := by
    refine aestronglyMeasurable_deriv_crossSectionL2 hF₁_meas (.of_forall fun ξ ↦ ?_)
    refine ⟨derivWithin (φ ξ).1 I1, (φ ξ).2.isInH2Interval.isInH1Interval_derivWithin,
      (derivWithin_I1_eq_deriv_ae (φ ξ).1).trans (coeFn_crossL2OfMemLp _).symm,
      (deriv_derivWithin_I1_eq_deriv2_ae (φ ξ).1).trans ?_⟩
    exact (TauCeti.isInL2Interval_iff.1
      (φ ξ).2.isInH2Interval.isInL2Interval_deriv2).coeFn_toLp.symm
  have hF₃_meas : AEStronglyMeasurable F₃ volume := by
    refine aestronglyMeasurable_deriv_crossSectionL2 hF₂_meas ?_
    filter_upwards [hh3] with ξ h
    refine ⟨derivWithin (derivWithin (φ ξ).1 I1) I1, h.1.2,
      (deriv2Within_I1_eq_deriv2_ae (φ ξ).1).trans
        (TauCeti.isInL2Interval_iff.1
          (φ ξ).2.isInH2Interval.isInL2Interval_deriv2).coeFn_toLp.symm, ?_⟩
    have hF3_eq : F₃ ξ = crossL2OfMemLp (deriv3_l2_of_h3 h) := dite_eq_left h
    rw [hF3_eq]
    exact (deriv_deriv2Within_I1_eq_deriv3_ae (φ ξ).1).trans (coeFn_crossL2OfMemLp _).symm
  have hE3_split (ξ : ℝ) (h : IsInH3ZeroInterval (φ ξ).1) :
      E3 ξ = (∫ y in (-1 : ℝ)..1, ‖deriv (deriv (deriv (φ ξ).1)) y‖ ^ 2) +
        (1 + ξ ^ 2) * (∫ y in (-1 : ℝ)..1, ‖deriv (deriv (φ ξ).1) y‖ ^ 2) +
        (ξ ^ 2 + ξ ^ 4) * (∫ y in (-1 : ℝ)..1, ‖deriv (φ ξ).1 y‖ ^ 2) +
        (ξ ^ 4 + ξ ^ 6) * ∫ y in (-1 : ℝ)..1, ‖(φ ξ).1 y‖ ^ 2 := by
    have i3 := intervalIntegrable_norm_sq (deriv3_l2_of_h3 h)
    have i2 := intervalIntegrable_norm_sq (φ ξ).2.isInH2Interval.isInL2Interval_deriv2
    have i1 := intervalIntegrable_norm_sq
      (TauCeti.isInL2Interval_iff.2 (φ ξ).2.isInH2Interval.isInH1Interval.memLp_deriv)
    have i0 := intervalIntegrable_norm_sq (φ ξ).2.isInH2Interval.isInH1Interval.isInL2Interval
    dsimp only [E3]
    rw [intervalIntegral.integral_add ((i3.add (i2.const_mul _)).add (i1.const_mul _))
        (i0.const_mul _),
      intervalIntegral.integral_add (i3.add (i2.const_mul _)) (i1.const_mul _),
      intervalIntegral.integral_add i3 (i2.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  have h_nn (ξ : ℝ) :
      0 ≤ ∫ y in (-1 : ℝ)..1, ‖deriv (deriv (deriv (φ ξ).1)) y‖ ^ 2 ∧
      0 ≤ ∫ y in (-1 : ℝ)..1, ‖deriv (deriv (φ ξ).1) y‖ ^ 2 ∧
      0 ≤ ∫ y in (-1 : ℝ)..1, ‖deriv (φ ξ).1 y‖ ^ 2 ∧
      0 ≤ ∫ y in (-1 : ℝ)..1, ‖(φ ξ).1 y‖ ^ 2 :=
    ⟨intervalIntegral.integral_nonneg neg_one_le_one fun _ _ ↦ sq_nonneg _,
     intervalIntegral.integral_nonneg neg_one_le_one fun _ _ ↦ sq_nonneg _,
     intervalIntegral.integral_nonneg neg_one_le_one fun _ _ ↦ sq_nonneg _,
     intervalIntegral.integral_nonneg neg_one_le_one fun _ _ ↦ sq_nonneg _⟩
  have hp12 (ξ : ℝ) :
      ∫ y in (-1 : ℝ)..1, ‖deriv (φ ξ).1 y‖ ^ 2 ≤
        ∫ y in (-1 : ℝ)..1, ‖deriv (deriv (φ ξ).1) y‖ ^ 2 :=
    integral_deriv_sq_le_integral_deriv2_sq_of_h2Zero (φ ξ).2
  have hp01 (ξ : ℝ) :
      ∫ y in (-1 : ℝ)..1, ‖(φ ξ).1 y‖ ^ 2 ≤
        ∫ y in (-1 : ℝ)..1, ‖deriv (φ ξ).1 y‖ ^ 2 :=
    integral_norm_sq_le_integral_deriv_sq_of_h1Zero (φ ξ).2.isInH1ZeroInterval
  have hF₁_bd : ∀ᵐ ξ : ℝ ∂volume, ‖F₁ ξ‖ ^ 2 ≤ E3 ξ := by
    filter_upwards [hh3] with ξ h
    rw [norm_sq_crossL2OfMemLp, hE3_split ξ h]
    obtain ⟨n3, n2, n1, n0⟩ := h_nn ξ
    have h12 := hp12 ξ
    nlinarith [sq_nonneg ξ, sq_nonneg (ξ ^ 2), sq_nonneg (ξ ^ 3)]
  have hF₁x_bd : ∀ᵐ ξ : ℝ ∂volume, ‖(Complex.I * (ξ : ℂ)) • F₁ ξ‖ ^ 2 ≤ E3 ξ := by
    filter_upwards [hh3] with ξ h
    rw [norm_sq_smul_crossL2, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, norm_sq_crossL2OfMemLp, hE3_split ξ h]
    obtain ⟨n3, n2, n1, n0⟩ := h_nn ξ
    nlinarith [sq_nonneg ξ, sq_nonneg (ξ ^ 2), sq_nonneg (ξ ^ 3)]
  have hF₁xx_bd : ∀ᵐ ξ : ℝ ∂volume, ‖(-((ξ : ℂ) ^ 2)) • F₁ ξ‖ ^ 2 ≤ E3 ξ := by
    filter_upwards [hh3] with ξ h
    rw [norm_sq_smul_crossL2, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      show (|ξ| ^ 2) ^ 2 = ξ ^ 4 from by rw [sq_abs]; ring, norm_sq_crossL2OfMemLp, hE3_split ξ h]
    obtain ⟨n3, n2, n1, n0⟩ := h_nn ξ
    nlinarith [sq_nonneg ξ, sq_nonneg (ξ ^ 2), sq_nonneg (ξ ^ 3)]
  have hF₂_bd : ∀ᵐ ξ : ℝ ∂volume, ‖F₂ ξ‖ ^ 2 ≤ E3 ξ := by
    filter_upwards [hh3] with ξ h
    rw [show ‖F₂ ξ‖ ^ 2 = ∫ y in (-1 : ℝ)..1, ‖deriv (deriv (φ ξ).1) y‖ ^ 2 from
      h2ZeroComplex_norm_sq_apply (φ ξ), hE3_split ξ h]
    obtain ⟨n3, n2, n1, n0⟩ := h_nn ξ
    nlinarith [sq_nonneg ξ, sq_nonneg (ξ ^ 2), sq_nonneg (ξ ^ 3)]
  have hF₂x_bd : ∀ᵐ ξ : ℝ ∂volume, ‖(Complex.I * (ξ : ℂ)) • F₂ ξ‖ ^ 2 ≤ E3 ξ := by
    filter_upwards [hh3] with ξ h
    rw [norm_sq_smul_crossL2, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, show ‖F₂ ξ‖ ^ 2 = ∫ y in (-1 : ℝ)..1,
        ‖deriv (deriv (φ ξ).1) y‖ ^ 2 from h2ZeroComplex_norm_sq_apply (φ ξ), hE3_split ξ h]
    obtain ⟨n3, n2, n1, n0⟩ := h_nn ξ
    nlinarith [sq_nonneg ξ, sq_nonneg (ξ ^ 2), sq_nonneg (ξ ^ 3)]
  have hF₃_bd : ∀ᵐ ξ : ℝ ∂volume, ‖F₃ ξ‖ ^ 2 ≤ E3 ξ := by
    filter_upwards [hh3] with ξ h
    have hF3_eq : F₃ ξ = crossL2OfMemLp _ := dite_eq_left h
    rw [hF3_eq, norm_sq_crossL2OfMemLp, hE3_split ξ h]
    obtain ⟨n3, n2, n1, n0⟩ := h_nn ξ
    nlinarith [sq_nonneg ξ, sq_nonneg (ξ ^ 2), sq_nonneg (ξ ^ 3)]
  have hG₀_bd : ∀ᵐ ξ : ℝ ∂volume, ‖(-(Complex.I * (ξ : ℂ))) • F₀ ξ‖ ^ 2 ≤ E3 ξ := by
    filter_upwards [hh3] with ξ h
    rw [norm_sq_smul_crossL2, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, intervalIntegral_norm_sq_h2ZeroToCrossL2, hE3_split ξ h]
    obtain ⟨n3, n2, n1, n0⟩ := h_nn ξ
    have h01 := mul_le_mul_of_nonneg_left (hp01 ξ) (sq_nonneg ξ)
    nlinarith [sq_nonneg ξ, sq_nonneg (ξ ^ 2), sq_nonneg (ξ ^ 3)]
  have hG₀x_bd : ∀ᵐ ξ : ℝ ∂volume, ‖((ξ : ℂ) ^ 2) • F₀ ξ‖ ^ 2 ≤ E3 ξ := by
    filter_upwards [hh3] with ξ h
    rw [norm_sq_smul_crossL2, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      show (|ξ| ^ 2) ^ 2 = ξ ^ 4 from by rw [sq_abs]; ring,
      intervalIntegral_norm_sq_h2ZeroToCrossL2, hE3_split ξ h]
    obtain ⟨n3, n2, n1, n0⟩ := h_nn ξ
    nlinarith [sq_nonneg ξ, sq_nonneg (ξ ^ 2), sq_nonneg (ξ ^ 3)]
  have hG₀xx_bd : ∀ᵐ ξ : ℝ ∂volume, ‖(Complex.I * (ξ : ℂ) ^ 3) • F₀ ξ‖ ^ 2 ≤ E3 ξ := by
    filter_upwards [hh3] with ξ h
    rw [norm_sq_smul_crossL2, norm_mul, Complex.norm_I, one_mul, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, show (|ξ| ^ 3) ^ 2 = ξ ^ 6 from by rw [pow_right_comm, sq_abs]; ring,
      intervalIntegral_norm_sq_h2ZeroToCrossL2, hE3_split ξ h]
    obtain ⟨n3, n2, n1, n0⟩ := h_nn ξ
    nlinarith [sq_nonneg ξ, sq_nonneg (ξ ^ 2), sq_nonneg (ξ ^ 3)]
  have hmF₁ := memLp_of_aestronglyMeasurable_bound hF₁_meas hint hF₁_bd
  have hmF₁x := memLp_of_aestronglyMeasurable_bound
    (aestronglyMeasurable_smul_poly (fun ξ ↦ Complex.I * (ξ : ℂ))
      (continuous_const.mul Complex.continuous_ofReal) hF₁_meas) hint hF₁x_bd
  have hmF₁xx := memLp_of_aestronglyMeasurable_bound
    (aestronglyMeasurable_smul_poly (fun ξ ↦ -((ξ : ℂ) ^ 2))
      (Complex.continuous_ofReal.pow 2).neg hF₁_meas) hint hF₁xx_bd
  have hmF₂ := memLp_of_aestronglyMeasurable_bound hF₂_meas hint hF₂_bd
  have hmF₂x := memLp_of_aestronglyMeasurable_bound
    (aestronglyMeasurable_smul_poly (fun ξ ↦ Complex.I * (ξ : ℂ))
      (continuous_const.mul Complex.continuous_ofReal) hF₂_meas) hint hF₂x_bd
  have hmF₃ := memLp_of_aestronglyMeasurable_bound hF₃_meas hint hF₃_bd
  have hmG₀ := memLp_of_aestronglyMeasurable_bound
    (aestronglyMeasurable_smul_poly (fun ξ ↦ -(Complex.I * (ξ : ℂ)))
      (continuous_const.mul Complex.continuous_ofReal).neg hmeas) hint hG₀_bd
  have hmG₀x := memLp_of_aestronglyMeasurable_bound
    (aestronglyMeasurable_smul_poly (fun ξ ↦ (ξ : ℂ) ^ 2)
      (Complex.continuous_ofReal.pow 2) hmeas) hint hG₀x_bd
  have hmG₀xx := memLp_of_aestronglyMeasurable_bound
    (aestronglyMeasurable_smul_poly (fun ξ ↦ Complex.I * (ξ : ℂ) ^ 3)
      (continuous_const.mul (Complex.continuous_ofReal.pow 3)) hmeas) hint hG₀xx_bd
  let lpF₁ := hmF₁.toLp F₁
  let lpF₁x := hmF₁x.toLp (fun ξ : ℝ ↦ (Complex.I * (ξ : ℂ)) • F₁ ξ)
  let lpF₁xx := hmF₁xx.toLp (fun ξ : ℝ ↦ (-((ξ : ℂ) ^ 2)) • F₁ ξ)
  let lpF₂ := hmF₂.toLp F₂
  let lpF₂x := hmF₂x.toLp (fun ξ : ℝ ↦ (Complex.I * (ξ : ℂ)) • F₂ ξ)
  let lpF₃ := hmF₃.toLp F₃
  let lpG₀ := hmG₀.toLp (fun ξ : ℝ ↦ (-(Complex.I * (ξ : ℂ))) • F₀ ξ)
  let lpG₀x := hmG₀x.toLp (fun ξ : ℝ ↦ ((ξ : ℂ) ^ 2) • F₀ ξ)
  let lpG₀xx := hmG₀xx.toLp (fun ξ : ℝ ↦ (Complex.I * (ξ : ℂ) ^ 3) • F₀ ξ)
  let lpG₁ := -lpF₁x
  let lpG₁x := -lpF₁xx
  let lpG₂ := -lpF₂x
  have hconjF₁ : ∀ᵐ ξ : ℝ ∂volume, conjCrossL2 (lpF₁ (-ξ)) = lpF₁ ξ := by
    have hqmp : QuasiMeasurePreserving (fun ξ : ℝ ↦ (-1 : ℝ) * ξ) volume volume :=
      Measure.quasiMeasurePreserving_smul volume (by norm_num : (-1 : ℝ) ≠ 0)
    filter_upwards [hmF₁.coeFn_toLp, hqmp.ae_eq_comp hmF₁.coeFn_toLp, hconj] with ξ h1 h2 hFc
    have h2' : lpF₁ (-ξ) = F₁ (-ξ) := by simpa only [Function.comp_apply, neg_one_mul] using h2
    apply Lp.ext
    have hstar_w : (fun y ↦ star ((φ (-ξ)).1 y)) =ᵐ[μY] (φ ξ).1 := by
      filter_upwards [coeFn_h2ZeroToCrossL2 (φ (-ξ)), coeFn_conjCrossL2 (F₀ (-ξ)),
        Lp.ext_iff.1 hFc, coeFn_h2ZeroToCrossL2 (φ ξ)] with y ha hb hc hd
      rw [← ha, ← hb, hc, hd]
    have hc₀ := (TauCeti.isInH1Interval_iff.1 (φ (-ξ)).2.isInH2Interval.1.star).1
    have hc₁ := (TauCeti.isInH1Interval_iff.1 (φ ξ).2.isInH2Interval.1).1
    have heq_Icc : EqOn (fun y ↦ star ((φ (-ξ)).1 y)) (φ ξ).1 I1 := by
      have hst := hstar_w
      dsimp only [μY] at hst
      rw [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hst
      exact Measure.eqOn_Icc_of_ae_eq volume (by norm_num) hst hc₀ hc₁
    have hd_eq : deriv (fun y ↦ star ((φ (-ξ)).1 y)) =ᵐ[μY] deriv (φ ξ).1 := by
      rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
      exact Eventually.of_forall fun y hy ↦ Filter.EventuallyEq.deriv_eq <|
        Filter.eventually_of_mem (Ioo_mem_nhds hy.1 hy.2) fun t ht ↦
          heq_Icc (Ioo_subset_Icc_self ht)
    have h0' : (fun y ↦ star (deriv (φ (-ξ)).1 y)) =ᵐ[μY]
        deriv (fun y ↦ star ((φ (-ξ)).1 y)) := by
      rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [(φ (-ξ)).2.isInH2Interval.1.ae_hasDerivAt neg_one_le_one] with y hu' hy
      have hI : y ∈ uIoc (-1 : ℝ) 1 := by
        rw [uIoc_of_le neg_one_le_one]; exact Ioo_subset_Ioc_self hy
      exact (by simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
        Complex.star_def] using
        Complex.conjCLE.hasFDerivAt.comp_hasDerivAt y (hu' hI) :
        HasDerivAt (fun t ↦ star ((φ (-ξ)).1 t)) (star (deriv (φ (-ξ)).1 y)) y).deriv.symm
    filter_upwards [coeFn_conjCrossL2 (lpF₁ (-ξ)), Lp.ext_iff.1 h2',
      coeFn_crossL2OfMemLp
        (TauCeti.isInL2Interval_iff.2 (φ (-ξ)).2.isInH2Interval.isInH1Interval.memLp_deriv),
      h0'.trans hd_eq,
      coeFn_crossL2OfMemLp
        (TauCeti.isInL2Interval_iff.2 (φ ξ).2.isInH2Interval.isInH1Interval.memLp_deriv),
      Lp.ext_iff.1 h1] with y ha h2y hb hd he hf
    rw [ha, h2y, hb, hd, ← he, hf]
  have hconjG₀ : ∀ᵐ ξ : ℝ ∂volume, conjCrossL2 (lpG₀ (-ξ)) = lpG₀ ξ := by
    have hqmp : QuasiMeasurePreserving (fun ξ : ℝ ↦ (-1 : ℝ) * ξ) volume volume :=
      Measure.quasiMeasurePreserving_smul volume (by norm_num : (-1 : ℝ) ≠ 0)
    filter_upwards [hmG₀.coeFn_toLp, hqmp.ae_eq_comp hmG₀.coeFn_toLp, hconj] with ξ h1 h2 hFc
    have h2' : lpG₀ (-ξ) = (-(Complex.I * ((-ξ : ℝ) : ℂ))) • F₀ (-ξ) := by
      simpa only [Function.comp_apply, neg_one_mul] using h2
    rw [h2', h1, conjCrossL2_smul_c, show star (-(Complex.I * ((-ξ : ℝ) : ℂ))) =
        -(Complex.I * (ξ : ℂ)) by simp, hFc]
  have hF₁x_ae : ∀ᵐ ξ : ℝ ∂volume, lpF₁x ξ = (Complex.I * (ξ : ℂ)) • lpF₁ ξ := by
    filter_upwards [hmF₁x.coeFn_toLp, hmF₁.coeFn_toLp] with ξ h1 h2; rw [h1, h2]
  have hF₁xx_ae : ∀ᵐ ξ : ℝ ∂volume, lpF₁xx ξ = (Complex.I * (ξ : ℂ)) • lpF₁x ξ := by
    filter_upwards [hmF₁xx.coeFn_toLp, hmF₁x.coeFn_toLp] with ξ h1 h2
    rw [h1, h2, smul_smul]; congr 1
    calc -((ξ : ℂ) ^ 2) = Complex.I ^ 2 * (ξ : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
      _ = (Complex.I * (ξ : ℂ)) * (Complex.I * (ξ : ℂ)) := by ring
  have hF₂x_ae : ∀ᵐ ξ : ℝ ∂volume, lpF₂x ξ = (Complex.I * (ξ : ℂ)) • lpF₂ ξ := by
    filter_upwards [hmF₂x.coeFn_toLp, hmF₂.coeFn_toLp] with ξ h1 h2; rw [h1, h2]
  have hG₀x_ae : ∀ᵐ ξ : ℝ ∂volume, lpG₀x ξ = (Complex.I * (ξ : ℂ)) • lpG₀ ξ := by
    filter_upwards [hmG₀x.coeFn_toLp, hmG₀.coeFn_toLp] with ξ h1 h2
    rw [h1, h2, smul_smul]; congr 1
    calc (ξ : ℂ) ^ 2 = -(Complex.I ^ 2 * (ξ : ℂ) ^ 2) := by rw [Complex.I_sq]; ring
      _ = (Complex.I * (ξ : ℂ)) * -(Complex.I * (ξ : ℂ)) := by ring
  have hG₀xx_ae : ∀ᵐ ξ : ℝ ∂volume, lpG₀xx ξ = (Complex.I * (ξ : ℂ)) • lpG₀x ξ := by
    filter_upwards [hmG₀xx.coeFn_toLp, hmG₀x.coeFn_toLp] with ξ h1 h2
    rw [h1, h2, smul_smul]; congr 1; ring
  have hG₁x_ae : ∀ᵐ ξ : ℝ ∂volume, lpG₁x ξ = (Complex.I * (ξ : ℂ)) • lpG₁ ξ := by
    filter_upwards [lp_neg_apply_ae lpF₁xx, lp_neg_apply_ae lpF₁x, hF₁xx_ae] with ξ h1 h2 h3
    rw [h1, h2, h3, smul_neg]
  have h_h2_v0 : ∀ᵐ ξ : ℝ ∂volume, ∃ w : ℝ → ℂ, IsInH2Interval w ∧
      w =ᵐ[μY] (lpF₁ ξ : ℝ → ℂ) ∧ deriv w =ᵐ[μY] (lpF₂ ξ : ℝ → ℂ) ∧
      deriv (deriv w) =ᵐ[μY] (lpF₃ ξ : ℝ → ℂ) := by
    filter_upwards [hh3, hmF₁.coeFn_toLp, hmF₂.coeFn_toLp, hmF₃.coeFn_toLp] with ξ h h1 h2 h3
    refine ⟨derivWithin (φ ξ).1 I1, h.1.isInH2Interval_derivWithin,
      (derivWithin_I1_eq_deriv_ae (φ ξ).1).trans
        ((coeFn_crossL2OfMemLp (TauCeti.isInL2Interval_iff.2
          (φ ξ).2.isInH2Interval.isInH1Interval.memLp_deriv)).symm.trans (Lp.ext_iff.1 h1.symm)),
      (deriv_derivWithin_I1_eq_deriv2_ae (φ ξ).1).trans
        (((TauCeti.isInL2Interval_iff.1
          (φ ξ).2.isInH2Interval.isInL2Interval_deriv2).coeFn_toLp.symm).trans
          (Lp.ext_iff.1 h2.symm)), ?_⟩
    have hF3_eq : F₃ ξ = crossL2OfMemLp (deriv3_l2_of_h3 h) := dite_eq_left h
    have hdd : deriv (deriv (derivWithin (φ ξ).1 I1)) =ᵐ[μY] deriv (deriv (deriv (φ ξ).1)) := by
      rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
      exact Eventually.of_forall fun y hy ↦ Filter.EventuallyEq.deriv_eq <|
        Filter.eventually_of_mem (Ioo_mem_nhds hy.1 hy.2) fun t ht ↦ by
          exact Filter.EventuallyEq.deriv_eq <|
            Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦
              derivWithin_of_mem_nhds
                (Filter.mem_of_superset (Ioo_mem_nhds hs.1 hs.2) Ioo_subset_Icc_self)
    exact hdd.trans ((coeFn_crossL2OfMemLp _).symm.trans
      ((Lp.ext_iff.1 hF3_eq.symm).trans (Lp.ext_iff.1 h3.symm)))
  have h_h2_v1 : ∀ᵐ ξ : ℝ ∂volume, ∃ w : ℝ → ℂ, IsInH2Interval w ∧
      w =ᵐ[μY] (lpG₀ ξ : ℝ → ℂ) ∧ deriv w =ᵐ[μY] (lpG₁ ξ : ℝ → ℂ) ∧
      deriv (deriv w) =ᵐ[μY] (lpG₂ ξ : ℝ → ℂ) := by
    filter_upwards [hmG₀.coeFn_toLp, lp_neg_apply_ae lpF₁x, hmF₁x.coeFn_toLp,
      lp_neg_apply_ae lpF₂x, hmF₂x.coeFn_toLp] with ξ h0 h1n h1 h2n h2
    refine ⟨(-(Complex.I * (ξ : ℂ))) • (φ ξ).1, (φ ξ).2.isInH2Interval.const_smul _, ?_, ?_, ?_⟩
    · rw [h0]; exact (crossL2_smul_ae (coeFn_h2ZeroToCrossL2 (φ ξ))).symm
    · have hneg : lpG₁ ξ = -((Complex.I * (ξ : ℂ)) • F₁ ξ) := h1n.trans (congrArg Neg.neg h1)
      rw [hneg]
      filter_upwards [ae_deriv_smul_const (φ ξ).2.isInH2Interval.isInH1Interval,
        Lp.coeFn_neg ((Complex.I * (ξ : ℂ)) • F₁ ξ),
        Lp.coeFn_smul (Complex.I * (ξ : ℂ)) (F₁ ξ),
        coeFn_crossL2OfMemLp (TauCeti.isInL2Interval_iff.2
          (φ ξ).2.isInH2Interval.isInH1Interval.memLp_deriv)] with y ha hb hc hd
      rw [ha, hb, Pi.neg_apply, hc, Pi.smul_apply, smul_eq_mul, hd]; ring
    · have hneg : lpG₂ ξ = -((Complex.I * (ξ : ℂ)) • F₂ ξ) := h2n.trans (congrArg Neg.neg h2)
      have hd_f2 : ((F₂ ξ : CrossSectionL2) : ℝ → ℂ) =ᵐ[μY] deriv (deriv (φ ξ).1) :=
        (TauCeti.isInL2Interval_iff.1
          (φ ξ).2.isInH2Interval.isInL2Interval_deriv2).coeFn_toLp
      rw [hneg]
      filter_upwards [ae_deriv2_smul_const (φ ξ).2.isInH2Interval,
        Lp.coeFn_neg ((Complex.I * (ξ : ℂ)) • F₂ ξ),
        Lp.coeFn_smul (Complex.I * (ξ : ℂ)) (F₂ ξ), hd_f2] with y ha hb hc hd
      rw [ha, hb, Pi.neg_apply, hc, Pi.smul_apply, smul_eq_mul, hd]; ring
  obtain ⟨v₀, hv₀_val, hv₀_x, hv₀_y, hv₀_xx, hv₀_xy, _, hv₀_yy, hv₀_norm⟩ :=
    exists_wkp2_of_fourierModes lpF₁ lpF₁x lpF₁xx lpF₂ lpF₂x lpF₃
      hconjF₁ hF₁x_ae hF₁xx_ae hF₂x_ae h_h2_v0
  obtain ⟨v₁, hv₁_val, hv₁_x, hv₁_y, hv₁_xx, hv₁_xy, _, hv₁_yy, hv₁_norm⟩ :=
    exists_wkp2_of_fourierModes lpG₀ lpG₀x lpG₀xx lpG₁ lpG₁x lpG₂
      hconjG₀ hG₀x_ae hG₀xx_ae hG₁x_ae h_h2_v1
  have hv₀_zero : Wkp.lowerOrder 1 v₀ ∈ wkp0Submodule volume channelStrip 2 1 := by
    refine mem_wkp0Strip_of_h1Zero_fourier (Wkp.lowerOrder 1 v₀) ?_
    have hfv₀ := stripRealFourierLI_realInvStripFourier lpF₁ hconjF₁
    filter_upwards [hmF₁.coeFn_toLp] with ξ hξ
    obtain ⟨w, hw_ae⟩ := h1Zero_of_derivWithin_h2Zero (φ ξ)
    refine ⟨w, hw_ae.trans ?_⟩
    rw [← Wkp.value_succ 1 v₀, hv₀_val, hfv₀, hξ]
    exact (coeFn_crossL2OfMemLp _).symm
  have hv₁_zero : Wkp.lowerOrder 1 v₁ ∈ wkp0Submodule volume channelStrip 2 1 := by
    refine mem_wkp0Strip_of_h1Zero_fourier (Wkp.lowerOrder 1 v₁) ?_
    have hfv₁ := stripRealFourierLI_realInvStripFourier lpG₀ hconjG₀
    filter_upwards [hmG₀.coeFn_toLp] with ξ hξ
    refine ⟨h2ZeroToH1ZeroL ((-(Complex.I * (ξ : ℂ))) • φ ξ), ?_⟩
    have hw_ae : ((h2ZeroToH1ZeroL ((-(Complex.I * (ξ : ℂ))) • φ ξ)).1 : ℝ → ℂ) =ᵐ[μY]
        (lpG₀ ξ : ℝ → ℂ) := by
      rw [hξ]; exact (crossL2_smul_ae (coeFn_h2ZeroToCrossL2 (φ ξ))).symm
    refine hw_ae.trans ?_
    rw [← Wkp.value_succ 1 v₁, hv₁_val, hfv₁]
  have hdiv0 : weakDivL (fun i : Fin 2 ↦ Wkp.lowerOrder 1 (![v₀, v₁] i)) = 0 := by
    rw [weakDivL_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero,
      partXL_zero_lowerOrder, partYL_zero_lowerOrder',
      ← Wkp.value_zero (Wkp.lowerOrder 0 (partXL 1 v₀)),
      ← Wkp.value_zero (Wkp.lowerOrder 0 (partYL 1 v₁)),
      ← Wkp.value_succ 0 (partXL 1 v₀), ← Wkp.value_succ 0 (partYL 1 v₁), hv₀_x, hv₁_y]
    apply Wkp.ext 0
    apply stripRealFourierLI.injective
    have hconjFx := conjCrossL2_smul_ae (fun ξ ↦ by simp) hconjF₁ hF₁x_ae
    have hconjG₁ : ∀ᵐ ξ : ℝ ∂volume, conjCrossL2 (lpG₁ (-ξ)) = lpG₁ ξ := by
      have hqmp : QuasiMeasurePreserving (fun ξ : ℝ ↦ (-1 : ℝ) * ξ) volume volume :=
        Measure.quasiMeasurePreserving_smul volume (by norm_num : (-1 : ℝ) ≠ 0)
      filter_upwards [lp_neg_apply_ae lpF₁x,
        hqmp.ae_eq_comp (lp_neg_apply_ae lpF₁x), hconjFx] with ξ h1 h2 h3
      have h2' : lpG₁ (-ξ) = -(lpF₁x (-ξ)) := by
        change (-lpF₁x : Lp CrossSectionL2 2 volume) (-ξ) =
          -((lpF₁x : Lp CrossSectionL2 2 volume) (-ξ))
        simpa only [Function.comp_apply, neg_one_mul] using h2
      rw [h2', map_neg, h3, h1]
    rw [Wkp.value_zero, Wkp.value_zero, map_add, map_zero,
      stripRealFourierLI_realInvStripFourier lpF₁x hconjFx,
      stripRealFourierLI_realInvStripFourier lpG₁ hconjG₁, add_neg_cancel]
  refine ⟨⟨![v₀, v₁], mem_stripH2Solenoidal_iff.2 ⟨fun i ↦ by fin_cases i <;> assumption, hdiv0⟩⟩,
    ?_, ?_, ?_⟩
  · have hfv₀ := stripRealFourierLI_realInvStripFourier lpF₁ hconjF₁
    filter_upwards [hmF₁.coeFn_toLp] with ξ hξ
    rw [Matrix.cons_val_zero, hv₀_val, hfv₀, hξ]
    exact coeFn_crossL2OfMemLp _
  · have hfv₁ := stripRealFourierLI_realInvStripFourier lpG₀ hconjG₀
    filter_upwards [hmG₀.coeFn_toLp] with ξ hξ
    rw [Matrix.cons_val_one, Matrix.cons_val_zero, hv₁_val, hfv₁, hξ]
    exact crossL2_smul_ae (coeFn_h2ZeroToCrossL2 (φ ξ))
  · change ‖v₀‖ ^ 2 + ‖v₁‖ ^ 2 ≤ 3 * ∫ ξ : ℝ, E3 ξ
    have hn_g1 : ‖lpG₁‖ ^ 2 = ‖lpF₁x‖ ^ 2 := by rw [norm_neg]
    have hn_g1x : ‖lpG₁x‖ ^ 2 = ‖lpF₁xx‖ ^ 2 := by rw [norm_neg]
    have hn_g2 : ‖lpG₂‖ ^ 2 = ‖lpF₂x‖ ^ 2 := by rw [norm_neg]
    rw [hn_g1, hn_g1x, hn_g2] at hv₁_norm
    have hi1 := (Lp.memLp lpF₁).integrable_norm_pow two_ne_zero
    have hi1x := (Lp.memLp lpF₁x).integrable_norm_pow two_ne_zero
    have hi1xx := (Lp.memLp lpF₁xx).integrable_norm_pow two_ne_zero
    have hi2 := (Lp.memLp lpF₂).integrable_norm_pow two_ne_zero
    have hi2x := (Lp.memLp lpF₂x).integrable_norm_pow two_ne_zero
    have hi3 := (Lp.memLp lpF₃).integrable_norm_pow two_ne_zero
    have hg0 := (Lp.memLp lpG₀).integrable_norm_pow two_ne_zero
    have hg0x := (Lp.memLp lpG₀x).integrable_norm_pow two_ne_zero
    have hg0xx := (Lp.memLp lpG₀xx).integrable_norm_pow two_ne_zero
    have hsum_le :
        ‖lpF₁‖ ^ 2 + ‖lpF₁x‖ ^ 2 + ‖lpF₂‖ ^ 2 + ‖lpF₁xx‖ ^ 2 + 2 * ‖lpF₂x‖ ^ 2 + ‖lpF₃‖ ^ 2 +
          (‖lpG₀‖ ^ 2 + ‖lpG₀x‖ ^ 2 + ‖lpF₁x‖ ^ 2 + ‖lpG₀xx‖ ^ 2 +
            2 * ‖lpF₁xx‖ ^ 2 + ‖lpF₂x‖ ^ 2) ≤
        3 * ∫ ξ : ℝ, E3 ξ := by
      rw [lp_norm_sq_eq_integral', lp_norm_sq_eq_integral', lp_norm_sq_eq_integral',
        lp_norm_sq_eq_integral', lp_norm_sq_eq_integral', lp_norm_sq_eq_integral',
        lp_norm_sq_eq_integral', lp_norm_sq_eq_integral', lp_norm_sq_eq_integral']
      rw [show 3 * ∫ ξ : ℝ, E3 ξ = ∫ ξ : ℝ, 3 * E3 ξ from
        (MeasureTheory.integral_const_mul 3 E3).symm]
      have ha12 : Integrable (fun ξ : ℝ ↦ ‖lpF₁ ξ‖ ^ 2 + 2 * ‖lpF₁x ξ‖ ^ 2) volume :=
        hi1.add (hi1x.const_mul 2)
      have ha123 : Integrable (fun ξ : ℝ ↦
          (‖lpF₁ ξ‖ ^ 2 + 2 * ‖lpF₁x ξ‖ ^ 2) + ‖lpF₂ ξ‖ ^ 2) volume :=
        ha12.add hi2
      have ha1234 : Integrable (fun ξ : ℝ ↦
          ((‖lpF₁ ξ‖ ^ 2 + 2 * ‖lpF₁x ξ‖ ^ 2) + ‖lpF₂ ξ‖ ^ 2) +
            3 * ‖lpF₁xx ξ‖ ^ 2) volume :=
        ha123.add (hi1xx.const_mul 3)
      have ha12345 : Integrable (fun ξ : ℝ ↦
          (((‖lpF₁ ξ‖ ^ 2 + 2 * ‖lpF₁x ξ‖ ^ 2) + ‖lpF₂ ξ‖ ^ 2) +
            3 * ‖lpF₁xx ξ‖ ^ 2) + 3 * ‖lpF₂x ξ‖ ^ 2) volume :=
        ha1234.add (hi2x.const_mul 3)
      have ha123456 : Integrable (fun ξ : ℝ ↦
          ((((‖lpF₁ ξ‖ ^ 2 + 2 * ‖lpF₁x ξ‖ ^ 2) + ‖lpF₂ ξ‖ ^ 2) +
            3 * ‖lpF₁xx ξ‖ ^ 2) + 3 * ‖lpF₂x ξ‖ ^ 2) + ‖lpF₃ ξ‖ ^ 2) volume :=
        ha12345.add hi3
      have ha1234567 : Integrable (fun ξ : ℝ ↦
          (((((‖lpF₁ ξ‖ ^ 2 + 2 * ‖lpF₁x ξ‖ ^ 2) + ‖lpF₂ ξ‖ ^ 2) +
            3 * ‖lpF₁xx ξ‖ ^ 2) + 3 * ‖lpF₂x ξ‖ ^ 2) + ‖lpF₃ ξ‖ ^ 2) + ‖lpG₀ ξ‖ ^ 2) volume :=
        ha123456.add hg0
      have ha12345678 : Integrable (fun ξ : ℝ ↦
          ((((((‖lpF₁ ξ‖ ^ 2 + 2 * ‖lpF₁x ξ‖ ^ 2) + ‖lpF₂ ξ‖ ^ 2) +
            3 * ‖lpF₁xx ξ‖ ^ 2) + 3 * ‖lpF₂x ξ‖ ^ 2) + ‖lpF₃ ξ‖ ^ 2) + ‖lpG₀ ξ‖ ^ 2) +
            ‖lpG₀x ξ‖ ^ 2) volume :=
        ha1234567.add hg0x
      have hLHS :
          (∫ ξ, ‖lpF₁ ξ‖ ^ 2) + (∫ ξ, ‖lpF₁x ξ‖ ^ 2) + (∫ ξ, ‖lpF₂ ξ‖ ^ 2) +
            (∫ ξ, ‖lpF₁xx ξ‖ ^ 2) + 2 * (∫ ξ, ‖lpF₂x ξ‖ ^ 2) + (∫ ξ, ‖lpF₃ ξ‖ ^ 2) +
            ((∫ ξ, ‖lpG₀ ξ‖ ^ 2) + (∫ ξ, ‖lpG₀x ξ‖ ^ 2) + (∫ ξ, ‖lpF₁x ξ‖ ^ 2) +
              (∫ ξ, ‖lpG₀xx ξ‖ ^ 2) + 2 * (∫ ξ, ‖lpF₁xx ξ‖ ^ 2) + (∫ ξ, ‖lpF₂x ξ‖ ^ 2)) =
          ∫ ξ : ℝ, (‖lpF₁ ξ‖ ^ 2 + 2 * ‖lpF₁x ξ‖ ^ 2 + ‖lpF₂ ξ‖ ^ 2 +
            3 * ‖lpF₁xx ξ‖ ^ 2 + 3 * ‖lpF₂x ξ‖ ^ 2 + ‖lpF₃ ξ‖ ^ 2 +
            ‖lpG₀ ξ‖ ^ 2 + ‖lpG₀x ξ‖ ^ 2 + ‖lpG₀xx ξ‖ ^ 2) := by
        symm
        rw [integral_add ha12345678 hg0xx, integral_add ha1234567 hg0x,
          integral_add ha123456 hg0, integral_add ha12345 hi3,
          integral_add ha1234 (hi2x.const_mul 3), integral_add ha123 (hi1xx.const_mul 3),
          integral_add ha12 hi2, integral_add hi1 (hi1x.const_mul 2),
          MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
          MeasureTheory.integral_const_mul]
        ring
      have hRHS_int : Integrable (fun ξ : ℝ ↦ 3 * E3 ξ) volume := hint.const_mul 3
      have ha_int : Integrable (fun ξ : ℝ ↦ ‖lpF₁ ξ‖ ^ 2 + 2 * ‖lpF₁x ξ‖ ^ 2 + ‖lpF₂ ξ‖ ^ 2 +
          3 * ‖lpF₁xx ξ‖ ^ 2 + 3 * ‖lpF₂x ξ‖ ^ 2 + ‖lpF₃ ξ‖ ^ 2 +
          ‖lpG₀ ξ‖ ^ 2 + ‖lpG₀x ξ‖ ^ 2 + ‖lpG₀xx ξ‖ ^ 2) volume :=
        ha12345678.add hg0xx
      rw [hLHS]
      refine integral_mono_ae ha_int hRHS_int ?_
      filter_upwards [hh3, hmF₁.coeFn_toLp, hmF₁x.coeFn_toLp, hmF₁xx.coeFn_toLp, hmF₂.coeFn_toLp,
        hmF₂x.coeFn_toLp, hmF₃.coeFn_toLp, hmG₀.coeFn_toLp, hmG₀x.coeFn_toLp, hmG₀xx.coeFn_toLp]
        with ξ h h1 h1x h1xx h2 h2x h3 hg0' hg0x' hg0xx'
      rw [h1, h1x, h1xx, h2, h2x, h3, hg0', hg0x', hg0xx']
      have hF3_eq : F₃ ξ = crossL2OfMemLp _ := dite_eq_left h
      rw [hF3_eq, norm_sq_crossL2OfMemLp, norm_sq_crossL2OfMemLp,
        norm_sq_smul_crossL2, norm_sq_crossL2OfMemLp,
        norm_sq_smul_crossL2, norm_sq_crossL2OfMemLp,
        show ‖F₂ ξ‖ ^ 2 = ∫ y in (-1 : ℝ)..1, ‖deriv (deriv (φ ξ).1) y‖ ^ 2 from
          h2ZeroComplex_norm_sq_apply (φ ξ),
        norm_sq_smul_crossL2, show ‖F₂ ξ‖ ^ 2 = ∫ y in (-1 : ℝ)..1,
          ‖deriv (deriv (φ ξ).1) y‖ ^ 2 from h2ZeroComplex_norm_sq_apply (φ ξ),
        norm_sq_smul_crossL2, norm_sq_smul_crossL2, norm_sq_smul_crossL2,
        intervalIntegral_norm_sq_h2ZeroToCrossL2]
      simp only [norm_neg, norm_mul, norm_pow, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, sq_abs]
      rw [show (ξ ^ 2) ^ 2 = ξ ^ 4 from by ring,
        show (|ξ| ^ 3) ^ 2 = ξ ^ 6 from by rw [pow_right_comm, sq_abs]; ring,
        hE3_split ξ h]
      obtain ⟨n3, n2, n1, n0⟩ := h_nn ξ
      have h12 := hp12 ξ
      have h01 := mul_le_mul_of_nonneg_left (hp01 ξ) (sq_nonneg ξ)
      nlinarith only [n3, n2, n1, n0, h12, h01, sq_nonneg ξ, sq_nonneg (ξ ^ 2), sq_nonneg (ξ ^ 3)]
    linarith only [hv₀_norm, hv₁_norm, hsum_le]

private lemma streamH2_energy_ptwise (v : StripH2Solenoidal) (ξ : ℝ) (ψ : H2ZeroComplex)
    (hh3 : IsInH3ZeroInterval ψ.1)
    (hv0' : (stripRealFourierLI (Wkp.value 2 (v.1 0)) ξ : ℝ → ℂ) =ᵐ[μY] deriv ψ.1)
    (hv1' : (stripRealFourierLI (Wkp.value 2 (v.1 1)) ξ : ℝ → ℂ) =ᵐ[μY]
      fun y ↦ -(Complex.I * (ξ : ℂ)) * ψ.1 y)
    (hd2 : deriv (deriv ψ.1) =ᵐ[μY]
      (stripRealFourierLI (Wkp.value 1 (partYL 1 (v.1 0))) ξ : ℝ → ℂ))
    (hd3 : deriv (deriv (deriv ψ.1)) =ᵐ[μY]
      (stripRealFourierLI (Wkp.value 0 (partYL 0 (partYL 1 (v.1 0)))) ξ : ℝ → ℂ))
    (hx0 : stripRealFourierLI (Wkp.value 0 (partXL 0 (Wkp.lowerOrder 1 (v.1 0)))) ξ =
      (Complex.I * (ξ : ℂ)) • stripRealFourierLI (Wkp.value 2 (v.1 0)) ξ)
    (hx1 : stripRealFourierLI (Wkp.value 0 (partXL 0 (Wkp.lowerOrder 1 (v.1 1)))) ξ =
      (Complex.I * (ξ : ℂ)) • stripRealFourierLI (Wkp.value 2 (v.1 1)) ξ)
    (hxy0 : stripRealFourierLI (Wkp.value 0 (partXL 0 (partYL 1 (v.1 0)))) ξ =
      (Complex.I * (ξ : ℂ)) •
        stripRealFourierLI (Wkp.value (0 + 1) (partYL 1 (v.1 0))) ξ)
    (hxx0 : stripRealFourierLI (Wkp.value 0 (partXL 0 (partXL 1 (v.1 0)))) ξ =
      (Complex.I * (ξ : ℂ)) •
        stripRealFourierLI (Wkp.value (0 + 1) (partXL 1 (v.1 0))) ξ)
    (hxx1 : stripRealFourierLI (Wkp.value 0 (partXL 0 (partXL 1 (v.1 1)))) ξ =
      (Complex.I * (ξ : ℂ)) •
        stripRealFourierLI (Wkp.value (0 + 1) (partXL 1 (v.1 1))) ξ) :
    ∫ y in (-1 : ℝ)..1,
        (‖deriv (deriv (deriv ψ.1)) y‖ ^ 2 +
          (1 + ξ ^ 2) * ‖deriv (deriv ψ.1) y‖ ^ 2 +
          (ξ ^ 2 + ξ ^ 4) * ‖deriv ψ.1 y‖ ^ 2 +
          (ξ ^ 4 + ξ ^ 6) * ‖ψ.1 y‖ ^ 2) =
      ‖stripRealFourierLI (Wkp.value 0 (partYL 0 (partYL 1 (v.1 0)))) ξ‖ ^ 2 +
      ‖stripRealFourierLI (Wkp.value 1 (partYL 1 (v.1 0))) ξ‖ ^ 2 +
      ‖stripRealFourierLI (Wkp.value 0 (partXL 0 (partYL 1 (v.1 0)))) ξ‖ ^ 2 +
      ‖stripRealFourierLI (Wkp.value 1 (partXL 1 (v.1 0))) ξ‖ ^ 2 +
      ‖stripRealFourierLI (Wkp.value 0 (partXL 0 (partXL 1 (v.1 0)))) ξ‖ ^ 2 +
      ‖stripRealFourierLI (Wkp.value 1 (partXL 1 (v.1 1))) ξ‖ ^ 2 +
      ‖stripRealFourierLI (Wkp.value 0 (partXL 0 (partXL 1 (v.1 1)))) ξ‖ ^ 2 := by
  have hnorm_eq (g : CrossSectionL2) (f : ℝ → ℂ) (hf : f =ᵐ[μY] (g : ℝ → ℂ)) :
      ‖g‖ ^ 2 = ∫ y in (-1 : ℝ)..1, ‖f y‖ ^ 2 := by
    rw [crossSectionL2_norm_sq, intervalIntegral.integral_of_le neg_one_le_one,
      intervalIntegral.integral_of_le neg_one_le_one, integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae (hf.mono fun _ hy ↦ by dsimp only; rw [hy])
  have he3 := hnorm_eq _ _ hd3
  have he2 := hnorm_eq _ _ hd2
  have he1 := hnorm_eq _ _ hv0'.symm
  have he0' := hnorm_eq _ _ hv1'.symm
  have he0 : ‖stripRealFourierLI (Wkp.value 2 (v.1 1)) ξ‖ ^ 2 =
      ξ ^ 2 * ∫ y in (-1 : ℝ)..1, ‖ψ.1 y‖ ^ 2 := by
    rw [he0']
    have hae : (fun y ↦ ‖-(Complex.I * (ξ : ℂ)) * ψ.1 y‖ ^ 2) =
        fun y ↦ ξ ^ 2 * ‖ψ.1 y‖ ^ 2 := funext fun y ↦ by
      rw [norm_mul, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, mul_pow, sq_abs]
    rw [hae, intervalIntegral.integral_const_mul]
  have hx_v0' : ‖stripRealFourierLI (Wkp.value 1 (partXL 1 (v.1 0))) ξ‖ ^ 2 =
      ξ ^ 2 * ∫ y in (-1 : ℝ)..1, ‖deriv ψ.1 y‖ ^ 2 := by
    have hval : Wkp.value 1 (partXL 1 (v.1 0)) =
        Wkp.value 0 (partXL 0 (Wkp.lowerOrder 1 (v.1 0))) := by
      rw [Wkp.value_succ 0 (partXL 1 (v.1 0)), ← partXL_zero_lowerOrder, Wkp.value_zero]
    rw [hval, hx0, norm_sq_smul_crossL2, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, sq_abs, he1]
  have hxy_v0' : ‖stripRealFourierLI (Wkp.value 0 (partXL 0 (partYL 1 (v.1 0)))) ξ‖ ^ 2 =
      ξ ^ 2 * ∫ y in (-1 : ℝ)..1, ‖deriv (deriv ψ.1) y‖ ^ 2 := by
    rw [hxy0, norm_sq_smul_crossL2, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, he2]
  have hxx_v0' : ‖stripRealFourierLI (Wkp.value 0 (partXL 0 (partXL 1 (v.1 0)))) ξ‖ ^ 2 =
      ξ ^ 4 * ∫ y in (-1 : ℝ)..1, ‖deriv ψ.1 y‖ ^ 2 := by
    rw [hxx0, norm_sq_smul_crossL2, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, hx_v0']; ring
  have hx_v1' : ‖stripRealFourierLI (Wkp.value 1 (partXL 1 (v.1 1))) ξ‖ ^ 2 =
      ξ ^ 4 * ∫ y in (-1 : ℝ)..1, ‖ψ.1 y‖ ^ 2 := by
    have hval : Wkp.value 1 (partXL 1 (v.1 1)) =
        Wkp.value 0 (partXL 0 (Wkp.lowerOrder 1 (v.1 1))) := by
      rw [Wkp.value_succ 0 (partXL 1 (v.1 1)), ← partXL_zero_lowerOrder, Wkp.value_zero]
    rw [hval, hx1, norm_sq_smul_crossL2, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, sq_abs, he0]; ring
  have hxx_v1' : ‖stripRealFourierLI (Wkp.value 0 (partXL 0 (partXL 1 (v.1 1)))) ξ‖ ^ 2 =
      ξ ^ 6 * ∫ y in (-1 : ℝ)..1, ‖ψ.1 y‖ ^ 2 := by
    rw [hxx1, norm_sq_smul_crossL2, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, hx_v1']; ring
  rw [streamH2_energy_split ξ ψ hh3, he3, he2, hxy_v0', hx_v0', hxx_v0', hx_v1', hxx_v1']
  ring

private lemma streamH2_h3_ae (v : StripH2Solenoidal) (φ : ℝ → H2ZeroComplex)
    (hv0_ae : ∀ᵐ ξ : ℝ ∂volume,
      (stripRealFourierLI (Wkp.value 2 (v.1 0)) ξ : ℝ → ℂ) =ᵐ[μY] deriv (φ ξ).1) :
    ∀ᵐ ξ : ℝ ∂volume,
      IsInH3ZeroInterval (φ ξ).1 ∧
      deriv (deriv (φ ξ).1) =ᵐ[μY]
        (stripRealFourierLI (Wkp.value 1 (partYL 1 (v.1 0))) ξ : ℝ → ℂ) ∧
      deriv (deriv (deriv (φ ξ).1)) =ᵐ[μY]
        (stripRealFourierLI (Wkp.value 0 (partYL 0 (partYL 1 (v.1 0)))) ξ : ℝ → ℂ) := by
  let vLo0 : Wkp volume channelStrip 2 1 := Wkp.lowerOrder 1 (v.1 0)
  have hv0_eq : Wkp.value 1 vLo0 = Wkp.value 2 (v.1 0) := (Wkp.value_succ 1 (v.1 0)).symm
  have hy0_eq : Wkp.value 0 (partYL 0 vLo0) = Wkp.value 1 (partYL 1 (v.1 0)) := by
    change Wkp.value 0 (partYL 0 (Wkp.lowerOrder 1 (v.1 0))) = _
    rw [partYL_zero_lowerOrder', Wkp.value_succ 0 (partYL 1 (v.1 0))]
  filter_upwards [hv0_ae,
    exists_h1_stripRealFourierLI_ae 0 vLo0,
    exists_h1_stripRealFourierLI_ae 0 (partYL 1 (v.1 0))]
    with ξ h0 ⟨w₁, hw₁_h1, hw₁_ae, hdw₁_ae⟩ ⟨w₂, hw₂_h1, hw₂_ae, hdw₂_ae⟩
  rw [hv0_eq] at hw₁_ae
  rw [hy0_eq] at hdw₁_ae
  have hd2_ae : deriv (deriv (φ ξ).1) =ᵐ[μY]
      (stripRealFourierLI (Wkp.value 1 (partYL 1 (v.1 0))) ξ : ℝ → ℂ) := by
    have hd_eq := deriv_h1_eq_ae_of_eq_ae (φ ξ).2.isInH2Interval.2 hw₁_h1
      ((derivWithin_I1_eq_deriv_ae (φ ξ).1).trans (h0.symm.trans hw₁_ae.symm))
    filter_upwards [deriv_derivWithin_I1_eq_deriv2_ae (φ ξ).1, hd_eq, hdw₁_ae] with y ha hb hc
    rw [← ha, hb, hc]
  have hg_ae : w₂ =ᵐ[μY] deriv (deriv (φ ξ).1) := hw₂_ae.trans hd2_ae.symm
  have hh3 : IsInH3Interval (φ ξ).1 :=
    isInH3Interval_of_deriv2_ae_eq (φ ξ).2.isInH2Interval hw₂_h1 hg_ae
  have hd3_ae : deriv (deriv (deriv (φ ξ).1)) =ᵐ[μY]
      (stripRealFourierLI (Wkp.value 0 (partYL 0 (partYL 1 (v.1 0)))) ξ : ℝ → ℂ) := by
    have hd_eq := deriv_h1_eq_ae_of_eq_ae hh3.2 hw₂_h1
      ((deriv2Within_I1_eq_deriv2_ae (φ ξ).1).trans hg_ae.symm)
    filter_upwards [deriv_deriv2Within_I1_eq_deriv3_ae (φ ξ).1, hd_eq, hdw₂_ae]
      with y ha hb hc
    rw [← ha, hb, hc]
  exact ⟨⟨hh3, (φ ξ).2⟩, hd2_ae, hd3_ae⟩

private lemma integral_sum7_norm_sq_fourier (u₁ u₂ u₃ u₄ u₅ u₆ u₇ : Lp ℝ 2 μStrip) :
    ∫ ξ : ℝ, (
      ‖stripRealFourierLI u₁ ξ‖ ^ 2 + ‖stripRealFourierLI u₂ ξ‖ ^ 2 +
      ‖stripRealFourierLI u₃ ξ‖ ^ 2 + ‖stripRealFourierLI u₄ ξ‖ ^ 2 +
      ‖stripRealFourierLI u₅ ξ‖ ^ 2 + ‖stripRealFourierLI u₆ ξ‖ ^ 2 +
      ‖stripRealFourierLI u₇ ξ‖ ^ 2) =
      ‖u₁‖ ^ 2 + ‖u₂‖ ^ 2 + ‖u₃‖ ^ 2 + ‖u₄‖ ^ 2 + ‖u₅‖ ^ 2 + ‖u₆‖ ^ 2 + ‖u₇‖ ^ 2 := by
  have i1 : Integrable (fun ξ : ℝ ↦ ‖stripRealFourierLI u₁ ξ‖ ^ 2) volume :=
    (Lp.memLp (stripRealFourierLI u₁)).integrable_norm_pow two_ne_zero
  have i2 : Integrable (fun ξ : ℝ ↦ ‖stripRealFourierLI u₂ ξ‖ ^ 2) volume :=
    (Lp.memLp (stripRealFourierLI u₂)).integrable_norm_pow two_ne_zero
  have i3 : Integrable (fun ξ : ℝ ↦ ‖stripRealFourierLI u₃ ξ‖ ^ 2) volume :=
    (Lp.memLp (stripRealFourierLI u₃)).integrable_norm_pow two_ne_zero
  have i4 : Integrable (fun ξ : ℝ ↦ ‖stripRealFourierLI u₄ ξ‖ ^ 2) volume :=
    (Lp.memLp (stripRealFourierLI u₄)).integrable_norm_pow two_ne_zero
  have i5 : Integrable (fun ξ : ℝ ↦ ‖stripRealFourierLI u₅ ξ‖ ^ 2) volume :=
    (Lp.memLp (stripRealFourierLI u₅)).integrable_norm_pow two_ne_zero
  have i6 : Integrable (fun ξ : ℝ ↦ ‖stripRealFourierLI u₆ ξ‖ ^ 2) volume :=
    (Lp.memLp (stripRealFourierLI u₆)).integrable_norm_pow two_ne_zero
  have i7 : Integrable (fun ξ : ℝ ↦ ‖stripRealFourierLI u₇ ξ‖ ^ 2) volume :=
    (Lp.memLp (stripRealFourierLI u₇)).integrable_norm_pow two_ne_zero
  have s12 : Integrable (fun ξ : ℝ ↦
      ‖stripRealFourierLI u₁ ξ‖ ^ 2 + ‖stripRealFourierLI u₂ ξ‖ ^ 2) volume := i1.add i2
  have s123 : Integrable (fun ξ : ℝ ↦
      (‖stripRealFourierLI u₁ ξ‖ ^ 2 + ‖stripRealFourierLI u₂ ξ‖ ^ 2) +
      ‖stripRealFourierLI u₃ ξ‖ ^ 2) volume := s12.add i3
  have s1234 : Integrable (fun ξ : ℝ ↦
      ((‖stripRealFourierLI u₁ ξ‖ ^ 2 + ‖stripRealFourierLI u₂ ξ‖ ^ 2) +
      ‖stripRealFourierLI u₃ ξ‖ ^ 2) + ‖stripRealFourierLI u₄ ξ‖ ^ 2) volume := s123.add i4
  have s12345 : Integrable (fun ξ : ℝ ↦
      (((‖stripRealFourierLI u₁ ξ‖ ^ 2 + ‖stripRealFourierLI u₂ ξ‖ ^ 2) +
      ‖stripRealFourierLI u₃ ξ‖ ^ 2) + ‖stripRealFourierLI u₄ ξ‖ ^ 2) +
      ‖stripRealFourierLI u₅ ξ‖ ^ 2) volume := s1234.add i5
  have s123456 : Integrable (fun ξ : ℝ ↦
      ((((‖stripRealFourierLI u₁ ξ‖ ^ 2 + ‖stripRealFourierLI u₂ ξ‖ ^ 2) +
      ‖stripRealFourierLI u₃ ξ‖ ^ 2) + ‖stripRealFourierLI u₄ ξ‖ ^ 2) +
      ‖stripRealFourierLI u₅ ξ‖ ^ 2) + ‖stripRealFourierLI u₆ ξ‖ ^ 2) volume := s12345.add i6
  rw [integral_add s123456 i7, integral_add s12345 i6, integral_add s1234 i5,
    integral_add s123 i4, integral_add s12 i3, integral_add i1 i2,
    ← lp_norm_sq_eq_integral', ← lp_norm_sq_eq_integral', ← lp_norm_sq_eq_integral',
    ← lp_norm_sq_eq_integral', ← lp_norm_sq_eq_integral', ← lp_norm_sq_eq_integral',
    ← lp_norm_sq_eq_integral',
    stripRealFourierLI.norm_map, stripRealFourierLI.norm_map, stripRealFourierLI.norm_map,
    stripRealFourierLI.norm_map, stripRealFourierLI.norm_map, stripRealFourierLI.norm_map,
    stripRealFourierLI.norm_map]

private lemma streamH2_forward_bound (v : StripH2Solenoidal) :
    ∫ ξ : ℝ, (
      ‖stripRealFourierLI (Wkp.value 0 (partYL 0 (partYL 1 (v.1 0)))) ξ‖ ^ 2 +
      ‖stripRealFourierLI (Wkp.value 1 (partYL 1 (v.1 0))) ξ‖ ^ 2 +
      ‖stripRealFourierLI (Wkp.value 0 (partXL 0 (partYL 1 (v.1 0)))) ξ‖ ^ 2 +
      ‖stripRealFourierLI (Wkp.value 1 (partXL 1 (v.1 0))) ξ‖ ^ 2 +
      ‖stripRealFourierLI (Wkp.value 0 (partXL 0 (partXL 1 (v.1 0)))) ξ‖ ^ 2 +
      ‖stripRealFourierLI (Wkp.value 1 (partXL 1 (v.1 1))) ξ‖ ^ 2 +
      ‖stripRealFourierLI (Wkp.value 0 (partXL 0 (partXL 1 (v.1 1)))) ξ‖ ^ 2) ≤
      2 * (‖v.1 0‖ ^ 2 + ‖v.1 1‖ ^ 2) := by
  rw [integral_sum7_norm_sq_fourier, Wkp.value_zero, Wkp.value_zero, Wkp.value_zero,
    Wkp.value_zero]
  have h2_0 := norm_sq_partials_le_wkp2 (v.1 0)
  have h2_1 := norm_sq_partials_le_wkp2 (v.1 1)
  have hnn1 : 0 ≤ ‖Wkp.value 1 (partYL 1 (v.1 1))‖ ^ 2 := sq_nonneg _
  have hnn2 : 0 ≤ ‖partYL 0 (partXL 1 (v.1 0))‖ ^ 2 := sq_nonneg _
  have hnn3 : 0 ≤ ‖partYL 0 (partXL 1 (v.1 1))‖ ^ 2 := sq_nonneg _
  have hnn4 : 0 ≤ ‖partXL 0 (partYL 1 (v.1 1))‖ ^ 2 := sq_nonneg _
  have hnn5 : 0 ≤ ‖partYL 0 (partYL 1 (v.1 1))‖ ^ 2 := sq_nonneg _
  linarith only [h2_0, h2_1, hnn1, hnn2, hnn3, hnn4, hnn5]

/-- **Forward stream-function / mode decomposition on `StripH2Solenoidal`**: every
`v ∈ StripH2Solenoidal` is represented in horizontal Fourier space by a measurable,
conjugate-symmetric family `φ : ℝ → H2ZeroComplex` with `φ ξ ∈ H³ ∩ H₀²` a.e. and
3rd-order modal energy bounded by `2 * (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2)`. -/
theorem exists_streamModes_of_stripH2Solenoidal (v : StripH2Solenoidal) :
    ∃ φ : ℝ → H2ZeroComplex,
      AEStronglyMeasurable (fun ξ : ℝ ↦ h2ZeroToCrossL2 (φ ξ)) volume ∧
      (∀ᵐ ξ : ℝ ∂volume,
        conjCrossL2 (h2ZeroToCrossL2 (φ (-ξ))) = h2ZeroToCrossL2 (φ ξ)) ∧
      (∀ᵐ ξ : ℝ ∂volume, IsInH3ZeroInterval (φ ξ).1) ∧
      Integrable (fun ξ : ℝ ↦
        ∫ y in (-1 : ℝ)..1,
          (‖deriv (deriv (deriv (φ ξ).1)) y‖ ^ 2 +
            (1 + ξ ^ 2) * ‖deriv (deriv (φ ξ).1) y‖ ^ 2 +
            (ξ ^ 2 + ξ ^ 4) * ‖deriv (φ ξ).1 y‖ ^ 2 +
            (ξ ^ 4 + ξ ^ 6) * ‖(φ ξ).1 y‖ ^ 2)) volume ∧
      (∀ᵐ ξ : ℝ ∂volume,
        (stripRealFourierLI (Wkp.value 2 (v.1 0)) ξ : ℝ → ℂ) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)]
          deriv (φ ξ).1) ∧
      (∀ᵐ ξ : ℝ ∂volume,
        (stripRealFourierLI (Wkp.value 2 (v.1 1)) ξ : ℝ → ℂ) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)]
          fun y ↦ -(Complex.I * (ξ : ℂ)) * (φ ξ).1 y) ∧
      ∫ ξ : ℝ, ∫ y in (-1 : ℝ)..1,
        (‖deriv (deriv (deriv (φ ξ).1)) y‖ ^ 2 +
          (1 + ξ ^ 2) * ‖deriv (deriv (φ ξ).1) y‖ ^ 2 +
          (ξ ^ 2 + ξ ^ 4) * ‖deriv (φ ξ).1 y‖ ^ 2 +
          (ξ ^ 4 + ξ ^ 6) * ‖(φ ξ).1 y‖ ^ 2) ≤
        2 * (‖v.1 0‖ ^ 2 + ‖v.1 1‖ ^ 2) := by
  let vLo : StripH1Solenoidal :=
    ⟨fun i ↦ Wkp.lowerOrder 1 (v.1 i),
      mem_stripH1Solenoidal_iff.2 (mem_stripH2Solenoidal_iff.1 v.2)⟩
  obtain ⟨φ, hmeas, hconj, _, hv0_ae, hv1_ae, _⟩ := exists_streamModes_of_stripH1Solenoidal vLo
  have hv0_eq : Wkp.value 1 (vLo.1 0) = Wkp.value 2 (v.1 0) := (Wkp.value_succ 1 (v.1 0)).symm
  have hv1_eq : Wkp.value 1 (vLo.1 1) = Wkp.value 2 (v.1 1) := (Wkp.value_succ 1 (v.1 1)).symm
  rw [hv0_eq] at hv0_ae
  rw [hv1_eq] at hv1_ae
  have h_h3_ae := streamH2_h3_ae v φ hv0_ae
  have hi_mode (w : Lp ℝ 2 μStrip) :
      Integrable (fun ξ : ℝ ↦ ‖stripRealFourierLI w ξ‖ ^ 2) volume :=
    (Lp.memLp (stripRealFourierLI w)).integrable_norm_pow two_ne_zero
  have hG_int : Integrable (fun ξ : ℝ ↦
      ‖stripRealFourierLI (Wkp.value 0 (partYL 0 (partYL 1 (v.1 0)))) ξ‖ ^ 2 +
      ‖stripRealFourierLI (Wkp.value 1 (partYL 1 (v.1 0))) ξ‖ ^ 2 +
      ‖stripRealFourierLI (Wkp.value 0 (partXL 0 (partYL 1 (v.1 0)))) ξ‖ ^ 2 +
      ‖stripRealFourierLI (Wkp.value 1 (partXL 1 (v.1 0))) ξ‖ ^ 2 +
      ‖stripRealFourierLI (Wkp.value 0 (partXL 0 (partXL 1 (v.1 0)))) ξ‖ ^ 2 +
      ‖stripRealFourierLI (Wkp.value 1 (partXL 1 (v.1 1))) ξ‖ ^ 2 +
      ‖stripRealFourierLI (Wkp.value 0 (partXL 0 (partXL 1 (v.1 1)))) ξ‖ ^ 2) volume :=
    (((((((hi_mode _).add (hi_mode _)).add (hi_mode _)).add (hi_mode _)).add
      (hi_mode _)).add (hi_mode _)).add (hi_mode _))
  have hE3_eq : (fun ξ : ℝ ↦ ∫ y in (-1 : ℝ)..1,
      (‖deriv (deriv (deriv (φ ξ).1)) y‖ ^ 2 +
        (1 + ξ ^ 2) * ‖deriv (deriv (φ ξ).1) y‖ ^ 2 +
        (ξ ^ 2 + ξ ^ 4) * ‖deriv (φ ξ).1 y‖ ^ 2 +
        (ξ ^ 4 + ξ ^ 6) * ‖(φ ξ).1 y‖ ^ 2)) =ᵐ[volume] fun ξ : ℝ ↦
      ‖stripRealFourierLI (Wkp.value 0 (partYL 0 (partYL 1 (v.1 0)))) ξ‖ ^ 2 +
      ‖stripRealFourierLI (Wkp.value 1 (partYL 1 (v.1 0))) ξ‖ ^ 2 +
      ‖stripRealFourierLI (Wkp.value 0 (partXL 0 (partYL 1 (v.1 0)))) ξ‖ ^ 2 +
      ‖stripRealFourierLI (Wkp.value 1 (partXL 1 (v.1 0))) ξ‖ ^ 2 +
      ‖stripRealFourierLI (Wkp.value 0 (partXL 0 (partXL 1 (v.1 0)))) ξ‖ ^ 2 +
      ‖stripRealFourierLI (Wkp.value 1 (partXL 1 (v.1 1))) ξ‖ ^ 2 +
      ‖stripRealFourierLI (Wkp.value 0 (partXL 0 (partXL 1 (v.1 1)))) ξ‖ ^ 2 := by
    have hx_v0 := stripRealFourierLI_partXL_ae 0 (vLo.1 0)
    have hx_v1 := stripRealFourierLI_partXL_ae 0 (vLo.1 1)
    have hxx_v0 := stripRealFourierLI_partXL_ae 0 (partXL 1 (v.1 0))
    have hxy_v0 := stripRealFourierLI_partXL_ae 0 (partYL 1 (v.1 0))
    have hxx_v1 := stripRealFourierLI_partXL_ae 0 (partXL 1 (v.1 1))
    filter_upwards [h_h3_ae, hv0_ae, hv1_ae, hx_v0, hx_v1, hxx_v0, hxy_v0, hxx_v1]
      with ξ ⟨hh3, hd2, hd3⟩ hv0' hv1' hx0 hx1 hxx0 hxy0 hxx1
    rw [hv0_eq] at hx0
    rw [hv1_eq] at hx1
    exact streamH2_energy_ptwise v ξ (φ ξ) hh3 hv0' hv1' hd2 hd3 hx0 hx1 hxy0 hxx0 hxx1
  refine ⟨φ, hmeas, hconj, h_h3_ae.mono fun _ h ↦ h.1, hG_int.congr hE3_eq.symm, hv0_ae, hv1_ae, ?_⟩
  rw [integral_congr_ae hE3_eq]
  exact streamH2_forward_bound v

end StreamH2Correspondence

end TauCeti.PDE.ChannelStokes
