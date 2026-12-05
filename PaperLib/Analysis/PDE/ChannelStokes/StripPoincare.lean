module

public import PaperLib.Analysis.PDE.ChannelStokes.StripPoincareBase
public import PaperLib.Analysis.PDE.ChannelStokes.FourierStripTrace
public import PaperLib.Analysis.PDE.ChannelStokes.StripPressure

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv

/-!
# Two-Dimensional Poincaré Lemma on the Channel Strip

This module proves the two-dimensional Poincaré / de Rham potential reconstruction theorem on the
infinite channel strip $S = \mathbb{R} \times (-1, 1)$: every weakly curl-free vector field
`G : Fin 2 → Wkp volume channelStrip 2 0` satisfying `⟪G 0, ∂_y φ⟫ = ⟪G 1, ∂_x φ⟫`
for all `φ ∈ 𝓓(channelStrip, ℝ)` is the weak gradient of a unique homogeneous pressure
`q : StripDotH1Quotient`.

## Main declarations

* `TauCeti.PDE.ChannelStokes.existsUnique_dotH1Quotient_of_curl_zero`
-/

public section
noncomputable section

open _root_.MeasureTheory Filter Set TopologicalSpace intervalIntegral
open scoped ContDiff Distributions ENNReal InnerProductSpace LineDeriv Topology

namespace TauCeti.PDE.ChannelStokes

open PaperLib.Analysis.PDE.ChannelStokes

private abbrev μY : Measure ℝ := volume.restrict (Ioo (-1 : ℝ) 1)

private abbrev μStrip : Measure (EuclideanSpace ℝ (Fin 2)) :=
  volume.restrict (channelStrip : Set (EuclideanSpace ℝ (Fin 2)))

private lemma neg_one_le_one : (-1 : ℝ) ≤ 1 := by norm_num

/-! ### Explicit Poincaré Potential Construction on `channelStrip` -/

section StripPoincareLemma

private lemma isFiniteMeasure_μY : IsFiniteMeasure μY :=
  isFiniteMeasure_restrict.2 (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)

private lemma isFiniteMeasure_channelSlice_poincare (a b : ℝ) :
    IsFiniteMeasure (volume.restrict (channelSlice a b : Set (EuclideanSpace ℝ (Fin 2)))) :=
  isFiniteMeasure_restrict.2 (isBounded_channelSlice a b).measure_lt_top.ne

private lemma cs_Ioo_bound {f : ℝ → ℝ} (hf : MemLp f 2 μY) :
    ∫ y in (-1 : ℝ)..1, |f y| ≤
      Real.sqrt 2 * (∫ y in (-1 : ℝ)..1, (f y) ^ 2) ^ ((1 : ℝ) / 2) := by
  have : IsFiniteMeasure μY := isFiniteMeasure_μY
  let F : Lp ℝ 2 μY := hf.toLp f
  let Fabs : Lp ℝ 2 μY := hf.abs.toLp |f|
  let O : Lp ℝ 2 μY := (memLp_const (1 : ℝ)).toLp (fun _ ↦ (1 : ℝ))
  have hinner : ‖⟪O, Fabs⟫_ℝ‖ ≤ ‖O‖ * ‖F‖ := by
    have h : ‖⟪O, Fabs⟫_ℝ‖ ≤ ‖O‖ * ‖Fabs‖ := norm_inner_le_norm O Fabs
    have hnorm : ‖Fabs‖ = ‖F‖ := by
      rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hf.abs.coeFn_toLp,
        eLpNorm_congr_ae hf.coeFn_toLp]
      exact congrArg ENNReal.toReal (eLpNorm_norm _ hf.aestronglyMeasurable)
    simpa only [hnorm] using h
  have hlhs : ∫ y in (-1 : ℝ)..1, |f y| = ⟪O, Fabs⟫_ℝ := by
    rw [L2.inner_def, intervalIntegral.integral_of_le neg_one_le_one,
      integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_const (1 : ℝ)).coeFn_toLp, hf.abs.coeFn_toLp] with y h1 h2
    rw [RCLike.inner_apply, conj_trivial, h1, h2, Pi.abs_apply, mul_one]
  have hO_sq : ‖O‖ ^ 2 = 2 := by
    rw [lp_norm_sq_eq_integral_poincare]
    have heq : ∫ y, ‖(O : ℝ → ℝ) y‖ ^ 2 ∂μY =
        ∫ _ in Ioo (-1 : ℝ) 1, (1 : ℝ) := by
      refine integral_congr_ae ?_
      filter_upwards [(memLp_const (1 : ℝ)).coeFn_toLp] with y hy
      rw [hy, norm_one, one_pow]
    rw [heq, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def,
      Real.volume_Ioo, ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  have hO : ‖O‖ = Real.sqrt 2 := by rw [← Real.sqrt_sq (norm_nonneg O), hO_sq]
  have hF_sq : ‖F‖ ^ 2 = ∫ y in (-1 : ℝ)..1, (f y) ^ 2 := by
    rw [lp_norm_sq_eq_integral_poincare, intervalIntegral.integral_of_le neg_one_le_one,
      integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with y hy
    rw [hy, Real.norm_eq_abs, sq_abs]
  have hF : ‖F‖ = (∫ y in (-1 : ℝ)..1, (f y) ^ 2) ^ ((1 : ℝ) / 2) := by
    rw [← hF_sq, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg F), Nat.cast_ofNat,
      show (2 : ℝ) * ((1 : ℝ) / 2) = 1 from by norm_num, Real.rpow_one]
  rw [hlhs, ← hO, ← hF]
  exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hinner)

private lemma integral_sq_bound_of_memLp_Ioo {f : ℝ → ℝ} (hf : MemLp f 2 μY) :
    (∫ y in (-1 : ℝ)..1, |f y|) ^ 2 ≤ 2 * ∫ y in (-1 : ℝ)..1, (f y) ^ 2 := by
  have hnn : 0 ≤ ∫ y in (-1 : ℝ)..1, (f y) ^ 2 :=
    intervalIntegral.integral_nonneg neg_one_le_one fun _ _ ↦ sq_nonneg _
  have hcs := cs_Ioo_bound hf
  have h1 : 0 ≤ ∫ y in (-1 : ℝ)..1, |f y| :=
    intervalIntegral.integral_nonneg neg_one_le_one fun _ _ ↦ abs_nonneg _
  have hsq := pow_le_pow_left₀ h1 hcs 2
  have hpow : ((∫ y in (-1 : ℝ)..1, (f y) ^ 2) ^ ((1 : ℝ) / 2)) ^ 2 =
      ∫ y in (-1 : ℝ)..1, (f y) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hnn, Nat.cast_ofNat,
      show (1 : ℝ) / 2 * 2 = 1 from by norm_num, Real.rpow_one]
  rw [mul_pow, Real.sq_sqrt (by norm_num), hpow] at hsq
  exact hsq

private lemma integrable_testFun_mul_lp (φ : 𝓓(channelStrip, ℝ)) (u : Lp ℝ 2 μStrip) :
    Integrable (fun p : EuclideanSpace ℝ (Fin 2) ↦ (φ : _ → ℝ) p * u p) μStrip := by
  obtain ⟨R, _, _, _, _, hbd⟩ := testFun_strip_eq_zero_outside_box φ
  let R1 : ℝ := R + 1
  have hbox_sub := channelSlice_subset_channelStrip (-R1) R1
  have : IsFiniteMeasure (volume.restrict (channelBox R1 : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isFiniteMeasure_channelSlice_poincare (-R1) R1
  have hu_box : Integrable (u : _ → ℝ) (volume.restrict (channelBox R1 : Set _)) :=
    ((Lp.memLp u).mono_measure (Measure.restrict_mono_set volume hbox_sub)).integrable one_le_two
  obtain ⟨M, _, hM⟩ := exists_bound_of_testFun φ
  have hmul_box : Integrable (fun p ↦ (φ : _ → ℝ) p * u p)
      (volume.restrict (channelBox R1 : Set _)) :=
    hu_box.bdd_mul φ.contDiff.continuous.aestronglyMeasurable
      (Eventually.of_forall fun p ↦ by simpa only [Real.norm_eq_abs] using hM p)
  have hsupp : ∀ p ∉ (channelBox R1 : Set (EuclideanSpace ℝ (Fin 2))),
      (φ : _ → ℝ) p * u p = 0 := by
    intro p hp
    have h0 : (φ : _ → ℝ) p = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hp <| by
      obtain ⟨hx, _⟩ := hbd p hm
      rw [SetLike.mem_coe, mem_channelSlice_iff]
      have hxs := abs_le.1 hx
      have hpS := φ.tsupport_subset hm
      rw [SetLike.mem_coe, mem_channelStrip_iff] at hpS
      exact ⟨by linarith, by linarith, hpS⟩
    rw [h0, zero_mul]
  have hstrip : IntegrableOn (fun p ↦ (φ : _ → ℝ) p * u p)
      (channelBox R1 : Set _) μStrip := by
    rw [IntegrableOn, Measure.restrict_restrict_of_subset hbox_sub]
    exact hmul_box
  exact hstrip.integrable_of_forall_notMem_eq_zero hsupp

private lemma wkp0_testFun_inner_eq_integral (u : Wkp volume channelStrip 2 0)
    (φ : 𝓓(channelStrip, ℝ)) :
    ⟪u, Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 0 φ⟫_ℝ =
      ∫ p, (φ : _ → ℝ) p * (u : _ → ℝ) p ∂μStrip := by
  change ⟪(u : Lp ℝ 2 μStrip),
    (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 0 φ : Lp ℝ 2 μStrip)⟫_ℝ = _
  rw [L2.inner_def]
  have hval := Wkp.value_ofTestFunctionₗ (mu := volume) (Omega := channelStrip) (p := 2) 0 φ
  rw [Wkp.value_zero] at hval
  have hae : ((Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 0 φ : Lp ℝ 2 μStrip) : _ → ℝ)
      =ᵐ[μStrip] (φ : _ → ℝ) := by
    rw [hval]; exact testFunctionLp_apply_ae 2 φ
  refine integral_congr_ae ?_
  filter_upwards [hae] with p hp
  rw [hp, RCLike.inner_apply, conj_trivial]

private lemma integrable_bump_mul_fiber {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg : AEStronglyMeasurable g μStrip) (hg_sq : MemLp g 2 μStrip) :
    ∀ᵐ x : ℝ ∂volume, MemLp (fun y ↦ g (pt2D x y)) 2 μY := by
  have hmp := measurePreserving_prodToStripEquiv
  have hcomp_sq : Integrable (fun q : ℝ × ℝ ↦ ‖g (pt2D q.1 q.2)‖ ^ 2)
      (volume.prod μY) := by
    simpa only [Function.comp_def, prodToStripEquiv_apply] using
      hmp.integrable_comp_of_integrable (hg_sq.integrable_norm_pow two_ne_zero)
  have hg_sm : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ g (pt2D q.1 q.2))
      (volume.prod μY) := by
    simpa only [Function.comp_def, prodToStripEquiv_apply] using
      hg.comp_measurePreserving hmp
  let g_mk : ℝ × ℝ → ℝ := hg_sm.mk _
  have hg_mk_meas : StronglyMeasurable g_mk := hg_sm.stronglyMeasurable_mk
  have hg_fib_ae : ∀ᵐ x : ℝ ∂volume,
      (fun y ↦ g (pt2D x y)) =ᵐ[μY] fun y ↦ g_mk (x, y) :=
    Measure.ae_ae_of_ae_prod hg_sm.ae_eq_mk
  filter_upwards [hg_fib_ae, hcomp_sq.prod_right_ae] with x hfib hint_sq
  have hsm : AEStronglyMeasurable (fun y ↦ g (pt2D x y)) μY :=
    (hg_mk_meas.comp_measurable
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable.congr hfib.symm
  exact memLp_two_iff_integrable_sq hsm |>.2 <| by
    simpa only [Real.norm_eq_abs, sq_abs] using hint_sq

private lemma memLp_slice_of_memLp_strip {E : Type*} [NormedAddCommGroup E]
    {f : EuclideanSpace ℝ (Fin 2) → E}
    (hf : MemLp f 2 μStrip) (a b : ℝ) :
    MemLp f 2 (volume.restrict (channelSlice a b : Set (EuclideanSpace ℝ (Fin 2)))) :=
  hf.mono_measure (Measure.restrict_mono_set volume (channelSlice_subset_channelStrip a b))

private lemma hasWeakLineDerivOn_slice_of_testFunction {a b : ℝ}
    {f g : EuclideanSpace ℝ (Fin 2) → ℝ} {v : EuclideanSpace ℝ (Fin 2)}
    (hf : MemLp f 2 (volume.restrict (channelSlice a b : Set _)))
    (hg : MemLp g 2 (volume.restrict (channelSlice a b : Set _)))
    (hid : ∀ φ : 𝓓(channelSlice a b, ℝ),
      ∫ p, (TestFunction.lineDerivCLM ℝ v φ : 𝓓(channelSlice a b, ℝ)) p * f p ∂volume =
        -∫ p, (φ : _ → ℝ) p * g p ∂volume) :
    HasWeakLineDerivOn volume (channelSlice a b) f g v := by
  have : IsFiniteMeasure (volume.restrict (channelSlice a b : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isFiniteMeasure_channelSlice_poincare a b
  have hf_int : IntegrableOn f (channelSlice a b : Set _) volume := hf.integrable one_le_two
  have hg_int : IntegrableOn g (channelSlice a b : Set _) volume := hg.integrable one_le_two
  refine hasWeakLineDerivOn_iff_testFunction.2 ⟨inferInstance,
    hf_int.locallyIntegrableOn, hg_int.locallyIntegrableOn, fun φ ↦ ?_⟩
  simpa only [smul_eq_mul, TestFunction.coe_lineDerivCLM] using hid φ

private lemma measurePreserving_prodToStripEquiv_base :
    MeasurePreserving prodToStripEquiv (volume.prod volume) volume := by
  have h1 : MeasurePreserving
      ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)) ∘ MeasurableEquiv.finTwoArrow.symm)
      (volume.prod volume) volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm.comp
      (volume_preserving_finTwoArrow ℝ).symm
  have hfun : ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)) ∘ MeasurableEquiv.finTwoArrow.symm) =
      (prodToStripEquiv : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)) := by
    ext ⟨x, y⟩ i
    rw [Function.comp_apply, prodToStripEquiv_apply]
    fin_cases i <;> simp [pt2D_def]
  exact hfun ▸ h1

private lemma measurePreserving_prodToStripEquiv_slice (a b : ℝ) :
    MeasurePreserving prodToStripEquiv ((volume.restrict (Ioo a b)).prod μY)
      (volume.restrict (channelSlice a b : Set (EuclideanSpace ℝ (Fin 2)))) := by
  have hpre : prodToStripEquiv ⁻¹' (channelSlice a b : Set (EuclideanSpace ℝ (Fin 2))) =
      Ioo a b ×ˢ Ioo (-1 : ℝ) 1 := by
    ext ⟨x, y⟩; simp [prodToStripEquiv_apply, mem_channelSlice_iff, mem_prod, and_assoc]
  rw [Measure.prod_restrict]
  simpa only [hpre] using
    measurePreserving_prodToStripEquiv_base.restrict_preimage (measurableSet_channelSlice a b)

private lemma prodToStripEquiv_symm_fst (p : EuclideanSpace ℝ (Fin 2)) :
    (prodToStripEquiv.symm p).1 = p 0 := by
  have h := prodToStripEquiv_apply (prodToStripEquiv.symm p)
  rw [prodToStripEquiv.apply_symm_apply] at h
  simpa [pt2D_zero] using congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h.symm

private lemma prodToStripEquiv_symm_snd (p : EuclideanSpace ℝ (Fin 2)) :
    (prodToStripEquiv.symm p).2 = p 1 := by
  have h := prodToStripEquiv_apply (prodToStripEquiv.symm p)
  rw [prodToStripEquiv.apply_symm_apply] at h
  simpa [pt2D_one] using congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) h.symm

private lemma integral_channelSlice_eq_iterated {a b : ℝ} (hab : a ≤ b)
    {h : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hh : Integrable h (volume.restrict (channelSlice a b : Set _))) :
    ∫ p in (channelSlice a b : Set _), h p =
      ∫ x in a..b, ∫ y in (-1 : ℝ)..1, h (pt2D x y) := by
  have hmp := measurePreserving_prodToStripEquiv_slice a b
  have hprod : Integrable (fun q : ℝ × ℝ ↦ h (pt2D q.1 q.2))
      ((volume.restrict (Ioo a b)).prod μY) := by
    simpa only [Function.comp_def, prodToStripEquiv_apply] using
      hmp.integrable_comp_of_integrable hh
  rw [← hmp.integral_comp']
  have hfun : (fun q : ℝ × ℝ ↦ h (prodToStripEquiv q)) = fun q ↦ h (pt2D q.1 q.2) :=
    funext fun q ↦ by rw [prodToStripEquiv_apply]
  change ∫ q, h (prodToStripEquiv q) ∂((volume.restrict (Ioo a b)).prod μY) = _
  rw [hfun, integral_prod _ hprod, intervalIntegral.integral_of_le hab,
    integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
  rw [intervalIntegral.integral_of_le neg_one_le_one, integral_Ioc_eq_integral_Ioo]

private lemma contDiff_pt2D_prod : ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ pt2D q.1 q.2) := by
  have heq : (fun q : ℝ × ℝ ↦ pt2D q.1 q.2) = fun q ↦ q.1 • eX + q.2 • eY := by
    ext ⟨x, y⟩ i; fin_cases i <;> simp [pt2D_def, eX_def, eY_def]
  rw [heq]; exact (contDiff_fst.smul contDiff_const).add (contDiff_snd.smul contDiff_const)

private lemma contDiff_pt2D_y (x : ℝ) : ContDiff ℝ ∞ (fun y : ℝ ↦ pt2D x y) := by
  have heq : (fun y : ℝ ↦ pt2D x y) = fun y ↦ x • eX + y • eY := by
    ext y i; fin_cases i <;> simp [pt2D_def, eX_def, eY_def]
  rw [heq]; exact contDiff_const.add (contDiff_id.smul contDiff_const)

private lemma continuousOn_primitive_Icc {g : ℝ → ℝ} (hg : MemLp g 2 μY) :
    ContinuousOn (fun r : ℝ ↦ ∫ s in (-1 : ℝ)..r, g s) (Icc (-1) 1) := by
  have : IsFiniteMeasure μY := isFiniteMeasure_μY
  let f_loc : ℝ → ℝ := Set.indicator (Ioo (-1 : ℝ) 1) g
  have hf_int : Integrable f_loc volume := by
    rw [integrable_indicator_iff measurableSet_Ioo]
    exact hg.integrable one_le_two
  have hprim := intervalIntegral.continuous_primitive (fun a b ↦ hf_int.intervalIntegrable) (-1)
  refine hprim.continuousOn.congr fun r hr ↦ ?_
  dsimp only
  rw [intervalIntegral.integral_of_le hr.1, intervalIntegral.integral_of_le hr.1,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  have hsI : s ∈ Ioo (-1 : ℝ) 1 := ⟨hs.1, hs.2.trans_le hr.2⟩
  simp [f_loc, hsI]

private lemma extend_testFun_slice_to_strip {a b : ℝ} (φ : 𝓓(channelSlice a b, ℝ)) :
    ∃ Φ : 𝓓(channelStrip, ℝ),
      (Φ : EuclideanSpace ℝ (Fin 2) → ℝ) = (φ : _ → ℝ) := by
  refine ⟨⟨φ, φ.contDiff, φ.hasCompactSupport,
    φ.tsupport_subset.trans (channelSlice_subset_channelStrip a b)⟩, rfl⟩

private lemma ae_prod_fst {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite ν] {p : α → Prop} (hp : ∀ᵐ a ∂μ, p a) :
    ∀ᵐ q : α × β ∂(μ.prod ν), p q.1 := by
  obtain ⟨s, hs_sub, hs_meas, hs_zero⟩ := exists_measurable_superset_of_null (ae_iff.1 hp)
  have hnull : (μ.prod ν) (s ×ˢ univ) = 0 := by rw [Measure.prod_prod, hs_zero, zero_mul]
  filter_upwards [compl_mem_ae_iff.2 hnull] with ⟨a, b⟩ hab
  exact by_contra fun h ↦ hab ⟨hs_sub h, trivial⟩

private lemma ae_prod_snd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite ν] {p : β → Prop} (hp : ∀ᵐ b ∂ν, p b) :
    ∀ᵐ q : α × β ∂(μ.prod ν), p q.2 := by
  obtain ⟨s, hs_sub, hs_meas, hs_zero⟩ := exists_measurable_superset_of_null (ae_iff.1 hp)
  have hnull : (μ.prod ν) (univ ×ˢ s) = 0 := by rw [Measure.prod_prod, hs_zero, mul_zero]
  filter_upwards [compl_mem_ae_iff.2 hnull] with ⟨a, b⟩ hab
  exact by_contra fun h ↦ hab ⟨trivial, hs_sub h⟩

/-- **Two-dimensional Poincaré lemma on the channel strip `S = ℝ × (-1, 1)`**:
every weakly curl-free vector field `G ∈ L^2(S; ℝ²)` is the weak gradient of a unique
homogeneous pressure `q ∈ StripDotH1Quotient`. -/
theorem existsUnique_dotH1Quotient_of_curl_zero
    (G : Fin 2 → Wkp volume channelStrip 2 0)
    (hcurl : ∀ φ : 𝓓(channelStrip, ℝ),
      ⟪G 0, Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 0
          (TestFunction.lineDerivCLM ℝ eY φ)⟫_ℝ =
        ⟪G 1, Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 0
          (TestFunction.lineDerivCLM ℝ eX φ)⟫_ℝ) :
    ∃! q : StripDotH1Quotient, ∀ i : Fin 2, DotH1Quotient.gradCoordL i q = G i := by
  have : IsFiniteMeasure μY := isFiniteMeasure_μY
  let g₀ : EuclideanSpace ℝ (Fin 2) → ℝ := (G 0 : _ → ℝ)
  let g₁ : EuclideanSpace ℝ (Fin 2) → ℝ := (G 1 : _ → ℝ)
  have hg₀_mem : MemLp g₀ 2 μStrip := Lp.memLp (G 0)
  have hg₁_mem : MemLp g₁ 2 μStrip := Lp.memLp (G 1)
  have hg₀_fib : ∀ᵐ x : ℝ ∂volume, MemLp (fun y ↦ g₀ (pt2D x y)) 2 μY :=
    integrable_bump_mul_fiber (Lp.aestronglyMeasurable (G 0)) hg₀_mem
  have hg₁_fib : ∀ᵐ x : ℝ ∂volume, MemLp (fun y ↦ g₁ (pt2D x y)) 2 μY :=
    integrable_bump_mul_fiber (Lp.aestronglyMeasurable (G 1)) hg₁_mem
  let hfun : ℝ → ℝ := fun s ↦
    ∫ t in (-1 : ℝ)..1, (bumpEven : ℝ → ℝ) t * g₀ (pt2D s t)
  let m : ℝ → ℝ := fun x ↦ ∫ s in (0 : ℝ)..x, hfun s
  let P : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun p ↦ ∫ s in (-1 : ℝ)..(p 1), g₁ (pt2D (p 0) s)
  let c₀ : ℝ → ℝ := fun x ↦
    ∫ r in (-1 : ℝ)..1, (bumpEven : ℝ → ℝ) r * P (pt2D x r)
  let qFun' : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ m (p 0) + P p - c₀ (p 0)
  obtain ⟨B, hB_nn, hB⟩ := exists_bound_of_testFun bumpEven
  have hmp := measurePreserving_prodToStripEquiv
  have hg₀_prod_sq : Integrable (fun q : ℝ × ℝ ↦ g₀ (pt2D q.1 q.2) ^ 2)
      (volume.prod μY) := by
    simpa only [Function.comp_def, prodToStripEquiv_apply] using
      hmp.integrable_comp_of_integrable hg₀_mem.integrable_sq
  have hg₁_prod_sq : Integrable (fun q : ℝ × ℝ ↦ g₁ (pt2D q.1 q.2) ^ 2)
      (volume.prod μY) := by
    simpa only [Function.comp_def, prodToStripEquiv_apply] using
      hmp.integrable_comp_of_integrable hg₁_mem.integrable_sq
  -- Step 1: `hfun ∈ L²(ℝ)`, hence locally integrable, so `m` is continuous.
  have hsm_hfun : AEStronglyMeasurable hfun volume := by
    have hprod_mul : AEStronglyMeasurable
        (fun q : ℝ × ℝ ↦ (bumpEven : ℝ → ℝ) q.2 * g₀ (pt2D q.1 q.2))
        (volume.prod μY) :=
      ((bumpEven.contDiff.continuous.aestronglyMeasurable).comp_snd).mul
        (by simpa only [Function.comp_def, prodToStripEquiv_apply] using
          (Lp.aestronglyMeasurable (G 0)).comp_measurePreserving hmp)
    have heq : hfun = fun s : ℝ ↦ ∫ t, (bumpEven : ℝ → ℝ) t * g₀ (pt2D s t) ∂μY :=
      funext fun s ↦ by
        dsimp only [hfun]
        rw [intervalIntegral.integral_of_le neg_one_le_one, integral_Ioc_eq_integral_Ioo]
    rw [heq]; exact hprod_mul.integral_prod_right'
  have hfun_sq_int : Integrable (fun s : ℝ ↦ (hfun s) ^ 2) volume := by
    have hdom : Integrable
        (fun s : ℝ ↦ (2 * B ^ 2) * ∫ t in (-1 : ℝ)..1, g₀ (pt2D s t) ^ 2)
        volume := by
      have hi : Integrable (fun s : ℝ ↦ ∫ t, g₀ (pt2D s t) ^ 2 ∂μY) volume :=
        hg₀_prod_sq.integral_prod_left
      have heq : (fun s : ℝ ↦ ∫ t, g₀ (pt2D s t) ^ 2 ∂μY) =
          fun s : ℝ ↦ ∫ t in (-1 : ℝ)..1, g₀ (pt2D s t) ^ 2 := funext fun s ↦ by
        rw [intervalIntegral.integral_of_le neg_one_le_one, integral_Ioc_eq_integral_Ioo]
      exact (heq ▸ hi).const_mul (2 * B ^ 2)
    refine hdom.mono' (hsm_hfun.pow 2) ?_
    filter_upwards [hg₀_fib] with s hs
    have hpt : (hfun s) ^ 2 ≤ (2 * B ^ 2) * ∫ t in (-1 : ℝ)..1, g₀ (pt2D s t) ^ 2 := by
      have habs : |hfun s| ≤ B * ∫ t in (-1 : ℝ)..1, |g₀ (pt2D s t)| := by
        dsimp only [hfun]
        have hi : IntervalIntegrable (fun t ↦ (bumpEven : ℝ → ℝ) t * g₀ (pt2D s t))
            volume (-1) 1 :=
          (intervalIntegrable_iff_integrableOn_Ioo_of_le neg_one_le_one).2 <|
            (hs.integrable one_le_two).bdd_mul bumpEven.contDiff.continuous.aestronglyMeasurable
              (.of_forall fun t ↦ by simpa only [Real.norm_eq_abs] using hB t)
        calc |∫ t in (-1 : ℝ)..1, (bumpEven : ℝ → ℝ) t * g₀ (pt2D s t)|
            ≤ ∫ t in (-1 : ℝ)..1, |(bumpEven : ℝ → ℝ) t * g₀ (pt2D s t)| :=
              intervalIntegral.abs_integral_le_integral_abs neg_one_le_one
          _ ≤ ∫ t in (-1 : ℝ)..1, B * |g₀ (pt2D s t)| := by
              refine intervalIntegral.integral_mono_on neg_one_le_one hi.abs
                ((intervalIntegrable_iff_integrableOn_Ioo_of_le neg_one_le_one).2
                  ((hs.integrable one_le_two).abs.const_mul B)) fun t _ ↦ ?_
              rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hB t) (abs_nonneg _)
          _ = B * ∫ t in (-1 : ℝ)..1, |g₀ (pt2D s t)| :=
              intervalIntegral.integral_const_mul _ _
      have hsq1 : (hfun s) ^ 2 ≤ (B * ∫ t in (-1 : ℝ)..1, |g₀ (pt2D s t)|) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      have hsq2 := integral_sq_bound_of_memLp_Ioo hs
      calc (hfun s) ^ 2
          ≤ B ^ 2 * (∫ t in (-1 : ℝ)..1, |g₀ (pt2D s t)|) ^ 2 := by nlinarith [hsq1]
        _ ≤ B ^ 2 * (2 * ∫ t in (-1 : ℝ)..1, g₀ (pt2D s t) ^ 2) :=
            mul_le_mul_of_nonneg_left hsq2 (sq_nonneg B)
        _ = (2 * B ^ 2) * ∫ t in (-1 : ℝ)..1, g₀ (pt2D s t) ^ 2 := by ring
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hpt
  have hfun_mem : MemLp hfun 2 volume := memLp_two_iff_integrable_sq hsm_hfun |>.2 <| by
    simpa only [Real.norm_eq_abs, sq_abs] using hfun_sq_int
  have hfun_intOn_Ioo (c d : ℝ) : IntegrableOn hfun (Ioo c d) volume := by
    have : IsFiniteMeasure (volume.restrict (Ioo c d)) :=
      isFiniteMeasure_restrict.2 (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
    exact (hfun_mem.mono_measure Measure.restrict_le_self).integrable one_le_two
  have hfun_int_interval (c d : ℝ) : IntervalIntegrable hfun volume c d := by
    rcases le_total c d with h | h
    · exact (intervalIntegrable_iff_integrableOn_Ioo_of_le h).2 (hfun_intOn_Ioo c d)
    · exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le h).2 (hfun_intOn_Ioo d c)).symm
  have hm_cont : Continuous m :=
    intervalIntegral.continuous_primitive hfun_int_interval 0
  -- Step 2: `P`, `c₀`, and `qFun'` lie in `L²(channelSlice a b)` for every `a, b`.
  have hg₁_prod_sm : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ g₁ (pt2D q.1 q.2))
      (volume.prod μY) := by
    simpa only [Function.comp_def, prodToStripEquiv_apply] using
      (Lp.aestronglyMeasurable (G 1)).comp_measurePreserving hmp
  let g₁_sm : ℝ × ℝ → ℝ := hg₁_prod_sm.mk _
  have hg₁_sm_meas : StronglyMeasurable g₁_sm := hg₁_prod_sm.stronglyMeasurable_mk
  have hg₁_sm_fib : ∀ᵐ x : ℝ ∂volume,
      (fun s ↦ g₁ (pt2D x s)) =ᵐ[μY] fun s ↦ g₁_sm (x, s) :=
    Measure.ae_ae_of_ae_prod hg₁_prod_sm.ae_eq_mk
  have hP_sm_prod : AEStronglyMeasurable
      (fun q : ℝ × ℝ ↦ ∫ s in (-1 : ℝ)..q.2, g₁ (pt2D q.1 s)) (volume.prod μY) := by
    let K : (ℝ × ℝ) × ℝ → ℝ := fun p ↦
      Set.indicator {z : ℝ × ℝ | z.2 ≤ z.1} (fun _ ↦ (1 : ℝ)) (p.1.2, p.2) *
        g₁_sm (p.1.1, p.2)
    have hK_sm : StronglyMeasurable K := by
      have hind : Measurable (fun p : (ℝ × ℝ) × ℝ ↦
          Set.indicator {z : ℝ × ℝ | z.2 ≤ z.1} (fun _ ↦ (1 : ℝ)) (p.1.2, p.2)) :=
        (measurable_const.indicator (measurableSet_le measurable_snd measurable_fst)).comp
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
      have hg_lift : StronglyMeasurable (fun p : (ℝ × ℝ) × ℝ ↦ g₁_sm (p.1.1, p.2)) :=
        hg₁_sm_meas.comp_measurable ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
      exact hind.stronglyMeasurable.mul hg_lift
    have heq :
        (fun q : ℝ × ℝ ↦ ∫ s in (-1 : ℝ)..q.2, g₁ (pt2D q.1 s)) =ᵐ[volume.prod μY]
        fun q : ℝ × ℝ ↦ ∫ s, K (q, s) ∂μY := by
      have hy_ae : ∀ᵐ q : ℝ × ℝ ∂(volume.prod μY), q.2 ∈ Ioo (-1 : ℝ) 1 :=
        ae_prod_snd (ae_restrict_mem measurableSet_Ioo)
      have hx_ae : ∀ᵐ q : ℝ × ℝ ∂(volume.prod μY),
          (fun s ↦ g₁ (pt2D q.1 s)) =ᵐ[μY] fun s ↦ g₁_sm (q.1, s) :=
        ae_prod_fst hg₁_sm_fib
      filter_upwards [hy_ae, hx_ae] with ⟨x, y⟩ hy hfib
      rw [intervalIntegral.integral_of_le hy.1.le, integral_Ioc_eq_integral_Ioo]
      have hset : ∫ s in Ioo (-1 : ℝ) y, g₁ (pt2D x s) =
          ∫ s in Ioo (-1 : ℝ) 1,
            Set.indicator (Ioo (-1 : ℝ) y) (fun s ↦ g₁ (pt2D x s)) s := by
        have hsub : Ioo (-1 : ℝ) y ⊆ Ioo (-1 : ℝ) 1 :=
          fun s hs ↦ ⟨hs.1, hs.2.trans hy.2⟩
        rw [setIntegral_indicator measurableSet_Ioo, inter_eq_right.2 hsub]
      rw [hset]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hfib,
        ae_restrict_of_ae (volume.ae_ne y)] with s hs hfs hsy
      by_cases hle : s ≤ y
      · have hlt : s < y := lt_of_le_of_ne hle hsy
        simp [K, hle, hfs, hs.1, hlt]
      · have hnot : s ∉ Ioo (-1 : ℝ) y := fun h ↦ hle h.2.le
        simp [K, hle, hnot]
    exact hK_sm.aestronglyMeasurable.integral_prod_right'.congr heq.symm
  have hc₀_sm : AEStronglyMeasurable c₀ volume := by
    have hmul_sm : AEStronglyMeasurable
        (fun q : ℝ × ℝ ↦
          (bumpEven : ℝ → ℝ) q.2 * ∫ s in (-1 : ℝ)..q.2, g₁ (pt2D q.1 s))
        (volume.prod μY) :=
      (bumpEven.contDiff.continuous.aestronglyMeasurable.comp_snd).mul hP_sm_prod
    refine hmul_sm.integral_prod_right'.congr (.of_forall fun x ↦ ?_)
    dsimp only [c₀, P]
    simp_rw [pt2D_zero, pt2D_one]
    rw [intervalIntegral.integral_of_le neg_one_le_one, integral_Ioc_eq_integral_Ioo]
  have hP_slice_memLp (a b : ℝ) :
      MemLp P 2 (volume.restrict (channelSlice a b : Set (EuclideanSpace ℝ (Fin 2)))) := by
    have hsm : AEStronglyMeasurable P
        (volume.restrict (channelSlice a b : Set (EuclideanSpace ℝ (Fin 2)))) := by
      have h1 : AEStronglyMeasurable P μStrip := by
        refine (hP_sm_prod.comp_measurePreserving hmp.symm).congr (.of_forall fun p ↦ ?_)
        simp only [Function.comp_def, P, prodToStripEquiv_symm_fst, prodToStripEquiv_symm_snd]
      exact h1.mono_measure
        (Measure.restrict_mono_set volume (channelSlice_subset_channelStrip a b))
    refine memLp_two_iff_integrable_sq hsm |>.2 ?_
    by_cases hab : b ≤ a
    · rw [coe_channelSlice_eq_empty hab, Measure.restrict_empty]; exact integrable_zero_measure
    push Not at hab
    have hprod_bound : Integrable
        (fun q : ℝ × ℝ ↦ 2 * ∫ s in (-1 : ℝ)..1, g₁ (pt2D q.1 s) ^ 2)
        ((volume.restrict (Ioo a b)).prod μY) := by
      have h1d : Integrable (fun x : ℝ ↦ 2 * ∫ s in (-1 : ℝ)..1, g₁ (pt2D x s) ^ 2)
          (volume.restrict (Ioo a b)) := by
        have hi : Integrable (fun x : ℝ ↦ ∫ s, g₁ (pt2D x s) ^ 2 ∂μY) volume :=
          hg₁_prod_sq.integral_prod_left
        have heq : (fun x : ℝ ↦ ∫ s, g₁ (pt2D x s) ^ 2 ∂μY) =
            fun x : ℝ ↦ ∫ s in (-1 : ℝ)..1, g₁ (pt2D x s) ^ 2 := funext fun x ↦ by
          rw [intervalIntegral.integral_of_le neg_one_le_one, integral_Ioc_eq_integral_Ioo]
        exact ((heq ▸ hi).mono_measure Measure.restrict_le_self).const_mul 2
      exact (h1d.mul_prod (integrable_const (1 : ℝ))).congr (.of_forall fun _ ↦ mul_one _)
    have hmp_ab := measurePreserving_prodToStripEquiv_slice a b
    rw [← hmp_ab.integrable_comp_emb prodToStripEquiv.measurableEmbedding]
    refine hprod_bound.mono' ?_ ?_
    · exact ((hsm.comp_measurePreserving hmp_ab).pow 2).congr (.of_forall fun _ ↦ rfl)
    · have hy_ae : ∀ᵐ q : ℝ × ℝ ∂((volume.restrict (Ioo a b)).prod μY),
          q.2 ∈ Ioo (-1 : ℝ) 1 :=
        ae_prod_snd (ae_restrict_mem measurableSet_Ioo)
      have hx_ae : ∀ᵐ q : ℝ × ℝ ∂((volume.restrict (Ioo a b)).prod μY),
          MemLp (fun s ↦ g₁ (pt2D q.1 s)) 2 μY :=
        ae_prod_fst (ae_restrict_of_ae hg₁_fib)
      filter_upwards [hy_ae, hx_ae] with ⟨x, y⟩ hy hfib
      simp only [Function.comp_def, prodToStripEquiv_apply, Real.norm_eq_abs]
      rw [abs_of_nonneg (sq_nonneg _)]
      have hpt_le : |P (pt2D x y)| ≤ ∫ s in (-1 : ℝ)..1, |g₁ (pt2D x s)| := by
        dsimp only [P]
        rw [pt2D_zero, pt2D_one, intervalIntegral.integral_of_le hy.1.le,
          intervalIntegral.integral_of_le neg_one_le_one,
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
        have hni : |∫ s in Ioo (-1 : ℝ) y, g₁ (pt2D x s)| ≤
            ∫ s in Ioo (-1 : ℝ) y, |g₁ (pt2D x s)| := by
          simpa only [Real.norm_eq_abs] using
            MeasureTheory.norm_integral_le_integral_norm
              (μ := volume.restrict (Ioo (-1 : ℝ) y)) (fun s ↦ g₁ (pt2D x s))
        exact hni.trans <| setIntegral_mono_set (hfib.integrable one_le_two).abs
          (.of_forall fun _ ↦ abs_nonneg _)
          (Eventually.of_forall fun s hs ↦ ⟨hs.1, hs.2.trans hy.2⟩)
      have hsq1 : (P (pt2D x y)) ^ 2 ≤ (∫ s in (-1 : ℝ)..1, |g₁ (pt2D x s)|) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hpt_le 2
      exact hsq1.trans (integral_sq_bound_of_memLp_Ioo hfib)
  have hc₀_sq_int : Integrable (fun x : ℝ ↦ (c₀ x) ^ 2) volume := by
    have hdom : Integrable
        (fun x : ℝ ↦ (8 * B ^ 2) * ∫ s in (-1 : ℝ)..1, g₁ (pt2D x s) ^ 2)
        volume := by
      have hi : Integrable (fun x : ℝ ↦ ∫ s, g₁ (pt2D x s) ^ 2 ∂μY) volume :=
        hg₁_prod_sq.integral_prod_left
      have heq : (fun x : ℝ ↦ ∫ s, g₁ (pt2D x s) ^ 2 ∂μY) =
          fun x : ℝ ↦ ∫ s in (-1 : ℝ)..1, g₁ (pt2D x s) ^ 2 := funext fun x ↦ by
        rw [intervalIntegral.integral_of_le neg_one_le_one, integral_Ioc_eq_integral_Ioo]
      exact (heq ▸ hi).const_mul (8 * B ^ 2)
    refine hdom.mono' (hc₀_sm.pow 2) ?_
    filter_upwards [hg₁_fib] with x hx
    have habs : |c₀ x| ≤ (2 * Real.sqrt 2 * B) *
        (∫ s in (-1 : ℝ)..1, g₁ (pt2D x s) ^ 2) ^ ((1 : ℝ) / 2) := by
      have hP_bd (r : ℝ) (hr : r ∈ Icc (-1 : ℝ) 1) :
          |P (pt2D x r)| ≤ ∫ s in (-1 : ℝ)..1, |g₁ (pt2D x s)| := by
        dsimp only [P]; rw [pt2D_zero, pt2D_one,
          intervalIntegral.integral_of_le hr.1, intervalIntegral.integral_of_le neg_one_le_one,
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
        have hni : |∫ s in Ioo (-1 : ℝ) r, g₁ (pt2D x s)| ≤
            ∫ s in Ioo (-1 : ℝ) r, |g₁ (pt2D x s)| := by
          simpa only [Real.norm_eq_abs] using
            MeasureTheory.norm_integral_le_integral_norm
              (μ := volume.restrict (Ioo (-1 : ℝ) r)) (fun s ↦ g₁ (pt2D x s))
        exact hni.trans <| setIntegral_mono_set (hx.integrable one_le_two).abs
          (.of_forall fun _ ↦ abs_nonneg _)
          (Eventually.of_forall fun s hs ↦ ⟨hs.1, hs.2.trans_le hr.2⟩)
      have hconst_int : ∫ _ in (-1 : ℝ)..1, (B * ∫ s in (-1 : ℝ)..1, |g₁ (pt2D x s)|) =
          (2 * B) * ∫ s in (-1 : ℝ)..1, |g₁ (pt2D x s)| := by
        rw [intervalIntegral.integral_const, sub_neg_eq_add]; ring
      have hP_cont : ContinuousOn (fun r ↦ P (pt2D x r)) (Icc (-1) 1) := by
        refine (continuousOn_primitive_Icc hx).congr fun r _ ↦ ?_
        dsimp only [P]; rw [pt2D_zero, pt2D_one]
      have hker_int : IntervalIntegrable
          (fun r ↦ (bumpEven : ℝ → ℝ) r * P (pt2D x r)) volume (-1) 1 :=
        (bumpEven.contDiff.continuous.continuousOn.mul hP_cont).intervalIntegrable_of_Icc
          neg_one_le_one
      calc |c₀ x| ≤ ∫ r in (-1 : ℝ)..1, |(bumpEven : ℝ → ℝ) r * P (pt2D x r)| :=
            intervalIntegral.abs_integral_le_integral_abs neg_one_le_one
        _ ≤ ∫ _ in (-1 : ℝ)..1, (B * ∫ s in (-1 : ℝ)..1, |g₁ (pt2D x s)|) := by
            refine intervalIntegral.integral_mono_on neg_one_le_one hker_int.abs
              intervalIntegrable_const fun r hr ↦ ?_
            rw [abs_mul]
            exact mul_le_mul (hB r) (hP_bd r hr) (abs_nonneg _) hB_nn
        _ = (2 * B) * ∫ s in (-1 : ℝ)..1, |g₁ (pt2D x s)| := hconst_int
        _ ≤ (2 * B) * (Real.sqrt 2 *
              (∫ s in (-1 : ℝ)..1, g₁ (pt2D x s) ^ 2) ^ ((1 : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left (cs_Ioo_bound hx) (by positivity)
        _ = (2 * Real.sqrt 2 * B) *
              (∫ s in (-1 : ℝ)..1, g₁ (pt2D x s) ^ 2) ^ ((1 : ℝ) / 2) := by ring
    have hnn : 0 ≤ ∫ s in (-1 : ℝ)..1, g₁ (pt2D x s) ^ 2 :=
      intervalIntegral.integral_nonneg neg_one_le_one fun _ _ ↦ sq_nonneg _
    have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    have hpow : ((∫ s in (-1 : ℝ)..1, g₁ (pt2D x s) ^ 2) ^ ((1 : ℝ) / 2)) ^ 2 =
        ∫ s in (-1 : ℝ)..1, g₁ (pt2D x s) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnn, Nat.cast_ofNat,
        show (1 : ℝ) / 2 * 2 = 1 from by norm_num, Real.rpow_one]
    have hrw : ((2 * Real.sqrt 2 * B) *
        (∫ s in (-1 : ℝ)..1, g₁ (pt2D x s) ^ 2) ^ ((1 : ℝ) / 2)) ^ 2 =
        (8 * B ^ 2) * ∫ s in (-1 : ℝ)..1, g₁ (pt2D x s) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), hpow]; ring
    exact hsq.trans_eq hrw
  have h1d_slice_memLp {f : ℝ → ℝ} (hf : MemLp f 2 volume) (a b : ℝ) :
      MemLp (fun p : EuclideanSpace ℝ (Fin 2) ↦ f (p 0)) 2
        (volume.restrict (channelSlice a b : Set (EuclideanSpace ℝ (Fin 2)))) := by
    by_cases hab : b ≤ a
    · rw [coe_channelSlice_eq_empty hab, Measure.restrict_empty]
      exact memLp_two_iff_integrable_sq (aestronglyMeasurable_zero_measure _) |>.2
        integrable_zero_measure
    push Not at hab
    have hmp_ab := measurePreserving_prodToStripEquiv_slice a b
    have hsm_prod : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ f q.1)
        ((volume.restrict (Ioo a b)).prod μY) :=
      (hf.aestronglyMeasurable.mono_measure Measure.restrict_le_self).comp_fst
    have hsm : AEStronglyMeasurable (fun p : EuclideanSpace ℝ (Fin 2) ↦ f (p 0))
        (volume.restrict (channelSlice a b : Set (EuclideanSpace ℝ (Fin 2)))) := by
      refine (hsm_prod.comp_measurePreserving hmp_ab.symm).congr (.of_forall fun p ↦ ?_)
      simp only [Function.comp_def, prodToStripEquiv_symm_fst]
    refine memLp_two_iff_integrable_sq hsm |>.2 ?_
    rw [← hmp_ab.integrable_comp_emb prodToStripEquiv.measurableEmbedding]
    have hcomp_eq : ((fun x : EuclideanSpace ℝ (Fin 2) ↦ f (x 0) ^ 2) ∘ prodToStripEquiv) =
        fun q : ℝ × ℝ ↦ f q.1 ^ 2 := funext fun ⟨x, y⟩ ↦ by
      simp only [Function.comp_def, prodToStripEquiv_apply, pt2D_zero]
    rw [hcomp_eq]
    exact ((hf.integrable_sq.mono_measure Measure.restrict_le_self).mul_prod
      (integrable_const (1 : ℝ))).congr (.of_forall fun _ ↦ mul_one _)
  have hc₀_mem : MemLp c₀ 2 volume :=
    memLp_two_iff_integrable_sq hc₀_sm |>.2 <| by
      simpa only [Real.norm_eq_abs, sq_abs] using hc₀_sq_int
  have hqFun_slice_memLp (a b : ℝ) :
      MemLp qFun' 2 (volume.restrict (channelSlice a b : Set (EuclideanSpace ℝ (Fin 2)))) := by
    have hm_slice : MemLp (fun p : EuclideanSpace ℝ (Fin 2) ↦ m (p 0)) 2
        (volume.restrict (channelSlice a b : Set (EuclideanSpace ℝ (Fin 2)))) := by
      have : IsFiniteMeasure
          (volume.restrict (channelSlice a b : Set (EuclideanSpace ℝ (Fin 2)))) :=
        isFiniteMeasure_channelSlice_poincare a b
      obtain ⟨M, hM⟩ :=
        (isCompact_Icc (a := min a b) (b := max a b)).exists_bound_of_continuousOn
        hm_cont.continuousOn
      exact (memLp_const M).mono'
        (hm_cont.comp (EuclideanSpace.proj (0 : Fin 2) :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous).aestronglyMeasurable
        ((ae_restrict_mem (measurableSet_channelSlice a b)).mono fun p hp ↦ by
          rw [SetLike.mem_coe, mem_channelSlice_iff] at hp
          rw [Real.norm_eq_abs]
          simpa only [Real.norm_eq_abs] using hM (p 0)
            ⟨min_le_of_left_le hp.1.le, le_max_of_le_right hp.2.1.le⟩)
    exact (hm_slice.add (hP_slice_memLp a b)).sub (h1d_slice_memLp hc₀_mem a b)
  -- Step 3: weak ∂_y qFun' = g₁ on every slice `channelSlice a b`.
  have hweak_y (a b : ℝ) :
      HasWeakLineDerivOn volume (channelSlice a b) qFun' g₁ eY := by
    refine hasWeakLineDerivOn_slice_of_testFunction (hqFun_slice_memLp a b)
      (memLp_slice_of_memLp_strip hg₁_mem a b) fun φ ↦ ?_
    by_cases hab : b ≤ a
    · have hemp := coe_channelSlice_eq_empty hab
      have h0 (χ : 𝓓(channelSlice a b, ℝ)) : (χ : _ → ℝ) = 0 := by
        ext p; exact image_eq_zero_of_notMem_tsupport fun hm ↦ by
          have := χ.tsupport_subset hm; rw [hemp] at this; exact this
      simp [h0 φ]
    push Not at hab
    have : IsFiniteMeasure
        (volume.restrict (channelSlice a b : Set (EuclideanSpace ℝ (Fin 2)))) :=
      isFiniteMeasure_channelSlice_poincare a b
    have φ_int : Integrable
        (fun p ↦ (TestFunction.lineDerivCLM ℝ eY φ : 𝓓(channelSlice a b, ℝ)) p * qFun' p)
        (volume.restrict (channelSlice a b : Set _)) := by
      let φy : 𝓓(channelSlice a b, ℝ) := TestFunction.lineDerivCLM ℝ eY φ
      obtain ⟨M, _, hM⟩ := exists_bound_of_testFun φy
      exact ((hqFun_slice_memLp a b).integrable one_le_two).bdd_mul
        φy.contDiff.continuous.aestronglyMeasurable
        (.of_forall fun p ↦ by simpa only [Real.norm_eq_abs] using hM p)
    have g_int : Integrable (fun p ↦ (φ : _ → ℝ) p * g₁ p)
        (volume.restrict (channelSlice a b : Set _)) := by
      obtain ⟨M, _, hM⟩ := exists_bound_of_testFun φ
      exact ((memLp_slice_of_memLp_strip hg₁_mem a b).integrable one_le_two).bdd_mul
        φ.contDiff.continuous.aestronglyMeasurable
        (.of_forall fun p ↦ by simpa only [Real.norm_eq_abs] using hM p)
    have hL_eq : ∫ p,
          (TestFunction.lineDerivCLM ℝ eY φ : 𝓓(channelSlice a b, ℝ)) p * qFun' p
          ∂volume =
        ∫ x in a..b, ∫ y in (-1 : ℝ)..1,
          (TestFunction.lineDerivCLM ℝ eY φ : 𝓓(channelSlice a b, ℝ)) (pt2D x y) *
            qFun' (pt2D x y) := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (channelSlice a b : Set _))
        fun p hp ↦ by
          have hz : (TestFunction.lineDerivCLM ℝ eY φ : 𝓓(channelSlice a b, ℝ)) p = 0 :=
            image_eq_zero_of_notMem_tsupport fun hm ↦ hp (φ.tsupport_subset
              (TestFunction.tsupport_lineDerivOp_subset φ eY
                (by simpa only [← TestFunction.lineDerivOp_eq_lineDerivCLM] using hm)))
          rw [hz, zero_mul]]
      exact integral_channelSlice_eq_iterated hab.le φ_int
    have hR_eq : ∫ p, (φ : _ → ℝ) p * g₁ p ∂volume =
        ∫ x in a..b, ∫ y in (-1 : ℝ)..1, (φ : _ → ℝ) (pt2D x y) * g₁ (pt2D x y) := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (channelSlice a b : Set _))
        fun p hp ↦ by
          rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hp (φ.tsupport_subset hm), zero_mul]]
      exact integral_channelSlice_eq_iterated hab.le g_int
    rw [hL_eq, hR_eq, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hg₁_fib] with x hx _
    have hderiv_y (y : ℝ) :
        HasDerivAt (fun t ↦ (φ : _ → ℝ) (pt2D x t))
          ((TestFunction.lineDerivCLM ℝ eY φ : 𝓓(channelSlice a b, ℝ)) (pt2D x y)) y := by
      have hpt : HasDerivAt (fun s : ℝ ↦ pt2D x s) eY y := by
        have heq : (fun s : ℝ ↦ pt2D x s) = fun s ↦ x • eX + s • eY := by
          ext s i; fin_cases i <;> simp [pt2D_def, eX_def, eY_def]
        rw [heq]; simpa using ((hasDerivAt_id y).smul_const eY).const_add (x • eX)
      have hd := (φ.contDiff.differentiable (by simp) (pt2D x y)).hasFDerivAt.comp_hasDerivAt y hpt
      have heq : (fderiv ℝ (φ : _ → ℝ) (pt2D x y)) eY =
          (TestFunction.lineDerivCLM ℝ eY φ : 𝓓(channelSlice a b, ℝ)) (pt2D x y) := by
        simp only [TestFunction.coe_lineDerivCLM]
        exact ((φ.contDiff.differentiable (by simp) (pt2D x y)).lineDeriv_eq_fderiv).symm
      exact heq ▸ hd
    have h1_zero : (φ : _ → ℝ) (pt2D x 1) = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ by
      have hs := φ.tsupport_subset hm
      rw [SetLike.mem_coe, mem_channelSlice_iff, pt2D_one] at hs; linarith [hs.2.2.2]
    have hm1_zero : (φ : _ → ℝ) (pt2D x (-1)) = 0 :=
      image_eq_zero_of_notMem_tsupport fun hm ↦ by
      have hs := φ.tsupport_subset hm
      rw [SetLike.mem_coe, mem_channelSlice_iff, pt2D_one] at hs; linarith [hs.2.2.1]
    have hdy_cont : Continuous
        (fun y ↦
          (TestFunction.lineDerivCLM ℝ eY φ : 𝓓(channelSlice a b, ℝ)) (pt2D x y)) :=
      (TestFunction.lineDerivCLM ℝ eY φ).contDiff.continuous.comp (contDiff_pt2D_y x).continuous
    have hconst_y : ∫ y in (-1 : ℝ)..1,
        (TestFunction.lineDerivCLM ℝ eY φ : 𝓓(channelSlice a b, ℝ)) (pt2D x y) *
          (m x - c₀ x) = 0 := by
      rw [intervalIntegral.integral_mul_const,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hderiv_y y)
          (hdy_cont.intervalIntegrable (-1) 1),
        h1_zero, hm1_zero, sub_self, zero_mul]
    have hP_part : ∫ y in (-1 : ℝ)..1,
        (TestFunction.lineDerivCLM ℝ eY φ : 𝓓(channelSlice a b, ℝ)) (pt2D x y) *
          P (pt2D x y) =
        -∫ y in (-1 : ℝ)..1, (φ : _ → ℝ) (pt2D x y) * g₁ (pt2D x y) := by
      have hcongr_p : (fun y ↦ (TestFunction.lineDerivCLM ℝ eY φ : 𝓓(channelSlice a b, ℝ))
            (pt2D x y) * P (pt2D x y)) =
          fun y ↦ (TestFunction.lineDerivCLM ℝ eY φ : 𝓓(channelSlice a b, ℝ)) (pt2D x y) *
            ∫ s in (-1 : ℝ)..y, g₁ (pt2D x s) := by
        ext y; dsimp only [P]; rw [pt2D_zero, pt2D_one]
      rw [hcongr_p]
      exact integral_deriv_mul_primitive_eq_neg neg_one_le_one (hx.integrable one_le_two)
        (fun y _ ↦ hderiv_y y) hdy_cont.continuousOn h1_zero
    have hsplit : (fun y ↦ (TestFunction.lineDerivCLM ℝ eY φ : 𝓓(channelSlice a b, ℝ))
          (pt2D x y) * qFun' (pt2D x y)) =
        fun y ↦ (TestFunction.lineDerivCLM ℝ eY φ : 𝓓(channelSlice a b, ℝ)) (pt2D x y) *
            (m x - c₀ x) +
          (TestFunction.lineDerivCLM ℝ eY φ : 𝓓(channelSlice a b, ℝ)) (pt2D x y) *
            P (pt2D x y) := by
      ext y; dsimp only [qFun']; rw [pt2D_zero]; ring
    have hi1 : IntervalIntegrable (fun y ↦ (TestFunction.lineDerivCLM ℝ eY φ :
        𝓓(channelSlice a b, ℝ)) (pt2D x y) * (m x - c₀ x)) volume (-1) 1 :=
      (hdy_cont.mul_const (m x - c₀ x)).intervalIntegrable (-1) 1
    have hi2 : IntervalIntegrable (fun y ↦ (TestFunction.lineDerivCLM ℝ eY φ :
        𝓓(channelSlice a b, ℝ)) (pt2D x y) * P (pt2D x y)) volume (-1) 1 := by
      have hP_cont : ContinuousOn (fun r ↦ P (pt2D x r)) (Icc (-1) 1) :=
        (continuousOn_primitive_Icc hx).congr fun r _ ↦ by
          dsimp only [P]; rw [pt2D_zero, pt2D_one]
      exact (hdy_cont.continuousOn.mul hP_cont).intervalIntegrable_of_Icc neg_one_le_one
    rw [hsplit, intervalIntegral.integral_add hi1 hi2, hconst_y, zero_add, hP_part]
  -- Step 4: weak ∂_x qFun' = g₀ on every slice `channelSlice a b`.
  have hweak_x (a b : ℝ) :
      HasWeakLineDerivOn volume (channelSlice a b) qFun' g₀ eX := by
    refine hasWeakLineDerivOn_slice_of_testFunction (hqFun_slice_memLp a b)
      (memLp_slice_of_memLp_strip hg₀_mem a b) fun φ ↦ ?_
    by_cases hab : b ≤ a
    · have hemp := coe_channelSlice_eq_empty hab
      have h0 (χ : 𝓓(channelSlice a b, ℝ)) : (χ : _ → ℝ) = 0 := by
        ext p; exact image_eq_zero_of_notMem_tsupport fun hm ↦ by
          have := χ.tsupport_subset hm; rw [hemp] at this; exact this
      simp [h0 φ]
    push Not at hab
    obtain ⟨Φ, hΦ⟩ := extend_testFun_slice_to_strip φ
    let ψ : 𝓓(channelStrip, ℝ) := testFunStripPrim Φ
    obtain ⟨R₀, hR₀_pos, _, _, _, hψ_bd⟩ := testFun_strip_eq_zero_outside_box ψ
    let R : ℝ := max (max |a| |b|) R₀ + 1
    have hR_pos : 0 < R := by positivity
    have haR : -R ≤ a := by
      have := neg_abs_le a; have := le_max_left |a| |b|
      linarith [le_max_left (max |a| |b|) R₀]
    have hbR : b ≤ R := by
      have := le_abs_self b; have := le_max_right |a| |b|
      linarith [le_max_left (max |a| |b|) R₀]
    have hR₀R : R₀ < R := by linarith [le_max_right (max |a| |b|) R₀]
    have hsub_ab_R : channelSlice a b ≤ channelBox R := channelSlice_mono haR hbR
    have hψ_supp : tsupport (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) ⊆ channelBox R := by
      intro p hp
      have h1 := abs_le.1 (hψ_bd p hp).1
      have h2 := ψ.tsupport_subset hp
      rw [SetLike.mem_coe, mem_channelStrip_iff] at h2
      rw [SetLike.mem_coe, mem_channelSlice_iff]
      exact ⟨by linarith, by linarith, h2⟩
    let ψ_box : 𝓓(channelBox R, ℝ) := ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, hψ_supp⟩
    let dψ_x_box : 𝓓(channelBox R, ℝ) := TestFunction.lineDerivCLM ℝ eX ψ_box
    have hdψ_x_eq : (dψ_x_box : EuclideanSpace ℝ (Fin 2) → ℝ) =
        (TestFunction.lineDerivCLM ℝ eX ψ : 𝓓(channelStrip, ℝ)) := by
      ext p; simp [dψ_x_box, ψ_box]
    have hy_box := (hweak_y (-R) R).integral_lineDeriv_smul_eq_neg_integral_smul dψ_x_box
    have hd_comm : ((TestFunction.lineDerivCLM ℝ eY dψ_x_box : 𝓓(channelBox R, ℝ)) :
          EuclideanSpace ℝ (Fin 2) → ℝ) =
        (TestFunction.lineDerivCLM ℝ eY (TestFunction.lineDerivCLM ℝ eX ψ :
          𝓓(channelStrip, ℝ)) : 𝓓(channelStrip, ℝ)) := by
      ext p; simp [TestFunction.coe_lineDerivCLM, hdψ_x_eq]
    let φbar : ℝ → ℝ := fun x ↦ ∫ r in (-1 : ℝ)..1, (Φ : _ → ℝ) (pt2D x r)
    let φbar' : ℝ → ℝ := fun x ↦ ∫ r in (-1 : ℝ)..1,
      (TestFunction.lineDerivCLM ℝ eX Φ : 𝓓(channelStrip, ℝ)) (pt2D x r)
    have hφbar_cont : Continuous φbar :=
      (contDiff_Icc_integral (Φ.contDiff.comp contDiff_pt2D_prod) neg_one_le_one).continuous
    have hφbar'_cont_all : Continuous φbar' :=
      (contDiff_Icc_integral
        ((TestFunction.lineDerivCLM ℝ eX Φ).contDiff.comp contDiff_pt2D_prod)
        neg_one_le_one).continuous
    have hφbar_deriv : ∀ x ∈ Icc (-R) R, HasDerivAt φbar (φbar' x) x :=
      fun x _ ↦ testFun_lineDeriv_eX_integral_y Φ x
    have hφbar_zero_outside : ∀ x : ℝ, R ≤ |x| → φbar x = 0 := by
      intro x hx; dsimp only [φbar]
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun r _ ↦ ?_,
        intervalIntegral.integral_zero]
      exact image_eq_zero_of_notMem_tsupport fun hm ↦ by
        have hs := φ.tsupport_subset (by simpa [← hΦ] using hm)
        rw [SetLike.mem_coe, mem_channelSlice_iff, pt2D_zero] at hs
        rcases le_or_gt 0 x with hx' | hx'
        · rw [abs_of_nonneg hx'] at hx; linarith
        · rw [abs_of_neg hx'] at hx; linarith
    have hφbar_R : φbar R = 0 := hφbar_zero_outside R (by rw [abs_of_pos hR_pos])
    have hφbar_mR : φbar (-R) = 0 :=
      hφbar_zero_outside (-R) (by rw [abs_neg, abs_of_pos hR_pos])
    have hφbar'_zero_outside : ∀ x : ℝ, R ≤ |x| → φbar' x = 0 := by
      intro x hx; dsimp only [φbar']
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun r _ ↦ ?_,
        intervalIntegral.integral_zero]
      exact image_eq_zero_of_notMem_tsupport fun hm ↦ by
        have hsub : tsupport ((TestFunction.lineDerivCLM ℝ eX Φ : 𝓓(channelStrip, ℝ)) :
            EuclideanSpace ℝ (Fin 2) → ℝ) ⊆ tsupport (Φ : _ → ℝ) := by
          simpa only [← TestFunction.lineDerivOp_eq_lineDerivCLM] using
            TestFunction.tsupport_lineDerivOp_subset Φ eX
        have hs := φ.tsupport_subset (by simpa [← hΦ] using hsub hm)
        rw [SetLike.mem_coe, mem_channelSlice_iff, pt2D_zero] at hs
        rcases le_or_gt 0 x with hx0 | hx0
        · rw [abs_of_nonneg hx0] at hx; linarith
        · rw [abs_of_neg hx0] at hx; linarith
    have hL_box : ∫ p,
          (TestFunction.lineDerivCLM ℝ eX φ : 𝓓(channelSlice a b, ℝ)) p * qFun' p
          ∂volume =
        ∫ p, (TestFunction.lineDerivCLM ℝ eX Φ : 𝓓(channelStrip, ℝ)) p *
          qFun' p ∂μStrip := by
      have heq_f :
          ((TestFunction.lineDerivCLM ℝ eX φ : 𝓓(channelSlice a b, ℝ)) : _ → ℝ) =
          (TestFunction.lineDerivCLM ℝ eX Φ : 𝓓(channelStrip, ℝ)) := by
        ext p; simp [hΦ]
      rw [heq_f, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (channelStrip : Set _))
        fun p hp ↦ by
          have hsub : tsupport ((TestFunction.lineDerivCLM ℝ eX Φ : 𝓓(channelStrip, ℝ)) :
              EuclideanSpace ℝ (Fin 2) → ℝ) ⊆ tsupport (Φ : _ → ℝ) := by
            simpa only [← TestFunction.lineDerivOp_eq_lineDerivCLM] using
              TestFunction.tsupport_lineDerivOp_subset Φ eX
          have h0 : (TestFunction.lineDerivCLM ℝ eX Φ : 𝓓(channelStrip, ℝ)) p = 0 :=
            image_eq_zero_of_notMem_tsupport fun hm ↦ hp (Φ.tsupport_subset (hsub hm))
          rw [h0, zero_mul]]
    have hR_box : ∫ p, (φ : _ → ℝ) p * g₀ p ∂volume =
        ∫ p, (Φ : _ → ℝ) p * g₀ p ∂μStrip := by
      have hsub_s : ∫ p, (Φ : _ → ℝ) p * g₀ p ∂μStrip =
          ∫ p, (Φ : _ → ℝ) p * g₀ p ∂volume :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp ↦ by
          rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hp (Φ.tsupport_subset hm), zero_mul]
      rw [hsub_s, hΦ]
    have : IsFiniteMeasure
        (volume.restrict (channelBox R : Set (EuclideanSpace ℝ (Fin 2)))) :=
      isFiniteMeasure_channelSlice_poincare (-R) R
    have hint_box_q : IntegrableOn qFun' (channelBox R : Set _) volume :=
      (hqFun_slice_memLp (-R) R).integrable one_le_two
    have hint_test_q (χ : 𝓓(channelStrip, ℝ))
        (hχ : tsupport (χ : _ → ℝ) ⊆ channelBox R) :
        Integrable (fun p ↦ (χ : _ → ℝ) p * qFun' p) μStrip := by
      obtain ⟨M, _, hM⟩ := exists_bound_of_testFun χ
      have h1 : Integrable (fun p ↦ (χ : _ → ℝ) p * qFun' p)
          (volume.restrict (channelBox R : Set _)) :=
        hint_box_q.bdd_mul χ.contDiff.continuous.aestronglyMeasurable
          (.of_forall fun p ↦ by simpa only [Real.norm_eq_abs] using hM p)
      have h2 : IntegrableOn (fun p ↦ (χ : _ → ℝ) p * qFun' p)
          (channelBox R : Set _) μStrip := by
        rw [IntegrableOn,
          Measure.restrict_restrict_of_subset (channelSlice_subset_channelStrip (-R) R)]
        exact h1
      exact h2.integrable_of_forall_notMem_eq_zero fun p hp ↦ by
        rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hp (hχ hm), zero_mul]
    have hsupp_dψ : tsupport ((TestFunction.lineDerivCLM ℝ eY
        (TestFunction.lineDerivCLM ℝ eX ψ : 𝓓(channelStrip, ℝ)) : 𝓓(channelStrip, ℝ)) :
          EuclideanSpace ℝ (Fin 2) → ℝ) ⊆ channelBox R := by
      have hsub1 : tsupport ((TestFunction.lineDerivCLM ℝ eY
          (TestFunction.lineDerivCLM ℝ eX ψ : 𝓓(channelStrip, ℝ)) :
            𝓓(channelStrip, ℝ)) :
            EuclideanSpace ℝ (Fin 2) → ℝ) ⊆
          tsupport
            ((TestFunction.lineDerivCLM ℝ eX ψ : 𝓓(channelStrip, ℝ)) : _ → ℝ) := by
        simpa only [← TestFunction.lineDerivOp_eq_lineDerivCLM] using
          TestFunction.tsupport_lineDerivOp_subset
            (TestFunction.lineDerivCLM ℝ eX ψ : 𝓓(channelStrip, ℝ)) eY
      have hsub2 : tsupport ((TestFunction.lineDerivCLM ℝ eX ψ : 𝓓(channelStrip, ℝ)) :
            EuclideanSpace ℝ (Fin 2) → ℝ) ⊆ tsupport (ψ : _ → ℝ) := by
        simpa only [← TestFunction.lineDerivOp_eq_lineDerivCLM] using
          TestFunction.tsupport_lineDerivOp_subset ψ eX
      exact (hsub1.trans hsub2).trans hψ_supp
    let bumpTerm : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦
      φbar' (p 0) * (bumpEven : ℝ → ℝ) (p 1)
    have hbumpTerm_zero_outside : ∀ p ∉ (channelBox R : Set (EuclideanSpace ℝ (Fin 2))),
        bumpTerm p = 0 := by
      intro p hp
      rw [SetLike.mem_coe, mem_channelSlice_iff] at hp
      by_cases hy : -1 < p 1 ∧ p 1 < 1
      · have hx : R ≤ |p 0| := by
          rcases le_or_gt (p 0) (-R) with h1 | h1
          · rw [abs_of_neg (by linarith)]; linarith
          · have h2 : R ≤ p 0 := by by_contra hlt; exact hp ⟨h1, lt_of_not_ge hlt, hy⟩
            rw [abs_of_nonneg (by linarith)]; exact h2
        dsimp only [bumpTerm]; rw [hφbar'_zero_outside (p 0) hx, zero_mul]
      · have h0 : (bumpEven : ℝ → ℝ) (p 1) = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm ↦ hy (bumpEven.tsupport_subset hm)
        dsimp only [bumpTerm]; rw [h0, mul_zero]
    have hbumpTerm_int : Integrable (fun p ↦ bumpTerm p * qFun' p) μStrip := by
      obtain ⟨M₁, hM₁⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
        hφbar'_cont_all.continuousOn
      have hM : ∀ p : EuclideanSpace ℝ (Fin 2), |bumpTerm p| ≤ max M₁ 0 * B := fun p ↦ by
        by_cases hx : |p 0| ≤ R
        · have h1 : |φbar' (p 0)| ≤ max M₁ 0 :=
            (by simpa only [Real.norm_eq_abs] using hM₁ (p 0) (abs_le.1 hx) :
              |φbar' (p 0)| ≤ M₁).trans (le_max_left _ _)
          dsimp only [bumpTerm]; rw [abs_mul]
          exact mul_le_mul h1 (hB (p 1)) (abs_nonneg _) (le_max_right _ _)
        · push Not at hx; dsimp only [bumpTerm]
          rw [hφbar'_zero_outside (p 0) hx.le, zero_mul, abs_zero]
          exact mul_nonneg (le_max_right _ _) hB_nn
      have hcont : Continuous bumpTerm :=
        (hφbar'_cont_all.comp (EuclideanSpace.proj (0 : Fin 2) :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous).mul
          (bumpEven.contDiff.continuous.comp (EuclideanSpace.proj (1 : Fin 2) :
            EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous)
      have h1 : Integrable (fun p ↦ bumpTerm p * qFun' p)
          (volume.restrict (channelBox R : Set _)) :=
        hint_box_q.bdd_mul hcont.aestronglyMeasurable
          (.of_forall fun p ↦ by simpa only [Real.norm_eq_abs] using hM p)
      have h2 : IntegrableOn (fun p ↦ bumpTerm p * qFun' p)
          (channelBox R : Set _) μStrip := by
        rw [IntegrableOn,
          Measure.restrict_restrict_of_subset (channelSlice_subset_channelStrip (-R) R)]
        exact h1
      exact h2.integrable_of_forall_notMem_eq_zero fun p hp ↦ by
        rw [hbumpTerm_zero_outside p hp, zero_mul]
    have hsplit_eq :
        (fun p ↦ (TestFunction.lineDerivCLM ℝ eX Φ : 𝓓(channelStrip, ℝ)) p * qFun' p) =
        fun p ↦ (TestFunction.lineDerivCLM ℝ eY (TestFunction.lineDerivCLM ℝ eX ψ :
            𝓓(channelStrip, ℝ)) : 𝓓(channelStrip, ℝ)) p * qFun' p +
              bumpTerm p * qFun' p := by
      ext p
      have h1 := testFunStripPrim_lineDeriv_eX_eY Φ p
      dsimp only [ψ, bumpTerm, φbar']
      linear_combination h1.symm * qFun' p
    have hdψ_int := hint_test_q (TestFunction.lineDerivCLM ℝ eY
      (TestFunction.lineDerivCLM ℝ eX ψ : 𝓓(channelStrip, ℝ)) :
        𝓓(channelStrip, ℝ)) hsupp_dψ
    have hbar_supp : ∀ p ∉ (channelBox R : Set (EuclideanSpace ℝ (Fin 2))),
        φbar (p 0) * (bumpEven : ℝ → ℝ) (p 1) * g₀ p = 0 := by
      intro p hp
      rw [SetLike.mem_coe, mem_channelSlice_iff] at hp
      by_cases hy : -1 < p 1 ∧ p 1 < 1
      · have hx0 : R ≤ |p 0| := by
          rcases le_or_gt (p 0) (-R) with h1 | h1
          · rw [abs_of_neg (by linarith)]; linarith
          · have h2 : R ≤ p 0 := by by_contra hlt; exact hp ⟨h1, lt_of_not_ge hlt, hy⟩
            rw [abs_of_nonneg (by linarith)]; exact h2
        rw [hφbar_zero_outside (p 0) hx0, zero_mul, zero_mul]
      · have h0 : (bumpEven : ℝ → ℝ) (p 1) = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm ↦ hy (bumpEven.tsupport_subset hm)
        rw [h0, mul_zero, zero_mul]
    have hbar_box_int : Integrable (fun p ↦ φbar (p 0) * (bumpEven : ℝ → ℝ) (p 1) * g₀ p)
        (volume.restrict (channelBox R : Set _)) := by
      have hbox_g0 : IntegrableOn g₀ (channelBox R : Set _) volume :=
        (memLp_slice_of_memLp_strip hg₀_mem (-R) R).integrable one_le_two
      obtain ⟨M₁, hM₁⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
        hφbar_cont.continuousOn
      refine hbox_g0.bdd_mul (c := max M₁ 0 * B) ?_ ?_
      · exact ((hφbar_cont.comp (EuclideanSpace.proj (0 : Fin 2) :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous).mul
          (bumpEven.contDiff.continuous.comp (EuclideanSpace.proj (1 : Fin 2) :
            EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous)).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem (measurableSet_channelSlice (-R) R)] with p hp
        rw [SetLike.mem_coe, mem_channelSlice_iff] at hp
        have h1 : |φbar (p 0)| ≤ max M₁ 0 :=
          (by simpa only [Real.norm_eq_abs] using hM₁ (p 0) ⟨hp.1.le, hp.2.1.le⟩ :
            |φbar (p 0)| ≤ M₁).trans (le_max_left _ _)
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul h1 (hB (p 1)) (abs_nonneg _) (le_max_right _ _)
    have hterm1 : ∫ p, (TestFunction.lineDerivCLM ℝ eY (TestFunction.lineDerivCLM ℝ eX ψ :
          𝓓(channelStrip, ℝ)) : 𝓓(channelStrip, ℝ)) p * qFun' p ∂μStrip =
        -∫ p, (Φ : _ → ℝ) p * g₀ p ∂μStrip +
          ∫ p, φbar (p 0) * (bumpEven : ℝ → ℝ) (p 1) * g₀ p ∂μStrip := by
      have hbox_1 : ∫ p, (TestFunction.lineDerivCLM ℝ eY (TestFunction.lineDerivCLM ℝ eX ψ :
            𝓓(channelStrip, ℝ)) : 𝓓(channelStrip, ℝ)) p * qFun' p ∂μStrip =
          ∫ p, (TestFunction.lineDerivCLM ℝ eY dψ_x_box : 𝓓(channelBox R, ℝ)) p * qFun' p
            ∂volume := by
        rw [← hd_comm]
        exact setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp ↦ by
          rw [hd_comm]
          have h0 : (TestFunction.lineDerivCLM ℝ eY (TestFunction.lineDerivCLM ℝ eX ψ :
              𝓓(channelStrip, ℝ)) : 𝓓(channelStrip, ℝ)) p = 0 :=
            image_eq_zero_of_notMem_tsupport fun hm ↦
              hp (channelSlice_subset_channelStrip (-R) R (hsupp_dψ hm))
          rw [h0, zero_mul]
      have hbox_2 : -∫ p, (dψ_x_box : 𝓓(channelBox R, ℝ)) p * g₁ p ∂volume =
          -∫ p, (TestFunction.lineDerivCLM ℝ eX ψ : 𝓓(channelStrip, ℝ)) p *
            g₁ p ∂μStrip := by
        congr 1; rw [hdψ_x_eq]
        refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp ↦ ?_).symm
        have hsub : tsupport ((TestFunction.lineDerivCLM ℝ eX ψ : 𝓓(channelStrip, ℝ)) :
            EuclideanSpace ℝ (Fin 2) → ℝ) ⊆ tsupport (ψ : _ → ℝ) := by
          simpa only [← TestFunction.lineDerivOp_eq_lineDerivCLM] using
            TestFunction.tsupport_lineDerivOp_subset ψ eX
        have h0 : (TestFunction.lineDerivCLM ℝ eX ψ : 𝓓(channelStrip, ℝ)) p = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm ↦ hp (ψ.tsupport_subset (hsub hm))
        rw [h0, zero_mul]
      have hcurl_ψ : ∫ p,
            (TestFunction.lineDerivCLM ℝ eX ψ : 𝓓(channelStrip, ℝ)) p * g₁ p
            ∂μStrip =
          ∫ p, (TestFunction.lineDerivCLM ℝ eY ψ : 𝓓(channelStrip, ℝ)) p *
            g₀ p ∂μStrip := by
        have hψ := (hcurl ψ).symm
        rw [wkp0_testFun_inner_eq_integral, wkp0_testFun_inner_eq_integral] at hψ
        exact hψ
      have hdy_ψ : ∫ p,
            (TestFunction.lineDerivCLM ℝ eY ψ : 𝓓(channelStrip, ℝ)) p * g₀ p
            ∂μStrip =
          ∫ p, (Φ : _ → ℝ) p * g₀ p ∂μStrip -
            ∫ p, φbar (p 0) * (bumpEven : ℝ → ℝ) (p 1) * g₀ p ∂μStrip := by
        have hi_Φ : Integrable (fun p ↦ (Φ : _ → ℝ) p * g₀ p) μStrip :=
          integrable_testFun_mul_lp Φ (G 0)
        have hi_bar :
            Integrable
              (fun p ↦ φbar (p 0) * (bumpEven : ℝ → ℝ) (p 1) * g₀ p) μStrip := by
          have hstrip_on :
              IntegrableOn (fun p ↦ φbar (p 0) * (bumpEven : ℝ → ℝ) (p 1) * g₀ p)
                (channelBox R : Set _) μStrip := by
            rw [IntegrableOn,
              Measure.restrict_restrict_of_subset (channelSlice_subset_channelStrip (-R) R)]
            exact hbar_box_int
          exact hstrip_on.integrable_of_forall_notMem_eq_zero hbar_supp
        have heq_dy :
            (fun p ↦ (TestFunction.lineDerivCLM ℝ eY ψ : 𝓓(channelStrip, ℝ)) p * g₀ p) =
            fun p ↦ (Φ : _ → ℝ) p * g₀ p -
              φbar (p 0) * (bumpEven : ℝ → ℝ) (p 1) * g₀ p := by
          ext p
          have h1 := testFunStripPrim_lineDeriv_eY Φ p
          dsimp only [ψ, φbar]
          linear_combination h1 * g₀ p
        rw [heq_dy, integral_sub hi_Φ hi_bar]
      rw [hbox_1]
      have hy_box' : ∫ p,
            (TestFunction.lineDerivCLM ℝ eY dψ_x_box : 𝓓(channelBox R, ℝ)) p *
            qFun' p ∂volume =
          -∫ p, (dψ_x_box : 𝓓(channelBox R, ℝ)) p * g₁ p ∂volume := by
        simpa only [smul_eq_mul, TestFunction.coe_lineDerivCLM] using hy_box
      rw [hy_box', hbox_2, hcurl_ψ, hdy_ψ]; ring
    have hterm2 : ∫ p, bumpTerm p * qFun' p ∂μStrip =
        -∫ p, φbar (p 0) * (bumpEven : ℝ → ℝ) (p 1) * g₀ p ∂μStrip := by
      have hL_fub : ∫ p, bumpTerm p * qFun' p ∂μStrip =
          ∫ x in (-R)..R,
            φbar' x * (∫ y in (-1 : ℝ)..1, (bumpEven : ℝ → ℝ) y * qFun' (pt2D x y)) := by
        have hbox_eq : ∫ p, bumpTerm p * qFun' p ∂μStrip =
            ∫ p in (channelBox R : Set _), bumpTerm p * qFun' p := by
          rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp ↦ by
            rw [hbumpTerm_zero_outside p hp, zero_mul]]
          rw [Measure.restrict_restrict_of_subset (channelSlice_subset_channelStrip (-R) R)]
        have hbox_int : Integrable (fun p ↦ bumpTerm p * qFun' p)
            (volume.restrict (channelBox R : Set _)) := by
          have h := hbumpTerm_int.integrableOn (s := (channelBox R : Set _))
          rwa [IntegrableOn,
            Measure.restrict_restrict_of_subset (channelSlice_subset_channelStrip (-R) R)] at h
        rw [hbox_eq, integral_channelSlice_eq_iterated (by linarith) hbox_int]
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun y _ ↦ ?_
        dsimp only [bumpTerm]; rw [pt2D_zero, pt2D_one]; ring
      have hinner_m (x : ℝ) (hx_mem : MemLp (fun s ↦ g₁ (pt2D x s)) 2 μY) :
          ∫ y in (-1 : ℝ)..1, (bumpEven : ℝ → ℝ) y * qFun' (pt2D x y) = m x := by
        have hP_cont : ContinuousOn (fun r ↦ P (pt2D x r)) (Icc (-1) 1) :=
          (continuousOn_primitive_Icc hx_mem).congr fun r _ ↦ by
            dsimp only [P]; rw [pt2D_zero, pt2D_one]
        have hi_m : IntervalIntegrable (fun y ↦ (bumpEven : ℝ → ℝ) y * (m x - c₀ x))
            volume (-1) 1 := (bumpEven.contDiff.continuous.mul_const _).intervalIntegrable (-1) 1
        have hi_P : IntervalIntegrable (fun y ↦ (bumpEven : ℝ → ℝ) y * P (pt2D x y))
            volume (-1) 1 :=
          (bumpEven.contDiff.continuous.continuousOn.mul hP_cont).intervalIntegrable_of_Icc
            neg_one_le_one
        have heq : (fun y ↦ (bumpEven : ℝ → ℝ) y * qFun' (pt2D x y)) =
            fun y ↦ (bumpEven : ℝ → ℝ) y * (m x - c₀ x) +
              (bumpEven : ℝ → ℝ) y * P (pt2D x y) := by
          ext y; dsimp only [qFun']; rw [pt2D_zero]; ring
        rw [heq, intervalIntegral.integral_add hi_m hi_P, intervalIntegral.integral_mul_const,
          integral_bumpEven, one_mul]
        change (m x - c₀ x) + c₀ x = m x; ring
      have hL_fub2 : ∫ x in (-R)..R,
            φbar' x * (∫ y in (-1 : ℝ)..1, (bumpEven : ℝ → ℝ) y * qFun' (pt2D x y)) =
          ∫ x in (-R)..R, φbar' x * m x := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [hg₁_fib] with x hx _; rw [hinner_m x hx]
      have hm_ibp : ∫ x in (-R)..R, φbar' x * m x = -∫ x in (-R)..R, φbar x * hfun x := by
        have hm_split (x : ℝ) : m x = m (-R) + ∫ s in (-R)..x, hfun s := by
          dsimp only [m]
          exact (intervalIntegral.integral_add_adjacent_intervals
            (hfun_int_interval 0 (-R)) (hfun_int_interval (-R) x)).symm
        have hm_const : ∫ x in (-R)..R, φbar' x * m (-R) = 0 := by
          rw [intervalIntegral.integral_mul_const,
            intervalIntegral.integral_eq_sub_of_hasDerivAt
              (fun x hx ↦ hφbar_deriv x (by rw [uIcc_of_le (by linarith)] at hx; exact hx))
              (hφbar'_cont_all.continuousOn.intervalIntegrable_of_Icc (by linarith)),
            hφbar_R, hφbar_mR, sub_self, zero_mul]
        have hi_c : IntervalIntegrable (fun x ↦ φbar' x * m (-R)) volume (-R) R :=
          (hφbar'_cont_all.continuousOn.mul continuousOn_const).intervalIntegrable_of_Icc
            (by linarith)
        have hi_p : IntervalIntegrable (fun x ↦ φbar' x * ∫ s in (-R)..x, hfun s)
            volume (-R) R := by
          have hm_prim := intervalIntegral.continuous_primitive hfun_int_interval (-R)
          exact (hφbar'_cont_all.continuousOn.mul hm_prim.continuousOn).intervalIntegrable_of_Icc
            (by linarith)
        have heq_mx : (fun x ↦ φbar' x * m x) =
            fun x ↦ φbar' x * m (-R) + φbar' x * ∫ s in (-R)..x, hfun s := by
          ext x; rw [hm_split x]; ring
        rw [heq_mx, intervalIntegral.integral_add hi_c hi_p, hm_const, zero_add]
        exact integral_deriv_mul_primitive_eq_neg (by linarith : -R ≤ R)
          (hfun_intOn_Ioo (-R) R) hφbar_deriv hφbar'_cont_all.continuousOn hφbar_R
      have hR_fub : ∫ p, φbar (p 0) * (bumpEven : ℝ → ℝ) (p 1) * g₀ p ∂μStrip =
          ∫ x in (-R)..R, φbar x * hfun x := by
        have hbox_eq : ∫ p, φbar (p 0) * (bumpEven : ℝ → ℝ) (p 1) * g₀ p ∂μStrip =
            ∫ p in (channelBox R : Set _),
              φbar (p 0) * (bumpEven : ℝ → ℝ) (p 1) * g₀ p := by
          rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp ↦ hbar_supp p hp,
            Measure.restrict_restrict_of_subset (channelSlice_subset_channelStrip (-R) R)]
        rw [hbox_eq, integral_channelSlice_eq_iterated (by linarith) hbar_box_int]
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        dsimp only [hfun]
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun y _ ↦ ?_
        rw [pt2D_zero, pt2D_one]; ring
      rw [hL_fub, hL_fub2, hm_ibp, hR_fub]
    rw [hL_box, hR_box, hsplit_eq, integral_add hdψ_int hbumpTerm_int, hterm1, hterm2]; ring
  -- Step 5: assemble `q ∈ StripDotH1Quotient` from `qFun'`.
  have hqFun_meas_strip : AEStronglyMeasurable qFun' μStrip := by
    change AEStronglyMeasurable qFun' (volume.restrict (channelStrip : Set _))
    rw [← iUnion_channelBox_eq_channelStrip, aestronglyMeasurable_iUnion_iff]
    exact fun n ↦ (hqFun_slice_memLp (-(n + 1 : ℝ)) (n + 1 : ℝ)).aestronglyMeasurable
  let qAE : EuclideanSpace ℝ (Fin 2) →ₘ[μStrip] ℝ := AEEqFun.mk qFun' hqFun_meas_strip
  have hqAE_ae : (qAE : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[μStrip] qFun' :=
    AEEqFun.coeFn_mk qFun' hqFun_meas_strip
  let gradVec : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun p ↦ pt2D (g₀ p) (g₁ p)
  have hgradVec_mem : MemLp gradVec 2 μStrip := by
    have hsm : AEStronglyMeasurable gradVec μStrip := by
      have hpair : AEStronglyMeasurable (fun p ↦ (g₀ p, g₁ p)) μStrip :=
        (Lp.aestronglyMeasurable (G 0)).prodMk (Lp.aestronglyMeasurable (G 1))
      exact contDiff_pt2D_prod.continuous.comp_aestronglyMeasurable hpair
    refine ((Lp.memLp (G 0)).norm.add (Lp.memLp (G 1)).norm).mono hsm (.of_forall fun p ↦ ?_)
    have hsq : ‖gradVec p‖ ^ 2 = ‖g₀ p‖ ^ 2 + ‖g₁ p‖ ^ 2 := by
      dsimp only [gradVec]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, pt2D_zero, pt2D_one]
    have hle : ‖gradVec p‖ ≤ ‖g₀ p‖ + ‖g₁ p‖ := by
      nlinarith [norm_nonneg (gradVec p), norm_nonneg (g₀ p), norm_nonneg (g₁ p)]
    change _ ≤ ‖‖g₀ p‖ + ‖g₁ p‖‖
    rwa [Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  have hweak_ab (a b : ℝ) :
      HasWeakFDerivOn volume (channelSlice a b) qFun' (fun p ↦ innerSL ℝ (gradVec p)) := by
    refine hasWeakFDerivOn_iff.2 fun v ↦ ?_
    have hv : v = v 0 • eX + v 1 • eY := by
      ext i; fin_cases i <;> simp [eX_def, eY_def]
    have hsm : (fun p ↦ innerSL ℝ (gradVec p) v) = v 0 • g₀ + v 1 • g₁ := by
      ext p
      simp only [innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply,
        conj_trivial, gradVec, pt2D_zero, pt2D_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hsm]; conv_rhs => rw [hv]
    exact ((hweak_x a b).smul_direction (v 0)).add_direction ((hweak_y a b).smul_direction (v 1))
  have hloc : IsInLocalWkp 1 (qAE : EuclideanSpace ℝ (Fin 2) → ℝ) := by
    refine (isInLocalWkp_def 1 _).2 fun a b _ ↦ ?_
    let q_mem := hqFun_slice_memLp a b
    let g_mem := memLp_slice_of_memLp_strip hgradVec_mem a b
    let w : Wkp volume (channelSlice a b) 2 1 :=
      W1p.mk q_mem.toLp g_mem.toLp
        (((hweak_ab a b).congr_ae q_mem.coeFn_toLp.symm).congr_ae_deriv
          (g_mem.coeFn_toLp.symm.mono fun p hp ↦ by dsimp only; rw [hp]))
    refine ⟨w, ?_⟩
    rw [Wkp.value_one]
    change (W1p.value (W1p.mk q_mem.toLp g_mem.toLp _) : _ → ℝ) =ᵐ[_] _
    rw [W1p.value_mk]
    exact q_mem.coeFn_toLp.trans
      (ae_restrict_of_ae_restrict_of_subset (channelSlice_subset_channelStrip a b) hqAE_ae.symm)
  have hgrad_ae : (stripLocalGrad hloc : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      =ᵐ[μStrip] gradVec := by
    refine (ae_restrict_iff' measurableSet_channelStrip).2 ?_
    have hbox (n : ℕ) : ∀ᵐ p ∂volume, p ∈ (channelBox (n + 1 : ℝ) : Set _) →
        (stripLocalGrad hloc : _ → _) p = gradVec p := by
      refine (ae_restrict_iff' (measurableSet_channelSlice _ _)).1 ?_
      have hgrad_eq : (W1p.gradient (sliceWkp hloc (-(n + 1 : ℝ)) (n + 1 : ℝ)) :
            EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
          =ᵐ[volume.restrict (channelBox (n + 1 : ℝ) : Set _)] gradVec := by
        let sw : W1p volume (channelBox (n + 1 : ℝ)) 2 :=
          sliceWkp hloc (-(n + 1 : ℝ)) (n + 1 : ℝ)
        have hval_sw : (W1p.value sw : _ → ℝ)
            =ᵐ[volume.restrict (channelBox (n + 1 : ℝ) : Set _)] qFun' := by
          have h1 := value_sliceWkp_ae hloc (-(n + 1 : ℝ)) (n + 1 : ℝ)
          rw [Wkp.value_one] at h1
          exact h1.trans (ae_restrict_of_ae_restrict_of_subset
            (channelSlice_subset_channelStrip _ _) hqAE_ae)
        have h1 := ((W1p.hasWeakFDerivOn sw).congr_ae hval_sw).ae_eq
          (hweak_ab (-(n + 1 : ℝ)) (n + 1 : ℝ))
        filter_upwards [h1] with p hp
        ext i
        fin_cases i
        · have h0 := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ ↦ L eX) hp
          simp only [innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply,
            conj_trivial, eX_zero, eX_one, one_mul, zero_mul, add_zero, gradVec, pt2D_zero] at h0
          change (W1p.gradient sw p) 0 = (gradVec p) 0
          dsimp only [gradVec]; rw [pt2D_zero]; exact h0
        · have h1' := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ ↦ L eY) hp
          simp only [innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply,
            conj_trivial, eY_zero, eY_one, zero_mul, one_mul, zero_add, gradVec, pt2D_one] at h1'
          change (W1p.gradient sw p) 1 = (gradVec p) 1
          dsimp only [gradVec]; rw [pt2D_one]; exact h1'
      exact (localGrad_ae_slice hloc (-(n + 1 : ℝ)) (n + 1 : ℝ)).trans hgrad_eq
    filter_upwards [ae_all_iff.2 hbox] with p hp hpS
    rw [← iUnion_channelBox_eq_channelStrip] at hpS
    obtain ⟨n, hn⟩ := mem_iUnion.1 hpS
    exact hp n hn
  have hmem_dot : qAE ∈ dotH1Submodule isOpenExhaustion_channelBox :=
    (mem_dotH1Submodule_iff isOpenExhaustion_channelBox).2
      ⟨isInLocalWkp_toOn hloc, hgradVec_mem.ae_eq hgrad_ae.symm⟩
  let q : StripDotH1Quotient :=
    PaperLib.Analysis.PDE.ChannelStokes.DotH1Quotient.mk
      isOpenExhaustion_channelBox ⟨qAE, hmem_dot⟩
  have hq_spec (i : Fin 2) : DotH1Quotient.gradCoordL i q = G i := by
    apply Lp.ext
    filter_upwards [DotH1Quotient.coeFn_gradCoordL i q,
      coeFn_dotH1GradLinear ⟨qAE, hmem_dot⟩ (isInLocalWkp_toOn hloc), hgrad_ae] with p h1 h2 h3
    change DotH1Quotient.gradCoordL i
        (PaperLib.Analysis.PDE.ChannelStokes.DotH1Quotient.mk
          isOpenExhaustion_channelBox ⟨qAE, hmem_dot⟩) p =
      (G i : _ → ℝ) p
    rw [h1, PaperLib.Analysis.PDE.ChannelStokes.DotH1Quotient.gradₗᵢ_mk, h2, h3]
    fin_cases i
    · change (gradVec p) 0 = g₀ p; dsimp only [gradVec]; rw [pt2D_zero]
    · change (gradVec p) 1 = g₁ p; dsimp only [gradVec]; rw [pt2D_one]
  refine ⟨q, hq_spec, fun q' hq' ↦ ?_⟩
  refine (PaperLib.Analysis.PDE.ChannelStokes.DotH1Quotient.gradₗᵢ
    isOpenExhaustion_channelBox).injective ?_
  apply Lp.ext
  have h0' := DotH1Quotient.coeFn_gradCoordL 0 q'
  have h1' := DotH1Quotient.coeFn_gradCoordL 1 q'
  have h0 := DotH1Quotient.coeFn_gradCoordL 0 q
  have h1 := DotH1Quotient.coeFn_gradCoordL 1 q
  filter_upwards [h0', h1', h0, h1] with p hp0' hp1' hp0 hp1
  ext i
  fin_cases i
  · change (PaperLib.Analysis.PDE.ChannelStokes.DotH1Quotient.gradₗᵢ
        isOpenExhaustion_channelBox q' p) 0 =
      (PaperLib.Analysis.PDE.ChannelStokes.DotH1Quotient.gradₗᵢ
        isOpenExhaustion_channelBox q p) 0
    rw [← hp0', ← hp0, hq' 0, hq_spec 0]
  · change (PaperLib.Analysis.PDE.ChannelStokes.DotH1Quotient.gradₗᵢ
        isOpenExhaustion_channelBox q' p) 1 =
      (PaperLib.Analysis.PDE.ChannelStokes.DotH1Quotient.gradₗᵢ
        isOpenExhaustion_channelBox q p) 1
    rw [← hp1', ← hp1, hq' 1, hq_spec 1]

end StripPoincareLemma

end TauCeti.PDE.ChannelStokes
