module

public import PaperLib.Analysis.PDE.ChannelStokes.FourierStripTrace
public import PaperLib.Analysis.PDE.ChannelStokes.StripPressure

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv

/-!
# Poincaré Potential Helpers on the Channel Strip

Shared bump-function, one-dimensional integration-by-parts, vertical test-function primitive,
and product-measure utilities supporting `StripPoincare`.
-/

public section
noncomputable section

open _root_.MeasureTheory Filter Set TopologicalSpace intervalIntegral
open scoped ContDiff Distributions ENNReal InnerProductSpace LineDeriv Topology

namespace TauCeti.PDE.ChannelStokes

private abbrev μY : Measure ℝ := volume.restrict (Ioo (-1 : ℝ) 1)

private abbrev μStrip : Measure (EuclideanSpace ℝ (Fin 2)) :=
  volume.restrict (channelStrip : Set (EuclideanSpace ℝ (Fin 2)))

/-- Open unit cross-sectional interval `(-1, 1) ⊆ ℝ`. -/
abbrev poincareIoo1 : Opens ℝ := ⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩

private lemma neg_one_le_one : (-1 : ℝ) ≤ 1 := by norm_num

lemma lp_norm_sq_eq_integral_poincare {α E : Type*} [MeasurableSpace α] {μ : Measure α}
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

lemma exists_bound_of_testFun {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Opens E} (φ : 𝓓(Ω, ℝ)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : E, |(φ : E → ℝ) x| ≤ M := by
  obtain ⟨M, hM⟩ := φ.hasCompactSupport.isCompact.exists_bound_of_continuousOn
    φ.contDiff.continuous.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun x ↦ ?_⟩
  by_cases hx : x ∈ tsupport (φ : E → ℝ)
  · have hmt : |(φ : E → ℝ) x| ≤ M := by
      simpa only [Real.norm_eq_abs] using hM x hx
    exact hmt.trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]
    exact le_max_right _ _

/-- Measurable equivalence identifying `ℝ × ℝ` with `EuclideanSpace ℝ (Fin 2)` via `pt2D`. -/
def prodToStripEquiv : ℝ × ℝ ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
  MeasurableEquiv.finTwoArrow.symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

@[simp] lemma prodToStripEquiv_apply (q : ℝ × ℝ) : prodToStripEquiv q = pt2D q.1 q.2 := by
  ext i; fin_cases i <;> simp [prodToStripEquiv, pt2D_def]

lemma measurePreserving_prodToStripEquiv :
    MeasurePreserving prodToStripEquiv (volume.prod (volume.restrict (Ioo (-1 : ℝ) 1)))
      (volume.restrict (channelStrip : Set (EuclideanSpace ℝ (Fin 2)))) := by
  have hmp : MeasurePreserving prodToStripEquiv (volume.prod volume) volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm.comp
      (volume_preserving_finTwoArrow ℝ).symm
  have hpre : prodToStripEquiv ⁻¹' (channelStrip : Set (EuclideanSpace ℝ (Fin 2))) =
      univ ×ˢ Ioo (-1 : ℝ) 1 := by
    ext ⟨x, y⟩; simp [prodToStripEquiv_apply, mem_channelStrip_iff]
  have hprod : (volume.prod μY : Measure (ℝ × ℝ)) =
      (volume.prod volume).restrict (univ ×ˢ Ioo (-1 : ℝ) 1) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [hprod]
  simpa only [hpre] using hmp.restrict_preimage measurableSet_channelStrip

/-! ### Section 1: Normalized Vertical Bump and One-Dimensional Integration by Parts -/

section BumpAndIBP

private def baseBump : ContDiffBump (0 : ℝ) where
  rIn := 1 / 4
  rOut := 1 / 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private lemma tsupport_baseBump_subset : tsupport baseBump ⊆ Ioo (-1 : ℝ) 1 := by
  refine Subset.trans baseBump.tsupport_eq.subset fun y hy ↦ ?_
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hy
  have hOut : baseBump.rOut = (1 / 2 : ℝ) := rfl
  rw [hOut] at hy
  exact ⟨by linarith, by linarith⟩

private lemma integral_baseBump_pos : 0 < ∫ y in (-1 : ℝ)..1, baseBump y := by
  have hlt : (0 : ℝ) < ∫ y in (-1 / 4 : ℝ)..(1 / 4), baseBump y := by
    have heq : ∫ y in (-1 / 4 : ℝ)..(1 / 4), baseBump y =
        ∫ _ in (-1 / 4 : ℝ)..(1 / 4), (1 : ℝ) := by
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [uIcc_of_le (by norm_num : (-1 / 4 : ℝ) ≤ 1 / 4)] at hy
      exact baseBump.one_of_mem_closedBall <| by
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le]
        have hIn : baseBump.rIn = (1 / 4 : ℝ) := rfl
        rw [hIn]; exact ⟨by linarith [hy.1], hy.2⟩
    rw [heq]; norm_num
  have hle1 : ∫ y in (-1 / 4 : ℝ)..(1 / 4), baseBump y ≤
      ∫ y in (-1 : ℝ)..1, baseBump y := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 / 4 : ℝ) ≤ 1 / 4),
      intervalIntegral.integral_of_le neg_one_le_one]
    exact setIntegral_mono_set baseBump.continuous.integrableOn_Ioc
      (Eventually.of_forall fun _ ↦ baseBump.nonneg)
      (Eventually.of_forall fun _ hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩)
  linarith

/-- Smooth compactly supported vertical bump on `(-1, 1)` normalized to have unit integral. -/
def bumpEven : 𝓓(poincareIoo1, ℝ) where
  toFun y := (∫ t in (-1 : ℝ)..1, baseBump t)⁻¹ * baseBump y
  contDiff' := contDiff_const.mul baseBump.contDiff
  hasCompactSupport' := baseBump.hasCompactSupport.mul_left
  tsupport_subset' := tsupport_mul_subset_right.trans tsupport_baseBump_subset

lemma integral_bumpEven : ∫ y in (-1 : ℝ)..1, (bumpEven : ℝ → ℝ) y = 1 := by
  change ∫ y in (-1 : ℝ)..1, (∫ t in (-1 : ℝ)..1, baseBump t)⁻¹ * baseBump y = 1
  rw [intervalIntegral.integral_const_mul, inv_mul_cancel₀ integral_baseBump_pos.ne']

lemma integral_deriv_mul_primitive_eq_neg {a b : ℝ} (hab : a ≤ b)
    {f u u' : ℝ → ℝ} (hf : IntegrableOn f (Ioo a b) volume)
    (hu : ∀ x ∈ Icc a b, HasDerivAt u (u' x) x) (hu'_cont : ContinuousOn u' (Icc a b))
    (hub : u b = 0) :
    ∫ x in a..b, u' x * (∫ t in a..x, f t) = -∫ x in a..b, u x * f x := by
  let μI : Measure ℝ := volume.restrict (Ioo a b)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hu'_cont
  have hM_nn : 0 ≤ M := by
    obtain ⟨x₀, hx₀⟩ : (Icc a b).Nonempty := ⟨a, le_rfl, hab⟩
    exact le_trans (norm_nonneg _) (hM x₀ hx₀)
  have hu'_sm : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ u' q.1) (μI.prod μI) :=
    ((hu'_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo).comp_fst
  have hf_sm : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ f q.2) (μI.prod μI) :=
    hf.aestronglyMeasurable.comp_snd
  have hprod_int : Integrable (fun q : ℝ × ℝ ↦
      Set.indicator {p : ℝ × ℝ | p.2 ≤ p.1} (fun p ↦ u' p.1 * f p.2) q)
      (μI.prod μI) := by
    have hdom : Integrable (fun q : ℝ × ℝ ↦ M * |f q.2|) (μI.prod μI) := by
      have : IsFiniteMeasure μI :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
      exact (integrable_const M).mul_prod hf.abs
    refine hdom.mono'
      ((hu'_sm.mul hf_sm).indicator (measurableSet_le measurable_snd measurable_fst)) ?_
    have hm : MeasurableSet {q : ℝ × ℝ | q.1 ∈ Ioo a b} :=
      measurableSet_Ioo.preimage measurable_fst
    have hae1 : ∀ᵐ q : ℝ × ℝ ∂(μI.prod μI), q.1 ∈ Ioo a b :=
      (Measure.ae_prod_iff_ae_ae hm).2
        ((ae_restrict_mem measurableSet_Ioo).mono fun _ hx ↦ Eventually.of_forall fun _ ↦ hx)
    filter_upwards [hae1] with ⟨x, t⟩ hx
    by_cases hle : t ≤ x
    · have hmem : (x, t) ∈ {p : ℝ × ℝ | p.2 ≤ p.1} := hle
      rw [indicator_of_mem hmem, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right
        (by simpa [Real.norm_eq_abs] using hM x (Ioo_subset_Icc_self hx)) (abs_nonneg _)
    · have hnmem : (x, t) ∉ {p : ℝ × ℝ | p.2 ≤ p.1} := hle
      rw [indicator_of_notMem hnmem, norm_zero]
      exact mul_nonneg hM_nn (abs_nonneg _)
  have hLHS : ∫ x in a..b, u' x * (∫ t in a..x, f t) =
      ∫ x, ∫ t, Set.indicator {p : ℝ × ℝ | p.2 ≤ p.1}
        (fun p ↦ u' p.1 * f p.2) (x, t) ∂μI ∂μI := by
    rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    rw [intervalIntegral.integral_of_le hx.1.le, ← MeasureTheory.integral_const_mul]
    have hset : Ioc a x =ᵐ[volume] (Ioo a b ∩ Iic x : Set ℝ) := by
      filter_upwards [volume.ae_ne b] with t _
      simp only [mem_inter_iff, mem_Ioc, mem_Ioo, mem_Iic]
      exact ⟨fun h ↦ ⟨⟨h.1, lt_of_le_of_lt h.2 hx.2⟩, h.2⟩,
        fun h ↦ ⟨h.1.1, h.2⟩⟩
    rw [setIntegral_congr_set hset, ← setIntegral_indicator measurableSet_Iic]
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    by_cases hle : t ≤ x <;> simp [hle]
  rw [hLHS, integral_integral_swap hprod_int,
    intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo,
    ← MeasureTheory.integral_neg]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  have hinner : ∫ x, Set.indicator {p : ℝ × ℝ | p.2 ≤ p.1}
        (fun p ↦ u' p.1 * f p.2) (x, t) ∂μI =
      (∫ x in t..b, u' x) * f t := by
    rw [intervalIntegral.integral_of_le ht.2.le, ← MeasureTheory.integral_mul_const]
    have hset : Ioc t b =ᵐ[volume] (Ioo a b ∩ Ici t : Set ℝ) := by
      filter_upwards [volume.ae_ne t, volume.ae_ne b] with x hxt hxb
      simp only [mem_inter_iff, mem_Ioc, mem_Ioo, mem_Ici]
      exact ⟨fun h ↦ ⟨⟨lt_trans ht.1 h.1, lt_of_le_of_ne h.2 hxb⟩, h.1.le⟩,
        fun h ↦ ⟨lt_of_le_of_ne h.2 (Ne.symm hxt), h.1.2.le⟩⟩
    rw [setIntegral_congr_set hset, ← setIntegral_indicator measurableSet_Ici]
    refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
    by_cases hle : t ≤ x <;> simp [hle]
  have hsub : uIcc t b ⊆ Icc a b := by
    rw [uIcc_of_le ht.2.le]; exact Icc_subset_Icc ht.1.le le_rfl
  have hsub_icc : Icc t b ⊆ Icc a b := Icc_subset_Icc ht.1.le le_rfl
  rw [hinner, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx ↦ hu x (hsub hx))
    ((hu'_cont.mono hsub_icc).intervalIntegrable_of_Icc ht.2.le), hub]
  ring

end BumpAndIBP

/-! ### Section 2: Vertical Test-Function Primitive on `channelStrip` -/

section TestFunPrimitive

lemma testFun_strip_eq_zero_outside_box (φ : 𝓓(channelStrip, ℝ)) :
    ∃ R : ℝ, 0 < R ∧ ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      ∀ p ∈ tsupport (φ : EuclideanSpace ℝ (Fin 2) → ℝ),
        |p 0| ≤ R ∧ |p 1| ≤ 1 - δ := by
  have hcomp : IsCompact (tsupport (φ : EuclideanSpace ℝ (Fin 2) → ℝ)) :=
    φ.hasCompactSupport
  by_cases hne : (tsupport (φ : EuclideanSpace ℝ (Fin 2) → ℝ)).Nonempty
  · obtain ⟨pR, _, hpR⟩ := hcomp.exists_isMaxOn hne
      (continuous_abs.comp (EuclideanSpace.proj (0 : Fin 2) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous).continuousOn
    obtain ⟨pY, hpY_mem, hpY⟩ := hcomp.exists_isMaxOn hne
      (continuous_abs.comp (EuclideanSpace.proj (1 : Fin 2) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous).continuousOn
    have hpY_strip := φ.tsupport_subset hpY_mem
    rw [SetLike.mem_coe, mem_channelStrip_iff] at hpY_strip
    have habs : |pY 1| < 1 := abs_lt.2 hpY_strip
    refine ⟨|pR 0| + 1, by positivity, (1 - |pY 1|) / 2, by linarith,
      by linarith [abs_nonneg (pY 1)], fun p hp ↦ ?_⟩
    have h1 : |p 0| ≤ |pR 0| := hpR hp
    have h2 : |p 1| ≤ |pY 1| := hpY hp
    exact ⟨by linarith, by linarith⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    exact ⟨1, zero_lt_one, 1 / 2, by norm_num, by norm_num,
      fun p hp ↦ by rw [hne] at hp; exact hp.elim⟩

lemma contDiff_Icc_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) {a b : ℝ} (hab : a ≤ b) :
    ContDiff ℝ ∞ (fun x : E ↦ ∫ t in a..b, F (x, t)) := by
  let μI : Measure (Icc a b) := Measure.comap Subtype.val volume
  have hIcc_eq (x : E) :
      ∫ t in a..b, F (x, t) = ∫ y : Icc a b, (1 : ℝ) • F (x, y.1) ∂μI := by
    rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
      ← integral_subtype_comap measurableSet_Icc]
    simp [μI]
  simp_rw [hIcc_eq]
  have hfin : IsFiniteMeasure μI := by
    rw [isFiniteMeasure_iff, Measure.comap_apply Subtype.val Subtype.coe_injective
      (fun s hs ↦ measurableSet_Icc.subtype_image hs) _ MeasurableSet.univ]
    simp only [image_univ, Subtype.range_coe_subtype, ofPred_mem_eq, Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  have hcd :
      ContDiffOn ℝ ∞ (fun x : E ↦ ∫ y : Icc a b, (1 : ℝ) • F (x, y.1) ∂μI) univ :=
    TauCeti.contDiffOn_integral_smul_of_contDiffOn (integrable_const (1 : ℝ))
      continuous_subtype_val isOpen_univ hF.contDiffOn (fun _ _ _ ↦ trivial)
  exact contDiffOn_univ.1 hcd

/-- Vertical test-function primitive on `channelStrip` subtracting the vertical mean along
`bumpEven` so the output remains compactly supported in `(-1, 1)`. -/
def testFunStripPrim (φ : 𝓓(channelStrip, ℝ)) : 𝓓(channelStrip, ℝ) := by
  let φbar : ℝ → ℝ := fun x ↦ ∫ r in (-1 : ℝ)..1, (φ : _ → ℝ) (pt2D x r)
  let hfun : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦
    ∫ s in (-1 : ℝ)..(p 1),
      ((φ : _ → ℝ) (pt2D (p 0) s) - φbar (p 0) * (bumpEven : ℝ → ℝ) s)
  have hpt_cd : ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ pt2D q.1 q.2) := by
    have heq : (fun q : ℝ × ℝ ↦ pt2D q.1 q.2) = fun q ↦ q.1 • eX + q.2 • eY := by
      ext ⟨x, y⟩ i; fin_cases i <;> simp [pt2D_def, eX_def, eY_def]
    rw [heq]; exact (contDiff_fst.smul contDiff_const).add (contDiff_snd.smul contDiff_const)
  have hφ_comp : ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ (φ : _ → ℝ) (pt2D q.1 q.2)) :=
    φ.contDiff.comp hpt_cd
  have hφbar_cd : ContDiff ℝ ∞ φbar := contDiff_Icc_integral hφ_comp neg_one_le_one
  have hker_cd : ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦
      (φ : _ → ℝ) (pt2D q.1 q.2) - φbar q.1 * (bumpEven : ℝ → ℝ) q.2) :=
    hφ_comp.sub ((hφbar_cd.comp contDiff_fst).mul (bumpEven.contDiff.comp contDiff_snd))
  have hhfun_cd : ContDiff ℝ ∞ hfun := by
    let G : (ℝ × ℝ) × ℝ → ℝ := fun p ↦ (p.1.2 + 1) *
      ((φ : _ → ℝ) (pt2D p.1.1 (-1 + p.2 * (p.1.2 + 1))) -
        φbar p.1.1 * (bumpEven : ℝ → ℝ) (-1 + p.2 * (p.1.2 + 1)))
    have hG_cd : ContDiff ℝ ∞ G := by
      have harg : ContDiff ℝ ∞
          (fun p : (ℝ × ℝ) × ℝ ↦ (p.1.1, -1 + p.2 * (p.1.2 + 1))) :=
        (contDiff_fst.comp contDiff_fst).prodMk
          (contDiff_const.add (contDiff_snd.mul ((contDiff_snd.comp contDiff_fst).add
            contDiff_const)))
      exact ((contDiff_snd.comp contDiff_fst).add contDiff_const).mul (hker_cd.comp harg)
    have h1 := contDiff_Icc_integral hG_cd zero_le_one
    let F : ℝ × ℝ → ℝ := fun q ↦
      ∫ s in (-1 : ℝ)..q.2,
        ((φ : _ → ℝ) (pt2D q.1 s) - φbar q.1 * (bumpEven : ℝ → ℝ) s)
    have hFeq : F = fun q : ℝ × ℝ ↦ ∫ u in (0 : ℝ)..1, G (q, u) := by
      ext ⟨x, y⟩
      dsimp only [F, G]
      by_cases hy : y + 1 = 0
      · have hy1 : y = -1 := by linarith
        simp [hy1]
      · have hsub := intervalIntegral.integral_comp_mul_add
          (f := fun s ↦ (φ : _ → ℝ) (pt2D x s) - φbar x * (bumpEven : ℝ → ℝ) s)
          (a := (0 : ℝ)) (b := 1) (c := y + 1) (d := -1) hy
        rw [smul_eq_mul, mul_zero, zero_add, show (y + 1) * 1 + -1 = y by ring] at hsub
        have hsub' : (y + 1) * ∫ u in (0 : ℝ)..1,
            ((φ : _ → ℝ) (pt2D x ((y + 1) * u + -1)) -
              φbar x * (bumpEven : ℝ → ℝ) ((y + 1) * u + -1)) =
            ∫ s in (-1 : ℝ)..y,
              ((φ : _ → ℝ) (pt2D x s) - φbar x * (bumpEven : ℝ → ℝ) s) := by
          have := congrArg (fun z ↦ (y + 1) * z) hsub
          rwa [← mul_assoc, mul_inv_cancel₀ hy, one_mul] at this
        rw [← hsub', ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun u _ ↦ ?_
        have hlin : -1 + u * (y + 1) = (y + 1) * u + -1 := by ring
        rw [hlin]
    have hF_cd : ContDiff ℝ ∞ F := hFeq ▸ h1
    have hcoord : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) ↦ (p 0, p 1)) :=
      ((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff).prodMk
        ((EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff)
    exact hF_cd.comp hcoord
  have hsupp_sub : ∃ R : ℝ, 0 < R ∧ ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      tsupport hfun ⊆ {p : EuclideanSpace ℝ (Fin 2) | |p 0| ≤ R ∧ |p 1| ≤ 1 - δ} := by
    obtain ⟨R, hR, δ, hδ, _, hbd⟩ := testFun_strip_eq_zero_outside_box φ
    let δ' := min δ (1 / 4)
    have hδ'_pos : 0 < δ' := lt_min hδ (by norm_num)
    have hδ'_lt : δ' < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    refine ⟨R, hR, δ', hδ'_pos, hδ'_lt, ?_⟩
    have hcl : IsClosed {p : EuclideanSpace ℝ (Fin 2) | |p 0| ≤ R ∧ |p 1| ≤ 1 - δ'} :=
      (isClosed_le (continuous_abs.comp (EuclideanSpace.proj (0 : Fin 2) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous) continuous_const).inter
      (isClosed_le (continuous_abs.comp (EuclideanSpace.proj (1 : Fin 2) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous) continuous_const)
    refine closure_minimal (fun p hp ↦ ?_) hcl
    by_contra hnot
    simp only [mem_ofPred_eq, not_and_or, not_le] at hnot
    apply hp
    rcases hnot with hxR | hyδ
    · have hφ0 (s : ℝ) : (φ : _ → ℝ) (pt2D (p 0) s) = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm ↦ by
          have := (hbd _ hm).1; rw [pt2D_zero] at this; linarith
      have hbar0 : φbar (p 0) = 0 := by dsimp only [φbar]; simp [hφ0]
      dsimp only [hfun]; simp [hφ0, hbar0]
    · have hcase : p 1 < -(1 - δ') ∨ 1 - δ' < p 1 := by
        rcases lt_or_ge (p 1) 0 with hneg | hpos
        · left; rw [abs_of_neg hneg] at hyδ; linarith
        · right; rw [abs_of_nonneg hpos] at hyδ; linarith
      have hker0 {s : ℝ} (hs : 1 - δ' < |s|) :
          (φ : _ → ℝ) (pt2D (p 0) s) - φbar (p 0) * (bumpEven : ℝ → ℝ) s = 0 := by
        have h1 : (φ : _ → ℝ) (pt2D (p 0) s) = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm ↦ by
            have := (hbd _ hm).2; rw [pt2D_one] at this
            linarith [min_le_left δ (1 / 4)]
        have h2 : (bumpEven : ℝ → ℝ) s = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm ↦ by
            have hmem : s ∈ Metric.closedBall (0 : ℝ) baseBump.rOut :=
              baseBump.tsupport_eq ▸ (tsupport_mul_subset_right hm)
            rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
            have hOut : baseBump.rOut = (1 / 2 : ℝ) := rfl
            rw [hOut] at hmem
            linarith [min_le_right δ (1 / 4)]
        rw [h1, h2, mul_zero, sub_zero]
      rcases hcase with hleft | hright
      · dsimp only [hfun]
        rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ ?_,
          intervalIntegral.integral_zero]
        apply hker0
        rcases le_or_gt (-1 : ℝ) (p 1) with h | h
        · rw [uIcc_of_le h] at hs; rw [abs_of_neg (by linarith [hs.2])]; linarith [hs.2]
        · rw [uIcc_of_ge h.le] at hs; rw [abs_of_neg (by linarith [hs.2])]; linarith [hs.2]
      · dsimp only [hfun]
        have hcont_s : Continuous (fun s : ℝ ↦
            (φ : _ → ℝ) (pt2D (p 0) s) - φbar (p 0) * (bumpEven : ℝ → ℝ) s) :=
          hker_cd.continuous.comp (continuous_const.prodMk continuous_id)
        have htot : ∫ s in (-1 : ℝ)..1,
            ((φ : _ → ℝ) (pt2D (p 0) s) - φbar (p 0) * (bumpEven : ℝ → ℝ) s) = 0 := by
          have hi1 : IntervalIntegrable
              (fun s : ℝ ↦ (φ : _ → ℝ) (pt2D (p 0) s)) volume (-1) 1 :=
            (hφ_comp.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable
              (-1) 1
          have hi2 : IntervalIntegrable (fun s : ℝ ↦ φbar (p 0) * (bumpEven : ℝ → ℝ) s)
              volume (-1) 1 :=
            (continuous_const.mul bumpEven.contDiff.continuous).intervalIntegrable (-1) 1
          rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
            integral_bumpEven, mul_one]
          exact sub_self _
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hcont_s.intervalIntegrable (-1) 1) (hcont_s.intervalIntegrable 1 (p 1)), htot, zero_add]
        rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ ?_,
          intervalIntegral.integral_zero]
        apply hker0
        rcases le_or_gt (1 : ℝ) (p 1) with h | h
        · rw [uIcc_of_le h] at hs; rw [abs_of_pos (by linarith [hs.1])]; linarith [hs.1]
        · rw [uIcc_of_ge h.le] at hs
          rw [abs_of_pos (by linarith [hs.1, hright])]; linarith [hs.1, hright]
  refine
    { toFun := hfun
      contDiff' := hhfun_cd
      hasCompactSupport' := ?_
      tsupport_subset' := fun p hp ↦ ?_ }
  · obtain ⟨R, _, δ, _, _, hsub⟩ := hsupp_sub
    have hcomp : IsCompact {p : EuclideanSpace ℝ (Fin 2) | |p 0| ≤ R ∧ |p 1| ≤ 1 - δ} := by
      refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
      · exact (isClosed_le (continuous_abs.comp (EuclideanSpace.proj (0 : Fin 2) :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous) continuous_const).inter
          (isClosed_le (continuous_abs.comp (EuclideanSpace.proj (1 : Fin 2) :
            EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous) continuous_const)
      · refine isBounded_iff_forall_norm_le.2 ⟨R + (1 - δ), fun p hp ↦ ?_⟩
        have hsq : ‖p‖ ^ 2 = (p 0) ^ 2 + (p 1) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]
        have h0 : |p 0| ≤ R := hp.1
        have h1 : |p 1| ≤ 1 - δ := hp.2
        have ha0 : (p 0) ^ 2 ≤ R ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (p 0)]
        have ha1 : (p 1) ^ 2 ≤ (1 - δ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (p 1)]
        nlinarith [norm_nonneg p, abs_nonneg (p 0), abs_nonneg (p 1)]
    exact HasCompactSupport.of_support_subset_isCompact hcomp (subset_closure.trans hsub)
  · obtain ⟨_, _, δ, hδ, _, hsub⟩ := hsupp_sub
    have hp' := (hsub hp).2
    rw [abs_le] at hp'
    rw [SetLike.mem_coe, mem_channelStrip_iff]
    exact ⟨by linarith, by linarith⟩

lemma testFunStripPrim_lineDeriv_eY (φ : 𝓓(channelStrip, ℝ))
    (p : EuclideanSpace ℝ (Fin 2)) :
    (TestFunction.lineDerivCLM ℝ eY (testFunStripPrim φ) : 𝓓(channelStrip, ℝ)) p =
      (φ : _ → ℝ) p - (∫ r in (-1 : ℝ)..1, (φ : _ → ℝ) (pt2D (p 0) r)) *
        (bumpEven : ℝ → ℝ) (p 1) := by
  rw [TestFunction.coe_lineDerivCLM]
  have hpt : HasDerivAt (fun s : ℝ ↦ p + s • eY) eY 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const eY).const_add p
  have hcomp : HasDerivAt (fun s : ℝ ↦ (testFunStripPrim φ : _ → ℝ) (p + s • eY))
      (lineDeriv ℝ (testFunStripPrim φ : _ → ℝ) p eY) 0 := by
    have hfd : HasFDerivAt (testFunStripPrim φ : _ → ℝ)
        (fderiv ℝ (testFunStripPrim φ : _ → ℝ) p) ((fun s : ℝ ↦ p + s • eY) 0) := by
      simpa only [zero_smul, add_zero] using
        ((testFunStripPrim φ).contDiff.differentiable (by simp) p).hasFDerivAt
    rw [((testFunStripPrim φ).contDiff.differentiable (by simp) p).lineDeriv_eq_fderiv]
    exact hfd.comp_hasDerivAt 0 hpt
  have hfun : (fun s : ℝ ↦ (testFunStripPrim φ : _ → ℝ) (p + s • eY)) =
      fun s ↦ ∫ t in (-1 : ℝ)..(p 1 + s),
        ((φ : _ → ℝ) (pt2D (p 0) t) -
          (∫ r in (-1 : ℝ)..1, (φ : _ → ℝ) (pt2D (p 0) r)) *
            (bumpEven : ℝ → ℝ) t) := by
    ext s
    have h0 : (p + s • eY) 0 = p 0 := by simp [eY_def, pt2D_def]
    have h1 : (p + s • eY) 1 = p 1 + s := by simp [eY_def, pt2D_def]
    change ∫ t in (-1 : ℝ)..((p + s • eY) 1), _ = _
    rw [h0, h1]
  have hcont : Continuous (fun t : ℝ ↦
      (φ : _ → ℝ) (pt2D (p 0) t) -
        (∫ r in (-1 : ℝ)..1, (φ : _ → ℝ) (pt2D (p 0) r)) *
          (bumpEven : ℝ → ℝ) t) := by
    have hpt2 : Continuous (fun t : ℝ ↦ pt2D (p 0) t) := by
      have heq : (fun t : ℝ ↦ pt2D (p 0) t) = fun t ↦ (p 0) • eX + t • eY := by
        ext t i; fin_cases i <;> simp [pt2D_def, eX_def, eY_def]
      rw [heq]; exact continuous_const.add (continuous_id.smul continuous_const)
    exact (φ.contDiff.continuous.comp hpt2).sub (continuous_const.mul bumpEven.contDiff.continuous)
  have hd_rhs : HasDerivAt (fun s : ℝ ↦ ∫ t in (-1 : ℝ)..(p 1 + s),
      ((φ : _ → ℝ) (pt2D (p 0) t) -
        (∫ r in (-1 : ℝ)..1, (φ : _ → ℝ) (pt2D (p 0) r)) * (bumpEven : ℝ → ℝ) t))
      ((φ : _ → ℝ) (pt2D (p 0) (p 1)) -
        (∫ r in (-1 : ℝ)..1, (φ : _ → ℝ) (pt2D (p 0) r)) *
          (bumpEven : ℝ → ℝ) (p 1)) 0 := by
    have h1 := intervalIntegral.integral_hasDerivAt_right
      (hcont.intervalIntegrable (-1) (p 1))
      (hcont.stronglyMeasurableAtFilter volume (𝓝 (p 1)))
      hcont.continuousAt
    have h2 : HasDerivAt (fun s : ℝ ↦ p 1 + s) 1 0 :=
      ((hasDerivAt_const (0 : ℝ) (p 1)).add (hasDerivAt_id 0)).congr_deriv (zero_add 1)
    have h3 : HasDerivAt ((fun u : ℝ ↦ ∫ t in (-1 : ℝ)..u,
        ((φ : _ → ℝ) (pt2D (p 0) t) -
          (∫ r in (-1 : ℝ)..1, (φ : _ → ℝ) (pt2D (p 0) r)) *
            (bumpEven : ℝ → ℝ) t)) ∘
        (fun s : ℝ ↦ p 1 + s))
        (((φ : _ → ℝ) (pt2D (p 0) (p 1)) -
          (∫ r in (-1 : ℝ)..1, (φ : _ → ℝ) (pt2D (p 0) r)) *
            (bumpEven : ℝ → ℝ) (p 1)) * 1) 0 :=
      HasDerivAt.comp (0 : ℝ) (by simpa using h1) h2
    simpa only [Function.comp_def, mul_one] using h3
  rw [hfun] at hcomp
  have hp_eq : pt2D (p 0) (p 1) = p := by ext i; fin_cases i <;> simp [pt2D_def]
  rw [hp_eq] at hd_rhs
  exact hcomp.unique hd_rhs

lemma testFun_lineDeriv_eX_integral_y (φ : 𝓓(channelStrip, ℝ)) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ∫ r in (-1 : ℝ)..1, (φ : _ → ℝ) (pt2D t r))
      (∫ r in (-1 : ℝ)..1,
        (TestFunction.lineDerivCLM ℝ eX φ : 𝓓(channelStrip, ℝ)) (pt2D x r)) x := by
  have hpt_cd : ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ pt2D q.1 q.2) := by
    have heq : (fun q : ℝ × ℝ ↦ pt2D q.1 q.2) = fun q ↦ q.1 • eX + q.2 • eY := by
      ext ⟨a, b⟩ i; fin_cases i <;> simp [pt2D_def, eX_def, eY_def]
    rw [heq]; exact (contDiff_fst.smul contDiff_const).add (contDiff_snd.smul contDiff_const)
  have hφ_comp : ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ (φ : _ → ℝ) (pt2D q.1 q.2)) :=
    φ.contDiff.comp hpt_cd
  have hderiv_pt (t r : ℝ) :
      HasDerivAt (fun s : ℝ ↦ (φ : _ → ℝ) (pt2D s r))
        ((TestFunction.lineDerivCLM ℝ eX φ : 𝓓(channelStrip, ℝ)) (pt2D t r)) t := by
    have hpt : HasDerivAt (fun s : ℝ ↦ pt2D s r) eX t := by
      have heq : (fun s : ℝ ↦ pt2D s r) = fun s ↦ s • eX + r • eY := by
        ext s i; fin_cases i <;> simp [pt2D_def, eX_def, eY_def]
      rw [heq]; simpa using ((hasDerivAt_id t).smul_const eX).add_const (r • eY)
    have h1 := (φ.contDiff.differentiable (by simp) (pt2D t r)).hasFDerivAt.comp_hasDerivAt t hpt
    have h2 : (fderiv ℝ (φ : _ → ℝ) (pt2D t r)) eX =
        (TestFunction.lineDerivCLM ℝ eX φ : 𝓓(channelStrip, ℝ)) (pt2D t r) := by
      simp only [TestFunction.coe_lineDerivCLM]
      exact ((φ.contDiff.differentiable (by simp) (pt2D t r)).lineDeriv_eq_fderiv).symm
    exact h2 ▸ h1
  obtain ⟨M, _, hM⟩ :=
    exists_bound_of_testFun (TestFunction.lineDerivCLM ℝ eX φ : 𝓓(channelStrip, ℝ))
  have hmain := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t r ↦ (φ : _ → ℝ) (pt2D t r))
    (F' := fun t r ↦ (TestFunction.lineDerivCLM ℝ eX φ : 𝓓(channelStrip, ℝ)) (pt2D t r))
    (bound := fun _ ↦ M) (s := univ) (a := (-1 : ℝ)) (b := 1) (x₀ := x)
    univ_mem
    (Eventually.of_forall fun _ ↦
      (hφ_comp.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    ((hφ_comp.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable (-1) 1)
    (((TestFunction.lineDerivCLM ℝ eX φ : 𝓓(channelStrip, ℝ)).contDiff.continuous.comp
      (hpt_cd.continuous.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
    (Eventually.of_forall fun r _ t _ ↦ by simpa using hM (pt2D t r))
    (intervalIntegrable_const (μ := volume))
    (Eventually.of_forall fun r _ t _ ↦ hderiv_pt t r)
  exact hmain.2

private lemma testFun_lineDeriv_comm (φ : 𝓓(channelStrip, ℝ)) :
    (TestFunction.lineDerivCLM ℝ eX
        (TestFunction.lineDerivCLM ℝ eY φ : 𝓓(channelStrip, ℝ)) : 𝓓(channelStrip, ℝ)) =
      (TestFunction.lineDerivCLM ℝ eY
        (TestFunction.lineDerivCLM ℝ eX φ : 𝓓(channelStrip, ℝ)) :
          𝓓(channelStrip, ℝ)) := by
  simpa only [← TestFunction.lineDerivOp_eq_lineDerivCLM] using
    TestFunction.lineDerivOp_comm φ eX eY

lemma testFunStripPrim_lineDeriv_eX_eY (φ : 𝓓(channelStrip, ℝ))
    (p : EuclideanSpace ℝ (Fin 2)) :
    (TestFunction.lineDerivCLM ℝ eY
        (TestFunction.lineDerivCLM ℝ eX (testFunStripPrim φ) : 𝓓(channelStrip, ℝ)) :
        𝓓(channelStrip, ℝ)) p =
      (TestFunction.lineDerivCLM ℝ eX φ : 𝓓(channelStrip, ℝ)) p -
        (∫ r in (-1 : ℝ)..1,
          (TestFunction.lineDerivCLM ℝ eX φ : 𝓓(channelStrip, ℝ)) (pt2D (p 0) r)) *
          (bumpEven : ℝ → ℝ) (p 1) := by
  rw [← testFun_lineDeriv_comm (testFunStripPrim φ), TestFunction.coe_lineDerivCLM]
  let ψy : 𝓓(channelStrip, ℝ) := TestFunction.lineDerivCLM ℝ eY (testFunStripPrim φ)
  let g : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun q ↦ (φ : _ → ℝ) q - (∫ r in (-1 : ℝ)..1, (φ : _ → ℝ) (pt2D (q 0) r)) *
      (bumpEven : ℝ → ℝ) (q 1)
  have hge : (ψy : _ → ℝ) = g := funext (testFunStripPrim_lineDeriv_eY φ)
  have hpt : HasDerivAt (fun s : ℝ ↦ p + s • eX) eX 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const eX).const_add p
  have hcomp : HasDerivAt (fun s : ℝ ↦ g (p + s • eX))
      (lineDeriv ℝ (ψy : _ → ℝ) p eX) 0 := by
    rw [← hge]
    have hd := ψy.contDiff.differentiable (by simp) p
    have hfd : HasFDerivAt (ψy : _ → ℝ) (fderiv ℝ (ψy : _ → ℝ) p)
        ((fun s : ℝ ↦ p + s • eX) 0) := by
      simpa only [zero_smul, add_zero] using hd.hasFDerivAt
    rw [hd.lineDeriv_eq_fderiv]
    exact hfd.comp_hasDerivAt 0 hpt
  have h1 : HasDerivAt (fun s : ℝ ↦ (φ : _ → ℝ) (p + s • eX))
      ((TestFunction.lineDerivCLM ℝ eX φ : 𝓓(channelStrip, ℝ)) p) 0 := by
    have hd := φ.contDiff.differentiable (by simp) p
    have hfd : HasFDerivAt (φ : _ → ℝ) (fderiv ℝ (φ : _ → ℝ) p)
        ((fun s : ℝ ↦ p + s • eX) 0) := by
      simpa only [zero_smul, add_zero] using hd.hasFDerivAt
    have h0 := hfd.comp_hasDerivAt 0 hpt
    have heq : (fderiv ℝ (φ : _ → ℝ) p) eX =
        (TestFunction.lineDerivCLM ℝ eX φ : 𝓓(channelStrip, ℝ)) p := by
      simp only [TestFunction.coe_lineDerivCLM]
      exact hd.lineDeriv_eq_fderiv.symm
    exact heq ▸ h0
  have h2 : HasDerivAt (fun s : ℝ ↦
      (∫ r in (-1 : ℝ)..1, (φ : _ → ℝ) (pt2D ((p + s • eX) 0) r)) *
        (bumpEven : ℝ → ℝ) ((p + s • eX) 1))
      ((∫ r in (-1 : ℝ)..1,
          (TestFunction.lineDerivCLM ℝ eX φ : 𝓓(channelStrip, ℝ)) (pt2D (p 0) r)) *
        (bumpEven : ℝ → ℝ) (p 1)) 0 := by
    have hfun : (fun s : ℝ ↦
        (∫ r in (-1 : ℝ)..1, (φ : _ → ℝ) (pt2D ((p + s • eX) 0) r)) *
          (bumpEven : ℝ → ℝ) ((p + s • eX) 1)) =
        fun s ↦ (∫ r in (-1 : ℝ)..1, (φ : _ → ℝ) (pt2D (p 0 + s) r)) *
          (bumpEven : ℝ → ℝ) (p 1) := by
      ext s
      have h0 : (p + s • eX) 0 = p 0 + s := by simp [eX_def, pt2D_def]
      have h1' : (p + s • eX) 1 = p 1 := by simp [eX_def, pt2D_def]
      rw [h0, h1']
    rw [hfun]
    have hadd : HasDerivAt (fun s : ℝ ↦ p 0 + s) 1 0 :=
      ((hasDerivAt_const (0 : ℝ) (p 0)).add (hasDerivAt_id 0)).congr_deriv (zero_add 1)
    have hbar : HasDerivAt
        ((fun t : ℝ ↦ ∫ r in (-1 : ℝ)..1, (φ : _ → ℝ) (pt2D t r)) ∘
          (fun s : ℝ ↦ p 0 + s))
        ((∫ r in (-1 : ℝ)..1,
          (TestFunction.lineDerivCLM ℝ eX φ : 𝓓(channelStrip, ℝ)) (pt2D (p 0) r)) * 1) 0 :=
      HasDerivAt.comp (0 : ℝ) (by simpa using testFun_lineDeriv_eX_integral_y φ (p 0)) hadd
    simpa only [Function.comp_def, mul_one] using hbar.mul_const ((bumpEven : ℝ → ℝ) (p 1))
  exact hcomp.unique (h1.sub h2)

end TestFunPrimitive

end TauCeti.PDE.ChannelStokes
