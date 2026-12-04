/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.SpaceTimeGagliardo
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

/-!
# Weak-Derivative Space-Time Gagliardo Interpolation and Sharpness Witnesses

This module lifts the slicewise space-time fractional Sobolev interpolation inequality from
`PaperLib.Analysis.Sobolev.SpaceTimeGagliardo` to functions admitting a distributional weak
time derivative `HasWeakLineDerivOn` on open Euclidean cylinders
`spaceTimeCylinder K T ⊆ WithLp 2 (E × ℝ)` and establishes non-vacuity and sharpness witnesses:

  1. **Anisotropic space-time `W^{s',1}(K_T)` interpolation (weak time-derivative form)**
     (`MeasureTheory.exists_gagliardoSeminorm_spaceTimeCylinder_le_of_hasWeakLineDerivOn`):
     recovers a measurable representative with slicewise fundamental-theorem variation control from
     `HasWeakLineDerivOn volume ⟨spaceTimeCylinder K T, _⟩ f dt_f (WithLp.toLp 2 (0, 1))`
     using a temporal antiderivative decomposition and du Bois--Reymond testing, yielding the
     `W^{s',1}(K_T)` interpolation bound for `0 < s' < s₀ < 1`.
  2. **Non-vacuity witness on the unit space-time cylinder**
     (`MeasureTheory.exists_spaceTimeCylinder_witness`): constructs an explicit smooth
     bump-modulated pair `(f, dt_f)` on `spaceTimeCylinder (ball 0 1) 1` satisfying every
     hypothesis of the weak-derivative interpolation theorem with strictly positive space-time
     Gagliardo seminorm and strictly positive `L¹` time-derivative norm.
  3. **Sharpness witness: impossibility of a diameter- and horizon-independent bound**
     (`MeasureTheory.not_exists_spaceTimeCylinder_bound_indep_diam`): shows via linear-in-time
     profiles on `spaceTimeCylinder (ball 0 R) R` as `R → ∞` that the geometric weights depending
     on `T` and `Metric.diam K` cannot be dropped.

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), all results in this
module are proved unconditionally.

## Main declarations

* `MeasureTheory.exists_gagliardoSeminorm_spaceTimeCylinder_le_of_hasWeakLineDerivOn`
* `MeasureTheory.exists_spaceTimeCylinder_witness`
* `MeasureTheory.not_exists_spaceTimeCylinder_bound_indep_diam`
-/

public section

noncomputable section

namespace MeasureTheory

open Filter Metric Module Set TauCeti TopologicalSpace
open scoped ContDiff Distributions ENNReal NNReal Topology

section WeakSpaceTimeInterpolation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma div_enorm_rpow_eq_mul_ofReal_neg {F : Type*} [SeminormedAddCommGroup F]
    (a : ℝ≥0∞) {w : F} (hw : 0 < ‖w‖) (α : ℝ) :
    a / ‖w‖ₑ ^ α = a * ENNReal.ofReal (‖w‖ ^ (-α)) := by
  rw [div_eq_mul_inv, ← ofReal_norm, ENNReal.ofReal_rpow_of_pos hw,
    ← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hw α), ← Real.rpow_neg hw.le]

private lemma setLIntegral_spaceTimeCylinder_eq {K : Set E} (T : ℝ)
    {F : WithLp 2 (E × ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z in spaceTimeCylinder K T, F z ∂volume =
      ∫⁻ x in K, ∫⁻ t in Set.Ioo 0 T, F (WithLp.toLp 2 (x, t)) ∂volume ∂volume := by
  let e : WithLp 2 (E × ℝ) ≃ᵐ E × ℝ := (MeasurableEquiv.toLp 2 (E × ℝ)).symm
  have he : MeasurePreserving e volume volume :=
    WithLp.volume_preserving_symm_measurableEquiv_toLp_prod E ℝ
  have h1 : ∫⁻ z in spaceTimeCylinder K T, F z ∂volume =
      ∫⁻ p in K ×ˢ Set.Ioo 0 T, F (WithLp.toLp 2 p) ∂volume := by
    rw [spaceTimeCylinder_def]
    exact he.setLIntegral_comp_preimage_emb e.measurableEmbedding
      (fun p ↦ F (WithLp.toLp 2 p)) (K ×ˢ Set.Ioo 0 T)
  rw [h1, Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact lintegral_prod (fun p ↦ F (WithLp.toLp 2 p))
    (hF.comp (MeasurableEquiv.toLp 2 (E × ℝ)).measurable).aemeasurable

private lemma integrableOn_spaceTime_preimage {S : Set (E × ℝ)} {F : WithLp 2 (E × ℝ) → ℝ} :
    IntegrableOn F (WithLp.equiv 2 (E × ℝ) ⁻¹' S) volume ↔
      IntegrableOn (fun p ↦ F (WithLp.toLp 2 p)) S volume :=
  (WithLp.volume_preserving_symm_measurableEquiv_toLp_prod E ℝ).integrableOn_comp_preimage
    (MeasurableEquiv.toLp 2 (E × ℝ)).symm.measurableEmbedding
    (f := fun p ↦ F (WithLp.toLp 2 p)) (s := S)

private lemma integrableOn_spaceTimeCylinder_preimage {K : Set E} {T : ℝ}
    {F : WithLp 2 (E × ℝ) → ℝ} :
    IntegrableOn F (spaceTimeCylinder K T) volume ↔
      IntegrableOn (fun p ↦ F (WithLp.toLp 2 p)) (K ×ˢ Set.Ioo 0 T) volume := by
  rw [spaceTimeCylinder_def]
  exact integrableOn_spaceTime_preimage

private lemma setIntegral_spaceTimeCylinder_eq {K : Set E} {T : ℝ}
    {F : WithLp 2 (E × ℝ) → ℝ} (hF : IntegrableOn F (spaceTimeCylinder K T) volume) :
    ∫ z in spaceTimeCylinder K T, F z =
      ∫ x in K, ∫ t in Set.Ioo 0 T, F (WithLp.toLp 2 (x, t)) := by
  have he := WithLp.volume_preserving_symm_measurableEquiv_toLp_prod E ℝ
  have h1 : ∫ z in spaceTimeCylinder K T, F z =
      ∫ p in K ×ˢ Set.Ioo 0 T, F (WithLp.toLp 2 p) := by
    rw [spaceTimeCylinder_def]
    exact he.setIntegral_preimage_emb (MeasurableEquiv.toLp 2 (E × ℝ)).symm.measurableEmbedding
      (fun p ↦ F (WithLp.toLp 2 p)) (K ×ˢ Set.Ioo 0 T)
  rw [h1, Measure.volume_eq_prod]
  exact setIntegral_prod _ (by rw [← Measure.volume_eq_prod]; exact
    integrableOn_spaceTimeCylinder_preimage.mp hF)

private lemma measurable_ae_eq_spaceTimeCylinder_of_hasWeakLineDerivOn
    {K : Set E} (hK_open : IsOpen K) {T : ℝ} (hT : 0 < T)
    {f dt_f : WithLp 2 (E × ℝ) → ℝ} (hf_m : Measurable f) (hdt_m : Measurable dt_f)
    (hw : HasWeakLineDerivOn volume ⟨spaceTimeCylinder K T, isOpen_spaceTimeCylinder hK_open T⟩
      f dt_f (WithLp.toLp 2 (0, 1)))
    (hdt_int : IntegrableOn dt_f (spaceTimeCylinder K T) volume) :
    ∃ g : WithLp 2 (E × ℝ) → ℝ, Measurable g ∧ f =ᵐ[volume.restrict (spaceTimeCylinder K T)] g ∧
      ∀ᵐ x ∂volume.restrict K, ∀ t ∈ Set.Ioo 0 T, ∀ t' ∈ Set.Ioo 0 T, t ≤ t' →
        |g (WithLp.toLp 2 (x, t')) - g (WithLp.toLp 2 (x, t))| ≤
          ∫ τ in Set.Ioo t t', |dt_f (WithLp.toLp 2 (x, τ))| := by
  let Ω_T : Opens (WithLp 2 (E × ℝ)) := ⟨spaceTimeCylinder K T, isOpen_spaceTimeCylinder hK_open T⟩
  let eL : WithLp 2 (E × ℝ) ≃L[ℝ] E × ℝ := WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ
  let G : WithLp 2 (E × ℝ) → ℝ := fun z ↦ ∫ τ in Set.Ioc 0 z.snd, dt_f (WithLp.toLp 2 (z.fst, τ))
  have hG_m : Measurable G := by
    have hS : MeasurableSet {q : WithLp 2 (E × ℝ) × ℝ | 0 < q.2 ∧ q.2 ≤ (eL q.1).2} :=
      (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd (eL.continuous.measurable.snd.comp measurable_fst))
    have hG_eq : G = fun z ↦
        ∫ τ : ℝ, {q : WithLp 2 (E × ℝ) × ℝ | 0 < q.2 ∧ q.2 ≤ (eL q.1).2}.indicator
          (fun q ↦ dt_f (eL.symm ((eL q.1).1, q.2))) (z, τ) := by
      ext z; exact (integral_indicator measurableSet_Ioc).symm
    rw [hG_eq]
    exact (StronglyMeasurable.integral_prod_right'
      (((hdt_m.comp (eL.symm.continuous.measurable.comp
        ((eL.continuous.measurable.fst.comp measurable_fst).prodMk measurable_snd))).indicator
        hS).stronglyMeasurable)).measurable
  have hdt_prod : Integrable (fun p : E × ℝ ↦ dt_f (WithLp.toLp 2 p))
      ((volume.restrict K).prod (volume.restrict (Set.Ioo 0 T))) := by
    have h2 := integrableOn_spaceTimeCylinder_preimage.mp hdt_int
    rwa [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h2
  have hG_int : IntegrableOn G (spaceTimeCylinder K T) volume := by
    refine ⟨hG_m.aestronglyMeasurable, ?_⟩
    change ∫⁻ z in spaceTimeCylinder K T, ‖G z‖ₑ ∂volume < ⊤
    rw [setLIntegral_spaceTimeCylinder_eq T hG_m.eNorm]
    have hle : ∀ᵐ x ∂volume.restrict K, ∫⁻ t in Set.Ioo 0 T, ‖G (WithLp.toLp 2 (x, t))‖ₑ ∂volume ≤
        ENNReal.ofReal T * ∫⁻ τ in Set.Ioo 0 T, ‖dt_f (WithLp.toLp 2 (x, τ))‖ₑ ∂volume := by
      filter_upwards with x
      have hbd : ∀ t ∈ Set.Ioo 0 T, ‖G (WithLp.toLp 2 (x, t))‖ₑ ≤
          ∫⁻ τ in Set.Ioo 0 T, ‖dt_f (WithLp.toLp 2 (x, τ))‖ₑ ∂volume := fun t ht ↦
        (eNorm_integral_le_lintegral_eNorm _).trans
          ((lintegral_mono_set (Set.Ioc_subset_Ioc_right ht.2.le)).trans_eq
            (setLIntegral_congr Ioo_ae_eq_Ioc.symm))
      refine (lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioo).mono hbd)).trans_eq ?_
      rw [setLIntegral_const, Real.volume_Ioo, sub_zero, mul_comm]
    refine lt_of_le_of_lt (lintegral_mono_ae hle) ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← setLIntegral_spaceTimeCylinder_eq T hdt_m.eNorm]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hdt_int.2
  have hG_weak : HasWeakLineDerivOn volume Ω_T G dt_f (WithLp.toLp 2 (0, 1)) := by
    refine hasWeakLineDerivOn_iff_testFunction.mpr ⟨inferInstance, hG_int.locallyIntegrableOn,
      hdt_int.locallyIntegrableOn, fun Φ ↦ ?_⟩
    have hintL := TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn
      hG_int.locallyIntegrableOn Φ (WithLp.toLp 2 (0, 1))
    have hintR := Φ.integrable_smul hdt_int.locallyIntegrableOn
    rw [← TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul Φ,
      ← TauCeti.setIntegral_smul_eq_integral_smul Φ]
    change ∫ z in spaceTimeCylinder K T,
        lineDeriv ℝ (Φ : _ → ℝ) z (WithLp.toLp 2 (0, 1)) • G z =
      -∫ z in spaceTimeCylinder K T, (Φ : _ → ℝ) z • dt_f z
    rw [setIntegral_spaceTimeCylinder_eq hintL.integrableOn,
      setIntegral_spaceTimeCylinder_eq hintR.integrableOn, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem hK_open.measurableSet, hdt_prod.prod_right_ae] with x _ hdt_x
    let ins : ℝ → WithLp 2 (E × ℝ) := fun t ↦ eL.symm (x, t)
    have hins : ContDiff ℝ ∞ ins := eL.symm.contDiff.comp (contDiff_const.prodMk contDiff_id)
    have hsupp : tsupport ((Φ : _ → ℝ) ∘ ins) ⊆ Set.Ioo 0 T :=
      (tsupport_comp_subset_preimage (Φ : _ → ℝ) hins.continuous).trans fun t ht ↦
        (mem_spaceTimeCylinder.mp (Φ.tsupport_subset ht)).2
    let φ : 𝓓(⟨Set.Ioo 0 T, isOpen_Ioo⟩, ℝ) := ⟨(Φ : _ → ℝ) ∘ ins, Φ.contDiff.comp hins,
      isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (hsupp.trans Ioo_subset_Icc_self),
      hsupp⟩
    have hwx := (TauCeti.hasWeakLineDerivOn_intervalIntegral_left hdt_x)
      |>.integral_lineDeriv_smul_eq_neg_integral_smul φ
    rw [← TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul φ,
      ← TauCeti.setIntegral_smul_eq_integral_smul φ] at hwx
    refine (setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_).trans hwx
    have hld : lineDeriv ℝ (φ : ℝ → ℝ) t 1 =
        lineDeriv ℝ (Φ : _ → ℝ) (WithLp.toLp 2 (x, t)) (WithLp.toLp 2 (0, 1)) :=
      congrArg (fun u ↦ deriv u 0) (funext fun s ↦ congrArg (Φ : _ → ℝ)
        (eL.injective (by ext <;> simp [ins, eL])))
    rw [← hld, show G (WithLp.toLp 2 (x, t)) = ∫ τ in (0 : ℝ)..t, dt_f (WithLp.toLp 2 (x, τ)) from
      (intervalIntegral.integral_of_le ht.1.le).symm]
  let h : WithLp 2 (E × ℝ) → ℝ := f - G
  have hh_m : Measurable h := hf_m.sub hG_m
  have hh_weak : HasWeakLineDerivOn volume Ω_T h 0 (WithLp.toLp 2 (0, 1)) :=
    (hw.sub hG_weak).congr_ae_deriv (EventuallyEq.of_eq (sub_self dt_f))
  let β : ContDiffBump (T / 2) := ⟨T / 8, T / 4, by positivity, by linarith⟩
  let ρ : ℝ → ℝ := β.normed volume
  let J : Set ℝ := Set.Icc (T / 4) (3 * T / 4)
  have hJ_sub : J ⊆ Set.Ioo 0 T := Icc_subset_Ioo (by linarith) (by linarith)
  have hρ : ContDiff ℝ ∞ ρ := β.contDiff_normed
  have hρc : HasCompactSupport ρ := β.hasCompactSupport_normed
  have hρs : tsupport ρ = J := by
    rw [show ρ = β.normed volume from rfl, β.tsupport_normed_eq, show β.rOut = T / 4 from rfl,
      Real.closedBall_eq_Icc]; dsimp only [J]; congr 1 <;> ring
  let c : E → ℝ := fun x ↦ ∫ s in J, ρ s * h (WithLp.toLp 2 (x, s))
  have hc_m : Measurable c := (StronglyMeasurable.integral_prod_right' (ν := volume.restrict J)
    (((hρ.continuous.measurable.comp measurable_snd).mul
      (hh_m.comp (MeasurableEquiv.toLp 2 (E × ℝ)).measurable)).stronglyMeasurable)).measurable
  have hc_loc : LocallyIntegrableOn (fun z : WithLp 2 (E × ℝ) ↦ c z.fst)
      (spaceTimeCylinder K T) volume := by
    rw [locallyIntegrableOn_iff (isOpen_spaceTimeCylinder hK_open T).isLocallyClosed]
    intro k hk_sub hk_comp
    let L : Set E := Prod.fst '' (eL '' k)
    have hh_LJ : IntegrableOn (fun p : E × ℝ ↦ h (WithLp.toLp 2 p)) (L ×ˢ J) volume :=
      integrableOn_spaceTime_preimage.mp (hh_weak.locallyIntegrableOn.integrableOn_compact_subset
        (fun z hz ↦ mem_spaceTimeCylinder.mpr ⟨by
          rcases hz.1 with ⟨_, ⟨w, hw', rfl⟩, heq⟩
          have hw_fst : z.fst = w.fst := heq.symm
          rw [hw_fst]
          exact (mem_spaceTimeCylinder.mp (hk_sub hw')).1, hJ_sub hz.2⟩)
        (eL.toHomeomorph.isCompact_preimage.mpr
          (((hk_comp.image eL.continuous).image continuous_fst).prod isCompact_Icc)))
    obtain ⟨M, hM⟩ := hρc.exists_bound_of_continuous hρ.continuous
    have hρh_LJ : Integrable (fun p : E × ℝ ↦ ρ p.2 * h (WithLp.toLp 2 p))
        ((volume.restrict L).prod (volume.restrict J)) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      refine (hh_LJ.norm.const_mul M).mono' (((hρ.continuous.measurable.comp measurable_snd).mul
        (hh_m.comp (MeasurableEquiv.toLp 2 (E × ℝ)).measurable)).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun p ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hM p.2) (abs_nonneg _)
    have : IsFiniteMeasure ((volume : Measure ℝ).restrict (Set.Icc 0 T)) :=
      isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
    have hbox : IntegrableOn (fun p : E × ℝ ↦ c p.1) (L ×ˢ Set.Icc 0 T) volume := by
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact hρh_LJ.integral_prod_left.comp_fst _
    exact (integrableOn_spaceTime_preimage (S := L ×ˢ Set.Icc 0 T)).mpr hbox |>.mono_set
      fun z hz ↦ ⟨⟨eL z, ⟨z, hz, rfl⟩, rfl⟩,
        Ioo_subset_Icc_self (mem_spaceTimeCylinder.mp (hk_sub hz)).2⟩
  have hhc_ae : ∀ᵐ z ∂volume, z ∈ spaceTimeCylinder K T → h z - c z.fst = 0 := by
    refine (isOpen_spaceTimeCylinder hK_open T).ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hh_weak.locallyIntegrableOn.sub hc_loc) fun Φ hΦ hΦc hΦs ↦ ?_
    let L : Set E := Prod.fst '' (eL '' tsupport Φ)
    have hL_comp : IsCompact L := (hΦc.image eL.continuous).image continuous_fst
    have hLK : L ⊆ K := by
      rintro x ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact (mem_spaceTimeCylinder.mp (hΦs hz)).1
    let JT : Set ℝ := Prod.snd '' (eL '' tsupport Φ) ∪ J
    have hJT_sub : JT ⊆ Set.Ioo 0 T := union_subset
      (by rintro t ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact (mem_spaceTimeCylinder.mp (hΦs hz)).2) hJ_sub
    have hT2_mem : T / 2 ∈ JT := Or.inr ⟨by linarith, by linarith⟩
    obtain ⟨a₀, ha₀_mem, ha₀_min⟩ := (((hΦc.image eL.continuous).image continuous_snd).union
      isCompact_Icc).exists_isMinOn ⟨T / 2, hT2_mem⟩ continuousOn_id
    obtain ⟨b₀, hb₀_mem, hb₀_max⟩ := (((hΦc.image eL.continuous).image continuous_snd).union
      isCompact_Icc).exists_isMaxOn ⟨T / 2, hT2_mem⟩ continuousOn_id
    let a : ℝ := a₀ / 2; let b : ℝ := (b₀ + T) / 2
    have ha0 : 0 < a := half_pos (hJT_sub ha₀_mem).1
    have hab_sub : Set.Icc a b ⊆ Set.Ioo 0 T :=
      Icc_subset_Ioo ha0 (by dsimp [b]; linarith [(hJT_sub hb₀_mem).2])
    have hJT_ab : JT ⊆ Set.Ioo a b := fun t ht ↦
      ⟨by dsimp [a]; linarith [(hJT_sub ha₀_mem).1, show a₀ ≤ t from ha₀_min ht],
        by dsimp [b]; linarith [(hJT_sub hb₀_mem).2, show t ≤ b₀ from hb₀_max ht]⟩
    have hΦ_zero_out : ∀ x t, (x ∉ L ∨ t ∉ Set.Ioo a b) → Φ (WithLp.toLp 2 (x, t)) = 0 :=
      fun x t hxt ↦ image_eq_zero_of_notMem_tsupport fun hm ↦ hxt.elim
        (fun hxL ↦ hxL ⟨(x, t), ⟨_, hm, rfl⟩, rfl⟩)
        (fun htab ↦ htab (hJT_ab (Or.inl ⟨(x, t), ⟨_, hm, rfl⟩, rfl⟩)))
    let intΦ : E → ℝ := fun x ↦ ∫ s in Set.Icc 0 T, Φ (eL.symm (x, s))
    have hintΦ_cd : ContDiff ℝ ∞ intΦ :=
      ContDiff.parametric_integral isCompact_Icc Subset.rfl measure_Icc_lt_top.ne
        (hΦ.comp (eL.symm.contDiff.comp (contDiff_fst.prodMk contDiff_snd)))
    have hintΦ_eq : ∀ x : E, intΦ x = ∫ s : ℝ, Φ (WithLp.toLp 2 (x, s)) := fun x ↦
      setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) fun s hs ↦
        hΦ_zero_out x s
          (Or.inr fun hm ↦ hs (Ioo_subset_Icc_self (hab_sub (Ioo_subset_Icc_self hm))))
    let Φ₀ : WithLp 2 (E × ℝ) → ℝ := fun z ↦ Φ z - ρ (eL z).2 * intΦ (eL z).1
    have hΦ₀_cd : ContDiff ℝ ∞ Φ₀ := hΦ.sub ((hρ.comp (contDiff_snd.comp eL.contDiff)).mul
      (hintΦ_cd.comp (contDiff_fst.comp eL.contDiff)))
    have hΦ₀_zero : ∀ x t, (x ∉ L ∨ t ∉ Set.Ioo a b) → Φ₀ (WithLp.toLp 2 (x, t)) = 0 := by
      intro x t hxt; rcases hxt with hxL | htab
      · have hi0 : intΦ x = 0 := by rw [hintΦ_eq]; simp [fun s ↦ hΦ_zero_out x s (Or.inl hxL)]
        simp [Φ₀, eL, hΦ_zero_out x t (Or.inl hxL), hi0]
      · have hρ0 : ρ t = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦
          htab (hJT_ab (Or.inr (hρs ▸ hm)))
        simp [Φ₀, eL, hΦ_zero_out x t (Or.inr htab), hρ0]
    let Ψ : WithLp 2 (E × ℝ) → ℝ :=
      fun z ↦ ∫ u in Set.Icc (0 : ℝ) 1, (eL z).2 * Φ₀ (eL.symm ((eL z).1, u * (eL z).2))
    have hΨ_cd : ContDiff ℝ ∞ Ψ :=
      ContDiff.parametric_integral isCompact_Icc Subset.rfl measure_Icc_lt_top.ne
        ((contDiff_snd.comp (eL.contDiff.comp contDiff_fst)).mul (hΦ₀_cd.comp
          (eL.symm.contDiff.comp ((contDiff_fst.comp (eL.contDiff.comp contDiff_fst)).prodMk
            (contDiff_snd.mul (contDiff_snd.comp (eL.contDiff.comp contDiff_fst)))))))
    have hΨ_eq : ∀ x t, Ψ (WithLp.toLp 2 (x, t)) =
        ∫ τ in (0 : ℝ)..t, Φ₀ (WithLp.toLp 2 (x, τ)) := fun x t ↦ by
      simp only [Ψ, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_const_mul]
      simpa [eL, mul_comm, smul_eq_mul] using intervalIntegral.smul_integral_comp_add_mul
        (f := fun τ ↦ Φ₀ (WithLp.toLp 2 (x, τ))) (a := 0) (b := 1) t 0
    have hΨ_supp : tsupport Ψ ⊆ eL ⁻¹' (L ×ˢ Set.Icc a b) := by
      refine closure_minimal (fun z hz ↦ ?_)
        ((hL_comp.isClosed.prod isClosed_Icc).preimage eL.continuous)
      rw [Function.mem_support, show z = WithLp.toLp 2 (z.fst, z.snd) from rfl, hΨ_eq] at hz
      refine ⟨by by_contra hxL; exact hz (by simp [fun τ ↦ hΦ₀_zero z.fst τ (Or.inl hxL)]),
        ⟨by_contra fun hta ↦ hz ?_, by_contra fun htb ↦ hz ?_⟩⟩
      · refine (intervalIntegral.integral_congr (g := 0) fun τ hτ ↦ hΦ₀_zero z.fst τ
          (Or.inr fun hm ↦ not_le.mpr hm.1 ((Set.mem_uIcc.mp hτ).elim
            (fun h ↦ h.2.trans (not_le.mp hta).le) (fun h ↦ h.2.trans ha0.le)))).trans
          intervalIntegral.integral_zero
      · have hgt : b < z.snd := not_le.mp htb
        have hpos_z : 0 ≤ z.snd := (ha0.trans ((hJT_ab hT2_mem).1.trans
          ((hJT_ab hT2_mem).2.trans hgt))).le
        have hcont1 : Integrable (fun τ ↦ Φ (WithLp.toLp 2 (z.fst, τ))) :=
          (hΦ.continuous.comp (eL.symm.continuous.comp
            (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport
            (isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (closure_minimal
              (fun τ hτ ↦ Ioo_subset_Icc_self (by_contra fun hm ↦
                hτ (hΦ_zero_out z.fst τ (Or.inr hm)))) isClosed_Icc))
        rw [intervalIntegral.integral_of_le hpos_z]
        refine (setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioc 0 z.snd) fun τ hτ ↦
          hΦ₀_zero z.fst τ (Or.inr fun hm ↦ hτ ⟨ha0.trans hm.1, hm.2.le.trans hgt.le⟩)).trans ?_
        change ∫ τ : ℝ, (Φ (WithLp.toLp 2 (z.fst, τ)) - ρ τ * intΦ z.fst) = 0
        rw [integral_sub hcont1 ((hρ.continuous.integrable_of_hasCompactSupport hρc).mul_const _),
          integral_mul_const, β.integral_normed, one_mul, hintΦ_eq, sub_self]
    have hΨ_cyl : eL ⁻¹' (L ×ˢ Set.Icc a b) ⊆ spaceTimeCylinder K T :=
      fun z hz ↦ mem_spaceTimeCylinder.mpr ⟨hLK hz.1, hab_sub hz.2⟩
    let ψ_tf : 𝓓(Ω_T, ℝ) := ⟨Ψ, hΨ_cd, HasCompactSupport.of_support_subset_isCompact
      (eL.toHomeomorph.isCompact_preimage.mpr (hL_comp.prod isCompact_Icc))
      ((subset_tsupport _).trans hΨ_supp), hΨ_supp.trans hΨ_cyl⟩
    have hΨ_ld : ∀ z : WithLp 2 (E × ℝ), lineDeriv ℝ Ψ z (WithLp.toLp 2 (0, 1)) = Φ₀ z := by
      intro z
      have h_eq : (fun s : ℝ ↦ Ψ (z + s • WithLp.toLp 2 (0, 1))) =
          fun s : ℝ ↦ ∫ τ in (0 : ℝ)..(z.snd + s), Φ₀ (WithLp.toLp 2 (z.fst, τ)) :=
        funext fun s ↦ by
          rw [show z + s • WithLp.toLp 2 (0, 1) = WithLp.toLp 2 (z.fst, z.snd + s) from
            eL.injective (by ext <;> simp [eL]), hΨ_eq]
      have hcont : Continuous (fun τ ↦ Φ₀ (WithLp.toLp 2 (z.fst, τ))) :=
        hΦ₀_cd.continuous.comp (eL.symm.continuous.comp (continuous_const.prodMk continuous_id))
      have hd : HasDerivAt (fun s : ℝ ↦ ∫ τ in (0 : ℝ)..(z.snd + s),
          Φ₀ (WithLp.toLp 2 (z.fst, τ))) (Φ₀ (WithLp.toLp 2 (z.fst, z.snd + 0))) 0 :=
        (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 (z.snd + 0))
          (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt).comp_const_add z.snd 0
      change deriv (fun s : ℝ ↦ Ψ (z + s • WithLp.toLp 2 (0, 1))) 0 = Φ₀ z
      rw [h_eq, hd.deriv, add_zero]; rfl
    have h0 := hh_weak.integral_lineDeriv_smul_eq_neg_integral_smul ψ_tf
    simp only [Pi.zero_apply, smul_zero, integral_zero, neg_zero] at h0
    have h0' : ∫ z, Φ₀ z • h z = 0 :=
      (integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
        change lineDeriv ℝ Ψ z (WithLp.toLp 2 (0, 1)) • h z = Φ₀ z • h z
        rw [hΨ_ld])).symm.trans h0
    have hint_Φh : Integrable (fun z ↦ Φ z • h z) :=
      TestFunction.integrable_smul (Ω := Ω_T) ⟨Φ, hΦ, hΦc, hΦs⟩ hh_weak.locallyIntegrableOn
    have hint_Φc : Integrable (fun z ↦ Φ z • c z.fst) :=
      TestFunction.integrable_smul (Ω := Ω_T) ⟨Φ, hΦ, hΦc, hΦs⟩ hc_loc
    have hΦ₀_supp : tsupport Φ₀ ⊆ eL ⁻¹' (L ×ˢ Set.Icc a b) :=
      closure_minimal (fun z hz ↦ ⟨by_contra fun hx ↦ hz (hΦ₀_zero z.fst z.snd (Or.inl hx)),
        Ioo_subset_Icc_self (by_contra fun ht ↦ hz (hΦ₀_zero z.fst z.snd (Or.inr ht)))⟩)
        ((hL_comp.isClosed.prod isClosed_Icc).preimage eL.continuous)
    have hint_Φ₀h : Integrable (fun z ↦ Φ₀ z • h z) := TestFunction.integrable_smul (Ω := Ω_T)
      ⟨Φ₀, hΦ₀_cd, HasCompactSupport.of_support_subset_isCompact
        (eL.toHomeomorph.isCompact_preimage.mpr (hL_comp.prod isCompact_Icc))
        ((subset_tsupport _).trans hΦ₀_supp), hΦ₀_supp.trans hΨ_cyl⟩ hh_weak.locallyIntegrableOn
    have hint_ρh : Integrable (fun z ↦ (ρ z.snd * intΦ z.fst) • h z) :=
      (hint_Φh.sub hint_Φ₀h).congr (Filter.Eventually.of_forall fun z ↦ by
        change Φ z • h z - (Φ z - ρ (eL z).2 * intΦ (eL z).1) • h z = _
        have h1 : (eL z).1 = z.fst := rfl; have h2 : (eL z).2 = z.snd := rfl
        rw [h1, h2]; simp only [smul_eq_mul]; ring)
    have h0'' : ∫ z, Φ z • h z = ∫ z, (ρ z.snd * intΦ z.fst) • h z := by
      rw [show (fun z ↦ Φ₀ z • h z) = fun z ↦ Φ z • h z - (ρ z.snd * intΦ z.fst) • h z from
        funext fun z ↦ sub_smul _ _ _, integral_sub hint_Φh hint_ρh, sub_eq_zero] at h0'
      exact h0'
    have h_fub : ∫ z, (ρ z.snd * intΦ z.fst) • h z = ∫ z, Φ z • c z.fst := by
      have hs1 : ∀ z ∉ spaceTimeCylinder K T, (ρ z.snd * intΦ z.fst) • h z = 0 := fun z hz ↦ by
        by_cases hx : z.fst ∈ L
        · have hρ0 : ρ z.snd = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦
            hz (mem_spaceTimeCylinder.mpr ⟨hLK hx, hJ_sub (hρs ▸ hm)⟩)
          rw [hρ0, zero_mul, zero_smul]
        · have hi0 : intΦ z.fst = 0 := by
            rw [hintΦ_eq]; simp [fun s ↦ hΦ_zero_out z.fst s (Or.inl hx)]
          rw [hi0, mul_zero, zero_smul]
      have hs2 : ∀ z ∉ spaceTimeCylinder K T, Φ z • c z.fst = 0 := fun z hz ↦ by
        rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hz (hΦs hm), zero_smul]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hs1,
        ← setIntegral_eq_integral_of_forall_compl_eq_zero hs2,
        setIntegral_spaceTimeCylinder_eq hint_ρh.integrableOn,
        setIntegral_spaceTimeCylinder_eq hint_Φc.integrableOn]
      refine setIntegral_congr_fun hK_open.measurableSet fun x _ ↦ ?_
      have hIJ : ∫ t in Set.Ioo 0 T, ρ t * h (WithLp.toLp 2 (x, t)) = c x := by
        have h1 := setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume)
          (s := Set.Ioo 0 T) (f := fun t ↦ ρ t * h (WithLp.toLp 2 (x, t))) fun t ht ↦ by
            rw [image_eq_zero_of_notMem_tsupport (f := ρ) fun hm ↦ ht (hJ_sub (hρs ▸ hm)),
              zero_mul]
        have h2 := setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume)
          (s := J) (f := fun t ↦ ρ t * h (WithLp.toLp 2 (x, t))) fun t ht ↦ by
            rw [image_eq_zero_of_notMem_tsupport (f := ρ) (hρs ▸ ht), zero_mul]
        exact h1.trans h2.symm
      calc ∫ t in Set.Ioo 0 T, (ρ t * intΦ x) • h (WithLp.toLp 2 (x, t))
          = intΦ x * ∫ t in Set.Ioo 0 T, ρ t * h (WithLp.toLp 2 (x, t)) := by
            simp_rw [smul_eq_mul, ← integral_const_mul]; congr 1; ext t; ring
        _ = intΦ x * c x := by rw [hIJ]
        _ = ∫ t in Set.Ioo 0 T, Φ (WithLp.toLp 2 (x, t)) • c x := by
            rw [hintΦ_eq, ← setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs ↦
              hΦ_zero_out x s (Or.inr fun hm ↦ hs (hab_sub (Ioo_subset_Icc_self hm)))]
            simp_rw [smul_eq_mul, integral_mul_const]
    rw [show (fun z ↦ Φ z • (h z - c z.fst)) = fun z ↦ Φ z • h z - Φ z • c z.fst from
      funext fun z ↦ smul_sub _ _ _, integral_sub hint_Φh hint_Φc, h0'', h_fub, sub_self]
  refine ⟨fun z ↦ c z.fst + G z, (hc_m.comp eL.continuous.measurable.fst).add hG_m, ?_, ?_⟩
  · filter_upwards [(ae_restrict_iff' (measurableSet_spaceTimeCylinder hK_open.measurableSet T))
      |>.mpr hhc_ae] with z hz
    dsimp only [h, Pi.sub_apply] at hz; linarith [sub_eq_zero.mp hz]
  · filter_upwards [hdt_prod.prod_right_ae] with x hdt_x t ht t' ht' htt'
    have hdt_Ioc : IntegrableOn (fun τ ↦ dt_f (WithLp.toLp 2 (x, τ))) (Set.Ioc 0 T) volume :=
      IntegrableOn.congr_set_ae hdt_x Ioo_ae_eq_Ioc.symm
    have hG1 : G (WithLp.toLp 2 (x, t')) = ∫ τ in (0 : ℝ)..t', dt_f (WithLp.toLp 2 (x, τ)) :=
      (intervalIntegral.integral_of_le ht'.1.le).symm
    have hG2 : G (WithLp.toLp 2 (x, t)) = ∫ τ in (0 : ℝ)..t, dt_f (WithLp.toLp 2 (x, τ)) :=
      (intervalIntegral.integral_of_le ht.1.le).symm
    change |(c x + G (WithLp.toLp 2 (x, t'))) - (c x + G (WithLp.toLp 2 (x, t)))| ≤ _
    rw [show (c x + G (WithLp.toLp 2 (x, t'))) - (c x + G (WithLp.toLp 2 (x, t))) =
      G (WithLp.toLp 2 (x, t')) - G (WithLp.toLp 2 (x, t)) by ring, hG1, hG2,
      intervalIntegral.integral_interval_sub_left ((intervalIntegrable_iff_integrableOn_Ioc_of_le
        ht'.1.le).mpr (hdt_Ioc.mono_set (Set.Ioc_subset_Ioc_right ht'.2.le)))
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le).mpr
          (hdt_Ioc.mono_set (Set.Ioc_subset_Ioc_right ht.2.le))),
      intervalIntegral.integral_of_le htt', integral_Ioc_eq_integral_Ioo]
    exact abs_integral_le_integral_abs

/-- **Anisotropic space-time `W^{s',1}(K_T)` interpolation (weak time-derivative form).**
Assume `1 ≤ Module.finrank ℝ E` and `0 < s' < s₀ < 1`. There exists `C > 0` depending only on
`E`, `s'`, and `s₀` such that for every open bounded set `K : Set E`, every `T > 0`, and every
measurable pair `f, dt_f : WithLp 2 (E × ℝ) → ℝ` with weak time derivative `dt_f` on `K × (0, T)`,
`gagliardoEnergy 1 s' (spaceTimeCylinder K T) f ≠ ⊤` and the interpolation bound holds. -/
theorem exists_gagliardoSeminorm_spaceTimeCylinder_le_of_hasWeakLineDerivOn
    (hE : 1 ≤ Module.finrank ℝ E) {s' s₀ : ℝ} (hs'0 : 0 < s') (hs's₀ : s' < s₀) (hs₀1 : s₀ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {K : Set E} (hK_open : IsOpen K), Bornology.IsBounded K →
      ∀ {T : ℝ}, 0 < T → ∀ {f dt_f : WithLp 2 (E × ℝ) → ℝ}, Measurable f → Measurable dt_f →
        HasWeakLineDerivOn volume ⟨spaceTimeCylinder K T, isOpen_spaceTimeCylinder hK_open T⟩
          f dt_f (WithLp.toLp 2 (0, 1)) →
        IntegrableOn dt_f (spaceTimeCylinder K T) volume →
        IntegrableOn (fun t ↦ gagliardoSeminorm 1 s₀ K (fun x ↦ f (WithLp.toLp 2 (x, t))))
          (Set.Ioo 0 T) volume →
        (∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
          gagliardoEnergy 1 s₀ K (fun x ↦ f (WithLp.toLp 2 (x, t))) ≠ ⊤) →
        gagliardoEnergy 1 s' (spaceTimeCylinder K T) f ≠ ⊤ ∧
          gagliardoSeminorm 1 s' (spaceTimeCylinder K T) f ≤
            C * (T ^ (1 - s₀) * Metric.diam K ^ (s₀ - s') *
                (∫ z in spaceTimeCylinder K T, |dt_f z|) +
              T ^ (s₀ - s') * ∫ t in Set.Ioo 0 T,
                gagliardoSeminorm 1 s₀ K (fun x ↦ f (WithLp.toLp 2 (x, t)))) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_gagliardoSeminorm_spaceTimeCylinder_le (E := E) hE hs'0 hs's₀
    hs₀1
  refine ⟨C, hC_pos, fun {K} hK_open hK_bdd {T} hT {f dt_f} hf_m hdt_m hw hdt_int
      hsp_int hsp_fin ↦ ?_⟩
  obtain ⟨g, hg_m, hfg_ae, hftc⟩ :=
    measurable_ae_eq_spaceTimeCylinder_of_hasWeakLineDerivOn hK_open hT hf_m hdt_m hw hdt_int
  have hfg_slice : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      (fun x ↦ f (WithLp.toLp 2 (x, t))) =ᵐ[volume.restrict K]
        fun x ↦ g (WithLp.toLp 2 (x, t)) := by
    have hm_diff : Measurable (fun z ↦ ‖f z - g z‖ₑ) := (hf_m.sub hg_m).eNorm
    have hm_prod : Measurable (fun p : E × ℝ ↦ ‖f (WithLp.toLp 2 p) - g (WithLp.toLp 2 p)‖ₑ) :=
      hm_diff.comp (MeasurableEquiv.toLp 2 (E × ℝ)).measurable
    have h0 : ∫⁻ z in spaceTimeCylinder K T, ‖f z - g z‖ₑ ∂volume = 0 :=
      (lintegral_eq_zero_iff hm_diff).mpr (hfg_ae.mono fun z hz ↦ by simp [hz])
    rw [setLIntegral_spaceTimeCylinder_eq T hm_diff,
      lintegral_lintegral_swap hm_prod.aemeasurable] at h0
    filter_upwards [(lintegral_eq_zero_iff
      ((hm_prod.comp measurable_swap).lintegral_prod_right')).mp h0] with t ht
    exact ((lintegral_eq_zero_iff
      (hm_prod.comp (measurable_id.prodMk measurable_const))).mp ht).mono fun _ hx ↦
      sub_eq_zero.mp (eNorm_eq_zero.mp hx)
  have hsem_eq : (fun t ↦ gagliardoSeminorm 1 s₀ K (fun x ↦ f (WithLp.toLp 2 (x, t)))) =ᵐ[
      volume.restrict (Set.Ioo 0 T)]
      fun t ↦ gagliardoSeminorm 1 s₀ K (fun x ↦ g (WithLp.toLp 2 (x, t))) :=
    hfg_slice.mono fun _ ht ↦ gagliardoSeminorm_congr_ae ht
  have hsp_fin_g : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      gagliardoEnergy 1 s₀ K (fun x ↦ g (WithLp.toLp 2 (x, t))) ≠ ⊤ := by
    filter_upwards [hsp_fin, hfg_slice] with t hfin ht; rwa [← gagliardoEnergy_congr_ae ht]
  obtain ⟨hg_fin, hg_le⟩ := hC hK_open.measurableSet hK_bdd hT hg_m hdt_m hdt_int
    (hsp_int.congr_fun_ae hsem_eq) hsp_fin_g hftc
  rw [← gagliardoEnergy_congr_ae hfg_ae] at hg_fin
  rw [← gagliardoSeminorm_congr_ae hfg_ae, ← integral_congr_ae hsem_eq] at hg_le
  exact ⟨hg_fin, hg_le⟩

private lemma gagliardoEnergy_spaceTimeCylinder_ball_ge {s' R r c : ℝ}
    (hR : 0 < R) (hrR : r ≤ R) (hc : 0 < c) (hs'0 : 0 < s')
    {f : WithLp 2 (E × ℝ) → ℝ} (hf_m : Measurable f)
    (hdiff : ∀ x ∈ ball (0 : E) r, ∀ t ∈ Set.Ioo (3 * R / 4) R,
      ∀ y ∈ ball (0 : E) r, ∀ t' ∈ Set.Ioo 0 (R / 4),
        c ≤ |f (WithLp.toLp 2 (x, t)) - f (WithLp.toLp 2 (y, t'))|) :
    ENNReal.ofReal (c * (3 * R) ^ (-((Module.finrank ℝ (WithLp 2 (E × ℝ)) : ℝ) + 1 * s'))) *
      ((volume : Measure E) (ball (0 : E) r) * ENNReal.ofReal (R / 4)) *
      ((volume : Measure E) (ball (0 : E) r) * ENNReal.ofReal (R / 4)) ≤
      gagliardoEnergy 1 s' (spaceTimeCylinder (ball (0 : E) R) R) f := by
  let N : ℝ := (Module.finrank ℝ (WithLp 2 (E × ℝ)) : ℝ) + 1 * s'
  have hN0 : 0 < N := by dsimp [N]; positivity
  have h_ker_m : Measurable (fun q : WithLp 2 (E × ℝ) × WithLp 2 (E × ℝ) ↦
      ‖f q.1 - f q.2‖ₑ ^ (1 : ℝ) / ‖q.1 - q.2‖ₑ ^ N) :=
    ((((hf_m.comp measurable_fst).sub (hf_m.comp measurable_snd)).eNorm).pow_const (1 : ℝ)).div
      (((measurable_fst.sub measurable_snd).eNorm).pow_const N)
  have h_eq : gagliardoEnergy 1 s' (spaceTimeCylinder (ball (0 : E) R) R) f =
      ∫⁻ x in ball (0 : E) R, ∫⁻ t in Set.Ioo 0 R, ∫⁻ y in ball (0 : E) R, ∫⁻ t' in Set.Ioo 0 R,
        ‖f (WithLp.toLp 2 (x, t)) - f (WithLp.toLp 2 (y, t'))‖ₑ ^ (1 : ℝ) /
          ‖WithLp.toLp 2 (x, t) - WithLp.toLp 2 (y, t')‖ₑ ^ N ∂volume ∂volume ∂volume ∂volume := by
    rw [gagliardoEnergy_def]
    change ∫⁻ z in spaceTimeCylinder (ball (0 : E) R) R,
      (∫⁻ z' in spaceTimeCylinder (ball (0 : E) R) R,
        ‖f z - f z'‖ₑ ^ (1 : ℝ) / ‖z - z'‖ₑ ^ N ∂volume) ∂volume = _
    rw [setLIntegral_spaceTimeCylinder_eq R h_ker_m.lintegral_prod_right']
    refine lintegral_congr fun x ↦ lintegral_congr fun t ↦ ?_
    have hm_z' : Measurable (fun z' : WithLp 2 (E × ℝ) ↦
        ‖f (WithLp.toLp 2 (x, t)) - f z'‖ₑ ^ (1 : ℝ) /
          ‖WithLp.toLp 2 (x, t) - z'‖ₑ ^ N) :=
      (((measurable_const.sub hf_m).eNorm).pow_const (1 : ℝ)).div
        (((measurable_const.sub measurable_id).eNorm).pow_const N)
    exact setLIntegral_spaceTimeCylinder_eq R hm_z'
  rw [h_eq]
  let M_0 : ℝ≥0∞ := ENNReal.ofReal (c * (3 * R) ^ (-N))
  have hk_le : ∀ x ∈ ball (0 : E) r, ∀ t ∈ Set.Ioo (3 * R / 4) R,
      ∀ y ∈ ball (0 : E) r, ∀ t' ∈ Set.Ioo 0 (R / 4),
        M_0 ≤ ‖f (WithLp.toLp 2 (x, t)) - f (WithLp.toLp 2 (y, t'))‖ₑ ^ (1 : ℝ) /
          ‖WithLp.toLp 2 (x, t) - WithLp.toLp 2 (y, t')‖ₑ ^ N := by
    intro x hx t ht y hy t' ht'
    let z : WithLp 2 (E × ℝ) := WithLp.toLp 2 (x, t) - WithLp.toLp 2 (y, t')
    have htt' : 0 < t - t' := by linarith [ht.1, ht'.2]
    have hz_pos : 0 < ‖z‖ := (htt'.trans_le (le_abs_self _)).trans_le
      (by simpa [z, Real.norm_eq_abs] using WithLp.norm_snd_le E z)
    have hxy_le : ‖x - y‖ ≤ 2 * R := by
      have hx' : ‖x‖ < r := by simpa using hx
      have hy' : ‖y‖ < r := by simpa using hy
      linarith [norm_sub_le x y]
    have hzt_le : ‖t - t'‖ ≤ R := by rw [Real.norm_eq_abs, abs_of_pos htt']; linarith [ht.2, ht'.1]
    have hz_le : ‖z‖ ≤ 3 * R := by
      rw [WithLp.prod_norm_eq_of_L2]; refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      change ‖x - y‖ ^ 2 + ‖t - t'‖ ^ 2 ≤ (3 * R) ^ 2
      nlinarith [norm_nonneg (x - y), norm_nonneg (t - t')]
    change _ ≤ _ / ‖z‖ₑ ^ N
    rw [ENNReal.rpow_one, div_enorm_rpow_eq_mul_ofReal_neg _ hz_pos, Real.eNorm_eq_ofReal_abs,
      ← ENNReal.ofReal_mul (abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul (hdiff x hx t ht y hy t' ht')
      (Real.rpow_le_rpow_of_nonpos hz_pos hz_le (neg_nonpos.mpr hN0.le))
      (Real.rpow_nonneg (by positivity) _) (hc.le.trans (hdiff x hx t ht y hy t' ht')))
  have h1 : ∫⁻ _ in ball (0 : E) r, ∫⁻ _ in Set.Ioo (3 * R / 4) R,
      ∫⁻ _ in ball (0 : E) r, ∫⁻ _ in Set.Ioo 0 (R / 4), M_0 ∂volume ∂volume ∂volume ∂volume ≤
      ∫⁻ x in ball (0 : E) R, ∫⁻ t in Set.Ioo 0 R, ∫⁻ y in ball (0 : E) R, ∫⁻ t' in Set.Ioo 0 R,
        ‖f (WithLp.toLp 2 (x, t)) - f (WithLp.toLp 2 (y, t'))‖ₑ ^ (1 : ℝ) /
          ‖WithLp.toLp 2 (x, t) - WithLp.toLp 2 (y, t')‖ₑ ^ N ∂volume ∂volume ∂volume ∂volume :=
    (lintegral_mono_ae ((ae_restrict_mem measurableSet_ball).mono fun x hx ↦
      lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦
        lintegral_mono_ae ((ae_restrict_mem measurableSet_ball).mono fun y hy ↦
          lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioo).mono fun t' ht' ↦
            hk_le x hx t ht y hy t' ht'))))).trans
      ((lintegral_mono_set (ball_subset_ball hrR)).trans (lintegral_mono fun _ ↦
        (lintegral_mono_set (Ioo_subset_Ioo (by linarith) le_rfl)).trans (lintegral_mono fun _ ↦
          (lintegral_mono_set (ball_subset_ball hrR)).trans (lintegral_mono fun _ ↦
            lintegral_mono_set (Ioo_subset_Ioo le_rfl (by linarith))))))
  have hL : M_0 * ((volume : Measure E) (ball (0 : E) r) * ENNReal.ofReal (R / 4)) *
      ((volume : Measure E) (ball (0 : E) r) * ENNReal.ofReal (R / 4)) =
      ∫⁻ _ in ball (0 : E) r, ∫⁻ _ in Set.Ioo (3 * R / 4) R,
        ∫⁻ _ in ball (0 : E) r, ∫⁻ _ in Set.Ioo 0 (R / 4), M_0 ∂volume ∂volume ∂volume ∂volume := by
    have hV1 : (volume : Measure ℝ) (Set.Ioo 0 (R / 4)) = ENNReal.ofReal (R / 4) := by
      rw [Real.volume_Ioo, sub_zero]
    have hV2 : (volume : Measure ℝ) (Set.Ioo (3 * R / 4) R) = ENNReal.ofReal (R / 4) := by
      rw [Real.volume_Ioo, show R - 3 * R / 4 = R / 4 by ring]
    simp_rw [setLIntegral_const, hV1, hV2]; ring
  exact hL.trans_le h1

/-- **Non-vacuity witness on the unit space-time cylinder.**
For `1 ≤ Module.finrank ℝ E` and `0 < s' < s₀ < 1`, there exists an explicit smooth bump-modulated
pair `f, dt_f : WithLp 2 (E × ℝ) → ℝ` on `spaceTimeCylinder (ball 0 1) 1` satisfying all hypotheses
of `exists_gagliardoSeminorm_spaceTimeCylinder_le_of_hasWeakLineDerivOn` with strictly positive
space-time Gagliardo seminorm and strictly positive `L¹` time-derivative norm. -/
theorem exists_spaceTimeCylinder_witness
    (hE : 1 ≤ Module.finrank ℝ E) {s' s₀ : ℝ} (hs'0 : 0 < s') (hs's₀ : s' < s₀) (hs₀1 : s₀ < 1) :
    ∃ f dt_f : WithLp 2 (E × ℝ) → ℝ, Measurable f ∧ Measurable dt_f ∧
      HasWeakLineDerivOn volume
        ⟨spaceTimeCylinder (ball (0 : E) 1) 1, isOpen_spaceTimeCylinder isOpen_ball 1⟩
        f dt_f (WithLp.toLp 2 (0, 1)) ∧
      IntegrableOn dt_f (spaceTimeCylinder (ball (0 : E) 1) 1) volume ∧
      IntegrableOn
        (fun t ↦ gagliardoSeminorm 1 s₀ (ball (0 : E) 1) (fun x ↦ f (WithLp.toLp 2 (x, t))))
        (Set.Ioo 0 1) volume ∧
      (∀ᵐ t ∂volume.restrict (Set.Ioo 0 1),
        gagliardoEnergy 1 s₀ (ball (0 : E) 1) (fun x ↦ f (WithLp.toLp 2 (x, t))) ≠ ⊤) ∧
      0 < gagliardoSeminorm 1 s' (spaceTimeCylinder (ball (0 : E) 1) 1) f ∧
      0 < ∫ z in spaceTimeCylinder (ball (0 : E) 1) 1, |dt_f z| := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hE
  let eL : WithLp 2 (E × ℝ) ≃L[ℝ] E × ℝ := WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ
  let χ : ContDiffBump (0 : E) := ⟨1 / 4, 1 / 2, by positivity, by norm_num⟩
  let f : WithLp 2 (E × ℝ) → ℝ := fun z ↦ (eL z).2 * χ (eL z).1
  let dt_f : WithLp 2 (E × ℝ) → ℝ := fun z ↦ χ (eL z).1
  have hf_cd : ContDiff ℝ ∞ f :=
    (contDiff_snd.comp eL.contDiff).mul (χ.contDiff.comp (contDiff_fst.comp eL.contDiff))
  have hdt_cd : ContDiff ℝ ∞ dt_f := χ.contDiff.comp (contDiff_fst.comp eL.contDiff)
  have hf_m : Measurable f := hf_cd.continuous.measurable
  have hdt_m : Measurable dt_f := hdt_cd.continuous.measurable
  have hw : HasWeakLineDerivOn volume
      ⟨spaceTimeCylinder (ball (0 : E) 1) 1, isOpen_spaceTimeCylinder isOpen_ball 1⟩
      f dt_f (WithLp.toLp 2 (0, 1)) := by
    refine TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
      (hf_cd.continuous.locallyIntegrable.locallyIntegrableOn _)
      (hdt_cd.continuous.locallyIntegrable.locallyIntegrableOn _) fun z _ ↦ ?_
    have h_eq : (fun s : ℝ ↦ f (z + s • WithLp.toLp 2 (0, 1))) =
        fun s : ℝ ↦ (z.snd + s) * χ z.fst :=
      funext fun s ↦ by simp [f, eL]
    rw [HasLineDerivAt, h_eq]
    simpa [dt_f, eL] using ((hasDerivAt_id (0 : ℝ)).const_add z.snd).mul_const (χ z.fst)
  have hdt_int : IntegrableOn dt_f (spaceTimeCylinder (ball (0 : E) 1) 1) volume :=
    ContinuousOn.integrableOn_of_subset_isCompact hdt_cd.continuous.continuousOn
      (eL.toHomeomorph.isCompact_preimage.mpr (isCompact_closedBall (0 : E) 1 |>.prod
        isCompact_Icc)) (measurableSet_spaceTimeCylinder measurableSet_ball 1)
      (fun z hz ↦ ⟨ball_subset_closedBall (mem_spaceTimeCylinder.mp hz).1,
        Ioo_subset_Icc_self (mem_spaceTimeCylinder.mp hz).2⟩)
      (isBounded_spaceTimeCylinder isBounded_ball 1).measure_lt_top.ne
  have hχ_wsp : MemWsp 1 s₀ (ball (0 : E) 1) χ := by
    let φ : 𝓓((⊤ : Opens E), ℝ) := ⟨χ, χ.contDiff, χ.hasCompactSupport, subset_univ _⟩
    have hm := W1p.memWsp_top (E := E) (p := 1) ENNReal.one_ne_top (hs'0.trans hs's₀) hs₀1
      (W1p.ofTestFunctionₗ volume ⊤ 1 φ)
    rw [ENNReal.toReal_one] at hm
    exact (hm.congr_ae (W1p.value_ofTestFunctionₗ_ae φ)).mono (subset_univ _)
  have hsp_int : IntegrableOn
      (fun t ↦ gagliardoSeminorm 1 s₀ (ball (0 : E) 1) (fun x ↦ f (WithLp.toLp 2 (x, t))))
      (Set.Ioo 0 1) volume := by
    simp_rw [show ∀ t : ℝ,
        gagliardoSeminorm 1 s₀ (ball (0 : E) 1) (fun x ↦ f (WithLp.toLp 2 (x, t))) =
          |t| * gagliardoSeminorm 1 s₀ (ball (0 : E) 1) χ from fun t ↦
      gagliardoSeminorm_smul one_pos s₀ (ball (0 : E) 1) t χ]
    exact (continuous_abs.mul continuous_const).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hsp_fin : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 1),
      gagliardoEnergy 1 s₀ (ball (0 : E) 1) (fun x ↦ f (WithLp.toLp 2 (x, t))) ≠ ⊤ :=
    ae_of_all _ fun t ↦ by
      change gagliardoEnergy 1 s₀ (ball (0 : E) 1) (t • (χ : E → ℝ)) ≠ ⊤
      rw [gagliardoEnergy_smul zero_le_one, ENNReal.rpow_one]
      exact ENNReal.mul_ne_top eNorm_ne_top hχ_wsp.gagliardoEnergy_ne_top
  obtain ⟨_, _, hC_main⟩ :=
    exists_gagliardoSeminorm_spaceTimeCylinder_le_of_hasWeakLineDerivOn (E := E) hE hs'0 hs's₀ hs₀1
  have hf_fin := (hC_main isOpen_ball isBounded_ball one_pos hf_m hdt_m hw hdt_int hsp_int
    hsp_fin).1
  have hge := gagliardoEnergy_spaceTimeCylinder_ball_ge (E := E) (R := 1) (r := 1 / 4) (c := 1 / 2)
    one_pos (by norm_num) (by positivity) hs'0 hf_m fun x hx t ht y hy t' ht' ↦ by
      have hdf : f (WithLp.toLp 2 (x, t)) - f (WithLp.toLp 2 (y, t')) = t - t' := by
        simp [f, eL, χ.one_of_mem_closedBall (ball_subset_closedBall hx),
          χ.one_of_mem_closedBall (ball_subset_closedBall hy)]
      rw [hdf, abs_of_pos (by linarith [ht.1, ht'.2])]; linarith [ht.1, ht'.2]
  have hpos1 : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / 2 * (3 * 1) ^
      (-((Module.finrank ℝ (WithLp 2 (E × ℝ)) : ℝ) + 1 * s'))) :=
    ENNReal.ofReal_pos.mpr (by positivity)
  have hpos2 : (0 : ℝ≥0∞) <
      (volume : Measure E) (ball (0 : E) (1 / 4)) * ENNReal.ofReal (1 / 4) :=
    ENNReal.mul_pos (measure_ball_pos volume (0 : E) (by positivity)).ne'
      (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have h_pos_en : 0 < gagliardoEnergy 1 s' (spaceTimeCylinder (ball (0 : E) 1) 1) f :=
    lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.mul_pos hpos1.ne' hpos2.ne').ne' hpos2.ne') hge
  have h_pos_dt : 0 < ∫ z in spaceTimeCylinder (ball (0 : E) 1) 1, |dt_f z| := by
    have hsub : spaceTimeCylinder (ball (0 : E) (1 / 4)) 1 ⊆ spaceTimeCylinder (ball (0 : E) 1) 1 :=
      fun z hz ↦ mem_spaceTimeCylinder.mpr
        ⟨ball_subset_ball (by norm_num) (mem_spaceTimeCylinder.mp hz).1,
          (mem_spaceTimeCylinder.mp hz).2⟩
    have heq : Set.EqOn (fun z ↦ |dt_f z|) (fun _ ↦ 1)
        (spaceTimeCylinder (ball (0 : E) (1 / 4)) 1) := fun z hz ↦ by
      have hz' : z.fst ∈ ball (0 : E) (1 / 4) := (mem_spaceTimeCylinder.mp hz).1
      change |χ z.fst| = 1
      rw [χ.one_of_mem_closedBall (ball_subset_closedBall hz'), abs_one]
    refine lt_of_lt_of_le ?_ (setIntegral_mono_set hdt_int.norm
      (ae_of_all _ fun _ ↦ abs_nonneg _) hsub.eventuallySubset)
    rw [setIntegral_congr_fun (measurableSet_spaceTimeCylinder measurableSet_ball 1) heq,
      setIntegral_const, smul_eq_mul, mul_one, measureReal_def,
      volume_spaceTimeCylinder measurableSet_ball 1, Real.volume_Ioo, sub_zero,
      ENNReal.ofReal_one, mul_one]
    exact ENNReal.toReal_pos (measure_ball_pos volume (0 : E) (by positivity)).ne'
      measure_ball_lt_top.ne
  refine ⟨f, dt_f, hf_m, hdt_m, hw, hdt_int, hsp_int, hsp_fin, ?_, h_pos_dt⟩
  rw [gagliardoSeminorm_def, div_one, Real.rpow_one]
  exact ENNReal.toReal_pos h_pos_en.ne' hf_fin

/-- **Sharpness witness: impossibility of a diameter- and horizon-independent bound.**
For `1 ≤ Module.finrank ℝ E` and `0 < s' < s₀ < 1`, there exists no constant `C : ℝ` independent of
`K` and `T` such that every open bounded set `K : Set E`, every `T > 0`, and every smooth function
`f : WithLp 2 (E × ℝ) → ℝ` satisfy the unweighted space-time Gagliardo bound. -/
theorem not_exists_spaceTimeCylinder_bound_indep_diam
    (hE : 1 ≤ Module.finrank ℝ E) {s' s₀ : ℝ} (hs'0 : 0 < s') (hs's₀ : s' < s₀) (hs₀1 : s₀ < 1) :
    ¬ ∃ C : ℝ, ∀ (K : Set E), IsOpen K → Bornology.IsBounded K →
      ∀ (T : ℝ), 0 < T → ∀ (f : WithLp 2 (E × ℝ) → ℝ), ContDiff ℝ ∞ f →
        gagliardoSeminorm 1 s' (spaceTimeCylinder K T) f ≤
          C * ((∫ z in spaceTimeCylinder K T, |lineDeriv ℝ f z (WithLp.toLp 2 (0, 1))|) +
            ∫ t in Set.Ioo 0 T,
              gagliardoSeminorm 1 s₀ K (fun x ↦ f (WithLp.toLp 2 (x, t)))) := by
  rintro ⟨C, hC⟩
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hE
  let n : ℕ := Module.finrank ℝ E
  let N : ℝ := (Module.finrank ℝ (WithLp 2 (E × ℝ)) : ℝ) + 1 * s'
  have hN_eq : N = (n : ℝ) + 1 + s' := by
    dsimp [N, n]; rw [finrank_spaceTime, Nat.cast_add, Nat.cast_one, one_mul]
  let vol1 : ℝ := (volume : Measure E).real (ball (0 : E) 1)
  have hvol1_pos : 0 < vol1 :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : E) one_pos).ne' measure_ball_lt_top.ne
  let c₀ : ℝ := (1 / 2) * (3 : ℝ) ^ (-N) * (vol1 / 4) ^ 2
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
  let eL : WithLp 2 (E × ℝ) ≃L[ℝ] E × ℝ := WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ
  let f : WithLp 2 (E × ℝ) → ℝ := fun z ↦ (eL z).2
  have hf_cd : ContDiff ℝ ∞ f := contDiff_snd.comp eL.contDiff
  have hld_one : ∀ z : WithLp 2 (E × ℝ), lineDeriv ℝ f z (WithLp.toLp 2 (0, 1)) = 1 := fun z ↦ by
    have h_eq : (fun s : ℝ ↦ f (z + s • WithLp.toLp 2 (0, 1))) = fun s : ℝ ↦ z.snd + s :=
      funext fun s ↦ by simp [f, eL]
    rw [lineDeriv, h_eq, deriv_const_add, deriv_id'']
  obtain ⟨_, _, hC_fin⟩ :=
    exists_gagliardoSeminorm_spaceTimeCylinder_le (E := E) hE hs'0 hs's₀ hs₀1
  have h_for_R : ∀ {R : ℝ}, 0 < R → c₀ * R ^ ((n : ℝ) + 2 - s') ≤ C * (vol1 * R ^ (n + 1)) := by
    intro R hR
    have hball_vol : (volume : Measure E) (ball (0 : E) R) = ENNReal.ofReal (R ^ n * vol1) := by
      rw [Measure.addHaar_ball_of_pos volume (0 : E) hR, ← ENNReal.ofReal_toReal
        (measure_ball_lt_top (x := (0 : E)) (r := 1)).ne,
        ← ENNReal.ofReal_mul (pow_nonneg hR.le _)]
      rfl
    have hfin : gagliardoEnergy 1 s' (spaceTimeCylinder (ball (0 : E) R) R) f ≠ ⊤ :=
      (hC_fin measurableSet_ball isBounded_ball hR hf_cd.continuous.measurable
        (measurable_const (a := (1 : ℝ)))
        (integrableOn_const
          (hs := (isBounded_spaceTimeCylinder isBounded_ball R).measure_lt_top.ne))
        (by simp_rw [show ∀ t : ℝ, (fun x : E ↦ f (WithLp.toLp 2 (x, t))) = fun _ ↦ t from
          fun _ ↦ rfl, gagliardoSeminorm_const one_pos]; exact integrableOn_zero)
        (ae_of_all _ fun t ↦ by
          change gagliardoEnergy 1 s₀ (ball (0 : E) R) (fun _ ↦ t) ≠ ⊤
          rw [gagliardoEnergy_const one_pos]; exact ENNReal.zero_ne_top)
        (ae_of_all _ fun x t _ t' _ htt' ↦ by
          change |t' - t| ≤ ∫ _ in Set.Ioo t t', |(1 : ℝ)|
          rw [abs_of_nonneg (sub_nonneg.mpr htt'), abs_one, setIntegral_const, smul_eq_mul,
            mul_one, measureReal_def, Real.volume_Ioo,
            ENNReal.toReal_ofReal (sub_nonneg.mpr htt')])).1
    have hge := gagliardoEnergy_spaceTimeCylinder_ball_ge (E := E) hR le_rfl (half_pos hR) hs'0
      hf_cd.continuous.measurable fun x _ t ht y _ t' ht' ↦ by
        change R / 2 ≤ |t - t'|
        rw [abs_of_pos (by linarith [ht.1, ht'.2])]; linarith [ht.1, ht'.2]
    rw [hball_vol] at hge
    have h_lhs_eq : ENNReal.ofReal ((R / 2) * (3 * R) ^ (-N)) *
        (ENNReal.ofReal (R ^ n * vol1) * ENNReal.ofReal (R / 4)) *
        (ENNReal.ofReal (R ^ n * vol1) * ENNReal.ofReal (R / 4)) =
        ENNReal.ofReal (c₀ * R ^ ((n : ℝ) + 2 - s')) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1; rw [Real.mul_rpow (by positivity) hR.le]
      have hexp : R * R ^ (-N) * (R ^ n * (R / 4)) * (R ^ n * (R / 4)) =
          (1 / 16) * R ^ ((n : ℝ) + 2 - s') := by
        have hR3 : R * R * R = R ^ (3 : ℝ) := by
          rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
        have hRn : (R ^ n : ℝ) = R ^ (n : ℝ) := (Real.rpow_natCast R n).symm
        calc R * R ^ (-N) * (R ^ n * (R / 4)) * (R ^ n * (R / 4))
            = (1 / 16) * ((R * R * R) * (R ^ n * R ^ n) * R ^ (-N)) := by ring
          _ = (1 / 16) * (R ^ (3 : ℝ) * (R ^ (n : ℝ) * R ^ (n : ℝ)) * R ^ (-N)) := by
              rw [hR3, hRn]
          _ = (1 / 16) * R ^ ((3 : ℝ) + (n : ℝ) + (n : ℝ) + -N) := by
              rw [← Real.rpow_add hR, ← Real.rpow_add hR, ← Real.rpow_add hR]; ring_nf
          _ = (1 / 16) * R ^ ((n : ℝ) + 2 - s') := by
              congr 2; rw [hN_eq]; ring
      dsimp only [c₀]
      calc R / 2 * (3 ^ (-N) * R ^ (-N)) * (R ^ n * vol1 * (R / 4)) *
            (R ^ n * vol1 * (R / 4))
          = (1 / 2) * 3 ^ (-N) * vol1 ^ 2 *
              (R * R ^ (-N) * (R ^ n * (R / 4)) * (R ^ n * (R / 4))) := by ring
        _ = 1 / 2 * 3 ^ (-N) * (vol1 / 4) ^ 2 * R ^ ((n : ℝ) + 2 - s') := by rw [hexp]; ring
    rw [h_lhs_eq] at hge
    have h_sem_ge : c₀ * R ^ ((n : ℝ) + 2 - s') ≤
        gagliardoSeminorm 1 s' (spaceTimeCylinder (ball (0 : E) R) R) f := by
      rw [gagliardoSeminorm_def, div_one, Real.rpow_one,
        ← ENNReal.toReal_ofReal (show 0 ≤ c₀ * R ^ ((n : ℝ) + 2 - s') by positivity)]
      exact ENNReal.toReal_mono hfin hge
    have h_app := hC (ball (0 : E) R) isOpen_ball isBounded_ball R hR f hf_cd
    have h_rhs_dt : ∫ z in spaceTimeCylinder (ball (0 : E) R) R,
        |lineDeriv ℝ f z (WithLp.toLp 2 (0, 1))| = vol1 * R ^ (n + 1) := by
      simp_rw [hld_one, abs_one]
      rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def,
        volume_spaceTimeCylinder measurableSet_ball R, hball_vol, Real.volume_Ioo, sub_zero,
        ← ENNReal.ofReal_mul (by positivity), ENNReal.toReal_ofReal (by positivity)]
      ring
    have h_rhs_sp : ∫ t in Set.Ioo 0 R,
        gagliardoSeminorm 1 s₀ (ball (0 : E) R) (fun x ↦ f (WithLp.toLp 2 (x, t))) = 0 := by
      simp_rw [show ∀ t : ℝ, (fun x : E ↦ f (WithLp.toLp 2 (x, t))) = fun _ ↦ t from
        fun _ ↦ rfl, gagliardoSeminorm_const one_pos, integral_zero]
    rw [h_rhs_dt, h_rhs_sp, add_zero] at h_app
    exact h_sem_ge.trans h_app
  have h1s' : 0 < 1 - s' := by linarith
  let M : ℝ := max C 0 * vol1 / c₀ + 1
  have hM_pos : 0 < M := by dsimp [M]; positivity
  let R : ℝ := M ^ (1 / (1 - s'))
  have hR_pos : 0 < R := Real.rpow_pos_of_pos hM_pos _
  have hR_pow : R ^ (1 - s') = M := by
    dsimp [R]; rw [← Real.rpow_mul hM_pos.le, one_div_mul_cancel h1s'.ne', Real.rpow_one]
  have hineq := h_for_R hR_pos
  have hsplit : R ^ ((n : ℝ) + 2 - s') = R ^ (1 - s') * R ^ (n + 1) := by
    rw [← Real.rpow_natCast R (n + 1), ← Real.rpow_add hR_pos]; congr 1; push_cast; ring
  rw [hsplit, hR_pow] at hineq
  have hRn1_pos : 0 < R ^ (n + 1) := pow_pos hR_pos _
  have hcancel : c₀ * M ≤ C * vol1 := by nlinarith [hineq]
  have hgt : C * vol1 < c₀ * M := by
    have : max C 0 * vol1 < c₀ * M := by
      dsimp [M]; rw [mul_add, mul_div_cancel₀ _ hc₀_pos.ne', mul_one]; linarith
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_left C 0) hvol1_pos.le) this
  linarith

end WeakSpaceTimeInterpolation

end MeasureTheory
