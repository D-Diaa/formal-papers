module

public import PaperLib.Geometry.FractionalPerimeter.Stationary
public import PaperLib.Geometry.MeasureTheory.ReducedBoundary.Basic

import PaperLib.Geometry.FractionalPerimeter.ExtensionTrace
import PaperLib.Geometry.FractionalPerimeter.HalfSpace
import PaperLib.Geometry.MeasureTheory.DeGiorgiStructure.GaussGreen
import PaperLib.Geometry.MeasureTheory.DeGiorgiStructure.OneDim
import PaperLib.Geometry.MeasureTheory.ReducedBoundary.Equivariance
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.BoundedVariation.BlowUp
import TauCeti.Analysis.BoundedVariation.Hyperplane
import TauCeti.Analysis.BoundedVariation.Real
import TauCeti.Analysis.BoundedVariation.Translation
import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Covering.DensityTheorem
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Caffarelli--Roquejoffre--Savin Extension Blow-Up Limit and Half-Space Lower Bound

This module proves the Caffarelli--Roquejoffre--Savin blow-up limit for the half-ball extension
energy `Φ_{E, x}(R)`, the unconditional half-space energy lower bound under local monotonicity,
and the half-space base-case and empty-set sharpness theorems under standard Lean axioms.

## Main declarations

* `PaperLib.Geometry.FractionalPerimeter.caffarelli_roquejoffre_savin_blowup_phi_limit`
* `PaperLib.Geometry.FractionalPerimeter.csPhi_halfSpace_le_of_monotoneOn`
* `PaperLib.Geometry.FractionalPerimeter.monotoneOn_and_tendsto_csPhi_halfSpace`
* `PaperLib.Geometry.FractionalPerimeter.not_tendsto_csPhi_empty_halfSpace_of_pos`

## References

* L. Caffarelli, J.-M. Roquejoffre, and O. Savin, *Nonlocal minimal surfaces*, Comm. Pure Appl.
  Math. 63 (2010), no. 9, 1111--1144, `doi:10.1002/cpa.20331`.
* L. Caffarelli and L. Silvestre, *An extension problem related to the fractional Laplacian*,
  Comm. Partial Differential Equations 32 (2007), no. 7--9, 1245--1260,
  `doi:10.1080/03605300600987306`.
* F. Maggi, *Sets of Finite Perimeter and Geometric Variational Problems*, Cambridge University
  Press, 2012, `doi:10.1017/cbo9781139108133`.
-/

noncomputable section

open Filter _root_.MeasureTheory Measure Metric Module Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

namespace PaperLib.Geometry.FractionalPerimeter

/-! ### Private one-dimensional `L¹_loc` blow-up theorem -/

section OneDimBlowUp

private theorem ae_const_of_perimeter_Ioo_lt_one {s : Set ℝ} {a b : ℝ}
    (hs : NullMeasurableSet s (volume.restrict (Ioo a b)))
    (hper : TauCeti.perimeter volume ⟨Ioo a b, isOpen_Ioo⟩ s < 1) :
    s =ᵐ[volume.restrict (Ioo a b)] (∅ : Set ℝ) ∨
      s =ᵐ[volume.restrict (Ioo a b)] (univ : Set ℝ) := by
  let t : Set ℝ := toMeasurable (volume.restrict (Ioo a b)) s
  have ht_meas : MeasurableSet t := measurableSet_toMeasurable _ _
  have hst : t =ᵐ[volume.restrict (Ioo a b)] s := hs.toMeasurable_ae_eq
  have hPt := TauCeti.perimeter_congr_ae (Ω := ⟨Ioo a b, isOpen_Ioo⟩) hst
  by_cases ht0 : volume (t ∩ Ioo a b) = 0
  · exact Or.inl (hst.symm.trans (by rwa [ae_eq_empty, Measure.restrict_apply ht_meas]))
  by_cases htc0 : volume (tᶜ ∩ Ioo a b) = 0
  · have hae : (tᶜ : Set ℝ) =ᵐ[volume.restrict (Ioo a b)] ∅ := by
      rwa [ae_eq_empty, Measure.restrict_apply ht_meas.compl]
    exact Or.inr (hst.symm.trans (by simpa using hae.compl))
  exfalso
  have hu_loc : LocallyIntegrableOn (t.indicator (1 : ℝ → ℝ)) (Ioo a b) volume :=
    ((locallyIntegrable_const 1).indicator ht_meas).locallyIntegrableOn _
  have hleb := IsUnifLocDoublingMeasure.ae_tendsto_average_closedBall_norm_sub volume
    (f := t.indicator (1 : ℝ → ℝ)) ((locallyIntegrable_const 1).indicator ht_meas)
  obtain ⟨y₁, ⟨hy₁t, hy₁I⟩, hy₁L⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae ht0 (ae_restrict_of_ae hleb)
  obtain ⟨y₂, ⟨hy₂tc, hy₂I⟩, hy₂L⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae htc0 (ae_restrict_of_ae hleb)
  let p0 := min y₁ y₂; let p1 := max y₁ y₂
  have hp_mono : Monotone ![p0, p1] := Fin.monotone_iff_le_succ.mpr fun i ↦ by
    fin_cases i; exact min_le_max
  have hIcc_I : Icc (![p0, p1] 0) (![p0, p1] (Fin.last 1)) ⊆ Ioo a b :=
    ordConnected_Ioo.out (min_rec' (· ∈ Ioo a b) hy₁I hy₂I) (max_rec' (· ∈ Ioo a b) hy₁I hy₂I)
  have hp_leb (i : Fin 2) : Tendsto (fun ρ ↦ ⨍ z in closedBall (![p0, p1] i) ρ,
      ‖t.indicator (1 : ℝ → ℝ) z - t.indicator 1 (![p0, p1] i)‖) (𝓝[>] 0) (𝓝 0) := by
    fin_cases i
    · rcases min_choice y₁ y₂ with h | h <;> simpa [p0, h]
    · rcases max_choice y₁ y₂ with h | h <;> simpa [p1, h]
  have hle := TauCeti.Real.ofReal_sum_abs_sub_le_totalVariationOn (Ω := ⟨Ioo a b, isOpen_Ioo⟩)
    hu_loc hp_mono hIcc_I hp_leb
  have hdiff : |t.indicator (1 : ℝ → ℝ) (![p0, p1] 1) - t.indicator 1 (![p0, p1] 0)| = 1 := by
    rcases le_total y₁ y₂ with h12 | h21
    · simp [p0, p1, min_eq_left h12, max_eq_right h12, hy₁t, show y₂ ∉ t from hy₂tc]
    · simp [p0, p1, min_eq_right h21, max_eq_left h21, hy₁t, show y₂ ∉ t from hy₂tc]
  rw [Fin.sum_univ_one, Fin.succ_zero_eq_one, Fin.castSucc_zero, hdiff, ENNReal.ofReal_one,
    ← TauCeti.perimeter_def, hPt] at hle
  exact not_le_of_gt hper hle

private theorem exists_radius_ae_eq_halfSpace_real {s : Set ℝ} {x : ℝ}
    (hx : x ∈ TauCeti.reducedBoundary volume (⊤ : Opens ℝ) s) :
    ∃ r₀ > (0 : ℝ), s =ᵐ[volume.restrict (ball x r₀)]
      {y : ℝ | ⟪y - x, TauCeti.outerNormal volume (⊤ : Opens ℝ) s x⟫_ℝ < 0} := by
  have hper := PaperLib.Geometry.MeasureTheory.HasLocallyFinitePerimeterOn.of_mem_reducedBoundary hx
  set lam := TauCeti.variationMeasure volume (⊤ : Opens ℝ) (s.indicator 1)
  have ht1 := TauCeti.tendsto_variationMeasure_closedBall_eq_one_of_finrank_eq_one
    (Module.finrank_self ℝ) hx
  have hsing : lam {⟨x, trivial⟩} = 1 := by
    let S : ℝ → Set (⊤ : Opens ℝ) := fun r ↦ ((↑) : (⊤ : Opens ℝ) → ℝ) ⁻¹' closedBall x r
    have hS_meas (r : ℝ) : MeasurableSet (S r) :=
      (isClosed_closedBall.preimage continuous_subtype_val).measurableSet
    have hS_comp : IsCompact (S 1) :=
      Topology.IsInducing.subtypeVal.isCompact_preimage' (isCompact_closedBall x 1) (by simp)
    have hinter : (⋂ r > (0 : ℝ), S r) = {⟨x, trivial⟩} := by
      ext y; simp only [mem_iInter₂, S, mem_preimage, mem_closedBall, mem_singleton_iff,
        Subtype.ext_iff]
      exact ⟨fun h ↦ dist_le_zero.mp (le_of_forall_gt_imp_ge_of_dense fun r hr ↦ h r hr),
        fun h _ hr ↦ by rw [h, dist_self]; exact hr.le⟩
    exact tendsto_nhds_unique (hinter ▸ tendsto_measure_biInter_gt
      (fun r _ ↦ (hS_meas r).nullMeasurableSet)
      (fun _ _ _ hle ↦ preimage_mono (closedBall_subset_closedBall hle))
      ⟨1, zero_lt_one, hS_comp.measure_lt_top.ne⟩) ht1
  obtain ⟨r₀, hcb_lt, hr₀_pos⟩ :=
    ((ht1.eventually (Iio_mem_nhds ENNReal.one_lt_two)).and self_mem_nhdsWithin).exists
  have hU_per (U : Opens ℝ) (hUsub : (U : Set ℝ) ⊆ closedBall x r₀) (hxU : x ∉ (U : Set ℝ)) :
      TauCeti.perimeter volume U s < 1 := by
    rw [TauCeti.perimeter_def, ← TauCeti.variationMeasure_preimage_coe hper.locallyIntegrableOn
      (fun K hK hKΩ ↦ hper.exists_opens_totalVariationOn_ne_top hK hKΩ) (U := U) le_top]
    have hdisj : Disjoint (((↑) : (⊤ : Opens ℝ) → ℝ) ⁻¹' (U : Set ℝ)) ({⟨x, trivial⟩} : Set _) :=
      Set.disjoint_singleton_right.mpr hxU
    have hunion : (((↑) : (⊤ : Opens ℝ) → ℝ) ⁻¹' (U : Set ℝ)) ∪ {⟨x, trivial⟩} ⊆
        ((↑) : (⊤ : Opens ℝ) → ℝ) ⁻¹' closedBall x r₀ := by
      rintro y (hy | hy)
      · exact hUsub hy
      · rw [mem_singleton_iff] at hy; subst hy; exact mem_closedBall_self hr₀_pos.le
    have hadd : lam (((↑) : (⊤ : Opens ℝ) → ℝ) ⁻¹' (U : Set ℝ)) + 1 < 2 := by
      rw [← hsing, ← measure_union hdisj (measurableSet_singleton _)]
      exact (measure_mono hunion).trans_lt hcb_lt
    by_contra! hge
    rw [← one_add_one_eq_two] at hadd
    exact not_lt_of_ge (add_le_add hge le_rfl) hadd
  have hs_nm : NullMeasurableSet s volume := by simpa using hper.nullMeasurableSet_restrict
  have hL := ae_const_of_perimeter_Ioo_lt_one (hs_nm.mono Measure.restrict_le_self)
    (hU_per ⟨Ioo (x - r₀) x, isOpen_Ioo⟩
      (fun y hy ↦ by rw [Real.closedBall_eq_Icc]; exact ⟨hy.1.le, by linarith [hy.2]⟩)
      (fun h ↦ lt_irrefl x h.2))
  have hR := ae_const_of_perimeter_Ioo_lt_one (hs_nm.mono Measure.restrict_le_self)
    (hU_per ⟨Ioo x (x + r₀), isOpen_Ioo⟩
      (fun y hy ↦ by rw [Real.closedBall_eq_Icc]; exact ⟨by linarith [hy.1], hy.2.le⟩)
      (fun h ↦ lt_irrefl x h.1))
  let h := r₀ / 4
  have hh : 0 < h := by positivity
  let φ : ℝ → ℝ := fun y ↦ Real.smoothTransition (h⁻¹ * (y - (x - 2 * h))) -
    Real.smoothTransition (h⁻¹ * (y - (x + h)))
  have hst_one {p y : ℝ} (hp : p + h ≤ y) : Real.smoothTransition (h⁻¹ * (y - p)) = 1 :=
    Real.smoothTransition.one_of_one_le
      ((inv_mul_cancel₀ hh.ne').symm.trans_le (by gcongr; linarith))
  have hst_zero {p y : ℝ} (hp : y ≤ p) : Real.smoothTransition (h⁻¹ * (y - p)) = 0 :=
    Real.smoothTransition.zero_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hh.le) (by linarith))
  have hφ_cd1 : ContDiff ℝ 1 φ :=
    (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).sub
      (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)))
  have hφ_tsupp : tsupport φ ⊆ closedBall x (3 * h) :=
    (closure_mono (Function.support_subset_iff'.mpr fun y hy ↦ by
      rw [Real.closedBall_eq_Icc] at hy
      rcases not_and_or.mp hy with hyl | hyr <;> dsimp only [φ]
      · rw [hst_zero (by linarith), hst_zero (by linarith), sub_zero]
      · rw [hst_one (by linarith), hst_one (by linarith), sub_self])).trans
      isClosed_closedBall.closure_eq.subset
  have hφ_tsupp_ball : tsupport φ ⊆ ball x r₀ :=
    hφ_tsupp.trans (closedBall_subset_ball (by dsimp [h]; linarith))
  have hφ_cs : HasCompactSupport φ :=
    (isCompact_closedBall x (3 * h)).of_isClosed_subset (isClosed_tsupport φ) hφ_tsupp
  have hφ_x : φ x = 1 := by
    dsimp only [φ]; rw [hst_one (by linarith), hst_zero (by linarith), sub_zero]
  have hφ_ends_L : φ (x - r₀) = 0 := by
    dsimp only [φ]; rw [hst_zero (by dsimp [h]; linarith), hst_zero (by dsimp [h]; linarith),
      sub_zero]
  have hφ_ends_R : φ (x + r₀) = 0 := by
    dsimp only [φ]; rw [hst_one (by dsimp [h]; linarith), hst_one (by dsimp [h]; linarith),
      sub_self]
  have hRB_inter : TauCeti.reducedBoundary volume (⊤ : Opens ℝ) s ∩ ball x r₀ = {x} := by
    ext y; simp only [mem_inter_iff, mem_singleton_iff]
    refine ⟨fun ⟨hyRB, hyB⟩ ↦ ?_, fun hy ↦ hy.symm ▸ ⟨hx, mem_ball_self hr₀_pos⟩⟩
    by_contra hyx
    rw [Real.ball_eq_Ioo, mem_Ioo] at hyB
    have hzero_per {a b : ℝ} (hyI : y ∈ Ioo a b)
        (hc : s =ᵐ[volume.restrict (Ioo a b)] (∅ : Set ℝ) ∨
          s =ᵐ[volume.restrict (Ioo a b)] (univ : Set ℝ)) : False := by
      obtain ⟨ρ, hρ, hρsub⟩ := Metric.isOpen_iff.mp isOpen_Ioo y hyI
      have hle := TauCeti.perimeter_mono (s := s) (μ := volume)
        (show (⟨ball y ρ, isOpen_ball⟩ : Opens ℝ) ≤ ⟨Ioo a b, isOpen_Ioo⟩ from hρsub)
      have h0 : TauCeti.perimeter volume ⟨Ioo a b, isOpen_Ioo⟩ s = 0 :=
        hc.elim (fun hc0 ↦ by rw [TauCeti.perimeter_congr_ae hc0, TauCeti.perimeter_empty])
          (fun hc1 ↦ by rw [TauCeti.perimeter_congr_ae hc1, TauCeti.perimeter_univ])
      exact TauCeti.perimeter_ball_ne_zero hyRB hρ (le_antisymm (h0 ▸ hle) bot_le)
    exact (lt_or_gt_of_ne hyx).elim (fun hlt ↦ hzero_per ⟨hyB.1, hlt⟩ hL)
      (fun hgt ↦ hzero_per ⟨hgt, hyB.2⟩ hR)
  have hGG := hper.integral_trace_fderiv_eq_integral_inner_outerNormal hφ_cd1 hφ_cs (subset_univ _)
  have hrhs : (∫ y in TauCeti.reducedBoundary volume (⊤ : Opens ℝ) s,
      ⟪φ y, TauCeti.outerNormal volume (⊤ : Opens ℝ) s y⟫_ℝ ∂μHE[Module.finrank ℝ ℝ - 1]) =
      TauCeti.outerNormal volume (⊤ : Opens ℝ) s x := by
    rw [show Module.finrank ℝ ℝ - 1 = 0 by rw [Module.finrank_self],
      Measure.euclideanHausdorffMeasure_zero]
    have hzero : ∀ y ∉ ball x r₀,
        ⟪φ y, TauCeti.outerNormal volume (⊤ : Opens ℝ) s y⟫_ℝ = 0 := fun y hy ↦ by
      simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hy (hφ_tsupp_ball hm)]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
      Measure.restrict_restrict measurableSet_ball, inter_comm, hRB_inter,
      Measure.restrict_singleton, Measure.hausdorffMeasure_zero_singleton, one_smul,
      integral_dirac, hφ_x]
    simp
  have htr (y : ℝ) : LinearMap.trace ℝ ℝ (fderiv ℝ φ y : ℝ →ₗ[ℝ] ℝ) = deriv φ y := by
    have hf : (fderiv ℝ φ y : ℝ →ₗ[ℝ] ℝ) = (deriv φ y) • LinearMap.id :=
      LinearMap.ext fun z ↦ by simp [fderiv_eq_smul_deriv, mul_comm]
    rw [hf, map_smul, LinearMap.trace_id, Module.finrank_self, Nat.cast_one, smul_eq_mul, mul_one]
  have hφ_int_L : ∫ y in Ioo (x - r₀) x, deriv φ y = 1 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_deriv_eq_sub
        (fun _ _ ↦ (hφ_cd1.differentiable one_ne_zero).differentiableAt)
        ((hφ_cd1.continuous_deriv le_rfl).intervalIntegrable _ _), hφ_x, hφ_ends_L, sub_zero]
  have hφ_int_R : ∫ y in Ioo x (x + r₀), deriv φ y = -1 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_deriv_eq_sub
        (fun _ _ ↦ (hφ_cd1.differentiable one_ne_zero).differentiableAt)
        ((hφ_cd1.continuous_deriv le_rfl).intervalIntegrable _ _), hφ_ends_R, hφ_x, zero_sub]
  have hball_ae : (ball x r₀ : Set ℝ) =ᵐ[volume] Ioo (x - r₀) x ∪ Ioo x (x + r₀) := by
    have h1_sub : (ball x r₀ : Set ℝ) \ (Ioo (x - r₀) x ∪ Ioo x (x + r₀)) ⊆ {x} := fun y hy ↦ by
      rw [Real.ball_eq_Ioo] at hy
      simp only [Set.mem_sdiff, mem_union, mem_Ioo, not_or, not_and, not_lt,
        mem_singleton_iff] at hy ⊢
      exact le_antisymm (by by_contra! hgt; exact not_lt_of_ge (hy.2.2 hgt) hy.1.2)
        (hy.2.1 hy.1.1)
    have h2_sub : (Ioo (x - r₀) x ∪ Ioo x (x + r₀)) \ ball x r₀ = ∅ := by
      ext y; rw [Real.ball_eq_Ioo]
      simp only [Set.mem_sdiff, mem_union, mem_Ioo, not_and, not_lt, mem_empty_iff_false, iff_false]
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) hnot
      · exact not_lt_of_ge (hnot h1) (h2.trans (by linarith))
      · exact not_lt_of_ge (hnot ((by linarith : x - r₀ < x).trans h1)) h2
    exact ae_eq_set.mpr ⟨measure_mono_null h1_sub (measure_singleton x), by simp [h2_sub]⟩
  have hν_eq : TauCeti.outerNormal volume (⊤ : Opens ℝ) s x =
      (∫ y in s ∩ Ioo (x - r₀) x, deriv φ y) + ∫ y in s ∩ Ioo x (x + r₀), deriv φ y := by
    rw [← hrhs, ← hGG]
    simp_rw [htr]
    have hzero : ∀ y ∉ ball x r₀, deriv φ y = 0 := fun y hy ↦ by
      simp [(notMem_tsupport_iff_eventuallyEq.mp fun hm ↦ hy (hφ_tsupp_ball hm)).deriv_eq]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
      Measure.restrict_restrict measurableSet_ball, inter_comm,
      Measure.restrict_congr_set (EventuallyEqSet.inter .rfl hball_ae), inter_union_distrib_left]
    have hint_all :=
      (hφ_cd1.continuous_deriv le_rfl).integrable_of_hasCompactSupport (μ := volume) hφ_cs.deriv
    exact setIntegral_union₀ (show Disjoint (s ∩ Ioo (x - r₀) x) (s ∩ Ioo x (x + r₀)) from
        Set.disjoint_left.mpr fun _ ⟨_, hy1⟩ ⟨_, hy2⟩ ↦ lt_asymm hy1.2 hy2.1).aedisjoint
      (hs_nm.inter measurableSet_Ioo.nullMeasurableSet) hint_all.integrableOn hint_all.integrableOn
  have hν_norm : |TauCeti.outerNormal volume (⊤ : Opens ℝ) s x| = 1 := by
    simpa [Real.norm_eq_abs] using TauCeti.norm_outerNormal hx
  have hint_const (I t : Set ℝ) (hI : MeasurableSet I) (ht : s =ᵐ[volume.restrict I] t) :
      (∫ y in s ∩ I, deriv φ y) = ∫ y in t ∩ I, deriv φ y := by
    refine Measure.restrict_congr_set ?_ ▸ rfl
    filter_upwards [(ae_restrict_iff' hI).mp ht] with y hy
    by_cases hyI : y ∈ I
    · simp [hyI, hy hyI]
    · simp [hyI]
  have hdisj_Ioo : Disjoint (Ioo (x - r₀) x) (Ioo x (x + r₀)) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm h1.2 h2.1
  refine ⟨r₀, hr₀_pos, ?_⟩
  rw [Measure.restrict_congr_set hball_ae, Measure.restrict_union hdisj_Ioo measurableSet_Ioo]
  refine ae_add_measure_iff.mpr ?_
  rcases hL with hL0 | hL1 <;> rcases hR with hR0 | hR1
  · rw [hint_const _ ∅ measurableSet_Ioo hL0, hint_const _ ∅ measurableSet_Ioo hR0] at hν_eq
    simp [hν_eq] at hν_norm
  · rw [hint_const _ ∅ measurableSet_Ioo hL0, empty_inter, Measure.restrict_empty,
      integral_zero_measure, zero_add, hint_const _ univ measurableSet_Ioo hR1, univ_inter,
      hφ_int_R] at hν_eq
    refine ⟨hL0.trans ?_, hR1.trans ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      simp only [mem_empty_iff_false, hν_eq, Real.inner_apply, false_iff, not_lt]
      linarith [hy.2]
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      simp only [mem_univ, hν_eq, Real.inner_apply, true_iff]; linarith [hy.1]
  · rw [hint_const _ univ measurableSet_Ioo hL1, univ_inter, hφ_int_L,
      hint_const _ ∅ measurableSet_Ioo hR0, empty_inter, Measure.restrict_empty,
      integral_zero_measure, add_zero] at hν_eq
    refine ⟨hL1.trans ?_, hR0.trans ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      simp only [mem_univ, hν_eq, Real.inner_apply, true_iff]; linarith [hy.2]
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      simp only [mem_empty_iff_false, hν_eq, Real.inner_apply, false_iff, not_lt]
      linarith [hy.1]
  · rw [hint_const _ univ measurableSet_Ioo hL1, univ_inter, hφ_int_L,
      hint_const _ univ measurableSet_Ioo hR1, univ_inter, hφ_int_R, add_neg_cancel] at hν_eq
    simp [hν_eq] at hν_norm

private theorem tendsto_measure_blowup_symmDiff_inter
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {E₀ : Set E} {x : E}
    (hx : x ∈ TauCeti.reducedBoundary volume (⊤ : Opens E) E₀) {K : Set E} (hK : IsCompact K) :
    Tendsto
      (fun r : ℝ ↦ volume (symmDiff ((fun y ↦ x + r • y) ⁻¹' E₀)
        {y : E | ⟪y, TauCeti.outerNormal volume (⊤ : Opens E) E₀ x⟫_ℝ < 0} ∩ K))
      (𝓝[>] 0) (𝓝 0) := by
  by_cases h2 : 2 ≤ Module.finrank ℝ E
  · exact TauCeti.tendsto_measure_preimage_add_smul_symmDiff_setOf_inner_lt_inter h2 hx hK
  · have hν1 : ‖TauCeti.outerNormal volume (⊤ : Opens E) E₀ x‖ = 1 := TauCeti.norm_outerNormal hx
    have hnt : Nontrivial E :=
      ⟨⟨TauCeti.outerNormal volume (⊤ : Opens E) E₀ x, 0, fun h ↦ by simp [h] at hν1⟩⟩
    have h1 : Module.finrank ℝ E = 1 := by have := Module.finrank_pos (R := ℝ) (M := E); omega
    let e : ℝ ≃ₗᵢ[ℝ] E :=
      ((stdOrthonormalBasis ℝ ℝ).reindex (finCongr (by rw [Module.finrank_self, h1]))).repr.trans
        (stdOrthonormalBasis ℝ E).repr.symm
    have htop : Opens.comap (e : C(ℝ, E)) (⊤ : Opens E) = ⊤ := by ext; simp
    have hxR : e.symm x ∈ TauCeti.reducedBoundary volume (⊤ : Opens ℝ) (e ⁻¹' E₀) := by
      simpa [htop] using (TauCeti.mem_reducedBoundary_preimage_lie e e.measurePreserving
        (Ω := (⊤ : Opens E)) (s := E₀) (x := e.symm x)).mpr (by simpa using hx)
    have hνR : TauCeti.outerNormal volume (⊤ : Opens ℝ) (e ⁻¹' E₀) (e.symm x) =
        e.symm (TauCeti.outerNormal volume (⊤ : Opens E) E₀ x) := by
      simpa [htop] using TauCeti.outerNormal_preimage_lie e e.measurePreserving
        (Ω := (⊤ : Opens E)) (s := E₀) (x := e.symm x) (by simpa using hx)
    obtain ⟨r₀, hr₀_pos, haeR⟩ := exists_radius_ae_eq_halfSpace_real hxR
    obtain ⟨M, hM⟩ := hK.isBounded.subset_closedBall (0 : E)
    set M₁ : ℝ := max M 1
    have hM₁_pos : 0 < M₁ := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
    have hKsub : K ⊆ closedBall (0 : E) M₁ :=
      hM.trans (closedBall_subset_closedBall (le_max_left M 1))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (div_pos hr₀_pos hM₁_pos)] with r ⟨hr0, hrmax⟩
    symm
    have hsub : symmDiff ((fun y ↦ x + r • y) ⁻¹' E₀)
        {y : E | ⟪y, TauCeti.outerNormal volume (⊤ : Opens E) E₀ x⟫_ℝ < 0} ∩ K ⊆
        (fun y ↦ x + r • y) ⁻¹'
          (symmDiff E₀ {z : E | ⟪z - x, TauCeti.outerNormal volume (⊤ : Opens E) E₀ x⟫_ℝ < 0} ∩
            ball x r₀) := fun y ⟨hsd, hyK⟩ ↦ by
      have hynorm : ‖y‖ ≤ M₁ := mem_closedBall_zero_iff.mp (hKsub hyK)
      have hball : x + r • y ∈ ball x r₀ := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr0.le]
        exact (mul_le_mul_of_nonneg_left hynorm hr0.le).trans_lt ((lt_div_iff₀ hM₁_pos).mp hrmax)
      have hiff : ⟪r • y, TauCeti.outerNormal volume (⊤ : Opens E) E₀ x⟫_ℝ < 0 ↔
          ⟪y, TauCeti.outerNormal volume (⊤ : Opens E) E₀ x⟫_ℝ < 0 := by
        rw [inner_smul_left, RCLike.conj_to_real]
        exact mul_neg_iff.trans ⟨fun h ↦ h.elim And.right (fun ⟨h', _⟩ ↦ by linarith),
          fun h ↦ Or.inl ⟨hr0, h⟩⟩
      exact ⟨by simpa [symmDiff, mem_preimage, hiff] using hsd, hball⟩
    have hzeroE : volume
        (symmDiff E₀ {z : E | ⟪z - x, TauCeti.outerNormal volume (⊤ : Opens E) E₀ x⟫_ℝ < 0} ∩
          ball x r₀) = 0 := by
      have hpre_eq : e ⁻¹' (symmDiff E₀
          {z : E | ⟪z - x, TauCeti.outerNormal volume (⊤ : Opens E) E₀ x⟫_ℝ < 0} ∩ ball x r₀) =
          symmDiff (e ⁻¹' E₀)
            {t : ℝ | ⟪t - e.symm x, TauCeti.outerNormal volume (⊤ : Opens ℝ) (e ⁻¹' E₀)
              (e.symm x)⟫_ℝ < 0} ∩ ball (e.symm x) r₀ := by
        ext t
        have hinner : ⟪e t - x, TauCeti.outerNormal volume (⊤ : Opens E) E₀ x⟫_ℝ =
            ⟪t - e.symm x, TauCeti.outerNormal volume (⊤ : Opens ℝ) (e ⁻¹' E₀) (e.symm x)⟫_ℝ := by
          rw [hνR, ← e.inner_map_map, map_sub, LinearIsometryEquiv.apply_symm_apply,
            LinearIsometryEquiv.apply_symm_apply]
        simp [symmDiff, mem_ball, hinner]
      rw [← e.measurePreserving.measure_preimage_emb
        e.toHomeomorph.toMeasurableEquiv.measurableEmbedding, hpre_eq, symmDiff_def,
        union_inter_distrib_right]
      have hiff_ae := MeasureTheory.ae_eq_set.mp haeR
      exact measure_union_null
        (by simpa [Measure.restrict_apply' measurableSet_ball, inter_comm] using hiff_ae.1)
        (by simpa [Measure.restrict_apply' measurableSet_ball, inter_comm] using hiff_ae.2)
    exact measure_mono_null hsub (((measurePreserving_add_left volume x).quasiMeasurePreserving.comp
      ((volume : Measure E).quasiMeasurePreserving_smul hr0.ne')).preimage_null hzeroE)

end OneDimBlowUp

/-! ### Private signed-indicator inequalities, radial integrals, and three-region Gagliardo bound -/

section SignedIndicatorBounds

private theorem sq_sub_signedIndicator_sub_le {α : Type*} (A B : Set α) (x y : α) :
    |(signedIndicator A x - signedIndicator B x) -
        (signedIndicator A y - signedIndicator B y)| ^ 2 ≤
      8 * (|A.indicator (1 : α → ℝ) x - A.indicator 1 y| +
        |B.indicator (1 : α → ℝ) x - B.indicator 1 y|) := by
  by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;>
    by_cases hyA : y ∈ A <;> by_cases hyB : y ∈ B <;>
    simp [hxA, hxB, hyA, hyB] <;> norm_num

private theorem sq_sub_signedIndicator_sub_le_symmDiff {α : Type*} (A B : Set α) (x y : α) :
    |(signedIndicator A x - signedIndicator B x) -
        (signedIndicator A y - signedIndicator B y)| ^ 2 ≤
      8 * ((symmDiff A B).indicator (1 : α → ℝ) x + (symmDiff A B).indicator 1 y) := by
  by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;>
    by_cases hyA : y ∈ A <;> by_cases hyB : y ∈ B <;>
    simp [symmDiff, hxA, hxB, hyA, hyB] <;> norm_num

private theorem sq_sub_signedIndicator_sub_le_sixteen {α : Type*} (A B : Set α) (x y : α) :
    |(signedIndicator A x - signedIndicator B x) -
        (signedIndicator A y - signedIndicator B y)| ^ 2 ≤ 16 := by
  by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;>
    by_cases hyA : y ∈ A <;> by_cases hyB : y ∈ B <;>
    simp [hxA, hxB, hyA, hyB] <;> norm_num

end SignedIndicatorBounds

section BlowUpEnergy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem setLIntegral_compl_ball_norm_rpow_le (hn : 1 ≤ Module.finrank ℝ E)
    {s : ℝ} (hs0 : 0 < s) {M : ℝ} (hM : 0 < M) :
    (∫⁻ w in (ball (0 : E) M)ᶜ, (ENNReal.ofReal ‖w‖)⁻¹ ^ ((Module.finrank ℝ E : ℝ) + s)) ≤
      ENNReal.ofReal (Module.finrank ℝ E * volume.real (ball (0 : E) 1) / s * M ^ (-s)) := by
  have hnt : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  have hcompl_eq : ((ball (0 : E) M)ᶜ : Set E) =ᵐ[volume] (closedBall (0 : E) M)ᶜ := by
    have hdiff : ((ball (0 : E) M)ᶜ \ (closedBall (0 : E) M)ᶜ) ⊆ sphere (0 : E) M := fun w hw ↦ by
      simp only [Set.mem_sdiff, mem_compl_iff, mem_ball_zero_iff, mem_closedBall_zero_iff, not_lt,
        not_le] at hw
      exact mem_sphere_zero_iff_norm.mpr (le_antisymm hw.2 hw.1)
    have hsub2 := compl_subset_compl.mpr (ball_subset_closedBall (x := (0 : E)) (ε := M))
    exact (ae_eq_set.mpr ⟨measure_mono_null (fun _ ⟨h1, h2⟩ ↦ (h2 (hsub2 h1)).elim) measure_empty,
      measure_mono_null hdiff (Measure.addHaar_sphere volume 0 M)⟩).symm
  have hpt : ∀ w ∈ (closedBall (0 : E) M)ᶜ,
      (ENNReal.ofReal ‖w‖)⁻¹ ^ (n + s) = ENNReal.ofReal (‖w‖ ^ (-(n + s))) := fun w hw ↦ by
    have hw_pos : 0 < ‖w‖ := hM.trans (by simpa [mem_closedBall_zero_iff] using hw)
    rw [← ENNReal.ofReal_inv_of_pos hw_pos, ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hw_pos),
      Real.inv_rpow hw_pos.le, Real.rpow_neg hw_pos.le]
  rw [Measure.restrict_congr_set hcompl_eq, setLIntegral_congr_fun measurableSet_closedBall.compl
    hpt, ← lintegral_indicator measurableSet_closedBall.compl,
    TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi (μ := (volume : Measure E))
      ((continuous_norm.measurable.pow_const _).ennreal_ofReal.indicator
        measurableSet_closedBall.compl)]
  have hray (u : sphere (0 : E) 1) :
      (∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal (ρ ^ (Module.finrank ℝ E - 1)) *
        ((closedBall (0 : E) M)ᶜ.indicator (fun w : E ↦ ENNReal.ofReal (‖w‖ ^ (-(n + s))))
          (ρ • (u : E)))) = ENNReal.ofReal (M ^ (-s) / s) := by
    have hu : ‖(u : E)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
    have hsplit : (∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal (ρ ^ (Module.finrank ℝ E - 1)) *
        ((closedBall (0 : E) M)ᶜ.indicator (fun w : E ↦ ENNReal.ofReal (‖w‖ ^ (-(n + s))))
          (ρ • (u : E)))) = ∫⁻ ρ in Ioi M, ENNReal.ofReal (ρ ^ (-s - 1)) := by
      rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun ρ ↦ ?_
      by_cases hρM : M < ρ
      · have hρ0 : 0 < ρ := hM.trans hρM
        have hnorm : ‖ρ • (u : E)‖ = ρ := by
          rw [norm_smul, hu, mul_one, Real.norm_of_nonneg hρ0.le]
        rw [indicator_of_mem (show ρ ∈ Ioi (0 : ℝ) from hρ0),
          indicator_of_mem (show ρ ∈ Ioi M from hρM),
          indicator_of_mem (by simpa [mem_closedBall_zero_iff, hnorm] using hρM), hnorm,
          ← ENNReal.ofReal_mul (pow_nonneg hρ0.le _)]
        congr 1; rw [← Real.rpow_natCast ρ (Module.finrank ℝ E - 1), ← Real.rpow_add hρ0]
        congr 1; rw [Nat.cast_sub hn, Nat.cast_one]; dsimp [n]; ring
      · rw [indicator_of_notMem (show ρ ∉ Ioi M from hρM)]
        by_cases hρ0 : 0 < ρ
        · have hnorm : ‖ρ • (u : E)‖ = ρ := by
            rw [norm_smul, hu, mul_one, Real.norm_of_nonneg hρ0.le]
          rw [indicator_of_mem (show ρ ∈ Ioi (0 : ℝ) from hρ0),
            indicator_of_notMem (by simpa [mem_closedBall_zero_iff, hnorm] using hρM), mul_zero]
        · rw [indicator_of_notMem (show ρ ∉ Ioi (0 : ℝ) from hρ0)]
    rw [hsplit, ← ofReal_integral_eq_lintegral_ofReal
      (integrableOn_Ioi_rpow_of_lt (by linarith : -s - 1 < -1) hM)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun ρ hρ ↦
        Real.rpow_nonneg (hM.trans hρ).le _)),
      integral_Ioi_rpow_of_lt (by linarith : -s - 1 < -1) hM]
    congr 1; rw [show -s - 1 + 1 = -s by ring, neg_div_neg_eq]
  simp_rw [hray, lintegral_const]
  rw [Measure.toSphere_apply_univ, Measure.real_def,
    show (Module.finrank ℝ E : ℝ≥0∞) * volume (ball (0 : E) 1) =
      ENNReal.ofReal (Module.finrank ℝ E * (volume (ball (0 : E) 1)).toReal) by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
        ENNReal.ofReal_toReal measure_ball_lt_top.ne],
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

private theorem setLIntegral_ball_norm_rpow_one_sub_le
    {s : ℝ} (hs1 : s < 1) {δ : ℝ} (hδ : 0 < δ) :
    (∫⁻ w in ball (0 : E) δ, ‖w‖ₑ * (ENNReal.ofReal ‖w‖)⁻¹ ^ ((Module.finrank ℝ E : ℝ) + s)) ≤
      ENNReal.ofReal (Module.finrank ℝ E * volume.real (ball (0 : E) 1) *
        (δ ^ (1 - s) / (1 - s))) := by
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  have hpt : ∀ w ∈ ball (0 : E) δ,
      ‖w‖ₑ * (ENNReal.ofReal ‖w‖)⁻¹ ^ (n + s) ≤ ENNReal.ofReal (‖w‖ ^ (1 - n - s)) := fun w _ ↦ by
    by_cases hw : w = 0
    · subst hw; simp
    · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
      rw [← ofReal_norm, ← ENNReal.ofReal_inv_of_pos hw_pos,
        ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hw_pos), Real.inv_rpow hw_pos.le,
        ← Real.rpow_neg hw_pos.le, ← ENNReal.ofReal_mul hw_pos.le]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      conv_lhs => arg 1; rw [← Real.rpow_one ‖w‖]
      rw [← Real.rpow_add hw_pos]; congr 1; ring
  have hs_gt : -n < 1 - n - s := by linarith
  refine (setLIntegral_mono' measurableSet_ball hpt).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal (TauCeti.integrableOn_norm_rpow_ball hs_gt)
    ((ae_restrict_iff' measurableSet_ball).mpr (Filter.Eventually.of_forall fun w _ ↦
      Real.rpow_nonneg (norm_nonneg w) _)), TauCeti.integral_norm_rpow_ball hs_gt hδ.le]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  dsimp [n]; rw [show (Module.finrank ℝ E : ℝ) + (1 - (Module.finrank ℝ E : ℝ) - s) = 1 - s by ring]

private theorem tendsto_csExtensionEnergyBall_blowup_sub_halfSpace
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {E₀ : Set E}
    (x : E) (hx : x ∈ TauCeti.reducedBoundary volume (⊤ : Opens E) E₀) :
    Tendsto (fun r : ℝ ↦ csExtensionEnergyBall s
      (signedIndicator ((fun y ↦ x + r • y) ⁻¹' E₀) -
        signedIndicator {y : E | ⟪y, TauCeti.outerNormal volume (⊤ : Opens E) E₀ x⟫_ℝ < 0}) 0 1)
      (𝓝[>] 0) (𝓝 0) := by
  set H : Set E := {y : E | ⟪y, TauCeti.outerNormal volume (⊤ : Opens E) E₀ x⟫_ℝ < 0}
  have hν1 : ‖TauCeti.outerNormal volume (⊤ : Opens E) E₀ x‖ = 1 := TauCeti.norm_outerNormal hx
  have hnt : Nontrivial E :=
    ⟨⟨TauCeti.outerNormal volume (⊤ : Opens E) E₀ x, 0, fun h ↦ by simp [h] at hν1⟩⟩
  have hn : 1 ≤ Module.finrank ℝ E := Module.finrank_pos (R := ℝ) (M := E)
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  have hH_meas : MeasurableSet H :=
    (isOpen_lt (continuous_id.inner continuous_const) continuous_const).measurableSet
  have hE₀_nm : NullMeasurableSet E₀ volume := by
    simpa using TauCeti.nullMeasurableSet_restrict_of_mem_reducedBoundary hx
  obtain ⟨C, hC_pos, hC_trace⟩ := csExtensionEnergyBall_le_setLIntegral_gagliardo (E := E) hn
  have hH_per_fin : TauCeti.perimeter volume ⟨ball (0 : E) 2, isOpen_ball⟩ H < ⊤ := by
    rw [show H = {y : E | ⟪y, TauCeti.outerNormal volume (⊤ : Opens E) E₀ x⟫_ℝ <
      ⟪(0 : E), TauCeti.outerNormal volume (⊤ : Opens E) E₀ x⟫_ℝ} by simp [H],
      TauCeti.perimeter_ball_setOf_inner_lt hν1 (0 : E) two_pos]
    exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) measure_ball_lt_top
  have hP_ev := TauCeti.eventually_perimeter_ball_zero_preimage_add_smul_le hx
    (t := (2 : ℝ≥0)) (by norm_num) (R := 2) two_pos
  set P₀ : ℝ≥0∞ := (2 : ℝ≥0) * ENNReal.ofReal
      (Module.finrank ℝ E * (2 : ℝ) ^ (Module.finrank ℝ E - 1) * volume.real (ball (0 : E) 1)) +
    TauCeti.perimeter volume ⟨ball (0 : E) 2, isOpen_ball⟩ H
  have hP₀_lt : P₀ < ⊤ := ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top, hH_per_fin⟩
  set K_tail : ℝ := 16 * volume.real (ball (0 : E) 1) *
    (Module.finrank ℝ E * volume.real (ball (0 : E) 1) / s)
  set K_loc : ℝ := 8 * P₀.toReal * (Module.finrank ℝ E * volume.real (ball (0 : E) 1) / (1 - s))
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨ε₀, hε₀_pos, hε₀_le⟩ : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ENNReal.ofReal (C * ε₀) ≤ ε := by
    rcases eq_or_ne ε ⊤ with rfl | hε_top
    · exact ⟨1, zero_lt_one, le_top⟩
    · refine ⟨ε.toReal / (2 * C), by positivity [ENNReal.toReal_pos hε.ne' hε_top], ?_⟩
      rw [show C * (ε.toReal / (2 * C)) = ε.toReal / 2 by field_simp [hC_pos.ne']]
      exact (ENNReal.ofReal_le_ofReal (by linarith [ENNReal.toReal_nonneg (a := ε)])).trans_eq
        (ENNReal.ofReal_toReal hε_top)
  obtain ⟨M, hM_bound, hM2⟩ : ∃ M : ℝ, K_tail * M ^ (-s) ≤ ε₀ / 3 ∧ 2 ≤ M := by
    have ht := (tendsto_rpow_neg_atTop hs0).const_mul K_tail
    rw [mul_zero] at ht
    exact ((ht.eventually (Iic_mem_nhds (by positivity : 0 < ε₀ / 3))).and
      (Ici_mem_atTop (2 : ℝ))).exists
  have hM_pos : 0 < M := by linarith
  obtain ⟨δ, hδ_bound, hδ_pos, hδ1⟩ : ∃ δ : ℝ, K_loc * δ ^ (1 - s) ≤ ε₀ / 3 ∧ 0 < δ ∧ δ ≤ 1 := by
    have ht : Tendsto (fun δ : ℝ ↦ K_loc * δ ^ (1 - s)) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun δ : ℝ ↦ δ ^ (1 - s)) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ (1 - s))) :=
        (Real.continuousAt_rpow_const (0 : ℝ) (1 - s)
          (Or.inr (by linarith))).tendsto.mono_left nhdsWithin_le_nhds
      rw [Real.zero_rpow (by linarith : 1 - s ≠ 0)] at h0
      simpa using h0.const_mul K_loc
    exact ((ht.eventually (Iic_mem_nhds (by positivity : 0 < ε₀ / 3))).and
      (Ioc_mem_nhdsGT zero_lt_one)).exists
  set C_mid : ℝ≥0∞ := ENNReal.ofReal 16 * volume (ball (0 : E) M) * ENNReal.ofReal (δ ^ (-(n + s)))
  have hC_mid_fin : C_mid ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne) ENNReal.ofReal_ne_top
  have hmid_ev : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      C_mid * volume (symmDiff ((fun y ↦ x + r • y) ⁻¹' E₀) H ∩ closedBall (0 : E) (M + 1)) ≤
        ENNReal.ofReal (ε₀ / 3) := by
    have ht : Tendsto (fun r : ℝ ↦ C_mid * volume (symmDiff ((fun y ↦ x + r • y) ⁻¹' E₀) H ∩
        closedBall (0 : E) (M + 1))) (𝓝[>] 0) (𝓝 0) := by
      simpa [mul_zero] using ENNReal.Tendsto.const_mul
        (tendsto_measure_blowup_symmDiff_inter hx (isCompact_closedBall (0 : E) (M + 1)))
        (Or.inr hC_mid_fin)
    exact ht.eventually (Iic_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity)))
  filter_upwards [self_mem_nhdsWithin, hP_ev, hmid_ev] with r hr0 hPr hmid_r
  set E_r : Set E := (fun y ↦ x + r • y) ⁻¹' E₀
  have hEr_nm : NullMeasurableSet E_r volume :=
    hE₀_nm.preimage ((measurePreserving_add_left volume x).quasiMeasurePreserving.comp
      ((volume : Measure E).quasiMeasurePreserving_smul hr0.ne'))
  set h_r : E → ℝ := signedIndicator E_r - signedIndicator H
  have hh_ls : TauCeti.RealFracSobolev.MemWeightedLs (s / 2) h_r :=
    (memWeightedLs_signedIndicator hs0 hEr_nm).sub
      (memWeightedLs_signedIndicator hs0 hH_meas.nullMeasurableSet)
  have htrace := hC_trace hs0 hs1 hh_ls (0 : E) zero_lt_one
  rw [Real.one_rpow, mul_one] at htrace
  have hgag : (∫⁻ z in ball (0 : E) 1, ∫⁻ y : E,
      ENNReal.ofReal (|h_r y - h_r z| ^ 2) * (ENNReal.ofReal ‖z - y‖)⁻¹ ^ (n + s)) ≤
      ENNReal.ofReal ε₀ := by
    obtain ⟨A_r, hArm, hArae⟩ := hEr_nm
    set g_r : E → ℝ := signedIndicator A_r - signedIndicator H
    have hgr_ae : h_r =ᵐ[volume] g_r := (signedIndicator_ae_eq hArae).sub .rfl
    have hgr_meas : Measurable g_r :=
      (((measurable_const.indicator hArm.compl).sub (measurable_const.indicator hArm)).sub
        ((measurable_const.indicator hH_meas.compl).sub (measurable_const.indicator hH_meas)))
    have hrhs_congr : (∫⁻ z in ball (0 : E) 1, ∫⁻ y : E,
          ENNReal.ofReal (|h_r y - h_r z| ^ 2) * (ENNReal.ofReal ‖z - y‖)⁻¹ ^ (n + s)) =
        ∫⁻ z in ball (0 : E) 1, ∫⁻ w : E,
          ENNReal.ofReal (|g_r (z + w) - g_r z| ^ 2) * (ENNReal.ofReal ‖w‖)⁻¹ ^ (n + s) := by
      calc (∫⁻ z in ball (0 : E) 1, ∫⁻ y : E,
            ENNReal.ofReal (|h_r y - h_r z| ^ 2) * (ENNReal.ofReal ‖z - y‖)⁻¹ ^ (n + s))
          = ∫⁻ z in ball (0 : E) 1, ∫⁻ y : E,
              ENNReal.ofReal (|g_r y - g_r z| ^ 2) * (ENNReal.ofReal ‖z - y‖)⁻¹ ^ (n + s) :=
            lintegral_congr_ae (ae_restrict_of_ae (hgr_ae.mono fun z hz ↦
              lintegral_congr_ae (hgr_ae.mono fun y hy ↦ by dsimp only; rw [hz, hy])))
        _ = ∫⁻ z in ball (0 : E) 1, ∫⁻ w : E,
              ENNReal.ofReal (|g_r (z + w) - g_r z| ^ 2) * (ENNReal.ofReal ‖w‖)⁻¹ ^ (n + s) := by
            refine lintegral_congr fun z ↦ ?_
            rw [← lintegral_add_left_eq_self (fun y : E ↦
              ENNReal.ofReal (|g_r y - g_r z| ^ 2) * (ENNReal.ofReal ‖z - y‖)⁻¹ ^ (n + s)) z]
            exact lintegral_congr fun w ↦ by rw [show z - (z + w) = -w by abel, norm_neg]
    rw [hrhs_congr]
    set Φ : E → E → ℝ≥0∞ := fun z w ↦
      ENNReal.ofReal (|g_r (z + w) - g_r z| ^ 2) * (ENNReal.ofReal ‖w‖)⁻¹ ^ (n + s)
    have hΦ_meas : Measurable (Function.uncurry Φ) :=
      (ENNReal.measurable_ofReal.comp ((continuous_abs.measurable.comp
        ((hgr_meas.comp (measurable_fst.add measurable_snd)).sub
          (hgr_meas.comp measurable_fst))).pow_const 2)).mul
        ((ENNReal.measurable_ofReal.comp measurable_snd.norm).inv.pow_const _)
    rw [lintegral_lintegral_swap hΦ_meas.aemeasurable]
    have hsplit_w : (∫⁻ w : E, ∫⁻ z in ball (0 : E) 1, Φ z w) =
        (∫⁻ w in ball (0 : E) δ, ∫⁻ z in ball (0 : E) 1, Φ z w) +
          (∫⁻ w in ball (0 : E) M \ ball (0 : E) δ, ∫⁻ z in ball (0 : E) 1, Φ z w) +
          (∫⁻ w in (ball (0 : E) M)ᶜ, ∫⁻ z in ball (0 : E) 1, Φ z w) := by
      rw [← lintegral_add_compl _ measurableSet_ball (s := ball (0 : E) M)]
      congr 1
      conv_lhs => rw [← Set.union_sdiff_cancel (ball_subset_ball (hδ1.trans (by linarith)) :
        ball (0 : E) δ ⊆ ball (0 : E) M)]
      exact lintegral_union (measurableSet_ball.diff measurableSet_ball) disjoint_sdiff_self_right
    rw [hsplit_w]
    have hreg1 : (∫⁻ w in ball (0 : E) δ, ∫⁻ z in ball (0 : E) 1, Φ z w) ≤
        ENNReal.ofReal (ε₀ / 3) := by
      let B1 : Opens E := ⟨ball (0 : E) 1, isOpen_ball⟩
      let B2 : Opens E := ⟨ball (0 : E) 2, isOpen_ball⟩
      have hA_loc : LocallyIntegrableOn (A_r.indicator (1 : E → ℝ)) B2 volume :=
        ((locallyIntegrable_const 1).indicator hArm).locallyIntegrableOn _
      have hH_loc : LocallyIntegrableOn (H.indicator (1 : E → ℝ)) B2 volume :=
        ((locallyIntegrable_const 1).indicator hH_meas).locallyIntegrableOn _
      have hw_pt : ∀ w ∈ ball (0 : E) δ, (∫⁻ z in ball (0 : E) 1, Φ z w) ≤
          ENNReal.ofReal 8 * P₀ * (‖w‖ₑ * (ENNReal.ofReal ‖w‖)⁻¹ ^ (n + s)) := fun w hw ↦ by
        have hmaps : ∀ t ∈ Icc (0 : ℝ) 1, MapsTo (· + t • w) B1 B2 := fun t ht z hz ↦ by
          change z ∈ ball (0 : E) 1 at hz; change z + t • w ∈ ball (0 : E) 2
          rw [mem_ball_zero_iff] at hw hz ⊢
          have hle := norm_add_le z (t • w)
          rw [norm_smul, Real.norm_of_nonneg ht.1] at hle
          linarith [mul_le_mul ht.2 hw.le (norm_nonneg w) zero_le_one]
        have htrA := TauCeti.setLIntegral_enorm_comp_add_sub_le_mul_totalVariationOn hA_loc hmaps
        have htrH := TauCeti.setLIntegral_enorm_comp_add_sub_le_mul_totalVariationOn hH_loc hmaps
        have hAr_per : TauCeti.totalVariationOn volume B2 (A_r.indicator 1) =
            TauCeti.perimeter volume B2 E_r := by
          rw [← TauCeti.perimeter_def]
          exact TauCeti.perimeter_congr_ae (ae_restrict_of_ae hArae.symm)
        have hpt_z (z : E) : Φ z w ≤ ENNReal.ofReal 8 * (ENNReal.ofReal ‖w‖)⁻¹ ^ (n + s) *
            (‖A_r.indicator (1 : E → ℝ) (z + w) - A_r.indicator 1 z‖ₑ +
              ‖H.indicator (1 : E → ℝ) (z + w) - H.indicator 1 z‖ₑ) := by
          dsimp only [Φ, g_r]
          refine (mul_le_mul_left (ENNReal.ofReal_le_ofReal
            (sq_sub_signedIndicator_sub_le A_r H (z + w) z)) _).trans_eq ?_
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _),
            ← Real.norm_eq_abs, ← Real.norm_eq_abs, ofReal_norm, ofReal_norm]; ring
        have hma : Measurable fun z : E ↦
            ‖A_r.indicator (1 : E → ℝ) (z + w) - A_r.indicator 1 z‖ₑ :=
          (((measurable_const.indicator hArm).comp (measurable_id.add_const w)).sub
            (measurable_const.indicator hArm)).eNorm
        have hmh : Measurable fun z : E ↦
            ‖H.indicator (1 : E → ℝ) (z + w) - H.indicator 1 z‖ₑ :=
          (((measurable_const.indicator hH_meas).comp (measurable_id.add_const w)).sub
            (measurable_const.indicator hH_meas)).eNorm
        have hm_sum : Measurable fun z : E ↦
            ‖A_r.indicator (1 : E → ℝ) (z + w) - A_r.indicator 1 z‖ₑ +
              ‖H.indicator (1 : E → ℝ) (z + w) - H.indicator 1 z‖ₑ := hma.add hmh
        calc (∫⁻ z in ball (0 : E) 1, Φ z w)
            ≤ ENNReal.ofReal 8 * (ENNReal.ofReal ‖w‖)⁻¹ ^ (n + s) *
                ((∫⁻ z in ball (0 : E) 1,
                    ‖A_r.indicator (1 : E → ℝ) (z + w) - A_r.indicator 1 z‖ₑ) +
                  ∫⁻ z in ball (0 : E) 1,
                    ‖H.indicator (1 : E → ℝ) (z + w) - H.indicator 1 z‖ₑ) := by
                refine (lintegral_mono hpt_z).trans_eq ?_
                rw [lintegral_const_mul _ hm_sum, lintegral_add_left hma]
          _ ≤ (ENNReal.ofReal 8 * (‖w‖ₑ * (ENNReal.ofReal ‖w‖)⁻¹ ^ (n + s))) *
                (TauCeti.perimeter volume B2 E_r + TauCeti.perimeter volume B2 H) := by
                refine (mul_le_mul_right (add_le_add htrA htrH) _).trans_eq ?_
                rw [← mul_add, hAr_per, ← TauCeti.perimeter_def]; ring
          _ ≤ ENNReal.ofReal 8 * P₀ * (‖w‖ₑ * (ENNReal.ofReal ‖w‖)⁻¹ ^ (n + s)) :=
                (mul_le_mul_right (add_le_add hPr le_rfl) _).trans_eq (by ring)
      calc (∫⁻ w in ball (0 : E) δ, ∫⁻ z in ball (0 : E) 1, Φ z w)
          ≤ ENNReal.ofReal 8 * P₀ *
              ∫⁻ w in ball (0 : E) δ, ‖w‖ₑ * (ENNReal.ofReal ‖w‖)⁻¹ ^ (n + s) :=
            (setLIntegral_mono' measurableSet_ball hw_pt).trans_eq
              (lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hP₀_lt.ne))
        _ ≤ ENNReal.ofReal 8 * P₀ * ENNReal.ofReal
              (Module.finrank ℝ E * volume.real (ball (0 : E) 1) * (δ ^ (1 - s) / (1 - s))) :=
            mul_le_mul_right (setLIntegral_ball_norm_rpow_one_sub_le hs1 hδ_pos) _
        _ = ENNReal.ofReal (K_loc * δ ^ (1 - s)) := by
            rw [← ENNReal.ofReal_toReal hP₀_lt.ne, ← ENNReal.ofReal_mul (by norm_num),
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1; dsimp [K_loc]; ring
        _ ≤ ENNReal.ofReal (ε₀ / 3) := ENNReal.ofReal_le_ofReal hδ_bound
    have hreg2 : (∫⁻ w in ball (0 : E) M \ ball (0 : E) δ, ∫⁻ z in ball (0 : E) 1, Φ z w) ≤
        ENNReal.ofReal (ε₀ / 3) := by
      have hw_pt : ∀ w ∈ ball (0 : E) M \ ball (0 : E) δ, (∫⁻ z in ball (0 : E) 1, Φ z w) ≤
          ENNReal.ofReal 16 * ENNReal.ofReal (δ ^ (-(n + s))) *
            volume (symmDiff A_r H ∩ closedBall (0 : E) (M + 1)) := fun w ⟨hwM, hwδ⟩ ↦ by
        have hw_ge : δ ≤ ‖w‖ := by simpa [mem_ball_zero_iff] using hwδ
        have hw_lt : ‖w‖ < M := by simpa [mem_ball_zero_iff] using hwM
        have hw_pos : 0 < ‖w‖ := hδ_pos.trans_le hw_ge
        have hkern : (ENNReal.ofReal ‖w‖)⁻¹ ^ (n + s) ≤ ENNReal.ofReal (δ ^ (-(n + s))) := by
          rw [← ENNReal.ofReal_inv_of_pos hw_pos, ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hw_pos),
            Real.inv_rpow hw_pos.le, Real.rpow_neg hδ_pos.le]
          exact ENNReal.ofReal_le_ofReal (inv_anti₀ (Real.rpow_pos_of_pos hδ_pos _)
            (Real.rpow_le_rpow hδ_pos.le hw_ge (by dsimp [n]; positivity)))
        set S := symmDiff A_r H ∩ closedBall (0 : E) (M + 1)
        have hsd_meas : MeasurableSet S :=
          (hArm.symmDiff hH_meas).inter isClosed_closedBall.measurableSet
        have hpt_z : ∀ z ∈ ball (0 : E) 1, Φ z w ≤ ENNReal.ofReal 8 * ENNReal.ofReal
            (δ ^ (-(n + s))) * (S.indicator (1 : E → ℝ≥0∞) (z + w) +
              S.indicator (1 : E → ℝ≥0∞) z) := fun z hz ↦ by
          have hz1 : ‖z‖ < 1 := by simpa [mem_ball_zero_iff] using hz
          have hz_cb : z ∈ closedBall (0 : E) (M + 1) := by rw [mem_closedBall_zero_iff]; linarith
          have hzw_cb : z + w ∈ closedBall (0 : E) (M + 1) := by
            rw [mem_closedBall_zero_iff]; exact (norm_add_le z w).trans (by linarith)
          dsimp only [Φ, g_r]
          refine (mul_le_mul' (ENNReal.ofReal_le_ofReal
            (sq_sub_signedIndicator_sub_le_symmDiff A_r H (z + w) z)) hkern).trans_eq ?_
          rw [ENNReal.ofReal_mul (by norm_num),
            ENNReal.ofReal_add (indicator_nonneg (f := (1 : E → ℝ)) (fun _ _ ↦ zero_le_one) _)
              (indicator_nonneg (f := (1 : E → ℝ)) (fun _ _ ↦ zero_le_one) _),
            show ENNReal.ofReal ((symmDiff A_r H).indicator (1 : E → ℝ) (z + w)) =
              S.indicator (1 : E → ℝ≥0∞) (z + w) by
              by_cases hm : z + w ∈ symmDiff A_r H <;> simp [S, hm, hzw_cb],
            show ENNReal.ofReal ((symmDiff A_r H).indicator (1 : E → ℝ) z) =
              S.indicator (1 : E → ℝ≥0∞) z by
              by_cases hm : z ∈ symmDiff A_r H <;> simp [S, hm, hz_cb]]
          ring
        have hI_meas : Measurable (S.indicator (1 : E → ℝ≥0∞)) :=
          measurable_const.indicator hsd_meas
        have hIw_meas : Measurable (fun z : E ↦ S.indicator (1 : E → ℝ≥0∞) (z + w)) :=
          hI_meas.comp (measurable_id.add_const w)
        have hI_sum : Measurable fun z : E ↦
            S.indicator (1 : E → ℝ≥0∞) (z + w) + S.indicator (1 : E → ℝ≥0∞) z :=
          hIw_meas.add hI_meas
        have hint1 : (∫⁻ z in ball (0 : E) 1, S.indicator (1 : E → ℝ≥0∞) (z + w)) ≤
            volume S := (setLIntegral_le_lintegral _ _).trans_eq
          (by rw [lintegral_add_right_eq_self (S.indicator (1 : E → ℝ≥0∞)) w,
                lintegral_indicator_one hsd_meas])
        have hint2 : (∫⁻ z in ball (0 : E) 1, S.indicator (1 : E → ℝ≥0∞) z) ≤ volume S :=
          (setLIntegral_le_lintegral _ _).trans_eq (lintegral_indicator_one hsd_meas)
        calc (∫⁻ z in ball (0 : E) 1, Φ z w)
            ≤ ENNReal.ofReal 8 * ENNReal.ofReal (δ ^ (-(n + s))) *
                ((∫⁻ z in ball (0 : E) 1, S.indicator (1 : E → ℝ≥0∞) (z + w)) +
                  ∫⁻ z in ball (0 : E) 1, S.indicator (1 : E → ℝ≥0∞) z) := by
                refine (setLIntegral_mono' measurableSet_ball hpt_z).trans_eq ?_
                rw [lintegral_const_mul _ hI_sum, lintegral_add_left hIw_meas]
          _ ≤ ENNReal.ofReal 8 * ENNReal.ofReal (δ ^ (-(n + s))) * (volume S + volume S) :=
                mul_le_mul_right (add_le_add hint1 hint2) _
          _ = ENNReal.ofReal 16 * ENNReal.ofReal (δ ^ (-(n + s))) * volume S := by
                rw [← two_mul, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
                  show (16 : ℝ) = 8 * 2 by norm_num, ENNReal.ofReal_mul (by norm_num)]; ring
      have hvol_eq : volume (symmDiff A_r H ∩ closedBall (0 : E) (M + 1)) =
          volume (symmDiff E_r H ∩ closedBall (0 : E) (M + 1)) :=
        measure_congr (EventuallyEqSet.inter (EventuallyEqSet.symmDiff hArae.symm .rfl) .rfl)
      calc (∫⁻ w in ball (0 : E) M \ ball (0 : E) δ, ∫⁻ z in ball (0 : E) 1, Φ z w)
          ≤ ENNReal.ofReal 16 * ENNReal.ofReal (δ ^ (-(n + s))) *
              volume (symmDiff E_r H ∩ closedBall (0 : E) (M + 1)) *
              volume (ball (0 : E) M \ ball (0 : E) δ) := by
            refine (setLIntegral_mono' (measurableSet_ball.diff measurableSet_ball) hw_pt).trans_eq
              ?_
            rw [lintegral_const, Measure.restrict_apply_univ, hvol_eq]
        _ ≤ C_mid * volume (symmDiff E_r H ∩ closedBall (0 : E) (M + 1)) := by
            dsimp only [C_mid]
            exact (mul_le_mul_right (measure_mono Set.sdiff_subset) _).trans_eq (by ring)
        _ ≤ ENNReal.ofReal (ε₀ / 3) := hmid_r
    have hreg3 : (∫⁻ w in (ball (0 : E) M)ᶜ, ∫⁻ z in ball (0 : E) 1, Φ z w) ≤
        ENNReal.ofReal (ε₀ / 3) := by
      have hw_pt : ∀ w ∈ (ball (0 : E) M)ᶜ, (∫⁻ z in ball (0 : E) 1, Φ z w) ≤
          (ENNReal.ofReal 16 * volume (ball (0 : E) 1)) * (ENNReal.ofReal ‖w‖)⁻¹ ^ (n + s) :=
        fun w _ ↦ (lintegral_mono fun z ↦ mul_le_mul_left (ENNReal.ofReal_le_ofReal
          (sq_sub_signedIndicator_sub_le_sixteen A_r H (z + w) z)) _).trans_eq
          (by rw [lintegral_const, Measure.restrict_apply_univ]; ring)
      calc (∫⁻ w in (ball (0 : E) M)ᶜ, ∫⁻ z in ball (0 : E) 1, Φ z w)
          ≤ (ENNReal.ofReal 16 * volume (ball (0 : E) 1)) *
              ∫⁻ w in (ball (0 : E) M)ᶜ, (ENNReal.ofReal ‖w‖)⁻¹ ^ (n + s) :=
            (setLIntegral_mono' measurableSet_ball.compl hw_pt).trans_eq
              (lintegral_const_mul' _ _
                (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne))
        _ ≤ (ENNReal.ofReal 16 * volume (ball (0 : E) 1)) *
              ENNReal.ofReal (Module.finrank ℝ E * volume.real (ball (0 : E) 1) / s * M ^ (-s)) :=
            mul_le_mul_right (setLIntegral_compl_ball_norm_rpow_le hn hs0 hM_pos) _
        _ = ENNReal.ofReal (K_tail * M ^ (-s)) := by
            rw [show volume (ball (0 : E) 1) = ENNReal.ofReal (volume.real (ball (0 : E) 1)) by
              rw [Measure.real_def, ENNReal.ofReal_toReal measure_ball_lt_top.ne],
              ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
            congr 1; dsimp [K_tail]; ring
        _ ≤ ENNReal.ofReal (ε₀ / 3) := ENNReal.ofReal_le_ofReal hM_bound
    refine (add_le_add (add_le_add hreg1 hreg2) hreg3).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  exact htrace.trans ((mul_le_mul_right hgag _).trans
    (by rw [← ENNReal.ofReal_mul hC_pos.le]; exact hε₀_le))

/-! ### Private Poisson-extension differentiability, continuity, and bilinear perturbation -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem fracPoissonKernel_le_uniform_aux {σ : ℝ} (hσ : 0 < σ) (z₀ : E)
    {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ∃ M : ℝ, 0 < M ∧ ∀ z ∈ ball z₀ 1, ∀ t ∈ Ioo (t₀ / 2) (2 * t₀), ∀ y : E,
      TauCeti.RealFracSobolev.fracPoissonKernel σ t (z - y) ≤
        M / (1 + ‖y‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * σ)) := by
  set n : ℝ := (Module.finrank ℝ E : ℝ); set α : ℝ := n + 2 * σ
  set c : ℝ := TauCeti.RealFracSobolev.fracPoissonConst (Module.finrank ℝ E) σ
  have hc : 0 < c := TauCeti.RealFracSobolev.fracPoissonConst_pos _ hσ
  set R₀ : ℝ := max 1 (2 * (‖z₀‖ + 1))
  set M₁ : ℝ := c * (t₀ / 2) ^ (-n) * (1 + R₀ ^ α)
  set M₂ : ℝ := 2 * 2 ^ α * c * (2 * t₀) ^ (2 * σ)
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨max M₁ M₂, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun z hz t ht y ↦ ?_⟩
  have ht_pos : 0 < t := (half_pos ht₀).trans ht.1
  have hden_pos : 0 < 1 + ‖y‖ ^ α :=
    add_pos_of_pos_of_nonneg zero_lt_one (Real.rpow_nonneg (norm_nonneg y) α)
  by_cases hyR : ‖y‖ ≤ R₀
  · have ht_pow : t ^ (-n) ≤ (t₀ / 2) ^ (-n) := by
      rw [Real.rpow_neg ht_pos.le, Real.rpow_neg (half_pos ht₀).le]
      exact inv_anti₀ (Real.rpow_pos_of_pos (half_pos ht₀) _)
        (Real.rpow_le_rpow (half_pos ht₀).le ht.1.le (Nat.cast_nonneg _))
    have hy_pow : 1 + ‖y‖ ^ α ≤ 1 + R₀ ^ α := by gcongr
    refine ((TauCeti.RealFracSobolev.fracPoissonKernel_le_const hσ ht_pos (z - y)).trans
      (mul_le_mul_of_nonneg_left ht_pow hc.le)).trans ?_
    rw [← mul_div_cancel_right₀ (c * (t₀ / 2) ^ (-n)) hden_pos.ne']
    exact div_le_div_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hy_pow (by positivity)).trans (le_max_left _ _)) hden_pos.le
  · push Not at hyR
    have hz_norm : ‖z‖ ≤ ‖z₀‖ + 1 := by
      have hdist : ‖z - z₀‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hz
      have htri := norm_add_le z₀ (z - z₀); rw [add_sub_cancel] at htri; linarith
    have hzy : 2 * ‖z‖ ≤ ‖y‖ := by linarith [le_max_right 1 (2 * (‖z₀‖ + 1))]
    exact (TauCeti.RealFracSobolev.fracPoissonKernel_sub_le_tail hσ ht_pos
      ((le_max_left 1 _).trans hyR.le) hzy).trans (div_le_div_of_nonneg_right
        ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht_pos.le ht.2.le (by positivity))
          (by positivity)).trans (le_max_right _ _)) hden_pos.le)

private def spatialDerivAux (s t : ℝ) (f : E → ℝ) (z y : E) : E →L[ℝ] ℝ :=
  (-(TauCeti.RealFracSobolev.fracPoissonConst (Module.finrank ℝ E) (s / 2) *
      ((Module.finrank ℝ E : ℝ) + s) * t ^ s * f y /
      (‖z - y‖ ^ 2 + t ^ 2) ^ (((Module.finrank ℝ E : ℝ) + s + 2) / 2))) • innerSL ℝ (z - y)

private def verticalDerivAux (s t : ℝ) (f : E → ℝ) (z y : E) : ℝ :=
  TauCeti.RealFracSobolev.fracPoissonConst (Module.finrank ℝ E) (s / 2) *
    (s - ((Module.finrank ℝ E : ℝ) + s) * t ^ 2 / (‖z - y‖ ^ 2 + t ^ 2)) *
    (t ^ (s - 1) / (‖z - y‖ ^ 2 + t ^ 2) ^ (((Module.finrank ℝ E : ℝ) + s) / 2)) * f y

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem norm_spatialDerivAux_le {s t : ℝ} (hs0 : 0 < s) (ht : 0 < t) (f : E → ℝ)
    (z y : E) :
    ‖spatialDerivAux s t f z y‖ ≤ ((Module.finrank ℝ E : ℝ) + s) * t⁻¹ *
      TauCeti.RealFracSobolev.fracPoissonKernel (s / 2) t (z - y) * |f y| := by
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  set c : ℝ := TauCeti.RealFracSobolev.fracPoissonConst (Module.finrank ℝ E) (s / 2)
  have hc : 0 < c := TauCeti.RealFracSobolev.fracPoissonConst_pos _ (half_pos hs0)
  have hq_pos : 0 < ‖z - y‖ ^ 2 + t ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos ht)
  have hsplit : (‖z - y‖ ^ 2 + t ^ 2) ^ ((n + s + 2) / 2) =
      (‖z - y‖ ^ 2 + t ^ 2) ^ ((n + s) / 2) * (‖z - y‖ ^ 2 + t ^ 2) := by
    rw [← Real.rpow_add_one hq_pos.ne', show (n + s) / 2 + 1 = (n + s + 2) / 2 by ring]
  have hfrac : t * ‖z - y‖ / (‖z - y‖ ^ 2 + t ^ 2) ≤ 1 :=
    (div_le_one hq_pos).mpr (by nlinarith [sq_nonneg (‖z - y‖ - t), norm_nonneg (z - y)])
  rw [spatialDerivAux, norm_smul, innerSL_apply_norm, Real.norm_eq_abs, abs_neg, abs_div, abs_mul,
    abs_of_pos (mul_pos (mul_pos hc (by positivity)) (Real.rpow_pos_of_pos ht _)),
    abs_of_pos (Real.rpow_pos_of_pos hq_pos _), hsplit,
    TauCeti.RealFracSobolev.fracPoissonKernel_def, show 2 * (s / 2) = s by ring,
    show c * (n + s) * t ^ s * |f y| /
        ((‖z - y‖ ^ 2 + t ^ 2) ^ ((n + s) / 2) * (‖z - y‖ ^ 2 + t ^ 2)) * ‖z - y‖ =
      ((n + s) * t⁻¹ * (c * t ^ s / (‖z - y‖ ^ 2 + t ^ 2) ^ ((n + s) / 2)) * |f y|) *
        (t * ‖z - y‖ / (‖z - y‖ ^ 2 + t ^ 2)) by
      dsimp only [c, n]; field_simp [ht.ne', hq_pos.ne',
        (Real.rpow_pos_of_pos hq_pos ((n + s) / 2)).ne']]
  exact mul_le_of_le_one_right (by positivity) hfrac

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem abs_verticalDerivAux_le {s t : ℝ} (hs0 : 0 < s) (ht : 0 < t) (f : E → ℝ)
    (z y : E) :
    |verticalDerivAux s t f z y| ≤ ((Module.finrank ℝ E : ℝ) + 2 * s) * t⁻¹ *
      TauCeti.RealFracSobolev.fracPoissonKernel (s / 2) t (z - y) * |f y| := by
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  set c : ℝ := TauCeti.RealFracSobolev.fracPoissonConst (Module.finrank ℝ E) (s / 2)
  have hc : 0 < c := TauCeti.RealFracSobolev.fracPoissonConst_pos _ (half_pos hs0)
  have hq_pos : 0 < ‖z - y‖ ^ 2 + t ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos ht)
  have habs_mid : |s - (n + s) * t ^ 2 / (‖z - y‖ ^ 2 + t ^ 2)| ≤ n + 2 * s := by
    have hprod_le : (n + s) * t ^ 2 / (‖z - y‖ ^ 2 + t ^ 2) ≤ n + s := by
      rw [mul_div_assoc]
      exact mul_le_of_le_one_right (by positivity)
        ((div_le_one hq_pos).mpr (by linarith [sq_nonneg ‖z - y‖]))
    have hprod_nn : 0 ≤ (n + s) * t ^ 2 / (‖z - y‖ ^ 2 + t ^ 2) := by positivity
    rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)]
  rw [verticalDerivAux, abs_mul, abs_mul, abs_mul, abs_of_pos hc,
    abs_of_nonneg (div_nonneg (Real.rpow_nonneg ht.le _) (Real.rpow_nonneg hq_pos.le _)),
    show t ^ (s - 1) = t⁻¹ * t ^ s by
      rw [← Real.rpow_neg_one t, ← Real.rpow_add ht, show -1 + s = s - 1 by ring],
    TauCeti.RealFracSobolev.fracPoissonKernel_def, show 2 * (s / 2) = s by ring]
  have hstep := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left habs_mid hc.le)
      (div_nonneg (mul_nonneg (inv_nonneg.mpr ht.le) (Real.rpow_nonneg ht.le s))
        (Real.rpow_nonneg hq_pos.le ((n + s) / 2))))
    (abs_nonneg (f y))
  change _ ≤ (n + 2 * s) * t⁻¹ * (c * t ^ s / (‖z - y‖ ^ 2 + t ^ 2) ^ ((n + s) / 2)) * |f y|
  exact hstep.trans_eq (by ring)

private theorem aestronglyMeasurable_spatialDerivAux (s : ℝ) {t : ℝ} (ht : 0 < t)
    {f : E → ℝ} (hf : AEStronglyMeasurable f volume) (z : E) :
    AEStronglyMeasurable (spatialDerivAux s t f z) volume := by
  unfold spatialDerivAux
  have hq : Continuous fun y : E ↦ ‖z - y‖ ^ 2 + t ^ 2 :=
    ((continuous_const.sub continuous_id).norm.pow 2).add continuous_const
  have hsc : AEStronglyMeasurable (fun y : E ↦
      -(TauCeti.RealFracSobolev.fracPoissonConst (Module.finrank ℝ E) (s / 2) *
        ((Module.finrank ℝ E : ℝ) + s) * t ^ s /
        (‖z - y‖ ^ 2 + t ^ 2) ^ (((Module.finrank ℝ E : ℝ) + s + 2) / 2)) * f y) volume :=
    (Continuous.neg (continuous_const.div
      (hq.rpow_const fun _ ↦ Or.inl
        (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos ht)).ne')
      fun _ ↦ (Real.rpow_pos_of_pos (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos ht))
        _).ne')).aestronglyMeasurable.mul hf
  have hclm : AEStronglyMeasurable (fun y : E ↦ innerSL ℝ (z - y)) volume :=
    ((innerSL ℝ).continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  exact (hsc.smul hclm).congr (Filter.Eventually.of_forall fun y ↦ by
    change (-(TauCeti.RealFracSobolev.fracPoissonConst (Module.finrank ℝ E) (s / 2) *
        ((Module.finrank ℝ E : ℝ) + s) * t ^ s /
        (‖z - y‖ ^ 2 + t ^ 2) ^ (((Module.finrank ℝ E : ℝ) + s + 2) / 2)) * f y) •
      innerSL ℝ (z - y) = _
    congr 1; rw [neg_mul, div_mul_eq_mul_div])

private theorem aestronglyMeasurable_verticalDerivAux (s : ℝ) {t : ℝ} (ht : 0 < t)
    {f : E → ℝ} (hf : AEStronglyMeasurable f volume) (z : E) :
    AEStronglyMeasurable (verticalDerivAux s t f z) volume := by
  unfold verticalDerivAux
  have hq : Continuous fun y : E ↦ ‖z - y‖ ^ 2 + t ^ 2 :=
    ((continuous_const.sub continuous_id).norm.pow 2).add continuous_const
  have hq_ne (y : E) : ‖z - y‖ ^ 2 + t ^ 2 ≠ 0 :=
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos ht)).ne'
  exact (((continuous_const.mul (continuous_const.sub (continuous_const.div hq hq_ne))).mul
    (continuous_const.div (hq.rpow_const fun y ↦ Or.inl (hq_ne y)) fun y ↦
      (Real.rpow_pos_of_pos (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos ht))
        _).ne')).aestronglyMeasurable).mul hf

private theorem hasFDerivAt_csPoissonExtension_space {s : ℝ} (hs0 : 0 < s)
    {f : E → ℝ} (hf : TauCeti.RealFracSobolev.MemWeightedLs (s / 2) f) (z₀ : E)
    {t₀ : ℝ} (ht₀ : 0 < t₀) :
    HasFDerivAt (fun z ↦ TauCeti.RealFracSobolev.csPoissonExtension (s / 2) f z t₀)
      (∫ y : E, spatialDerivAux s t₀ f z₀ y) z₀ := by
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  set c : ℝ := TauCeti.RealFracSobolev.fracPoissonConst (Module.finrank ℝ E) (s / 2)
  obtain ⟨M, _, hdom⟩ := fracPoissonKernel_le_uniform_aux (half_pos hs0) z₀ ht₀
  have ht_mem : t₀ ∈ Ioo (t₀ / 2) (2 * t₀) := ⟨by linarith, by linarith⟩
  set bound : E → ℝ := fun y ↦ ((n + s) * t₀⁻¹ * M) * (|f y| / (1 + ‖y‖ ^ (n + 2 * (s / 2))))
  have h_le : ∀ᵐ y ∂volume, ∀ z ∈ ball z₀ 1, ‖spatialDerivAux s t₀ f z y‖ ≤ bound y :=
    Filter.Eventually.of_forall fun y z hz ↦ (norm_spatialDerivAux_le hs0 ht₀ f z y).trans
      (by dsimp only [bound, n]; exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hdom z hz t₀ ht_mem y) (by positivity))
        (abs_nonneg (f y))).trans_eq (by ring))
  have hhas : ∀ᵐ y ∂volume, ∀ z ∈ ball z₀ 1,
      HasFDerivAt (fun w : E ↦ TauCeti.RealFracSobolev.fracPoissonKernel (s / 2) t₀ (w - y) * f y)
        (spatialDerivAux s t₀ f z y) z := Filter.Eventually.of_forall fun y z _ ↦ by
    have hq_pos : 0 < ‖z - y‖ ^ 2 + t₀ ^ 2 :=
      add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos ht₀)
    have hrpow : HasFDerivAt (fun w : E ↦ (‖w - y‖ ^ 2 + t₀ ^ 2) ^ (-((n + s) / 2)))
        ((-((n + s) / 2) * (‖z - y‖ ^ 2 + t₀ ^ 2) ^ (-((n + s) / 2) - 1)) •
          (2 • innerSL ℝ (z - y))) z :=
      ((TauCeti.hasFDerivAt_norm_sq_sub y z).add_const (t₀ ^ 2)).rpow_const (Or.inl hq_pos.ne')
    rw [show (fun w : E ↦ TauCeti.RealFracSobolev.fracPoissonKernel (s / 2) t₀ (w - y) * f y) =
        fun w : E ↦ (c * t₀ ^ s * f y) * (‖w - y‖ ^ 2 + t₀ ^ 2) ^ (-((n + s) / 2)) by
      ext w; rw [TauCeti.RealFracSobolev.fracPoissonKernel_def, show 2 * (s / 2) = s by ring,
        Real.rpow_neg (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos ht₀)).le]
      dsimp [c, n]; ring]
    refine (hrpow.const_mul (c * t₀ ^ s * f y)).congr_fderiv ?_
    ext v; simp only [spatialDerivAux, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [show -((n + s) / 2) - 1 = -((n + s + 2) / 2) by ring, Real.rpow_neg hq_pos.le]
    dsimp [c, n]; ring
  rw [funext fun z ↦ TauCeti.RealFracSobolev.csPoissonExtension_def (s / 2) f z t₀]
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (ball_mem_nhds z₀ zero_lt_one)
    (Filter.Eventually.of_forall fun z ↦
      ((TauCeti.RealFracSobolev.continuous_fracPoissonKernel (s / 2) ht₀).comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (TauCeti.RealFracSobolev.integrable_fracPoissonKernel_mul (half_pos hs0) ht₀ hf z₀)
    (aestronglyMeasurable_spatialDerivAux s ht₀ hf.aestronglyMeasurable z₀) h_le
    (hf.abs.integrable_weighted.const_mul _) hhas

private theorem hasDerivAt_csPoissonExtension_time {s : ℝ} (hs0 : 0 < s)
    {f : E → ℝ} (hf : TauCeti.RealFracSobolev.MemWeightedLs (s / 2) f) (z₀ : E)
    {t₀ : ℝ} (ht₀ : 0 < t₀) :
    HasDerivAt (fun t ↦ TauCeti.RealFracSobolev.csPoissonExtension (s / 2) f z₀ t)
      (∫ y : E, verticalDerivAux s t₀ f z₀ y) t₀ := by
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  set c : ℝ := TauCeti.RealFracSobolev.fracPoissonConst (Module.finrank ℝ E) (s / 2)
  obtain ⟨M, _, hdom⟩ := fracPoissonKernel_le_uniform_aux (half_pos hs0) z₀ ht₀
  set bound : E → ℝ := fun y ↦
    ((n + 2 * s) * (t₀ / 2)⁻¹ * M) * (|f y| / (1 + ‖y‖ ^ (n + 2 * (s / 2))))
  have h_le : ∀ᵐ y ∂volume, ∀ t ∈ Ioo (t₀ / 2) (2 * t₀), ‖verticalDerivAux s t f z₀ y‖ ≤ bound y :=
    Filter.Eventually.of_forall fun y t ht ↦ by
      have ht_pos : 0 < t := (half_pos ht₀).trans ht.1
      rw [Real.norm_eq_abs]; refine (abs_verticalDerivAux_le hs0 ht_pos f z₀ y).trans ?_
      dsimp only [bound, n]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left
          (inv_anti₀ (half_pos ht₀) ht.1.le) (by positivity : 0 ≤ (Module.finrank ℝ E : ℝ) + 2 * s))
        (hdom z₀ (mem_ball_self zero_lt_one) t ht y)
        (TauCeti.RealFracSobolev.fracPoissonKernel_nonneg (half_pos hs0) ht_pos.le _)
        (by positivity)) (abs_nonneg (f y))).trans_eq (by ring)
  have hhas : ∀ᵐ y ∂volume, ∀ t ∈ Ioo (t₀ / 2) (2 * t₀),
      HasDerivAt (fun τ : ℝ ↦ TauCeti.RealFracSobolev.fracPoissonKernel (s / 2) τ (z₀ - y) * f y)
        (verticalDerivAux s t f z₀ y) t := Filter.Eventually.of_forall fun y t ht ↦ by
    have ht_pos : 0 < t := (half_pos ht₀).trans ht.1
    have hq_pos : 0 < ‖z₀ - y‖ ^ 2 + t ^ 2 :=
      add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos ht_pos)
    have ht_pow : HasDerivAt (fun τ : ℝ ↦ τ ^ s) (s * t ^ (s - 1)) t :=
      Real.hasDerivAt_rpow_const (p := s) (Or.inl ht_pos.ne')
    have hq : HasDerivAt (fun τ : ℝ ↦ ‖z₀ - y‖ ^ 2 + τ ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t).const_add (‖z₀ - y‖ ^ 2)
    have hrpow : HasDerivAt (fun τ : ℝ ↦ (‖z₀ - y‖ ^ 2 + τ ^ 2) ^ (-((n + s) / 2)))
        (-((n + s) / 2) * (‖z₀ - y‖ ^ 2 + t ^ 2) ^ (-((n + s) / 2) - 1) * (2 * t)) t :=
      (hq.rpow_const (Or.inl hq_pos.ne')).congr_deriv (by ring)
    have hrew :
        (fun τ : ℝ ↦ TauCeti.RealFracSobolev.fracPoissonKernel (s / 2) τ (z₀ - y) * f y) =ᶠ[𝓝 t]
          fun τ : ℝ ↦ (c * f y) * (τ ^ s * (‖z₀ - y‖ ^ 2 + τ ^ 2) ^ (-((n + s) / 2))) := by
      filter_upwards [Ioi_mem_nhds ht_pos] with τ hτ
      rw [TauCeti.RealFracSobolev.fracPoissonKernel_def, show 2 * (s / 2) = s by ring]
      dsimp [c, n]
      rw [Real.rpow_neg (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hτ)).le]; ring
    refine (((ht_pow.mul hrpow).const_mul (c * f y)).congr_of_eventuallyEq hrew).congr_deriv ?_
    have ht_split : t ^ s * t = t ^ (s - 1) * t ^ 2 := by
      rw [show t ^ s = t ^ (s - 1) * t by
        rw [← Real.rpow_add_one ht_pos.ne', show s - 1 + 1 = s by ring]]; ring
    rw [verticalDerivAux, Real.rpow_neg hq_pos.le,
      show -((n + s) / 2) - 1 = -((n + s) / 2 + 1) by ring, Real.rpow_neg hq_pos.le,
      Real.rpow_add_one hq_pos.ne', mul_inv]; dsimp [c, n]
    calc c * f y * (s * t ^ (s - 1) * ((‖z₀ - y‖ ^ 2 + t ^ 2) ^ ((n + s) / 2))⁻¹ +
            t ^ s * (-((n + s) / 2) * (((‖z₀ - y‖ ^ 2 + t ^ 2) ^ ((n + s) / 2))⁻¹ *
              (‖z₀ - y‖ ^ 2 + t ^ 2)⁻¹) * (2 * t)))
        = c * f y * (s * t ^ (s - 1) * ((‖z₀ - y‖ ^ 2 + t ^ 2) ^ ((n + s) / 2))⁻¹ -
            (n + s) * (t ^ s * t) * ((‖z₀ - y‖ ^ 2 + t ^ 2) ^ ((n + s) / 2))⁻¹ *
              (‖z₀ - y‖ ^ 2 + t ^ 2)⁻¹) := by ring
      _ = c * (s - (n + s) * t ^ 2 / (‖z₀ - y‖ ^ 2 + t ^ 2)) *
            (t ^ (s - 1) / (‖z₀ - y‖ ^ 2 + t ^ 2) ^ ((n + s) / 2)) * f y := by rw [ht_split]; ring
  have hF_meas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable
      (fun y : E ↦ TauCeti.RealFracSobolev.fracPoissonKernel (s / 2) t (z₀ - y) * f y) volume := by
    filter_upwards [Ioi_mem_nhds ht₀] with t ht using
      ((TauCeti.RealFracSobolev.continuous_fracPoissonKernel (s / 2) ht).comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable.mul hf.aestronglyMeasurable
  rw [funext fun t ↦ TauCeti.RealFracSobolev.csPoissonExtension_def (s / 2) f z₀ t]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Ioo_mem_nhds (by linarith) (by linarith)) hF_meas
    (TauCeti.RealFracSobolev.integrable_fracPoissonKernel_mul (half_pos hs0) ht₀ hf z₀)
    (aestronglyMeasurable_verticalDerivAux s ht₀ hf.aestronglyMeasurable z₀) h_le
    (hf.abs.integrable_weighted.const_mul _) hhas).2

private theorem continuousAt_csEnergyDensity_of_pos {s : ℝ} (hs0 : 0 < s)
    {f : E → ℝ} (hf : TauCeti.RealFracSobolev.MemWeightedLs (s / 2) f)
    {p₀ : E × ℝ} (ht₀ : 0 < p₀.2) :
    ContinuousAt (fun p : E × ℝ ↦ csEnergyDensity s f p.1 p.2) p₀ := by
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  obtain ⟨M, _, hdom⟩ := fracPoissonKernel_le_uniform_aux (half_pos hs0) p₀.1 ht₀
  have hU_nhds : ball p₀.1 1 ×ˢ Ioo (p₀.2 / 2) (2 * p₀.2) ∈ 𝓝 p₀ :=
    prod_mem_nhds (ball_mem_nhds p₀.1 zero_lt_one) (Ioo_mem_nhds (by linarith) (by linarith))
  have hcont_space : ContinuousAt (fun p : E × ℝ ↦ ∫ y : E, spatialDerivAux s p.2 f p.1 y) p₀ := by
    refine continuousAt_of_dominated ?_ ?_ (hf.abs.integrable_weighted.const_mul
        ((n + s) * (p₀.2 / 2)⁻¹ * M)) ?_
    · filter_upwards [hU_nhds] with p hp using aestronglyMeasurable_spatialDerivAux s
        ((half_pos ht₀).trans hp.2.1) hf.aestronglyMeasurable p.1
    · filter_upwards [hU_nhds] with p ⟨hpz, hpt⟩
      have ht_pos : 0 < p.2 := (half_pos ht₀).trans hpt.1
      refine Filter.Eventually.of_forall fun y ↦ (norm_spatialDerivAux_le hs0 ht_pos f p.1 y).trans
        ?_
      dsimp only [n]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left
          (inv_anti₀ (half_pos ht₀) hpt.1.le) (by positivity : 0 ≤ (Module.finrank ℝ E : ℝ) + s))
        (hdom p.1 hpz p.2 hpt y)
        (TauCeti.RealFracSobolev.fracPoissonKernel_nonneg (half_pos hs0) ht_pos.le _)
        (by positivity)) (abs_nonneg (f y))).trans_eq (by ring)
    · refine Filter.Eventually.of_forall fun y ↦ ?_
      unfold spatialDerivAux
      have hq0 : 0 < ‖p₀.1 - y‖ ^ 2 + p₀.2 ^ 2 :=
        add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos ht₀)
      exact ((ContinuousAt.neg (ContinuousAt.div
        ((continuousAt_const.mul (continuousAt_snd.rpow_const (Or.inl ht₀.ne'))).mul
          continuousAt_const)
        ((((continuous_fst.sub continuous_const).norm.pow 2).add
          (continuous_snd.pow 2)).continuousAt.rpow_const (Or.inl hq0.ne'))
        (Real.rpow_pos_of_pos hq0 _).ne')).smul
        ((innerSL ℝ).continuous.comp (continuous_fst.sub continuous_const)).continuousAt)
  have hcont_time : ContinuousAt (fun p : E × ℝ ↦ ∫ y : E, verticalDerivAux s p.2 f p.1 y) p₀ := by
    refine continuousAt_of_dominated ?_ ?_ (hf.abs.integrable_weighted.const_mul
        ((n + 2 * s) * (p₀.2 / 2)⁻¹ * M)) ?_
    · filter_upwards [hU_nhds] with p hp using aestronglyMeasurable_verticalDerivAux s
        ((half_pos ht₀).trans hp.2.1) hf.aestronglyMeasurable p.1
    · filter_upwards [hU_nhds] with p ⟨hpz, hpt⟩
      have ht_pos : 0 < p.2 := (half_pos ht₀).trans hpt.1
      refine Filter.Eventually.of_forall fun y ↦ ?_
      rw [Real.norm_eq_abs]; refine (abs_verticalDerivAux_le hs0 ht_pos f p.1 y).trans ?_
      dsimp only [n]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left
          (inv_anti₀ (half_pos ht₀) hpt.1.le)
          (by positivity : 0 ≤ (Module.finrank ℝ E : ℝ) + 2 * s))
        (hdom p.1 hpz p.2 hpt y)
        (TauCeti.RealFracSobolev.fracPoissonKernel_nonneg (half_pos hs0) ht_pos.le _)
        (by positivity)) (abs_nonneg (f y))).trans_eq (by ring)
    · refine Filter.Eventually.of_forall fun y ↦ ?_
      unfold verticalDerivAux
      have hq0 : 0 < ‖p₀.1 - y‖ ^ 2 + p₀.2 ^ 2 :=
        add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos ht₀)
      have hq_cont : ContinuousAt (fun p : E × ℝ ↦ ‖p.1 - y‖ ^ 2 + p.2 ^ 2) p₀ :=
        (((continuous_fst.sub continuous_const).norm.pow 2).add (continuous_snd.pow 2)).continuousAt
      exact (((continuousAt_const.mul (continuousAt_const.sub
        ((continuousAt_const.mul (continuous_snd.pow 2).continuousAt).div hq_cont hq0.ne'))).mul
        ((continuousAt_snd.rpow_const (Or.inl ht₀.ne')).div
          (hq_cont.rpow_const (Or.inl hq0.ne')) (Real.rpow_pos_of_pos hq0 _).ne')).mul
        continuousAt_const)
  refine (((continuousAt_snd.rpow_const (p := 1 - s) (Or.inl ht₀.ne')).mul
    ((hcont_space.norm.pow 2).add (hcont_time.pow 2)))).congr ?_
  filter_upwards [hU_nhds] with p ⟨_, hpt⟩
  have ht_pos : 0 < p.2 := (half_pos ht₀).trans hpt.1
  dsimp only [Pi.mul_apply, Pi.add_apply, Pi.pow_apply]
  rw [csEnergyDensity_def, (hasFDerivAt_csPoissonExtension_space hs0 hf p.1 ht_pos).fderiv,
    (hasDerivAt_csPoissonExtension_time hs0 hf p.1 ht_pos).deriv]

private theorem csExtensionEnergyBall_add_le {s : ℝ} (hs0 : 0 < s)
    {f g : E → ℝ} (hf : TauCeti.RealFracSobolev.MemWeightedLs (s / 2) f)
    (hg : TauCeti.RealFracSobolev.MemWeightedLs (s / 2) g)
    {ε : ℝ} (hε : 0 < ε) (x : E) {R : ℝ} :
    csExtensionEnergyBall s (f + g) x R ≤
      ENNReal.ofReal (1 + ε) * csExtensionEnergyBall s f x R +
        ENNReal.ofReal (1 + ε⁻¹) * csExtensionEnergyBall s g x R := by
  have hyoung (a b : ℝ) : (a + b) ^ 2 ≤ (1 + ε) * a ^ 2 + (1 + ε⁻¹) * b ^ 2 := by
    have hε_sq : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε.le
    nlinarith [sq_nonneg (Real.sqrt ε * a - (Real.sqrt ε)⁻¹ * b), hε_sq,
      show (Real.sqrt ε)⁻¹ ^ 2 = ε⁻¹ by rw [inv_pow, hε_sq],
      mul_inv_cancel₀ (Real.sqrt_pos.mpr hε).ne']
  have hpt : ∀ p ∈ upperHalfBall x R, ENNReal.ofReal (csEnergyDensity s (f + g) p.1 p.2) ≤
      ENNReal.ofReal (1 + ε) * ENNReal.ofReal (csEnergyDensity s f p.1 p.2) +
        ENNReal.ofReal (1 + ε⁻¹) * ENNReal.ofReal (csEnergyDensity s g p.1 p.2) := fun p hp ↦ by
    have ht : 0 < p.2 := (mem_upperHalfBall.mp hp).2
    have hadd_x : (fun z ↦ TauCeti.RealFracSobolev.csPoissonExtension (s / 2) (f + g) z p.2) =
        (fun z ↦ TauCeti.RealFracSobolev.csPoissonExtension (s / 2) f z p.2) +
          (fun z ↦ TauCeti.RealFracSobolev.csPoissonExtension (s / 2) g z p.2) :=
      funext fun z ↦ TauCeti.RealFracSobolev.csPoissonExtension_add (half_pos hs0) ht hf hg z
    have hadd_t :
        (fun τ ↦ TauCeti.RealFracSobolev.csPoissonExtension (s / 2) (f + g) p.1 τ) =ᶠ[𝓝 p.2]
          fun τ ↦ TauCeti.RealFracSobolev.csPoissonExtension (s / 2) f p.1 τ +
            TauCeti.RealFracSobolev.csPoissonExtension (s / 2) g p.1 τ := by
      filter_upwards [Ioi_mem_nhds ht] with τ hτ using
        TauCeti.RealFracSobolev.csPoissonExtension_add (half_pos hs0) hτ hf hg p.1
    have hfx : fderiv ℝ (fun z ↦ TauCeti.RealFracSobolev.csPoissonExtension (s / 2) (f + g) z p.2)
        p.1 = fderiv ℝ (fun z ↦ TauCeti.RealFracSobolev.csPoissonExtension (s / 2) f z p.2) p.1 +
        fderiv ℝ (fun z ↦ TauCeti.RealFracSobolev.csPoissonExtension (s / 2) g z p.2) p.1 := by
      rw [hadd_x]
      exact fderiv_add (hasFDerivAt_csPoissonExtension_space hs0 hf p.1 ht).differentiableAt
        (hasFDerivAt_csPoissonExtension_space hs0 hg p.1 ht).differentiableAt
    have hdt : deriv (fun τ ↦ TauCeti.RealFracSobolev.csPoissonExtension (s / 2) (f + g) p.1 τ)
        p.2 = deriv (fun τ ↦ TauCeti.RealFracSobolev.csPoissonExtension (s / 2) f p.1 τ) p.2 +
        deriv (fun τ ↦ TauCeti.RealFracSobolev.csPoissonExtension (s / 2) g p.1 τ) p.2 := by
      rw [hadd_t.deriv_eq]
      exact deriv_add (hasDerivAt_csPoissonExtension_time hs0 hf p.1 ht).differentiableAt
        (hasDerivAt_csPoissonExtension_time hs0 hg p.1 ht).differentiableAt
    have hnorm_sq := (pow_le_pow_left₀ (norm_nonneg _) (hfx ▸ norm_add_le _ _) 2).trans (hyoung _ _)
    have hderiv_sq := hdt ▸ hyoung
      (deriv (fun τ ↦ TauCeti.RealFracSobolev.csPoissonExtension (s / 2) f p.1 τ) p.2)
      (deriv (fun τ ↦ TauCeti.RealFracSobolev.csPoissonExtension (s / 2) g p.1 τ) p.2)
    have hreal : csEnergyDensity s (f + g) p.1 p.2 ≤
        (1 + ε) * csEnergyDensity s f p.1 p.2 + (1 + ε⁻¹) * csEnergyDensity s g p.1 p.2 := by
      rw [csEnergyDensity_def, csEnergyDensity_def, csEnergyDensity_def]
      linarith [mul_le_mul_of_nonneg_left (add_le_add hnorm_sq hderiv_sq)
        (Real.rpow_nonneg ht.le (1 - s))]
    refine (ENNReal.ofReal_le_ofReal hreal).trans_eq ?_
    rw [ENNReal.ofReal_add (mul_nonneg (by positivity) (csEnergyDensity_nonneg s f p.1 ht.le))
      (mul_nonneg (by positivity) (csEnergyDensity_nonneg s g p.1 ht.le)),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
  rw [csExtensionEnergyBall_def, csExtensionEnergyBall_def, csExtensionEnergyBall_def]
  have hf_cont : ContinuousOn (fun p : E × ℝ ↦ csEnergyDensity s f p.1 p.2) (upperHalfBall x R) :=
    fun p hp ↦ (continuousAt_csEnergyDensity_of_pos hs0 hf
      (mem_upperHalfBall.mp hp).2).continuousWithinAt
  have hm_f : AEMeasurable
      (fun p : E × ℝ ↦ ENNReal.ofReal (1 + ε) * ENNReal.ofReal (csEnergyDensity s f p.1 p.2))
      ((volume.prod volume).restrict (upperHalfBall x R)) :=
    ((hf_cont.aemeasurable (measurableSet_upperHalfBall x R)).ennreal_ofReal).const_mul _
  have h1 := (setLIntegral_mono' (μ := volume.prod volume) (measurableSet_upperHalfBall x R)
    hpt).trans_eq (lintegral_add_left' hm_f _)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h1
  exact (mul_le_mul_right h1 _).trans_eq (by ring)

end BlowUpEnergy

/-! ### Blow-up limit, half-space lower bound, and base-case sharpness -/

section PublicTheorems

/-- **Blow-up limit of `Φ_{E, x}(R)` at points of the reduced boundary**
(Caffarelli--Roquejoffre--Savin 2010, *Comm. Pure Appl. Math.* 63, Proposition 9.1 & Theorem 9.2;
Maggi 2012, *Sets of Finite Perimeter and Geometric Variational Problems*, Theorem 15.5):
for `0 < s < 1`, any set `E₀ ⊆ E` of locally finite perimeter, any reduced boundary point
`x ∈ ∂*E₀`, and any unit vector `ν ∈ E` (`‖ν‖ = 1`),
`lim_{R → 0⁺} Φ_{E₀, x}(R) = Φ_{{y | 0 < ⟪y, ν⟫}, 0}(1)`. -/
public theorem caffarelli_roquejoffre_savin_blowup_phi_limit
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {E₀ : Set E} (hper : PaperLib.Geometry.MeasureTheory.HasLocallyFinitePerimeterOn volume ⊤ E₀)
    (x : E) (hx : x ∈ TauCeti.reducedBoundary volume ⊤ E₀)
    {ν : E} (hν : ‖ν‖ = 1) :
    Tendsto (csPhi s E₀ x) (𝓝[>] 0)
      (𝓝 (csPhi s {y : E | 0 < ⟪y, ν⟫_ℝ} 0 1)) := by
  set ν₀ : E := -TauCeti.outerNormal volume ⊤ E₀ x
  have hν₀ : ‖ν₀‖ = 1 := by simp [ν₀, TauCeti.norm_outerNormal hx]
  have hnt : Nontrivial E := ⟨⟨ν₀, 0, fun h ↦ by simp [h] at hν₀⟩⟩
  have hn : 1 ≤ Module.finrank ℝ E := Module.finrank_pos (R := ℝ) (M := E)
  set H : Set E := {y : E | ⟪y, TauCeti.outerNormal volume ⊤ E₀ x⟫_ℝ < 0}
  rw [csPhi_halfSpace_eq_of_norm_eq_one s hν hν₀,
    show {y : E | 0 < ⟪y, ν₀⟫_ℝ} = H by ext y; simp [H, ν₀, inner_neg_right]]
  have hH_meas : MeasurableSet H :=
    (isOpen_lt (continuous_id.inner continuous_const) continuous_const).measurableSet
  have hH_ls := memWeightedLs_signedIndicator hs0 hH_meas.nullMeasurableSet
  have hE₀_nm : NullMeasurableSet E₀ volume := by simpa using hper.nullMeasurableSet_restrict
  have hH_fin : csPhi s H 0 1 < ⊤ := by
    obtain ⟨C, _, hC⟩ := csPhi_le_fractionalPerimeter_ball (E := E) hn
    exact (hC hs0 hs1 hH_meas.nullMeasurableSet 0 zero_lt_one).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (fractionalPerimeter_halfSpace_lt_top hs0 hs1
        (TauCeti.norm_outerNormal hx) (isBounded_ball (x := (0 : E)) (r := 1))))
  set L : ℝ≥0∞ := csPhi s H 0 1
  have hΔ : Tendsto (fun r : ℝ ↦ csExtensionEnergyBall s
      (signedIndicator ((fun y ↦ x + r • y) ⁻¹' E₀) - signedIndicator H) 0 1) (𝓝[>] 0) (𝓝 0) :=
    tendsto_csExtensionEnergyBall_blowup_sub_halfSpace hs0 hs1 x hx
  have hblow_ev : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      csPhi s E₀ x r = csPhi s ((fun y ↦ x + r • y) ⁻¹' E₀) 0 1 := by
    filter_upwards [self_mem_nhdsWithin] with r hr using csPhi_eq_blowup s E₀ x hr
  refine Filter.Tendsto.congr' (hblow_ev.mono fun _ h ↦ h.symm) ?_
  have hbounds {r η : ℝ} (hr0 : 0 < r) (hη : 0 < η) :
      let E_r := (fun y ↦ x + r • y) ⁻¹' E₀
      let Δ_r := csExtensionEnergyBall s (signedIndicator E_r - signedIndicator H) 0 1
      csPhi s E_r 0 1 ≤ ENNReal.ofReal (1 + η) * L + ENNReal.ofReal (1 + η⁻¹) * Δ_r ∧
        L ≤ ENNReal.ofReal (1 + η) * csPhi s E_r 0 1 + ENNReal.ofReal (1 + η⁻¹) * Δ_r := by
    set E_r : Set E := (fun y ↦ x + r • y) ⁻¹' E₀
    have hEr_nm : NullMeasurableSet E_r volume :=
      hE₀_nm.preimage ((measurePreserving_add_left volume x).quasiMeasurePreserving.comp
        ((volume : Measure E).quasiMeasurePreserving_smul hr0.ne'))
    have hEr_ls := memWeightedLs_signedIndicator hs0 hEr_nm
    have hdiff_ls := hEr_ls.sub hH_ls
    refine ⟨?_, ?_⟩
    · conv_lhs => rw [csPhi_def, show signedIndicator E_r =
        signedIndicator H + (signedIndicator E_r - signedIndicator H) by ext y; simp]
      simpa only [csPhi_def, L] using csExtensionEnergyBall_add_le hs0 hH_ls hdiff_ls hη 0 (R := 1)
    · have hneg : csExtensionEnergyBall s (-(signedIndicator E_r - signedIndicator H)) 0 1 =
          csExtensionEnergyBall s (signedIndicator E_r - signedIndicator H) 0 1 := by
        simp only [csExtensionEnergyBall_def, csEnergyDensity_neg]
      conv_lhs => rw [show L = csPhi s H 0 1 from rfl, csPhi_def, show signedIndicator H =
        signedIndicator E_r + -(signedIndicator E_r - signedIndicator H) by ext y; simp]
      rw [← hneg, csPhi_def]
      exact csExtensionEnergyBall_add_le hs0 hEr_ls hdiff_ls.neg hη 0 (R := 1)
  have hfin_ev : ∀ᶠ r in 𝓝[>] (0 : ℝ), csPhi s ((fun y ↦ x + r • y) ⁻¹' E₀) 0 1 ≠ ⊤ ∧
      csExtensionEnergyBall s
        (signedIndicator ((fun y ↦ x + r • y) ⁻¹' E₀) - signedIndicator H) 0 1 ≠ ⊤ := by
    filter_upwards [self_mem_nhdsWithin, hΔ.eventually (Iio_mem_nhds zero_lt_one)] with r hr0 hΔ1
    have hΔ_lt : csExtensionEnergyBall s
        (signedIndicator ((fun y ↦ x + r • y) ⁻¹' E₀) - signedIndicator H) 0 1 < ⊤ :=
      hΔ1.trans ENNReal.one_lt_top
    exact ⟨(((hbounds hr0 zero_lt_one).1).trans_lt (ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hH_fin,
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top hΔ_lt⟩)).ne, hΔ_lt.ne⟩
  have htoReal_le {u v w : ℝ≥0∞} {η : ℝ} (hη : 0 < η) (hv : v ≠ ⊤) (hw : w ≠ ⊤)
      (hle : u ≤ ENNReal.ofReal (1 + η) * v + ENNReal.ofReal (1 + η⁻¹) * w) :
      u.toReal ≤ (1 + η) * v.toReal + (1 + η⁻¹) * w.toReal := by
    have h1 := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := 1 + η)) hv
    have h2 := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := 1 + η⁻¹)) hw
    have hm := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h1, h2⟩) hle
    rwa [ENNReal.toReal_add h1 h2, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at hm
  have hreal_tend : Tendsto
      (fun r : ℝ ↦ (csPhi s ((fun y ↦ x + r • y) ⁻¹' E₀) 0 1).toReal) (𝓝[>] 0) (𝓝 L.toReal) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    set η : ℝ := ε / (4 * (L.toReal + 1))
    have hη_pos : 0 < η := by dsimp [η]; positivity
    have hηL : η * L.toReal ≤ ε / 4 := by
      dsimp only [η]
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity : 0 < 4 * (L.toReal + 1))
        (by norm_num)]
      linarith [ENNReal.toReal_nonneg (a := L)]
    have hΔ_real : Tendsto (fun r : ℝ ↦ (csExtensionEnergyBall s
        (signedIndicator ((fun y ↦ x + r • y) ⁻¹' E₀) - signedIndicator H) 0 1).toReal)
        (𝓝[>] 0) (𝓝 0) := by
      rw [← ENNReal.toReal_zero]
      exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hΔ
    have hΔ_small : ∀ᶠ r in 𝓝[>] (0 : ℝ), (1 + η⁻¹) * (csExtensionEnergyBall s
        (signedIndicator ((fun y ↦ x + r • y) ⁻¹' E₀) - signedIndicator H) 0 1).toReal < ε / 4 := by
      have hm := hΔ_real.const_mul (1 + η⁻¹); rw [mul_zero] at hm
      exact hm.eventually (Iio_mem_nhds (by positivity))
    filter_upwards [self_mem_nhdsWithin, hfin_ev, hΔ_small] with r hr0 ⟨hΦ_fin, hΔ_fin⟩ hΔs
    obtain ⟨hb1, hb2⟩ := hbounds hr0 hη_pos
    have hb1_r := htoReal_le hη_pos hH_fin.ne hΔ_fin hb1
    have hb2_r := htoReal_le hη_pos hΦ_fin hΔ_fin hb2
    set a := (csPhi s ((fun y ↦ x + r • y) ⁻¹' E₀) 0 1).toReal
    rw [Real.dist_eq, abs_lt]
    refine ⟨?_, by linarith⟩
    by_cases hal : L.toReal ≤ a
    · linarith
    · linarith [mul_le_mul_of_nonneg_left (le_of_not_ge hal) hη_pos.le]
  have hofReal := ENNReal.tendsto_ofReal hreal_tend
  rw [ENNReal.ofReal_toReal hH_fin.ne] at hofReal
  exact hofReal.congr' (hfin_ev.mono fun _ h ↦ ENNReal.ofReal_toReal h.1)

/-- **Unconditional half-space energy lower bound from monotonicity**: for `0 < s < 1`, any set
`E₀ ⊆ E` of locally finite perimeter, any reduced boundary point `x ∈ ∂*E₀`, any unit vector `ν`,
and any `R > 0`, if `r ↦ Φ_{E₀, x}(r)` is monotone nondecreasing on `(0, ∞)`, then
`Φ_{{y | 0 < ⟪y, ν⟫}, 0}(1) ≤ Φ_{E₀, x}(R)`. -/
public theorem csPhi_halfSpace_le_of_monotoneOn
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {E₀ : Set E} (hper : PaperLib.Geometry.MeasureTheory.HasLocallyFinitePerimeterOn volume ⊤ E₀)
    {x : E} (hx : x ∈ TauCeti.reducedBoundary volume ⊤ E₀)
    (hmono : MonotoneOn (csPhi s E₀ x) (Ioi 0))
    {ν : E} (hν : ‖ν‖ = 1) {R : ℝ} (hR : 0 < R) :
    csPhi s {y : E | 0 < ⟪y, ν⟫_ℝ} 0 1 ≤ csPhi s E₀ x R := by
  refine le_of_tendsto (caffarelli_roquejoffre_savin_blowup_phi_limit hs0 hs1 hper x hx hν) ?_
  filter_upwards [Ioo_mem_nhdsGT hR] with r hr using hmono hr.1 hR hr.2.le

/-- **Half-space monotonicity and blow-up base case** under standard Lean axioms: for every open
half-space `H = {y : E | 0 < ⟪y, ν⟫_ℝ}` and every boundary point `x` on the hyperplane
`{y : E | ⟪y, ν⟫_ℝ = 0}`, the functional `R ↦ Φ_{H, x}(R)` is monotone nondecreasing on `(0, ∞)`
and satisfies `lim_{R → 0⁺} Φ_{H, x}(R) = Φ_{H, 0}(1)` unconditionally. -/
public theorem monotoneOn_and_tendsto_csPhi_halfSpace
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (s : ℝ) {ν x : E} (hx : ⟪x, ν⟫_ℝ = 0) :
    MonotoneOn (csPhi s {y : E | 0 < ⟪y, ν⟫_ℝ} x) (Ioi 0) ∧
      Tendsto (csPhi s {y : E | 0 < ⟪y, ν⟫_ℝ} x) (𝓝[>] 0)
        (𝓝 (csPhi s {y : E | 0 < ⟪y, ν⟫_ℝ} 0 1)) :=
  ⟨monotoneOn_csPhi_halfSpace s ν hx, tendsto_csPhi_halfSpace_nhdsGT_zero s ν hx⟩

/-- **Sharpness of `x ∈ ∂*E₀` in `caffarelli_roquejoffre_savin_blowup_phi_limit`**: for `E₀ = ∅`
(which has locally finite perimeter everywhere, with `∂*∅ = ∅`), `Φ_{∅, x}(R) = 0` for all `R`, so
`Φ_{∅, x}(R)` cannot converge to any strictly positive constant `L > 0` as `R → 0⁺`. -/
public theorem not_tendsto_csPhi_empty_halfSpace_of_pos
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (s : ℝ) (x : E) {L : ℝ≥0∞} (hL : 0 < L) :
    PaperLib.Geometry.MeasureTheory.HasLocallyFinitePerimeterOn volume ⊤ (∅ : Set E) ∧
      ¬ Tendsto (csPhi s (∅ : Set E) x) (𝓝[>] 0) (𝓝 L) := by
  refine ⟨PaperLib.Geometry.MeasureTheory.HasLocallyFinitePerimeterOn.empty, fun ht ↦ ?_⟩
  have h0 : Tendsto (csPhi s (∅ : Set E) x) (𝓝[>] 0) (𝓝 0) :=
    (funext fun R ↦ csPhi_empty (E := E) s x R) ▸ tendsto_const_nhds
  exact hL.ne' (tendsto_nhds_unique ht h0)

end PublicTheorems

end PaperLib.Geometry.FractionalPerimeter
