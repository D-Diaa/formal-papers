module

public import PaperLib.Analysis.NonlinearKineticDecoupling.FluxConeStability

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Distribution.TestFunction.NormDuality

/-!
# Lucier Flux-Perturbation $L^1$ Stability and Locally Lipschitz 1D Well-Posedness

Establishes the finite-speed cone $L^1$ contraction, uniqueness, whole-line $L^1$ contraction,
$\mathrm{TVD}$ property, and $L^1$ time-Lipschitz bound for 1D scalar conservation laws with
locally Lipschitz flux, together with Lucier's sharp flux-perturbation $L^1$ stability estimate
and a concrete non-$C^1$ flux witness (`abs`) saturating Lucier's bound.

## Main declarations

- `kruzkov1D_cone_l1_contraction_locLip`, `kruzkov1D_uniqueness_ae_locLip`,
  `kruzkov1D_l1_contraction_locLip`, `kruzkov1D_totalVariationOn_le_locLip`,
  `kruzkov1D_time_l1_lipschitz_of_totalVariationOn`.
- `kruzkov1D_lucier_l1_stability`, `kruzkov1D_lucier_l1_stability_sameInit`.
- `exists_nonC1_lucier_l1_stability_witness`.
-/

public section

open scoped ContDiff ENNReal NNReal RealInnerProductSpace Distributions

namespace MeasureTheory

open TauCeti.PDE

/-! ### Section 1: Contraction, Uniqueness, $\mathrm{TVD}$, and Time Regularity -/

section WellPosednessConsequences

private lemma locallyIntegrable_euclid1 {v : ℝ → ℝ} (hv : LocallyIntegrable v volume) :
    LocallyIntegrable (fun x ↦ euclid1Equiv (v x)) volume := fun x ↦
  let ⟨U, hU, hi⟩ := hv x
  ⟨U, hU, euclid1Equiv.toContinuousLinearEquiv.toContinuousLinearMap.integrable_comp hi⟩

private lemma locallyIntegrable_abs_1d {v : ℝ → ℝ} (hv : LocallyIntegrable v volume) :
    LocallyIntegrable (fun x ↦ |v x|) volume := fun x ↦
  let ⟨U, hU, hi⟩ := hv x; ⟨U, hU, hi.abs⟩

private lemma eLpNorm_spatialShift_sub_euclid1_eq (h : ℝ) {v : ℝ → ℝ}
    (hv : LocallyIntegrable v volume) :
    eLpNorm (fun x ↦ spatialShift h (fun y ↦ euclid1Equiv (v y)) x - euclid1Equiv (v x)) 1
        volume = eLpNorm (fun x ↦ spatialShift h v x - v x) 1 volume :=
  eLpNorm_congr_norm_ae
    ((((locallyIntegrable_spatialShift_iff h (fun y ↦ euclid1Equiv (v y))).mpr
      (locallyIntegrable_euclid1 hv)).sub (locallyIntegrable_euclid1 hv)).aestronglyMeasurable)
    ((((locallyIntegrable_spatialShift_iff h v).mpr hv).sub hv).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x ↦ by
      simp only [spatialShift_apply, ← map_sub euclid1Equiv, euclid1Equiv.norm_map])

private lemma integral_deriv_smoothCompactTest_eq_zero {φ : ℝ × ℝ → ℝ}
    (hφ : IsSmoothCompactTestOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ) φ) :
    (∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ, deriv (fun t ↦ φ (t, p.2)) p.1 = 0) ∧
      ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ, deriv (fun x ↦ φ (p.1, x)) p.2 = 0 := by
  have h1 : ContDiff ℝ 1 φ := hφ.contDiff.of_le (by simp)
  have hK := hφ.hasCompactSupport.isCompact
  constructor
  · rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp ↦ by
      rw [deriv_fst_eq_fderiv h1 p,
        fderiv_eq_zero_of_notMem_tsupport fun hm ↦ hp (hφ.tsupport_subset hm)]; simp,
      Measure.volume_eq_prod, integral_prod_symm _
        (by rw [← Measure.volume_eq_prod]; exact integrable_deriv_t_smoothCompactTest hφ)]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    exact integral_deriv_eq_zero_of_hasCompactSupport (h1.comp (by fun_prop))
      (HasCompactSupport.of_support_subset_isCompact (hK.image continuous_fst)
        fun t ht ↦ ⟨(t, x), subset_tsupport φ ht, rfl⟩)
  · rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp ↦ by
      rw [deriv_snd_eq_fderiv h1 p,
        fderiv_eq_zero_of_notMem_tsupport fun hm ↦ hp (hφ.tsupport_subset hm)]; simp,
      Measure.volume_eq_prod, integral_prod _
        (by rw [← Measure.volume_eq_prod]; exact integrable_deriv_x_smoothCompactTest hφ)]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    exact integral_deriv_eq_zero_of_hasCompactSupport (h1.comp (by fun_prop))
      (HasCompactSupport.of_support_subset_isCompact (hK.image continuous_snd)
        fun x hx ↦ ⟨(t, x), subset_tsupport φ hx, rfl⟩)

private lemma ae_eq_zero_of_Icc_integral_nonpos {g : ℝ → ℝ} (hg_nn : ∀ x, 0 ≤ g x)
    (hg_loc : LocallyIntegrable g volume)
    (h0 : ∀ k : ℕ, ∫ x in Set.Icc (-(k + 1 : ℝ)) (k + 1 : ℝ), g x ≤ 0) :
    ∀ᵐ x ∂volume, g x = 0 := by
  have hk : ∀ k : ℕ, ∀ᵐ x ∂volume, x ∈ Set.Icc (-(k + 1 : ℝ)) (k + 1 : ℝ) → g x = 0 := fun k ↦ by
    have heq : ∫ x in Set.Icc (-(k + 1 : ℝ)) (k + 1 : ℝ), g x = 0 :=
      le_antisymm (h0 k) (integral_nonneg fun x ↦ hg_nn x)
    exact (ae_restrict_iff' measurableSet_Icc).mp ((integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall hg_nn) (hg_loc.integrableOn_isCompact isCompact_Icc)).mp heq)
  filter_upwards [ae_all_iff.mpr hk] with x hx
  exact hx ⌈|x|⌉₊ ⟨by linarith [neg_abs_le x, Nat.le_ceil |x|],
    by linarith [le_abs_self x, Nat.le_ceil |x|]⟩

private lemma tendsto_integral_abs_of_tendsto_eLpNorm {u : ℝ → ℝ → ℝ}
    (hu_loc : ∀ t ≥ 0, LocallyIntegrable (u t) volume) {K : Set ℝ} (hK : IsCompact K)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (htend : Filter.Tendsto (fun t ↦ eLpNorm (fun x ↦ u t x - u t₀ x) 1 (volume.restrict K))
      (nhdsWithin t₀ (Set.Ici 0)) (nhds 0)) :
    Filter.Tendsto (fun t ↦ ∫ x in K, |u t x - u t₀ x|) (nhdsWithin t₀ (Set.Ici 0)) (nhds 0) := by
  have htr : Filter.Tendsto
      (fun t ↦ (eLpNorm (fun x ↦ u t x - u t₀ x) 1 (volume.restrict K)).toReal)
      (nhdsWithin t₀ (Set.Ici 0)) (nhds 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend
  refine htr.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ ?_)
  have hi : IntegrableOn (fun x ↦ u t x - u t₀ x) K volume :=
    ((hu_loc t ht).integrableOn_isCompact hK).sub ((hu_loc t₀ ht₀).integrableOn_isCompact hK)
  dsimp only
  rw [eLpNorm_one_eq_lintegral_eNorm hi.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm hi,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
  simp only [Real.norm_eq_abs]

private lemma cone_slice_continuousOn {W : ℝ → ℝ → ℝ}
    (hW_loc : ∀ t ≥ 0, LocallyIntegrable (W t) volume)
    (hW_cont : ∀ K : Set ℝ, IsCompact K → ∀ t₀ ≥ 0,
      Filter.Tendsto (fun t ↦ ∫ x in K, |W t x - W t₀ x|) (nhdsWithin t₀ (Set.Ici 0)) (nhds 0))
    {ψ : ℝ × ℝ → ℝ} (hψ_cont : Continuous ψ)
    {R_supp : ℝ} (hψ_supp : ∀ t ≥ 0, ∀ x, R_supp < |x| → ψ (t, x) = 0) :
    ContinuousOn (fun t ↦ ∫ x : ℝ, W t x * ψ (t, x)) (Set.Ici 0) := by
  intro t₀ ht₀
  let K : Set ℝ := Metric.closedBall 0 (max R_supp 0)
  have hK_comp : IsCompact K := ProperSpace.isCompact_closedBall _ _
  have hψ_out : ∀ t ≥ 0, ∀ x ∉ K, W t x * ψ (t, x) = 0 := fun t ht x hx ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, not_le] at hx
    simp [hψ_supp t ht x (by linarith [le_max_left R_supp 0])]
  rw [Metric.continuousWithinAt_iff]; intro ε hε
  obtain ⟨Mψ, hMψ⟩ :=
    ((isCompact_Icc (a := (0 : ℝ)) (b := t₀ + 1)).prod hK_comp).exists_bound_of_continuousOn
      hψ_cont.continuousOn
  let Cψ : ℝ := max Mψ 0 + 1
  have hCψ_pos : 0 < Cψ := by positivity
  have huc := Metric.uniformContinuousOn_iff.mp
    (((isCompact_Icc (a := (0 : ℝ)) (b := t₀ + 1)).prod hK_comp).uniformContinuousOn_of_continuous
      hψ_cont.continuousOn)
  have hi_0 := (hW_loc t₀ ht₀).integrableOn_isCompact hK_comp
  let I₀ : ℝ := (∫ x in K, |W t₀ x|) + 1
  have hI₀_pos : 0 < I₀ :=
    add_pos_of_nonneg_of_pos (integral_nonneg fun _ ↦ abs_nonneg _) zero_lt_one
  obtain ⟨δ_ψ, hδ_ψ_pos, hδ_ψ⟩ := huc (ε / (2 * I₀)) (div_pos hε (by positivity))
  have hmem : {t | ∫ x in K, |W t x - W t₀ x| < ε / (2 * Cψ)} ∈ nhdsWithin t₀ (Set.Ici 0) :=
    (hW_cont K hK_comp t₀ ht₀).eventually (Iio_mem_nhds (div_pos hε (by positivity)))
  obtain ⟨δ_W, hδ_W_pos, hδ_W⟩ := Metric.mem_nhdsWithin_iff.mp hmem
  refine ⟨min δ_W (min δ_ψ 1), lt_min hδ_W_pos (lt_min hδ_ψ_pos zero_lt_one), fun t ht hdist ↦ ?_⟩
  have ht_W : ∫ x in K, |W t x - W t₀ x| < ε / (2 * Cψ) :=
    hδ_W ⟨Metric.mem_ball.mpr (hdist.trans_le (min_le_left _ _)), ht⟩
  have ht_le : t ≤ t₀ + 1 := by
    have h1 : |t - t₀| < 1 := by
      simpa [Real.dist_eq] using hdist.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    linarith [(abs_lt.mp h1).2]
  have ht_ψ : dist t t₀ < δ_ψ := hdist.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  rw [Real.dist_eq, ← setIntegral_eq_integral_of_forall_compl_eq_zero (hψ_out t ht),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (hψ_out t₀ ht₀)]
  have hi_t := (hW_loc t ht).integrableOn_isCompact hK_comp
  have hi_prod : ∀ s ∈ Set.Icc (0 : ℝ) (t₀ + 1), IntegrableOn (W s) K volume →
      IntegrableOn (fun x ↦ W s x * ψ (s, x)) K volume := fun s hs hi ↦
    Integrable.mono (hi.norm.const_mul Cψ) (hi.aestronglyMeasurable.mul
      ((hψ_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable))
      ((ae_restrict_mem measurableSet_closedBall).mono fun x hx ↦ by
        rw [norm_mul, Real.norm_of_nonneg (mul_nonneg hCψ_pos.le (norm_nonneg _)), mul_comm]
        exact mul_le_mul_of_nonneg_right
          ((hMψ (s, x) ⟨hs, hx⟩).trans (by dsimp only [Cψ]; linarith [le_max_left Mψ 0]))
          (norm_nonneg _))
  have hi_tp := hi_prod t ⟨ht, ht_le⟩ hi_t
  have hi_0p := hi_prod t₀ ⟨ht₀, by linarith⟩ hi_0
  rw [← integral_sub hi_tp hi_0p, ← Real.norm_eq_abs]
  have hi_diff : IntegrableOn (fun x ↦ |W t x - W t₀ x|) K volume := (hi_t.sub hi_0).abs
  have hbound : ∫ x in K, ‖W t x * ψ (t, x) - W t₀ x * ψ (t₀, x)‖ ≤
      Cψ * (∫ x in K, |W t x - W t₀ x|) + (ε / (2 * I₀)) * ∫ x in K, |W t₀ x| := by
    calc ∫ x in K, ‖W t x * ψ (t, x) - W t₀ x * ψ (t₀, x)‖
        ≤ ∫ x in K, (Cψ * |W t x - W t₀ x| + (ε / (2 * I₀)) * |W t₀ x|) := by
          refine setIntegral_mono_on (hi_tp.sub hi_0p).norm
            ((hi_diff.const_mul Cψ).add (hi_0.abs.const_mul (ε / (2 * I₀))))
            measurableSet_closedBall fun x hx ↦ ?_
          have hψt : |ψ (t, x)| ≤ Cψ :=
            (hMψ (t, x) ⟨⟨ht, ht_le⟩, hx⟩).trans (by dsimp only [Cψ]; linarith [le_max_left Mψ 0])
          have hψd : |ψ (t, x) - ψ (t₀, x)| ≤ ε / (2 * I₀) := by
            have hd := hδ_ψ (t, x) ⟨⟨ht, ht_le⟩, hx⟩ (t₀, x) ⟨⟨ht₀, by linarith⟩, hx⟩
              (by rw [Prod.dist_eq, dist_self]; exact max_lt ht_ψ hδ_ψ_pos)
            rw [Real.dist_eq] at hd; exact hd.le
          rw [show W t x * ψ (t, x) - W t₀ x * ψ (t₀, x) =
              (W t x - W t₀ x) * ψ (t, x) + W t₀ x * (ψ (t, x) - ψ (t₀, x)) by ring,
            Real.norm_eq_abs]
          exact (abs_add_le _ _).trans (add_le_add
            (by rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hψt (abs_nonneg _))
            (by rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hψd (abs_nonneg _)))
      _ = Cψ * (∫ x in K, |W t x - W t₀ x|) + (ε / (2 * I₀)) * ∫ x in K, |W t₀ x| := by
          rw [integral_add (hi_diff.const_mul Cψ) (hi_0.abs.const_mul _),
            integral_const_mul, integral_const_mul]
  have h1 : Cψ * (∫ x in K, |W t x - W t₀ x|) < ε / 2 :=
    (mul_lt_mul_of_pos_left ht_W hCψ_pos).trans_eq (by field_simp)
  have h2 : (ε / (2 * I₀)) * ∫ x in K, |W t₀ x| < ε / 2 :=
    (mul_lt_mul_of_pos_left (by dsimp only [I₀]; linarith : ∫ x in K, |W t₀ x| < I₀)
      (div_pos hε (by positivity))).trans_eq (by field_simp)
  exact (norm_integral_le_integral_norm _).trans_lt (by linarith)

private lemma ramp_kernel_avg_approx {α G : ℝ → ℝ} (hα_cd : ContDiff ℝ ∞ α)
    (hα_d_nn : ∀ s, 0 ≤ deriv α s) (hα0 : ∀ s ≤ 0, α s = 0) (hα1 : ∀ s ≥ 1, α s = 1)
    (hα_ts : tsupport (deriv α) ⊆ Set.Ioo (0 : ℝ) 1) (hG_cont : ContinuousOn G (Set.Ici 0))
    {a c₀ h η : ℝ} (ha : 0 ≤ a) (hh : 0 < h)
    (hosc : ∀ t ∈ Set.Icc a (a + h), |G t - c₀| ≤ η) :
    Integrable (fun t ↦ (h⁻¹ * deriv α ((t - a) / h)) * G t) volume ∧
      |(∫ t : ℝ, (h⁻¹ * deriv α ((t - a) / h)) * G t) - c₀| ≤ η := by
  have hα1_cd : ContDiff ℝ 1 α := hα_cd.of_le (by simp)
  let g : ℝ → ℝ := fun t ↦ h⁻¹ * deriv α ((t - a) / h)
  have hg_nn : ∀ t, 0 ≤ g t := fun _ ↦ mul_nonneg (inv_nonneg.mpr hh.le) (hα_d_nn _)
  have hg_cont : Continuous g := continuous_const.mul ((hα1_cd.continuous_deriv le_rfl).comp
    ((continuous_id.sub continuous_const).div_const h))
  have hg_out_oc : ∀ t ∉ Set.Ioc a (a + h), g t = 0 := fun t ht ↦
    mul_eq_zero_of_right _ (eq_zero_of_notMem_tsupport fun hm ↦ ht (by
      have hoo := hα_ts hm; rw [Set.mem_Ioo, lt_div_iff₀ hh, div_lt_iff₀ hh] at hoo
      exact ⟨by linarith, by linarith⟩))
  have hg_out : ∀ t ∉ Set.Icc a (a + h), g t = 0 := fun t ht ↦
    hg_out_oc t fun hm ↦ ht (Set.Ioc_subset_Icc_self hm)
  have hg_int : Integrable g volume := hg_cont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun t ht ↦
      Classical.byContradiction fun hnt ↦ Function.mem_support.mp ht (hg_out t hnt))
  have hg_one : ∫ t : ℝ, g t = 1 := by
    have hcomp : ∀ t : ℝ, HasDerivAt (fun s ↦ α ((s - a) / h)) (g t) t := fun t ↦ by
      have h1 : HasDerivAt (fun s ↦ (s - a) / h) (1 / h) t :=
        ((hasDerivAt_id t).sub_const a).div_const h
      simpa only [g, Function.comp_def, one_div, mul_comm] using
        (hα1_cd.differentiable one_ne_zero ((t - a) / h)).hasDerivAt.comp t h1
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hg_out_oc,
      ← intervalIntegral.integral_of_le (by linarith : a ≤ a + h),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hcomp t)
        (Continuous.intervalIntegrable (by fun_prop) a (a + h)),
      show (a + h - a) / h = 1 by field_simp; ring, show (a - a) / h = 0 by simp,
      hα1 1 le_rfl, hα0 0 le_rfl, sub_zero]
  have hgG_int : Integrable (fun t ↦ g t * G t) volume := by
    have hio : IntegrableOn (fun t ↦ g t * G t) (Set.Icc a (a + h)) volume :=
      (hg_cont.continuousOn.mul (hG_cont.mono fun t ht ↦
        Set.mem_Ici.mpr (by linarith [ht.1]))).integrableOn_compact isCompact_Icc
    rw [← integrable_indicator_iff measurableSet_Icc] at hio
    exact hio.congr (Filter.Eventually.of_forall fun t ↦ by
      by_cases ht : t ∈ Set.Icc a (a + h) <;>
        simp [Set.indicator_of_mem, Set.indicator_of_notMem, ht, hg_out])
  refine ⟨hgG_int, ?_⟩
  have hrew : (∫ t : ℝ, g t * G t) - c₀ = ∫ t : ℝ, g t * (G t - c₀) := by
    calc (∫ t : ℝ, g t * G t) - c₀
        = (∫ t : ℝ, g t * G t) - (∫ t : ℝ, g t) * c₀ := by rw [hg_one, one_mul]
      _ = (∫ t : ℝ, g t * G t) - ∫ t : ℝ, g t * c₀ := by rw [integral_mul_const]
      _ = ∫ t : ℝ, g t * (G t - c₀) := by
          rw [← integral_sub hgG_int (hg_int.mul_const _)]
          exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ (mul_sub _ _ _).symm)
  rw [hrew, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono (hgG_int.sub (hg_int.mul_const _) |>.congr
      (Filter.Eventually.of_forall fun _ ↦ (mul_sub _ _ _).symm)).norm
      (hg_int.mul_const η) fun t ↦ ?_).trans_eq (by rw [integral_mul_const, hg_one, one_mul]))
  dsimp only
  by_cases ht : t ∈ Set.Icc a (a + h)
  · rw [norm_mul, Real.norm_of_nonneg (hg_nn t), Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hosc t ht) (hg_nn t)
  · simp [hg_out t ht]

private lemma ae_abs_le_prod_locLip {f : ℝ → ℝ} (hf : LocallyLipschitz f) {u₀ : ℝ → ℝ}
    (hu₀ : MemLp u₀ ∞ volume) {u : ℝ → ℝ → ℝ} (hu : IsKruzkovEntropySolution1D f u₀ u) :
    ∀ᵐ p ∂volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ),
      |u p.1 p.2| ≤ (eLpNorm u₀ ∞ volume).toReal := by
  let D : Set (ℝ × ℝ) := Set.Ioi (0 : ℝ) ×ˢ Set.univ
  let C₀ := (eLpNorm u₀ ∞ volume).toReal
  let g := hu.memLp_top.aestronglyMeasurable.mk (Function.uncurry u)
  have hg_meas : Measurable g := hu.memLp_top.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hgu : Function.uncurry u =ᵐ[volume.restrict D] g :=
    hu.memLp_top.aestronglyMeasurable.ae_eq_mk
  have hprod_eq : (volume : Measure (ℝ × ℝ)).restrict D =
      (volume.restrict (Set.Ioi (0 : ℝ))).prod volume := by
    rw [Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ]
  have hgu_slice : ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)), ∀ᵐ x ∂volume, u t x = g (t, x) :=
    Measure.ae_ae_of_ae_prod (hprod_eq ▸ hgu)
  have hg_b : ∀ᵐ p ∂(volume.restrict (Set.Ioi (0 : ℝ))).prod volume, |g p| ≤ C₀ := by
    change ∀ᵐ p ∂(volume.restrict (Set.Ioi (0 : ℝ))).prod volume, (abs ∘ g) p ≤ C₀
    rw [Measure.ae_prod_iff_ae_ae
      (measurableSet_le (continuous_abs.measurable.comp hg_meas) measurable_const)]
    filter_upwards [hgu_slice, ae_restrict_mem measurableSet_Ioi] with t htx ht
    filter_upwards [htx, kruzkov1D_ae_abs_le_locLip hf hu₀ hu ht.le] with x hx1 hx2
    change |g (t, x)| ≤ C₀; rwa [← hx1]
  rw [← hprod_eq] at hg_b
  filter_upwards [hgu, hg_b] with p h1 h2
  change |Function.uncurry u p| ≤ C₀; rwa [h1]

/-- **Finite-speed cone $L^1$ contraction for locally Lipschitz 1D fluxes**. -/
theorem kruzkov1D_cone_l1_contraction_locLip {f : ℝ → ℝ} (hf : LocallyLipschitz f)
    {u₀ v₀ : ℝ → ℝ} (hu₀ : MemLp u₀ ∞ volume) (hv₀ : MemLp v₀ ∞ volume)
    {u v : ℝ → ℝ → ℝ} (hu : IsKruzkovEntropySolution1D f u₀ u)
    (hv : IsKruzkovEntropySolution1D f v₀ v) {L : ℝ≥0}
    (hf_lip : LipschitzOnWith L f
      (Set.Icc (-max (eLpNorm u₀ ∞ volume).toReal (eLpNorm v₀ ∞ volume).toReal)
        (max (eLpNorm u₀ ∞ volume).toReal (eLpNorm v₀ ∞ volume).toReal)))
    {T : ℝ} (hT : 0 ≤ T) {a b : ℝ} (hab : a ≤ b) :
    ∫ x in Set.Icc a b, |u T x - v T x| ≤
      ∫ x in Set.Icc (a - (L : ℝ) * T) (b + (L : ℝ) * T), |u₀ x - v₀ x| := by
  let B := max (eLpNorm u₀ ∞ volume).toReal (eLpNorm v₀ ∞ volume).toReal
  have hB : 0 ≤ B := ENNReal.toReal_nonneg.trans (le_max_left _ _)
  have hub : ∀ᵐ p ∂volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ), |u p.1 p.2| ≤ B :=
    (ae_abs_le_prod_locLip hf hu₀ hu).mono fun _ hp ↦ hp.trans (le_max_left _ _)
  have hvb : ∀ᵐ p ∂volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ), |v p.1 p.2| ≤ B :=
    (ae_abs_le_prod_locLip hf hv₀ hv).mono fun _ hp ↦ hp.trans (le_max_right _ _)
  have h0 : LipschitzOnWith 0 (fun s ↦ f s - f s) (Set.Icc (-B) B) := by simp [sub_self]
  simpa using kruzkov1D_twoFlux_cone_l1_bound hu hv hB hub hvb hf_lip h0 le_rfl hT (Or.inl rfl) hab

/-- **Almost-everywhere uniqueness for locally Lipschitz 1D fluxes** at every time $t \ge 0$. -/
theorem kruzkov1D_uniqueness_ae_locLip {f : ℝ → ℝ} (hf : LocallyLipschitz f) {u₀ : ℝ → ℝ}
    (hu₀ : MemLp u₀ ∞ volume) {u w : ℝ → ℝ → ℝ} (hu : IsKruzkovEntropySolution1D f u₀ u)
    (hw : IsKruzkovEntropySolution1D f u₀ w) {t : ℝ} (ht : 0 ≤ t) :
    w t =ᵐ[volume] u t := by
  obtain ⟨L, hf_lip⟩ := locallyLipschitz_exists_lipschitzOnWith_Icc hf
    (max (eLpNorm u₀ ∞ volume).toReal (eLpNorm u₀ ∞ volume).toReal)
  have hzero := ae_eq_zero_of_Icc_integral_nonpos (fun x ↦ abs_nonneg (w t x - u t x))
    (locallyIntegrable_abs_1d ((hw.locallyIntegrable ht).sub (hu.locallyIntegrable ht))) fun k ↦ by
      have hc := kruzkov1D_cone_l1_contraction_locLip hf hu₀ hu₀ hw hu hf_lip ht
        (by linarith : -(k + 1 : ℝ) ≤ (k + 1 : ℝ))
      simp only [sub_self, abs_zero, integral_zero] at hc; exact hc
  exact hzero.mono fun x hx ↦ sub_eq_zero.mp (abs_eq_zero.mp hx)

private lemma integrable_and_integral_abs_le_of_Icc_bound {h : ℝ → ℝ}
    (hh : LocallyIntegrable h volume) {C : ℝ} (hC : 0 ≤ C)
    (hbd : ∀ k : ℕ, ∫ x in Set.Icc (-(k + 1 : ℝ)) (k + 1 : ℝ), |h x| ≤ C) :
    Integrable h volume ∧ ∫ x, |h x| ≤ C := by
  let S : ℕ → Set ℝ := fun k ↦ Set.Icc (-(k + 1 : ℝ)) (k + 1 : ℝ)
  have hmono : Monotone S := fun i j hij x hx ↦ by
    have hcast : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hcover : (⋃ k : ℕ, S k) = Set.univ := Set.eq_univ_of_forall fun x ↦
    Set.mem_iUnion.mpr ⟨⌈|x|⌉₊, by linarith [neg_abs_le x, Nat.le_ceil |x|],
      by linarith [le_abs_self x, Nat.le_ceil |x|]⟩
  have hlint : ∫⁻ x : ℝ, ‖h x‖ₑ ≤ ENNReal.ofReal C := by
    rw [← Measure.restrict_univ (μ := volume), ← hcover,
      setLIntegral_iUnion_of_directed _ hmono.directed_le]
    refine iSup_le fun k ↦ ?_
    have hik : IntegrableOn h (S k) volume := hh.integrableOn_isCompact isCompact_Icc
    rw [← ofReal_integral_norm_eq_lintegral_eNorm hik]
    refine ENNReal.ofReal_le_ofReal ?_
    simp_rw [Real.norm_eq_abs]; exact hbd k
  have hint : Integrable h volume :=
    ⟨hh.aestronglyMeasurable, hlint.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hint, (ENNReal.ofReal_le_ofReal_iff hC).mp ?_⟩
  simpa [Real.norm_eq_abs] using (ofReal_integral_norm_eq_lintegral_eNorm hint).trans_le hlint

/-- **Whole-line $L^1$ contraction for locally Lipschitz 1D fluxes**. -/
theorem kruzkov1D_l1_contraction_locLip {f : ℝ → ℝ} (hf : LocallyLipschitz f)
    {u₀ v₀ : ℝ → ℝ} (hu₀ : MemLp u₀ ∞ volume) (hv₀ : MemLp v₀ ∞ volume)
    {u v : ℝ → ℝ → ℝ} (hu : IsKruzkovEntropySolution1D f u₀ u)
    (hv : IsKruzkovEntropySolution1D f v₀ v)
    (hint₀ : Integrable (fun x ↦ u₀ x - v₀ x) volume) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun x ↦ u t x - v t x) volume ∧
      ∫ x, |u t x - v t x| ≤ ∫ x, |u₀ x - v₀ x| := by
  obtain ⟨L, hf_lip⟩ := locallyLipschitz_exists_lipschitzOnWith_Icc hf
    (max (eLpNorm u₀ ∞ volume).toReal (eLpNorm v₀ ∞ volume).toReal)
  refine integrable_and_integral_abs_le_of_Icc_bound
    ((hu.locallyIntegrable ht).sub (hv.locallyIntegrable ht))
    (integral_nonneg fun _ ↦ abs_nonneg _) fun k ↦ ?_
  exact (kruzkov1D_cone_l1_contraction_locLip hf hu₀ hv₀ hu hv hf_lip ht
    (by linarith : -(k + 1 : ℝ) ≤ (k + 1 : ℝ))).trans
    (setIntegral_le_integral hint₀.abs (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _))

private lemma isKruzkovEntropySolution1D_spatialShift {f : ℝ → ℝ} (h : ℝ) {u₀ : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} (hu : IsKruzkovEntropySolution1D f u₀ u) :
    IsKruzkovEntropySolution1D f (spatialShift h u₀) (fun t ↦ spatialShift h (u t)) := by
  rw [isKruzkovEntropySolution1D_iff_euclid1] at hu ⊢
  have hsh := isKruzkovEntropySolution_spatialShift (euclid1Equiv h) hu
  have h0 : spatialShift (euclid1Equiv h) (u₀ ∘ euclid1Equiv.symm) =
      spatialShift h u₀ ∘ euclid1Equiv.symm := by
    ext x; simp only [Function.comp_apply, spatialShift_apply, map_sub,
      LinearIsometryEquiv.symm_apply_apply]
  have ht : (fun t ↦ spatialShift (euclid1Equiv h) (fun x ↦ u t (euclid1Equiv.symm x))) =
      fun t x ↦ spatialShift h (u t) (euclid1Equiv.symm x) := by
    ext t x; simp only [spatialShift_apply, map_sub, LinearIsometryEquiv.symm_apply_apply]
  rwa [h0, ht] at hsh

/-- **Total-variation diminishing ($\mathrm{TVD}$) property for locally Lipschitz 1D fluxes**. -/
theorem kruzkov1D_totalVariationOn_le_locLip {f : ℝ → ℝ} (hf : LocallyLipschitz f)
    {u₀ : ℝ → ℝ} (hu₀ : MemLp u₀ ∞ volume) {u : ℝ → ℝ → ℝ}
    (hu : IsKruzkovEntropySolution1D f u₀ u) {t : ℝ} (ht : 0 ≤ t) :
    TauCeti.totalVariationOn volume ⊤ (u t) ≤ TauCeti.totalVariationOn volume ⊤ u₀ := by
  by_cases htop : TauCeti.totalVariationOn volume ⊤ u₀ = ⊤
  · rw [htop]; exact le_top
  set V₀ : ℝ := (TauCeti.totalVariationOn volume ⊤ u₀).toReal
  have hV₀_nn : 0 ≤ V₀ := ENNReal.toReal_nonneg
  have hV₀_eq : ENNReal.ofReal V₀ = TauCeti.totalVariationOn volume ⊤ u₀ :=
    ENNReal.ofReal_toReal htop
  have hu₀_loc : LocallyIntegrable u₀ volume := hu₀.locallyIntegrable le_top
  rw [← hV₀_eq, ← distributionalTV_euclid1_eq_totalVariationOn (hu.locallyIntegrable ht),
    distributionalTV_eq_iSup (locallyIntegrable_euclid1 (hu.locallyIntegrable ht))]
  refine iSup_le fun h ↦ ?_
  have hh : 0 < (h : ℝ) := h.2
  rw [eLpNorm_spatialShift_sub_euclid1_eq (h : ℝ) (hu.locallyIntegrable ht)]
  have hsh0_mem : MemLp (spatialShift (h : ℝ) u₀) ∞ volume :=
    hu₀.comp_measurePreserving (measurePreserving_sub_right volume (h : ℝ))
  have htv_u0 : distributionalTV (fun x ↦ euclid1Equiv (u₀ x)) ≤ ENNReal.ofReal V₀ := by
    rw [distributionalTV_euclid1_eq_totalVariationOn hu₀_loc, hV₀_eq]
  have hel0 : eLpNorm (fun x ↦ spatialShift (h : ℝ) u₀ x - u₀ x) 1 volume ≤
      ENNReal.ofReal (V₀ * (h : ℝ)) := by
    rw [← eLpNorm_spatialShift_sub_euclid1_eq (h : ℝ) hu₀_loc]
    have h1 := eLpNorm_spatialShift_sub_le_of_distributionalTV_le hV₀_nn (h : ℝ)
      (locallyIntegrable_euclid1 hu₀_loc) htv_u0
    rwa [abs_of_pos hh] at h1
  have hint0 : Integrable (fun x ↦ spatialShift (h : ℝ) u₀ x - u₀ x) volume := by
    have hm := (((locallyIntegrable_spatialShift_iff (h : ℝ) u₀).mpr hu₀_loc).sub
      hu₀_loc).aestronglyMeasurable
    exact ⟨hm, (eLpNorm_one_eq_lintegral_eNorm hm ▸ hel0).trans_lt ENNReal.ofReal_lt_top⟩
  have hbd0 : ∫ x, |spatialShift (h : ℝ) u₀ x - u₀ x| ≤ V₀ * (h : ℝ) := by
    rw [eLpNorm_one_eq_lintegral_eNorm hint0.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hint0] at hel0
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
      (by simpa [Real.norm_eq_abs] using hel0)
  obtain ⟨hint_t, hbd_t⟩ := kruzkov1D_l1_contraction_locLip hf hsh0_mem hu₀
    (isKruzkovEntropySolution1D_spatialShift (h : ℝ) hu) hu hint0 ht
  have hel_t : eLpNorm (fun x ↦ spatialShift (h : ℝ) (u t) x - u t x) 1 volume ≤
      ENNReal.ofReal (V₀ * (h : ℝ)) := by
    rw [eLpNorm_one_eq_lintegral_eNorm hint_t.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hint_t]
    exact ENNReal.ofReal_le_ofReal (by simpa [Real.norm_eq_abs] using hbd_t.trans hbd0)
  calc (ENNReal.ofReal (h : ℝ))⁻¹ *
        eLpNorm (fun x ↦ spatialShift (h : ℝ) (u t) x - u t x) 1 volume
      ≤ (ENNReal.ofReal (h : ℝ))⁻¹ * ENNReal.ofReal (V₀ * (h : ℝ)) :=
        mul_le_mul_of_nonneg_left hel_t zero_le
    _ = ENNReal.ofReal V₀ := by
        rw [mul_comm V₀, ENNReal.ofReal_mul hh.le, ← mul_assoc,
          ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hh).ne' ENNReal.ofReal_ne_top, one_mul]

/-- **$L^1$ time-Lipschitz continuity for bounded-variation 1D Kružkov entropy solutions**:
if $f$ is globally $L$-Lipschitz and $w$ is a 1D Kružkov entropy solution with initial datum
$w_0 \in L^1(\mathbb{R}) \cap L^\infty(\mathbb{R})$ satisfying
$\mathrm{TV}_{\mathbb{R}}(w_0) \le V_0$, then
$\int_{\mathbb{R}} |w(t, x) - w(s, x)|\,dx \le L \, V_0 \, |t - s|$ for all $t, s \ge 0$. -/
theorem kruzkov1D_time_l1_lipschitz_of_totalVariationOn {f : ℝ → ℝ} {L : ℝ≥0}
    (hf_lip : LipschitzWith L f) {V₀ : ℝ} (hV₀ : 0 ≤ V₀) {w₀ : ℝ → ℝ}
    (hw₀ : MemLp w₀ ∞ volume) (hw₀_int : Integrable w₀ volume)
    (htv₀ : TauCeti.totalVariationOn volume ⊤ w₀ ≤ ENNReal.ofReal V₀)
    {w : ℝ → ℝ → ℝ} (hw_sol : IsKruzkovEntropySolution1D f w₀ w)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    ∫ x, |w t x - w s x| ≤ (L : ℝ) * V₀ * |t - s| := by
  wlog hst : s ≤ t generalizing t s
  · rw [abs_sub_comm]; simp_rw [abs_sub_comm (w t _)]
    exact this hs ht (le_of_not_ge hst)
  rcases eq_or_lt_of_le hst with rfl | hst_lt
  · simp
  rw [abs_of_pos (sub_pos.mpr hst_lt)]
  let D : Set (ℝ × ℝ) := Set.Ioi (0 : ℝ) ×ˢ Set.univ
  let B : ℝ := (eLpNorm w₀ ∞ volume).toReal
  have hB : 0 ≤ B := ENNReal.toReal_nonneg
  have hw_m_prod := hw_sol.memLp_top.aestronglyMeasurable
  have hw_bdd_slice : ∀ τ ≥ 0, ∀ᵐ x ∂volume, |w τ x| ≤ B := fun _ hτ ↦
    kruzkov1D_ae_abs_le_locLip hf_lip.locallyLipschitz hw₀ hw_sol hτ
  have hw_bdd_prod : ∀ᵐ p ∂volume.restrict D, |w p.1 p.2| ≤ B :=
    ae_abs_le_prod_locLip hf_lip.locallyLipschitz hw₀ hw_sol
  have hw_int : ∀ τ ≥ 0, Integrable (w τ) volume := fun τ hτ ↦ by
    obtain ⟨hi, _⟩ := kruzkov1D_l1_contraction_locLip hf_lip.locallyLipschitz hw₀
      (memLp_top_const (0 : ℝ)) hw_sol (isKruzkovEntropySolution1D_const f 0)
      (by simpa using hw₀_int) hτ
    simpa using hi
  have hfw_loc : ∀ τ ≥ 0, LocallyIntegrable (f ∘ w τ) volume := fun τ hτ ↦
    (memLp_top_of_bound
      (hf_lip.continuous.comp_aestronglyMeasurable
        (hw_sol.locallyIntegrable hτ).aestronglyMeasurable)
      (|f 0| + (L : ℝ) * B) ((hw_bdd_slice τ hτ).mono fun x hx ↦ by
        rw [Real.norm_eq_abs]
        have hd := hf_lip.dist_le_mul (w τ x) 0
        rw [Real.dist_eq, Real.dist_eq, sub_zero] at hd
        have h1 : |f (w τ x)| ≤ |f 0| + |f (w τ x) - f 0| := by
          simpa using abs_add_le (f 0) (f (w τ x) - f 0)
        linarith [mul_le_mul_of_nonneg_left hx (NNReal.coe_nonneg L)])).locallyIntegrable le_top
  have htv_fw : ∀ τ ≥ 0,
      TauCeti.totalVariationOn volume ⊤ (f ∘ w τ) ≤ ENNReal.ofReal ((L : ℝ) * V₀) := fun τ hτ ↦ by
    rw [← distributionalTV_euclid1_eq_totalVariationOn (hfw_loc τ hτ),
      distributionalTV_eq_iSup (locallyIntegrable_euclid1 (hfw_loc τ hτ))]
    refine iSup_le fun h ↦ ?_
    have hh : 0 < (h : ℝ) := h.2
    rw [eLpNorm_spatialShift_sub_euclid1_eq (h : ℝ) (hfw_loc τ hτ)]
    have htv_wτ : distributionalTV (fun x ↦ euclid1Equiv (w τ x)) ≤ ENNReal.ofReal V₀ := by
      rw [distributionalTV_euclid1_eq_totalVariationOn (hw_sol.locallyIntegrable hτ)]
      exact (kruzkov1D_totalVariationOn_le_locLip hf_lip.locallyLipschitz hw₀ hw_sol hτ).trans htv₀
    have hel_w : eLpNorm (fun x ↦ spatialShift (h : ℝ) (w τ) x - w τ x) 1 volume ≤
        ENNReal.ofReal (V₀ * (h : ℝ)) := by
      rw [← eLpNorm_spatialShift_sub_euclid1_eq (h : ℝ) (hw_sol.locallyIntegrable hτ)]
      have h1 := eLpNorm_spatialShift_sub_le_of_distributionalTV_le hV₀ (h : ℝ)
        (locallyIntegrable_euclid1 (hw_sol.locallyIntegrable hτ)) htv_wτ
      rwa [abs_of_pos hh] at h1
    have hfw_m := (((locallyIntegrable_spatialShift_iff (h : ℝ) (f ∘ w τ)).mpr (hfw_loc τ hτ)).sub
      (hfw_loc τ hτ)).aestronglyMeasurable
    have hw_m := (((locallyIntegrable_spatialShift_iff (h : ℝ) (w τ)).mpr
      (hw_sol.locallyIntegrable hτ)).sub (hw_sol.locallyIntegrable hτ)).aestronglyMeasurable
    have hel_fw : eLpNorm (fun x ↦ spatialShift (h : ℝ) (f ∘ w τ) x - (f ∘ w τ) x) 1 volume ≤
        ENNReal.ofReal ((L : ℝ) * V₀ * (h : ℝ)) := by
      rw [show (fun x ↦ spatialShift (h : ℝ) (f ∘ w τ) x - (f ∘ w τ) x) =
        spatialShift (h : ℝ) (f ∘ w τ) - f ∘ w τ from rfl, eLpNorm_one_eq_lintegral_eNorm hfw_m]
      have hpt : ∀ x, ‖spatialShift (h : ℝ) (f ∘ w τ) x - (f ∘ w τ) x‖ₑ ≤
          ENNReal.ofReal (L : ℝ) * ‖spatialShift (h : ℝ) (w τ) x - w τ x‖ₑ := fun x ↦ by
        simp only [spatialShift_apply, Function.comp_apply, Real.eNorm_eq_ofReal_abs,
          ← ENNReal.ofReal_mul (NNReal.coe_nonneg L)]
        exact ENNReal.ofReal_le_ofReal (by
          simpa only [Real.dist_eq] using hf_lip.dist_le_mul (w τ (x - (h : ℝ))) (w τ x))
      calc ∫⁻ x : ℝ, ‖(spatialShift (h : ℝ) (f ∘ w τ) - f ∘ w τ) x‖ₑ
          ≤ ∫⁻ x : ℝ, ENNReal.ofReal (L : ℝ) * ‖spatialShift (h : ℝ) (w τ) x - w τ x‖ₑ :=
            lintegral_mono hpt
        _ = ENNReal.ofReal (L : ℝ) *
              eLpNorm (fun x ↦ spatialShift (h : ℝ) (w τ) x - w τ x) 1 volume := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              show (fun x ↦ spatialShift (h : ℝ) (w τ) x - w τ x) =
                spatialShift (h : ℝ) (w τ) - w τ from rfl, eLpNorm_one_eq_lintegral_eNorm hw_m]; rfl
        _ ≤ ENNReal.ofReal (L : ℝ) * ENNReal.ofReal (V₀ * (h : ℝ)) :=
            mul_le_mul_of_nonneg_left hel_w zero_le
        _ = ENNReal.ofReal ((L : ℝ) * V₀ * (h : ℝ)) := by
            rw [← ENNReal.ofReal_mul (NNReal.coe_nonneg L), mul_assoc]
    calc (ENNReal.ofReal (h : ℝ))⁻¹ *
          eLpNorm (fun x ↦ spatialShift (h : ℝ) (f ∘ w τ) x - (f ∘ w τ) x) 1 volume
        ≤ (ENNReal.ofReal (h : ℝ))⁻¹ * ENNReal.ofReal ((L : ℝ) * V₀ * (h : ℝ)) :=
          mul_le_mul_of_nonneg_left hel_fw zero_le
      _ = ENNReal.ofReal ((L : ℝ) * V₀) := by
          rw [mul_comm ((L : ℝ) * V₀), ENNReal.ofReal_mul hh.le, ← mul_assoc,
            ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hh).ne' ENNReal.ofReal_ne_top, one_mul]
  have hcons : ∀ φ : ℝ × ℝ → ℝ, IsNonnegSmoothCompactTestOn D φ →
      ∫ p in D, (w p.1 p.2 * deriv (fun τ ↦ φ (τ, p.2)) p.1 +
        f (w p.1 p.2) * deriv (fun x ↦ φ (p.1, x)) p.2) = 0 := fun φ hφ ↦ by
    have hφ_sm := hφ.isSmoothCompactTestOn
    obtain ⟨h0t, h0x⟩ := integral_deriv_smoothCompactTest_eq_zero hφ_sm
    have hd_t := (integrable_deriv_t_smoothCompactTest hφ_sm).integrableOn (s := D)
    have hd_x := (integrable_deriv_x_smoothCompactTest hφ_sm).integrableOn (s := D)
    have hi_w : IntegrableOn (fun p ↦ w p.1 p.2 * deriv (fun τ ↦ φ (τ, p.2)) p.1) D volume :=
      Integrable.mono (hd_t.norm.const_mul B)
        (hw_m_prod.mul hd_t.aestronglyMeasurable) (hw_bdd_prod.mono fun p hp ↦ by
          change ‖w p.1 p.2 * deriv (fun τ ↦ φ (τ, p.2)) p.1‖ ≤
            ‖B * ‖deriv (fun τ ↦ φ (τ, p.2)) p.1‖‖
          rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (mul_nonneg hB (norm_nonneg _))]
          exact mul_le_mul_of_nonneg_right hp (norm_nonneg _))
    have hi_fw : IntegrableOn (fun p ↦ f (w p.1 p.2) * deriv (fun x ↦ φ (p.1, x)) p.2) D
        volume :=
      Integrable.mono (hd_x.norm.const_mul (|f 0| + (L : ℝ) * B))
        ((hf_lip.continuous.comp_aestronglyMeasurable hw_m_prod).mul hd_x.aestronglyMeasurable)
        (hw_bdd_prod.mono fun p hp ↦ by
          change ‖f (w p.1 p.2) * deriv (fun x ↦ φ (p.1, x)) p.2‖ ≤
            ‖(|f 0| + (L : ℝ) * B) * ‖deriv (fun x ↦ φ (p.1, x)) p.2‖‖
          have hd := hf_lip.dist_le_mul (w p.1 p.2) 0
          rw [Real.dist_eq, Real.dist_eq, sub_zero] at hd
          have hadd : |f (w p.1 p.2)| ≤ |f 0| + |f (w p.1 p.2) - f 0| := by
            simpa using abs_add_le (f 0) (f (w p.1 p.2) - f 0)
          have hfb : |f (w p.1 p.2)| ≤ |f 0| + (L : ℝ) * B := by
            linarith [mul_le_mul_of_nonneg_left hp (NNReal.coe_nonneg L)]
          rw [norm_mul, Real.norm_eq_abs,
            Real.norm_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _))]
          exact mul_le_mul_of_nonneg_right hfb (norm_nonneg _))
    have hi_sum : IntegrableOn (fun p ↦ w p.1 p.2 * deriv (fun τ ↦ φ (τ, p.2)) p.1 +
        f (w p.1 p.2) * deriv (fun x ↦ φ (p.1, x)) p.2) D volume := hi_w.add hi_fw
    refine le_antisymm ?_ ?_
    · have he := hw_sol.satisfiesKruzkovEntropy1DOn.entropy_ineq (B + 1) hφ
      dsimp only [Function.uncurry] at he
      have hcongr : (∫ p in D, (|w p.1 p.2 - (B + 1)| * deriv (fun τ ↦ φ (τ, p.2)) p.1 +
            kruzkovFlux f (B + 1) (w p.1 p.2) * deriv (fun x ↦ φ (p.1, x)) p.2)) =
          ∫ p in D, (((B + 1) * deriv (fun τ ↦ φ (τ, p.2)) p.1 +
            f (B + 1) * deriv (fun x ↦ φ (p.1, x)) p.2) -
            (w p.1 p.2 * deriv (fun τ ↦ φ (τ, p.2)) p.1 +
              f (w p.1 p.2) * deriv (fun x ↦ φ (p.1, x)) p.2)) :=
        integral_congr_ae (hw_bdd_prod.mono fun p hp ↦ by
          have hlt : w p.1 p.2 < B + 1 := by linarith [(abs_le.mp hp).2]
          dsimp only
          rw [abs_of_neg (sub_neg.mpr hlt), kruzkovFlux_apply]
          simp only [not_le.mpr hlt, ↓reduceIte]; ring)
      have hc_int : IntegrableOn (fun p ↦ (B + 1) * deriv (fun τ ↦ φ (τ, p.2)) p.1 +
          f (B + 1) * deriv (fun x ↦ φ (p.1, x)) p.2) D volume :=
        (hd_t.const_mul _).add (hd_x.const_mul _)
      rw [hcongr, integral_sub hc_int hi_sum,
        integral_add (hd_t.const_mul _) (hd_x.const_mul _),
        integral_const_mul, integral_const_mul, h0t, h0x] at he
      linarith
    · have he := hw_sol.satisfiesKruzkovEntropy1DOn.entropy_ineq (-(B + 1)) hφ
      dsimp only [Function.uncurry] at he
      have hcongr : (∫ p in D, (|w p.1 p.2 - -(B + 1)| * deriv (fun τ ↦ φ (τ, p.2)) p.1 +
            kruzkovFlux f (-(B + 1)) (w p.1 p.2) * deriv (fun x ↦ φ (p.1, x)) p.2)) =
          ∫ p in D, ((w p.1 p.2 * deriv (fun τ ↦ φ (τ, p.2)) p.1 +
              f (w p.1 p.2) * deriv (fun x ↦ φ (p.1, x)) p.2) +
            ((B + 1) * deriv (fun τ ↦ φ (τ, p.2)) p.1 -
              f (-(B + 1)) * deriv (fun x ↦ φ (p.1, x)) p.2)) :=
        integral_congr_ae (hw_bdd_prod.mono fun p hp ↦ by
          have hgt : -(B + 1) < w p.1 p.2 := by linarith [(abs_le.mp hp).1]
          dsimp only
          rw [abs_of_pos (sub_pos.mpr hgt), kruzkovFlux_apply]
          simp only [hgt.le, ↓reduceIte]; ring)
      have hc_int : IntegrableOn (fun p ↦ (B + 1) * deriv (fun τ ↦ φ (τ, p.2)) p.1 -
          f (-(B + 1)) * deriv (fun x ↦ φ (p.1, x)) p.2) D volume :=
        (hd_t.const_mul _).sub (hd_x.const_mul _)
      rw [hcongr, integral_add hi_sum hc_int,
        integral_sub (hd_t.const_mul _) (hd_x.const_mul _),
        integral_const_mul, integral_const_mul, h0t, h0x] at he
      linarith
  have hpair : ∀ ψ : 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℝ), (∀ x, ‖ψ x‖ ≤ 1) →
      ∫ x : ℝ, (w t x - w s x) * ψ x ≤ (L : ℝ) * V₀ * (t - s) := fun ψ hψ_norm ↦ by
    obtain ⟨R_ψ, hR_ψ⟩ := ψ.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : ℝ)
    let R₁ : ℝ := max R_ψ 1
    let b : ContDiffBump (0 : ℝ) := ⟨R₁, R₁ + 1, by positivity, by linarith⟩
    let ψ₁ : ℝ → ℝ := fun x ↦ ψ x + b x
    let ψ₂ : ℝ → ℝ := fun x ↦ b x
    have hψ_cd : ContDiff ℝ ∞ (ψ : ℝ → ℝ) := ψ.contDiff
    have hb_cd : ContDiff ℝ ∞ ψ₂ := b.contDiff
    have hψ₁_cd : ContDiff ℝ ∞ ψ₁ := hψ_cd.add hb_cd
    have hψ₁_nn : ∀ x, 0 ≤ ψ₁ x := fun x ↦ by
      by_cases hx : x ∈ tsupport (ψ : ℝ → ℝ)
      · have hb1 : b x = 1 := b.one_of_mem_closedBall
          (Metric.closedBall_subset_closedBall (le_max_left _ _) (hR_ψ hx))
        have hn : |ψ x| ≤ 1 := by simpa [Real.norm_eq_abs] using hψ_norm x
        dsimp only [ψ₁]; linarith [(abs_le.mp hn).1]
      · dsimp only [ψ₁]; rw [image_eq_zero_of_notMem_tsupport hx, zero_add]; exact b.nonneg
    have hsupp_R : ∀ x, R₁ + 1 < |x| → ψ x = 0 ∧ b x = 0 := fun x hx ↦ by
      have hnb : x ∉ Metric.closedBall (0 : ℝ) (R₁ + 1) := by
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]; linarith
      refine ⟨image_eq_zero_of_notMem_tsupport fun hm ↦ hnb
        (Metric.closedBall_subset_closedBall (by dsimp only [R₁]; linarith [le_max_left R_ψ 1])
          (hR_ψ hm)),
        image_eq_zero_of_notMem_tsupport fun hm ↦ hnb (b.tsupport_eq ▸ hm)⟩
    let G : ℝ → ℝ := fun τ ↦ ∫ x : ℝ, w τ x * ψ x
    have hG_cont : ContinuousOn G (Set.Ici 0) :=
      cone_slice_continuousOn (fun τ hτ ↦ hw_sol.locallyIntegrable hτ)
        (fun K hK t₀ ht₀ ↦ tendsto_integral_abs_of_tendsto_eLpNorm
          (fun τ hτ ↦ hw_sol.locallyIntegrable hτ) hK ht₀ (hw_sol.tendsto_l1 hK ht₀))
        (hψ_cd.continuous.comp continuous_snd) fun _ _ x hx ↦ (hsupp_R x hx).1
    have hGt_sub_Gs : G t - G s = ∫ x : ℝ, (w t x - w s x) * ψ x := by
      have hi_τ : ∀ τ ≥ 0, Integrable (fun x ↦ w τ x * ψ x) volume := fun τ hτ ↦
        (TestFunction.integrable_smul ψ ((hw_sol.locallyIntegrable hτ).locallyIntegrableOn _)).congr
          (Filter.Eventually.of_forall fun x ↦ by dsimp only; rw [smul_eq_mul, mul_comm])
      dsimp only [G]; rw [← integral_sub (hi_τ t ht) (hi_τ s hs)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ (sub_mul _ _ _).symm)
    rw [← hGt_sub_Gs]
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    obtain ⟨α, hα_cd, hα_d_nn, hα0, hα1, hα_01, hα_ts⟩ := exists_smooth_ramp
    have hα1_cd : ContDiff ℝ 1 α := hα_cd.of_le (by simp)
    have hα_mono : Monotone α :=
      monotone_of_deriv_nonneg (hα1_cd.differentiable one_ne_zero) hα_d_nn
    obtain ⟨h₁, hh₁_pos, hh₁⟩ :=
      (Metric.continuousWithinAt_iff.mp (hG_cont s hs)) (η / 3) (by positivity)
    obtain ⟨h₂, hh₂_pos, hh₂⟩ :=
      (Metric.continuousWithinAt_iff.mp (hG_cont t ht)) (η / 3) (by positivity)
    let h : ℝ := min (min ((t - s) / 4) (η / (3 * ((L : ℝ) * V₀ + 1)))) (min (h₁ / 3) (h₂ / 3))
    have hh_pos : 0 < h := lt_min (lt_min (by positivity) (by positivity))
      (lt_min (by positivity) (by positivity))
    have hh_ts : h ≤ (t - s) / 4 := (min_le_left _ _).trans (min_le_left _ _)
    have hh_LV : (L : ℝ) * V₀ * h ≤ η / 3 := by
      have h1 : h ≤ η / (3 * ((L : ℝ) * V₀ + 1)) := (min_le_left _ _).trans (min_le_right _ _)
      have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (NNReal.coe_nonneg L) hV₀)
      have hden : 0 < 3 * ((L : ℝ) * V₀ + 1) := by positivity
      refine h2.trans ?_
      rw [mul_div_assoc', div_le_div_iff₀ hden zero_lt_three]
      nlinarith [mul_nonneg (NNReal.coe_nonneg L) hV₀]
    have hh_h₁ : 2 * h < h₁ := by
      linarith [show h ≤ h₁ / 3 from (min_le_right _ _).trans (min_le_left _ _)]
    have hh_h₂ : 2 * h < h₂ := by
      linarith [show h ≤ h₂ / 3 from (min_le_right _ _).trans (min_le_right _ _)]
    let χ : ℝ → ℝ := fun τ ↦ α ((τ - (s + h)) / h) - α ((τ - (t + h)) / h)
    have hχ_cd : ContDiff ℝ ∞ χ :=
      (hα_cd.comp ((contDiff_id.sub contDiff_const).div_const h)).sub
        (hα_cd.comp ((contDiff_id.sub contDiff_const).div_const h))
    have hχ1_cd : ContDiff ℝ 1 χ := hχ_cd.of_le (by simp)
    have hχ_nn : ∀ τ, 0 ≤ χ τ := fun τ ↦
      sub_nonneg.mpr (hα_mono (div_le_div_of_nonneg_right (by linarith) hh_pos.le))
    have hχ_le1 : ∀ τ, χ τ ≤ 1 := fun τ ↦ by
      dsimp only [χ]; linarith [(hα_01 ((τ - (s + h)) / h)).2, (hα_01 ((τ - (t + h)) / h)).1]
    have hχ_zero : ∀ τ ∉ Set.Icc (s + h) (t + 2 * h), χ τ = 0 := fun τ hτ ↦ by
      simp only [Set.mem_Icc, not_and_or, not_le] at hτ
      rcases hτ with hlt | hgt
      · dsimp only [χ]
        rw [hα0 _ (div_nonpos_of_nonpos_of_nonneg (by linarith) hh_pos.le),
          hα0 _ (div_nonpos_of_nonpos_of_nonneg (by linarith) hh_pos.le), sub_self]
      · dsimp only [χ]
        rw [hα1 _ ((one_le_div hh_pos).mpr (by linarith)),
          hα1 _ ((one_le_div hh_pos).mpr (by linarith)), sub_self]
    have hχ_deriv : ∀ τ, deriv χ τ =
        h⁻¹ * deriv α ((τ - (s + h)) / h) - h⁻¹ * deriv α ((τ - (t + h)) / h) := fun τ ↦ by
      have hd : ∀ a₀, HasDerivAt (fun r ↦ α ((r - a₀) / h))
          (h⁻¹ * deriv α ((τ - a₀) / h)) τ := fun a₀ ↦ by
        have h1 : HasDerivAt (fun r ↦ (r - a₀) / h) (1 / h) τ :=
          ((hasDerivAt_id τ).sub_const a₀).div_const h
        simpa only [Function.comp_def, one_div, mul_comm] using
          (hα1_cd.differentiable one_ne_zero ((τ - a₀) / h)).hasDerivAt.comp τ h1
      exact ((hd (s + h)).sub (hd (t + h))).deriv
    have hχd_zero : ∀ τ ∉ Set.Icc (s + h) (t + 2 * h), deriv χ τ = 0 := fun τ hτ ↦
      deriv_eq_zero_of_notMem_tsupport fun hm ↦ hτ
        (closure_minimal (fun r hr ↦ Classical.byContradiction fun hnr ↦
          Function.mem_support.mp hr (hχ_zero r hnr)) isClosed_Icc hm)
    let Kφ : Set (ℝ × ℝ) := Set.Icc (s + h) (t + 2 * h) ×ˢ Metric.closedBall 0 (R₁ + 1)
    have hKφ_comp : IsCompact Kφ := isCompact_Icc.prod (ProperSpace.isCompact_closedBall _ _)
    have htest_mk : ∀ (θ : ℝ → ℝ), ContDiff ℝ ∞ θ → (∀ x, 0 ≤ θ x) →
        (∀ x, R₁ + 1 < |x| → θ x = 0) →
        IsNonnegSmoothCompactTestOn D (fun p ↦ χ p.1 * θ p.2) :=
      fun θ hθ_cd hθ_nn hθ_out ↦ by
        have hts : tsupport (fun p : ℝ × ℝ ↦ χ p.1 * θ p.2) ⊆ Kφ :=
          closure_minimal (fun p hp ↦ ⟨Classical.byContradiction fun hnt ↦
              Function.mem_support.mp hp (by simp [hχ_zero p.1 hnt]),
            Classical.byContradiction fun hnx ↦ Function.mem_support.mp hp (by
              rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, not_le] at hnx
              simp [hθ_out p.2 hnx])⟩) hKφ_comp.isClosed
        exact ⟨⟨(hχ_cd.comp contDiff_fst).mul (hθ_cd.comp contDiff_snd),
          HasCompactSupport.of_support_subset_isCompact hKφ_comp (subset_tsupport _ |>.trans hts),
          fun p hp ↦ ⟨Set.mem_Ioi.mpr (by linarith [hs, hh_pos, (hts hp).1.1]), trivial⟩⟩,
          fun p ↦ mul_nonneg (hχ_nn p.1) (hθ_nn p.2)⟩
    have hc1 := hcons _ (htest_mk ψ₁ hψ₁_cd hψ₁_nn fun x hx ↦ by
      dsimp only [ψ₁]; rw [(hsupp_R x hx).1, (hsupp_R x hx).2, add_zero])
    have hc2 := hcons _ (htest_mk ψ₂ hb_cd (fun _ ↦ b.nonneg) fun x hx ↦ (hsupp_R x hx).2)
    have hderiv_prod : ∀ (θ : ℝ → ℝ), ContDiff ℝ ∞ θ → ∀ p : ℝ × ℝ,
        deriv (fun τ ↦ χ τ * θ p.2) p.1 = deriv χ p.1 * θ p.2 ∧
          deriv (fun x ↦ χ p.1 * θ x) p.2 = χ p.1 * deriv θ p.2 := fun θ hθ p ↦
      ⟨(((hχ1_cd.differentiable one_ne_zero p.1).hasDerivAt).mul_const (θ p.2)).deriv,
        ((((hθ.of_le (by simp)).differentiable one_ne_zero p.2).hasDerivAt).const_mul
          (χ p.1)).deriv⟩
    let i_ψ : ℝ × ℝ → ℝ := fun p ↦ w p.1 p.2 * (deriv χ p.1 * ψ p.2) +
      f (w p.1 p.2) * (χ p.1 * deriv (ψ : ℝ → ℝ) p.2)
    have hi_term : ∀ (θ : ℝ → ℝ), ContDiff ℝ ∞ θ → (∀ x, R₁ + 1 < |x| → θ x = 0) →
        IntegrableOn (fun p : ℝ × ℝ ↦ w p.1 p.2 * (deriv χ p.1 * θ p.2) +
          f (w p.1 p.2) * (χ p.1 * deriv θ p.2)) D volume := fun θ hθ hθ_out ↦ by
      have hθ1 : ContDiff ℝ 1 θ := hθ.of_le (by simp)
      have hθd_out : ∀ x, R₁ + 1 < |x| → deriv θ x = 0 := fun x hx ↦
        deriv_eq_zero_of_notMem_tsupport fun hm ↦ (lt_irrefl (R₁ + 1)) (hx.trans_le (by
          have := closure_minimal (fun y hy ↦ Classical.byContradiction fun hny ↦
            Function.mem_support.mp hy (by
              rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, not_le] at hny
              exact hθ_out y hny)) Metric.isClosed_closedBall hm
          simpa [Metric.mem_closedBall, Real.dist_eq] using this))
      have hcs1 : HasCompactSupport (fun p : ℝ × ℝ ↦ deriv χ p.1 * θ p.2) :=
        HasCompactSupport.of_support_subset_isCompact hKφ_comp fun p hp ↦
          ⟨Classical.byContradiction fun ht' ↦
              Function.mem_support.mp hp (by simp [hχd_zero _ ht']),
            Classical.byContradiction fun hx' ↦ Function.mem_support.mp hp (by
              rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, not_le] at hx'
              simp [hθ_out _ hx'])⟩
      have hcs2 : HasCompactSupport (fun p : ℝ × ℝ ↦ χ p.1 * deriv θ p.2) :=
        HasCompactSupport.of_support_subset_isCompact hKφ_comp fun p hp ↦
          ⟨Classical.byContradiction fun ht' ↦ Function.mem_support.mp hp (by simp [hχ_zero _ ht']),
            Classical.byContradiction fun hx' ↦ Function.mem_support.mp hp (by
              rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, not_le] at hx'
              simp [hθd_out _ hx'])⟩
      have hd1 := ((((hχ1_cd.continuous_deriv le_rfl).comp continuous_fst).mul
        (hθ.continuous.comp continuous_snd)).integrable_of_hasCompactSupport (μ := volume)
          hcs1).integrableOn (s := D)
      have hd2 := (((hχ_cd.continuous.comp continuous_fst).mul
        ((hθ1.continuous_deriv le_rfl).comp continuous_snd)).integrable_of_hasCompactSupport
          (μ := volume) hcs2).integrableOn (s := D)
      refine (Integrable.mono (hd1.norm.const_mul B)
        (hw_m_prod.mul hd1.aestronglyMeasurable) (hw_bdd_prod.mono fun p hp ↦ ?_)).add
        (Integrable.mono (hd2.norm.const_mul (|f 0| + (L : ℝ) * B))
          ((hf_lip.continuous.comp_aestronglyMeasurable hw_m_prod).mul hd2.aestronglyMeasurable)
          (hw_bdd_prod.mono fun p hp ↦ ?_))
      · change ‖w p.1 p.2 * (deriv χ p.1 * θ p.2)‖ ≤ ‖B * ‖deriv χ p.1 * θ p.2‖‖
        rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (mul_nonneg hB (norm_nonneg _))]
        exact mul_le_mul_of_nonneg_right hp (norm_nonneg _)
      · change ‖f (w p.1 p.2) * (χ p.1 * deriv θ p.2)‖ ≤
          ‖(|f 0| + (L : ℝ) * B) * ‖χ p.1 * deriv θ p.2‖‖
        have hd := hf_lip.dist_le_mul (w p.1 p.2) 0
        rw [Real.dist_eq, Real.dist_eq, sub_zero] at hd
        have hadd : |f (w p.1 p.2)| ≤ |f 0| + |f (w p.1 p.2) - f 0| := by
          simpa using abs_add_le (f 0) (f (w p.1 p.2) - f 0)
        have hfb : |f (w p.1 p.2)| ≤ |f 0| + (L : ℝ) * B := by
          linarith [mul_le_mul_of_nonneg_left hp (NNReal.coe_nonneg L)]
        rw [norm_mul, Real.norm_eq_abs,
          Real.norm_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _))]
        exact mul_le_mul_of_nonneg_right hfb (norm_nonneg _)
    have hi_1 := hi_term ψ₁ hψ₁_cd fun x hx ↦ by
      dsimp only [ψ₁]; rw [(hsupp_R x hx).1, (hsupp_R x hx).2, add_zero]
    have hi_2 := hi_term ψ₂ hb_cd fun x hx ↦ (hsupp_R x hx).2
    have hi_ψ : IntegrableOn i_ψ D volume := hi_term (ψ : ℝ → ℝ) hψ_cd fun x hx ↦ (hsupp_R x hx).1
    have h0_ψ : ∫ p in D, i_ψ p = 0 := by
      have he1 : (∫ p in D, (w p.1 p.2 * (deriv χ p.1 * ψ₁ p.2) +
          f (w p.1 p.2) * (χ p.1 * deriv ψ₁ p.2))) = 0 := by
        refine (setIntegral_congr_fun (measurableSet_Ioi.prod MeasurableSet.univ) fun p _ ↦ ?_
          ).symm.trans hc1
        rw [(hderiv_prod ψ₁ hψ₁_cd p).1, (hderiv_prod ψ₁ hψ₁_cd p).2]
      have he2 : (∫ p in D, (w p.1 p.2 * (deriv χ p.1 * ψ₂ p.2) +
          f (w p.1 p.2) * (χ p.1 * deriv ψ₂ p.2))) = 0 := by
        refine (setIntegral_congr_fun (measurableSet_Ioi.prod MeasurableSet.univ) fun p _ ↦ ?_
          ).symm.trans hc2
        rw [(hderiv_prod ψ₂ hb_cd p).1, (hderiv_prod ψ₂ hb_cd p).2]
      have hsub_eq : ∫ p in D, i_ψ p =
          (∫ p in D, (w p.1 p.2 * (deriv χ p.1 * ψ₁ p.2) +
            f (w p.1 p.2) * (χ p.1 * deriv ψ₁ p.2))) -
          ∫ p in D, (w p.1 p.2 * (deriv χ p.1 * ψ₂ p.2) +
            f (w p.1 p.2) * (χ p.1 * deriv ψ₂ p.2)) := by
        rw [← integral_sub hi_1 hi_2]
        refine setIntegral_congr_fun (measurableSet_Ioi.prod MeasurableSet.univ) fun p _ ↦ ?_
        have hd_add : deriv ψ₁ p.2 = deriv (ψ : ℝ → ℝ) p.2 + deriv ψ₂ p.2 :=
          (((hψ_cd.of_le (by simp)).differentiable one_ne_zero p.2).hasDerivAt.add
            ((hb_cd.of_le (by simp)).differentiable one_ne_zero p.2).hasDerivAt).deriv
        dsimp only [i_ψ, Pi.sub_apply, ψ₁, ψ₂]; rw [hd_add]; ring
      rw [hsub_eq, he1, he2, sub_self]
    have hi_w_part : IntegrableOn (fun p : ℝ × ℝ ↦ deriv χ p.1 * (w p.1 p.2 * ψ p.2)) D volume := by
      have hcs1 : HasCompactSupport (fun p : ℝ × ℝ ↦ deriv χ p.1 * ψ p.2) :=
        HasCompactSupport.of_support_subset_isCompact hKφ_comp fun p hp ↦
          ⟨Classical.byContradiction fun ht' ↦
              Function.mem_support.mp hp (by simp [hχd_zero _ ht']),
            Classical.byContradiction fun hx' ↦ Function.mem_support.mp hp (by
              rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, not_le] at hx'
              simp [(hsupp_R _ hx').1])⟩
      have hd1 := ((((hχ1_cd.continuous_deriv le_rfl).comp continuous_fst).mul
        (hψ_cd.continuous.comp continuous_snd)).integrable_of_hasCompactSupport (μ := volume) hcs1
        ).integrableOn (s := D)
      refine Integrable.mono (hd1.norm.const_mul B)
        (((hχ1_cd.continuous_deriv le_rfl).comp continuous_fst).aestronglyMeasurable.mul
          (hw_m_prod.mul (hψ_cd.continuous.comp continuous_snd).aestronglyMeasurable))
        (hw_bdd_prod.mono fun p hp ↦ ?_)
      change ‖deriv χ p.1 * (w p.1 p.2 * ψ p.2)‖ ≤ ‖B * ‖deriv χ p.1 * ψ p.2‖‖
      rw [show deriv χ p.1 * (w p.1 p.2 * ψ p.2) = w p.1 p.2 * (deriv χ p.1 * ψ p.2) by ring,
        norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (mul_nonneg hB (norm_nonneg _))]
      exact mul_le_mul_of_nonneg_right hp (norm_nonneg _)
    have hi_f_part : IntegrableOn
        (fun p : ℝ × ℝ ↦ χ p.1 * (f (w p.1 p.2) * deriv (ψ : ℝ → ℝ) p.2)) D volume := by
      refine (hi_ψ.sub hi_w_part).congr_fun (fun p _ ↦ ?_)
        (measurableSet_Ioi.prod MeasurableSet.univ)
      dsimp only [Pi.sub_apply, i_ψ]; ring
    have hfub_w : ∫ p in D, deriv χ p.1 * (w p.1 p.2 * ψ p.2) = ∫ τ : ℝ, deriv χ τ * G τ := by
      have hmp : (volume : Measure (ℝ × ℝ)).restrict D =
          (volume.restrict (Set.Ioi (0 : ℝ))).prod volume := by
        rw [Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ]
      rw [hmp, integral_prod _ (hmp ▸ hi_w_part),
        integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ integral_const_mul (deriv χ τ) _)]
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun τ hτ ↦ by
        simp [hχd_zero τ fun hm ↦ hτ (Set.mem_Ioi.mpr (by linarith [hs, hh_pos, hm.1]))]
    let H : ℝ → ℝ := fun τ ↦ ∫ x : ℝ, f (w τ x) * deriv (ψ : ℝ → ℝ) x
    have hfub_f : ∫ p in D, χ p.1 * (f (w p.1 p.2) * deriv (ψ : ℝ → ℝ) p.2) =
        ∫ τ in Set.Icc (s + h) (t + 2 * h), χ τ * H τ := by
      have hmp : (volume : Measure (ℝ × ℝ)).restrict D =
          (volume.restrict (Set.Ioi (0 : ℝ))).prod volume := by
        rw [Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ]
      rw [hmp, integral_prod _ (hmp ▸ hi_f_part),
        integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ integral_const_mul (χ τ) _),
        setIntegral_eq_integral_of_forall_compl_eq_zero fun τ hτ ↦ by
          simp [hχ_zero τ fun hm ↦ hτ (Set.mem_Ioi.mpr (by linarith [hs, hh_pos, hm.1]))],
        ← setIntegral_eq_integral_of_forall_compl_eq_zero fun τ hτ ↦ by simp [hχ_zero τ hτ]]
    have hsum_0 : (∫ τ : ℝ, deriv χ τ * G τ) +
        ∫ τ in Set.Icc (s + h) (t + 2 * h), χ τ * H τ = 0 := by
      rw [← hfub_w, ← hfub_f, ← integral_add hi_w_part hi_f_part]
      exact (setIntegral_congr_fun (measurableSet_Ioi.prod MeasurableSet.univ) fun p _ ↦ by
        dsimp only [Pi.add_apply, i_ψ]; ring).trans h0_ψ
    have hH_bd : ∀ τ ≥ 0, |H τ| ≤ (L : ℝ) * V₀ := fun τ hτ ↦ by
      have htv := TauCeti.ofReal_abs_integral_le_ofReal_mul_totalVariationOn
        (μ := volume) (u := f ∘ w τ) ψ hψ_norm
      rw [ENNReal.ofReal_one, one_mul] at htv
      have hle := htv.trans (htv_fw τ hτ)
      rw [ENNReal.ofReal_le_ofReal_iff (mul_nonneg (NNReal.coe_nonneg L) hV₀)] at hle
      refine (le_of_eq ?_).trans hle
      dsimp only [H]; congr 1
      exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
        dsimp only [Function.comp_apply]
        rw [TestFunction.divergenceCLM_apply_eq_deriv, mul_comm])
    have hf_bound : |∫ τ in Set.Icc (s + h) (t + 2 * h), χ τ * H τ| ≤
        (L : ℝ) * V₀ * (t - s) + η / 3 := by
      have hmp : (volume : Measure (ℝ × ℝ)).restrict D =
          (volume.restrict (Set.Ioi (0 : ℝ))).prod volume := by
        rw [Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ]
      have hi_χH : IntegrableOn (fun τ ↦ χ τ * H τ) (Set.Icc (s + h) (t + 2 * h)) volume := by
        have hif : Integrable (fun p : ℝ × ℝ ↦ χ p.1 * (f (w p.1 p.2) * deriv (ψ : ℝ → ℝ) p.2))
            ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) := hmp ▸ hi_f_part
        have hi_Ioi : IntegrableOn (fun τ ↦ χ τ * H τ) (Set.Ioi (0 : ℝ)) volume :=
          IntegrableOn.congr_fun hif.integral_prod_left
            (fun τ _ ↦ integral_const_mul (χ τ) _) measurableSet_Ioi
        exact hi_Ioi.mono_set fun τ hτ ↦ Set.mem_Ioi.mpr (by linarith [hs, hh_pos, hτ.1])
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans
        ((setIntegral_mono_on hi_χH.norm
          (integrableOn_const (C := (L : ℝ) * V₀) isCompact_Icc.measure_lt_top.ne)
          measurableSet_Icc fun τ hτ ↦ ?_).trans ?_)
      · rw [norm_mul, Real.norm_of_nonneg (hχ_nn τ), Real.norm_eq_abs]
        exact (mul_le_mul (hχ_le1 τ) (hH_bd τ (by linarith [hτ.1])) (abs_nonneg _) zero_le_one
          ).trans_eq (one_mul _)
      · rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
          ENNReal.toReal_ofReal (by linarith), show (t + 2 * h - (s + h)) * ((L : ℝ) * V₀) =
            (L : ℝ) * V₀ * (t - s) + (L : ℝ) * V₀ * h by ring]
        linarith
    obtain ⟨hi₁, hb₁⟩ := ramp_kernel_avg_approx hα_cd hα_d_nn hα0 hα1 hα_ts hG_cont
      (a := s + h) (c₀ := G s) (by positivity) hh_pos fun τ hτ ↦
        (hh₁ (Set.mem_Ici.mpr (by linarith [hτ.1])) (by
          rw [Real.dist_eq, abs_of_nonneg (by linarith [hτ.1])]; linarith [hτ.2])).le
    obtain ⟨hi₂, hb₂⟩ := ramp_kernel_avg_approx hα_cd hα_d_nn hα0 hα1 hα_ts hG_cont
      (a := t + h) (c₀ := G t) (by positivity) hh_pos fun τ hτ ↦
        (hh₂ (Set.mem_Ici.mpr (by linarith [hτ.1])) (by
          rw [Real.dist_eq, abs_of_nonneg (by linarith [hτ.1])]; linarith [hτ.2])).le
    have hsplit : ∫ τ : ℝ, deriv χ τ * G τ =
        (∫ τ : ℝ, (h⁻¹ * deriv α ((τ - (s + h)) / h)) * G τ) -
          ∫ τ : ℝ, (h⁻¹ * deriv α ((τ - (t + h)) / h)) * G τ := by
      rw [show (fun τ ↦ deriv χ τ * G τ) = fun τ ↦
        (h⁻¹ * deriv α ((τ - (s + h)) / h)) * G τ - (h⁻¹ * deriv α ((τ - (t + h)) / h)) * G τ from
        funext fun τ ↦ by rw [hχ_deriv τ]; ring, integral_sub hi₁ hi₂]
    linarith [(abs_le.mp hb₁).2, (abs_le.mp hb₂).1, (abs_le.mp hf_bound).2]
  have hw_ts : Integrable (fun x ↦ w t x - w s x) volume := (hw_int t ht).sub (hw_int s hs)
  let G_clm : ℝ → ℝ →L[ℝ] ℝ := fun x ↦ ContinuousLinearMap.lsmul ℝ ℝ (w t x - w s x)
  have hG_loc : LocallyIntegrableOn G_clm (⊤ : TopologicalSpace.Opens ℝ) volume :=
    ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ)).integrable_comp
      hw_ts).locallyIntegrable.locallyIntegrableOn _
  have hlint : ∫⁻ x : ℝ, ‖w t x - w s x‖ₑ ≤ ENNReal.ofReal ((L : ℝ) * V₀ * (t - s)) := by
    calc ∫⁻ x : ℝ, ‖w t x - w s x‖ₑ
        ≤ ∫⁻ x in (⊤ : TopologicalSpace.Opens ℝ), ‖G_clm x‖ₑ := by
          rw [show ((⊤ : TopologicalSpace.Opens ℝ) : Set ℝ) = Set.univ from rfl,
            Measure.restrict_univ]
          refine lintegral_mono fun x ↦ ENNReal.coe_le_coe.mpr ?_
          rw [← NNReal.coe_le_coe, coe_nnNorm, coe_nnNorm]
          simpa [G_clm] using ContinuousLinearMap.le_opNorm (G_clm x) (1 : ℝ)
      _ = ⨆ (ψ : 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℝ)) (_ : ∀ x, ‖ψ x‖ ≤ 1),
            ENNReal.ofReal (∫ x, G_clm x (ψ x)) :=
          (LocallyIntegrableOn.iSup_ofReal_integral_apply_eq_setLIntegral_enorm hG_loc).symm
      _ ≤ ENNReal.ofReal ((L : ℝ) * V₀ * (t - s)) := iSup₂_le fun ψ hψ ↦
          ENNReal.ofReal_le_ofReal (hpair ψ hψ)
  rw [← ofReal_integral_norm_eq_lintegral_eNorm hw_ts,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg (NNReal.coe_nonneg L) hV₀)
      (sub_pos.mpr hst_lt).le)] at hlint
  simpa only [Real.norm_eq_abs] using hlint

end WellPosednessConsequences

/-! ### Section 2: Lucier's Flux-Perturbation $L^1$ Stability Theorem -/

section LucierStability

/-- **Lucier's flux-perturbation $L^1$ stability theorem**: for locally Lipschitz fluxes $f, g$,
$L^\infty$ initial data $u_0, v_0$ with $u_0 - v_0 \in L^1(\mathbb{R})$ and
$\mathrm{TV}_{\mathbb{R}}(v_0) \le V$, if $f - g$ is $\varepsilon$-Lipschitz on $[-B, B]$ where
$B = \max(\|u_0\|_{L^\infty}, \|v_0\|_{L^\infty})$, then for every $t \ge 0$,
$\|u(t) - v(t)\|_{L^1(\mathbb{R})} \le \|u_0 - v_0\|_{L^1(\mathbb{R})} + \varepsilon V t$. -/
theorem kruzkov1D_lucier_l1_stability {f g : ℝ → ℝ} (hf : LocallyLipschitz f)
    (hg : LocallyLipschitz g) {u₀ v₀ : ℝ → ℝ} (hu₀ : MemLp u₀ ∞ volume)
    (hv₀ : MemLp v₀ ∞ volume) {u v : ℝ → ℝ → ℝ}
    (hu : IsKruzkovEntropySolution1D f u₀ u) (hv : IsKruzkovEntropySolution1D g v₀ v)
    (hint₀ : Integrable (fun x ↦ u₀ x - v₀ x) volume)
    {V : ℝ} (hV : 0 ≤ V) (htv₀ : TauCeti.totalVariationOn volume ⊤ v₀ ≤ ENNReal.ofReal V)
    {ε : ℝ≥0} (hdiff_lip : LipschitzOnWith ε (fun s ↦ f s - g s)
      (Set.Icc (-max (eLpNorm u₀ ∞ volume).toReal (eLpNorm v₀ ∞ volume).toReal)
        (max (eLpNorm u₀ ∞ volume).toReal (eLpNorm v₀ ∞ volume).toReal)))
    {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun x ↦ u t x - v t x) volume ∧
      ∫ x, |u t x - v t x| ≤ (∫ x, |u₀ x - v₀ x|) + (ε : ℝ) * V * t := by
  let B := max (eLpNorm u₀ ∞ volume).toReal (eLpNorm v₀ ∞ volume).toReal
  have hB : 0 ≤ B := ENNReal.toReal_nonneg.trans (le_max_left _ _)
  obtain ⟨L, hf_lip⟩ := locallyLipschitz_exists_lipschitzOnWith_Icc hf B
  have hub : ∀ᵐ p ∂volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ), |u p.1 p.2| ≤ B :=
    (ae_abs_le_prod_locLip hf hu₀ hu).mono fun _ hp ↦ hp.trans (le_max_left _ _)
  have hvb : ∀ᵐ p ∂volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ), |v p.1 p.2| ≤ B :=
    (ae_abs_le_prod_locLip hg hv₀ hv).mono fun _ hp ↦ hp.trans (le_max_right _ _)
  have htv_s : ∀ s ∈ Set.Ioo (0 : ℝ) t,
      TauCeti.totalVariationOn volume ⊤ (v s) ≤ ENNReal.ofReal V := fun s hs ↦
    (kruzkov1D_totalVariationOn_le_locLip hg hv₀ hv hs.1.le).trans htv₀
  refine integrable_and_integral_abs_le_of_Icc_bound
    ((hu.locallyIntegrable ht).sub (hv.locallyIntegrable ht))
    (add_nonneg (integral_nonneg fun _ ↦ abs_nonneg _) (by positivity)) fun k ↦ ?_
  exact (kruzkov1D_twoFlux_cone_l1_bound hu hv hB hub hvb hf_lip hdiff_lip hV ht
    (Or.inr htv_s) (by linarith : -(k + 1 : ℝ) ≤ (k + 1 : ℝ))).trans
    (add_le_add_left (setIntegral_le_integral hint₀.abs
      (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)) _)

/-- Specialization of Lucier's flux-perturbation $L^1$ stability to identical $L^\infty \cap
\mathrm{BV}$ initial data and globally $\varepsilon$-Lipschitz flux difference $f - g$. -/
theorem kruzkov1D_lucier_l1_stability_sameInit {f g : ℝ → ℝ} (hf : LocallyLipschitz f)
    (hg : LocallyLipschitz g) {u₀ : ℝ → ℝ} (hu₀ : MemLp u₀ ∞ volume)
    {u v : ℝ → ℝ → ℝ} (hu : IsKruzkovEntropySolution1D f u₀ u)
    (hv : IsKruzkovEntropySolution1D g u₀ v)
    {V : ℝ} (hV : 0 ≤ V) (htv₀ : TauCeti.totalVariationOn volume ⊤ u₀ ≤ ENNReal.ofReal V)
    {ε : ℝ≥0} (hdiff_lip : LipschitzWith ε (fun s ↦ f s - g s)) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun x ↦ u t x - v t x) volume ∧
      ∫ x, |u t x - v t x| ≤ (ε : ℝ) * V * t := by
  have hint₀ : Integrable (fun x ↦ u₀ x - u₀ x) volume := by simp [sub_self]
  obtain ⟨hi, hbd⟩ := kruzkov1D_lucier_l1_stability hf hg hu₀ hu₀ hu hv hint₀ hV htv₀
    hdiff_lip.lipschitzOnWith ht
  exact ⟨hi, by simpa [sub_self] using hbd⟩

end LucierStability

/-! ### Section 3: Non-$C^1$ Locally Lipschitz Witness Saturating Lucier's $L^1$ Bound -/

section NonC1Witness

private lemma unitBox_shift_l1_eq {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) :
    ∫ x : ℝ, |(Set.Ico (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) (x - h) -
      (Set.Ico (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) x| = 2 * h := by
  let u₀ : ℝ → ℝ := (Set.Ico (0 : ℝ) 1).indicator (fun _ ↦ 1)
  have hpt : (fun x : ℝ ↦ |u₀ (x - h) - u₀ x|) =
      fun x ↦ (Set.Ico (0 : ℝ) h).indicator (fun _ ↦ (1 : ℝ)) x +
        (Set.Ico (1 : ℝ) (1 + h)).indicator (fun _ ↦ (1 : ℝ)) x := funext fun x ↦ by
    dsimp only [u₀]
    rcases lt_or_ge x 0 with hx0 | hx0
    · rw [Set.indicator_of_notMem (fun hm : x - h ∈ Set.Ico 0 1 ↦ by linarith [hm.1]),
        Set.indicator_of_notMem (fun hm : x ∈ Set.Ico 0 1 ↦ by linarith [hm.1]),
        Set.indicator_of_notMem (fun hm : x ∈ Set.Ico 0 h ↦ by linarith [hm.1]),
        Set.indicator_of_notMem (fun hm : x ∈ Set.Ico 1 (1 + h) ↦ by linarith [hm.1])]; simp
    · rcases lt_or_ge x h with hxh | hxh
      · rw [Set.indicator_of_notMem (fun hm : x - h ∈ Set.Ico 0 1 ↦ by linarith [hm.1]),
          Set.indicator_of_mem (show x ∈ Set.Ico 0 1 from ⟨hx0, by linarith⟩),
          Set.indicator_of_mem (show x ∈ Set.Ico 0 h from ⟨hx0, hxh⟩),
          Set.indicator_of_notMem (fun hm : x ∈ Set.Ico 1 (1 + h) ↦ by linarith [hm.1])]; norm_num
      · rcases lt_or_ge x 1 with hx1 | hx1
        · rw [Set.indicator_of_mem (show x - h ∈ Set.Ico 0 1 from ⟨by linarith, by linarith⟩),
            Set.indicator_of_mem (show x ∈ Set.Ico 0 1 from ⟨hx0, hx1⟩),
            Set.indicator_of_notMem (fun hm : x ∈ Set.Ico 0 h ↦ by linarith [hm.2]),
            Set.indicator_of_notMem (fun hm : x ∈ Set.Ico 1 (1 + h) ↦ by linarith [hm.1])]; simp
        · rcases lt_or_ge x (1 + h) with hx1h | hx1h
          · rw [Set.indicator_of_mem (show x - h ∈ Set.Ico 0 1 from ⟨by linarith, by linarith⟩),
              Set.indicator_of_notMem (fun hm : x ∈ Set.Ico 0 1 ↦ by linarith [hm.2]),
              Set.indicator_of_notMem (fun hm : x ∈ Set.Ico 0 h ↦ by linarith [hm.2]),
              Set.indicator_of_mem (show x ∈ Set.Ico 1 (1 + h) from ⟨hx1, hx1h⟩)]; norm_num
          · rw [Set.indicator_of_notMem (fun hm : x - h ∈ Set.Ico 0 1 ↦ by linarith [hm.2]),
              Set.indicator_of_notMem (fun hm : x ∈ Set.Ico 0 1 ↦ by linarith [hm.2]),
              Set.indicator_of_notMem (fun hm : x ∈ Set.Ico 0 h ↦ by linarith [hm.2]),
              Set.indicator_of_notMem (fun hm : x ∈ Set.Ico 1 (1 + h) ↦ by linarith [hm.2])]; simp
  change ∫ x : ℝ, |u₀ (x - h) - u₀ x| = 2 * h
  rw [hpt]
  have hi1 : Integrable ((Set.Ico (0 : ℝ) h).indicator (fun _ ↦ (1 : ℝ))) volume :=
    (integrableOn_const (C := (1 : ℝ)) measure_Ico_lt_top.ne).integrable_indicator measurableSet_Ico
  have hi2 : Integrable ((Set.Ico (1 : ℝ) (1 + h)).indicator (fun _ ↦ (1 : ℝ))) volume :=
    (integrableOn_const (C := (1 : ℝ)) measure_Ico_lt_top.ne).integrable_indicator measurableSet_Ico
  rw [integral_add hi1 hi2, integral_indicator measurableSet_Ico,
    integral_indicator measurableSet_Ico, setIntegral_const, setIntegral_const, smul_eq_mul,
    smul_eq_mul, mul_one, mul_one, Measure.real, Measure.real, Real.volume_Ico, Real.volume_Ico,
    sub_zero, add_sub_cancel_left, ENNReal.toReal_ofReal hh0]; ring

/-- **Non-$C^1$ locally Lipschitz witness saturating Lucier's $L^1$ stability bound**: for the
non-$C^1$ locally Lipschitz flux $f(s) = |s|$, zero flux $g = 0$ ($\mathrm{Lip}(f - g) = 1$), and
unit-box datum $u_0 = \mathbf{1}_{[0, 1)}$ ($\mathrm{TV}_{\mathbb{R}}(u_0) = 2$), the entropy
solutions $u(t, x) = u_0(x - t)$ and $v(t, x) = u_0(x)$ satisfy
$\int_{\mathbb{R}} |u(t, x) - v(t, x)|\,dx = 2 t$ for every $t \in [0, 1]$, achieving equality in
`kruzkov1D_lucier_l1_stability_sameInit`. -/
theorem exists_nonC1_lucier_l1_stability_witness :
    ∃ (f g : ℝ → ℝ) (u₀ : ℝ → ℝ) (u v : ℝ → ℝ → ℝ),
      LocallyLipschitz f ∧ ¬ ContDiff ℝ 1 f ∧ ContDiff ℝ ∞ g ∧
      LipschitzWith 1 (fun s ↦ f s - g s) ∧
      MemLp u₀ ∞ volume ∧ Integrable u₀ volume ∧
      TauCeti.totalVariationOn volume ⊤ u₀ = ENNReal.ofReal 2 ∧
      IsKruzkovEntropySolution1D f u₀ u ∧ IsKruzkovEntropySolution1D g u₀ v ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∫ x : ℝ, |u t x - v t x| = 2 * t := by
  let u₀ : ℝ → ℝ := (Set.Ico (0 : ℝ) 1).indicator (fun _ ↦ 1)
  let u : ℝ → ℝ → ℝ := fun t x ↦ u₀ (x - t)
  let v : ℝ → ℝ → ℝ := fun _ x ↦ u₀ x
  have habs_lip : LipschitzWith 1 (abs : ℝ → ℝ) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      simpa [Real.dist_eq] using abs_abs_sub_abs_le_abs_sub x y
  have hu₀_meas : Measurable u₀ := measurable_const.indicator measurableSet_Ico
  have hu₀_nn : ∀ x, 0 ≤ u₀ x := Set.indicator_nonneg fun _ _ ↦ zero_le_one
  have hu₀_le1 : ∀ x, |u₀ x| ≤ 1 := fun x ↦ by
    by_cases hx : x ∈ Set.Ico (0 : ℝ) 1 <;> simp [u₀, hx]
  have hu₀_memLp : MemLp u₀ ∞ volume :=
    memLp_top_of_bound hu₀_meas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hu₀_le1 x)
  have hu₀_int : Integrable u₀ volume :=
    (integrableOn_const (C := (1 : ℝ)) measure_Ico_lt_top.ne).integrable_indicator measurableSet_Ico
  have hnot_c1 : ¬ ContDiff ℝ 1 (abs : ℝ → ℝ) := fun hcd ↦ by
    have hd := (hcd.differentiable one_ne_zero (0 : ℝ)).hasDerivAt
    let seq : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
    have hseq_pos : ∀ n, 0 < seq n := fun n ↦ by dsimp only [seq]; positivity
    have hseq_lim : Filter.Tendsto seq Filter.atTop (nhds 0) := by
      simpa [seq, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hpos_nhds : Filter.Tendsto seq Filter.atTop (nhdsWithin 0 {(0 : ℝ)}ᶜ) :=
      tendsto_nhdsWithin_iff.mpr ⟨hseq_lim, Filter.Eventually.of_forall fun n ↦ (hseq_pos n).ne'⟩
    have hneg_nhds : Filter.Tendsto (fun n ↦ -seq n) Filter.atTop (nhdsWithin 0 {(0 : ℝ)}ᶜ) :=
      tendsto_nhdsWithin_iff.mpr ⟨by simpa using hseq_lim.neg,
        Filter.Eventually.of_forall fun n ↦ neg_ne_zero.mpr (hseq_pos n).ne'⟩
    have hl1 : Filter.Tendsto (fun n ↦ (seq n)⁻¹ * (|(0 : ℝ) + seq n| - |(0 : ℝ)|))
        Filter.atTop (nhds 1) := tendsto_const_nhds.congr fun n ↦ by
      rw [zero_add, abs_zero, sub_zero, abs_of_pos (hseq_pos n), inv_mul_cancel₀ (hseq_pos n).ne']
    have hl2 : Filter.Tendsto (fun n ↦ (-seq n)⁻¹ * (|(0 : ℝ) + -seq n| - |(0 : ℝ)|))
        Filter.atTop (nhds (-1)) := tendsto_const_nhds.congr fun n ↦ by
      rw [zero_add, abs_zero, sub_zero, abs_neg, abs_of_pos (hseq_pos n), inv_neg,
        neg_mul, inv_mul_cancel₀ (hseq_pos n).ne']
    have hc1 := hd.tendsto_slope_zero.comp hpos_nhds
    have hc2 := hd.tendsto_slope_zero.comp hneg_nhds
    simp only [Function.comp_def, smul_eq_mul] at hc1 hc2
    have hd1 : deriv (abs : ℝ → ℝ) 0 = 1 := tendsto_nhds_unique hc1 hl1
    have hd2 : deriv (abs : ℝ → ℝ) 0 = -1 := tendsto_nhds_unique hc2 hl2
    linarith
  have htv_le : TauCeti.totalVariationOn volume ⊤ u₀ ≤ ENNReal.ofReal 2 := by
    refine TauCeti.totalVariationOn_le_iff.mpr fun φ hφ ↦ ENNReal.ofReal_le_ofReal ?_
    have hφ1 : ContDiff ℝ 1 (φ : ℝ → ℝ) := φ.contDiff.of_le (by exact_mod_cast le_top)
    have hcongr : (∫ x : ℝ, TestFunction.divergenceCLM φ x * u₀ x) =
        ∫ x in Set.Ico (0 : ℝ) 1, deriv (φ : ℝ → ℝ) x := by
      rw [← integral_indicator measurableSet_Ico]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only [u₀]; rw [TestFunction.divergenceCLM_apply_eq_deriv]
      by_cases hx : x ∈ Set.Ico (0 : ℝ) 1 <;>
        simp [Set.indicator_of_mem, Set.indicator_of_notMem, hx]
    rw [hcongr, Measure.restrict_congr_set Ico_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ ↦ (hφ1.differentiable one_ne_zero x).hasDerivAt)
        ((hφ1.continuous_deriv le_rfl).intervalIntegrable 0 1)]
    have h1 : |φ 1| ≤ 1 := by simpa [Real.norm_eq_abs] using hφ 1
    have h0 : |φ 0| ≤ 1 := by simpa [Real.norm_eq_abs] using hφ 0
    have hdiff : φ 1 - φ 0 ≤ |φ 1 - φ 0| := le_abs_self _
    linarith [abs_sub (φ 1) (φ 0)]
  let D : Set (ℝ × ℝ) := Set.Ioi (0 : ℝ) ×ˢ Set.univ
  have hv_sol : IsKruzkovEntropySolution1D (fun _ ↦ 0) u₀ v := by
    have hv_m : Measurable (Function.uncurry v) := hu₀_meas.comp measurable_snd
    refine ⟨memLp_top_of_bound hv_m.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun p ↦ by
          simpa [Function.uncurry, v, Real.norm_eq_abs] using hu₀_le1 p.2),
      fun _ _ ↦ hu₀_int.locallyIntegrable, Filter.Eventually.of_forall fun _ ↦ rfl,
      fun K _ _ _ ↦ by simpa [v, sub_self] using tendsto_const_nhds,
      (memLp_top_of_bound hv_m.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun p ↦ by
          simpa [Function.uncurry, v, Real.norm_eq_abs] using hu₀_le1 p.2)
        ).locallyIntegrable le_top |>.locallyIntegrableOn _,
      (locallyIntegrable_const 0).locallyIntegrableOn _, fun k φ hφ ↦ ?_⟩
    have hφ_sm := hφ.isSmoothCompactTestOn
    have h1 : ContDiff ℝ 1 φ := hφ_sm.contDiff.of_le (by simp)
    have hK := hφ_sm.hasCompactSupport.isCompact
    have hflux0 : ∀ p : ℝ × ℝ, kruzkovFlux (fun _ ↦ (0 : ℝ)) k (u₀ p.2) = 0 := fun _ ↦ by
      simp [kruzkovFlux_apply]
    simp_rw [Function.uncurry, v, hflux0, zero_mul, add_zero]
    have hout : ∀ p ∉ D, |u₀ p.2 - k| * deriv (fun s ↦ φ (s, p.2)) p.1 = 0 := fun p hp ↦ by
      rw [deriv_fst_eq_fderiv h1 p,
        fderiv_eq_zero_of_notMem_tsupport fun hm ↦ hp (hφ_sm.tsupport_subset hm)]; simp
    have hi_full :
        Integrable (fun p : ℝ × ℝ ↦ |u₀ p.2 - k| * deriv (fun s ↦ φ (s, p.2)) p.1) volume :=
      Integrable.mono ((integrable_deriv_t_smoothCompactTest hφ_sm).norm.const_mul (1 + |k|))
        ((continuous_abs.measurable.comp
          ((hu₀_meas.comp measurable_snd).sub measurable_const)).aestronglyMeasurable.mul
          (integrable_deriv_t_smoothCompactTest hφ_sm).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun p ↦ by
          change ‖|u₀ p.2 - k| * deriv (fun s ↦ φ (s, p.2)) p.1‖ ≤
            ‖(1 + |k|) * ‖deriv (fun s ↦ φ (s, p.2)) p.1‖‖
          rw [norm_mul, Real.norm_of_nonneg (abs_nonneg _),
            Real.norm_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _))]
          exact mul_le_mul_of_nonneg_right
            ((abs_sub _ _).trans (by linarith [hu₀_le1 p.2])) (norm_nonneg _))
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hout, Measure.volume_eq_prod,
      integral_prod_symm _ (by rw [← Measure.volume_eq_prod]; exact hi_full)]
    refine le_of_eq (integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x ↦ ?_)).symm
    change (∫ t : ℝ, |u₀ x - k| * deriv (fun s ↦ φ (s, x)) t) = 0
    rw [integral_const_mul, integral_deriv_eq_zero_of_hasCompactSupport
      (show ContDiff ℝ 1 (fun t ↦ φ (t, x)) from h1.comp (by fun_prop))
      (HasCompactSupport.of_support_subset_isCompact (hK.image continuous_fst)
        fun t ht ↦ ⟨(t, x), subset_tsupport φ ht, rfl⟩), mul_zero]
  have hu_sol : IsKruzkovEntropySolution1D abs u₀ u := by
    have hu_m : Measurable (Function.uncurry u) := hu₀_meas.comp (measurable_snd.sub measurable_fst)
    have hu_b : MemLp (Function.uncurry u) ∞ volume :=
      memLp_top_of_bound hu_m.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun p ↦ by
          simpa [Function.uncurry, u, Real.norm_eq_abs] using hu₀_le1 _)
    refine ⟨hu_b.restrict D, fun t _ ↦ (hu₀_int.comp_sub_right t).locallyIntegrable,
      Filter.Eventually.of_forall fun x ↦ by simp [u], fun K hK t₀ ht₀ ↦ ?_,
      (hu_b.locallyIntegrable le_top).locallyIntegrableOn _,
      ((memLp_top_of_bound (continuous_abs.measurable.comp hu_m).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun p ↦ by
          simpa [Function.uncurry, u, Real.norm_eq_abs] using hu₀_le1 _)).locallyIntegrable le_top
        ).locallyIntegrableOn _, fun k φ hφ ↦ ?_⟩
    · suffices hreal : Filter.Tendsto (fun t ↦ ∫ x in K, |u t x - u t₀ x|)
          (nhdsWithin t₀ (Set.Ici 0)) (nhds 0) by
        have h0 : Filter.Tendsto (fun t ↦ ENNReal.ofReal (∫ x in K, |u t x - u t₀ x|))
            (nhdsWithin t₀ (Set.Ici 0)) (nhds 0) := by
          simpa only [Function.comp_def, ENNReal.ofReal_zero] using
            (ENNReal.continuous_ofReal.tendsto 0).comp hreal
        refine h0.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun t _ ↦ ?_)
        have hi : IntegrableOn (fun x ↦ u t x - u t₀ x) K volume :=
          ((hu₀_int.comp_sub_right t).sub (hu₀_int.comp_sub_right t₀)).integrableOn
        dsimp only
        rw [eLpNorm_one_eq_lintegral_eNorm hi.aestronglyMeasurable,
          ← ofReal_integral_norm_eq_lintegral_eNorm hi]; simp only [Real.norm_eq_abs]
      have hlip_u : ∀ t, |t - t₀| ≤ 1 → ∫ x : ℝ, |u t x - u t₀ x| = 2 * |t - t₀| := fun t hdt ↦ by
        rcases le_total t₀ t with hle | hle
        · have hsub : (∫ x : ℝ, |u₀ (x - t) - u₀ (x - t₀)|) =
              ∫ y : ℝ, |u₀ (y - (t - t₀)) - u₀ y| := by
            rw [← integral_sub_right_eq_self (fun y ↦ |u₀ (y - (t - t₀)) - u₀ y|) t₀]
            exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
              dsimp only; rw [show x - t₀ - (t - t₀) = x - t by ring])
          dsimp only [u]; rw [hsub, abs_of_nonneg (sub_nonneg.mpr hle)]
          exact unitBox_shift_l1_eq (sub_nonneg.mpr hle) (by linarith [(abs_le.mp hdt).2])
        · have hsub : (∫ x : ℝ, |u₀ (x - t) - u₀ (x - t₀)|) =
              ∫ y : ℝ, |u₀ (y - (t₀ - t)) - u₀ y| := by
            rw [← integral_sub_right_eq_self (fun y ↦ |u₀ (y - (t₀ - t)) - u₀ y|) t]
            exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
              dsimp only; rw [show x - t - (t₀ - t) = x - t₀ by ring, abs_sub_comm])
          dsimp only [u]; rw [hsub, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
          exact unitBox_shift_l1_eq (sub_nonneg.mpr hle) (by linarith [(abs_le.mp hdt).1])
      refine squeeze_zero'
        (Filter.Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
        (Filter.mem_of_superset (nhdsWithin_le_nhds (Metric.ball_mem_nhds t₀ zero_lt_one))
          fun t ht ↦ ?_)
        (by
          have hc : Continuous (fun t : ℝ ↦ 2 * |t - t₀|) := by fun_prop
          simpa using (hc.continuousWithinAt (s := Set.Ici 0) (x := t₀)).tendsto)
      rw [Metric.mem_ball, Real.dist_eq] at ht
      exact (setIntegral_le_integral
        ((hu₀_int.comp_sub_right t).sub (hu₀_int.comp_sub_right t₀)).abs
        (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)).trans_eq (hlip_u t ht.le)
    · have hφ_sm := hφ.isSmoothCompactTestOn
      have h1 : ContDiff ℝ 1 φ := hφ_sm.contDiff.of_le (by simp)
      have hK := hφ_sm.hasCompactSupport.isCompact
      obtain ⟨_, h0x⟩ := integral_deriv_smoothCompactTest_eq_zero hφ_sm
      have hd_x := (integrable_deriv_x_smoothCompactTest hφ_sm).integrableOn (s := D)
      have hflux_abs : ∀ s : ℝ, 0 ≤ s → kruzkovFlux abs k s = |s - k| + (k - |k|) := fun s hs ↦ by
        rw [kruzkovFlux_apply, abs_of_nonneg hs]
        rcases le_or_gt k s with hks | hks
        · simp only [hks, ↓reduceIte, abs_of_nonneg (sub_nonneg.mpr hks)]; ring
        · simp only [not_le.mpr hks, ↓reduceIte, abs_of_neg (sub_neg.mpr hks),
            abs_of_pos (hs.trans_lt hks)]; ring
      let sh_deriv : ℝ × ℝ → ℝ := fun p ↦
        |u₀ (p.2 - p.1) - k| * (deriv (fun s ↦ φ (s, p.2)) p.1 + deriv (fun x ↦ φ (p.1, x)) p.2)
      have hsh_int_full : Integrable sh_deriv volume := by
        have hd_sum := (integrable_deriv_t_smoothCompactTest hφ_sm).add
          (integrable_deriv_x_smoothCompactTest hφ_sm)
        refine Integrable.mono (hd_sum.norm.const_mul (1 + |k|))
          ((continuous_abs.measurable.comp (hu_m.sub measurable_const)).aestronglyMeasurable.mul
            hd_sum.aestronglyMeasurable) (Filter.Eventually.of_forall fun p ↦ ?_)
        change ‖sh_deriv p‖ ≤ ‖(1 + |k|) * ‖deriv (fun s ↦ φ (s, p.2)) p.1 +
          deriv (fun x ↦ φ (p.1, x)) p.2‖‖
        dsimp only [sh_deriv]
        rw [norm_mul, Real.norm_of_nonneg (abs_nonneg _),
          Real.norm_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _))]
        exact mul_le_mul_of_nonneg_right
          ((abs_sub _ _).trans (by linarith [hu₀_le1 (p.2 - p.1)])) (norm_nonneg _)
      have hcongr : (∫ p in D, (|Function.uncurry u p - k| * deriv (fun s ↦ φ (s, p.2)) p.1 +
            kruzkovFlux abs k (Function.uncurry u p) * deriv (fun x ↦ φ (p.1, x)) p.2)) =
          (∫ p in D, sh_deriv p) + ∫ p in D, (k - |k|) * deriv (fun x ↦ φ (p.1, x)) p.2 := by
        rw [← integral_add hsh_int_full.integrableOn (hd_x.const_mul _)]
        refine setIntegral_congr_fun (measurableSet_Ioi.prod MeasurableSet.univ) fun p _ ↦ ?_
        dsimp only [Function.uncurry, u, Pi.add_apply, sh_deriv]
        rw [hflux_abs _ (hu₀_nn _)]; ring
      rw [hcongr, integral_const_mul, h0x, mul_zero, add_zero,
        setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp ↦ by
          have hnt : p ∉ tsupport φ := fun hm ↦ hp (hφ_sm.tsupport_subset hm)
          dsimp only [sh_deriv]
          rw [deriv_fst_eq_fderiv h1 p, deriv_snd_eq_fderiv h1 p,
            fderiv_eq_zero_of_notMem_tsupport hnt]; simp]
      let sh : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, p.2 + p.1)
      have hmp : MeasurePreserving sh volume volume := by
        rw [Measure.volume_eq_prod]
        exact (MeasurePreserving.id volume).skew_product (g := fun t y ↦ y + t) (by fun_prop)
          (Filter.Eventually.of_forall fun t ↦ (measurePreserving_add_right volume t).map_eq)
      have hemb : MeasurableEmbedding sh :=
        (Homeomorph.mk ⟨sh, fun p ↦ (p.1, p.2 - p.1), fun p ↦ by simp [sh],
          fun p ↦ by simp [sh]⟩ (by fun_prop) (by fun_prop)).measurableEmbedding
      rw [← hmp.integral_comp hemb, Measure.volume_eq_prod, integral_prod_symm _
        (by rw [← Measure.volume_eq_prod]; exact (hmp.integrable_comp_emb hemb).mpr hsh_int_full)]
      refine le_of_eq (integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y ↦ ?_)).symm
      have hchain : ∀ t : ℝ, deriv (fun s ↦ φ (s, y + t)) t + deriv (fun x ↦ φ (t, x)) (y + t) =
          deriv (fun s ↦ φ (s, y + s)) t := fun t ↦ by
        have hdf := (h1.differentiable one_ne_zero (t, y + t)).hasFDerivAt
        have hg : HasDerivAt (fun s : ℝ ↦ (s, y + s)) ((1 : ℝ), (1 : ℝ)) t :=
          (hasDerivAt_id t).prodMk ((hasDerivAt_id t).const_add y)
        have hcomp : HasDerivAt (fun s ↦ φ (s, y + s)) (fderiv ℝ φ (t, y + t) (1, 1)) t :=
          hdf.comp_hasDerivAt t hg
        rw [deriv_fst_eq_fderiv h1 (t, y + t), deriv_snd_eq_fderiv h1 (t, y + t), ← map_add,
          show ((1 : ℝ), (0 : ℝ)) + (0, 1) = (1, 1) by ext <;> simp, hcomp.deriv]
      have hsec : (∫ t : ℝ, sh_deriv (sh (t, y))) =
          |u₀ y - k| * ∫ t : ℝ, deriv (fun s ↦ φ (s, y + s)) t := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
        dsimp only [sh, sh_deriv]
        rw [add_sub_cancel_right, hchain t]
      change (∫ t : ℝ, sh_deriv (sh (t, y))) = 0
      rw [hsec, integral_deriv_eq_zero_of_hasCompactSupport
        (show ContDiff ℝ 1 (fun s ↦ φ (s, y + s)) from h1.comp (by fun_prop))
        (HasCompactSupport.of_support_subset_isCompact (hK.image continuous_fst)
          fun t ht ↦ ⟨(t, y + t), subset_tsupport φ ht, rfl⟩), mul_zero]
  have hsat : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∫ x : ℝ, |u t x - v t x| = 2 * t := fun t ht ↦
    unitBox_shift_l1_eq ht.1 ht.2
  have htv_eq : TauCeti.totalVariationOn volume ⊤ u₀ = ENNReal.ofReal 2 := by
    refine le_antisymm htv_le ?_
    have hlt_top : TauCeti.totalVariationOn volume ⊤ u₀ < ⊤ :=
      htv_le.trans_lt ENNReal.ofReal_lt_top
    set V : ℝ := (TauCeti.totalVariationOn volume ⊤ u₀).toReal
    have hV_eq : ENNReal.ofReal V = TauCeti.totalVariationOn volume ⊤ u₀ :=
      ENNReal.ofReal_toReal hlt_top.ne
    have hlip_diff : LipschitzWith 1 (fun s : ℝ ↦ |s| - (0 : ℝ)) := by
      simpa only [sub_zero] using habs_lip
    obtain ⟨_, hbd1⟩ := kruzkov1D_lucier_l1_stability_sameInit
      habs_lip.locallyLipschitz (LipschitzWith.const (0 : ℝ)).locallyLipschitz
      hu₀_memLp hu_sol hv_sol ENNReal.toReal_nonneg hV_eq.symm.le hlip_diff zero_le_one
    rw [hsat 1 ⟨zero_le_one, le_rfl⟩] at hbd1
    rw [← hV_eq]; exact ENNReal.ofReal_le_ofReal (by norm_num at hbd1; linarith)
  exact ⟨abs, fun _ ↦ 0, u₀, u, v, habs_lip.locallyLipschitz, hnot_c1, contDiff_const,
    by simpa only [sub_zero] using habs_lip, hu₀_memLp, hu₀_int, htv_eq, hu_sol, hv_sol, hsat⟩

end NonC1Witness

end MeasureTheory
