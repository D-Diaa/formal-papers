module

public import PaperLib.Analysis.SeveralComplexVariablesDbar.WeylRegularity
public import TauCeti.Analysis.Complex.Wirtinger.LeviForm

import PaperLib.Analysis.SeveralComplexVariablesDbar.FriedrichsApproximation.WeightedSpace
import PaperLib.Analysis.SeveralComplexVariablesDbar.WeightedKohnMorrey.Adjoint
import PaperLib.Analysis.SeveralComplexVariablesDbar.WeightedKohnMorrey.Estimate
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Friedrichs Mollifier Commutator Estimates for Weighted `L²` `(0, 1)`-Forms

Convolution smoothing of compactly supported cutoffs `χ • g` of distributionally `∂̄`-closed
weighted `L²` `(0, 1)`-forms with weak `ϑ_φ`-divergence `θ`, establishing the Friedrichs
commutator identities and passing Hörmander's weighted `L²` a priori inequality through the
mollification limit (`Complex.cutoff_friedrichs_weighted_l2_estimate`).

## Main declarations

* `Complex.cutoff_friedrichs_weighted_l2_estimate`: weighted `L²` integrability and
  Hörmander–Friedrichs commutator estimate for `χ • g` with any smooth compactly supported real
  cutoff `χ`.
-/

@[expose] public section

open ComplexConjugate ContinuousLinearMap Filter Finset MeasureTheory Metric Set TauCeti
  TopologicalSpace
open scoped ContDiff Convolution ENNReal NNReal Pointwise Topology

namespace Complex

private lemma memLp_mul_of_memLp_expWeightMeasure_of_zero_outside {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E} {φ : E → ℝ} (hφ : Continuous φ)
    {K : Set E} (hK : IsCompact K) {p a : E → ℂ} (hp : MemLp p 2 (expWeightMeasure μ φ))
    (ha : Continuous a) (ha0 : ∀ z, z ∉ K → a z = 0) :
    MemLp (fun z ↦ a z * p z) 2 μ ∧ tsupport (fun z ↦ a z * p z) ⊆ K := by
  obtain ⟨hp_meas, hp_l2⟩ := (memLp_two_expWeightMeasure_iff hφ.measurable).1 hp
  obtain ⟨Ma, hMa⟩ := hK.exists_bound_of_continuousOn ha.continuousOn
  obtain ⟨Mφ, hMφ⟩ := hK.bddAbove_image hφ.continuousOn
  refine ⟨(memLp_two_iff_integrable_sq_norm (ha.aestronglyMeasurable.mul hp_meas)).2 ?_,
    closure_minimal (fun z hz ↦ by_contra fun hz0 ↦ hz (by simp [ha0 z hz0])) hK.isClosed⟩
  refine (hp_l2.const_mul (Ma ^ 2 * Real.exp Mφ)).mono'
    ((ha.aestronglyMeasurable.mul hp_meas).norm.pow 2) (.of_forall fun z ↦ ?_)
  by_cases hz : z ∈ K
  · have hexp1 : 1 ≤ Real.exp Mφ * Real.exp (-φ z) :=
      Real.exp_add Mφ (-φ z) ▸ Real.one_le_exp (by linarith [hMφ ⟨z, hz, rfl⟩])
    change ‖‖a z * p z‖ ^ 2‖ ≤ _
    rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
    linarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hMa z hz) 2)
      (sq_nonneg ‖p z‖), le_mul_of_one_le_right (by positivity : 0 ≤ Ma ^ 2 * ‖p z‖ ^ 2) hexp1]
  · simp only [Pi.mul_apply, ha0 z hz, zero_mul, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
    positivity

private lemma fderiv_ofReal_sub_apply {ι : Type*} [Fintype ι] {κ : (ι → ℂ) → ℝ}
    (hκ : ContDiff ℝ ∞ κ) (x y w : ι → ℂ) :
    fderiv ℝ (fun t ↦ (κ (x - t) : ℂ)) y w = -(fderiv ℝ κ (x - y) w : ℂ) := by
  have hd : HasFDerivAt (fun t ↦ κ (x - t)) (-fderiv ℝ κ (x - y)) y :=
    ((hκ.differentiable (by simp) (x - y)).hasFDerivAt.comp y
      ((hasFDerivAt_id y).const_sub x)).congr_fderiv (by ext; simp)
  exact (DFunLike.congr_fun (ofRealCLM.hasFDerivAt.comp y hd).fderiv w).trans (by simp)

section MollifierLemmas
variable {ι : Type*} [Fintype ι]

private noncomputable def dbarCoord [DecidableEq ι] (u : (ι → ℂ) → ℂ) (j : ι) (z : ι → ℂ) :=
  conjWirtingerDeriv u z (Pi.single j 1)

private noncomputable def wderivCoord [DecidableEq ι] (u : (ι → ℂ) → ℂ) (j : ι) (z : ι → ℂ) :=
  wirtingerDeriv u z (Pi.single j 1)

private lemma continuous_conjWirtingerDeriv_of_contDiff {g : (ι → ℂ) → ℂ} (hg : ContDiff ℝ 1 g)
    (v : ι → ℂ) : Continuous fun z ↦ conjWirtingerDeriv g z v := by
  have d := hg.continuous_fderiv one_ne_zero
  simp only [conjWirtingerDeriv_apply]
  exact (((d.clm_apply continuous_const).add
    ((d.clm_apply continuous_const).const_smul I)).const_smul (2 : ℂ)⁻¹)

private lemma continuous_wirtingerDeriv_of_contDiff {g : (ι → ℂ) → ℂ} (hg : ContDiff ℝ 1 g)
    (v : ι → ℂ) : Continuous fun z ↦ wirtingerDeriv g z v := by
  have d := hg.continuous_fderiv one_ne_zero
  simp only [wirtingerDeriv_apply]
  exact (((d.clm_apply continuous_const).sub
    ((d.clm_apply continuous_const).const_smul I)).const_smul (2 : ℂ)⁻¹)

private lemma hasCompactSupport_conjWirtingerDeriv {g : (ι → ℂ) → ℂ} (hgc : HasCompactSupport g)
    (v : ι → ℂ) : HasCompactSupport fun z ↦ conjWirtingerDeriv g z v :=
  .of_support_subset_isCompact hgc fun z hz ↦ by_contra fun hz0 ↦ hz <| by
    change conjWirtingerDeriv g z v = 0
    rw [(notMem_tsupport_iff_eventuallyEq.1 hz0).conjWirtingerDeriv_eq, conjWirtingerDeriv_apply]
    simp

private lemma hasCompactSupport_wirtingerDeriv {g : (ι → ℂ) → ℂ} (hgc : HasCompactSupport g)
    (v : ι → ℂ) : HasCompactSupport fun z ↦ wirtingerDeriv g z v :=
  .of_support_subset_isCompact hgc fun z hz ↦ by_contra fun hz0 ↦ hz <| by
    change wirtingerDeriv g z v = 0
    rw [(notMem_tsupport_iff_eventuallyEq.1 hz0).wirtingerDeriv_eq, wirtingerDeriv_apply]
    simp

variable [MeasurableSpace (ι → ℂ)] [BorelSpace (ι → ℂ)] {μ : Measure (ι → ℂ)}

private lemma integrable_fderiv_sub_smul {κ : (ι → ℂ) → ℝ} (hκ : ContDiff ℝ ∞ κ)
    (hκc : HasCompactSupport κ) {F : (ι → ℂ) → ℂ} (hF : LocallyIntegrable F μ) (x w : ι → ℂ) :
    Integrable (fun y ↦ fderiv ℝ κ (x - y) w • F y) μ :=
  hF.integrable_smul_left_of_hasCompactSupport
    (((hκ.continuous_fderiv (by simp)).clm_apply continuous_const).comp
      (continuous_const.sub continuous_id))
    (HasCompactSupport.of_support_subset_isCompact
      ((hκc.fderiv ℝ).comp_homeomorph (Homeomorph.subLeft x)) fun _ hy ↦ by_contra fun hy0 ↦
        hy (by simp [show fderiv ℝ κ (x - _) = 0 from
          (notMem_tsupport_iff_eventuallyEq.1 hy0).self_of_nhds]))

omit [Fintype ι] in
private lemma tendsto_integral_norm_sq_mul_weight {w : (ι → ℂ) → ℝ} (hw : Continuous w)
    (hw0 : ∀ z, 0 ≤ w z) {B : Set (ι → ℂ)} (hB : IsCompact B) {qm : ℕ → (ι → ℂ) → ℂ}
    {q₀ : (ι → ℂ) → ℂ} (hq₀ : MemLp q₀ 2 μ) (hqm : ∀ m, MemLp (qm m) 2 μ)
    (hsupp₀ : ∀ z, z ∉ B → q₀ z = 0) (hsuppm : ∀ m z, z ∉ B → qm m z = 0)
    (hlim : Tendsto (fun m ↦ eLpNorm (qm m - q₀) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun m ↦ ∫ z, ‖qm m z‖ ^ 2 * w z ∂μ) atTop (𝓝 (∫ z, ‖q₀ z‖ ^ 2 * w z ∂μ)) := by
  obtain ⟨M, hM⟩ := hB.exists_bound_of_continuousOn (Real.continuous_sqrt.comp hw).continuousOn
  let sw : (ι → ℂ) → ℝ := fun z ↦ √(w z)
  have hmul {g : (ι → ℂ) → ℂ} (hg : MemLp g 2 μ) (hg0 : ∀ z, z ∉ B → g z = 0) :
      MemLp (fun z ↦ sw z • g z) 2 μ :=
    MemLp.of_le_mul (c := M) hg
      ((Real.continuous_sqrt.comp hw).aestronglyMeasurable.smul hg.aestronglyMeasurable)
      (.of_forall fun z ↦ by
        by_cases hz : z ∈ B
        · rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hM z hz) (norm_nonneg _)
        · simp [hg0 z hz])
  have hM0 : Tendsto (fun m ↦ ‖M‖ₑ * eLpNorm (qm m - q₀) 2 μ) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hlim (Or.inr eNorm_ne_top)
  have hlim_m :
      Tendsto (fun m ↦ eLpNorm ((fun z ↦ sw z • qm m z) - fun z ↦ sw z • q₀ z) 2 μ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hM0 (fun _ ↦ zero_le) fun m ↦ by
      rw [← eLpNorm_const_smul (c := M) (f := qm m - q₀)]
      refine eLpNorm_mono_ae ((hmul (hqm m) (hsuppm m)).sub (hmul hq₀ hsupp₀)).aestronglyMeasurable
        (.of_forall fun z ↦ ?_)
      by_cases hz : z ∈ B
      · simp only [Pi.sub_apply, Pi.smul_apply, ← smul_sub, norm_smul]
        exact mul_le_mul_of_nonneg_right ((hM z hz).trans (le_abs_self _)) (norm_nonneg _)
      · simp [hsuppm m z hz, hsupp₀ z hz]
  have hsq (g : (ι → ℂ) → ℂ) (z : ι → ℂ) : ‖sw z • g z‖ ^ 2 = ‖g z‖ ^ 2 * w z := by
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hw0 z),
      mul_comm]
  simpa only [hsq] using tendsto_integral_norm_sq_of_tendsto_eLpNorm_sub (hmul hq₀ hsupp₀)
    (fun m ↦ hmul (hqm m) (hsuppm m)) hlim_m

variable [μ.IsAddHaarMeasure]

private noncomputable def moll (μ : Measure (ι → ℂ)) (m : ℕ) (F : (ι → ℂ) → ℂ) : (ι → ℂ) → ℂ :=
  (ContDiffBump.shrinking (c := (0 : ι → ℂ)) one_pos m).normed μ ⋆[lsmul ℝ ℝ, μ] F

private lemma contDiff_moll {F : (ι → ℂ) → ℂ} (hF : LocallyIntegrable F μ) (m : ℕ) :
    ContDiff ℝ ∞ (moll μ m F) :=
  let ρ := ContDiffBump.shrinking (c := (0 : ι → ℂ)) one_pos m
  ρ.hasCompactSupport_normed.contDiff_convolution_left _ (ρ.contDiff_normed (n := (⊤ : ℕ∞))) hF

private lemma tsupport_moll_subset {R : ℝ} {q : (ι → ℂ) → ℂ} (hq : tsupport q ⊆ closedBall 0 R)
    (m : ℕ) : tsupport (moll μ m q) ⊆ closedBall 0 (R + 1) := fun _ hz ↦ by
  obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_add.1
    ((ContDiffBump.shrinking (c := (0 : ι → ℂ)) one_pos m).tsupport_normed_convolution_subset
      (μ := μ) (g := q) hz)
  rw [mem_closedBall_zero_iff, ContDiffBump.rOut_shrinking] at ha
  rw [mem_closedBall_zero_iff]
  exact (norm_add_le a b).trans
    (by linarith [ha.trans (div_le_self zero_le_one (by simp)), mem_closedBall_zero_iff.1 (hq hb)])

private lemma tendsto_eLpNorm_moll_sub {q : (ι → ℂ) → ℂ} (hq : MemLp q 2 μ) :
    Tendsto (fun m ↦ eLpNorm (moll μ m q - q) 2 μ) atTop (𝓝 0) :=
  tendsto_eLpNorm_normed_convolution_sub (mu := μ) (p := 2) (by norm_num)
    (ContDiffBump.tendsto_rOut_shrinking (c := (0 : ι → ℂ)) one_pos) hq

private noncomputable def mollKernel (μ : Measure (ι → ℂ)) (m : ℕ) (x y : ι → ℂ) : ℂ :=
  ((ContDiffBump.shrinking (c := (0 : ι → ℂ)) one_pos m).normed μ (x - y) : ℂ)

private lemma contDiff_hasCompactSupport_mollKernel (m : ℕ) (x : ι → ℂ) :
    ContDiff ℝ ∞ (mollKernel μ m x) ∧ HasCompactSupport (mollKernel μ m x) :=
  let ρ := ContDiffBump.shrinking (c := (0 : ι → ℂ)) one_pos m
  ⟨ofRealCLM.contDiff.comp
      ((ρ.contDiff_normed (n := (⊤ : ℕ∞))).comp (contDiff_const.sub contDiff_id)),
    (ρ.hasCompactSupport_normed.comp_homeomorph (Homeomorph.subLeft x)).comp_left ofReal_zero⟩

private lemma moll_eq_integral (m : ℕ) (F : (ι → ℂ) → ℂ) (x : ι → ℂ) :
    moll μ m F x = ∫ y, F y * mollKernel μ m x y ∂μ := by
  rw [moll, ← convolution_flip, convolution_def]
  exact integral_congr_ae (.of_forall fun y ↦ by
    simp only [mollKernel, flip_apply, lsmul_apply, real_smul]; ring)

private lemma fderiv_combo_moll {F : (ι → ℂ) → ℂ} (hF : LocallyIntegrable F μ) (s : ℂ) (m : ℕ)
    (x v : ι → ℂ) :
    (2 : ℂ)⁻¹ • (fderiv ℝ (moll μ m F) x v + s • fderiv ℝ (moll μ m F) x (I • v)) =
      -∫ y, F y * ((2 : ℂ)⁻¹ • (fderiv ℝ (mollKernel μ m x) y v +
        s • fderiv ℝ (mollKernel μ m x) y (I • v))) ∂μ := by
  let ρ := ContDiffBump.shrinking (c := (0 : ι → ℂ)) one_pos m
  let κ := ρ.normed μ
  have hκc : HasCompactSupport κ := ρ.hasCompactSupport_normed
  have hκ : ContDiff ℝ ∞ κ := ρ.contDiff_normed (n := (⊤ : ℕ∞))
  have hfd (w : ι → ℂ) : fderiv ℝ (moll μ m F) x w = ∫ y, fderiv ℝ κ (x - y) w • F y ∂μ := by
    rw [moll, ← convolution_flip,
      (hκc.hasFDerivAt_convolution_right (lsmul ℝ ℝ).flip hF (hκ.of_le (by simp)) x).fderiv,
      convolution_precompR_apply (lsmul ℝ ℝ).flip hF (hκc.fderiv ℝ)
        (hκ.continuous_fderiv (by simp)) x w]
    rfl
  have hi := integrable_fderiv_sub_smul hκ hκc hF x
  rw [hfd v, hfd (I • v), ← integral_smul s,
    ← integral_add (hi v) (show Integrable (fun y ↦ s • (fderiv ℝ κ (x - y) (I • v) • F y)) μ
      from (hi (I • v)).smul s), ← integral_smul (2 : ℂ)⁻¹, ← integral_neg]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  rw [show mollKernel μ m x = fun t ↦ (κ (x - t) : ℂ) from rfl]
  simp only [fderiv_ofReal_sub_apply hκ x y, real_smul, smul_eq_mul]
  ring

private lemma tendsto_integral_norm_sq_mul_moll {w : (ι → ℂ) → ℝ} (hw : Continuous w)
    (hw0 : ∀ z, 0 ≤ w z) {R : ℝ} {q : (ι → ℂ) → ℂ} (hq_l2 : MemLp q 2 μ)
    (hq_supp : tsupport q ⊆ closedBall 0 R) :
    Tendsto (fun m ↦ ∫ z, ‖moll μ m q z‖ ^ 2 * w z ∂μ) atTop (𝓝 (∫ z, ‖q z‖ ^ 2 * w z ∂μ)) := by
  have hconv_B (m : ℕ) (z : ι → ℂ) (hz : z ∉ closedBall 0 (R + 1)) : moll μ m q z = 0 :=
    image_eq_zero_of_notMem_tsupport fun hm ↦ hz (tsupport_moll_subset hq_supp m hm)
  exact tendsto_integral_norm_sq_mul_weight hw hw0 (isCompact_closedBall 0 (R + 1)) hq_l2
    (fun m ↦ (contDiff_moll (hq_l2.locallyIntegrable (by norm_num)) m).continuous
      |>.memLp_of_hasCompactSupport
        (HasCompactSupport.intro (isCompact_closedBall 0 (R + 1)) (hconv_B m)))
    (fun _ hz ↦ image_eq_zero_of_notMem_tsupport fun hm ↦
      hz (closedBall_subset_closedBall (by linarith) (hq_supp hm)))
    hconv_B (tendsto_eLpNorm_moll_sub hq_l2)

variable [DecidableEq ι]

private lemma dbarCoord_moll_eq {F : (ι → ℂ) → ℂ} (hF : LocallyIntegrable F μ) (m : ℕ) (j : ι)
    (x : ι → ℂ) : dbarCoord (moll μ m F) j x = -∫ y, F y * dbarCoord (mollKernel μ m x) j y ∂μ := by
  simpa only [dbarCoord, conjWirtingerDeriv_apply] using fderiv_combo_moll hF I m x (Pi.single j 1)

private lemma wderivCoord_moll_eq {F : (ι → ℂ) → ℂ} (hF : LocallyIntegrable F μ) (m : ℕ) (j : ι)
    (x : ι → ℂ) :
    wderivCoord (moll μ m F) j x = -∫ y, F y * wderivCoord (mollKernel μ m x) j y ∂μ := by
  simpa only [wderivCoord, wirtingerDeriv_apply, sub_eq_add_neg, neg_smul] using
    fderiv_combo_moll hF (-I) m x (Pi.single j 1)

private lemma conjWirtingerDeriv_moll_cutoff_sub_eq {g : ι → (ι → ℂ) → ℂ}
    (hg_loc : ∀ j, LocallyIntegrable (g j) μ)
    (hg_closed : ∀ η : (ι → ℂ) → ℂ, ContDiff ℝ ∞ η → HasCompactSupport η → ∀ j k : ι,
      ∫ z, g k z * conjWirtingerDeriv η z (Pi.single j 1) ∂μ =
        ∫ z, g j z * conjWirtingerDeriv η z (Pi.single k 1) ∂μ)
    {χC : (ι → ℂ) → ℂ} (hχC_sm : ContDiff ℝ ∞ χC)
    (hh_loc : ∀ j, LocallyIntegrable (fun z ↦ χC z * g j z) μ) (m : ℕ) (j k : ι) (x : ι → ℂ) :
    dbarCoord (moll μ m fun z ↦ χC z * g k z) j x - dbarCoord (moll μ m fun z ↦ χC z * g j z) k x =
      moll μ m (fun z ↦ dbarCoord χC j z * g k z - dbarCoord χC k z * g j z) x := by
  let η := mollKernel μ m x
  obtain ⟨hη_sm, hη_cpt⟩ := contDiff_hasCompactSupport_mollKernel (μ := μ) m x
  have htest := hg_closed (χC * η) (hχC_sm.mul hη_sm) hη_cpt.mul_left j k
  have hleib (i : ι) (y : ι → ℂ) :
      conjWirtingerDeriv (χC * η) y (Pi.single i 1) =
        χC y * dbarCoord η i y + dbarCoord χC i y * η y := by
    have hm_eq := DFunLike.congr_fun
      (conjWirtingerDeriv_fun_mul (hχC_sm.differentiable (by simp) y)
        (hη_sm.differentiable (by simp) y)) (Pi.single i 1)
    change conjWirtingerDeriv (fun t ↦ χC t * η t) y (Pi.single i 1) = _
    rw [hm_eq]
    simp only [dbarCoord, add_apply, smul_apply, smul_eq_mul]
    ring
  simp_rw [hleib, mul_add] at htest
  have hi1 (a b : ι) : Integrable (fun y ↦ (χC y * g a y) * dbarCoord η b y) μ :=
    (hh_loc a).integrable_smul_right_of_hasCompactSupport
      (continuous_conjWirtingerDeriv_of_contDiff (hη_sm.of_le (by simp)) _)
      (hasCompactSupport_conjWirtingerDeriv hη_cpt _)
  have hi2 (a b : ι) : Integrable (fun y ↦ (dbarCoord χC b y * g a y) * η y) μ :=
    ((hg_loc a).integrable_smul_left_of_hasCompactSupport
      ((continuous_conjWirtingerDeriv_of_contDiff (hχC_sm.of_le (by simp))
        (Pi.single b 1)).mul hη_sm.continuous) hη_cpt.mul_left).congr
      (.of_forall fun _ ↦ by simp only [dbarCoord, Pi.mul_apply, smul_eq_mul]; ring)
  have hsplit (a b : ι) :
      ∫ y, g a y * (χC y * dbarCoord η b y) + g a y * (dbarCoord χC b y * η y) ∂μ =
        ∫ y, (χC y * g a y) * dbarCoord η b y ∂μ + ∫ y, (dbarCoord χC b y * g a y) * η y ∂μ :=
    (integral_congr_ae (.of_forall fun _ ↦ by ring)).trans (integral_add (hi1 a b) (hi2 a b))
  rw [hsplit k j, hsplit j k] at htest
  rw [dbarCoord_moll_eq (hh_loc k) m j x, dbarCoord_moll_eq (hh_loc j) m k x, moll_eq_integral,
    show (fun y ↦ (dbarCoord χC j y * g k y - dbarCoord χC k y * g j y) * mollKernel μ m x y) =
        fun y ↦ (dbarCoord χC j y * g k y) * η y - (dbarCoord χC k y * g j y) * η y by
      ext y; simp [η, sub_mul], integral_sub (hi2 k j) (hi2 j k)]
  dsimp only [η] at htest ⊢
  linear_combination -htest

private lemma weightedDelBarAdjOne_moll_cutoff_eq {φ : (ι → ℂ) → ℝ} (hφ : ContDiff ℝ 2 φ)
    {g : ι → (ι → ℂ) → ℂ} {θ : (ι → ℂ) → ℂ} (hg_loc : ∀ j, LocallyIntegrable (g j) μ)
    (hθ_loc : LocallyIntegrable θ μ)
    (hg_div : ∀ w : (ι → ℂ) → ℂ, ContDiff ℝ 2 w → HasCompactSupport w →
      ∑ j : ι, ∫ z, conj (conjWirtingerDeriv w z (Pi.single j 1)) * g j z * Real.exp (-φ z) ∂μ =
        ∫ z, conj (w z) * θ z * Real.exp (-φ z) ∂μ)
    {χ : (ι → ℂ) → ℝ} (hχ_sm : ContDiff ℝ ∞ χ)
    (hh_loc : ∀ j, LocallyIntegrable (fun z ↦ (χ z : ℂ) * g j z) μ) (m : ℕ) (x : ι → ℂ) :
    let χC : (ι → ℂ) → ℂ := fun z ↦ (χ z : ℂ)
    let dφ (j : ι) (z : ι → ℂ) : ℂ := wderivCoord (fun y ↦ (φ y : ℂ)) j z
    let rawDiv (z : ι → ℂ) : ℂ :=
      (χC z * θ z - ∑ j : ι, wderivCoord χC j z * g j z) - ∑ j : ι, dφ j z * (χC z * g j z)
    weightedDelBarAdjOne φ (fun j ↦ moll μ m fun z ↦ χC z * g j z) x =
      moll μ m rawDiv x + ∑ j : ι, dφ j x * moll μ m (fun z ↦ χC z * g j z) x := by
  intro χC dφ rawDiv
  let η := mollKernel μ m x
  obtain ⟨hη_sm, hη_cpt⟩ := contDiff_hasCompactSupport_mollKernel (μ := μ) m x
  have hχC_sm : ContDiff ℝ ∞ χC := ofRealCLM.contDiff.comp hχ_sm
  have hdφ_cont (j : ι) : Continuous (dφ j) :=
    continuous_wirtingerDeriv_of_contDiff (ofRealCLM.contDiff.comp (hφ.of_le (by norm_num))) _
  let u_re : (ι → ℂ) → ℝ := fun y ↦
    Real.exp (φ y) * (χ y * (ContDiffBump.shrinking (c := (0 : ι → ℂ)) one_pos m).normed μ (x - y))
  let w_test : (ι → ℂ) → ℂ := fun y ↦ (u_re y : ℂ)
  have hw_eq : w_test = fun t ↦ (Real.exp (φ t) : ℂ) * (χC * η) t := by
    ext; simp [w_test, u_re, χC, η, mollKernel]
  have htest := hg_div w_test
    (hw_eq ▸ ((ofRealCLM.contDiff.comp (Real.contDiff_exp.comp hφ)).mul
      ((hχC_sm.mul hη_sm).of_le (by simp))))
    (hw_eq ▸ (hη_cpt.mul_left.mul_left))
  have hd_w_pt (j : ι) (y : ι → ℂ) :
      conj (conjWirtingerDeriv w_test y (Pi.single j 1)) * g j y * Real.exp (-φ y) =
        (dφ j y * (χC y * g j y) + wderivCoord χC j y * g j y) * η y +
          (χC y * g j y) * wderivCoord η j y := by
    have hconj :
        conj (conjWirtingerDeriv w_test y (Pi.single j 1)) =
          wirtingerDeriv w_test y (Pi.single j 1) := by
      simpa only [conj_conj] using
        congrArg conj (conjWirtingerDeriv_ofReal_comp_apply u_re y (Pi.single j 1))
    have htw := exp_mul_wirtingerDeriv_exp_neg_mul (φ := -φ) (w := χC * η)
      (hφ.differentiable (by norm_num) y).neg
      ((hχC_sm.differentiable (by simp) y).mul (hη_sm.differentiable (by simp) y)) j
    simp only [Pi.neg_apply, neg_neg] at htw
    have hleib := wirtingerDeriv_smul_apply
      (hχC_sm.differentiable (by simp) y) (hη_sm.differentiable (by simp) y) (Pi.single j 1)
    simp only [smul_eq_mul] at hleib
    have hd_negφ : wirtingerDeriv (fun t ↦ ((-φ t : ℝ) : ℂ)) y (Pi.single j 1) = -dφ j y := by
      dsimp only [dφ, wderivCoord]
      rw [show (fun t ↦ ((-φ t : ℝ) : ℂ)) = -(fun t ↦ (φ t : ℂ)) by ext; simp,
        wirtingerDeriv_apply, fderiv_neg, wirtingerDeriv_apply]
      simp only [neg_apply, smul_eq_mul]
      ring
    rw [hconj, hw_eq, show wirtingerDeriv (fun t ↦ (Real.exp (φ t) : ℂ) * (χC * η) t) y
          (Pi.single j 1) * g j y * (Real.exp (-φ y) : ℂ) =
        ((Real.exp (-φ y) : ℂ) * wirtingerDeriv (fun t ↦ (Real.exp (φ t) : ℂ) * (χC * η) t) y
          (Pi.single j 1)) * g j y by ring,
      htw, twistedWirtingerDeriv_def, show χC * η = fun t ↦ χC t * η t from rfl, hleib]
    dsimp only [Pi.neg_apply, wderivCoord]
    rw [hd_negφ]
    ring
  have hw_rhs (y : ι → ℂ) : conj (w_test y) * θ y * Real.exp (-φ y) = χC y * θ y * η y := by
    rw [show conj (w_test y) = (Real.exp (φ y) : ℂ) * (χC y * η y) by
      dsimp only [w_test]; rw [conj_ofReal]; simp [u_re, χC, η, mollKernel]]
    have hexp : (Real.exp (φ y) : ℂ) * (Real.exp (-φ y) : ℂ) = 1 := by
      rw [← ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, ofReal_one]
    linear_combination (χC y * η y * θ y) * hexp
  have hi_12 (j : ι) :
      Integrable (fun y ↦ (dφ j y * (χC y * g j y) + wderivCoord χC j y * g j y) * η y) μ :=
    (((hh_loc j).integrable_smul_left_of_hasCompactSupport ((hdφ_cont j).mul hη_sm.continuous)
      hη_cpt.mul_left).add ((hg_loc j).integrable_smul_left_of_hasCompactSupport
        ((continuous_wirtingerDeriv_of_contDiff (hχC_sm.of_le (by simp)) (Pi.single j 1)).mul
          hη_sm.continuous) hη_cpt.mul_left)).congr (.of_forall fun _ ↦ by
        simp only [wderivCoord, χC, Pi.add_apply, Pi.mul_apply, smul_eq_mul]; ring)
  have hi_3 (j : ι) : Integrable (fun y ↦ (χC y * g j y) * wderivCoord η j y) μ :=
    (hh_loc j).integrable_smul_right_of_hasCompactSupport
      (continuous_wirtingerDeriv_of_contDiff (hη_sm.of_le (by simp)) _)
      (hasCompactSupport_wirtingerDeriv hη_cpt _)
  have hi_θ : Integrable (fun y ↦ χC y * θ y * η y) μ :=
    (hθ_loc.integrable_smul_left_of_hasCompactSupport (hχC_sm.continuous.mul hη_sm.continuous)
      hη_cpt.mul_left).congr (.of_forall fun _ ↦ by simp only [Pi.mul_apply, smul_eq_mul]; ring)
  simp_rw [hd_w_pt, hw_rhs, integral_add (hi_12 _) (hi_3 _), sum_add_distrib,
    ← integral_finsetSum Finset.univ fun j _ ↦ hi_12 j] at htest
  have hconv_raw :
      moll μ m rawDiv x =
        ∫ y, χC y * θ y * η y ∂μ -
          ∫ y, ∑ j : ι, (dφ j y * (χC y * g j y) + wderivCoord χC j y * g j y) * η y ∂μ := by
    rw [moll_eq_integral, ← integral_sub hi_θ (integrable_finsetSum Finset.univ fun j _ ↦ hi_12 j)]
    exact integral_congr_ae (.of_forall fun y ↦ by
      simp only [rawDiv, η, sub_mul, sum_mul, add_mul, sum_add_distrib]; ring)
  rw [weightedDelBarAdjOne_def, ← sum_neg_distrib, Finset.sum_congr rfl fun j _ ↦ show
      -twistedWirtingerDeriv φ j (moll μ m fun z ↦ χC z * g j z) x =
        ∫ y, (χC y * g j y) * wderivCoord η j y ∂μ + dφ j x * moll μ m (fun z ↦ χC z * g j z) x by
      rw [twistedWirtingerDeriv_def, ← wderivCoord, wderivCoord_moll_eq (hh_loc j) m j x]
      dsimp only [dφ, wderivCoord, η]; ring,
    sum_add_distrib, hconv_raw]
  linear_combination htest

private lemma tendsto_weightedDelBarAdjOne_moll_l2 {φ : (ι → ℂ) → ℝ} (hφ : ContDiff ℝ 2 φ) {R : ℝ}
    {h : ι → (ι → ℂ) → ℂ} {divTerm rawDiv : (ι → ℂ) → ℂ}
    (hh_prop : ∀ j, MemLp (h j) 2 μ ∧ tsupport (h j) ⊆ closedBall 0 R)
    (hdiv_prop : MemLp divTerm 2 μ ∧ tsupport divTerm ⊆ closedBall 0 R)
    (hraw_prop : MemLp rawDiv 2 μ ∧ tsupport rawDiv ⊆ closedBall 0 R)
    (hpt_diff : ∀ (m : ℕ) (z : ι → ℂ),
      weightedDelBarAdjOne φ (fun j ↦ moll μ m (h j)) z - divTerm z =
        (moll μ m rawDiv z - rawDiv z) +
          ∑ j : ι, wderivCoord (fun y ↦ (φ y : ℂ)) j z * (moll μ m (h j) z - h j z)) :
    Tendsto (fun m ↦ ∫ z, ‖weightedDelBarAdjOne φ (fun j ↦ moll μ m (h j)) z‖ ^ 2 *
      Real.exp (-φ z) ∂μ) atTop (𝓝 (∫ z, ‖divTerm z‖ ^ 2 * Real.exp (-φ z) ∂μ)) := by
  have hB1_cpt : IsCompact (closedBall (0 : ι → ℂ) (R + 1)) := isCompact_closedBall 0 _
  have hhm_sm (m : ℕ) (j : ι) : ContDiff ℝ ∞ (moll μ m (h j)) :=
    contDiff_moll ((hh_prop j).1.locallyIntegrable (by norm_num)) m
  have hhm_ts (m : ℕ) (j : ι) : tsupport (moll μ m (h j)) ⊆ closedBall 0 (R + 1) :=
    tsupport_moll_subset (hh_prop j).2 m
  let dφ (j : ι) (z : ι → ℂ) : ℂ := wderivCoord (fun y ↦ (φ y : ℂ)) j z
  have hdφ_cont (j : ι) : Continuous (dφ j) :=
    continuous_wirtingerDeriv_of_contDiff (ofRealCLM.contDiff.comp (hφ.of_le (by norm_num))) _
  choose Md hMd using fun j ↦ hB1_cpt.exists_bound_of_continuousOn (hdφ_cont j).continuousOn
  have hAm_supp (m : ℕ) (z : ι → ℂ) (hz : z ∉ closedBall 0 (R + 1)) :
      weightedDelBarAdjOne φ (fun j ↦ moll μ m (h j)) z = 0 := by
    rw [weightedDelBarAdjOne_def, neg_eq_zero]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hev := notMem_tsupport_iff_eventuallyEq.1 fun hm ↦ hz (hhm_ts m j hm)
    rw [twistedWirtingerDeriv_def, hev.wirtingerDeriv_eq, hev.self_of_nhds, wirtingerDeriv_apply]
    simp
  have hAm_mem (m : ℕ) : MemLp (weightedDelBarAdjOne φ (fun j ↦ moll μ m (h j))) 2 μ :=
    (Continuous.neg (continuous_finsetSum Finset.univ fun j _ ↦
      (continuous_wirtingerDeriv_of_contDiff ((hhm_sm m j).of_le (by simp)) _).sub
        ((hdφ_cont j).mul (hhm_sm m j).continuous))).memLp_of_hasCompactSupport
      (HasCompactSupport.intro hB1_cpt (hAm_supp m))
  have hconv_B1 {q : (ι → ℂ) → ℂ} (hq_ts : tsupport q ⊆ closedBall 0 R) (m : ℕ)
      {z : ι → ℂ} (hz : z ∉ closedBall 0 (R + 1)) : moll μ m q z - q z = 0 := by
    simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hz (tsupport_moll_subset hq_ts m hm),
      image_eq_zero_of_notMem_tsupport fun hm ↦
        hz (closedBall_subset_closedBall (by linarith) (hq_ts hm))]
  let err (m : ℕ) : ℝ≥0∞ := eLpNorm (moll μ m rawDiv - rawDiv) 2 μ +
    ∑ j : ι, ‖(Md j : ℝ)‖ₑ * eLpNorm (moll μ m (h j) - h j) 2 μ
  have herr_lim : Tendsto err atTop (𝓝 0) := by
    simpa only [err, add_zero, sum_const_zero, mul_zero] using
      (tendsto_eLpNorm_moll_sub hraw_prop.1).add
        (tendsto_finsetSum Finset.univ fun j _ ↦
          ENNReal.Tendsto.const_mul (tendsto_eLpNorm_moll_sub (hh_prop j).1) (Or.inr eNorm_ne_top))
  have hAm_le (m : ℕ) :
      eLpNorm (weightedDelBarAdjOne φ (fun j ↦ moll μ m (h j)) - divTerm) 2 μ ≤ err m := by
    let r0 := moll μ m rawDiv - rawDiv
    let r1 (j : ι) := moll μ m (h j) - h j
    let dom : (ι → ℂ) → ℝ := (fun z ↦ ‖r0 z‖) + ∑ j ∈ Finset.univ, fun z ↦ ‖Md j‖ * ‖r1 j z‖
    refine (eLpNorm_mono_ae (g := dom) ((hAm_mem m).sub hdiv_prop.1).aestronglyMeasurable
      (.of_forall fun z ↦ (?_ : _ ≤ dom z).trans (le_abs_self (dom z)))).trans ?_
    · simp only [dom, Pi.add_apply, Finset.sum_apply, Pi.sub_apply, hpt_diff m z]
      by_cases hz : z ∈ closedBall 0 (R + 1)
      · exact (norm_add_le _ _).trans (add_le_add_right ((norm_sum_le _ _).trans
          (Finset.sum_le_sum fun j _ ↦ (norm_mul _ _).le.trans
            (mul_le_mul_of_nonneg_right ((hMd j z hz).trans (le_abs_self _)) (norm_nonneg _)))) _)
      · simp [r0, r1, hconv_B1 hraw_prop.2 m hz, fun j ↦ hconv_B1 (hh_prop j).2 m hz]
    · refine (eLpNorm_add_le (by norm_num)).trans ?_
      rw [eLpNorm_norm r0 (((contDiff_moll (hraw_prop.1.locallyIntegrable (by norm_num)) m
        ).continuous.aestronglyMeasurable).sub hraw_prop.1.aestronglyMeasurable)]
      refine add_le_add_right ((eLpNorm_sum_le (by norm_num)).trans
        (Finset.sum_le_sum fun j _ ↦ ?_)) _
      rw [show (fun z ↦ ‖Md j‖ * ‖r1 j z‖) = ‖Md j‖ • fun z ↦ ‖r1 j z‖ from rfl,
        eLpNorm_const_smul,
        eLpNorm_norm (r1 j) ((hhm_sm m j).continuous.aestronglyMeasurable.sub
          (hh_prop j).1.aestronglyMeasurable), eNorm_norm]
  exact tendsto_integral_norm_sq_mul_weight (Real.continuous_exp.comp hφ.continuous.neg)
    (fun _ ↦ Real.exp_nonneg _) hB1_cpt hdiv_prop.1 hAm_mem
    (fun _ hz ↦ image_eq_zero_of_notMem_tsupport fun hm ↦
      hz (closedBall_subset_closedBall (by linarith) (hdiv_prop.2 hm))) hAm_supp
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds herr_lim (fun _ ↦ zero_le) hAm_le)

/-- **Cutoff Friedrichs mollifier weighted `L²` inequality**: for any smooth compactly supported
real cutoff `χ`, multiplying a weighted `L²` distributionally `∂̄`-closed `(0, 1)`-form `g` with
weak `ϑ_φ`-divergence `θ` by `χ` satisfies the Hörmander–Friedrichs commutator estimate. -/
theorem cutoff_friedrichs_weighted_l2_estimate {φ c : (ι → ℂ) → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hc : Continuous c) (hc_pos : ∀ z, 0 < c z)
    (hlevi : ∀ z v : ι → ℂ, c z * ∑ j : ι, ‖v j‖ ^ 2 ≤ (leviForm φ z v v).re)
    {g : ι → (ι → ℂ) → ℂ} {θ : (ι → ℂ) → ℂ}
    (hg_mem : ∀ j, MemLp (g j) 2 (expWeightMeasure μ φ))
    (hθ_mem : MemLp θ 2 (expWeightMeasure μ φ)) (hg_closed : IsWeakDelBarClosedOn μ univ g)
    (hg_div : ∀ w : (ι → ℂ) → ℂ, ContDiff ℝ 2 w → HasCompactSupport w →
      ∑ j : ι, ∫ z, conj (conjWirtingerDeriv w z (Pi.single j 1)) * g j z * Real.exp (-φ z) ∂μ =
        ∫ z, conj (w z) * θ z * Real.exp (-φ z) ∂μ)
    {χ : (ι → ℂ) → ℝ} (hχ_sm : ContDiff ℝ ∞ χ) (hχ_cpt : HasCompactSupport χ) :
    Integrable (fun z ↦ c z * (∑ j : ι, ‖χ z • g j z‖ ^ 2) * Real.exp (-φ z)) μ ∧
      ∫ z, c z * (∑ j : ι, ‖χ z • g j z‖ ^ 2) * Real.exp (-φ z) ∂μ ≤
        (2 : ℝ)⁻¹ * ∑ j : ι, ∑ k : ι,
            ∫ z, ‖conjWirtingerDeriv (fun t ↦ (χ t : ℂ)) z (Pi.single j 1) * g k z -
                conjWirtingerDeriv (fun t ↦ (χ t : ℂ)) z (Pi.single k 1) * g j z‖ ^ 2 *
              Real.exp (-φ z) ∂μ +
          ∫ z, ‖(χ z : ℂ) * θ z -
              ∑ j : ι, wirtingerDeriv (fun t ↦ (χ t : ℂ)) z (Pi.single j 1) * g j z‖ ^ 2 *
            Real.exp (-φ z) ∂μ := by
  obtain ⟨R, hχ_ts⟩ := hχ_cpt.isCompact.isBounded.subset_closedBall (0 : ι → ℂ)
  let K0 := closedBall (0 : ι → ℂ) R
  let χC : (ι → ℂ) → ℂ := fun z ↦ (χ z : ℂ)
  let curlTerm (j k : ι) (z : ι → ℂ) : ℂ := dbarCoord χC j z * g k z - dbarCoord χC k z * g j z
  let divTerm (z : ι → ℂ) : ℂ := χC z * θ z - ∑ j : ι, wderivCoord χC j z * g j z
  have hK0_cpt : IsCompact K0 := isCompact_closedBall 0 R
  have hB1_cpt : IsCompact (closedBall (0 : ι → ℂ) (R + 1)) := isCompact_closedBall 0 _
  have hχC_sm : ContDiff ℝ ∞ χC := ofRealCLM.contDiff.comp hχ_sm
  have hχC_zero {z : ι → ℂ} (hz : z ∉ K0) : χC z = 0 := by
    simp [χC, image_eq_zero_of_notMem_tsupport fun hm ↦ hz (hχ_ts hm)]
  have hφ_cont : Continuous φ := hφ.continuous
  have hexp_cont : Continuous (fun z ↦ Real.exp (-φ z)) := Real.continuous_exp.comp hφ_cont.neg
  have hg_loc (i : ι) := locallyIntegrable_of_memLp_expWeightMeasure hφ_cont (hg_mem i)
  have hθ_loc := locallyIntegrable_of_memLp_expWeightMeasure hφ_cont hθ_mem
  have hg_symm : ∀ η : (ι → ℂ) → ℂ, ContDiff ℝ ∞ η → HasCompactSupport η → ∀ j k : ι,
      ∫ z, g k z * conjWirtingerDeriv η z (Pi.single j 1) ∂μ =
        ∫ z, g j z * conjWirtingerDeriv η z (Pi.single k 1) ∂μ :=
    fun _ hη hηc ↦ hg_closed.integral_mul_conjWirtingerDeriv_comm hη hηc (subset_univ _)
  let h (j : ι) (z : ι → ℂ) : ℂ := χC z * g j z
  have hsub {p a : (ι → ℂ) → ℂ} (hp : MemLp p 2 (expWeightMeasure μ φ)) (ha : Continuous a)
      (ha0 : ∀ z, z ∉ K0 → a z = 0) :=
    memLp_mul_of_memLp_expWeightMeasure_of_zero_outside hφ_cont hK0_cpt hp ha ha0
  have hh_prop (j : ι) := hsub (hg_mem j) hχC_sm.continuous fun _ ↦ hχC_zero
  have hh_loc (j : ι) : LocallyIntegrable (h j) μ := (hh_prop j).1.locallyIntegrable (by norm_num)
  have hdχ_zero (j : ι) {z : ι → ℂ} (hz : z ∉ K0) : dbarCoord χC j z = 0 ∧ wderivCoord χC j z = 0 :=
    by
    have hev : χC =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.1 fun hm ↦
      hz ((tsupport_comp_subset ofReal_zero χ).trans hχ_ts hm)
    exact ⟨by rw [dbarCoord, hev.conjWirtingerDeriv_eq, conjWirtingerDeriv_apply]; simp,
      by rw [wderivCoord, hev.wirtingerDeriv_eq, wirtingerDeriv_apply]; simp⟩
  have hsub_sum {F : ι → (ι → ℂ) → ℂ} (hF : ∀ j, MemLp (F j) 2 μ ∧ tsupport (F j) ⊆ K0) :
      MemLp (fun z ↦ ∑ j : ι, F j z) 2 μ ∧ tsupport (fun z ↦ ∑ j : ι, F j z) ⊆ K0 :=
    ⟨memLp_finsetSum Finset.univ fun j _ ↦ (hF j).1,
      closure_minimal (fun _ hz ↦ by_contra fun hz0 ↦ hz (Finset.sum_eq_zero fun j _ ↦
        image_eq_zero_of_notMem_tsupport fun hm ↦ hz0 ((hF j).2 hm))) hK0_cpt.isClosed⟩
  have hsub_diff {p q : (ι → ℂ) → ℂ} (hp : MemLp p 2 μ ∧ tsupport p ⊆ K0)
      (hq : MemLp q 2 μ ∧ tsupport q ⊆ K0) :
      MemLp (fun z ↦ p z - q z) 2 μ ∧ tsupport (fun z ↦ p z - q z) ⊆ K0 :=
    ⟨hp.1.sub hq.1, (tsupport_sub p q).trans (union_subset hp.2 hq.2)⟩
  have hcurl_prop (j k : ι) : MemLp (curlTerm j k) 2 μ ∧ tsupport (curlTerm j k) ⊆ K0 :=
    hsub_diff
      (hsub (hg_mem k) (continuous_conjWirtingerDeriv_of_contDiff (hχC_sm.of_le (by simp)) _)
        fun _ hz ↦ (hdχ_zero j hz).1)
      (hsub (hg_mem j) (continuous_conjWirtingerDeriv_of_contDiff (hχC_sm.of_le (by simp)) _)
        fun _ hz ↦ (hdχ_zero k hz).1)
  let dφ (j : ι) (z : ι → ℂ) : ℂ := wderivCoord (fun y ↦ (φ y : ℂ)) j z
  have hdφ_cont (j : ι) : Continuous (dφ j) :=
    continuous_wirtingerDeriv_of_contDiff (ofRealCLM.contDiff.comp (hφ.of_le (by norm_num))) _
  let rawDiv (z : ι → ℂ) : ℂ := divTerm z - ∑ j : ι, dφ j z * h j z
  have hdivTerm_prop : MemLp divTerm 2 μ ∧ tsupport divTerm ⊆ K0 :=
    hsub_diff (hsub hθ_mem hχC_sm.continuous fun _ ↦ hχC_zero)
      (hsub_sum fun j ↦
        hsub (hg_mem j) (continuous_wirtingerDeriv_of_contDiff (hχC_sm.of_le (by simp)) _)
          fun _ hz ↦ (hdχ_zero j hz).2)
  have hrawDiv_prop : MemLp rawDiv 2 μ ∧ tsupport rawDiv ⊆ K0 :=
    hsub_diff hdivTerm_prop (hsub_sum fun j ↦ by
      simpa only [show (fun z ↦ (dφ j * χC) z * g j z) = fun z ↦ dφ j z * h j z by
        ext; dsimp [h]; ring] using hsub (hg_mem j) ((hdφ_cont j).mul hχC_sm.continuous)
          fun _ hz ↦ by simp [hχC_zero hz])
  have hhm_sm (m : ℕ) (j : ι) : ContDiff ℝ ∞ (moll μ m (h j)) := contDiff_moll (hh_loc j) m
  have hhm_ts (m : ℕ) (j : ι) : tsupport (moll μ m (h j)) ⊆ closedBall 0 (R + 1) :=
    tsupport_moll_subset (hh_prop j).2 m
  have hlim_adj := tendsto_weightedDelBarAdjOne_moll_l2 hφ hh_prop hdivTerm_prop hrawDiv_prop
    fun m z ↦ by
      rw [weightedDelBarAdjOne_moll_cutoff_eq hφ hg_loc hθ_loc hg_div hχ_sm hh_loc m z,
        show divTerm z = rawDiv z + ∑ j : ι, dφ j z * h j z by simp [rawDiv]]
      simp only [h, rawDiv, divTerm, χC, dφ, mul_sub, sum_sub_distrib]
      ring
  have hapriori (m : ℕ) :
      ∑ j : ι, ∫ z, ‖moll μ m (h j) z‖ ^ 2 * (c z * Real.exp (-φ z)) ∂μ ≤
        (2 : ℝ)⁻¹ * ∑ j : ι, ∑ k : ι,
            ∫ z, ‖moll μ m (curlTerm j k) z‖ ^ 2 * Real.exp (-φ z) ∂μ +
          ∫ z, ‖weightedDelBarAdjOne φ (fun j ↦ moll μ m (h j)) z‖ ^ 2 * Real.exp (-φ z) ∂μ := by
    have hm_ineq := hormander_apriori_l2_one (μ := μ) isOpen_univ hφ.contDiffOn hc.continuousOn
      (fun z _ v ↦ hlevi z v) (fun j ↦ (hhm_sm m j).of_le (by simp))
      (fun j ↦ HasCompactSupport.of_support_subset_isCompact hB1_cpt
        ((subset_tsupport _).trans (hhm_ts m j)))
      (fun _ ↦ subset_univ _)
    have hRHS1_eq (j k : ι) :
        ∫ z, ‖conjWirtingerDeriv (moll μ m (h k)) z (Pi.single j 1) -
            conjWirtingerDeriv (moll μ m (h j)) z (Pi.single k 1)‖ ^ 2 * Real.exp (-φ z) ∂μ =
          ∫ z, ‖moll μ m (curlTerm j k) z‖ ^ 2 * Real.exp (-φ z) ∂μ :=
      integral_congr_ae (.of_forall fun z ↦ by
        dsimp only [h, curlTerm]
        rw [← dbarCoord, ← dbarCoord,
          conjWirtingerDeriv_moll_cutoff_sub_eq hg_loc hg_symm hχC_sm hh_loc m j k z])
    have hLHS_eq :
        ∑ j : ι, ∫ z, ‖moll μ m (h j) z‖ ^ 2 * (c z * Real.exp (-φ z)) ∂μ =
          ∫ z, c z * (∑ j : ι, ‖moll μ m (h j) z‖ ^ 2) * Real.exp (-φ z) ∂μ :=
      (integral_finsetSum Finset.univ
        (f := fun j z ↦ ‖moll μ m (h j) z‖ ^ 2 * (c z * Real.exp (-φ z))) fun j _ ↦
          (((hhm_sm m j).continuous.norm.pow 2).mul
            (hc.mul hexp_cont)).integrable_of_hasCompactSupport
            (.of_support_subset_isCompact hB1_cpt fun _ hz ↦ by_contra fun hz0 ↦
              hz (by simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hz0 (hhm_ts m j hm)])))
        |>.symm.trans (integral_congr_ae (.of_forall fun _ ↦ by
          dsimp only; simp only [mul_sum, sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring))
    rw [hLHS_eq]
    simpa only [hRHS1_eq] using hm_ineq
  have hineq_lim := le_of_tendsto_of_tendsto
    (tendsto_finsetSum Finset.univ fun j _ ↦
      tendsto_integral_norm_sq_mul_moll (hc.mul hexp_cont)
        (fun z ↦ mul_nonneg (hc_pos z).le (Real.exp_nonneg _)) (hh_prop j).1 (hh_prop j).2)
    (((tendsto_finsetSum Finset.univ fun j _ ↦ tendsto_finsetSum Finset.univ fun k _ ↦
      tendsto_integral_norm_sq_mul_moll hexp_cont (fun _ ↦ Real.exp_nonneg _)
        (hcurl_prop j k).1 (hcurl_prop j k).2).const_mul (2 : ℝ)⁻¹).add hlim_adj)
    (.of_forall hapriori)
  obtain ⟨Mc, hMc⟩ := hK0_cpt.exists_bound_of_continuousOn (hc.mul hexp_cont).continuousOn
  have hint_j (j : ι) :
      Integrable (fun z ↦ ‖χC z * g j z‖ ^ 2 * (c * fun z ↦ Real.exp (-φ z)) z) μ :=
    (((hh_prop j).1.integrable_norm_pow two_ne_zero).const_mul Mc).mono'
      (((hh_prop j).1.aestronglyMeasurable.norm.pow 2).mul
        (hc.mul hexp_cont).aestronglyMeasurable) (.of_forall fun z ↦ by
        by_cases hz : z ∈ K0
        · rw [norm_mul, norm_pow, norm_norm, mul_comm]
          exact mul_le_mul_of_nonneg_right (hMc z hz) (sq_nonneg _)
        · simp [hχC_zero hz])
  have hFn_eq :
      (fun z ↦ c z * (∑ j : ι, ‖χ z • g j z‖ ^ 2) * Real.exp (-φ z)) =
        fun z ↦ ∑ j : ι, ‖χC z * g j z‖ ^ 2 * (c * fun z ↦ Real.exp (-φ z)) z := by
    ext z
    have hh_eq (j : ι) : χC z * g j z = χ z • g j z := by simp [χC, real_smul]
    simp only [Pi.mul_apply, hh_eq, mul_sum, sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  refine ⟨hFn_eq ▸ integrable_finsetSum Finset.univ fun j _ ↦ hint_j j, ?_⟩
  rw [hFn_eq, integral_finsetSum Finset.univ fun j _ ↦ hint_j j]
  exact hineq_lim

end MollifierLemmas

end Complex
