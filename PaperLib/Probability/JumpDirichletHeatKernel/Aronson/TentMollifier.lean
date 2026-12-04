module

public import PaperLib.Probability.JumpDirichletHeatKernel.Aronson.JumpSemigroup

import PaperLib.Probability.JumpDirichletHeatKernel.DomainGeometry
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Compactly Supported Lipschitz Tent Mollifiers and $L^2$ Approximation

standard Lean axioms Euclidean tent mollifiers built from `ProbabilityTheory.unitTentProfile`,
with
$L^2$-contractivity, $L^2$-continuity of translations, strong $L^2$-convergence as
$\varepsilon \downarrow 0$, compact-support and global Lipschitz regularity of convolutions, and
density of compactly supported Lipschitz functions in $L^2(\mathbb{R}^d)$.
-/

@[expose] public section

open Filter MeasureTheory Set Topology PaperLib.ProbabilityTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Tent Mollifier and $L^2$ Approximation by Compactly Supported Lipschitz Functions -/

section TentMollifier

/-- Normalization constant $\int_{\mathbb{R}^d} \max(1 - \|z\|, 0)\,dz$ of `unitTentProfile`. -/
noncomputable def tentNormConst (d : ℕ) : ℝ :=
  ∫ z : EuclideanSpace ℝ (Fin d), unitTentProfile d z

lemma integrable_aronsonTent (d : ℕ) : Integrable (unitTentProfile d) volume :=
  (lipschitzWith_unitTentProfile d).continuous.integrable_of_hasCompactSupport
    (hasCompactSupport_unitTentProfile d)

lemma tentNormConst_pos (d : ℕ) : 0 < tentNormConst d := by
  have hvol : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) := by
    rw [volume_real_ball_eq d 0 (by norm_num)]
    exact mul_pos (by positivity) (volume_real_unitBall_pos d)
  have hball_lb : (1 / 2 : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) ≤
      ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2), unitTentProfile d z := by
    have hconst : ∫ _ in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2), (1 / 2 : ℝ) =
        (1 / 2 : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    rw [← hconst]
    refine setIntegral_mono_on (integrableOn_const Metric.isBounded_ball.measure_lt_top.ne)
      (integrable_aronsonTent d).integrableOn Metric.isOpen_ball.measurableSet fun z hz ↦ ?_
    rw [Metric.mem_ball, dist_zero_right] at hz
    rw [unitTentProfile_apply]
    exact (by linarith : (1 / 2 : ℝ) ≤ 1 - ‖z‖).trans (le_max_left _ _)
  have hle : ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2), unitTentProfile d z ≤
      tentNormConst d :=
    setIntegral_le_integral (integrable_aronsonTent d)
      (ae_of_all _ fun z ↦ unitTentProfile_nonneg d z)
  exact (mul_pos (by norm_num) hvol).trans_le (hball_lb.trans hle)

/-- Scaled compactly supported Lipschitz probability tent mollifier on $\mathbb{R}^d$. -/
noncomputable def tentMollifier (d : ℕ) (ε : ℝ) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (tentNormConst d * ε ^ d)⁻¹ * unitTentProfile d (ε⁻¹ • z)

/-- Evaluation formula for `tentMollifier`. -/
lemma tentMollifier_apply (d : ℕ) (ε : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    tentMollifier d ε z = (tentNormConst d * ε ^ d)⁻¹ * unitTentProfile d (ε⁻¹ • z) := rfl

/-- Evaluation of `tentMollifier` at the origin. -/
@[simp] lemma tentMollifier_zero (d : ℕ) (ε : ℝ) :
    tentMollifier d ε 0 = (tentNormConst d * ε ^ d)⁻¹ := by
  simp [tentMollifier, unitTentProfile_apply]

lemma tentMollifier_nonneg (d : ℕ) {ε : ℝ} (hε : 0 < ε) (z : EuclideanSpace ℝ (Fin d)) :
    0 ≤ tentMollifier d ε z :=
  mul_nonneg (inv_nonneg.mpr (mul_nonneg (tentNormConst_pos d).le (pow_nonneg hε.le d)))
    (unitTentProfile_nonneg d _)

lemma tentMollifier_eq_zero_of_le (d : ℕ) {ε : ℝ} (hε : 0 < ε)
    {z : EuclideanSpace ℝ (Fin d)} (hz : ε ≤ ‖z‖) :
    tentMollifier d ε z = 0 := by
  have hnorm : 1 ≤ ‖ε⁻¹ • z‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le)]
    exact (one_le_inv_mul₀ hε).mpr hz
  rw [tentMollifier, unitTentProfile_eq_zero_of_one_le hnorm, mul_zero]

lemma tsupport_tentMollifier_subset (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    tsupport (tentMollifier d ε) ⊆ Metric.closedBall 0 ε := by
  refine closure_minimal ?_ Metric.isClosed_closedBall
  intro z hz
  rw [Function.mem_support] at hz
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hgt; push Not at hgt
  exact hz (tentMollifier_eq_zero_of_le d hε hgt.le)

lemma hasCompactSupport_tentMollifier (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    HasCompactSupport (tentMollifier d ε) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 ε)
    (subset_closure.trans (tsupport_tentMollifier_subset d hε))

lemma lipschitzWith_tentMollifier (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    LipschitzWith (Real.toNNReal ((tentNormConst d * ε ^ d)⁻¹ * ε⁻¹)) (tentMollifier d ε) := by
  have hC_nn : 0 ≤ (tentNormConst d * ε ^ d)⁻¹ :=
    inv_nonneg.mpr (mul_nonneg (tentNormConst_pos d).le (pow_nonneg hε.le d))
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simp only [dist_eq_norm, Real.norm_eq_abs,
    Real.coe_toNNReal _ (mul_nonneg hC_nn (inv_nonneg.mpr hε.le)), tentMollifier]
  rw [← mul_sub, abs_mul, abs_of_nonneg hC_nn]
  have hlip := (lipschitzWith_unitTentProfile d).dist_le_mul (ε⁻¹ • x) (ε⁻¹ • y)
  simp only [NNReal.coe_one, one_mul, dist_eq_norm, Real.norm_eq_abs] at hlip
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le)] at hlip
  calc (tentNormConst d * ε ^ d)⁻¹ * |unitTentProfile d (ε⁻¹ • x) - unitTentProfile d (ε⁻¹ • y)|
      ≤ (tentNormConst d * ε ^ d)⁻¹ * (ε⁻¹ * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left hlip hC_nn
    _ = (tentNormConst d * ε ^ d)⁻¹ * ε⁻¹ * ‖x - y‖ := by ring

lemma integrable_tentMollifier (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Integrable (tentMollifier d ε) volume :=
  (lipschitzWith_tentMollifier d hε).continuous.integrable_of_hasCompactSupport
    (hasCompactSupport_tentMollifier d hε)

lemma integral_tentMollifier (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∫ z, tentMollifier d ε z = 1 := by
  simp only [tentMollifier, integral_const_mul]
  rw [Measure.integral_comp_inv_smul volume (unitTentProfile d) ε]
  simp only [finrank_euclideanSpace_fin, abs_of_pos (pow_pos hε d), smul_eq_mul]
  change (tentNormConst d * ε ^ d)⁻¹ * (ε ^ d * tentNormConst d) = 1
  have h1 : tentNormConst d ≠ 0 := (tentNormConst_pos d).ne'
  have h2 : ε ^ d ≠ 0 := (pow_pos hε d).ne'
  field_simp [h1, h2]

private lemma quasiMeasurePreserving_sub_prod (d : ℕ) :
    QuasiMeasurePreserving
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ q.1 - q.2)
      (volume.prod volume) volume :=
  Measure.quasiMeasurePreserving_fst.comp
    (measurePreserving_sub_prod (μ := volume) (ν := volume)).quasiMeasurePreserving

/-- Convolution mollification `(mollify ε f)(x) = ∫ tentMollifier d ε z * f (x - z) dz`. -/
noncomputable def mollify {d : ℕ} (ε : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ z, tentMollifier d ε z * f (x - z)

lemma mollify_eq_integral_sub {d : ℕ} {ε : ℝ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    mollify ε f x = ∫ y, tentMollifier d ε (x - y) * f y := by
  dsimp only [mollify]
  have h := integral_sub_left_eq_self (fun z ↦ tentMollifier d ε (x - z) * f z) volume x
  simpa only [sub_sub_cancel] using h

lemma aestronglyMeasurable_mollify {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : AEStronglyMeasurable f volume) :
    AEStronglyMeasurable (mollify ε f) volume := by
  have hη : AEStronglyMeasurable
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ tentMollifier d ε q.2)
      (volume.prod volume) :=
    (lipschitzWith_tentMollifier d hε).continuous.measurable.comp measurable_snd
      |>.aestronglyMeasurable
  have hf_sub : AEStronglyMeasurable
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ f (q.1 - q.2))
      (volume.prod volume) :=
    hf.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub_prod d)
  exact (hη.mul hf_sub).integral_prod_right'

private lemma integrable_prod_tentMollifier_mul_nonneg {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : Integrable h volume) (hh_nn : ∀ y, 0 ≤ h y) :
    Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      tentMollifier d ε q.2 * h (q.1 - q.2)) (volume.prod volume) := by
  have hη_m : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      tentMollifier d ε q.2) :=
    (lipschitzWith_tentMollifier d hε).continuous.measurable.comp measurable_snd
  have hh_sub : AEStronglyMeasurable
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ h (q.1 - q.2))
      (volume.prod volume) :=
    hh.aestronglyMeasurable.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub_prod d)
  have hsm : AEStronglyMeasurable
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        tentMollifier d ε q.2 * h (q.1 - q.2)) (volume.prod volume) :=
    hη_m.aestronglyMeasurable.mul hh_sub
  rw [integrable_prod_iff' hsm]
  refine ⟨ae_of_all _ fun z ↦ (hh.comp_sub_right z).const_mul (tentMollifier d ε z), ?_⟩
  have hinner : (fun z : EuclideanSpace ℝ (Fin d) ↦ ∫ x, ‖tentMollifier d ε z * h (x - z)‖) =
      fun z ↦ tentMollifier d ε z * ∫ x, h x := by
    ext z
    have hpt : (fun x ↦ ‖tentMollifier d ε z * h (x - z)‖) =
        fun x ↦ tentMollifier d ε z * h (x - z) :=
      funext fun x ↦ Real.norm_of_nonneg (mul_nonneg (tentMollifier_nonneg d hε z) (hh_nn _))
    rw [hpt, integral_const_mul, integral_sub_right_eq_self h z]
  rw [hinner]
  exact (integrable_tentMollifier d hε).mul_const _

/-- $L^2$-contractivity of `mollify ε`. -/
theorem memLp_two_mollify_and_integral_sq_le {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : MemLp f 2 volume) :
    MemLp (mollify ε f) 2 volume ∧ ∫ x, (mollify ε f x) ^ 2 ≤ ∫ x, (f x) ^ 2 := by
  have hsm := aestronglyMeasurable_mollify hε hf.aestronglyMeasurable
  have hf_sq : Integrable (fun y ↦ (f y) ^ 2) volume :=
    (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf
  have hprod := integrable_prod_tentMollifier_mul_nonneg hε hf_sq (fun _ ↦ sq_nonneg _)
  have hprod_left := (integrable_prod_iff hprod.aestronglyMeasurable).mp hprod
  have hpt_ae : ∀ᵐ x, (mollify ε f x) ^ 2 ≤ ∫ z, tentMollifier d ε z * (f (x - z)) ^ 2 := by
    filter_upwards [hprod_left.1] with x hx_int
    have hη_m : Measurable (tentMollifier d ε) :=
      (lipschitzWith_tentMollifier d hε).continuous.measurable
    have hsqrt_m : Measurable (fun z ↦ Real.sqrt (tentMollifier d ε z)) :=
      Real.continuous_sqrt.measurable.comp hη_m
    have hmem1 : MemLp (fun z ↦ Real.sqrt (tentMollifier d ε z)) 2 volume := by
      rw [memLp_two_iff_integrable_sq hsqrt_m.aestronglyMeasurable]
      exact (integrable_tentMollifier d hε).congr (ae_of_all _ fun z ↦ by
        dsimp only; rw [Real.sq_sqrt (tentMollifier_nonneg d hε z)])
    have hf_sub_sm : AEStronglyMeasurable (fun z ↦ f (x - z)) volume :=
      hf.aestronglyMeasurable.comp_quasiMeasurePreserving
        (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving
    have hmul_sm : AEStronglyMeasurable (fun z ↦ Real.sqrt (tentMollifier d ε z) * f (x - z))
        volume := hsqrt_m.aestronglyMeasurable.mul hf_sub_sm
    have hmem2 : MemLp (fun z ↦ Real.sqrt (tentMollifier d ε z) * f (x - z)) 2 volume := by
      rw [memLp_two_iff_integrable_sq hmul_sm]
      exact hx_int.congr (ae_of_all _ fun z ↦ by
        dsimp only; rw [mul_pow, Real.sq_sqrt (tentMollifier_nonneg d hε z)])
    have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hmem1 hmem2
    have h1 : (fun z ↦ Real.sqrt (tentMollifier d ε z) *
        (Real.sqrt (tentMollifier d ε z) * f (x - z))) =
        fun z ↦ tentMollifier d ε z * f (x - z) := by
      ext z; rw [← mul_assoc, Real.mul_self_sqrt (tentMollifier_nonneg d hε z)]
    have h2 : (fun z ↦ (Real.sqrt (tentMollifier d ε z)) ^ 2) = tentMollifier d ε := by
      ext z; exact Real.sq_sqrt (tentMollifier_nonneg d hε z)
    have h3 : (fun z ↦ (Real.sqrt (tentMollifier d ε z) * f (x - z)) ^ 2) =
        fun z ↦ tentMollifier d ε z * (f (x - z)) ^ 2 := by
      ext z; rw [mul_pow, Real.sq_sqrt (tentMollifier_nonneg d hε z)]
    rw [h1, h2, h3, integral_tentMollifier d hε, one_mul] at hcs
    exact hcs
  have hdom_int : Integrable (fun x ↦ ∫ z, tentMollifier d ε z * (f (x - z)) ^ 2) volume :=
    hprod_left.2.congr (ae_of_all _ fun x ↦ by
      dsimp only
      have hpt : (fun z ↦ ‖tentMollifier d ε z * (f (x - z)) ^ 2‖) =
          fun z ↦ tentMollifier d ε z * (f (x - z)) ^ 2 :=
        funext fun z ↦ Real.norm_of_nonneg (mul_nonneg (tentMollifier_nonneg d hε z) (sq_nonneg _))
      rw [hpt])
  have hsq_int : Integrable (fun x ↦ (mollify ε f x) ^ 2) volume := by
    refine hdom_int.mono' (hsm.pow 2) ?_
    filter_upwards [hpt_ae] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hx
  refine ⟨(memLp_two_iff_integrable_sq hsm).mpr hsq_int, ?_⟩
  have hle := integral_mono_ae hsq_int hdom_int hpt_ae
  rw [integral_integral_swap hprod] at hle
  refine hle.trans_eq ?_
  have hinner : (fun z ↦ ∫ x, tentMollifier d ε z * (f (x - z)) ^ 2) =
      fun z ↦ tentMollifier d ε z * ∫ x, (f x) ^ 2 := by
    ext z; rw [integral_const_mul, integral_sub_right_eq_self (fun y ↦ (f y) ^ 2) z]
  rw [hinner, integral_mul_const, integral_tentMollifier d hε, one_mul]

/-- $L^2$-continuity of translations on $\mathbb{R}^d$. -/
theorem tendsto_integral_sq_sub_translate {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : MemLp f 2 volume) :
    Tendsto (fun z : EuclideanSpace ℝ (Fin d) ↦ ∫ x, (f (x - z) - f x) ^ 2) (nhds 0) (nhds 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hf_r : MemLp f (ENNReal.ofReal 2) volume := by
    simpa [ENNReal.ofReal_ofNat] using hf
  obtain ⟨g, hg_supp, hg_err, hg_cont, hg_mem_r⟩ :=
    hf_r.exists_hasCompactSupport_integral_rpow_sub_le (p := 2) two_pos (ε := ε / 24)
      (by positivity)
  have hg_mem : MemLp g 2 volume := by simpa [ENNReal.ofReal_ofNat] using hg_mem_r
  have hg_err_sq : ∫ x, (f x - g x) ^ 2 ≤ ε / 24 := by
    refine le_trans ?_ hg_err
    refine le_of_eq (integral_congr_ae (ae_of_all _ fun x ↦ ?_))
    dsimp only; rw [Real.norm_eq_abs, Real.rpow_two, sq_abs]
  obtain ⟨R, hR⟩ := hg_supp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  let B : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 (max R 0 + 1)
  have hB_fin : volume B ≠ ⊤ := Metric.isBounded_closedBall.measure_lt_top.ne
  have hB_vol_nn : 0 ≤ volume.real B := measureReal_nonneg
  have huc : UniformContinuous g := hg_supp.uniformContinuous_of_continuous hg_cont
  let η : ℝ := Real.sqrt (ε / (6 * (volume.real B + 1)))
  have hη_pos : 0 < η := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp huc η hη_pos
  rw [Metric.eventually_nhds_iff]
  refine ⟨min δ 1, lt_min hδ_pos zero_lt_one, fun z hz ↦ ?_⟩
  rw [dist_zero_right] at hz
  have hz_δ : ‖z‖ < δ := hz.trans_le (min_le_left _ _)
  have hz_1 : ‖z‖ < 1 := hz.trans_le (min_le_right _ _)
  have hfg_int : Integrable (fun x ↦ (f x - g x) ^ 2) volume :=
    (memLp_two_iff_integrable_sq (hf.sub hg_mem).aestronglyMeasurable).mp (hf.sub hg_mem)
  have hf_tr : MemLp (fun x ↦ f (x - z)) 2 volume := by
    simpa only [Function.comp_def, sub_eq_add_neg] using
      hf.comp_measurePreserving (measurePreserving_add_right volume (-z))
  have hg_tr : MemLp (fun x ↦ g (x - z)) 2 volume := by
    simpa only [Function.comp_def, sub_eq_add_neg] using
      hg_mem.comp_measurePreserving (measurePreserving_add_right volume (-z))
  have h1_int : Integrable (fun x ↦ (f (x - z) - g (x - z)) ^ 2) volume :=
    hfg_int.comp_sub_right z
  have h2_int : Integrable (fun x ↦ (g (x - z) - g x) ^ 2) volume :=
    (memLp_two_iff_integrable_sq (hg_tr.sub hg_mem).aestronglyMeasurable).mp (hg_tr.sub hg_mem)
  have hmain_int : Integrable (fun x ↦ (f (x - z) - f x) ^ 2) volume :=
    (memLp_two_iff_integrable_sq (hf_tr.sub hf).aestronglyMeasurable).mp (hf_tr.sub hf)
  have htri : ∀ x, (f (x - z) - f x) ^ 2 ≤
      3 * ((f (x - z) - g (x - z)) ^ 2 + (g (x - z) - g x) ^ 2 + (f x - g x) ^ 2) := fun x ↦ by
    nlinarith [sq_nonneg ((f (x - z) - g (x - z)) - (g (x - z) - g x)),
      sq_nonneg ((f (x - z) - g (x - z)) + (f x - g x)),
      sq_nonneg ((g (x - z) - g x) + (f x - g x))]
  have hstep1 : ∫ x, (f (x - z) - f x) ^ 2 ≤
      3 * ((∫ x, (f (x - z) - g (x - z)) ^ 2) + (∫ x, (g (x - z) - g x) ^ 2) +
        (∫ x, (f x - g x) ^ 2)) := by
    have h12 : Integrable (fun x ↦ (f (x - z) - g (x - z)) ^ 2 + (g (x - z) - g x) ^ 2) volume :=
      h1_int.add h2_int
    have h123 : Integrable (fun x ↦ ((f (x - z) - g (x - z)) ^ 2 + (g (x - z) - g x) ^ 2) +
        (f x - g x) ^ 2) volume := h12.add hfg_int
    refine (integral_mono hmain_int (h123.const_mul 3) htri).trans_eq ?_
    rw [integral_const_mul, integral_add h12 hfg_int, integral_add h1_int h2_int]
  have hshift : ∫ x, (f (x - z) - g (x - z)) ^ 2 = ∫ x, (f x - g x) ^ 2 :=
    integral_sub_right_eq_self (fun y ↦ (f y - g y) ^ 2) z
  have hg_diff_le : ∫ x, (g (x - z) - g x) ^ 2 ≤ ε / 6 := by
    have hpt : ∀ x, (g (x - z) - g x) ^ 2 ≤ B.indicator (fun _ ↦ η ^ 2) x := by
      intro x
      by_cases hx : x ∈ B
      · simp only [Set.indicator_of_mem hx]
        have hd : dist (x - z) x < δ := by
          rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hz_δ
        have hgd : |g (x - z) - g x| < η := by simpa [Real.dist_eq] using hδ hd
        simpa [sq_abs] using (pow_le_pow_left₀ (abs_nonneg _) hgd.le 2)
      · simp only [Set.indicator_of_notMem hx]
        have hx_gt : max R 0 + 1 < ‖x‖ := by
          simpa [B, Metric.mem_closedBall, dist_zero_right] using hx
        have hx_out : x ∉ tsupport g := fun hmem ↦ by
          have := hR hmem
          rw [Metric.mem_closedBall, dist_zero_right] at this
          linarith [le_max_left R 0]
        have hxz_out : x - z ∉ tsupport g := fun hmem ↦ by
          have h1 := hR hmem
          rw [Metric.mem_closedBall, dist_zero_right] at h1
          have h2 : ‖x‖ ≤ ‖x - z‖ + ‖z‖ := by simpa using norm_add_le (x - z) z
          linarith [le_max_left R 0]
        rw [image_eq_zero_of_notMem_tsupport hxz_out, image_eq_zero_of_notMem_tsupport hx_out,
          sub_self, sq, zero_mul]
    have hind_int : Integrable (B.indicator (fun _ : EuclideanSpace ℝ (Fin d) ↦ η ^ 2)) volume :=
      (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).mpr
        (integrableOn_const hB_fin)
    refine (integral_mono h2_int hind_int hpt).trans ?_
    rw [integral_indicator Metric.isClosed_closedBall.measurableSet, setIntegral_const, smul_eq_mul,
      Real.sq_sqrt (by positivity)]
    have hle1 : volume.real B * (ε / (6 * (volume.real B + 1))) ≤
        (volume.real B + 1) * (ε / (6 * (volume.real B + 1))) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    refine hle1.trans_eq ?_
    have hne : volume.real B + 1 ≠ 0 := by linarith
    field_simp [hne]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
  rw [hshift] at hstep1
  linarith

/-- Strong $L^2$-convergence of `mollify ε f` to `f` as $\varepsilon \downarrow 0$. -/
theorem tendsto_integral_sq_mollify_sub {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : MemLp f 2 volume) :
    Tendsto (fun ε : ℝ ↦ ∫ x, (mollify ε f x - f x) ^ 2) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro δ hδ
  obtain ⟨r, hr_pos, hr⟩ :=
    Metric.tendsto_nhds_nhds.mp (tendsto_integral_sq_sub_translate hf) (δ / 2) (half_pos hδ)
  refine ⟨r, hr_pos, fun ε hε hεr ↦ ?_⟩
  have hε0 : 0 < ε := hε
  have hε_lt_r : ε < r := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε0] at hεr; exact hεr
  have hm_mem := (memLp_two_mollify_and_integral_sq_le hε0 hf).1
  have hdiff_int : Integrable (fun x ↦ (mollify ε f x - f x) ^ 2) volume :=
    (memLp_two_iff_integrable_sq (hm_mem.sub hf).aestronglyMeasurable).mp (hm_mem.sub hf)
  have hf_sq : Integrable (fun y ↦ (f y) ^ 2) volume :=
    (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf
  have hprod1 := integrable_prod_tentMollifier_mul_nonneg hε0 hf_sq (fun _ ↦ sq_nonneg _)
  have hprod2 : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      tentMollifier d ε q.2 * (f q.1) ^ 2) (volume.prod volume) :=
    (hf_sq.mul_prod (integrable_tentMollifier d hε0)).congr
      (ae_of_all _ fun q ↦ by dsimp only; ring)
  have hη_m : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      tentMollifier d ε q.2) :=
    (lipschitzWith_tentMollifier d hε0).continuous.measurable.comp measurable_snd
  have hf_sub_sm : AEStronglyMeasurable
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ f (q.1 - q.2))
      (volume.prod volume) :=
    hf.aestronglyMeasurable.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub_prod d)
  have hf_fst_sm : AEStronglyMeasurable
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ f q.1)
      (volume.prod volume) :=
    hf.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have hprod_diff : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      tentMollifier d ε q.2 * (f (q.1 - q.2) - f q.1) ^ 2) (volume.prod volume) := by
    refine ((hprod1.add hprod2).const_mul 2).mono'
      (hη_m.aestronglyMeasurable.mul ((hf_sub_sm.sub hf_fst_sm).pow 2)) (ae_of_all _ fun q ↦ ?_)
    have hη_nn := tentMollifier_nonneg d hε0 q.2
    rw [Real.norm_of_nonneg (mul_nonneg hη_nn (sq_nonneg _))]
    have hsq : (f (q.1 - q.2) - f q.1) ^ 2 ≤ 2 * ((f (q.1 - q.2)) ^ 2 + (f q.1) ^ 2) := by
      nlinarith [sq_nonneg (f (q.1 - q.2) + f q.1)]
    have h1 := mul_le_mul_of_nonneg_left hsq hη_nn
    simpa [Pi.add_apply, mul_add] using h1.trans_eq (by ring)
  have hprod_left := (integrable_prod_iff hprod_diff.aestronglyMeasurable).mp hprod_diff
  have hpt_ae : ∀ᵐ x, (mollify ε f x - f x) ^ 2 ≤
      ∫ z, tentMollifier d ε z * (f (x - z) - f x) ^ 2 := by
    filter_upwards [hprod_left.1, (integrable_prod_iff hprod1.aestronglyMeasurable).mp hprod1 |>.1]
      with x hx_diff hx_1
    have hsqrt_m : Measurable (fun z ↦ Real.sqrt (tentMollifier d ε z)) :=
      Real.continuous_sqrt.measurable.comp (lipschitzWith_tentMollifier d hε0).continuous.measurable
    have hmem1 : MemLp (fun z ↦ Real.sqrt (tentMollifier d ε z)) 2 volume := by
      rw [memLp_two_iff_integrable_sq hsqrt_m.aestronglyMeasurable]
      exact (integrable_tentMollifier d hε0).congr (ae_of_all _ fun z ↦ by
        dsimp only; rw [Real.sq_sqrt (tentMollifier_nonneg d hε0 z)])
    have hf_xsub_sm : AEStronglyMeasurable (fun z ↦ f (x - z) - f x) volume :=
      (hf.aestronglyMeasurable.comp_quasiMeasurePreserving
        (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving).sub
        aestronglyMeasurable_const
    have hmul2_sm : AEStronglyMeasurable
        (fun z ↦ Real.sqrt (tentMollifier d ε z) * (f (x - z) - f x)) volume :=
      hsqrt_m.aestronglyMeasurable.mul hf_xsub_sm
    have hmem2 : MemLp (fun z ↦ Real.sqrt (tentMollifier d ε z) * (f (x - z) - f x)) 2 volume := by
      rw [memLp_two_iff_integrable_sq hmul2_sm]
      exact hx_diff.congr (ae_of_all _ fun z ↦ by
        dsimp only; rw [mul_pow, Real.sq_sqrt (tentMollifier_nonneg d hε0 z)])
    have hmulf_sm : AEStronglyMeasurable
        (fun z ↦ Real.sqrt (tentMollifier d ε z) * f (x - z)) volume :=
      hsqrt_m.aestronglyMeasurable.mul (hf.aestronglyMeasurable.comp_quasiMeasurePreserving
        (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving)
    have hmem_f : MemLp (fun z ↦ Real.sqrt (tentMollifier d ε z) * f (x - z)) 2 volume := by
      rw [memLp_two_iff_integrable_sq hmulf_sm]
      exact hx_1.congr (ae_of_all _ fun z ↦ by
        dsimp only; rw [mul_pow, Real.sq_sqrt (tentMollifier_nonneg d hε0 z)])
    have hint_fx : Integrable (fun z ↦ tentMollifier d ε z * f (x - z)) volume := by
      have hmul := hmem1.integrable_mul hmem_f
      exact hmul.congr (ae_of_all _ fun z ↦ by
        dsimp only [Pi.mul_apply]
        rw [← mul_assoc, Real.mul_self_sqrt (tentMollifier_nonneg d hε0 z)])
    have hrew : mollify ε f x - f x = ∫ z, tentMollifier d ε z * (f (x - z) - f x) := by
      dsimp only [mollify]
      have hc : f x = ∫ z, tentMollifier d ε z * f x := by
        rw [integral_mul_const, integral_tentMollifier d hε0, one_mul]
      conv_lhs => rw [hc]
      rw [← integral_sub hint_fx ((integrable_tentMollifier d hε0).mul_const (f x))]
      exact integral_congr_ae (ae_of_all _ fun z ↦ by ring)
    rw [hrew]
    have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hmem1 hmem2
    have h1 : (fun z ↦ Real.sqrt (tentMollifier d ε z) *
        (Real.sqrt (tentMollifier d ε z) * (f (x - z) - f x))) =
        fun z ↦ tentMollifier d ε z * (f (x - z) - f x) := by
      ext z; rw [← mul_assoc, Real.mul_self_sqrt (tentMollifier_nonneg d hε0 z)]
    have h2 : (fun z ↦ (Real.sqrt (tentMollifier d ε z)) ^ 2) = tentMollifier d ε := by
      ext z; exact Real.sq_sqrt (tentMollifier_nonneg d hε0 z)
    have h3 : (fun z ↦ (Real.sqrt (tentMollifier d ε z) * (f (x - z) - f x)) ^ 2) =
        fun z ↦ tentMollifier d ε z * (f (x - z) - f x) ^ 2 := by
      ext z; rw [mul_pow, Real.sq_sqrt (tentMollifier_nonneg d hε0 z)]
    rw [h1, h2, h3, integral_tentMollifier d hε0, one_mul] at hcs
    exact hcs
  have hdom_int : Integrable (fun x ↦ ∫ z, tentMollifier d ε z * (f (x - z) - f x) ^ 2) volume :=
    hprod_left.2.congr (ae_of_all _ fun x ↦ by
      dsimp only
      have hpt : (fun z ↦ ‖tentMollifier d ε z * (f (x - z) - f x) ^ 2‖) =
          fun z ↦ tentMollifier d ε z * (f (x - z) - f x) ^ 2 :=
        funext fun z ↦ Real.norm_of_nonneg (mul_nonneg (tentMollifier_nonneg d hε0 z) (sq_nonneg _))
      rw [hpt])
  have hstep1 := integral_mono_ae hdiff_int hdom_int hpt_ae
  rw [integral_integral_swap hprod_diff] at hstep1
  have hinner_int : Integrable (fun z ↦ ∫ x, tentMollifier d ε z * (f (x - z) - f x) ^ 2) volume :=
    hprod_diff.swap.integral_prod_left
  have hball_le : ∀ z, ∫ x, tentMollifier d ε z * (f (x - z) - f x) ^ 2 ≤
      tentMollifier d ε z * (δ / 2) := by
    intro z
    by_cases hz : ‖z‖ < r
    · rw [integral_const_mul]
      have hlt := hr (by simpa [dist_zero_right] using hz)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at hlt
      exact mul_le_mul_of_nonneg_left hlt.le (tentMollifier_nonneg d hε0 z)
    · have hzero : tentMollifier d ε z = 0 :=
        tentMollifier_eq_zero_of_le d hε0 (hε_lt_r.le.trans (not_lt.mp hz))
      simp [hzero]
  have hbound : ∫ z, ∫ x, tentMollifier d ε z * (f (x - z) - f x) ^ 2 ≤ δ / 2 := by
    refine (integral_mono hinner_int ((integrable_tentMollifier d hε0).mul_const (δ / 2))
      hball_le).trans_eq ?_
    rw [integral_mul_const, integral_tentMollifier d hε0, one_mul]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
  linarith

/-- If $f$ vanishes outside $\overline{B}(0, R)$, then `mollify ε f` is compactly supported inside
$\overline{B}(0, R + \varepsilon)$. -/
lemma hasCompactSupport_mollify_of_support_subset {d : ℕ} {ε R : ℝ} (hε : 0 < ε)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hsupp : ∀ x, R < ‖x‖ → f x = 0) :
    HasCompactSupport (mollify ε f) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (R + ε)) ?_
  intro x hx
  rw [Function.mem_support] at hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hgt; push Not at hgt
  apply hx
  rw [mollify_eq_integral_sub]
  have hzero : (fun y ↦ tentMollifier d ε (x - y) * f y) = fun _ ↦ 0 := by
    ext y
    by_cases hy : R < ‖y‖
    · simp [hsupp y hy]
    · push Not at hy
      have hsub : ε ≤ ‖x - y‖ := by
        have htri : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by simpa using norm_add_le (x - y) y
        linarith
      simp [tentMollifier_eq_zero_of_le d hε hsub]
  rw [hzero, integral_zero]

/-- If $f \in L^1(\mathbb{R}^d)$, then `mollify ε f` is globally Lipschitz. -/
lemma lipschitzWith_mollify_of_integrable {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Integrable f volume) :
    LipschitzWith
      (Real.toNNReal (((tentNormConst d * ε ^ d)⁻¹ * ε⁻¹) * ∫ y, |f y|))
      (mollify ε f) := by
  have hL_nn : 0 ≤ (tentNormConst d * ε ^ d)⁻¹ * ε⁻¹ := by
    have := tentNormConst_pos d; positivity
  have hI_nn : 0 ≤ ∫ y, |f y| := integral_nonneg fun _ ↦ abs_nonneg _
  rw [lipschitzWith_iff_dist_le_mul]
  intro x x'
  simp only [dist_eq_norm, Real.norm_eq_abs]
  rw [Real.coe_toNNReal _ (mul_nonneg hL_nn hI_nn)]
  rw [mollify_eq_integral_sub, mollify_eq_integral_sub]
  have hbdd : ∀ z, |tentMollifier d ε z| ≤ (tentNormConst d * ε ^ d)⁻¹ := fun z ↦ by
    rw [abs_of_nonneg (tentMollifier_nonneg d hε z), tentMollifier]
    have hu : unitTentProfile d (ε⁻¹ • z) ≤ 1 := by
      rw [unitTentProfile_apply]; exact max_le (by linarith [norm_nonneg (ε⁻¹ • z)]) zero_le_one
    exact mul_le_of_le_one_right (by have := tentNormConst_pos d; positivity) hu
  have hint_pt : ∀ u : EuclideanSpace ℝ (Fin d),
      Integrable (fun y ↦ tentMollifier d ε (u - y) * f y) volume := fun u ↦ by
    have hη_m : Measurable (fun y ↦ tentMollifier d ε (u - y)) :=
      (lipschitzWith_tentMollifier d hε).continuous.measurable.comp
        (measurable_const.sub measurable_id)
    refine (hf.abs.const_mul (tentNormConst d * ε ^ d)⁻¹).mono'
      (hη_m.aestronglyMeasurable.mul hf.aestronglyMeasurable) (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hbdd _) (abs_nonneg _)
  rw [← integral_sub (hint_pt x) (hint_pt x')]
  have hsub_pt : (fun y ↦ tentMollifier d ε (x - y) * f y - tentMollifier d ε (x' - y) * f y) =
      fun y ↦ (tentMollifier d ε (x - y) - tentMollifier d ε (x' - y)) * f y := by
    ext y; ring
  rw [hsub_pt]
  refine abs_integral_le_integral_abs.trans ?_
  have hle_pt : ∀ y, |(tentMollifier d ε (x - y) - tentMollifier d ε (x' - y)) * f y| ≤
      (((tentNormConst d * ε ^ d)⁻¹ * ε⁻¹) * ‖x - x'‖) * |f y| := fun y ↦ by
    rw [abs_mul]
    have hlip := (lipschitzWith_tentMollifier d hε).dist_le_mul (x - y) (x' - y)
    simp only [dist_eq_norm, Real.norm_eq_abs, sub_sub_sub_cancel_right] at hlip
    rw [Real.coe_toNNReal _ hL_nn] at hlip
    exact mul_le_mul_of_nonneg_right hlip (abs_nonneg _)
  have hint_sub : Integrable
      (fun y ↦ |(tentMollifier d ε (x - y) - tentMollifier d ε (x' - y)) * f y|) volume := by
    have h1 := ((hint_pt x).sub (hint_pt x')).abs
    exact h1.congr (ae_of_all _ fun y ↦ by dsimp only [Pi.sub_apply]; congr 1; ring)
  refine (integral_mono hint_sub
    (hf.abs.const_mul (((tentNormConst d * ε ^ d)⁻¹ * ε⁻¹) * ‖x - x'‖)) hle_pt).trans_eq ?_
  rw [integral_const_mul]; ring

/-- Density of compactly supported Lipschitz functions in $L^2(\mathbb{R}^d)$. -/
theorem exists_lipschitzWith_hasCompactSupport_integral_sq_sub_lt {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : MemLp f 2 volume) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (K : ℝ≥0) (g : EuclideanSpace ℝ (Fin d) → ℝ),
      HasCompactSupport g ∧ LipschitzWith K g ∧ ∫ x, (f x - g x) ^ 2 < δ := by
  have hf_r : MemLp f (ENNReal.ofReal 2) volume := by simpa [ENNReal.ofReal_ofNat] using hf
  obtain ⟨h, hh_supp, hh_err, hh_cont, hh_mem_r⟩ :=
    hf_r.exists_hasCompactSupport_integral_rpow_sub_le (p := 2) two_pos (ε := δ / 4) (by positivity)
  have hh_mem : MemLp h 2 volume := by simpa [ENNReal.ofReal_ofNat] using hh_mem_r
  have hh_int : Integrable h volume := hh_cont.integrable_of_hasCompactSupport hh_supp
  obtain ⟨R, hR⟩ := hh_supp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  obtain ⟨r, hr_pos, hr⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (tendsto_integral_sq_mollify_sub hh_mem) (δ / 4) (by positivity)
  let ε : ℝ := r / 2
  have hε_pos : 0 < ε := half_pos hr_pos
  have hε_err : ∫ x, (mollify ε h x - h x) ^ 2 < δ / 4 := by
    have hlt := hr hε_pos (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]; exact half_lt_self hr_pos)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at hlt
    exact hlt
  have hm_supp : HasCompactSupport (mollify ε h) :=
    hasCompactSupport_mollify_of_support_subset (R := R) hε_pos fun x hx ↦
      image_eq_zero_of_notMem_tsupport fun hmem ↦ by
        have := hR hmem
        rw [Metric.mem_closedBall, dist_zero_right] at this
        linarith
  have hm_lip := lipschitzWith_mollify_of_integrable hε_pos hh_int
  have hm_mem : MemLp (mollify ε h) 2 volume :=
    (memLp_two_mollify_and_integral_sq_le hε_pos hh_mem).1
  refine ⟨_, mollify ε h, hm_supp, hm_lip, ?_⟩
  have h1_int : Integrable (fun x ↦ (f x - h x) ^ 2) volume :=
    (memLp_two_iff_integrable_sq (hf.sub hh_mem).aestronglyMeasurable).mp (hf.sub hh_mem)
  have h2_int : Integrable (fun x ↦ (mollify ε h x - h x) ^ 2) volume :=
    (memLp_two_iff_integrable_sq (hm_mem.sub hh_mem).aestronglyMeasurable).mp (hm_mem.sub hh_mem)
  have hmain_int : Integrable (fun x ↦ (f x - mollify ε h x) ^ 2) volume :=
    (memLp_two_iff_integrable_sq (hf.sub hm_mem).aestronglyMeasurable).mp (hf.sub hm_mem)
  have htri : ∀ x, (f x - mollify ε h x) ^ 2 ≤
      2 * ((f x - h x) ^ 2 + (mollify ε h x - h x) ^ 2) := fun x ↦ by
    nlinarith [sq_nonneg ((f x - h x) + (mollify ε h x - h x))]
  have h12_int : Integrable (fun x ↦ (f x - h x) ^ 2 + (mollify ε h x - h x) ^ 2) volume :=
    h1_int.add h2_int
  have hstep := integral_mono hmain_int (h12_int.const_mul 2) htri
  rw [integral_const_mul, integral_add h1_int h2_int] at hstep
  have hh_err_sq : ∫ x, (f x - h x) ^ 2 ≤ δ / 4 := by
    refine le_trans ?_ hh_err
    refine le_of_eq (integral_congr_ae (ae_of_all _ fun x ↦ ?_))
    dsimp only; rw [Real.norm_eq_abs, Real.rpow_two, sq_abs]
  linarith

end TentMollifier

end ProbabilityTheory

