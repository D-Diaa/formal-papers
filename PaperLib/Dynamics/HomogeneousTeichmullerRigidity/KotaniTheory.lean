module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.KotaniLyapunov

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Restrict
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Kotani Theory and Positivity of the Spectral Density Determinant

This module completes Kotani's theory for analytic one-frequency quasiperiodic Schrödinger
operators, building on `KotaniLyapunov`:
1. The exact imaginary-energy derivative formula
   $\partial_\varepsilon L(\alpha, E + i\varepsilon) =
     \int \frac{\varepsilon}{(t-E)^2+\varepsilon^2}\, dN_{\alpha,v}(t)$
   via a $1$-periodic coboundary identity for $m_+' / m_+$.
2. Measurability of the zero-Lyapunov set
   $\mathcal{Z}_{\alpha, v} = \{E \in \mathbb{R} : L(\alpha, E) = 0\}$,
   upper semicontinuity $\lim_{\delta \downarrow 0} L(\alpha, E + i\delta) = 0$ on
   $\mathcal{Z}_{\alpha, v}$, and a uniform $L^1$ bound on
   $2 L(\alpha, E + i\varepsilon) / \varepsilon$ over $\mathcal{Z}_{\alpha, v}$.
3. Joint product-space Fatou argument yielding Kotani's positivity theorem: for a.e.
   $x \in (0, 1]$ and a.e. $E \in \mathcal{Z}_{\alpha, v}$, $\det R_{V_x}(0; E) > 0$.

## Main declarations

- `Dynamics.hasDerivAt_complexifiedLyapunov_im`: exact derivative
  $\partial_\varepsilon L(\alpha, E + i\varepsilon)$ as the Poisson integral of `idsMeasure`.
- `Dynamics.zeroLyapunovSet`, `Dynamics.measurable_complexifiedLyapunov_real`,
  `Dynamics.measurableSet_zeroLyapunovSet`: the zero-Lyapunov set and its measurability.
- `Dynamics.kotani_ae_det_spectralDensityMatrix_pos`: Kotani's positivity of $\det R_{V_x}(0; E)$
  for a.e. phase $x \in (0, 1]$ and a.e. energy $E \in \mathcal{Z}_{\alpha, v}$.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Real Complex PaperLib.Dynamics
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Dynamics

local notation "Mat2ℂ" => Matrix (Fin 2) (Fin 2) ℂ

/-! ### 1. Derivative Formula $\partial_\varepsilon L(\alpha, E + i\varepsilon)$ -/

section LyapunovDerivative

private lemma greensFn_zero_zero_shift_eq_one_one {δ₀ : ℝ} {v : ℂ → ℂ}
    (hv : IsAnalyticPotential δ₀ v) (α : ℝ) {z : ℂ} (hz : 0 < z.im) (x : ℝ) :
    greensFn (qpPotential α v (x + α)) z 0 0 = greensFn (qpPotential α v x) z 1 1 := by
  rw [greensFn_zero_zero _ hz, greensFn_one_one _ hz]
  set mP := weylMPlus (qpPotential α v x) z
  set mP1 := weylMPlus (qpPotential α v (x + α)) z
  set mM := weylMMinus (qpPotential α v x) z
  set mM1 := weylMMinus (qpPotential α v (x + α)) z
  have hmP_ne : mP ≠ 0 := weylMPlus_ne_zero _ hz
  have hmM1_ne : mM1 ≠ 0 := weylMMinus_ne_zero _ hz
  have hD0 : 1 - mM * mP ≠ 0 := one_sub_weylMMinus_mul_weylMPlus_ne_zero _ hz
  have hD1 : 1 - mM1 * mP1 ≠ 0 := one_sub_weylMMinus_mul_weylMPlus_ne_zero _ hz
  have hv1 : ((qpPotential α v x 1 : ℝ) : ℂ) = ((qpPotential α v (x + α) 0 : ℝ) : ℂ) := by
    simp only [qpPotential_apply hv, Int.cast_one, Int.cast_zero, one_mul, zero_mul, add_zero]
  have hrP : -mP⁻¹ = z - (qpPotential α v x 1 : ℂ) + mP1 := by
    have h := neg_inv_weylMPlus (qpPotential α v x) hz
    rwa [shiftPotential_qpPotential hv, Int.cast_one, one_mul] at h
  have hrM : -mM1⁻¹ = z - (qpPotential α v (x + α) 0 : ℂ) + mM := by
    have h := neg_inv_weylMPlus (revPotential (qpPotential α v (x + α))) hz
    rw [← weylMMinus_eq_weylMPlus_rev, shiftPotential_one_revPotential_eq_rev,
      ← weylMMinus_eq_weylMPlus_rev, revPotential_apply, show (1 : ℤ) - 1 = 0 by norm_num,
      shiftPotential_qpPotential hv, show x + α + ((-1 : ℤ) : ℝ) * α = x by push_cast; ring] at h
    exact h
  have hsub : mM1⁻¹ - mP1 = mP⁻¹ - mM := by
    rw [hv1] at hrP
    linear_combination hrP - hrM
  have hmul : mM1 * (1 - mM * mP) = mP * (1 - mM1 * mP1) := by
    have h := congrArg (fun c : ℂ ↦ mM1 * mP * c) hsub
    have h1 : mM1 * mP * (mM1⁻¹ - mP1) = mP - mM1 * mP * mP1 := by
      have hc : mM1 * mM1⁻¹ = 1 := mul_inv_cancel₀ hmM1_ne
      linear_combination mP * hc
    have h2 : mM1 * mP * (mP⁻¹ - mM) = mM1 - mM1 * mP * mM := by
      have hc : mP * mP⁻¹ = 1 := mul_inv_cancel₀ hmP_ne
      linear_combination mM1 * hc
    rw [h1, h2] at h
    linear_combination -h
  rw [div_eq_div_iff hD1 hD0]
  exact hmul

private lemma deriv_log_weylMPlus_coboundary {δ₀ : ℝ} {v : ℂ → ℂ} (hv : IsAnalyticPotential δ₀ v)
    (α : ℝ) {z : ℂ} (hz : 0 < z.im) (x : ℝ) :
    let f : ℝ → ℂ := fun y ↦
      weylMMinus (qpPotential α v y) z * deriv (weylMPlus (qpPotential α v y)) z /
        (1 - weylMMinus (qpPotential α v y) z * weylMPlus (qpPotential α v y) z)
    deriv (weylMPlus (qpPotential α v x)) z / weylMPlus (qpPotential α v x) z =
      greensFn (qpPotential α v x) z 1 1 + (f (x + α) - f x) := by
  intro f
  set mP := weylMPlus (qpPotential α v x) z
  set mM := weylMMinus (qpPotential α v x) z
  set dP := deriv (weylMPlus (qpPotential α v x)) z
  set dP1 := deriv (weylMPlus (qpPotential α v (x + α))) z
  have hmP_ne : mP ≠ 0 := weylMPlus_ne_zero _ hz
  have hD0 : 1 - mM * mP ≠ 0 := one_sub_weylMMinus_mul_weylMPlus_ne_zero _ hz
  have hG1 : greensFn (qpPotential α v (x + α)) z 0 0 = mP / (1 - mM * mP) := by
    rw [greensFn_zero_zero_shift_eq_one_one hv α hz x, greensFn_one_one _ hz]
  have hf1 : f (x + α) = mP / (1 - mM * mP) * dP1 := by
    have h1 : f (x + α) = greensFn (qpPotential α v (x + α)) z 0 0 * dP1 := by
      dsimp only [f, dP1]
      rw [greensFn_zero_zero _ hz, mul_div_right_comm]
    rw [h1, hG1]
  have hric : dP = mP ^ 2 * (1 + dP1) := by
    have h := deriv_weylMPlus_riccati (qpPotential α v x) hz
    rwa [shiftPotential_qpPotential hv, Int.cast_one, one_mul] at h
  rw [hf1, greensFn_one_one _ hz]
  change dP / mP = mP / (1 - mM * mP) + (mP / (1 - mM * mP) * dP1 - mM * dP / (1 - mM * mP))
  rw [div_mul_eq_mul_div, ← sub_div, ← add_div, div_eq_div_iff hmP_ne hD0]
  linear_combination hric

private lemma hasDerivAt_neg_log_norm_weylMPlus {δ₀ : ℝ} {v : ℂ → ℂ}
    (_hv : IsAnalyticPotential δ₀ v) (α E : ℝ) {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ -Real.log ‖weylMPlus (qpPotential α v x) ((E : ℂ) + (s : ℂ) * I)‖)
      ((deriv (weylMPlus (qpPotential α v x)) ((E : ℂ) + (ε : ℂ) * I) /
        weylMPlus (qpPotential α v x) ((E : ℂ) + (ε : ℂ) * I)).im) ε := by
  set z : ℂ := (E : ℂ) + (ε : ℂ) * I
  have hz : 0 < z.im := by simp [z, hε]
  set w : ℂ := weylMPlus (qpPotential α v x) z
  set w' : ℂ := deriv (weylMPlus (qpPotential α v x)) z
  have hw_ne : w ≠ 0 := weylMPlus_ne_zero _ hz
  have hnsq_pos : 0 < w.re ^ 2 + w.im ^ 2 := by
    have := Complex.normSq_pos.mpr hw_ne
    simpa [Complex.normSq_apply, sq] using this
  let g : ℝ → ℂ := weylMPlus (qpPotential α v x) ∘ fun s : ℝ ↦ (E : ℂ) + (s : ℂ) * I
  have hline : HasDerivAt (fun s : ℝ ↦ (E : ℂ) + (s : ℂ) * I) I ε := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 ε := Complex.ofRealCLM.hasDerivAt
    simpa using (h1.mul_const I).const_add (E : ℂ)
  have hm_deriv : HasDerivAt (weylMPlus (qpPotential α v x)) w' z :=
    (hasDerivAt_inner_saResolvent (isSelfAdjoint_rightHalfLineOp _) hz.ne' e0Nat e0Nat)
      |>.differentiableAt.hasDerivAt
  have hg : HasDerivAt g (I * w') ε := by
    simpa [smul_eq_mul] using hm_deriv.scomp ε hline
  have hre : HasDerivAt (fun s : ℝ ↦ (g s).re) (I * w').re ε :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt ε hg
  have him : HasDerivAt (fun s : ℝ ↦ (g s).im) (I * w').im ε :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt ε hg
  have hsq : HasDerivAt (fun s : ℝ ↦ (g s).re ^ 2 + (g s).im ^ 2)
      (2 * w.re ^ (2 - 1) * (I * w').re + 2 * w.im ^ (2 - 1) * (I * w').im) ε :=
    (hre.pow 2).add (him.pow 2)
  have hlog : HasDerivAt (fun s : ℝ ↦ -(1 / 2 : ℝ) * Real.log ((g s).re ^ 2 + (g s).im ^ 2))
      (-(1 / 2 : ℝ) * ((2 * w.re ^ (2 - 1) * (I * w').re + 2 * w.im ^ (2 - 1) * (I * w').im) /
        (w.re ^ 2 + w.im ^ 2))) ε :=
    (hsq.log hnsq_pos.ne').const_mul (-(1 / 2 : ℝ))
  have hfun_eq : (fun s : ℝ ↦ -(1 / 2 : ℝ) * Real.log ((g s).re ^ 2 + (g s).im ^ 2)) =
      fun s : ℝ ↦ -Real.log ‖weylMPlus (qpPotential α v x) ((E : ℂ) + (s : ℂ) * I)‖ := by
    ext s
    have hns : (g s).re ^ 2 + (g s).im ^ 2 = ‖g s‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [hns, Real.log_pow]
    push_cast
    simp only [g, Function.comp_apply]
    ring
  rw [hfun_eq] at hlog
  convert hlog using 1
  rw [div_eq_mul_inv, Complex.mul_im, Complex.inv_re, Complex.inv_im, Complex.normSq_apply]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
    zero_sub, Nat.reduceSub, pow_one, sq]
  field_simp [show w.re * w.re + w.im * w.im ≠ 0 by nlinarith]
  ring

private lemma integral_realSpectralPVM_diag_eq_re_inner_cfc
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) (ψ : H) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    ∫ t : ℝ, φ t ∂((T.realSpectralPVM hT).diag ψ) = (⟪ψ, cfc φ T ψ⟫_ℂ).re := by
  have := hT.isStarNormal
  have hκ : Measurable (fun w : spectrum ℂ T ↦ (w : ℂ).re) :=
    Complex.continuous_re.measurable.comp measurable_subtype_coe
  have hcontC : Continuous (fun t : ℝ ↦ (φ t : ℂ)) := Complex.continuous_ofReal.comp hφ
  have hC : ∫ t : ℝ, (φ t : ℂ) ∂((T.realSpectralPVM hT).diag ψ) = ⟪ψ, cfc φ T ψ⟫_ℂ := by
    rw [T.realSpectralPVM_diag hT ψ,
      integral_map hκ.aemeasurable hcontC.aestronglyMeasurable,
      T.integral_diagMeasure_eq_inner_cfc ψ (fun w : ℂ ↦ (φ w.re : ℂ))
        (Complex.continuous_ofReal.comp (hφ.comp Complex.continuous_re)).continuousOn]
    have hcfc : cfc φ T = cfc (fun w : ℂ ↦ (φ w.re : ℂ)) T :=
      SpectrumRestricts.cfc_eq_restrict (⟨Complex.re, Complex.continuous_re⟩ : C(ℂ, ℝ))
        Complex.isometry_ofReal.isClosedEmbedding hT hT.isStarNormal hT.spectrumRestricts φ
    rw [hcfc]
  have hint : Integrable (fun t : ℝ ↦ (φ t : ℂ)) ((T.realSpectralPVM hT).diag ψ) := by
    rw [T.realSpectralPVM_diag hT ψ,
      integrable_map_measure hcontC.aestronglyMeasurable hκ.aemeasurable]
    exact (hcontC.comp
      (Complex.continuous_re.comp continuous_subtype_val)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hre := Complex.reCLM.integral_comp_comm hint
  rw [hC] at hre
  simpa only [Complex.reCLM_apply, Complex.ofReal_re] using hre

/-- **Exact derivative of the complexified Lyapunov exponent** in the imaginary energy direction:
`∂_ε L(α, E + iε) = ∫ ε / ((t - E)^2 + ε^2) dN_{α, v}(t)` for `ε > 0`. -/
theorem hasDerivAt_complexifiedLyapunov_im {δ₀ α : ℝ} {v : ℂ → ℂ}
    (hα : Irrational α) (hv : IsAnalyticPotential δ₀ v) (E : ℝ) {ε : ℝ} (hε : 0 < ε) :
    HasDerivAt
      (fun s : ℝ ↦ TransferCocycle.complexifiedLyapunov α
        (qpSchrodingerCocycle ((E : ℂ) + (s : ℂ) * I) v) 0)
      (∫ t : ℝ, ε / ((t - E) ^ 2 + ε ^ 2) ∂(idsMeasure α v)) ε := by
  let F : ℝ → ℝ → ℝ := fun s x ↦
    -Real.log ‖weylMPlus (qpPotential α v x) ((E : ℂ) + (s : ℂ) * I)‖
  let F' : ℝ → ℝ → ℝ := fun s x ↦
    (deriv (weylMPlus (qpPotential α v x)) ((E : ℂ) + (s : ℂ) * I) /
      weylMPlus (qpPotential α v x) ((E : ℂ) + (s : ℂ) * I)).im
  have hF_eq : (fun s : ℝ ↦ TransferCocycle.complexifiedLyapunov α
        (qpSchrodingerCocycle ((E : ℂ) + (s : ℂ) * I) v) 0) =ᶠ[𝓝 ε]
      fun s : ℝ ↦ ∫ x in (0 : ℝ)..1, F s x := by
    filter_upwards [Ioi_mem_nhds hε] with s hs
    rw [complexifiedLyapunov_eq_neg_integral_log_weylMPlus hα hv E (Set.mem_Ioi.mp hs),
      ← intervalIntegral.integral_neg]
  have hF_cont_s : ∀ s : ℝ, 0 < s → Continuous (F s) := fun s hs ↦
    (((continuous_norm.comp (continuous_weylMPlus_phase hv α (by simp [hs]))).log
      fun x ↦ norm_ne_zero_iff.mpr (weylMPlus_ne_zero _ (by simp [hs]))).neg)
  have hF'_cont_joint : ContinuousOn (fun p : ℝ × ℝ ↦ F' p.1 p.2)
      (Icc (ε / 2) (2 * ε) ×ˢ Icc (0 : ℝ) 1) := by
    have hmap : ContinuousOn (fun p : ℝ × ℝ ↦ ((E : ℂ) + (p.1 : ℂ) * I, p.2))
        (Icc (ε / 2) (2 * ε) ×ˢ Icc (0 : ℝ) 1) :=
      ((continuous_const.add ((Complex.continuous_ofReal.comp continuous_fst).mul
        continuous_const)).prodMk continuous_snd).continuousOn
    have hm : MapsTo (fun p : ℝ × ℝ ↦ ((E : ℂ) + (p.1 : ℂ) * I, p.2))
        (Icc (ε / 2) (2 * ε) ×ˢ Icc (0 : ℝ) 1) ({z : ℂ | 0 < z.im} ×ˢ univ) := fun p hp ↦
      ⟨by simp only [Set.mem_ofPred_eq, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
          Complex.ofReal_re, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero]
          linarith [hp.1.1], trivial⟩
    have hd := (continuousOn_deriv_weylMPlus_qp hv α).comp hmap hm
    have hmp := (continuousOn_weylMPlus_qp hv α).comp hmap hm
    refine Complex.continuous_im.comp_continuousOn (hd.div hmp fun p hp ↦ ?_)
    exact weylMPlus_ne_zero _ (by simp; linarith [hp.1.1])
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hF'_cont_joint
  have hderiv_int : HasDerivAt (fun s : ℝ ↦ ∫ x in (0 : ℝ)..1, F s x)
      (∫ x in (0 : ℝ)..1, F' ε x) ε := by
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (s := Icc (ε / 2) (2 * ε)) (bound := fun _ ↦ B)
      (Icc_mem_nhds (by linarith) (by linarith)) ?_ ?_ ?_ ?_ intervalIntegrable_const ?_).2
    · filter_upwards [Ioi_mem_nhds hε] with s hs
      exact (hF_cont_s s (Set.mem_Ioi.mp hs)).aestronglyMeasurable
    · exact (hF_cont_s ε hε).intervalIntegrable 0 1
    · have hc : Continuous (F' ε) :=
        Complex.continuous_im.comp ((continuous_deriv_weylMPlus_phase hv α (by simp [hε])).div
          (continuous_weylMPlus_phase hv α (by simp [hε])) fun x ↦
            weylMPlus_ne_zero _ (by simp [hε]))
      exact hc.aestronglyMeasurable
    · refine ae_of_all _ fun x hx s hs ↦ ?_
      rw [Set.uIoc_of_le zero_le_one] at hx
      exact hB (s, x) ⟨hs, Ioc_subset_Icc_self hx⟩
    · refine ae_of_all _ fun x _ s hs ↦ ?_
      exact hasDerivAt_neg_log_norm_weylMPlus hv α E (by linarith [hs.1]) x
  have hval : (∫ x in (0 : ℝ)..1, F' ε x) =
      ∫ t : ℝ, ε / ((t - E) ^ 2 + ε ^ 2) ∂(idsMeasure α v) := by
    set z : ℂ := (E : ℂ) + (ε : ℂ) * I
    have hz : 0 < z.im := by simp [z, hε]
    let f : ℝ → ℂ := fun y ↦
      weylMMinus (qpPotential α v y) z * deriv (weylMPlus (qpPotential α v y)) z /
        (1 - weylMMinus (qpPotential α v y) z * weylMPlus (qpPotential α v y) z)
    have hf_cont : Continuous (fun y : ℝ ↦ (f y).im) :=
      Complex.continuous_im.comp (((continuous_weylMMinus_phase hv α hz).mul
        (continuous_deriv_weylMPlus_phase hv α hz)).div
        (continuous_const.sub ((continuous_weylMMinus_phase hv α hz).mul
          (continuous_weylMPlus_phase hv α hz)))
        fun y ↦ one_sub_weylMMinus_mul_weylMPlus_ne_zero _ hz)
    have hf_per : Function.Periodic (fun y : ℝ ↦ (f y).im) 1 := fun y ↦ by
      simp only [f, periodic_weylMMinus_phase hv α z y, periodic_weylMPlus_phase hv α z y,
        periodic_deriv_weylMPlus_phase hv α z y]
    have hG0_cont : Continuous (fun y : ℝ ↦ (greensFn (qpPotential α v y) z 0 0).im) := by
      have heq : (fun y : ℝ ↦ (greensFn (qpPotential α v y) z 0 0).im) =
          fun y : ℝ ↦ (weylMMinus (qpPotential α v y) z /
            (1 - weylMMinus (qpPotential α v y) z * weylMPlus (qpPotential α v y) z)).im :=
        funext fun y ↦ congrArg Complex.im (greensFn_zero_zero _ hz)
      rw [heq]
      exact Complex.continuous_im.comp ((continuous_weylMMinus_phase hv α hz).div
        (continuous_const.sub ((continuous_weylMMinus_phase hv α hz).mul
          (continuous_weylMPlus_phase hv α hz)))
        fun y ↦ one_sub_weylMMinus_mul_weylMPlus_ne_zero _ hz)
    have hG0_per : Function.Periodic (fun y : ℝ ↦ (greensFn (qpPotential α v y) z 0 0).im) 1 :=
      fun y ↦ by
        simp only [greensFn_zero_zero _ hz, periodic_weylMMinus_phase hv α z y,
          periodic_weylMPlus_phase hv α z y]
    have hG1_cont : Continuous (fun y : ℝ ↦ (greensFn (qpPotential α v y) z 1 1).im) := by
      have heq : (fun y : ℝ ↦ (greensFn (qpPotential α v y) z 1 1).im) =
          fun y : ℝ ↦ (greensFn (qpPotential α v (y + α)) z 0 0).im :=
        funext fun y ↦ (congrArg Complex.im (greensFn_zero_zero_shift_eq_one_one hv α hz y)).symm
      rw [heq]
      exact hG0_cont.comp (continuous_id.add continuous_const)
    have hcob : ∀ y : ℝ, F' ε y = (greensFn (qpPotential α v y) z 1 1).im +
        ((f (y + α)).im - (f y).im) := fun y ↦ by
      have h := congrArg Complex.im (deriv_log_weylMPlus_coboundary hv α hz y)
      simpa [F', f, z] using h
    have hf_shift : (∫ y in (0 : ℝ)..1, (f (y + α)).im) = ∫ y in (0 : ℝ)..1, (f y).im :=
      intervalIntegral_periodic_add_eq hf_per α
    have hG_shift : (∫ y in (0 : ℝ)..1, (greensFn (qpPotential α v y) z 1 1).im) =
        ∫ y in (0 : ℝ)..1, (greensFn (qpPotential α v y) z 0 0).im := by
      have hcongr : (∫ y in (0 : ℝ)..1, (greensFn (qpPotential α v y) z 1 1).im) =
          ∫ y in (0 : ℝ)..1, (greensFn (qpPotential α v (y + α)) z 0 0).im :=
        intervalIntegral.integral_congr fun y _ ↦
          (congrArg Complex.im (greensFn_zero_zero_shift_eq_one_one hv α hz y)).symm
      rw [hcongr]
      exact intervalIntegral_periodic_add_eq hG0_per α
    have hint_f_shift : IntervalIntegrable (fun y : ℝ ↦ (f (y + α)).im) volume 0 1 :=
      (hf_cont.comp (continuous_id.add continuous_const)).intervalIntegrable 0 1
    have hint_f : IntervalIntegrable (fun y : ℝ ↦ (f y).im) volume 0 1 :=
      hf_cont.intervalIntegrable 0 1
    have hstep1 : (∫ x in (0 : ℝ)..1, F' ε x) =
        ∫ x in (0 : ℝ)..1, (greensFn (qpPotential α v x) z 0 0).im := by
      rw [intervalIntegral.integral_congr fun y _ ↦ hcob y,
        intervalIntegral.integral_add (hG1_cont.intervalIntegrable 0 1) (hint_f_shift.sub hint_f),
        intervalIntegral.integral_sub hint_f_shift hint_f, hf_shift, sub_self, add_zero, hG_shift]
    rw [hstep1, intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
    have hφ_cont : Continuous (fun t : ℝ ↦ ε / ((t - E) ^ 2 + ε ^ 2)) :=
      continuous_const.div (by fun_prop) fun t ↦ by positivity
    rw [integral_idsMeasure_of_continuous hv α hφ_cont]
    refine setIntegral_congr_fun measurableSet_Icc fun x _ ↦ ?_
    rw [greensFn_def, ← qpSchrodingerOp_def]
    change (⟪deltaZ 0, saResolvent (qpSchrodingerOp α v x) ((E : ℂ) + (ε : ℂ) * I)
        (deltaZ 0)⟫_ℂ).im =
      (⟪deltaZ 0, cfc (fun t : ℝ ↦ ε / ((t - E) ^ 2 + ε ^ 2))
        (qpSchrodingerOp α v x) (deltaZ 0)⟫_ℂ).re
    rw [im_inner_saResolvent_eq_poisson (isSelfAdjoint_qpSchrodingerOp α v x) E hε (deltaZ 0),
      integral_realSpectralPVM_diag_eq_re_inner_cfc (isSelfAdjoint_qpSchrodingerOp α v x)
        (deltaZ 0) hφ_cont]
    rfl
  rw [← hval]
  exact hderiv_int.congr_of_eventuallyEq hF_eq

end LyapunovDerivative

/-! ### 2. Zero-Lyapunov Set Measurability, Semicontinuity, and $L^1$ Bounds -/

section ZeroLyapunovAndL1Bounds

/-- The zero-Lyapunov energy set `𝒵_{α, v} = {E : ℝ | L(α, E) = 0}`. -/
def zeroLyapunovSet (α : ℝ) (v : ℂ → ℂ) : Set ℝ :=
  {E : ℝ | TransferCocycle.complexifiedLyapunov α (qpSchrodingerCocycle (E : ℂ) v) 0 = 0}

lemma zeroLyapunovSet_def (α : ℝ) (v : ℂ → ℂ) :
    zeroLyapunovSet α v =
      {E : ℝ | TransferCocycle.complexifiedLyapunov α (qpSchrodingerCocycle (E : ℂ) v) 0 = 0} :=
  rfl

lemma mem_zeroLyapunovSet (α : ℝ) (v : ℂ → ℂ) (E : ℝ) :
    E ∈ zeroLyapunovSet α v ↔
      TransferCocycle.complexifiedLyapunov α (qpSchrodingerCocycle (E : ℂ) v) 0 = 0 :=
  Iff.rfl

private lemma continuous_qpIterate_joint {δ₀ : ℝ} {v : ℂ → ℂ} (hv : IsAnalyticPotential δ₀ v)
    (α : ℝ) :
    ∀ n : ℕ, Continuous (fun p : ℂ × ℝ ↦
      (TransferCocycle.qpIterate α
        (TransferCocycle.complexifiedSlice (qpSchrodingerCocycle p.1 v) 0) (n : ℤ) p.2 : Mat2ℂ))
  | 0 => by
    simp only [Nat.cast_zero, TransferCocycle.qpIterate_zero, Matrix.SpecialLinearGroup.coe_one]
    exact continuous_const
  | n + 1 => by
    simp only [TransferCocycle.qpIterate_succ_natCast, Matrix.SpecialLinearGroup.coe_mul,
      TransferCocycle.complexifiedSlice_zero_apply]
    have hstep : Continuous (fun p : ℂ × ℝ ↦
        (qpSchrodingerCocycle p.1 v ((p.2 + (n : ℝ) * α : ℝ) : ℂ) : Mat2ℂ)) := by
      obtain ⟨hδ₀, hdiff, _, _⟩ := isAnalyticPotential_iff.mp hv
      have hv_cont : Continuous (fun x : ℝ ↦ v (x : ℂ)) :=
        hdiff.continuousOn.comp_continuous Complex.continuous_ofReal fun _ ↦ by
          simpa [TransferCocycle.mem_horizontalStrip] using hδ₀
      refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, coe_qpSchrodingerCocycle, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      · exact continuous_fst.sub (hv_cont.comp (continuous_snd.add continuous_const))
      · exact continuous_const
      · exact continuous_const
      · exact continuous_const
    exact hstep.mul (continuous_qpIterate_joint hv α n)

private lemma continuous_avgLogNorm_qpSchrodinger {δ₀ : ℝ} {v : ℂ → ℂ}
    (hv : IsAnalyticPotential δ₀ v) (α : ℝ) (n : ℕ) :
    Continuous (fun z : ℂ ↦
      (∫ x in (0 : ℝ)..1,
        Real.log ‖(TransferCocycle.qpIterate α
          (TransferCocycle.complexifiedSlice (qpSchrodingerCocycle z v) 0) (n : ℤ) x : Mat2ℂ)‖) /
        (n : ℝ)) := by
  have hlog : Continuous (fun p : ℂ × ℝ ↦
      Real.log ‖(TransferCocycle.qpIterate α
        (TransferCocycle.complexifiedSlice (qpSchrodingerCocycle p.1 v) 0) (n : ℤ) p.2 : Mat2ℂ)‖) :=
    (continuous_norm.comp (continuous_qpIterate_joint hv α n)).log fun p ↦
      ne_of_gt (lt_of_lt_of_le zero_lt_one (Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe _))
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hlog 0 1).div_const
    (n : ℝ)

private lemma complexifiedLyapunov_eq_iInf (α : ℝ) (v : ℂ → ℂ) (z : ℂ) :
    TransferCocycle.complexifiedLyapunov α (qpSchrodingerCocycle z v) 0 =
      ⨅ n : ℕ,
        (∫ x in (0 : ℝ)..1,
          Real.log ‖(TransferCocycle.qpIterate α
            (TransferCocycle.complexifiedSlice (qpSchrodingerCocycle z v) 0)
            ((n + 1 : ℕ) : ℤ) x : Mat2ℂ)‖) / ((n + 1 : ℕ) : ℝ) := by
  rw [TransferCocycle.complexifiedLyapunov_apply, TransferCocycle.qpLyapunov_def, iInf]
  congr 1
  ext r
  simp only [Set.mem_image, Set.mem_Ici, Set.mem_range]
  exact ⟨fun ⟨n, hn, hr⟩ ↦ ⟨n - 1, by rwa [show n - 1 + 1 = n by omega]⟩,
    fun ⟨n, hr⟩ ↦ ⟨n + 1, by omega, hr⟩⟩

/-- Measurability of the real-energy Lyapunov exponent `E ↦ L(α, E)`. -/
theorem measurable_complexifiedLyapunov_real {δ₀ : ℝ} {v : ℂ → ℂ}
    (hv : IsAnalyticPotential δ₀ v) (α : ℝ) :
    Measurable (fun E : ℝ ↦
      TransferCocycle.complexifiedLyapunov α (qpSchrodingerCocycle (E : ℂ) v) 0) := by
  simp_rw [complexifiedLyapunov_eq_iInf]
  exact Measurable.iInf fun n ↦
    ((continuous_avgLogNorm_qpSchrodinger hv α (n + 1)).comp Complex.continuous_ofReal).measurable

/-- Measurability of the zero-Lyapunov energy set `zeroLyapunovSet α v`. -/
theorem measurableSet_zeroLyapunovSet {δ₀ : ℝ} {v : ℂ → ℂ}
    (hv : IsAnalyticPotential δ₀ v) (α : ℝ) :
    MeasurableSet (zeroLyapunovSet α v) :=
  (measurableSet_singleton (0 : ℝ)).preimage (measurable_complexifiedLyapunov_real hv α)

private lemma tendsto_complexifiedLyapunov_zero_of_mem {δ₀ : ℝ} {v : ℂ → ℂ}
    (hv : IsAnalyticPotential δ₀ v) (α : ℝ) {E : ℝ} (hE : E ∈ zeroLyapunovSet α v) :
    Tendsto (fun δ : ℝ ↦ TransferCocycle.complexifiedLyapunov α
        (qpSchrodingerCocycle ((E : ℂ) + (δ : ℂ) * I) v) 0) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  have hE0 : TransferCocycle.complexifiedLyapunov α (qpSchrodingerCocycle (E : ℂ) v) 0 = 0 := hE
  rw [complexifiedLyapunov_eq_iInf] at hE0
  have hbdd : BddBelow (range fun n : ℕ ↦
      (∫ x in (0 : ℝ)..1,
        Real.log ‖(TransferCocycle.qpIterate α
          (TransferCocycle.complexifiedSlice (qpSchrodingerCocycle (E : ℂ) v) 0)
          ((n + 1 : ℕ) : ℤ) x : Mat2ℂ)‖) / ((n + 1 : ℕ) : ℝ)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact div_nonneg (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦
      Real.log_nonneg (Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe _)) (Nat.cast_nonneg _)
  obtain ⟨N, hN⟩ := (ciInf_lt_iff hbdd).mp (by rw [hE0]; exact hη)
  let gN : ℝ → ℝ := fun δ ↦
    (∫ x in (0 : ℝ)..1,
      Real.log ‖(TransferCocycle.qpIterate α
        (TransferCocycle.complexifiedSlice
          (qpSchrodingerCocycle ((E : ℂ) + (δ : ℂ) * I) v) 0)
        ((N + 1 : ℕ) : ℤ) x : Mat2ℂ)‖) / ((N + 1 : ℕ) : ℝ)
  have hcont : Continuous gN :=
    (continuous_avgLogNorm_qpSchrodinger hv α (N + 1)).comp
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
  have hopen : IsOpen {δ : ℝ | gN δ < η} := isOpen_lt hcont continuous_const
  have h0mem : (0 : ℝ) ∈ {δ : ℝ | gN δ < η} := by simpa [gN] using hN
  filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds h0mem)] with δ hδ
  have hnonneg : 0 ≤ TransferCocycle.complexifiedLyapunov α
      (qpSchrodingerCocycle ((E : ℂ) + (δ : ℂ) * I) v) 0 :=
    TransferCocycle.qpLyapunov_nonneg _ _
  have hle : TransferCocycle.complexifiedLyapunov α
      (qpSchrodingerCocycle ((E : ℂ) + (δ : ℂ) * I) v) 0 ≤ gN δ := by
    rw [complexifiedLyapunov_eq_iInf]
    refine ciInf_le ⟨0, ?_⟩ N
    rintro _ ⟨n, rfl⟩
    exact div_nonneg (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦
      Real.log_nonneg (Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe _)) (Nat.cast_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  exact hle.trans_lt hδ

private lemma ofReal_complexifiedLyapunov_le_lintegral {δ₀ α : ℝ} {v : ℂ → ℂ}
    (hα : Irrational α) (hv : IsAnalyticPotential δ₀ v) {E : ℝ} (hE : E ∈ zeroLyapunovSet α v)
    {ε : ℝ} (hε : 0 < ε) :
    ENNReal.ofReal (TransferCocycle.complexifiedLyapunov α
        (qpSchrodingerCocycle ((E : ℂ) + (ε : ℂ) * I) v) 0) ≤
      ∫⁻ s in Ioc (0 : ℝ) ε,
        ∫⁻ t : ℝ, ENNReal.ofReal (s / ((t - E) ^ 2 + s ^ 2)) ∂(idsMeasure α v) := by
  have := isProbabilityMeasure_idsMeasure hv α
  let L : ℝ → ℝ := fun s ↦ TransferCocycle.complexifiedLyapunov α
    (qpSchrodingerCocycle ((E : ℂ) + (s : ℂ) * I) v) 0
  let g : ℝ → ℝ := fun s ↦ ∫ t : ℝ, s / ((t - E) ^ 2 + s ^ 2) ∂(idsMeasure α v)
  have hg_cont : ContinuousOn g (Ioi (0 : ℝ)) := by
    rw [isOpen_Ioi.continuousOn_iff]
    intro s₀ hs₀
    have hs₀_pos : 0 < s₀ := Set.mem_Ioi.mp hs₀
    refine MeasureTheory.continuousAt_of_dominated
      (bound := fun _ : ℝ ↦ (s₀ / 2)⁻¹) ?_ ?_ (integrable_const _) ?_
    · filter_upwards [Ioi_mem_nhds hs₀_pos] with s hs
      have hs_pos : 0 < s := Set.mem_Ioi.mp hs
      exact (continuous_const.div (by fun_prop) fun t ↦ by positivity).aestronglyMeasurable
    · filter_upwards [Ioi_mem_nhds (half_lt_self hs₀_pos)] with s hs
      have hs_pos : 0 < s := lt_trans (half_pos hs₀_pos) (Set.mem_Ioi.mp hs)
      refine ae_of_all _ fun t ↦ ?_
      rw [Real.norm_of_nonneg (by positivity)]
      calc s / ((t - E) ^ 2 + s ^ 2) ≤ s / s ^ 2 :=
            div_le_div_of_nonneg_left hs_pos.le (by positivity)
              (le_add_of_nonneg_left (sq_nonneg _))
        _ = s⁻¹ := by field_simp [hs_pos.ne']
        _ ≤ (s₀ / 2)⁻¹ := inv_anti₀ (half_pos hs₀_pos) (Set.mem_Ioi.mp hs).le
    · refine ae_of_all _ fun t ↦ ?_
      exact continuousAt_id.div (by fun_prop) (by positivity)
  have hsub_le : ∀ δ ∈ Ioo (0 : ℝ) ε,
      ENNReal.ofReal (L ε - L δ) ≤
        ∫⁻ s in Ioc (0 : ℝ) ε,
          ∫⁻ t : ℝ, ENNReal.ofReal (s / ((t - E) ^ 2 + s ^ 2)) ∂(idsMeasure α v) := fun δ hδ ↦ by
    have hftc : ∫ s in δ..ε, g s = L ε - L δ :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs ↦ by
          rw [Set.uIcc_of_le hδ.2.le] at hs
          exact hasDerivAt_complexifiedLyapunov_im hα hv E (lt_of_lt_of_le hδ.1 hs.1))
        ((hg_cont.mono fun s (hs : s ∈ Icc δ ε) ↦
          lt_of_lt_of_le hδ.1 hs.1).intervalIntegrable_of_Icc hδ.2.le)
    have hint_g : IntegrableOn g (Ioc δ ε) volume :=
      (hg_cont.mono fun s (hs : s ∈ Icc δ ε) ↦ lt_of_lt_of_le hδ.1 hs.1).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
    have hnonneg_g : ∀ᵐ s ∂(volume.restrict (Ioc δ ε)), 0 ≤ g s :=
      ae_restrict_of_forall_mem measurableSet_Ioc fun s (hs : s ∈ Ioc δ ε) ↦
        integral_nonneg fun t ↦ by have : 0 < s := lt_trans hδ.1 hs.1; positivity
    rw [← hftc, intervalIntegral.integral_of_le hδ.2.le,
      ofReal_integral_eq_lintegral_ofReal hint_g hnonneg_g]
    refine (setLIntegral_mono' measurableSet_Ioc fun s hs ↦ ?_).trans
      (lintegral_mono_set (Ioc_subset_Ioc_left hδ.1.le))
    have hs_pos : 0 < s := lt_trans hδ.1 hs.1
    have hint_s : Integrable (fun t : ℝ ↦ s / ((t - E) ^ 2 + s ^ 2)) (idsMeasure α v) := by
      refine Integrable.of_bound
        (continuous_const.div (by fun_prop) fun t ↦ by positivity).aestronglyMeasurable
        s⁻¹ (ae_of_all _ fun t ↦ ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      calc s / ((t - E) ^ 2 + s ^ 2) ≤ s / s ^ 2 :=
            div_le_div_of_nonneg_left hs_pos.le (by positivity)
              (le_add_of_nonneg_left (sq_nonneg _))
        _ = s⁻¹ := by field_simp [hs_pos.ne']
    rw [ofReal_integral_eq_lintegral_ofReal hint_s (ae_of_all _ fun t ↦ by positivity)]
  have hlim : Tendsto (fun δ : ℝ ↦ ENNReal.ofReal (L ε - L δ)) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (L ε))) := by
    have h1 : Tendsto (fun δ : ℝ ↦ L ε - L δ) (𝓝[>] 0) (𝓝 (L ε - 0)) :=
      tendsto_const_nhds.sub (tendsto_complexifiedLyapunov_zero_of_mem hv α hE)
    rw [sub_zero] at h1
    exact (ENNReal.continuous_ofReal.tendsto _).comp h1
  refine le_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hε)] with δ hδ0 hδε
  exact hsub_le δ ⟨hδ0, hδε⟩

private lemma lintegral_poisson_eq_pi {s : ℝ} (hs : 0 < s) (t : ℝ) :
    ∫⁻ E : ℝ, ENNReal.ofReal (s / ((t - E) ^ 2 + s ^ 2)) = ENNReal.ofReal Real.pi := by
  have hint_u : Integrable (fun u : ℝ ↦ (1 + u ^ 2)⁻¹) volume := integrable_inv_one_add_sq
  have hint_E : Integrable (fun E : ℝ ↦ s / ((t - E) ^ 2 + s ^ 2)) volume := by
    have heq : (fun E : ℝ ↦ s / ((t - E) ^ 2 + s ^ 2)) =
        fun E : ℝ ↦ s⁻¹ * (1 + (s⁻¹ * (E - t)) ^ 2)⁻¹ := by
      ext E; field_simp [hs.ne']; ring
    rw [heq]
    have h1 : Integrable (fun E : ℝ ↦ (1 + (s⁻¹ * E) ^ 2)⁻¹) volume :=
      hint_u.comp_mul_left' (inv_ne_zero hs.ne')
    exact (h1.comp_sub_right t).const_mul s⁻¹
  have hval : ∫ E : ℝ, s / ((t - E) ^ 2 + s ^ 2) = Real.pi := by
    have heq : (fun E : ℝ ↦ s / ((t - E) ^ 2 + s ^ 2)) =
        fun E : ℝ ↦ s⁻¹ * (1 + (s⁻¹ * (E - t)) ^ 2)⁻¹ := by
      ext E; field_simp [hs.ne']; ring
    rw [heq, integral_const_mul, integral_sub_right_eq_self (fun u : ℝ ↦ (1 + (s⁻¹ * u) ^ 2)⁻¹) t,
      Measure.integral_comp_mul_left (fun u : ℝ ↦ (1 + u ^ 2)⁻¹) s⁻¹,
      integral_univ_inv_one_add_sq, inv_inv, abs_of_pos hs, smul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]
  rw [← ofReal_integral_eq_lintegral_ofReal hint_E (ae_of_all _ fun E ↦ by positivity), hval]

private lemma lintegral_div_complexifiedLyapunov_le {δ₀ α : ℝ} {v : ℂ → ℂ}
    (hα : Irrational α) (hv : IsAnalyticPotential δ₀ v) {ε : ℝ} (hε : 0 < ε) :
    ∫⁻ E in zeroLyapunovSet α v,
        ENNReal.ofReal (2 * TransferCocycle.complexifiedLyapunov α
          (qpSchrodingerCocycle ((E : ℂ) + (ε : ℂ) * I) v) 0 / ε) ≤
      ENNReal.ofReal (2 * Real.pi) := by
  have := isProbabilityMeasure_idsMeasure hv α
  have hmeas_E : ∀ (s : ℝ), Measurable (fun p : ℝ × ℝ ↦
      ENNReal.ofReal (s / ((p.2 - p.1) ^ 2 + s ^ 2))) := fun s ↦ by fun_prop
  have hbound_L : ∫⁻ E in zeroLyapunovSet α v,
      ENNReal.ofReal (TransferCocycle.complexifiedLyapunov α
        (qpSchrodingerCocycle ((E : ℂ) + (ε : ℂ) * I) v) 0) ≤
      ENNReal.ofReal (ε * Real.pi) := by
    calc ∫⁻ E in zeroLyapunovSet α v,
            ENNReal.ofReal (TransferCocycle.complexifiedLyapunov α
              (qpSchrodingerCocycle ((E : ℂ) + (ε : ℂ) * I) v) 0)
        ≤ ∫⁻ E in zeroLyapunovSet α v,
            ∫⁻ s in Ioc (0 : ℝ) ε,
              ∫⁻ t : ℝ, ENNReal.ofReal (s / ((t - E) ^ 2 + s ^ 2)) ∂(idsMeasure α v) :=
          setLIntegral_mono' (measurableSet_zeroLyapunovSet hv α) fun E hE ↦
            ofReal_complexifiedLyapunov_le_lintegral hα hv hE hε
      _ = ∫⁻ s in Ioc (0 : ℝ) ε,
            ∫⁻ E in zeroLyapunovSet α v,
              ∫⁻ t : ℝ, ENNReal.ofReal (s / ((t - E) ^ 2 + s ^ 2)) ∂(idsMeasure α v) := by
          refine lintegral_lintegral_swap ?_
          have hm : Measurable (fun p : ℝ × ℝ ↦
              ∫⁻ t : ℝ, ENNReal.ofReal (p.2 / ((t - p.1) ^ 2 + p.2 ^ 2)) ∂(idsMeasure α v)) :=
            Measurable.lintegral_prod_right'
              (by fun_prop : Measurable fun q : (ℝ × ℝ) × ℝ ↦
                ENNReal.ofReal (q.1.2 / ((q.2 - q.1.1) ^ 2 + q.1.2 ^ 2)))
          exact hm.aemeasurable
      _ ≤ ∫⁻ s in Ioc (0 : ℝ) ε, ENNReal.ofReal Real.pi := by
          refine setLIntegral_mono' measurableSet_Ioc fun s hs ↦ ?_
          have hs_pos : 0 < s := hs.1
          calc ∫⁻ E in zeroLyapunovSet α v,
                  ∫⁻ t : ℝ, ENNReal.ofReal (s / ((t - E) ^ 2 + s ^ 2)) ∂(idsMeasure α v)
              = ∫⁻ t : ℝ,
                  (∫⁻ E in zeroLyapunovSet α v,
                    ENNReal.ofReal (s / ((t - E) ^ 2 + s ^ 2))) ∂(idsMeasure α v) :=
                lintegral_lintegral_swap (hmeas_E s).aemeasurable
            _ ≤ ∫⁻ t : ℝ,
                  (∫⁻ E : ℝ, ENNReal.ofReal (s / ((t - E) ^ 2 + s ^ 2))) ∂(idsMeasure α v) :=
                lintegral_mono fun t ↦ setLIntegral_le_lintegral _ _
            _ = ∫⁻ _ : ℝ, ENNReal.ofReal Real.pi ∂(idsMeasure α v) :=
                lintegral_congr fun t ↦ lintegral_poisson_eq_pi hs_pos t
            _ = ENNReal.ofReal Real.pi := by simp
      _ = ENNReal.ofReal (ε * Real.pi) := by
          rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul Real.pi_pos.le,
            mul_comm]
  have hmul : ∀ E : ℝ,
      ENNReal.ofReal (2 * TransferCocycle.complexifiedLyapunov α
          (qpSchrodingerCocycle ((E : ℂ) + (ε : ℂ) * I) v) 0 / ε) =
        ENNReal.ofReal (2 / ε) * ENNReal.ofReal (TransferCocycle.complexifiedLyapunov α
          (qpSchrodingerCocycle ((E : ℂ) + (ε : ℂ) * I) v) 0) := fun E ↦ by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  simp_rw [hmul]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc ENNReal.ofReal (2 / ε) * ∫⁻ E in zeroLyapunovSet α v,
          ENNReal.ofReal (TransferCocycle.complexifiedLyapunov α
            (qpSchrodingerCocycle ((E : ℂ) + (ε : ℂ) * I) v) 0)
      ≤ ENNReal.ofReal (2 / ε) * ENNReal.ofReal (ε * Real.pi) :=
        mul_le_mul_of_nonneg_left hbound_L zero_le
    _ = ENNReal.ofReal (2 * Real.pi) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1; field_simp [hε.ne']

end ZeroLyapunovAndL1Bounds

/-! ### 3. Joint Product-Space Fatou and Kotani's Positivity Theorem -/

section KotaniPositivity

private lemma exp_le_one_add_two_mul {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    Real.exp t ≤ 1 + 2 * t := by
  have h1 : 1 - t ≤ Real.exp (-t) := by
    have := Real.add_one_le_exp (-t)
    linarith
  have h1t_pos : 0 < 1 - t := by linarith
  have hinv : Real.exp t ≤ (1 - t)⁻¹ := by
    rw [← inv_inv (Real.exp t), ← Real.exp_neg]
    exact inv_anti₀ h1t_pos h1
  exact hinv.trans ((inv_le_iff_one_le_mul₀ h1t_pos).mpr (by nlinarith))

private lemma lower_bound_of_log_one_add_div_le {ε y C : ℝ} (hε : 0 < ε) (hy : 0 < y)
    (hC : 0 ≤ C) (hε_small : ε ≤ (2 * (C + 1))⁻¹)
    (hlog : ε⁻¹ * Real.log (1 + ε / y) ≤ C) :
    (2 * C + 1)⁻¹ ≤ y := by
  have hprod : Real.log (1 + ε / y) ≤ C * ε := by
    have := mul_le_mul_of_nonneg_left hlog hε.le
    rwa [← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul, mul_comm] at this
  have h1 : 1 + ε / y ≤ Real.exp (C * ε) := by
    have hpos : 0 < 1 + ε / y := by positivity
    rw [← Real.exp_log hpos]
    exact Real.exp_le_exp.mpr hprod
  have ht_le : C * ε ≤ 1 / 2 := by
    have hC1 : C ≤ C + 1 := by linarith
    calc C * ε ≤ (C + 1) * (2 * (C + 1))⁻¹ :=
          mul_le_mul hC1 hε_small hε.le (by linarith)
      _ = 1 / 2 := by field_simp [show C + 1 ≠ 0 by linarith]
  have hexp : Real.exp (C * ε) ≤ 1 + 2 * (C * ε) :=
    exp_le_one_add_two_mul (mul_nonneg hC hε.le) ht_le
  have hdiv : ε / y ≤ 2 * C * ε := by linarith
  have hinv : y⁻¹ ≤ 2 * C := by
    have h2 : ε * y⁻¹ ≤ ε * (2 * C) := by
      linarith [show ε / y = ε * y⁻¹ from div_eq_mul_inv ε y]
    exact le_of_mul_le_mul_left h2 hε
  have hinv2 : y⁻¹ ≤ 2 * C + 1 := by linarith
  have := inv_anti₀ (inv_pos.mpr hy) hinv2
  rwa [inv_inv] at this

/-- Sequence $\varepsilon_n = (n + 1)^{-1}$ approaching $0$ from above. -/
def kotaniEps (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹

lemma kotaniEps_def (n : ℕ) : kotaniEps n = ((n : ℝ) + 1)⁻¹ := rfl

lemma kotaniEps_pos (n : ℕ) : 0 < kotaniEps n := by
  unfold kotaniEps; positivity

private def kotaniH1 (α : ℝ) (v : ℂ → ℂ) (n : ℕ) (p : ℝ × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((kotaniEps n)⁻¹ * Real.log (1 + kotaniEps n /
    (weylMPlus (qpPotential α v p.1) ((p.2 : ℂ) + (kotaniEps n : ℂ) * I)).im))

private def kotaniH2 (α : ℝ) (v : ℂ → ℂ) (n : ℕ) (p : ℝ × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((kotaniEps n)⁻¹ * Real.log (1 + kotaniEps n /
    (weylMMinus (qpPotential α v p.1) ((p.2 : ℂ) + (kotaniEps n : ℂ) * I)).im))

private def kotaniH3 (α : ℝ) (v : ℂ → ℂ) (n : ℕ) (p : ℝ × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.log ‖weylMPlus (qpPotential α v p.1)
    ((p.2 : ℂ) + (kotaniEps n : ℂ) * I) + I‖ / (1 + p.2 ^ 2))

private def kotaniH4 (α : ℝ) (v : ℂ → ℂ) (n : ℕ) (p : ℝ × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.log ‖weylMMinus (qpPotential α v p.1)
    ((p.2 : ℂ) + (kotaniEps n : ℂ) * I) + I‖ / (1 + p.2 ^ 2))

lemma continuous_weylMPlus_eps {δ₀ : ℝ} {v : ℂ → ℂ} (hv : IsAnalyticPotential δ₀ v)
    (α : ℝ) (n : ℕ) :
    Continuous (fun p : ℝ × ℝ ↦
      weylMPlus (qpPotential α v p.1) ((p.2 : ℂ) + (kotaniEps n : ℂ) * I)) := by
  have h : Continuous ((fun q : ℂ × ℝ ↦ weylMPlus (qpPotential α v q.2) q.1) ∘
      fun p : ℝ × ℝ ↦ ((p.2 : ℂ) + (kotaniEps n : ℂ) * I, p.1)) :=
    (continuousOn_weylMPlus_qp hv α).comp_continuous
      (f := fun p : ℝ × ℝ ↦ ((p.2 : ℂ) + (kotaniEps n : ℂ) * I, p.1))
      (((Complex.continuous_ofReal.comp continuous_snd).add continuous_const).prodMk continuous_fst)
      fun _ ↦ ⟨by simp [kotaniEps_pos n], trivial⟩
  exact h

lemma continuous_weylMMinus_eps {δ₀ : ℝ} {v : ℂ → ℂ} (hv : IsAnalyticPotential δ₀ v)
    (α : ℝ) (n : ℕ) :
    Continuous (fun p : ℝ × ℝ ↦
      weylMMinus (qpPotential α v p.1) ((p.2 : ℂ) + (kotaniEps n : ℂ) * I)) := by
  have h : Continuous ((fun q : ℂ × ℝ ↦ weylMMinus (qpPotential α v q.2) q.1) ∘
      fun p : ℝ × ℝ ↦ ((p.2 : ℂ) + (kotaniEps n : ℂ) * I, p.1)) :=
    (continuousOn_weylMMinus_qp hv α).comp_continuous
      (f := fun p : ℝ × ℝ ↦ ((p.2 : ℂ) + (kotaniEps n : ℂ) * I, p.1))
      (((Complex.continuous_ofReal.comp continuous_snd).add continuous_const).prodMk continuous_fst)
      fun _ ↦ ⟨by simp [kotaniEps_pos n], trivial⟩
  exact h

private lemma measurable_kotaniH1 {δ₀ : ℝ} {v : ℂ → ℂ} (hv : IsAnalyticPotential δ₀ v)
    (α : ℝ) (n : ℕ) : Measurable (kotaniH1 α v n) :=
  ENNReal.measurable_ofReal.comp (measurable_const.mul (Real.measurable_log.comp
    (measurable_const.add (measurable_const.div
      (Complex.continuous_im.comp (continuous_weylMPlus_eps hv α n)).measurable))))

private lemma measurable_kotaniH2 {δ₀ : ℝ} {v : ℂ → ℂ} (hv : IsAnalyticPotential δ₀ v)
    (α : ℝ) (n : ℕ) : Measurable (kotaniH2 α v n) :=
  ENNReal.measurable_ofReal.comp (measurable_const.mul (Real.measurable_log.comp
    (measurable_const.add (measurable_const.div
      (Complex.continuous_im.comp (continuous_weylMMinus_eps hv α n)).measurable))))

private lemma measurable_kotaniH3 {δ₀ : ℝ} {v : ℂ → ℂ} (hv : IsAnalyticPotential δ₀ v)
    (α : ℝ) (n : ℕ) : Measurable (kotaniH3 α v n) :=
  ENNReal.measurable_ofReal.comp ((Real.measurable_log.comp (continuous_norm.measurable.comp
    ((continuous_weylMPlus_eps hv α n).measurable.add measurable_const))).div (by fun_prop))

private lemma measurable_kotaniH4 {δ₀ : ℝ} {v : ℂ → ℂ} (hv : IsAnalyticPotential δ₀ v)
    (α : ℝ) (n : ℕ) : Measurable (kotaniH4 α v n) :=
  ENNReal.measurable_ofReal.comp ((Real.measurable_log.comp (continuous_norm.measurable.comp
    ((continuous_weylMMinus_eps hv α n).measurable.add measurable_const))).div (by fun_prop))

private lemma lintegral_kotaniH1_le {δ₀ α : ℝ} {v : ℂ → ℂ}
    (hα : Irrational α) (hv : IsAnalyticPotential δ₀ v) (n : ℕ) :
    ∫⁻ p, kotaniH1 α v n p
        ∂((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (zeroLyapunovSet α v))) ≤
      ENNReal.ofReal (2 * Real.pi) := by
  rw [lintegral_prod_symm _ (measurable_kotaniH1 hv α n).aemeasurable]
  have hinner : ∀ E : ℝ, ∫⁻ x in Ioc (0 : ℝ) 1, kotaniH1 α v n (x, E) =
      ENNReal.ofReal (2 * TransferCocycle.complexifiedLyapunov α
        (qpSchrodingerCocycle ((E : ℂ) + (kotaniEps n : ℂ) * I) v) 0 / kotaniEps n) := fun E ↦ by
    have he := kotaniEps_pos n
    have hz : 0 < ((E : ℂ) + (kotaniEps n : ℂ) * I).im := by simp [he]
    have hcont_x : Continuous (fun x : ℝ ↦ (kotaniEps n)⁻¹ * Real.log (1 + kotaniEps n /
        (weylMPlus (qpPotential α v x) ((E : ℂ) + (kotaniEps n : ℂ) * I)).im)) :=
      continuous_const.mul (Continuous.log (continuous_const.add (continuous_const.div
        (Complex.continuous_im.comp (continuous_weylMPlus_phase hv α hz))
        fun x ↦ (im_weylMPlus_pos _ hz).ne')) fun x ↦ by
        have : 0 < kotaniEps n /
            (weylMPlus (qpPotential α v x) ((E : ℂ) + (kotaniEps n : ℂ) * I)).im :=
          div_pos he (im_weylMPlus_pos _ hz)
        linarith)
    have hnn : ∀ᵐ x ∂(volume.restrict (Ioc (0 : ℝ) 1)),
        0 ≤ (kotaniEps n)⁻¹ * Real.log (1 + kotaniEps n /
          (weylMPlus (qpPotential α v x) ((E : ℂ) + (kotaniEps n : ℂ) * I)).im) :=
      ae_of_all _ fun x ↦ mul_nonneg (inv_nonneg.mpr he.le)
        (Real.log_nonneg (by
          have : 0 < kotaniEps n /
              (weylMPlus (qpPotential α v x) ((E : ℂ) + (kotaniEps n : ℂ) * I)).im :=
            div_pos he (im_weylMPlus_pos _ hz)
          linarith))
    unfold kotaniH1
    rw [← ofReal_integral_eq_lintegral_ofReal
      (hcont_x.integrableOn_Icc.mono_set Ioc_subset_Icc_self) hnn]
    congr 1
    rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul,
      complexifiedLyapunov_eq_half_integral_log_im_weylMPlus hα hv E he]
    ring
  simp_rw [hinner]
  exact lintegral_div_complexifiedLyapunov_le hα hv (kotaniEps_pos n)

private lemma lintegral_kotaniH2_le {δ₀ α : ℝ} {v : ℂ → ℂ}
    (hα : Irrational α) (hv : IsAnalyticPotential δ₀ v) (n : ℕ) :
    ∫⁻ p, kotaniH2 α v n p
        ∂((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (zeroLyapunovSet α v))) ≤
      ENNReal.ofReal (2 * Real.pi) := by
  rw [lintegral_prod_symm _ (measurable_kotaniH2 hv α n).aemeasurable]
  have hinner : ∀ E : ℝ, ∫⁻ x in Ioc (0 : ℝ) 1, kotaniH2 α v n (x, E) =
      ENNReal.ofReal (2 * TransferCocycle.complexifiedLyapunov α
        (qpSchrodingerCocycle ((E : ℂ) + (kotaniEps n : ℂ) * I) v) 0 / kotaniEps n) := fun E ↦ by
    have he := kotaniEps_pos n
    have hz : 0 < ((E : ℂ) + (kotaniEps n : ℂ) * I).im := by simp [he]
    have hcont_x : Continuous (fun x : ℝ ↦ (kotaniEps n)⁻¹ * Real.log (1 + kotaniEps n /
        (weylMMinus (qpPotential α v x) ((E : ℂ) + (kotaniEps n : ℂ) * I)).im)) :=
      continuous_const.mul (Continuous.log (continuous_const.add (continuous_const.div
        (Complex.continuous_im.comp (continuous_weylMMinus_phase hv α hz))
        fun x ↦ (im_weylMMinus_pos _ hz).ne')) fun x ↦ by
        have : 0 < kotaniEps n /
            (weylMMinus (qpPotential α v x) ((E : ℂ) + (kotaniEps n : ℂ) * I)).im :=
          div_pos he (im_weylMMinus_pos _ hz)
        linarith)
    have hnn : ∀ᵐ x ∂(volume.restrict (Ioc (0 : ℝ) 1)),
        0 ≤ (kotaniEps n)⁻¹ * Real.log (1 + kotaniEps n /
          (weylMMinus (qpPotential α v x) ((E : ℂ) + (kotaniEps n : ℂ) * I)).im) :=
      ae_of_all _ fun x ↦ mul_nonneg (inv_nonneg.mpr he.le)
        (Real.log_nonneg (by
          have : 0 < kotaniEps n /
              (weylMMinus (qpPotential α v x) ((E : ℂ) + (kotaniEps n : ℂ) * I)).im :=
            div_pos he (im_weylMMinus_pos _ hz)
          linarith))
    unfold kotaniH2
    rw [← ofReal_integral_eq_lintegral_ofReal
      (hcont_x.integrableOn_Icc.mono_set Ioc_subset_Icc_self) hnn]
    congr 1
    rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul,
      complexifiedLyapunov_eq_half_integral_log_im_weylMMinus hα hv E he]
    ring
  simp_rw [hinner]
  exact lintegral_div_complexifiedLyapunov_le hα hv (kotaniEps_pos n)

private lemma lintegral_kotaniH3_le {δ₀ : ℝ} {v : ℂ → ℂ}
    (hv : IsAnalyticPotential δ₀ v) (α : ℝ) (n : ℕ) :
    ∫⁻ p, kotaniH3 α v n p
        ∂((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (zeroLyapunovSet α v))) ≤
      ENNReal.ofReal (Real.pi * Real.log 2) := by
  rw [lintegral_prod _ (measurable_kotaniH3 hv α n).aemeasurable]
  calc ∫⁻ x in Ioc (0 : ℝ) 1, ∫⁻ E in zeroLyapunovSet α v, kotaniH3 α v n (x, E)
      ≤ ∫⁻ _ in Ioc (0 : ℝ) 1, ENNReal.ofReal (Real.pi * Real.log 2) := by
        refine lintegral_mono fun x ↦ (lintegral_mono_set (subset_univ _)).trans ?_
        simpa [kotaniH3, weylMPlus_def, norm_e0Nat, one_add_one_eq_two] using
          lintegral_log_norm_resolvent_div_le
            (isSelfAdjoint_rightHalfLineOp (qpPotential α v x)) e0Nat (kotaniEps_pos n)
    _ = ENNReal.ofReal (Real.pi * Real.log 2) := by simp [Real.volume_Ioc]

private lemma lintegral_kotaniH4_le {δ₀ : ℝ} {v : ℂ → ℂ}
    (hv : IsAnalyticPotential δ₀ v) (α : ℝ) (n : ℕ) :
    ∫⁻ p, kotaniH4 α v n p
        ∂((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (zeroLyapunovSet α v))) ≤
      ENNReal.ofReal (Real.pi * Real.log 2) := by
  rw [lintegral_prod _ (measurable_kotaniH4 hv α n).aemeasurable]
  calc ∫⁻ x in Ioc (0 : ℝ) 1, ∫⁻ E in zeroLyapunovSet α v, kotaniH4 α v n (x, E)
      ≤ ∫⁻ _ in Ioc (0 : ℝ) 1, ENNReal.ofReal (Real.pi * Real.log 2) := by
        refine lintegral_mono fun x ↦ (lintegral_mono_set (subset_univ _)).trans ?_
        simpa [kotaniH4, weylMMinus_def, norm_e0Nat, one_add_one_eq_two] using
          lintegral_log_norm_resolvent_div_le
            (isSelfAdjoint_leftHalfLineOp (qpPotential α v x)) e0Nat (kotaniEps_pos n)
    _ = ENNReal.ofReal (Real.pi * Real.log 2) := by simp [Real.volume_Ioc]

private lemma det_spectralDensityMatrix_pos_of_liminf_lt_top (α : ℝ) (v : ℂ → ℂ) (x E : ℝ)
    (hE_fin : liminf (fun n : ℕ ↦
        kotaniH1 α v n (x, E) + kotaniH2 α v n (x, E) +
          kotaniH3 α v n (x, E) + kotaniH4 α v n (x, E)) atTop < ∞)
    (hE_lim : Tendsto (fun ε : ℝ ↦ (Real.pi ^ 2)⁻¹ *
        ((weylMMinus (qpPotential α v x) ((E : ℂ) + (ε : ℂ) * I)).im *
          (weylMPlus (qpPotential α v x) ((E : ℂ) + (ε : ℂ) * I)).im /
          ‖1 - weylMMinus (qpPotential α v x) ((E : ℂ) + (ε : ℂ) * I) *
            weylMPlus (qpPotential α v x) ((E : ℂ) + (ε : ℂ) * I)‖ ^ 2))
        (𝓝[>] 0) (𝓝 ((spectralDensityMatrix (qpPotential α v x) 0 E).det))) :
    0 < (spectralDensityMatrix (qpPotential α v x) 0 E).det := by
  let H : ℕ → ℝ≥0∞ := fun n ↦
    kotaniH1 α v n (x, E) + kotaniH2 α v n (x, E) +
      kotaniH3 α v n (x, E) + kotaniH4 α v n (x, E)
  let C : ℝ := (liminf H atTop).toReal + 1
  have hC_pos : 0 < C := by positivity
  have hltC : liminf H atTop < ENNReal.ofReal C := by
    rw [← ENNReal.ofReal_toReal hE_fin.ne]
    exact (ENNReal.ofReal_lt_ofReal_iff hC_pos).mpr (by linarith)
  have hfreq : ∃ᶠ n in atTop, H n < ENNReal.ofReal C :=
    Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) hltC
  let M : ℝ := Real.exp (C * (1 + E ^ 2)) + 1
  let c0 : ℝ := (Real.pi ^ 2)⁻¹ * ((2 * C + 1)⁻¹ ^ 2 / (1 + M ^ 2) ^ 2)
  have hc0_pos : 0 < c0 := by positivity
  refine hc0_pos.trans_le ?_
  by_contra hlt
  push Not at hlt
  obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hE_lim
    ((c0 - (spectralDensityMatrix (qpPotential α v x) 0 E).det) / 2) (by linarith)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max δ⁻¹ (2 * (C + 1)))
  rw [Filter.frequently_atTop] at hfreq
  obtain ⟨n, hnN, hn_lt⟩ := hfreq N₀
  have hN_le : (N₀ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hnN
  have heps_lt_δ : kotaniEps n < δ := by
    unfold kotaniEps
    have h1 : δ⁻¹ < (n : ℝ) + 1 := lt_of_le_of_lt (le_max_left _ _) (by linarith)
    exact (inv_lt_comm₀ hδ (by positivity)).mp h1
  have heps_small : kotaniEps n ≤ (2 * (C + 1))⁻¹ := by
    unfold kotaniEps
    have h1 : 2 * (C + 1) ≤ (n : ℝ) + 1 := (le_max_right _ _).trans (by linarith)
    exact inv_anti₀ (by positivity) h1
  have hH1_lt : kotaniH1 α v n (x, E) < ENNReal.ofReal C :=
    lt_of_le_of_lt (le_trans (le_trans le_self_add le_self_add) le_self_add) hn_lt
  have hH2_lt : kotaniH2 α v n (x, E) < ENNReal.ofReal C :=
    lt_of_le_of_lt (le_trans (le_trans le_add_self le_self_add) le_self_add) hn_lt
  have hH3_lt : kotaniH3 α v n (x, E) < ENNReal.ofReal C :=
    lt_of_le_of_lt (le_trans le_add_self le_self_add) hn_lt
  have hH4_lt : kotaniH4 α v n (x, E) < ENNReal.ofReal C := lt_of_le_of_lt le_add_self hn_lt
  set zn : ℂ := (E : ℂ) + (kotaniEps n : ℂ) * I
  have hzn : 0 < zn.im := by simp [zn, kotaniEps_pos n]
  have himP : (2 * C + 1)⁻¹ ≤ (weylMPlus (qpPotential α v x) zn).im :=
    lower_bound_of_log_one_add_div_le (kotaniEps_pos n) (im_weylMPlus_pos _ hzn) hC_pos.le
      heps_small ((ENNReal.ofReal_lt_ofReal_iff hC_pos).mp hH1_lt).le
  have himM : (2 * C + 1)⁻¹ ≤ (weylMMinus (qpPotential α v x) zn).im :=
    lower_bound_of_log_one_add_div_le (kotaniEps_pos n) (im_weylMMinus_pos _ hzn) hC_pos.le
      heps_small ((ENNReal.ofReal_lt_ofReal_iff hC_pos).mp hH2_lt).le
  have hnorm_of_log : ∀ w : ℂ, 0 < w.im →
      ENNReal.ofReal (Real.log ‖w + I‖ / (1 + E ^ 2)) < ENNReal.ofReal C → ‖w‖ ≤ M :=
    fun w hw hltw ↦ by
      have hdiv_lt : Real.log ‖w + I‖ / (1 + E ^ 2) < C :=
        (ENNReal.ofReal_lt_ofReal_iff hC_pos).mp hltw
      have hlog_lt : Real.log ‖w + I‖ < C * (1 + E ^ 2) :=
        (div_lt_iff₀ (by positivity)).mp hdiv_lt
      have hge1 : 1 ≤ ‖w + I‖ := by
        calc (1 : ℝ) ≤ w.im + 1 := by linarith
          _ = |(w + I).im| := by simp [abs_of_nonneg (by linarith : 0 ≤ w.im + 1)]
          _ ≤ ‖w + I‖ := Complex.abs_im_le_norm _
      have hle_exp : ‖w + I‖ ≤ Real.exp (C * (1 + E ^ 2)) := by
        rw [← Real.exp_log (lt_of_lt_of_le zero_lt_one hge1)]
        exact Real.exp_le_exp.mpr hlog_lt.le
      have htri := norm_sub_le (w + I) I
      rw [add_sub_cancel_right, Complex.norm_I] at htri
      dsimp only [M]
      linarith
  have hnormP : ‖weylMPlus (qpPotential α v x) zn‖ ≤ M :=
    hnorm_of_log _ (im_weylMPlus_pos _ hzn) hH3_lt
  have hnormM : ‖weylMMinus (qpPotential α v x) zn‖ ≤ M :=
    hnorm_of_log _ (im_weylMMinus_pos _ hzn) hH4_lt
  have hden_le : ‖1 - weylMMinus (qpPotential α v x) zn * weylMPlus (qpPotential α v x) zn‖ ^ 2 ≤
      (1 + M ^ 2) ^ 2 := by
    refine (norm_sq_one_sub_mul_le _ _).trans ?_
    have hM1 : 1 + ‖weylMMinus (qpPotential α v x) zn‖ ^ 2 ≤ 1 + M ^ 2 := by gcongr
    have hM2 : 1 + ‖weylMPlus (qpPotential α v x) zn‖ ^ 2 ≤ 1 + M ^ 2 := by gcongr
    nlinarith [sq_nonneg M]
  have hden_pos : 0 < ‖1 - weylMMinus (qpPotential α v x) zn *
      weylMPlus (qpPotential α v x) zn‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (one_sub_weylMMinus_mul_weylMPlus_ne_zero _ hzn))
  have hge_c0 : c0 ≤ (Real.pi ^ 2)⁻¹ *
      ((weylMMinus (qpPotential α v x) zn).im * (weylMPlus (qpPotential α v x) zn).im /
        ‖1 - weylMMinus (qpPotential α v x) zn * weylMPlus (qpPotential α v x) zn‖ ^ 2) := by
    dsimp only [c0]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hnum : (2 * C + 1)⁻¹ ^ 2 ≤
        (weylMMinus (qpPotential α v x) zn).im * (weylMPlus (qpPotential α v x) zn).im := by
      rw [sq]
      exact mul_le_mul himM himP (by positivity) (im_weylMMinus_pos _ hzn).le
    exact div_le_div₀
      (mul_nonneg (im_weylMMinus_pos _ hzn).le (im_weylMPlus_pos _ hzn).le)
      hnum hden_pos hden_le
  have hclose := hball (kotaniEps_pos n)
    (by simpa [Real.dist_eq, abs_of_pos (kotaniEps_pos n)] using heps_lt_δ)
  rw [Real.dist_eq] at hclose
  have hlt_c0 := (abs_lt.mp hclose).2
  linarith

/-- **Kotani's positivity theorem**: for irrational `α` and analytic `1`-periodic potential `v`,
for a.e. phase `x ∈ (0, 1]` and a.e. energy `E ∈ zeroLyapunovSet α v`, the $2 \times 2$ spectral
density matrix has strictly positive determinant `0 < det R_{V_x}(0; E)`. -/
theorem kotani_ae_det_spectralDensityMatrix_pos {δ₀ α : ℝ} {v : ℂ → ℂ}
    (hα : Irrational α) (hv : IsAnalyticPotential δ₀ v) :
    ∀ᵐ (x : ℝ) ∂(volume.restrict (Ioc (0 : ℝ) 1)),
      ∀ᵐ (E : ℝ) ∂(volume.restrict (zeroLyapunovSet α v)),
        0 < (spectralDensityMatrix (qpPotential α v x) 0 E).det := by
  let μx : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  let μE : Measure ℝ := volume.restrict (zeroLyapunovSet α v)
  let H : ℕ → ℝ × ℝ → ℝ≥0∞ := fun n p ↦
    kotaniH1 α v n p + kotaniH2 α v n p + kotaniH3 α v n p + kotaniH4 α v n p
  have hH_meas : ∀ n : ℕ, Measurable (H n) := fun n ↦
    (((measurable_kotaniH1 hv α n).add (measurable_kotaniH2 hv α n)).add
      (measurable_kotaniH3 hv α n)).add (measurable_kotaniH4 hv α n)
  have hH_int_le : ∀ n : ℕ, ∫⁻ p, H n p ∂(μx.prod μE) ≤
      ENNReal.ofReal (4 * Real.pi + 2 * Real.pi * Real.log 2) := fun n ↦ by
    have hm1 := measurable_kotaniH1 hv α n
    have hm2 := measurable_kotaniH2 hv α n
    have hm3 := measurable_kotaniH3 hv α n
    have hsplit : ∫⁻ p, H n p ∂(μx.prod μE) =
        ∫⁻ p, kotaniH1 α v n p ∂(μx.prod μE) + ∫⁻ p, kotaniH2 α v n p ∂(μx.prod μE) +
          ∫⁻ p, kotaniH3 α v n p ∂(μx.prod μE) + ∫⁻ p, kotaniH4 α v n p ∂(μx.prod μE) := by
      dsimp only [H]
      rw [lintegral_add_left (f := fun p ↦ kotaniH1 α v n p + kotaniH2 α v n p + kotaniH3 α v n p)
          ((hm1.add hm2).add hm3),
        lintegral_add_left (f := fun p ↦ kotaniH1 α v n p + kotaniH2 α v n p) (hm1.add hm2),
        lintegral_add_left hm1]
    rw [hsplit]
    calc ∫⁻ p, kotaniH1 α v n p ∂(μx.prod μE) + ∫⁻ p, kotaniH2 α v n p ∂(μx.prod μE) +
          ∫⁻ p, kotaniH3 α v n p ∂(μx.prod μE) + ∫⁻ p, kotaniH4 α v n p ∂(μx.prod μE)
        ≤ ENNReal.ofReal (2 * Real.pi) + ENNReal.ofReal (2 * Real.pi) +
          ENNReal.ofReal (Real.pi * Real.log 2) + ENNReal.ofReal (Real.pi * Real.log 2) :=
          add_le_add (add_le_add (add_le_add (lintegral_kotaniH1_le hα hv n)
            (lintegral_kotaniH2_le hα hv n)) (lintegral_kotaniH3_le hv α n))
            (lintegral_kotaniH4_le hv α n)
      _ = ENNReal.ofReal (4 * Real.pi + 2 * Real.pi * Real.log 2) := by
          have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  have hfatou : ∫⁻ p, liminf (fun n ↦ H n p) atTop ∂(μx.prod μE) < ∞ := by
    refine ((lintegral_liminf_le hH_meas).trans ?_).trans_lt
      (ENNReal.ofReal_lt_top (r := 4 * Real.pi + 2 * Real.pi * Real.log 2))
    refine liminf_le_of_le ⟨0, Eventually.of_forall fun _ ↦ bot_le⟩ fun b hb ↦ ?_
    obtain ⟨n, hn⟩ := hb.exists
    exact hn.trans (hH_int_le n)
  have hlim_meas : Measurable (fun p : ℝ × ℝ ↦ liminf (fun n ↦ H n p) atTop) :=
    Measurable.liminf hH_meas
  have hae_iter : ∀ᵐ x ∂μx, ∀ᵐ E ∂μE, liminf (fun n ↦ H n (x, E)) atTop < ∞ :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_lt hlim_meas measurable_const)).mp
      (ae_lt_top hlim_meas hfatou.ne)
  filter_upwards [hae_iter] with x hx
  have hdet_lim := ae_restrict_of_ae (s := zeroLyapunovSet α v)
    (ae_tendsto_det_im_greensMatrix_zero (qpPotential α v x))
  filter_upwards [hx, hdet_lim] with E hE_fin hE_lim
  exact det_spectralDensityMatrix_pos_of_liminf_lt_top α v x E hE_fin hE_lim

end KotaniPositivity

end Dynamics
