module

public import PaperLib.Analysis.Complex.HardySpace.HalfPlane
public import PaperLib.Optimization.Control.FrequencyResponse
public import PaperLib.Optimization.Control.SmallGain

import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Small-Gain Equivalence, Hurwitz State-Space Bridge, and Sharpness Witnesses

This module establishes the full five-way SISO continuous-time small-gain equivalence on the real
and complex $L^2(\mathbb{R})$ signal spaces and on the right-half-plane $\mathcal{H}_\infty$
algebra, bridges Hurwitz-stable finite-dimensional state-space realizations $(A, b, c)$ into
real-symmetric $\mathcal{H}_\infty$ transfer functions, and constructs concrete first-order
low-pass and high-pass non-vacuity and sharpness witnesses.

## Main declarations

- **Five-way small-gain equivalence and named corollaries**:
  `Dynamics.siso_smallGain_tfae`, `Dynamics.ltiRealOperator_smallGain_iff`,
  `Dynamics.realRHP_smallGain_iff`, `Dynamics.ltiComplexMultiplier_smallGain_iff`,
  `Dynamics.rhp_margin_smallGain_iff`.
- **Hurwitz SISO state-space bridge**:
  `Dynamics.tendsto_sisoTransferFun_cobounded_zero`,
  `Dynamics.isRealRHPTransferFun_sisoTransferFun_of_isHurwitzStable`,
  `Dynamics.rhpHInfNorm_sisoTransferFun_eq_iSup`,
  `Dynamics.rhpHInfNorm_sisoTransferFun_eq_iSup_sisoFreqResp`.
- **Non-vacuity and sharpness witnesses**:
  `Dynamics.firstOrderLowPass_witness`, `Dynamics.firstOrderHighPass_witness`.
-/

public section

open Asymptotics Bornology Filter Matrix MeasureTheory Metric Set Topology
open scoped ComplexInnerProductSpace ENNReal NNReal Polynomial

namespace Dynamics

/-! ### Section 1: Five-Way SISO Small-Gain Equivalence -/

private lemma closure_openRightHalfPlane :
    closure Complex.openRightHalfPlane = Complex.closedRightHalfPlane := by
  rw [Complex.openRightHalfPlane_def, Complex.closedRightHalfPlane_def,
    Complex.closure_setOfPred_lt_re]

private lemma imag_mem_closedRightHalfPlane (ω : ℝ) :
    Complex.I * (ω : ℂ) ∈ Complex.closedRightHalfPlane := by
  simp

private lemma one_sub_ltiRealOperator_mul {M Δ₀ : ℂ → ℂ} (hM : IsRealRHPTransferFun M)
    (hΔ₀ : IsRealRHPTransferFun Δ₀) :
    1 - ltiRealOperator M hM * ltiRealOperator Δ₀ hΔ₀ =
      ltiRealOperator (1 - M * Δ₀) (isRealRHPTransferFun_one.sub (hM.mul hΔ₀)) := by
  rw [← ltiRealOperator_one, ← ltiRealOperator_mul hM hΔ₀, ← ltiRealOperator_sub]

private lemma one_sub_smul_ltiComplexMultiplier (δ : ℂ) {M : ℂ → ℂ} (hM : IsRHPTransferFun M) :
    1 - δ • ltiComplexMultiplier M hM =
      ltiComplexMultiplier (1 - δ • M) (isRHPTransferFun_one.sub (hM.smul δ)) := by
  rw [← ltiComplexMultiplier_one, ← ltiComplexMultiplier_smul δ hM, ← ltiComplexMultiplier_sub]

private lemma delay_destabilizer_contradiction {M : ℂ → ℂ} (hM : IsRealRHPTransferFun M)
    {ε : ℝ} (hε : 0 < ε) (hsup : ε⁻¹ ≤ rhpHInfNorm M)
    (hlt : ∀ ω : ℝ, ‖M (Complex.I * (ω : ℂ))‖ < ε⁻¹)
    (hunit : ∀ (Δ₀ : ℂ → ℂ) (hΔ₀ : IsRealRHPTransferFun Δ₀),
      rhpHInfNorm Δ₀ ≤ ε → IsUnit (1 - ltiRealOperator M hM * ltiRealOperator Δ₀ hΔ₀)) :
    False := by
  have hbdd_im : BddAbove (range fun ω : ℝ ↦ ‖M (Complex.I * (ω : ℂ))‖) :=
    ⟨rhpHInfNorm M, by
      rintro _ ⟨ω, rfl⟩
      exact hM.toRHP.norm_le_rhpHInfNorm (imag_mem_closedRightHalfPlane ω)⟩
  let X := Icc (0 : ℝ) 1
  have : CompleteSpace X := isClosed_Icc.completeSpace_coe
  let F : ℕ → Set X := fun n ↦
    {T : X | ∀ ω : ℝ, (1 / ((n : ℝ) + 1)) ≤
      ‖1 - M (Complex.I * (ω : ℂ)) * delayTransferFun ε (T : ℝ) (Complex.I * (ω : ℂ))‖}
  have hF_closed : ∀ n : ℕ, IsClosed (F n) := fun n ↦ by
    have hF_eq : F n = ⋂ ω : ℝ, {T : X | (1 / ((n : ℝ) + 1)) ≤
        ‖1 - M (Complex.I * (ω : ℂ)) * delayTransferFun ε (T : ℝ) (Complex.I * (ω : ℂ))‖} := by
      ext T; simp [F]
    rw [hF_eq]
    refine isClosed_iInter fun ω ↦ ?_
    have hcont : Continuous fun T : X ↦
        ‖1 - M (Complex.I * (ω : ℂ)) *
          ((ε : ℂ) * Complex.exp (-((T : ℝ) : ℂ) * (Complex.I * (ω : ℂ))))‖ :=
      (continuous_const.sub (continuous_const.mul (continuous_const.mul
        ((Complex.continuous_ofReal.comp continuous_subtype_val).neg.mul
          continuous_const).cexp))).norm
    simpa only [delayTransferFun_def] using isClosed_le continuous_const hcont
  have hF_cover : ⋃ n : ℕ, F n = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun T ↦ Set.mem_iUnion.mpr ?_
    have hT0 : 0 ≤ (T : ℝ) := T.2.1
    have hD : IsRealRHPTransferFun (delayTransferFun ε (T : ℝ)) :=
      isRealRHPTransferFun_delayTransferFun ε hT0
    have hD_norm : rhpHInfNorm (delayTransferFun ε (T : ℝ)) ≤ ε := by
      rw [rhpHInfNorm_delayTransferFun ε hT0, abs_of_pos hε]
    have hu := hunit (delayTransferFun ε (T : ℝ)) hD hD_norm
    rw [one_sub_ltiRealOperator_mul hM hD] at hu
    obtain ⟨c, hc, hlow⟩ := bddBelow_imagAxis_of_isUnit_ltiRealOperator _ hu
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hc
    refine ⟨n, fun ω ↦ hn.le.trans ?_⟩
    simpa only [Pi.sub_apply, Pi.one_apply, Pi.mul_apply] using hlow ω
  obtain ⟨n₀, T₀, hT₀⟩ := nonempty_interior_of_iUnion_of_closed hF_closed hF_cover
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hT₀)
  let a : ℝ := max 0 ((T₀ : ℝ) - δ / 2)
  let b : ℝ := min 1 ((T₀ : ℝ) + δ / 2)
  have hab : a < b := by
    dsimp only [a, b]
    have hT0_mem := T₀.2
    refine lt_min (max_lt zero_lt_one (by linarith [hT0_mem.2]))
      (max_lt (by linarith [hT0_mem.1]) (by linarith))
  have hIcc_sub : ∀ T ∈ Icc a b, ∃ hT : T ∈ Icc (0 : ℝ) 1, (⟨T, hT⟩ : X) ∈ F n₀ := by
    intro T hTab
    have hT01 : T ∈ Icc (0 : ℝ) 1 :=
      ⟨(le_max_left 0 _).trans hTab.1, hTab.2.trans (min_le_left 1 _)⟩
    refine ⟨hT01, hball ?_⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
    have h1 : (T₀ : ℝ) - δ / 2 ≤ T := (le_max_right 0 _).trans hTab.1
    have h2 : T ≤ (T₀ : ℝ) + δ / 2 := hTab.2.trans (min_le_right 1 _)
    exact ⟨by linarith, by linarith⟩
  let δ₀ : ℝ := 1 / ((n₀ : ℝ) + 1)
  have hδ₀_pos : 0 < δ₀ := by positivity
  let W : ℝ := 2 * Real.pi / (b - a)
  have hW_pos : 0 < W := div_pos (by positivity) (sub_pos.mpr hab)
  have hcomp_cont : ContinuousOn (fun ω : ℝ ↦ ‖M (Complex.I * (ω : ℂ))‖) (Icc (-W) W) :=
    hM.toRHP.continuous_imagAxis.norm.continuousOn
  obtain ⟨ω_max, -, hω_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨0, ⟨neg_nonpos.mpr hW_pos.le, hW_pos.le⟩⟩ hcomp_cont
  let m₀ : ℝ := ‖M (Complex.I * (ω_max : ℂ))‖
  have hm₀_lt : m₀ < ε⁻¹ := hlt ω_max
  let μ : ℝ := max m₀ (ε⁻¹ * (1 - δ₀ / 2))
  have hμ_lt : μ < ε⁻¹ := by
    refine max_lt hm₀_lt ?_
    have h1 : 1 - δ₀ / 2 < 1 := by linarith
    simpa using mul_lt_mul_of_pos_left h1 (inv_pos.mpr hε)
  obtain ⟨ω₁, hω₁⟩ :=
    (lt_ciSup_iff hbdd_im).mp (hμ_lt.trans_le (hM.toRHP.rhpHInfNorm_eq_iSup_imagAxis ▸ hsup))
  have hω₁_out : ω₁ ∉ Icc (-W) W := fun hmem ↦ by
    have hle : ‖M (Complex.I * (ω₁ : ℂ))‖ ≤ m₀ := hω_max hmem
    linarith [le_max_left m₀ (ε⁻¹ * (1 - δ₀ / 2))]
  have hW_lt : W < |ω₁| := by
    rw [mem_Icc, not_and_or, not_le, not_le] at hω₁_out
    rcases hω₁_out with hneg | hpos
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith)]; exact hpos
  let ω : ℝ := |ω₁|
  have hω_pos : 0 < ω := hW_pos.trans hW_lt
  have hMω_norm : ‖M (Complex.I * (ω : ℂ))‖ = ‖M (Complex.I * (ω₁ : ℂ))‖ := by
    rcases le_total 0 ω₁ with h0 | h0
    · simp [ω, abs_of_nonneg h0]
    · have hneg : -(Complex.I * (ω₁ : ℂ)) = Complex.I * ((-ω₁ : ℝ) : ℂ) := by
        push_cast; ring
      rw [show ω = -ω₁ from abs_of_nonpos h0, ← hM.norm_imagAxis_neg ω₁]
  have hMω_gt : ε⁻¹ * (1 - δ₀ / 2) < ‖M (Complex.I * (ω : ℂ))‖ := by
    rw [hMω_norm]
    exact (le_max_right m₀ _).trans_lt hω₁
  have hMω_lt : ‖M (Complex.I * (ω : ℂ))‖ < ε⁻¹ := hlt ω
  let z : ℂ := M (Complex.I * (ω : ℂ))
  let θ : ℝ := Complex.arg z
  let k : ℤ := ⌈(ω * a - θ) / (2 * Real.pi)⌉
  let T : ℝ := (θ + 2 * Real.pi * (k : ℝ)) / ω
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hk_low : (ω * a - θ) / (2 * Real.pi) ≤ (k : ℝ) := Int.le_ceil _
  have hk_high : (k : ℝ) < (ω * a - θ) / (2 * Real.pi) + 1 := Int.ceil_lt_add_one _
  have hωa_le : ω * a ≤ θ + 2 * Real.pi * (k : ℝ) := by
    have hmul := (div_le_iff₀ h2pi).mp hk_low
    linarith
  have hωb_gt : θ + 2 * Real.pi * (k : ℝ) < ω * b := by
    have hmul := (lt_div_iff₀ h2pi).mp (by linarith : (k : ℝ) - 1 < (ω * a - θ) / (2 * Real.pi))
    have hlen : 2 * Real.pi < ω * (b - a) := by
      have h1 := mul_lt_mul_of_pos_right hW_lt (sub_pos.mpr hab)
      have h2 : W * (b - a) = 2 * Real.pi := div_mul_cancel₀ _ (sub_pos.mpr hab).ne'
      linarith
    linarith
  have hTab : T ∈ Icc a b :=
    ⟨(le_div_iff₀ hω_pos).mpr (by linarith), ((div_lt_iff₀ hω_pos).mpr (by linarith)).le⟩
  obtain ⟨_, hTF⟩ := hIcc_sub T hTab
  have hlow := hTF ω
  have hωT : ω * T = θ + 2 * Real.pi * (k : ℝ) := mul_div_cancel₀ _ hω_pos.ne'
  have hexp_eq : Complex.exp (-(T : ℂ) * (Complex.I * (ω : ℂ))) =
      Complex.exp (-(θ : ℂ) * Complex.I) := by
    have harg : -(T : ℂ) * (Complex.I * (ω : ℂ)) =
        -(θ : ℂ) * Complex.I + ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      have hωTc : ((ω * T : ℝ) : ℂ) = (θ : ℂ) + 2 * Real.pi * (k : ℂ) := by
        rw [hωT]; push_cast; ring
      calc -(T : ℂ) * (Complex.I * (ω : ℂ))
          = -(((ω * T : ℝ) : ℂ) * Complex.I) := by push_cast; ring
        _ = -(((θ : ℂ) + 2 * Real.pi * (k : ℂ)) * Complex.I) := by rw [hωTc]
        _ = -(θ : ℂ) * Complex.I + ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
            push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hprod : z * delayTransferFun ε T (Complex.I * (ω : ℂ)) = ((‖z‖ * ε : ℝ) : ℂ) := by
    rw [delayTransferFun_def, mul_left_comm, ← mul_assoc, hexp_eq]
    have hpolar : z = (‖z‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) :=
      (Complex.norm_mul_exp_arg_mul_I z).symm
    calc (ε : ℂ) * z * Complex.exp (-(θ : ℂ) * Complex.I)
        = (ε : ℂ) * ((‖z‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            Complex.exp (-(θ : ℂ) * Complex.I) := by rw [← hpolar]
      _ = ((‖z‖ : ℂ) * (ε : ℂ)) *
            (Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (-(θ : ℂ) * Complex.I)) := by ring
      _ = ((‖z‖ * ε : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I + -(θ : ℂ) * Complex.I) := by
            rw [Complex.ofReal_mul, Complex.exp_add]
      _ = ((‖z‖ * ε : ℝ) : ℂ) := by simp
  have hnorm_val : ‖1 - z * delayTransferFun ε T (Complex.I * (ω : ℂ))‖ = 1 - ‖z‖ * ε := by
    rw [hprod]
    have hreal : (1 : ℂ) - ((‖z‖ * ε : ℝ) : ℂ) = ((1 - ‖z‖ * ε : ℝ) : ℂ) := by push_cast; rfl
    rw [hreal, Complex.norm_real, Real.norm_of_nonneg]
    have := mul_lt_mul_of_pos_right hMω_lt hε
    rw [inv_mul_cancel₀ hε.ne'] at this
    exact sub_nonneg.mpr this.le
  have hsmall : 1 - ‖z‖ * ε < δ₀ := by
    have h1 := mul_lt_mul_of_pos_right hMω_gt hε
    have hmul : 1 - δ₀ / 2 < ‖z‖ * ε := by
      calc 1 - δ₀ / 2 = (ε⁻¹ * (1 - δ₀ / 2)) * ε := by
            rw [mul_comm ε⁻¹, mul_assoc, inv_mul_cancel₀ hε.ne', mul_one]
        _ < ‖z‖ * ε := h1
    linarith
  have hlow' : δ₀ ≤ 1 - ‖z‖ * ε := by
    change δ₀ ≤ ‖1 - z * delayTransferFun ε T (Complex.I * (ω : ℂ))‖ at hlow
    rwa [hnorm_val] at hlow
  linarith

private lemma rhpHInfNorm_lt_inv_of_forall_imagAxis_bddBelow {M : ℂ → ℂ}
    (hM : IsRHPTransferFun M) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ δ : ℂ, ‖δ‖ ≤ ε → ∃ c > 0, ∀ ω : ℝ, c ≤ ‖1 - δ * M (Complex.I * (ω : ℂ))‖) :
    rhpHInfNorm M < ε⁻¹ := by
  by_contra! hsup
  have hbdd_im : BddAbove (range fun ω : ℝ ↦ ‖M (Complex.I * (ω : ℂ))‖) :=
    ⟨rhpHInfNorm M, by
      rintro _ ⟨ω, rfl⟩
      exact hM.norm_le_rhpHInfNorm (imag_mem_closedRightHalfPlane ω)⟩
  by_cases hex : ∃ ω₀ : ℝ, ε⁻¹ ≤ ‖M (Complex.I * (ω₀ : ℂ))‖
  · obtain ⟨ω₀, hgain⟩ := hex
    have hMpos : 0 < ‖M (Complex.I * (ω₀ : ℂ))‖ := (inv_pos.mpr hε).trans_le hgain
    let δ : ℂ := (M (Complex.I * (ω₀ : ℂ)))⁻¹
    have hδ : ‖δ‖ ≤ ε := by
      rw [norm_inv]
      exact (inv_le_iff_one_le_mul₀' hMpos).mpr
        ((inv_le_iff_one_le_mul₀' hε).mp hgain |>.trans_eq (mul_comm _ _))
    obtain ⟨c, hc, hlow⟩ := h δ hδ
    have h0 := hlow ω₀
    rw [inv_mul_cancel₀ (norm_pos_iff.mp hMpos), sub_self, norm_zero] at h0
    linarith
  · push Not at hex
    have hseq : ∀ k : ℕ, ∃ ω : ℝ, ε⁻¹ - 1 / ((k : ℝ) + 1) < ‖M (Complex.I * (ω : ℂ))‖ := by
      intro k
      have hk_lt : ε⁻¹ - 1 / ((k : ℝ) + 1) < rhpHInfNorm M := by
        have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        linarith
      rw [hM.rhpHInfNorm_eq_iSup_imagAxis] at hk_lt
      exact (lt_ciSup_iff hbdd_im).mp hk_lt
    choose ω hω using hseq
    let z : ℕ → ℂ := fun k ↦ M (Complex.I * (ω k : ℂ))
    have hz_mem : ∀ k : ℕ, z k ∈ Metric.closedBall (0 : ℂ) ε⁻¹ := fun k ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hex (ω k)).le
    obtain ⟨z₀, _, φ, hφ_mono, hφ_lim⟩ :=
      (isCompact_closedBall (0 : ℂ) ε⁻¹).tendsto_subseq hz_mem
    have hz₀_norm : ‖z₀‖ = ε⁻¹ := by
      apply le_antisymm
      · exact le_of_tendsto hφ_lim.norm (Eventually.of_forall fun k ↦ (hex (ω (φ k))).le)
      · have hlim_low : Tendsto (fun k : ℕ ↦ ε⁻¹ - 1 / ((φ k : ℝ) + 1)) atTop (𝓝 ε⁻¹) := by
          have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
            (tendsto_one_div_add_atTop_nhds_zero_nat).comp hφ_mono.tendsto_atTop
          simpa using tendsto_const_nhds.sub h0
        exact le_of_tendsto_of_tendsto' hlim_low hφ_lim.norm fun k ↦ (hω (φ k)).le
    have hz₀_ne : z₀ ≠ 0 := norm_pos_iff.mp (hz₀_norm ▸ inv_pos.mpr hε)
    let δ : ℂ := z₀⁻¹
    have hδ : ‖δ‖ ≤ ε := by
      rw [norm_inv, hz₀_norm, inv_inv]
    obtain ⟨c, hc, hlow⟩ := h δ hδ
    have hsub_lim : Tendsto (fun k : ℕ ↦ ‖1 - δ * z (φ k)‖) atTop (𝓝 0) := by
      have h0 : 1 - δ * z₀ = 0 := by simp [δ, inv_mul_cancel₀ hz₀_ne]
      have ht : Tendsto (fun k : ℕ ↦ 1 - δ * z (φ k)) atTop (𝓝 (1 - δ * z₀)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.mul hφ_lim)
      simpa [h0] using ht.norm
    have hc_le : c ≤ 0 :=
      ge_of_tendsto hsub_lim (Eventually.of_forall fun k ↦ show c ≤ ‖1 - δ * z (φ k)‖ from
        hlow (ω (φ k)))
    linarith

/-- **Five-Way Continuous-Time SISO Small-Gain Equivalence**:
for a real-symmetric right-half-plane $\mathcal{H}_\infty$ transfer function $M$ and
$\varepsilon > 0$, the following five statements are equivalent:
1. $\|M\|_{\mathcal{H}_\infty} < \varepsilon^{-1}$;
2. $I - \mathcal{M}_M^{\mathbb{R}} \Delta$ is invertible on $L^2(\mathbb{R}, \mathbb{R})$ for all
   $\Delta \in \mathcal{B}(L^2(\mathbb{R}, \mathbb{R}))$ with $\|\Delta\| \le \varepsilon$;
3. $I - \mathcal{M}_M^{\mathbb{R}} \mathcal{M}_{\Delta_0}^{\mathbb{R}}$ is invertible on
   $L^2(\mathbb{R}, \mathbb{R})$ for all real-symmetric
   $\Delta_0 \in \mathcal{H}_\infty(\mathbb{C}_+)$ with $\|\Delta_0\|_{\mathcal{H}_\infty} \le
   \varepsilon$;
4. $I - \delta \mathcal{M}_M$ is invertible on $L^2(\mathbb{R}, \mathbb{C})$ for all $\delta \in
   \mathbb{C}$ with $|\delta| \le \varepsilon$;
5. $\inf_{\mathrm{Re}\,s \ge 0} |1 - \delta M(s)| > 0$ for all $\delta \in \mathbb{C}$ with
   $|\delta| \le \varepsilon$. -/
theorem siso_smallGain_tfae {M : ℂ → ℂ} (hM : IsRealRHPTransferFun M) {ε : ℝ} (hε : 0 < ε) :
    [ rhpHInfNorm M < ε⁻¹,
      ∀ Δ : Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ),
        ‖Δ‖ ≤ ε → IsUnit (1 - ltiRealOperator M hM * Δ),
      ∀ (Δ₀ : ℂ → ℂ) (hΔ₀ : IsRealRHPTransferFun Δ₀),
        rhpHInfNorm Δ₀ ≤ ε → IsUnit (1 - ltiRealOperator M hM * ltiRealOperator Δ₀ hΔ₀),
      ∀ δ : ℂ, ‖δ‖ ≤ ε → IsUnit (1 - δ • ltiComplexMultiplier M hM.toRHP),
      ∀ δ : ℂ, ‖δ‖ ≤ ε → ∃ c > 0, ∀ s ∈ Complex.closedRightHalfPlane, c ≤ ‖1 - δ * M s‖
    ].TFAE := by
  tfae_have 1 → 2 := by
    intro hlt Δ hΔ
    have hnorm : ‖ltiRealOperator M hM * Δ‖ < 1 := by
      calc ‖ltiRealOperator M hM * Δ‖
          ≤ ‖ltiRealOperator M hM‖ * ‖Δ‖ := norm_mul_le _ _
        _ = rhpHInfNorm M * ‖Δ‖ := by rw [norm_ltiRealOperator]
        _ ≤ rhpHInfNorm M * ε := mul_le_mul_of_nonneg_left hΔ (rhpHInfNorm_nonneg M)
        _ < ε⁻¹ * ε := mul_lt_mul_of_pos_right hlt hε
        _ = 1 := inv_mul_cancel₀ hε.ne'
    exact (Units.oneSub (ltiRealOperator M hM * Δ) hnorm).isUnit
  tfae_have 2 → 3 := fun h Δ₀ hΔ₀ hnorm ↦
    h (ltiRealOperator Δ₀ hΔ₀) (by rwa [norm_ltiRealOperator])
  tfae_have 3 → 1 := by
    intro h
    by_contra! hsup
    by_cases hex : ∃ ω₀ : ℝ, ε⁻¹ ≤ ‖M (Complex.I * (ω₀ : ℂ))‖
    · obtain ⟨ω₀, hgain⟩ := hex
      obtain ⟨Δ₀, hΔ₀, hΔ₀_norm, hmul⟩ :=
        exists_const_or_allPassTransferFun_destabilizer hM hε hgain
      have hu := h Δ₀ hΔ₀ hΔ₀_norm
      rw [one_sub_ltiRealOperator_mul hM hΔ₀] at hu
      obtain ⟨c, hc, hlow⟩ := bddBelow_imagAxis_of_isUnit_ltiRealOperator _ hu
      have h0 := hlow ω₀
      simp only [Pi.sub_apply, Pi.one_apply, Pi.mul_apply, hmul, sub_self, norm_zero] at h0
      linarith
    · push Not at hex
      exact delay_destabilizer_contradiction hM hε hsup hex h
  tfae_have 1 → 4 := by
    intro hlt δ hδ
    have hnorm : ‖δ • ltiComplexMultiplier M hM.toRHP‖ < 1 := by
      calc ‖δ • ltiComplexMultiplier M hM.toRHP‖
          = ‖δ‖ * ‖ltiComplexMultiplier M hM.toRHP‖ := norm_smul _ _
        _ = ‖δ‖ * rhpHInfNorm M := by rw [norm_ltiComplexMultiplier]
        _ ≤ ε * rhpHInfNorm M := mul_le_mul_of_nonneg_right hδ (rhpHInfNorm_nonneg M)
        _ < ε * ε⁻¹ := mul_lt_mul_of_pos_left hlt hε
        _ = 1 := mul_inv_cancel₀ hε.ne'
    exact (Units.oneSub (δ • ltiComplexMultiplier M hM.toRHP) hnorm).isUnit
  tfae_have 4 → 1 := by
    intro h
    refine rhpHInfNorm_lt_inv_of_forall_imagAxis_bddBelow hM.toRHP hε fun δ hδ ↦ ?_
    have hu := h δ hδ
    rw [one_sub_smul_ltiComplexMultiplier δ hM.toRHP] at hu
    simpa only [Pi.sub_apply, Pi.one_apply, Pi.smul_apply, smul_eq_mul] using
      bddBelow_imagAxis_of_isUnit_ltiComplexMultiplier _ hu
  tfae_have 1 → 5 := by
    intro hlt δ hδ
    refine ⟨1 - ε * rhpHInfNorm M, ?_, fun s hs ↦ ?_⟩
    · have hmul : ε * rhpHInfNorm M < 1 := by
        simpa only [mul_inv_cancel₀ hε.ne'] using mul_lt_mul_of_pos_left hlt hε
      linarith
    · have h1 : ‖δ * M s‖ ≤ ε * rhpHInfNorm M := by
        rw [norm_mul]
        exact mul_le_mul hδ (hM.toRHP.norm_le_rhpHInfNorm hs) (norm_nonneg _) hε.le
      have h2 := norm_sub_norm_le (1 : ℂ) (δ * M s)
      rw [norm_one] at h2
      linarith
  tfae_have 5 → 1 := fun h ↦
    rhpHInfNorm_lt_inv_of_forall_imagAxis_bddBelow hM.toRHP hε fun δ hδ ↦
      let ⟨c, hc, hlow⟩ := h δ hδ
      ⟨c, hc, fun ω ↦ hlow _ (imag_mem_closedRightHalfPlane ω)⟩
  tfae_finish

/-- Small-gain theorem for general real $L^2(\mathbb{R})$ perturbations $\Delta$. -/
theorem ltiRealOperator_smallGain_iff {M : ℂ → ℂ} (hM : IsRealRHPTransferFun M) {ε : ℝ}
    (hε : 0 < ε) :
    (∀ Δ : Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ),
      ‖Δ‖ ≤ ε → IsUnit (1 - ltiRealOperator M hM * Δ)) ↔ rhpHInfNorm M < ε⁻¹ :=
  (siso_smallGain_tfae hM hε).out 2 1

/-- Small-gain theorem for real-symmetric $\mathcal{H}_\infty$ LTI perturbations $\Delta_0$. -/
theorem realRHP_smallGain_iff {M : ℂ → ℂ} (hM : IsRealRHPTransferFun M) {ε : ℝ} (hε : 0 < ε) :
    (∀ (Δ₀ : ℂ → ℂ) (hΔ₀ : IsRealRHPTransferFun Δ₀),
      rhpHInfNorm Δ₀ ≤ ε → IsUnit (1 - ltiRealOperator M hM * ltiRealOperator Δ₀ hΔ₀)) ↔
      rhpHInfNorm M < ε⁻¹ :=
  (siso_smallGain_tfae hM hε).out 3 1

/-- Small-gain theorem for complex scalar feedback perturbations on
$L^2(\mathbb{R}, \mathbb{C})$. -/
theorem ltiComplexMultiplier_smallGain_iff {M : ℂ → ℂ} (hM : IsRealRHPTransferFun M) {ε : ℝ}
    (hε : 0 < ε) :
    (∀ δ : ℂ, ‖δ‖ ≤ ε → IsUnit (1 - δ • ltiComplexMultiplier M hM.toRHP)) ↔
      rhpHInfNorm M < ε⁻¹ :=
  (siso_smallGain_tfae hM hε).out 4 1

/-- Small-gain theorem in terms of uniform right-half-plane stability margins. -/
theorem rhp_margin_smallGain_iff {M : ℂ → ℂ} (hM : IsRealRHPTransferFun M) {ε : ℝ} (hε : 0 < ε) :
    (∀ δ : ℂ, ‖δ‖ ≤ ε → ∃ c > 0, ∀ s ∈ Complex.closedRightHalfPlane, c ≤ ‖1 - δ * M s‖) ↔
      rhpHInfNorm M < ε⁻¹ :=
  (siso_smallGain_tfae hM hε).out 5 1

/-! ### Section 2: Hurwitz SISO State-Space Bridge -/

private lemma sisoDenomPoly_ne_zero_of_isHurwitzStable {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsHurwitzStable) {s : ℂ} (hs : s ∈ Complex.closedRightHalfPlane) :
    (sisoDenomPoly (A.map Complex.ofRealHom)).eval s ≠ 0 := by
  intro hroot
  have hmap : Polynomial.aeval s A.charpoly = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, ← sisoDenomPoly_def, ← sisoDenomPoly_map]
    exact hroot
  have hre : s.re < 0 := isHurwitzStable_iff.mp hA s hmap
  linarith [Complex.mem_closedRightHalfPlane_iff.mp hs]

/-- Strictly proper rational state-space transfer functions vanish along `cobounded ℂ`. -/
theorem tendsto_sisoTransferFun_cobounded_zero {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (b c : V → ℝ) :
    Tendsto
      (fun s : ℂ ↦ Matrix.sisoTransferFun (A.map Complex.ofRealHom)
        (Complex.ofReal ∘ b) (Complex.ofReal ∘ c) s)
      (cobounded ℂ) (𝓝 0) := by
  by_cases hn : IsEmpty V
  · have hzero : (fun s : ℂ ↦ Matrix.sisoTransferFun (A.map Complex.ofRealHom)
        (Complex.ofReal ∘ b) (Complex.ofReal ∘ c) s) = fun _ ↦ 0 := by
      ext s; simp [sisoTransferFun_def, dotProduct]
    rw [hzero]
    exact tendsto_const_nhds
  · rw [not_isEmpty_iff] at hn
    set Ac := A.map Complex.ofRealHom
    set Bc := Complex.ofReal ∘ b
    set Cc := Complex.ofReal ∘ c
    have hdeg : (sisoNumerPoly Ac Bc Cc).degree < (sisoDenomPoly Ac).degree := by
      rw [Polynomial.degree_eq_natDegree (sisoDenomPoly_monic Ac).ne_zero,
        sisoDenomPoly_natDegree Ac]
      by_cases hN0 : sisoNumerPoly Ac Bc Cc = 0
      · rw [hN0, Polynomial.degree_zero]
        exact WithBot.bot_lt_coe _
      · rw [Polynomial.degree_eq_natDegree hN0]
        exact WithBot.coe_lt_coe.mpr (lt_of_not_ge fun hle ↦
          (Polynomial.leadingCoeff_ne_zero.mpr hN0) (by
            rw [Polynomial.leadingCoeff]
            exact coeff_sisoNumerPoly_eq_zero_of_card_le Ac Bc Cc hle))
    have hev : (fun s : ℂ ↦ (sisoNumerPoly Ac Bc Cc).eval s / (sisoDenomPoly Ac).eval s) =ᶠ[
        cobounded ℂ] sisoTransferFun Ac Bc Cc := by
      have hne : ∀ᶠ s : ℂ in cobounded ℂ, (sisoDenomPoly Ac).eval s ≠ 0 :=
        isBounded_compl_iff.mp <| by
          simpa [Set.compl_ofPred] using
            ((sisoDenomPoly Ac).roots.toFinset.finite_toSet.subset fun s hs ↦ by
              simpa [Polynomial.mem_roots (sisoDenomPoly_monic Ac).ne_zero,
                Polynomial.IsRoot.def] using hs).isBounded
      exact hne.mono fun s hs ↦ (sisoTransferFun_eq_div Ac Bc Cc hs).symm
    exact ((Polynomial.isLittleO_cobounded_of_degree_lt hdeg).tendsto_div_nhds_zero).congr' hev

/-- Any Hurwitz-stable real state-space triple `(A, b, c)` defines a real-symmetric
right-half-plane $\mathcal{H}_\infty$ transfer function. -/
theorem isRealRHPTransferFun_sisoTransferFun_of_isHurwitzStable {V : Type*} [Fintype V]
    [DecidableEq V] {A : Matrix V V ℝ} (hA : A.IsHurwitzStable) (b c : V → ℝ) :
    IsRealRHPTransferFun
      (fun s : ℂ ↦ Matrix.sisoTransferFun (A.map Complex.ofRealHom)
        (Complex.ofReal ∘ b) (Complex.ofReal ∘ c) s) := by
  set Ac := A.map Complex.ofRealHom
  set Bc := Complex.ofReal ∘ b
  set Cc := Complex.ofReal ∘ c
  let G : ℂ → ℂ := fun s ↦ Matrix.sisoTransferFun Ac Bc Cc s
  let Q : ℂ → ℂ := fun s ↦ (sisoNumerPoly Ac Bc Cc).eval s / (sisoDenomPoly Ac).eval s
  have hGQ : ∀ s ∈ Complex.closedRightHalfPlane, G s = Q s := fun s hs ↦
    sisoTransferFun_eq_div Ac Bc Cc (sisoDenomPoly_ne_zero_of_isHurwitzStable hA hs)
  have hdiff_Q : DifferentiableOn ℂ Q Complex.openRightHalfPlane :=
    (Polynomial.differentiable _).differentiableOn.div
      (Polynomial.differentiable _).differentiableOn fun s hs ↦
        sisoDenomPoly_ne_zero_of_isHurwitzStable hA
          (Complex.openRightHalfPlane_subset_closedRightHalfPlane hs)
  have hcont_Q : ContinuousOn Q Complex.closedRightHalfPlane :=
    (Polynomial.continuous _).continuousOn.div (Polynomial.continuous _).continuousOn
      fun s hs ↦ sisoDenomPoly_ne_zero_of_isHurwitzStable hA hs
  have hdiff_G : DifferentiableOn ℂ G Complex.openRightHalfPlane :=
    hdiff_Q.congr fun s hs ↦ hGQ s (Complex.openRightHalfPlane_subset_closedRightHalfPlane hs)
  have hcont_G : ContinuousOn G Complex.closedRightHalfPlane := hcont_Q.congr hGQ
  have hcob : Tendsto (fun s : ℂ ↦ ‖G s‖) (cobounded ℂ) (𝓝 0) := by
    simpa only [norm_zero] using (tendsto_sisoTransferFun_cobounded_zero A b c).norm
  obtain ⟨R, -, hR⟩ :=
    (Filter.hasBasis_cobounded_norm.tendsto_left_iff.mp hcob) (Iic 1) (Iic_mem_nhds zero_lt_one)
  let K : Set ℂ := Complex.closedRightHalfPlane ∩ Metric.closedBall (0 : ℂ) R
  have hK_comp : IsCompact K :=
    (isCompact_closedBall (0 : ℂ) R).inter_left Complex.isClosed_closedRightHalfPlane
  have hK_bdd : BddAbove ((fun s : ℂ ↦ ‖G s‖) '' K) :=
    (hK_comp.image_of_continuousOn
      (hcont_G.norm.mono Set.inter_subset_left)).bddAbove
  obtain ⟨B, hB⟩ := hK_bdd
  rw [isRealRHPTransferFun_iff, isRHPTransferFun_iff]
  refine ⟨⟨⟨hdiff_G, ?_⟩, ⟨max B 1, ?_⟩⟩, ?_⟩
  · rwa [closure_openRightHalfPlane]
  · rintro _ ⟨s, hs, rfl⟩
    dsimp only
    by_cases hsR : ‖s‖ ≤ R
    · have hmem : s ∈ K := ⟨hs, by simpa [Metric.mem_closedBall, dist_zero_right] using hsR⟩
      exact (hB ⟨s, hmem, rfl⟩).trans (le_max_left _ _)
    · push Not at hsR
      exact (hR hsR.le).trans (le_max_right _ _)
  · intro s _
    have hmap := sisoTransferFun_map (starRingEnd ℂ) Ac Bc Cc s
    have hAc : Ac.map (starRingEnd ℂ) = Ac := by ext i j; simp [Ac]
    have hBc : (starRingEnd ℂ) ∘ Bc = Bc := by ext i; simp [Bc]
    have hCc : (starRingEnd ℂ) ∘ Cc = Cc := by ext i; simp [Cc]
    rw [hAc, hBc, hCc] at hmap
    exact hmap

/-- The $\mathcal{H}_\infty$ norm of a Hurwitz-stable SISO state-space transfer function equals
its supremum along the imaginary axis. -/
theorem rhpHInfNorm_sisoTransferFun_eq_iSup {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsHurwitzStable) (b c : V → ℝ) :
    rhpHInfNorm
        (fun s : ℂ ↦ Matrix.sisoTransferFun (A.map Complex.ofRealHom)
          (Complex.ofReal ∘ b) (Complex.ofReal ∘ c) s) =
      ⨆ ω : ℝ, ‖Matrix.sisoTransferFun (A.map Complex.ofRealHom)
        (Complex.ofReal ∘ b) (Complex.ofReal ∘ c) (Complex.I * (ω : ℂ))‖ :=
  (isRealRHPTransferFun_sisoTransferFun_of_isHurwitzStable hA b c)
    |>.toRHP.rhpHInfNorm_eq_iSup_imagAxis

/-- The $\mathcal{H}_\infty$ norm of a Hurwitz-stable SISO state-space transfer function equals
the supremum of `Matrix.sisoFreqResp A b c ω` over $\omega \in \mathbb{R}$. -/
theorem rhpHInfNorm_sisoTransferFun_eq_iSup_sisoFreqResp {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsHurwitzStable) (b c : V → ℝ) :
    rhpHInfNorm
        (fun s : ℂ ↦ Matrix.sisoTransferFun (A.map Complex.ofRealHom)
          (Complex.ofReal ∘ b) (Complex.ofReal ∘ c) s) =
      ⨆ ω : ℝ, ‖Matrix.sisoFreqResp A b c ω‖ := by
  rw [rhpHInfNorm_sisoTransferFun_eq_iSup hA b c]
  rfl

/-! ### Section 3: Non-Vacuity and Sharpness Witnesses -/

/-- **First-Order Low-Pass Witness**: $M(s) = (s + 1)^{-1}$ arises from the Hurwitz realization
$(-1, 1, 1)$, has $\|M\|_{\mathcal{H}_\infty} = 1$, is robustly stable against real $L^2$
perturbations of norm at most $\varepsilon$ iff $\varepsilon < 1$, and is destabilized at
$\varepsilon = 1$ by the unit static gain $\Delta_0 = 1$. -/
theorem firstOrderLowPass_witness :
    let A : Matrix (Fin 1) (Fin 1) ℝ := !![(-1 : ℝ)]
    let b : Fin 1 → ℝ := ![1]
    let c : Fin 1 → ℝ := ![1]
    let M : ℂ → ℂ := fun s ↦ (s + 1)⁻¹
    A.IsHurwitzStable ∧
      (∀ s : ℂ, Matrix.sisoTransferFun (A.map Complex.ofRealHom)
        (Complex.ofReal ∘ b) (Complex.ofReal ∘ c) s = M s) ∧
      ∃ hM : IsRealRHPTransferFun M,
        rhpHInfNorm M = 1 ∧
          (∀ ε : ℝ, 0 < ε →
            ((∀ Δ : Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ),
              ‖Δ‖ ≤ ε → IsUnit (1 - ltiRealOperator M hM * Δ)) ↔ ε < 1)) ∧
          (rhpHInfNorm (1 : ℂ → ℂ) ≤ 1 ∧
            ¬ IsUnit (1 - ltiRealOperator M hM *
              ltiRealOperator (1 : ℂ → ℂ) isRealRHPTransferFun_one)) := by
  intro A b c M
  have hA : A.IsHurwitzStable := by
    rw [Matrix.isHurwitzStable_iff]
    intro z hz
    have hchar : A.charpoly = Polynomial.X + 1 := by
      rw [Matrix.charpoly, Matrix.det_fin_one]
      simp [A]
    rw [hchar, map_add, Polynomial.aeval_X, map_one] at hz
    have hz1 : z = -1 := eq_neg_of_add_eq_zero_left hz
    simp [hz1]
  have hG : ∀ s : ℂ, Matrix.sisoTransferFun (A.map Complex.ofRealHom)
      (Complex.ofReal ∘ b) (Complex.ofReal ∘ c) s = M s := by
    intro s
    have hmat : s • (1 : Matrix (Fin 1) (Fin 1) ℂ) - A.map Complex.ofRealHom = !![s + 1] := by
      ext i j; fin_cases i; fin_cases j; simp [A, sub_eq_add_neg]
    have hinv : (!![s + 1] : Matrix (Fin 1) (Fin 1) ℂ)⁻¹ = !![(s + 1)⁻¹] := by
      by_cases hs : s + 1 = 0
      · have hzero : (!![s + 1] : Matrix (Fin 1) (Fin 1) ℂ) = 0 := by
          ext i j; fin_cases i; fin_cases j; simp [hs]
        rw [hzero, hs, (inv_zero : (0 : ℂ)⁻¹ = 0), Matrix.inv_zero]
        ext i j; fin_cases i; fin_cases j; simp
      · apply Matrix.inv_eq_right_inv
        ext i j; fin_cases i; fin_cases j
        simp [Matrix.mul_apply, mul_inv_cancel₀ hs]
    rw [Matrix.sisoTransferFun_def, hmat, hinv]
    simp [dotProduct, Matrix.mulVec, b, c, M]
  have hM : IsRealRHPTransferFun M := by
    have hG' := isRealRHPTransferFun_sisoTransferFun_of_isHurwitzStable hA b c
    rwa [show (fun s : ℂ ↦ Matrix.sisoTransferFun (A.map Complex.ofRealHom)
      (Complex.ofReal ∘ b) (Complex.ofReal ∘ c) s) = M from funext hG] at hG'
  have hnorm : rhpHInfNorm M = 1 := by
    apply le_antisymm
    · rw [hM.toRHP.rhpHInfNorm_le_iff]
      intro s hs
      have hre : (1 : ℝ) ≤ (s + 1).re := by
        simpa using add_le_add_left (Complex.mem_closedRightHalfPlane_iff.mp hs) 1
      have hnorm_ge : 1 ≤ ‖s + 1‖ := hre.trans (Complex.re_le_norm _)
      simpa only [M, norm_inv] using inv_le_one_of_one_le₀ hnorm_ge
    · have h0 := hM.toRHP.norm_le_rhpHInfNorm (by simp : (0 : ℂ) ∈ Complex.closedRightHalfPlane)
      simpa [M] using h0
  refine ⟨hA, hG, hM, hnorm, fun ε hε ↦ ?_, ?_⟩
  · rw [ltiRealOperator_smallGain_iff hM hε, hnorm]
    exact ⟨fun h ↦ (one_lt_inv₀ hε).mp h, fun h ↦ (one_lt_inv₀ hε).mpr h⟩
  · refine ⟨by simp, fun hu ↦ ?_⟩
    rw [one_sub_ltiRealOperator_mul hM isRealRHPTransferFun_one] at hu
    obtain ⟨c₀, hc₀, hlow⟩ := bddBelow_imagAxis_of_isUnit_ltiRealOperator _ hu
    have h0 := hlow 0
    have hval : (1 - M * (1 : ℂ → ℂ)) (Complex.I * ((0 : ℝ) : ℂ)) = 0 := by
      simp [M]
    rw [hval, norm_zero] at h0
    linarith

/-- **First-Order High-Pass Sharpness Witness**: $M(s) = s / (s + 1)$ lies in
$\mathcal{H}_\infty(\mathbb{C}_+)$ with $\|M\|_{\mathcal{H}_\infty} = 1$, satisfies
$1 - M(s) \neq 0$ pointwise everywhere on $\overline{\mathbb{C}}_+$, yet
$I - \mathcal{M}_M$ is not invertible on $L^2(\mathbb{R}, \mathbb{C})$, showing that the uniform
lower bound $\exists c > 0$ in the small-gain criterion is essential. -/
theorem firstOrderHighPass_witness :
    let M : ℂ → ℂ := fun s ↦ s / (s + 1)
    ∃ hM : IsRealRHPTransferFun M,
      rhpHInfNorm M = 1 ∧
        (∀ s ∈ Complex.closedRightHalfPlane, 1 - M s ≠ 0) ∧
        ¬ IsUnit (1 - ltiComplexMultiplier M hM.toRHP) := by
  intro M
  have hden : ∀ s ∈ Complex.closedRightHalfPlane, s + 1 ≠ 0 := fun s hs h0 ↦ by
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hre
    linarith [Complex.mem_closedRightHalfPlane_iff.mp hs]
  have hnorm_le : ∀ s ∈ Complex.closedRightHalfPlane, ‖M s‖ ≤ 1 := fun s hs ↦ by
    have hpos : 0 < ‖s + 1‖ := norm_pos_iff.mpr (hden s hs)
    rw [show M s = s / (s + 1) from rfl, norm_div]
    refine (div_le_one hpos).mpr ?_
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero]
    nlinarith [Complex.mem_closedRightHalfPlane_iff.mp hs]
  have hM : IsRealRHPTransferFun M := by
    rw [isRealRHPTransferFun_iff, isRHPTransferFun_iff]
    refine ⟨⟨⟨?_, ?_⟩, ⟨1, ?_⟩⟩, ?_⟩
    · exact differentiable_id.differentiableOn.div
        (differentiable_id.add_const 1).differentiableOn fun s hs ↦
          hden s (Complex.openRightHalfPlane_subset_closedRightHalfPlane hs)
    · rw [closure_openRightHalfPlane]
      exact continuous_id.continuousOn.div (continuous_id.add continuous_const).continuousOn hden
    · rintro _ ⟨s, hs, rfl⟩
      exact hnorm_le s hs
    · intro s _
      simp [M]
  have hnorm : rhpHInfNorm M = 1 := by
    apply le_antisymm ((hM.toRHP.rhpHInfNorm_le_iff).mpr hnorm_le)
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
    have hk_mem : ((k : ℝ) : ℂ) ∈ Complex.closedRightHalfPlane := by simp
    have hMk := hM.toRHP.norm_le_rhpHInfNorm hk_mem
    have hval : ‖M ((k : ℝ) : ℂ)‖ = (k : ℝ) / ((k : ℝ) + 1) := by
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hreal : M ((k : ℝ) : ℂ) = (((k : ℝ) / ((k : ℝ) + 1) : ℝ) : ℂ) := by
        dsimp only [M]; push_cast; rfl
      rw [hreal, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg k) hk1.le)]
    rw [hval] at hMk
    have hdiff : 1 - (k : ℝ) / ((k : ℝ) + 1) = 1 / ((k : ℝ) + 1) := by
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hk1]; ring
    linarith
  refine ⟨hM, hnorm, fun s hs h0 ↦ ?_, fun hu ↦ ?_⟩
  · have hsub : 1 - M s = 1 / (s + 1) := by
      dsimp only [M]
      rw [one_sub_div (hden s hs), add_sub_cancel_left]
    rw [hsub, one_div, inv_eq_zero] at h0
    exact hden s hs h0
  · rw [← one_smul ℂ (ltiComplexMultiplier M hM.toRHP),
      one_sub_smul_ltiComplexMultiplier 1 hM.toRHP] at hu
    obtain ⟨c, hc, hlow⟩ := bddBelow_imagAxis_of_isUnit_ltiComplexMultiplier _ hu
    let ω : ℝ := c⁻¹ + 1
    have hω_pos : 0 < ω := by positivity
    have him : ω ≤ ‖Complex.I * (ω : ℂ) + 1‖ := by
      have h1 : |(Complex.I * (ω : ℂ) + 1).im| = ω := by
        simp [abs_of_pos hω_pos]
      calc ω = |(Complex.I * (ω : ℂ) + 1).im| := h1.symm
        _ ≤ ‖Complex.I * (ω : ℂ) + 1‖ := Complex.abs_im_le_norm _
    have hden_ne : Complex.I * (ω : ℂ) + 1 ≠ 0 :=
      hden _ (imag_mem_closedRightHalfPlane ω)
    have hsub : (1 - (1 : ℂ) • M) (Complex.I * (ω : ℂ)) =
        1 / (Complex.I * (ω : ℂ) + 1) := by
      simp only [Pi.sub_apply, Pi.one_apply, Pi.smul_apply, smul_eq_mul, one_mul, M]
      rw [one_sub_div hden_ne, add_sub_cancel_left]
    have hval := hlow ω
    rw [hsub, one_div, norm_inv] at hval
    have hlt : ‖Complex.I * (ω : ℂ) + 1‖⁻¹ < c := by
      have hc1 : c⁻¹ < ‖Complex.I * (ω : ℂ) + 1‖ := by dsimp [ω] at him; linarith
      exact (inv_lt_comm₀ hc (norm_pos_iff.mpr hden_ne)).mp hc1
    linarith

end Dynamics
