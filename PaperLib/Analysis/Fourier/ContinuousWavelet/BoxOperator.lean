/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Fourier.ContinuousWavelet.Moyal
public import Mathlib.MeasureTheory.Integral.Prod

import PaperLib.Analysis.PDE.LogarithmicLaplacian.ConvolutionMultiplier
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Truncated Wavelet Box Reconstruction Operator and Schwartz Pairing

This module establishes strong continuity of `waveletAtomLp` on `(ℝ \ {0}) × ℝ`, defines the
scale-, translation-, and frequency-truncated continuous wavelet reconstruction operator
`MeasureTheory.cwtTruncatedReconstruct` and its general compact-box variant
`MeasureTheory.cwtBoxReconstruct`, and proves the Schwartz inner-product representation
`MeasureTheory.inner_cwtBoxReconstruct_schwartz`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `MeasureTheory.setIntegral_mul_le_sqrt_mul_sqrt`,
  `MeasureTheory.norm_setIntegral_mul_le_sqrt_mul_sqrt`,
  `MeasureTheory.norm_le_of_forall_schwartz_inner_le`,
  `MeasureTheory.norm_sq_toLp_schwartz`:
  set-integral Cauchy–Schwarz inequalities and $L^2(\mathbb{R})$ norm duality over Schwartz space.
* `MeasureTheory.continuousOn_waveletAtomLp`:
  strong $L^2(\mathbb{R})$ continuity of `(a, b) ↦ waveletAtomLp ψ a b` off `a = 0`.
* `MeasureTheory.cwtTruncatedReconstruct`, `MeasureTheory.cwtScaleShell`,
  `MeasureTheory.cwtTruncSpecKernel`, `MeasureTheory.cwtBoxReconstruct`,
  `MeasureTheory.cwtTruncatedReconstruct_eq_cwtBoxReconstruct`:
  truncated wavelet reconstruction operator and compact-box spectral kernel.
* `MeasureTheory.inner_cwtBoxReconstruct_schwartz`:
  exact Schwartz inner-product formula for `cwtBoxReconstruct`.
-/

public section
noncomputable section

open MeasureTheory Real Set Filter Topology
open PaperLib.MeasureTheory (norm_bochnerFourier_le continuous_bochnerFourier)
open scoped ENNReal FourierTransform InnerProductSpace ComplexConjugate SchwartzMap

namespace MeasureTheory

private lemma norm_bochnerFourier_real_le (ψ : ℝ → ℂ) (ω : ℝ) :
    ‖bochnerFourier ψ ω‖ ≤ ((2 * Real.pi) ^ (-(1 : ℝ) / 2)) * ∫ t : ℝ, ‖ψ t‖ := by
  simpa only [Module.finrank_self ℝ, Nat.cast_one] using norm_bochnerFourier_le ψ ω

private lemma waveletAtomLp_sub (ψ₁ ψ₂ : Lp ℂ 2 (volume : Measure ℝ)) (a b : ℝ) :
    waveletAtomLp (ψ₁ - ψ₂) a b = waveletAtomLp ψ₁ a b - waveletAtomLp ψ₂ a b := by
  by_cases ha : a = 0
  · subst ha; simp
  · rw [waveletAtomLp_apply_of_ne_zero _ ha b, waveletAtomLp_apply_of_ne_zero _ ha b,
      waveletAtomLp_apply_of_ne_zero _ ha b, map_sub, map_sub]

/-! ### 1. Set-Integral Cauchy–Schwarz and Schwartz `L²` Duality -/

section SchwartzDuality

/-- Cauchy–Schwarz inequality for real set integrals on a measurable subset `s ⊆ ℝ`. -/
theorem setIntegral_mul_le_sqrt_mul_sqrt {s : Set ℝ} {u v : ℝ → ℝ}
    (hu : IntegrableOn (fun x ↦ u x ^ 2) s volume)
    (hv : IntegrableOn (fun x ↦ v x ^ 2) s volume)
    (huv : IntegrableOn (fun x ↦ u x * v x) s volume) :
    ∫ x in s, u x * v x ≤ Real.sqrt (∫ x in s, u x ^ 2) * Real.sqrt (∫ x in s, v x ^ 2) := by
  set A : ℝ := ∫ x in s, u x ^ 2
  set B : ℝ := ∫ x in s, u x * v x
  set C : ℝ := ∫ x in s, v x ^ 2
  have hA : 0 ≤ A := setIntegral_nonneg_of_ae (.of_forall fun _ ↦ sq_nonneg _)
  have hC : 0 ≤ C := setIntegral_nonneg_of_ae (.of_forall fun _ ↦ sq_nonneg _)
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * B + C := by
    intro t
    have hint1 : IntegrableOn (fun x ↦ t ^ 2 * u x ^ 2 - 2 * t * (u x * v x)) s volume :=
      (hu.const_mul (t ^ 2)).sub (huv.const_mul (2 * t))
    have hnn : 0 ≤ ∫ x in s, (t ^ 2 * u x ^ 2 - 2 * t * (u x * v x)) + v x ^ 2 :=
      setIntegral_nonneg_of_ae (.of_forall fun x ↦ by
        change 0 ≤ t ^ 2 * u x ^ 2 - 2 * t * (u x * v x) + v x ^ 2
        nlinarith [sq_nonneg (t * u x - v x)])
    have heq : (∫ x in s, (t ^ 2 * u x ^ 2 - 2 * t * (u x * v x)) + v x ^ 2) =
        t ^ 2 * A - 2 * t * B + C := by
      rw [integral_add hint1 hv, integral_sub (hu.const_mul _) (huv.const_mul _),
        integral_const_mul, integral_const_mul]
    linarith
  rcases eq_or_lt_of_le hA with hA0 | hApos
  · rw [← hA0, Real.sqrt_zero, zero_mul]
    by_contra hBpos; push Not at hBpos
    have hq := hquad ((C + 1) / (2 * B))
    rw [← hA0, mul_zero, zero_sub] at hq
    have hcancel : 2 * ((C + 1) / (2 * B)) * B = C + 1 := by field_simp [hBpos.ne']
    linarith
  · have hq := hquad (B / A)
    have hsimp : (B / A) ^ 2 * A - 2 * (B / A) * B + C = C - B ^ 2 / A := by
      field_simp [hApos.ne']; ring
    rw [hsimp] at hq
    have hBsq : B ^ 2 ≤ A * C := ((div_le_iff₀ hApos).mp (by linarith)).trans_eq (mul_comm C A)
    calc B ≤ Real.sqrt (B ^ 2) := Real.le_sqrt_of_sq_le le_rfl
      _ ≤ Real.sqrt (A * C) := Real.sqrt_le_sqrt hBsq
      _ = Real.sqrt A * Real.sqrt C := Real.sqrt_mul hA C

/-- Cauchy–Schwarz bound for the norm of a complex product set integral. -/
theorem norm_setIntegral_mul_le_sqrt_mul_sqrt {s : Set ℝ} {f g : ℝ → ℂ}
    (hf : IntegrableOn (fun x ↦ ‖f x‖ ^ 2) s volume)
    (hg : IntegrableOn (fun x ↦ ‖g x‖ ^ 2) s volume)
    (hfg : IntegrableOn (fun x ↦ f x * g x) s volume) :
    ‖∫ x in s, f x * g x‖ ≤
      Real.sqrt (∫ x in s, ‖f x‖ ^ 2) * Real.sqrt (∫ x in s, ‖g x‖ ^ 2) :=
  (norm_integral_le_integral_norm _).trans <|
    (by simp_rw [norm_mul] : ∫ x in s, ‖f x * g x‖ = ∫ x in s, ‖f x‖ * ‖g x‖).symm ▸
      setIntegral_mul_le_sqrt_mul_sqrt hf hg
        (hfg.norm.congr (ae_of_all _ fun x ↦ norm_mul (f x) (g x)))

/-- Norm bound in `L²(ℝ)` from uniform inner-product bounds against Schwartz test functions. -/
theorem norm_le_of_forall_schwartz_inner_le (x : Lp ℂ 2 (volume : Measure ℝ))
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ φ : 𝓢(ℝ, ℂ), ‖⟪x, φ.toLp 2 volume⟫_ℂ‖ ≤ C * ‖φ.toLp 2 volume‖) :
    ‖x‖ ≤ C := by
  have hdense := SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (p := 2)
    (μ := volume) ENNReal.ofNat_ne_top
  have hclosed : IsClosed {y : Lp ℂ 2 (volume : Measure ℝ) | ‖⟪x, y⟫_ℂ‖ ≤ C * ‖y‖} :=
    isClosed_le ((continuous_const.inner continuous_id).norm) (continuous_const.mul continuous_norm)
  have hmem : x ∈ {y : Lp ℂ 2 (volume : Measure ℝ) | ‖⟪x, y⟫_ℂ‖ ≤ C * ‖y‖} :=
    hdense.induction_on (p := fun y ↦ ‖⟪x, y⟫_ℂ‖ ≤ C * ‖y‖) x hclosed fun φ ↦ h φ
  have hsq : ‖x‖ * ‖x‖ ≤ C * ‖x‖ := by
    calc ‖x‖ * ‖x‖ = ‖x‖ ^ 2 := (sq ‖x‖).symm
      _ = RCLike.re ⟪x, x⟫_ℂ := (inner_self_eq_norm_sq (𝕜 := ℂ) x).symm
      _ ≤ ‖⟪x, x⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ C * ‖x‖ := hmem
  rcases eq_or_lt_of_le (norm_nonneg x) with hx0 | hxpos
  · rwa [← hx0]
  · exact le_of_mul_le_mul_right hsq hxpos

/-- Integral norm-squared formula for the `L²(ℝ)` embedding of a Schwartz function. -/
theorem norm_sq_toLp_schwartz (φ : 𝓢(ℝ, ℂ)) :
    ∫ t : ℝ, ‖(φ : ℝ → ℂ) t‖ ^ 2 = ‖φ.toLp 2 volume‖ ^ 2 := by
  have hre : ‖φ.toLp 2 volume‖ ^ 2 = RCLike.re ⟪φ.toLp 2 volume, φ.toLp 2 volume⟫_ℂ :=
    (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
  rw [hre, L2.inner_def, ← integral_re (L2.integrable_inner _ _)]
  refine integral_congr_ae ?_
  filter_upwards [φ.coeFn_toLp 2 volume] with t ht
  rw [inner_self_eq_norm_sq (𝕜 := ℂ), ht]

end SchwartzDuality

/-! ### 2. Strong Continuity of `waveletAtomLp` -/

section AtomContinuity

private lemma norm_cwtAtom_schwartz_le (φ : 𝓢(ℝ, ℂ)) {a₀ : ℝ} (ha₀ : a₀ ≠ 0) (b₀ : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ a b t : ℝ, |a₀| / 2 ≤ |a| → |a| ≤ 2 * |a₀| → |b - b₀| ≤ 1 →
      ‖cwtAtom (φ : ℝ → ℂ) a b t‖ ≤ K / (1 + ((t - b₀) / a₀) ^ 2) := by
  obtain ⟨C₀, _, h0⟩ := φ.decay 0 0
  obtain ⟨C₂, _, h2⟩ := φ.decay 2 0
  simp only [norm_iteratedFDeriv_zero, pow_zero, one_mul, Real.norm_eq_abs] at h0 h2
  let M : ℝ := C₀ + C₂ + 1
  have hM_pos : 0 < M := by linarith [norm_nonneg (φ 0), h0 0]
  have ha₀_pos : 0 < |a₀| := abs_pos.mpr ha₀
  let D₀ : ℝ := 8 + 2 * (|a₀|⁻¹) ^ 2
  refine ⟨(Real.sqrt (|a₀| / 2))⁻¹ * M * D₀, by positivity, fun a b t ha_lo ha_hi hb_hi ↦ ?_⟩
  have ha_ne : a ≠ 0 := by intro h; rw [h, abs_zero] at ha_lo; linarith
  have hM : ‖φ ((t - b) / a)‖ ≤ M / (1 + ((t - b) / a) ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : ‖φ ((t - b) / a)‖ * (1 + ((t - b) / a) ^ 2) =
        ‖φ ((t - b) / a)‖ + |(t - b) / a| ^ 2 * ‖φ ((t - b) / a)‖ := by rw [sq_abs]; ring
    linarith [h0 ((t - b) / a), h2 ((t - b) / a)]
  have hden : 1 / (1 + ((t - b) / a) ^ 2) ≤ D₀ / (1 + ((t - b₀) / a₀) ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hlin : (t - b₀) / a₀ = (a / a₀) * ((t - b) / a) + (b - b₀) / a₀ := by
      field_simp [ha₀, ha_ne]; ring
    have hratio_a : |a / a₀| ≤ 2 := by rw [abs_div, div_le_iff₀ ha₀_pos]; linarith
    have hratio_b : |(b - b₀) / a₀| ≤ |a₀|⁻¹ := by
      rw [abs_div, div_eq_mul_inv]
      simpa using mul_le_mul_of_nonneg_right hb_hi (inv_nonneg.mpr ha₀_pos.le)
    have habs_z : |(t - b₀) / a₀| ≤ 2 * |(t - b) / a| + |a₀|⁻¹ := by
      calc |(t - b₀) / a₀| ≤ |(a / a₀) * ((t - b) / a)| + |(b - b₀) / a₀| := by
            rw [hlin]; exact abs_add_le _ _
        _ = |a / a₀| * |(t - b) / a| + |(b - b₀) / a₀| := by rw [abs_mul]
        _ ≤ 2 * |(t - b) / a| + |a₀|⁻¹ := by gcongr
    have hsq_z : ((t - b₀) / a₀) ^ 2 ≤ 8 * ((t - b) / a) ^ 2 + 2 * (|a₀|⁻¹) ^ 2 := by
      have h1 : ((t - b₀) / a₀) ^ 2 ≤ (2 * |(t - b) / a| + |a₀|⁻¹) ^ 2 := by
        rw [← sq_abs ((t - b₀) / a₀)]; exact pow_le_pow_left₀ (abs_nonneg _) habs_z 2
      have h2' : |(t - b) / a| ^ 2 = ((t - b) / a) ^ 2 := sq_abs _
      nlinarith [sq_nonneg (2 * |(t - b) / a| - |a₀|⁻¹), sq_nonneg ((t - b) / a),
        sq_nonneg (|a₀|⁻¹)]
    dsimp only [D₀]; nlinarith [sq_nonneg ((t - b) / a), sq_nonneg (|a₀|⁻¹)]
  rw [cwtAtom_apply, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  have hsr_inv : (Real.sqrt |a|)⁻¹ ≤ (Real.sqrt (|a₀| / 2))⁻¹ :=
    inv_anti₀ (Real.sqrt_pos.mpr (half_pos ha₀_pos)) (Real.sqrt_le_sqrt ha_lo)
  calc (Real.sqrt |a|)⁻¹ * ‖φ ((t - b) / a)‖
      ≤ (Real.sqrt (|a₀| / 2))⁻¹ * (M / (1 + ((t - b) / a) ^ 2)) :=
        mul_le_mul hsr_inv hM (norm_nonneg _) (inv_nonneg.mpr (Real.sqrt_nonneg _))
    _ = (Real.sqrt (|a₀| / 2))⁻¹ * (M * (1 / (1 + ((t - b) / a) ^ 2))) := by ring
    _ ≤ (Real.sqrt (|a₀| / 2))⁻¹ * (M * (D₀ / (1 + ((t - b₀) / a₀) ^ 2))) := by gcongr
    _ = ((Real.sqrt (|a₀| / 2))⁻¹ * M * D₀) / (1 + ((t - b₀) / a₀) ^ 2) := by ring

/-- Strong $L^2(\mathbb{R})$ continuity of `(a, b) ↦ waveletAtomLp ψ a b` on
`{p : ℝ × ℝ | p.1 ≠ 0}`. -/
theorem continuousOn_waveletAtomLp (ψ : Lp ℂ 2 (volume : Measure ℝ)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ waveletAtomLp ψ p.1 p.2) {p : ℝ × ℝ | p.1 ≠ 0} := by
  have hsch : ∀ φ : 𝓢(ℝ, ℂ),
      ContinuousOn (fun p : ℝ × ℝ ↦ waveletAtomLp (φ.toLp 2 volume) p.1 p.2)
        {p : ℝ × ℝ | p.1 ≠ 0} := by
    intro φ ⟨a₀, b₀⟩ (ha₀ : a₀ ≠ 0)
    refine ContinuousAt.continuousWithinAt ?_
    obtain ⟨K, _, hatom_bd⟩ := norm_cwtAtom_schwartz_le φ ha₀ b₀
    have ha₀_pos : 0 < |a₀| := abs_pos.mpr ha₀
    let U : Set (ℝ × ℝ) := Metric.ball a₀ (min (|a₀| / 2) 1) ×ˢ Metric.ball b₀ 1
    have hU_nhds : U ∈ nhds (a₀, b₀) :=
      prod_mem_nhds (Metric.ball_mem_nhds a₀ (lt_min (half_pos ha₀_pos) zero_lt_one))
        (Metric.ball_mem_nhds b₀ zero_lt_one)
    have hnorm_tendsto : Tendsto (fun p : ℝ × ℝ ↦
        ‖waveletAtomLp (φ.toLp 2 volume) p.1 p.2 -
          waveletAtomLp (φ.toLp 2 volume) a₀ b₀‖ ^ 2) (nhds (a₀, b₀)) (nhds 0) := by
      have hev : ∀ᶠ p : ℝ × ℝ in nhds (a₀, b₀),
          ‖waveletAtomLp (φ.toLp 2 volume) p.1 p.2 -
            waveletAtomLp (φ.toLp 2 volume) a₀ b₀‖ ^ 2 =
          ∫ t : ℝ, ‖cwtAtom (φ : ℝ → ℂ) p.1 p.2 t -
            cwtAtom (φ : ℝ → ℂ) a₀ b₀ t‖ ^ 2 := by
        filter_upwards [hU_nhds] with p hp
        have hp1 := Metric.mem_ball.mp hp.1
        rw [Real.dist_eq] at hp1
        have hpa : |p.1 - a₀| < |a₀| / 2 := lt_of_lt_of_le hp1 (min_le_left _ _)
        have hp_lo : |a₀| / 2 ≤ |p.1| := by
          have htri := abs_sub_le a₀ p.1 0; simp only [sub_zero, abs_sub_comm a₀ p.1] at htri
          linarith
        have hp_ne : p.1 ≠ 0 := by intro h0; rw [h0, abs_zero] at hp_lo; linarith
        have hre : ‖waveletAtomLp (φ.toLp 2 volume) p.1 p.2 -
              waveletAtomLp (φ.toLp 2 volume) a₀ b₀‖ ^ 2 =
            RCLike.re ⟪waveletAtomLp (φ.toLp 2 volume) p.1 p.2 -
              waveletAtomLp (φ.toLp 2 volume) a₀ b₀,
              waveletAtomLp (φ.toLp 2 volume) p.1 p.2 -
                waveletAtomLp (φ.toLp 2 volume) a₀ b₀⟫_ℂ :=
          (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
        rw [hre, L2.inner_def, ← integral_re (L2.integrable_inner _ _)]
        have hφ2 : MemLp (φ : ℝ → ℂ) 2 volume := φ.memLp 2 volume
        have hto : φ.toLp 2 volume = hφ2.toLp (φ : ℝ → ℂ) :=
          Lp.ext ((φ.coeFn_toLp 2 volume).trans hφ2.coeFn_toLp.symm)
        rw [hto, waveletAtomLp_toLp hφ2 hp_ne p.2, waveletAtomLp_toLp hφ2 ha₀ b₀]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub
            ((hφ2.cwtAtom hp_ne p.2).toLp (cwtAtom (φ : ℝ → ℂ) p.1 p.2))
            ((hφ2.cwtAtom ha₀ b₀).toLp (cwtAtom (φ : ℝ → ℂ) a₀ b₀)),
          (hφ2.cwtAtom hp_ne p.2).coeFn_toLp,
          (hφ2.cwtAtom ha₀ b₀).coeFn_toLp] with t ht1 ht2 ht3
        rw [inner_self_eq_norm_sq (𝕜 := ℂ), ht1, Pi.sub_apply, ht2, ht3]
      rw [tendsto_congr' hev]
      have hdom_int : Integrable (fun t : ℝ ↦ (2 * K) ^ 2 * (1 + ((t - b₀) / a₀) ^ 2)⁻¹)
          volume := by
        have h1 := (integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero ha₀)).comp_sub_right b₀
        exact (h1.const_mul ((2 * K) ^ 2)).congr (.of_forall fun t ↦ by
          simp [div_eq_mul_inv, mul_comm])
      rw [← integral_zero ℝ ℝ]
      refine tendsto_integral_filter_of_dominated_convergence
        (fun t ↦ (2 * K) ^ 2 * (1 + ((t - b₀) / a₀) ^ 2)⁻¹)
        (.of_forall fun p ↦ ?_) ?_ hdom_int (.of_forall fun t ↦ ?_)
      · have hm : Measurable (fun t : ℝ ↦ ‖cwtAtom (φ : ℝ → ℂ) p.1 p.2 t -
            cwtAtom (φ : ℝ → ℂ) a₀ b₀ t‖ ^ 2) := by
          simp only [cwtAtom_apply]; fun_prop
        exact hm.aestronglyMeasurable
      · filter_upwards [hU_nhds] with p hp
        refine .of_forall fun t ↦ ?_
        have hp1 := Metric.mem_ball.mp hp.1
        have hp2 := Metric.mem_ball.mp hp.2
        rw [Real.dist_eq] at hp1 hp2
        have hpa : |p.1 - a₀| < |a₀| / 2 := lt_of_lt_of_le hp1 (min_le_left _ _)
        have habs_lo : |a₀| / 2 ≤ |p.1| := by
          have htri := abs_sub_le a₀ p.1 0; simp only [sub_zero, abs_sub_comm a₀ p.1] at htri
          linarith
        have habs_hi : |p.1| ≤ 2 * |a₀| := by
          have htri := abs_sub_le p.1 a₀ 0; simp only [sub_zero] at htri; linarith
        have hsub_le : ‖cwtAtom (φ : ℝ → ℂ) p.1 p.2 t -
              cwtAtom (φ : ℝ → ℂ) a₀ b₀ t‖ ≤ (2 * K) / (1 + ((t - b₀) / a₀) ^ 2) :=
          (norm_sub_le _ _).trans <|
            (add_le_add (hatom_bd p.1 p.2 t habs_lo habs_hi hp2.le)
              (hatom_bd a₀ b₀ t (by linarith) (by linarith) (by simp))).trans_eq (by ring)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        refine (pow_le_pow_left₀ (norm_nonneg _) hsub_le 2).trans ?_
        rw [div_pow, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left
          (inv_anti₀ (by positivity) (by nlinarith [sq_nonneg ((t - b₀) / a₀)])) (by positivity)
      · have h1 : ContinuousAt (fun p : ℝ × ℝ ↦ (Real.sqrt |p.1|)⁻¹) (a₀, b₀) :=
          ((Real.continuous_sqrt.comp continuous_abs).continuousAt.comp
            continuous_fst.continuousAt).inv₀ (Real.sqrt_pos.mpr ha₀_pos).ne'
        have h2 : ContinuousAt (fun p : ℝ × ℝ ↦ φ ((t - p.2) / p.1)) (a₀, b₀) :=
          φ.continuous.continuousAt.comp
            ((continuousAt_const.sub continuous_snd.continuousAt).div
              continuous_fst.continuousAt ha₀)
        have h3 : ContinuousAt (fun p : ℝ × ℝ ↦ cwtAtom (φ : ℝ → ℂ) p.1 p.2 t) (a₀, b₀) :=
          (Complex.continuous_ofReal.continuousAt.comp h1).mul h2
        have h4 : ContinuousAt (fun p : ℝ × ℝ ↦
            ‖cwtAtom (φ : ℝ → ℂ) p.1 p.2 t - cwtAtom (φ : ℝ → ℂ) a₀ b₀ t‖ ^ 2)
            (a₀, b₀) := ((h3.sub continuousAt_const).norm.pow 2)
        have h0 : ‖cwtAtom (φ : ℝ → ℂ) a₀ b₀ t - cwtAtom (φ : ℝ → ℂ) a₀ b₀ t‖ ^ 2 = 0 := by
          simp
        exact h0 ▸ h4.tendsto
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have hsqrt : Tendsto (fun p : ℝ × ℝ ↦
        Real.sqrt (‖waveletAtomLp (φ.toLp 2 volume) p.1 p.2 -
          waveletAtomLp (φ.toLp 2 volume) a₀ b₀‖ ^ 2)) (nhds (a₀, b₀)) (nhds (Real.sqrt 0)) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp hnorm_tendsto
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsqrt
  intro p₀ hp₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨y, hy_mem, hy_dist⟩ := Metric.mem_closure_iff.mp
    ((SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (p := 2) ENNReal.ofNat_ne_top) ψ)
    (ε / 3) (by positivity)
  obtain ⟨φ, rfl⟩ := hy_mem
  rw [SchwartzMap.toLpCLM_apply] at hy_dist
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp (hsch φ p₀ hp₀) (ε / 3) (by positivity)
  refine ⟨δ, hδ_pos, fun p hp hdist ↦ ?_⟩
  have h1 : dist (waveletAtomLp ψ p.1 p.2) (waveletAtomLp (φ.toLp 2 volume) p.1 p.2) < ε / 3 := by
    rw [dist_eq_norm, ← waveletAtomLp_sub, norm_waveletAtomLp _ hp p.2, ← dist_eq_norm]
    exact hy_dist
  have h3 : dist (waveletAtomLp (φ.toLp 2 volume) p₀.1 p₀.2)
      (waveletAtomLp ψ p₀.1 p₀.2) < ε / 3 := by
    rw [dist_eq_norm, ← waveletAtomLp_sub, norm_waveletAtomLp _ hp₀ p₀.2, ← dist_eq_norm, dist_comm]
    exact hy_dist
  have h2 : dist (waveletAtomLp (φ.toLp 2 volume) p.1 p.2)
      (waveletAtomLp (φ.toLp 2 volume) p₀.1 p₀.2) < ε / 3 := hδ hp hdist
  calc dist (waveletAtomLp ψ p.1 p.2) (waveletAtomLp ψ p₀.1 p₀.2)
      ≤ dist (waveletAtomLp ψ p.1 p.2) (waveletAtomLp (φ.toLp 2 volume) p.1 p.2) +
          dist (waveletAtomLp (φ.toLp 2 volume) p.1 p.2) (waveletAtomLp ψ p₀.1 p₀.2) :=
        dist_triangle _ _ _
    _ ≤ dist (waveletAtomLp ψ p.1 p.2) (waveletAtomLp (φ.toLp 2 volume) p.1 p.2) +
          (dist (waveletAtomLp (φ.toLp 2 volume) p.1 p.2)
            (waveletAtomLp (φ.toLp 2 volume) p₀.1 p₀.2) +
            dist (waveletAtomLp (φ.toLp 2 volume) p₀.1 p₀.2)
              (waveletAtomLp ψ p₀.1 p₀.2)) :=
        add_le_add_right (dist_triangle (waveletAtomLp (φ.toLp 2 volume) p.1 p.2)
          (waveletAtomLp (φ.toLp 2 volume) p₀.1 p₀.2) (waveletAtomLp ψ p₀.1 p₀.2)) _
    _ < ε / 3 + (ε / 3 + ε / 3) := add_lt_add h1 (add_lt_add h2 h3)
    _ = ε := by ring

end AtomContinuity

/-! ### 3. Truncated Box Reconstruction Operator and Schwartz Pairing -/

section BoxOperator

/-- Scale-, translation-, and frequency-truncated continuous wavelet reconstruction in `L²(ℝ)`:
integrates the frequency-truncated wavelet coefficients over `{A₁ ≤ |a| ≤ A₂, |b| ≤ B}` against
`a⁻² da db` and normalizes by `(2π C_ψ)⁻¹`. -/
@[expose] def cwtTruncatedReconstruct (ψ f : ℝ → ℂ) (A₁ A₂ B Ω₁ Ω₂ : ℝ) :
    Lp ℂ 2 (volume : Measure ℝ) :=
  ∫ p : ℝ × ℝ in {p : ℝ × ℝ | A₁ ≤ |p.1| ∧ |p.1| ≤ A₂ ∧ |p.2| ≤ B},
    ((((2 * Real.pi * waveletAdmissibilityConst ψ)⁻¹ : ℝ) : ℂ) *
      ∫ ω in Set.Icc Ω₁ Ω₂,
        bochnerFourier f ω * (Real.sqrt |p.1| : ℂ) *
          Complex.exp (((p.2 * ω : ℝ) : ℂ) * Complex.I) *
          starRingEnd ℂ (bochnerFourier ψ (p.1 * ω))) •
    ((p.1 ^ 2)⁻¹ • waveletAtomLp
      (by classical exact if hψ : MemLp ψ 2 volume then hψ.toLp ψ else 0) p.1 p.2)

/-- Definitional unfolding of `MeasureTheory.cwtTruncatedReconstruct`. -/
theorem cwtTruncatedReconstruct_def (ψ f : ℝ → ℂ) (A₁ A₂ B Ω₁ Ω₂ : ℝ) :
    cwtTruncatedReconstruct ψ f A₁ A₂ B Ω₁ Ω₂ =
      ∫ p : ℝ × ℝ in {p : ℝ × ℝ | A₁ ≤ |p.1| ∧ |p.1| ≤ A₂ ∧ |p.2| ≤ B},
        ((((2 * Real.pi * waveletAdmissibilityConst ψ)⁻¹ : ℝ) : ℂ) *
          ∫ ω in Set.Icc Ω₁ Ω₂,
            bochnerFourier f ω * (Real.sqrt |p.1| : ℂ) *
              Complex.exp (((p.2 * ω : ℝ) : ℂ) * Complex.I) *
              starRingEnd ℂ (bochnerFourier ψ (p.1 * ω))) •
        ((p.1 ^ 2)⁻¹ • waveletAtomLp
          (by classical exact if hψ : MemLp ψ 2 volume then hψ.toLp ψ else 0) p.1 p.2) := rfl

/-- Evaluation formula for `MeasureTheory.cwtTruncatedReconstruct`. -/
@[simp, grind =]
theorem cwtTruncatedReconstruct_apply (ψ f : ℝ → ℂ) (A₁ A₂ B Ω₁ Ω₂ : ℝ) :
    cwtTruncatedReconstruct ψ f A₁ A₂ B Ω₁ Ω₂ =
      ∫ p : ℝ × ℝ in {p : ℝ × ℝ | A₁ ≤ |p.1| ∧ |p.1| ≤ A₂ ∧ |p.2| ≤ B},
        ((((2 * Real.pi * waveletAdmissibilityConst ψ)⁻¹ : ℝ) : ℂ) *
          ∫ ω in Set.Icc Ω₁ Ω₂,
            bochnerFourier f ω * (Real.sqrt |p.1| : ℂ) *
              Complex.exp (((p.2 * ω : ℝ) : ℂ) * Complex.I) *
              starRingEnd ℂ (bochnerFourier ψ (p.1 * ω))) •
        ((p.1 ^ 2)⁻¹ • waveletAtomLp
          (by classical exact if hψ : MemLp ψ 2 volume then hψ.toLp ψ else 0) p.1 p.2) := rfl

/-- Symmetric scale annulus `{a : ℝ | A₁ ≤ |a| ∧ |a| ≤ A₂}`. -/
@[expose] def cwtScaleShell (A₁ A₂ : ℝ) : Set ℝ := {a : ℝ | A₁ ≤ |a| ∧ |a| ≤ A₂}

/-- Definitional unfolding of `MeasureTheory.cwtScaleShell`. -/
theorem cwtScaleShell_def (A₁ A₂ : ℝ) :
    cwtScaleShell A₁ A₂ = {a : ℝ | A₁ ≤ |a| ∧ |a| ≤ A₂} := rfl

/-- Every symmetric scale shell `cwtScaleShell A₁ A₂` is compact. -/
theorem isCompact_cwtScaleShell (A₁ A₂ : ℝ) : IsCompact (cwtScaleShell A₁ A₂) := by
  have heq : cwtScaleShell A₁ A₂ = {a : ℝ | A₁ ≤ |a|} ∩ Set.Icc (-A₂) A₂ := by
    ext a; simp [cwtScaleShell, abs_le]
  rw [heq]; exact isCompact_Icc.inter_left (isClosed_le continuous_const continuous_abs)

/-- Frequency-truncated spectral kernel `Eω.indicator (u ↦ (2π)^{1/2} f̂(u) conj(ψ̂(a u)))`. -/
@[expose] def cwtTruncSpecKernel (ψ f : ℝ → ℂ) (Eω : Set ℝ) (a ω : ℝ) : ℂ :=
  Eω.indicator (fun u : ℝ ↦ (((2 * Real.pi) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
    bochnerFourier f u * starRingEnd ℂ (bochnerFourier ψ (a * u))) ω

/-- Definitional unfolding of `MeasureTheory.cwtTruncSpecKernel`. -/
theorem cwtTruncSpecKernel_def (ψ f : ℝ → ℂ) (Eω : Set ℝ) (a ω : ℝ) :
    cwtTruncSpecKernel ψ f Eω a ω =
      Eω.indicator (fun u : ℝ ↦ (((2 * Real.pi) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
        bochnerFourier f u * starRingEnd ℂ (bochnerFourier ψ (a * u))) ω := rfl

/-- Integrability and `L²(ℝ)` membership of `cwtTruncSpecKernel ψ f Eω a` on finite-measure
frequency sets `Eω`. -/
theorem cwtTruncSpecKernel_integrable_and_memLp {f ψ : ℝ → ℂ}
    (hf : Integrable f volume) (hψ : Integrable ψ volume)
    {Eω : Set ℝ} (hEω_meas : MeasurableSet Eω) (hEω_fin : volume Eω < ⊤) (a : ℝ) :
    Integrable (cwtTruncSpecKernel ψ f Eω a) volume ∧
      MemLp (cwtTruncSpecKernel ψ f Eω a) 2 volume := by
  set M : ℝ := ((2 * Real.pi) ^ (1 / 2 : ℝ)) *
    (((2 * Real.pi) ^ (-(1 : ℝ) / 2)) * ∫ t : ℝ, ‖f t‖) *
    (((2 * Real.pi) ^ (-(1 : ℝ) / 2)) * ∫ t : ℝ, ‖ψ t‖)
  have hcont : Continuous (fun u : ℝ ↦ (((2 * Real.pi) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
      bochnerFourier f u * starRingEnd ℂ (bochnerFourier ψ (a * u))) :=
    (continuous_const.mul (continuous_bochnerFourier hf)).mul
      (Complex.continuous_conj.comp
        ((continuous_bochnerFourier hψ).comp (continuous_const.mul continuous_id)))
  have hmeas : AEStronglyMeasurable (cwtTruncSpecKernel ψ f Eω a) volume :=
    hcont.aestronglyMeasurable.indicator hEω_meas
  have hbd : ∀ ω : ℝ, ‖cwtTruncSpecKernel ψ f Eω a ω‖ ≤ Eω.indicator (fun _ : ℝ ↦ M) ω := by
    intro ω; dsimp only [cwtTruncSpecKernel]
    by_cases hω : ω ∈ Eω
    · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω]
      simp only [norm_mul, Complex.norm_real, RCLike.norm_conj,
        Real.norm_of_nonneg (by positivity : 0 ≤ (2 * Real.pi) ^ (1 / 2 : ℝ))]
      have hf_bd := norm_bochnerFourier_real_le f ω
      have hψ_bd := norm_bochnerFourier_real_le ψ (a * ω)
      calc (2 * Real.pi) ^ (1 / 2 : ℝ) * ‖bochnerFourier f ω‖ * ‖bochnerFourier ψ (a * ω)‖
          ≤ (2 * Real.pi) ^ (1 / 2 : ℝ) *
              (((2 * Real.pi) ^ (-(1 : ℝ) / 2)) * ∫ t : ℝ, ‖f t‖) *
              (((2 * Real.pi) ^ (-(1 : ℝ) / 2)) * ∫ t : ℝ, ‖ψ t‖) := by gcongr
        _ = M := rfl
    · simp [hω]
  have hint : Integrable (cwtTruncSpecKernel ψ f Eω a) volume :=
    ((integrableOn_const hEω_fin.ne).integrable_indicator hEω_meas).mono' hmeas (.of_forall hbd)
  have hmem : MemLp (cwtTruncSpecKernel ψ f Eω a) 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm hmeas]
    refine ((integrableOn_const (C := M ^ 2) hEω_fin.ne).integrable_indicator hEω_meas).mono'
      (hmeas.norm.pow 2) (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    by_cases hω : ω ∈ Eω
    · rw [Set.indicator_of_mem hω]
      have h1 := hbd ω; rw [Set.indicator_of_mem hω] at h1
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    · simp [cwtTruncSpecKernel, hω]
  exact ⟨hint, hmem⟩

/-- Inverse Bochner–Fourier transform of `cwtTruncSpecKernel ψ f Eω a`. -/
theorem bochnerFourierInv_cwtTruncSpecKernel_eq (ψ f : ℝ → ℂ)
    {Eω : Set ℝ} (hEω_meas : MeasurableSet Eω) (a b : ℝ) :
    bochnerFourierInv (cwtTruncSpecKernel ψ f Eω a) b =
      ∫ ω in Eω, bochnerFourier f ω * Complex.exp (((b * ω : ℝ) : ℂ) * Complex.I) *
        starRingEnd ℂ (bochnerFourier ψ (a * ω)) := by
  rw [bochnerFourierInv_def, Module.finrank_self ℝ]
  simp only [Nat.cast_one, RCLike.inner_apply, conj_trivial, smul_eq_mul, Complex.real_smul,
    cwtTruncSpecKernel]
  have hpi : (2 * Real.pi) ^ (-(1 : ℝ) / 2) * (2 * Real.pi) ^ (1 / 2 : ℝ) = 1 := by
    rw [← Real.rpow_add (by positivity)]; norm_num
  have hpt : (fun ω : ℝ ↦ Complex.exp (((b * ω : ℝ) : ℂ) * Complex.I) *
        Eω.indicator (fun u : ℝ ↦ (((2 * Real.pi) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
          bochnerFourier f u * starRingEnd ℂ (bochnerFourier ψ (a * u))) ω) =
      Eω.indicator (fun ω : ℝ ↦ (((2 * Real.pi) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
        (bochnerFourier f ω * Complex.exp (((b * ω : ℝ) : ℂ) * Complex.I) *
          starRingEnd ℂ (bochnerFourier ψ (a * ω)))) := by
    ext ω; by_cases hω : ω ∈ Eω
    · simp only [Set.indicator_of_mem hω]; ring
    · simp [hω]
  rw [hpt, integral_indicator hEω_meas, integral_const_mul, ← mul_assoc, ← Complex.ofReal_mul,
    hpi, Complex.ofReal_one, one_mul]

/-- General compact-box wavelet reconstruction operator over scale set `Ea`, translation set `Eb`,
and frequency set `Eω`. -/
@[expose] def cwtBoxReconstruct (ψ f : ℝ → ℂ) (Ea Eb Eω : Set ℝ) :
    Lp ℂ 2 (volume : Measure ℝ) :=
  ∫ p : ℝ × ℝ in Ea ×ˢ Eb,
    ((((2 * Real.pi * waveletAdmissibilityConst ψ)⁻¹ : ℝ) : ℂ) *
      ∫ ω in Eω,
        bochnerFourier f ω * (Real.sqrt |p.1| : ℂ) *
          Complex.exp (((p.2 * ω : ℝ) : ℂ) * Complex.I) *
          starRingEnd ℂ (bochnerFourier ψ (p.1 * ω))) •
    ((p.1 ^ 2)⁻¹ • waveletAtomLp
      (by classical exact if hψ : MemLp ψ 2 volume then hψ.toLp ψ else 0) p.1 p.2)

/-- Definitional unfolding of `MeasureTheory.cwtBoxReconstruct`. -/
theorem cwtBoxReconstruct_def (ψ f : ℝ → ℂ) (Ea Eb Eω : Set ℝ) :
    cwtBoxReconstruct ψ f Ea Eb Eω =
      ∫ p : ℝ × ℝ in Ea ×ˢ Eb,
        ((((2 * Real.pi * waveletAdmissibilityConst ψ)⁻¹ : ℝ) : ℂ) *
          ∫ ω in Eω,
            bochnerFourier f ω * (Real.sqrt |p.1| : ℂ) *
              Complex.exp (((p.2 * ω : ℝ) : ℂ) * Complex.I) *
              starRingEnd ℂ (bochnerFourier ψ (p.1 * ω))) •
        ((p.1 ^ 2)⁻¹ • waveletAtomLp
          (by classical exact if hψ : MemLp ψ 2 volume then hψ.toLp ψ else 0) p.1 p.2) := rfl

/-- Identification of `cwtTruncatedReconstruct` with `cwtBoxReconstruct` on rectangular shells. -/
theorem cwtTruncatedReconstruct_eq_cwtBoxReconstruct (ψ f : ℝ → ℂ) (A₁ A₂ B Ω₁ Ω₂ : ℝ) :
    cwtTruncatedReconstruct ψ f A₁ A₂ B Ω₁ Ω₂ =
      cwtBoxReconstruct ψ f (cwtScaleShell A₁ A₂) (Set.Icc (-B) B) (Set.Icc Ω₁ Ω₂) := by
  rw [cwtTruncatedReconstruct_def, cwtBoxReconstruct_def]
  have hset : {p : ℝ × ℝ | A₁ ≤ |p.1| ∧ |p.1| ≤ A₂ ∧ |p.2| ≤ B} =
      cwtScaleShell A₁ A₂ ×ˢ Set.Icc (-B) B := by
    ext p; simp [cwtScaleShell, abs_le, and_assoc]
  rw [hset]

/-- Continuity in `(a, b)` of the truncated spectral wavelet coefficient integral on compact
`Eω`. -/
theorem continuous_setIntegral_bochnerFourier_mul {f ψ : ℝ → ℂ}
    (hf : Integrable f volume) (hψ : Integrable ψ volume)
    {Eω : Set ℝ} (hEω_cpt : IsCompact Eω) :
    Continuous (fun p : ℝ × ℝ ↦
      ∫ ω in Eω, bochnerFourier f ω * (Real.sqrt |p.1| : ℂ) *
        Complex.exp (((p.2 * ω : ℝ) : ℂ) * Complex.I) *
        starRingEnd ℂ (bochnerFourier ψ (p.1 * ω))) := by
  have hFf_meas : Measurable (bochnerFourier f) := (continuous_bochnerFourier hf).measurable
  have hFψ_meas : Measurable (bochnerFourier ψ) := (continuous_bochnerFourier hψ).measurable
  have hFψ_cont := continuous_bochnerFourier hψ
  let M : ℝ := (((2 * Real.pi) ^ (-(1 : ℝ) / 2)) * ∫ t : ℝ, ‖f t‖) *
    (((2 * Real.pi) ^ (-(1 : ℝ) / 2)) * ∫ t : ℝ, ‖ψ t‖)
  rw [continuous_iff_continuousAt]; intro p₀
  let r₀ : ℝ := |p₀.1| + 1
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ Real.sqrt r₀ * M)
    (.of_forall fun p ↦ (by fun_prop : Measurable (fun ω : ℝ ↦
      bochnerFourier f ω * (Real.sqrt |p.1| : ℂ) *
        Complex.exp (((p.2 * ω : ℝ) : ℂ) * Complex.I) *
        starRingEnd ℂ (bochnerFourier ψ (p.1 * ω)))).aestronglyMeasurable)
    ?_ (integrableOn_const hEω_cpt.measure_lt_top.ne) (.of_forall fun ω ↦ ?_)
  · filter_upwards [Metric.ball_mem_nhds p₀ zero_lt_one] with p hp
    refine .of_forall fun ω ↦ ?_
    have hp1 : |p.1| ≤ r₀ := by
      have h1 : |p.1 - p₀.1| ≤ ‖p - p₀‖ := by
        simpa [Real.norm_eq_abs] using norm_fst_le (p - p₀)
      have h2 : ‖p - p₀‖ < 1 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hp
      have htri := abs_sub_le p.1 p₀.1 0; simp only [sub_zero] at htri; dsimp only [r₀]; linarith
    simp only [norm_mul, Complex.norm_real, RCLike.norm_conj,
      Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hsr : Real.sqrt |p.1| ≤ Real.sqrt r₀ := Real.sqrt_le_sqrt hp1
    have hf_bd := norm_bochnerFourier_real_le f ω
    have hψ_bd := norm_bochnerFourier_real_le ψ (p.1 * ω)
    calc ‖bochnerFourier f ω‖ * Real.sqrt |p.1| * ‖bochnerFourier ψ (p.1 * ω)‖
        ≤ (((2 * Real.pi) ^ (-(1 : ℝ) / 2)) * ∫ t : ℝ, ‖f t‖) *
            Real.sqrt r₀ *
            (((2 * Real.pi) ^ (-(1 : ℝ) / 2)) * ∫ t : ℝ, ‖ψ t‖) := by gcongr
      _ = Real.sqrt r₀ * M := by dsimp [M]; ring
  · have hpt_cont : Continuous (fun p : ℝ × ℝ ↦
        bochnerFourier f ω * (Real.sqrt |p.1| : ℂ) *
          Complex.exp (((p.2 * ω : ℝ) : ℂ) * Complex.I) *
          starRingEnd ℂ (bochnerFourier ψ (p.1 * ω))) := by
      have h1 : Continuous (fun p : ℝ × ℝ ↦ bochnerFourier f ω * (Real.sqrt |p.1| : ℂ)) :=
        continuous_const.mul (Complex.continuous_ofReal.comp
          (Real.continuous_sqrt.comp (continuous_abs.comp continuous_fst)))
      have h2 : Continuous (fun p : ℝ × ℝ ↦ Complex.exp (((p.2 * ω : ℝ) : ℂ) * Complex.I)) :=
        Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp
            (continuous_snd.mul continuous_const)).mul continuous_const)
      have h3 : Continuous (fun p : ℝ × ℝ ↦ starRingEnd ℂ (bochnerFourier ψ (p.1 * ω))) :=
        Complex.continuous_conj.comp (hFψ_cont.comp (continuous_fst.mul continuous_const))
      exact (h1.mul h2).mul h3
    exact hpt_cont.continuousAt.tendsto

/-- Joint continuity on `{p | p.1 ≠ 0}` of
`(a, b) ↦ bochnerFourierInv (cwtTruncSpecKernel ψ f Eω a) b`. -/
theorem continuousOn_bochnerFourierInv_cwtTruncSpecKernel {f ψ : ℝ → ℂ}
    (hf : Integrable f volume) (hψ : Integrable ψ volume)
    {Eω : Set ℝ} (hEω_cpt : IsCompact Eω) :
    ContinuousOn (fun p : ℝ × ℝ ↦ bochnerFourierInv (cwtTruncSpecKernel ψ f Eω p.1) p.2)
      {p : ℝ × ℝ | p.1 ≠ 0} := by
  have heq : EqOn (fun p : ℝ × ℝ ↦ bochnerFourierInv (cwtTruncSpecKernel ψ f Eω p.1) p.2)
      (fun p : ℝ × ℝ ↦ ((Real.sqrt |p.1| : ℝ) : ℂ)⁻¹ *
        ∫ ω in Eω, bochnerFourier f ω * (Real.sqrt |p.1| : ℂ) *
          Complex.exp (((p.2 * ω : ℝ) : ℂ) * Complex.I) *
          starRingEnd ℂ (bochnerFourier ψ (p.1 * ω)))
      {p : ℝ × ℝ | p.1 ≠ 0} := by
    dsimp only [EqOn]; intro p hp
    rw [bochnerFourierInv_cwtTruncSpecKernel_eq ψ f hEω_cpt.measurableSet p.1 p.2]
    have hpull : (∫ ω in Eω, bochnerFourier f ω * (Real.sqrt |p.1| : ℂ) *
          Complex.exp (((p.2 * ω : ℝ) : ℂ) * Complex.I) *
          starRingEnd ℂ (bochnerFourier ψ (p.1 * ω))) =
        (Real.sqrt |p.1| : ℂ) *
          ∫ ω in Eω, bochnerFourier f ω * Complex.exp (((p.2 * ω : ℝ) : ℂ) * Complex.I) *
            starRingEnd ℂ (bochnerFourier ψ (p.1 * ω)) := by
      rw [← integral_const_mul]; exact setIntegral_congr_fun hEω_cpt.measurableSet fun ω _ ↦ by ring
    have hne : ((Real.sqrt |p.1| : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (abs_pos.mpr hp)).ne'
    rw [hpull, inv_mul_cancel_left₀ hne]
  have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ ((Real.sqrt |p.1| : ℝ) : ℂ)⁻¹) {p : ℝ × ℝ | p.1 ≠ 0} :=
    ((Complex.continuous_ofReal.comp
      (Real.continuous_sqrt.comp (continuous_abs.comp continuous_fst))).continuousOn).inv₀
      fun p hp ↦ Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (abs_pos.mpr hp)).ne'
  exact (h1.mul (continuous_setIntegral_bochnerFourier_mul hf hψ hEω_cpt).continuousOn).congr heq

/-- Bochner integrability of the `cwtBoxReconstruct` integrand on compact `(Ea ×ˢ Eb)` away from
`a = 0`. -/
theorem integrableOn_cwtBoxIntegrand {f ψ : ℝ → ℂ}
    (hf : Integrable f volume) (hψ : Integrable ψ volume)
    {Ea Eb Eω : Set ℝ} (hEa_cpt : IsCompact Ea) (hEa_ne : ∀ a ∈ Ea, a ≠ 0)
    (hEb_cpt : IsCompact Eb) (hEω_cpt : IsCompact Eω) :
    IntegrableOn (fun p : ℝ × ℝ ↦
      ((((2 * Real.pi * waveletAdmissibilityConst ψ)⁻¹ : ℝ) : ℂ) *
        ∫ ω in Eω,
          bochnerFourier f ω * (Real.sqrt |p.1| : ℂ) *
            Complex.exp (((p.2 * ω : ℝ) : ℂ) * Complex.I) *
            starRingEnd ℂ (bochnerFourier ψ (p.1 * ω))) •
      ((p.1 ^ 2)⁻¹ • waveletAtomLp
        (by classical exact if hψ : MemLp ψ 2 volume then hψ.toLp ψ else 0) p.1 p.2))
      (Ea ×ˢ Eb) (volume.prod volume) := by
  have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ (p.1 ^ 2)⁻¹) (Ea ×ˢ Eb) :=
    ((continuous_fst.pow 2).continuousOn).inv₀ fun p hp ↦ pow_ne_zero 2 (hEa_ne p.1 hp.1)
  have h2 : ContinuousOn (fun p : ℝ × ℝ ↦
      waveletAtomLp (by classical exact if hψ : MemLp ψ 2 volume then hψ.toLp ψ else 0) p.1 p.2)
      (Ea ×ˢ Eb) :=
    (continuousOn_waveletAtomLp _).mono fun p hp ↦ hEa_ne p.1 hp.1
  have h0 : Continuous (fun p : ℝ × ℝ ↦
      ((((2 * Real.pi * waveletAdmissibilityConst ψ)⁻¹ : ℝ) : ℂ) *
        ∫ ω in Eω,
          bochnerFourier f ω * (Real.sqrt |p.1| : ℂ) *
            Complex.exp (((p.2 * ω : ℝ) : ℂ) * Complex.I) *
            starRingEnd ℂ (bochnerFourier ψ (p.1 * ω)))) :=
    continuous_const.mul (continuous_setIntegral_bochnerFourier_mul hf hψ hEω_cpt)
  exact (h0.continuousOn.smul (h1.smul h2)).integrableOn_compact (hEa_cpt.prod hEb_cpt)

/-- Exact Schwartz inner-product pairing formula for `cwtBoxReconstruct`. -/
theorem inner_cwtBoxReconstruct_schwartz {f ψ : ℝ → ℂ}
    (hf : Integrable f volume) (hψ : Integrable ψ volume) (hadm : IsAdmissibleWavelet ψ)
    {Ea Eb Eω : Set ℝ} (hEa_cpt : IsCompact Ea) (hEa_ne : ∀ a ∈ Ea, a ≠ 0)
    (hEb_cpt : IsCompact Eb) (hEω_cpt : IsCompact Eω) (φ : 𝓢(ℝ, ℂ)) :
    ⟪cwtBoxReconstruct ψ f Ea Eb Eω, φ.toLp 2 volume⟫_ℂ =
      (((2 * Real.pi * waveletAdmissibilityConst ψ)⁻¹ : ℝ) : ℂ) *
        ∫ a in Ea, ((Real.sqrt |a| * (a ^ 2)⁻¹ : ℝ) : ℂ) *
          ∫ b in Eb,
            starRingEnd ℂ (bochnerFourierInv (cwtTruncSpecKernel ψ f Eω a) b) * cwt ψ φ a b := by
  have hint_box := integrableOn_cwtBoxIntegrand hf hψ hEa_cpt hEa_ne hEb_cpt hEω_cpt
  let ψLp : Lp ℂ 2 (volume : Measure ℝ) := by
    classical exact if h : MemLp ψ 2 volume then h.toLp ψ else 0
  have hψLp : ψLp = hadm.memLp_two.toLp ψ := by classical simp [ψLp, hadm.memLp_two]
  let g : Lp ℂ 2 (volume : Measure ℝ) := φ.toLp 2 volume
  let F_prod : ℝ × ℝ → ℂ := fun p ↦
    ((((2 * Real.pi * waveletAdmissibilityConst ψ)⁻¹ : ℝ) : ℂ) *
      ((Real.sqrt |p.1| * (p.1 ^ 2)⁻¹ : ℝ) : ℂ)) *
    (starRingEnd ℂ (bochnerFourierInv (cwtTruncSpecKernel ψ f Eω p.1) p.2) * cwt ψ φ p.1 p.2)
  have hF_eq : ∀ p : ℝ × ℝ,
      ⟪((((2 * Real.pi * waveletAdmissibilityConst ψ)⁻¹ : ℝ) : ℂ) *
          ∫ ω in Eω,
            bochnerFourier f ω * (Real.sqrt |p.1| : ℂ) *
              Complex.exp (((p.2 * ω : ℝ) : ℂ) * Complex.I) *
              starRingEnd ℂ (bochnerFourier ψ (p.1 * ω))) •
        ((p.1 ^ 2)⁻¹ • waveletAtomLp ψLp p.1 p.2), g⟫_ℂ = F_prod p := by
    intro p
    have hsmul : (p.1 ^ 2)⁻¹ • waveletAtomLp (hadm.memLp_two.toLp ψ) p.1 p.2 =
        (((p.1 ^ 2)⁻¹ : ℝ) : ℂ) • waveletAtomLp (hadm.memLp_two.toLp ψ) p.1 p.2 := by
      rw [← smul_one_smul ℂ (p.1 ^ 2)⁻¹, Complex.real_smul, mul_one]
    rw [inner_smul_left, hψLp, hsmul, inner_smul_left]
    have hcwt : ⟪waveletAtomLp (hadm.memLp_two.toLp ψ) p.1 p.2, g⟫_ℂ = cwt ψ φ p.1 p.2 := by
      have hφ2 : MemLp (φ : ℝ → ℂ) 2 volume := φ.memLp 2 volume
      have hto : g = hφ2.toLp (φ : ℝ → ℂ) :=
        Lp.ext ((φ.coeFn_toLp 2 volume).trans hφ2.coeFn_toLp.symm)
      simpa only [hto, cwtLp_apply] using cwtLp_toLp_eq_cwt hadm.memLp_two hφ2 p.1 p.2
    rw [hcwt]
    dsimp only [F_prod]
    rw [bochnerFourierInv_cwtTruncSpecKernel_eq ψ f hEω_cpt.measurableSet p.1 p.2]
    have hpull : (∫ ω in Eω, bochnerFourier f ω * (Real.sqrt |p.1| : ℂ) *
          Complex.exp (((p.2 * ω : ℝ) : ℂ) * Complex.I) *
          starRingEnd ℂ (bochnerFourier ψ (p.1 * ω))) =
        (Real.sqrt |p.1| : ℂ) *
          ∫ ω in Eω, bochnerFourier f ω * Complex.exp (((p.2 * ω : ℝ) : ℂ) * Complex.I) *
            starRingEnd ℂ (bochnerFourier ψ (p.1 * ω)) := by
      rw [← integral_const_mul]; exact setIntegral_congr_fun hEω_cpt.measurableSet fun ω _ ↦ by ring
    rw [hpull]
    simp only [Complex.ofReal_mul, map_mul, Complex.conj_ofReal]
    ring
  have hstar := congrArg (starRingEnd ℂ) ((innerSL ℂ g).integral_comp_comm hint_box)
  simp only [innerSL_apply_apply] at hstar
  rw [inner_conj_symm] at hstar
  have hint_prod : IntegrableOn F_prod (Ea ×ˢ Eb) (volume.prod volume) := by
    have h1 := ((innerSL ℂ g).integrable_comp hint_box).norm
    have hmeas1 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦
        ⟪((((2 * Real.pi * waveletAdmissibilityConst ψ)⁻¹ : ℝ) : ℂ) *
            ∫ ω in Eω, bochnerFourier f ω * (Real.sqrt |p.1| : ℂ) *
              Complex.exp (((p.2 * ω : ℝ) : ℂ) * Complex.I) *
              starRingEnd ℂ (bochnerFourier ψ (p.1 * ω))) •
          ((p.1 ^ 2)⁻¹ • waveletAtomLp ψLp p.1 p.2), g⟫_ℂ)
        ((volume.prod volume).restrict (Ea ×ˢ Eb)) :=
      (Complex.continuous_conj.comp_aestronglyMeasurable
        ((innerSL ℂ g).integrable_comp hint_box).aestronglyMeasurable).congr
        (.of_forall fun p ↦ by simp only [innerSL_apply_apply]; exact inner_conj_symm _ _)
    refine h1.mono' (hmeas1.congr (.of_forall hF_eq)) (.of_forall fun p ↦ ?_)
    rw [← hF_eq p, norm_inner_symm]; rfl
  change ⟪cwtBoxReconstruct ψ f Ea Eb Eω, g⟫_ℂ = _
  rw [cwtBoxReconstruct, Measure.volume_eq_prod, ← hstar, ← integral_conj]
  have hconj_eq : ∫ x in Ea ×ˢ Eb, starRingEnd ℂ
      ⟪g, ((((2 * Real.pi * waveletAdmissibilityConst ψ)⁻¹ : ℝ) : ℂ) *
          ∫ ω in Eω, bochnerFourier f ω * (Real.sqrt |x.1| : ℂ) *
            Complex.exp (((x.2 * ω : ℝ) : ℂ) * Complex.I) *
            starRingEnd ℂ (bochnerFourier ψ (x.1 * ω))) •
        ((x.1 ^ 2)⁻¹ • waveletAtomLp ψLp x.1 x.2)⟫_ℂ ∂(volume.prod volume) =
      ∫ p in Ea ×ˢ Eb, F_prod p ∂(volume.prod volume) :=
    setIntegral_congr_fun (hEa_cpt.measurableSet.prod hEb_cpt.measurableSet) fun p _ ↦ by
      rw [inner_conj_symm, hF_eq p]
  rw [hconj_eq, setIntegral_prod _ hint_prod, ← integral_const_mul]
  refine setIntegral_congr_fun hEa_cpt.measurableSet fun a _ ↦ ?_
  dsimp only [F_prod]; rw [integral_const_mul]; ring

end BoxOperator

end MeasureTheory
