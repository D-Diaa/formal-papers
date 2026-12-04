module

public import PaperLib.Analysis.PDE.DampedEvolution.DampedWavePropagator

import PaperLib.Analysis.Fourier.HausdorffYoungLp
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Global Bounds and `L^m ∩ L²` Decay Estimates for Structurally Damped Waves

Building on the linear propagators `dampedWaveProp` and `dampedWavePropDt` constructed in
`PaperLib.Analysis.PDE.DampedEvolution.DampedWavePropagator`, this module establishes
global-in-time `L²` and energy bounds together with `L^m ∩ L²` (`1 ≤ m < 2`) polynomial
time-decay estimates for the structurally damped `σ`-evolution Cauchy problem
`u_{tt} + (-Δ)^σ u + (-Δ)^{σ/2} u_t = 0`, `u(0) = 0`, `u_t(0) = g`, via the Hausdorff--Young
operator `MeasureTheory.fourierTransformLp`.

## Main declarations

* `PaperLib.RealFracSobolev.norm_dampedWaveProp_toLp_le`,
  `PaperLib.RealFracSobolev.norm_dampedWaveProp_energy_le`:
  global-in-time `L² → L²` growth and energy bounds.
* `PaperLib.RealFracSobolev.exists_dampedWaveProp_energy_decay`,
  `PaperLib.RealFracSobolev.exists_dampedWaveProp_toLp_decay`:
  `(L^m ∩ L²) → L²` (`1 ≤ m < 2`) polynomial time-decay estimates.
* `PaperLib.RealFracSobolev.exists_dampedWaveProp_bump_witness_real`:
  non-vacuous smooth compactly supported witness on `ℝ` (`σ = 1`, `m = 1` and `m = 3 / 2`).
-/

public section

noncomputable section

namespace PaperLib.RealFracSobolev

open Filter _root_.MeasureTheory Metric Set TauCeti
open scoped ENNReal FourierTransform InnerProductSpace NNReal Real SchwartzMap Topology

section LinearEstimates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem norm_ofReal_compLp_two (f : Lp ℝ 2 (volume : Measure E)) :
    ‖Complex.ofRealCLM.compLp f‖ = ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def]; congr 1
  refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
  filter_upwards [Complex.ofRealCLM.coeFn_compLp f] with x hx; simp [hx]

private theorem lp_complex_norm_sq_eq_integral (g : Lp ℂ 2 (volume : Measure E)) :
    ‖g‖ ^ 2 = ∫ x : E, ‖g x‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, RCLike.re_to_complex]
  change Complex.reCLM (∫ x : E, ⟪g x, g x⟫_ℂ) = _
  rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner g g)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp [Complex.reCLM_apply, ← Complex.ofReal_pow]

private theorem integrable_fourier_norm_sq (g : Lp ℝ 2 (volume : Measure E)) :
    Integrable (fun ξ : E ↦
      ‖(𝓕 (Complex.ofRealCLM.compLp g) : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2) volume := by
  simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
    (Lp.memLp (𝓕 (Complex.ofRealCLM.compLp g) : Lp ℂ 2 volume)).integrable_norm_rpow
      two_ne_zero ENNReal.ofNat_ne_top

private theorem norm_fourier_mul_le {w : Lp ℂ 2 (volume : Measure E)} {m : E → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hm_bdd : ∀ ξ, |m ξ| ≤ M) (g : Lp ℝ 2 (volume : Measure E))
    (hw : (w : E → ℂ) =ᵐ[volume] fun ξ ↦
      (m ξ : ℝ) • (𝓕 (Complex.ofRealCLM.compLp g) : Lp ℂ 2 (volume : Measure E)) ξ) :
    ‖w‖ ≤ M * ‖g‖ := by
  have hint_w : Integrable (fun ξ : E ↦ ‖w ξ‖ ^ 2) volume := by
    simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
      (Lp.memLp w).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  have hsq : ‖w‖ ^ 2 ≤ (M * ‖g‖) ^ 2 := by
    rw [lp_complex_norm_sq_eq_integral w, ← norm_ofReal_compLp_two g,
      ← Lp.norm_fourier_eq (f := Complex.ofRealCLM.compLp g), mul_pow,
      lp_complex_norm_sq_eq_integral
        (𝓕 (Complex.ofRealCLM.compLp g) : Lp ℂ 2 (volume : Measure E)),
      ← integral_const_mul]
    refine integral_mono_ae hint_w ((integrable_fourier_norm_sq g).const_mul (M ^ 2)) ?_
    filter_upwards [hw] with ξ hξ
    rw [hξ, norm_smul, Real.norm_eq_abs, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hm_bdd ξ) 2) (sq_nonneg _)
  exact le_of_sq_le_sq hsq (by positivity)

/-- Global-in-time `L²` position bound: `‖(dampedWaveProp hσ ht g).toLp‖ ≤ (1 + t) * ‖g‖`. -/
theorem norm_dampedWaveProp_toLp_le {σ : ℝ} (hσ : 0 < σ) {t : ℝ} (ht : 0 ≤ t)
    (g : Lp ℝ 2 (volume : Measure E)) :
    ‖(dampedWaveProp hσ ht g).toLp‖ ≤ (1 + t) * ‖g‖ := by
  have h1 : ‖(dampedWaveProp hσ ht g).toLp‖ ≤ t * ‖g‖ := by
    rw [← norm_fourierLp]
    exact norm_fourier_mul_le ht (abs_dampedWavePosSymbol_le ht) g
      (fourierLp_dampedWaveProp hσ ht g)
  exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg g))

/-- Global-in-time energy bound:
`‖fracLaplacianHalf hσ.le (dampedWaveProp hσ ht g)‖ + ‖dampedWavePropDt hσ ht g‖ ≤`
`(4 / √3 + 1) * ‖g‖`. -/
theorem norm_dampedWaveProp_energy_le {σ : ℝ} (hσ : 0 < σ) {t : ℝ} (ht : 0 ≤ t)
    (g : Lp ℝ 2 (volume : Measure E)) :
    ‖fracLaplacianHalf hσ.le (dampedWaveProp hσ ht g)‖ + ‖dampedWavePropDt hσ ht g‖ ≤
      (4 / Real.sqrt 3 + 1) * ‖g‖ := by
  have hhalf : ‖fracLaplacianHalf hσ.le (dampedWaveProp hσ ht g)‖ ≤ (2 / Real.sqrt 3) * ‖g‖ := by
    rw [norm_fracLaplacianHalf_eq]
    have hw : ((dampedWaveProp hσ ht g).weightedFourier : E → ℂ) =ᵐ[volume] fun ξ ↦
        (((2 * Real.pi * ‖ξ‖) ^ σ * dampedWavePosSymbol E σ t ξ : ℝ)) •
          (𝓕 (Complex.ofRealCLM.compLp g) : Lp ℂ 2 (volume : Measure E)) ξ := by
      filter_upwards [weightedFourier_ae hσ.le (dampedWaveProp hσ ht g),
        fourierLp_dampedWaveProp hσ ht g] with ξ h1 h2; rw [h1, h2, smul_smul]
    exact norm_fourier_mul_le (by positivity) (abs_rpow_mul_dampedWavePosSymbol_le ht) g hw
  have hvel : ‖dampedWavePropDt hσ ht g‖ ≤ (1 + (Real.sqrt 3)⁻¹) * ‖g‖ := by
    rw [← norm_ofReal_compLp_two, ← Lp.norm_fourier_eq]
    exact norm_fourier_mul_le (by positivity) (abs_dampedWaveVelSymbol_le ht) g
      (fourier_dampedWavePropDt hσ ht g)
  have hconst : 2 / Real.sqrt 3 + (1 + (Real.sqrt 3)⁻¹) ≤ 4 / Real.sqrt 3 + 1 := by
    rw [inv_eq_one_div]
    have h34 : 3 / Real.sqrt 3 ≤ 4 / Real.sqrt 3 := by gcongr; norm_num
    linarith [show 2 / Real.sqrt 3 + (1 + 1 / Real.sqrt 3) = 3 / Real.sqrt 3 + 1 by ring]
  calc ‖fracLaplacianHalf hσ.le (dampedWaveProp hσ ht g)‖ + ‖dampedWavePropDt hσ ht g‖
      ≤ (2 / Real.sqrt 3) * ‖g‖ + (1 + (Real.sqrt 3)⁻¹) * ‖g‖ := add_le_add hhalf hvel
    _ = (2 / Real.sqrt 3 + (1 + (Real.sqrt 3)⁻¹)) * ‖g‖ := by ring
    _ ≤ (4 / Real.sqrt 3 + 1) * ‖g‖ := mul_le_mul_of_nonneg_right hconst (norm_nonneg g)

private lemma integrable_exp_rpow [Nontrivial E] {α σ : ℝ} (hα : 0 < α) (hσ : 0 < σ) :
    Integrable (fun η : E ↦ Real.exp (-α * ‖η‖ ^ σ)) volume := by
  have hcont : Continuous fun η : E ↦ Real.exp (-α * ‖η‖ ^ σ) := by
    have : Continuous fun η : E ↦ ‖η‖ ^ σ :=
      continuous_norm.rpow_const fun _ ↦ Or.inr hσ.le
    fun_prop
  have hon_ball : IntegrableOn (fun η : E ↦ Real.exp (-α * ‖η‖ ^ σ))
      (closedBall (0 : E) 1) volume :=
    hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)
  obtain ⟨k, hk⟩ := exists_nat_gt ((Module.finrank ℝ E : ℝ) / σ)
  have hk_exp : -(k : ℝ) * σ < -(Module.finrank ℝ E : ℝ) := by
    have h1 := (div_lt_iff₀ hσ).mp hk; linarith
  have hrpow_int : IntegrableOn (fun η : E ↦ ‖η‖ ^ (-(k : ℝ) * σ))
      (closedBall (0 : E) 1)ᶜ volume :=
    (TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (mu := volume) zero_lt_one).mpr hk_exp
  have hon_compl : IntegrableOn (fun η : E ↦ Real.exp (-α * ‖η‖ ^ σ))
      (closedBall (0 : E) 1)ᶜ volume := by
    refine (hrpow_int.const_mul ((k.factorial : ℝ) * α ^ (-(k : ℝ)))).mono'
      hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet.compl] with η hη
    have hη_gt : 1 < ‖η‖ := by simpa [mem_closedBall, dist_zero_right, not_le] using hη
    have hη_pos : 0 < ‖η‖ := zero_lt_one.trans hη_gt
    set u : ℝ := α * ‖η‖ ^ σ
    have hu_pos : 0 < u := mul_pos hα (Real.rpow_pos_of_pos hη_pos σ)
    have hsum : u ^ k / (k.factorial : ℝ) ≤ Real.exp u :=
      (Finset.single_le_sum (f := fun i ↦ u ^ i / (i.factorial : ℝ))
        (fun i _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self k))).trans
        (Real.sum_le_exp_of_nonneg hu_pos.le (k + 1))
    have hexp_le : Real.exp (-u) ≤ (k.factorial : ℝ) * u ^ (-(k : ℝ)) := by
      rw [Real.exp_neg, Real.rpow_neg hu_pos.le, Real.rpow_natCast, inv_eq_one_div,
        div_le_iff₀ (Real.exp_pos u)]
      have hfac : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
      have huk : 0 < u ^ k := pow_pos hu_pos k
      calc 1 = ((k.factorial : ℝ) * (u ^ k)⁻¹) * (u ^ k / (k.factorial : ℝ)) := by
            field_simp [hfac.ne', huk.ne']
        _ ≤ ((k.factorial : ℝ) * (u ^ k)⁻¹) * Real.exp u :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    dsimp only [u] at hexp_le
    rw [← neg_mul] at hexp_le
    refine hexp_le.trans_eq ?_
    rw [Real.mul_rpow hα.le (Real.rpow_nonneg hη_pos.le σ), ← Real.rpow_mul hη_pos.le,
      mul_comm σ]
    ring
  rw [← integrableOn_univ, ← union_compl_self (closedBall (0 : E) 1)]
  exact hon_ball.union hon_compl

private lemma integral_exp_rpow_scale {α σ t : ℝ} (_hα : 0 < α) (hσ : 0 < σ)
    (ht : 0 < t) :
    ∫ ξ : E, Real.exp (-α * t * ‖ξ‖ ^ σ) =
      t ^ (-((Module.finrank ℝ E : ℝ) / σ)) * ∫ η : E, Real.exp (-α * ‖η‖ ^ σ) := by
  set R : ℝ := t ^ (1 / σ)
  have hR : 0 < R := Real.rpow_pos_of_pos ht _
  have hRσ : R ^ σ = t := by
    rw [← Real.rpow_mul ht.le, one_div_mul_cancel hσ.ne', Real.rpow_one]
  have hcomp : (fun ξ : E ↦ Real.exp (-α * t * ‖ξ‖ ^ σ)) =
      fun ξ : E ↦ Real.exp (-α * ‖R • ξ‖ ^ σ) := by
    ext ξ
    rw [norm_smul, Real.norm_of_nonneg hR.le, Real.mul_rpow hR.le (norm_nonneg ξ), hRσ]
    ring_nf
  rw [hcomp, Measure.integral_comp_smul_of_nonneg (volume : Measure E)
    (fun η : E ↦ Real.exp (-α * ‖η‖ ^ σ)) R (hR := hR.le), smul_eq_mul]
  congr 1; rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le, ← Real.rpow_neg ht.le]
  congr 1; field_simp [hσ.ne']

private lemma exists_exp_rpow_mul_norm_le [Nontrivial E] {σ c m : ℝ} (hσ : 0 < σ)
    (hc : 0 < c) (hm1 : 1 ≤ m) (hm2 : m < 2) :
    ∃ K : ℝ, 0 < K ∧ ∀ {t : ℝ}, 0 < t →
      ∀ (gm : Lp ℝ (ENNReal.ofReal m) (volume : Measure E))
      (g2 : Lp ℝ 2 (volume : Measure E)),
      (gm : E → ℝ) =ᵐ[volume] (g2 : E → ℝ) →
      (∫ ξ : E, (Real.exp (-c * t * ‖ξ‖ ^ σ) *
        ‖(𝓕 (Complex.ofRealCLM.compLp g2) : Lp ℂ 2 (volume : Measure E)) ξ‖) ^ 2) ≤
        (K * t ^ (-((Module.finrank ℝ E : ℝ) / σ) * (1 / m - 1 / 2)) * ‖gm‖) ^ 2 := by
  set p : ℝ≥0∞ := ENNReal.ofReal m
  have hp1 : Fact (1 ≤ p) := ⟨by simpa [p] using ENNReal.ofReal_le_ofReal hm1⟩
  have hp2 : p ≤ 2 := (ENNReal.ofReal_le_ofReal hm2.le).trans (by norm_num)
  have hae_fourier : ∀ (gm : Lp ℝ p (volume : Measure E)) (g2 : Lp ℝ 2 (volume : Measure E)),
      (gm : E → ℝ) =ᵐ[volume] (g2 : E → ℝ) →
      (MeasureTheory.fourierTransformLp E p hp2 (Complex.ofRealCLM.compLp gm) : E → ℂ) =ᵐ[volume]
        (𝓕 (Complex.ofRealCLM.compLp g2) : Lp ℂ 2 (volume : Measure E)) := by
    intro gm g2 hae
    refine Lp.ae_eq_of_toTemperedDistribution_apply_eq _
      ((Lp.memLp _).locallyIntegrable one_le_two) fun φ ↦ ?_
    have h2 : ((𝓕 (Complex.ofRealCLM.compLp g2) : Lp ℂ 2 volume) : 𝓢'(E, ℂ)) φ =
        ∫ x : E, φ x • (𝓕 (Complex.ofRealCLM.compLp g2) : Lp ℂ 2 volume) x :=
      Lp.toTemperedDistribution_apply _ φ
    rw [MeasureTheory.fourierTransformLp_toTemperedDistribution_eq, ← h2,
      ← Lp.fourier_toTemperedDistribution_eq, TemperedDistribution.fourier_apply,
      TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply,
      Lp.toTemperedDistribution_apply]
    refine integral_congr_ae ?_
    filter_upwards [Complex.ofRealCLM.coeFn_compLp gm, Complex.ofRealCLM.coeFn_compLp g2, hae]
      with x h1 h2 h3; rw [h1, h2, h3]
  have hnorm_ofReal_p : ∀ gm : Lp ℝ p (volume : Measure E),
      ‖Complex.ofRealCLM.compLp gm‖ = ‖gm‖ := fun gm ↦ by
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
    filter_upwards [Complex.ofRealCLM.coeFn_compLp gm] with x hx; simp [hx]
  have hF_norm_le : ∀ gm : Lp ℝ p (volume : Measure E),
      ‖MeasureTheory.fourierTransformLp E p hp2 (Complex.ofRealCLM.compLp gm)‖ ≤ ‖gm‖ := fun gm ↦
    (ContinuousLinearMap.le_opNorm _ _).trans (by
      simpa [hnorm_ofReal_p] using
        mul_le_mul_of_nonneg_right (MeasureTheory.norm_fourierTransformLp_le (E := E) hp2)
          (norm_nonneg (Complex.ofRealCLM.compLp gm)))
  rcases hm1.eq_or_lt with rfl | hm_gt
  · have hint2 : Integrable (fun η : E ↦ Real.exp (-2 * c * ‖η‖ ^ σ)) volume := by
      simpa only [neg_mul] using integrable_exp_rpow (E := E) (by positivity : 0 < 2 * c) hσ
    have hI2_pos : 0 < ∫ η : E, Real.exp (-2 * c * ‖η‖ ^ σ) := by
      refine (integral_pos_iff_support_of_nonneg (fun η ↦ (Real.exp_pos _).le) hint2).mpr ?_
      have hsupp : Function.support (fun η : E ↦ Real.exp (-2 * c * ‖η‖ ^ σ)) = Set.univ :=
        Set.eq_univ_of_forall fun η ↦ (Real.exp_pos _).ne'
      rw [hsupp]; simp
    refine ⟨Real.sqrt (∫ η : E, Real.exp (-2 * c * ‖η‖ ^ σ)), Real.sqrt_pos.mpr hI2_pos,
      fun {t} ht gm g2 hae ↦ ?_⟩
    set F := MeasureTheory.fourierTransformLp E p hp2 (Complex.ofRealCLM.compLp gm)
    have hF_ae : ∀ᵐ ξ ∂(volume : Measure E), ‖F ξ‖ ≤ ‖gm‖ := by
      have hp1_eq : p = 1 := ENNReal.ofReal_one
      have hp_conj : p.conjExponent = ⊤ := by
        have h1 : (1 : ℝ≥0∞).conjExponent = ⊤ := by simp [ENNReal.conjExponent]
        rwa [hp1_eq]
      have heq_norm : eLpNorm (F : E → ℂ) p.conjExponent volume =
          eLpNormEssSup (F : E → ℂ) volume := by
        have h : ∀ q : ℝ≥0∞, q = ⊤ →
            eLpNorm (F : E → ℂ) q volume = eLpNormEssSup (F : E → ℂ) volume := by
          rintro q rfl; exact eLpNorm_exponent_top (Lp.aestronglyMeasurable F)
        exact h p.conjExponent hp_conj
      have htop_eq : (eLpNormEssSup (F : E → ℂ) volume).toReal = ‖F‖ := by
        rw [Lp.norm_def, heq_norm]
      have hne_top : eLpNormEssSup (F : E → ℂ) volume ≠ ⊤ := by
        rw [← heq_norm]; exact Lp.eLpNorm_ne_top F
      filter_upwards [ae_le_eLpNormEssSup (f := (F : E → ℂ)) (μ := volume)] with ξ hξ
      exact (ENNReal.toReal_mono hne_top hξ).trans (htop_eq.le.trans (hF_norm_le gm))
    have hint_rhs : Integrable (fun ξ : E ↦ Real.exp (-2 * c * t * ‖ξ‖ ^ σ) * ‖gm‖ ^ 2) volume := by
      simpa only [neg_mul] using
        (integrable_exp_rpow (E := E) (by positivity : 0 < 2 * c * t) hσ).mul_const (‖gm‖ ^ 2)
    have hae_le : ∀ᵐ ξ ∂(volume : Measure E),
        (Real.exp (-c * t * ‖ξ‖ ^ σ) *
          ‖(𝓕 (Complex.ofRealCLM.compLp g2) : Lp ℂ 2 (volume : Measure E)) ξ‖) ^ 2 ≤
          Real.exp (-2 * c * t * ‖ξ‖ ^ σ) * ‖gm‖ ^ 2 := by
      filter_upwards [hae_fourier gm g2 hae, hF_ae] with ξ h1 h2
      rw [← h1, mul_pow, ← Real.rpow_natCast _ 2, ← Real.exp_mul]
      have hexp : (-c * t * ‖ξ‖ ^ σ) * ((2 : ℕ) : ℝ) = -2 * c * t * ‖ξ‖ ^ σ := by push_cast; ring
      rw [hexp]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h2 2) (Real.exp_pos _).le
    calc ∫ ξ : E, (Real.exp (-c * t * ‖ξ‖ ^ σ) *
            ‖(𝓕 (Complex.ofRealCLM.compLp g2) : Lp ℂ 2 (volume : Measure E)) ξ‖) ^ 2
        ≤ ∫ ξ : E, Real.exp (-2 * c * t * ‖ξ‖ ^ σ) * ‖gm‖ ^ 2 := by
          refine integral_mono_ae ?_ hint_rhs hae_le
          refine hint_rhs.mono'
            (AEStronglyMeasurable.pow
              ((Real.continuous_exp.comp (continuous_const.mul
                (continuous_norm.rpow_const fun _ ↦ Or.inr hσ.le))).aestronglyMeasurable.mul
                (Lp.aestronglyMeasurable _).norm) 2) ?_
          filter_upwards [hae_le] with ξ hξ; rwa [Real.norm_of_nonneg (sq_nonneg _)]
      _ = (t ^ (-((Module.finrank ℝ E : ℝ) / σ)) * ∫ η : E, Real.exp (-2 * c * ‖η‖ ^ σ)) *
            ‖gm‖ ^ 2 := by
          rw [integral_mul_const]
          have hsc := integral_exp_rpow_scale (E := E) (by positivity : 0 < 2 * c) hσ ht
          simp only [neg_mul] at hsc ⊢
          rw [hsc]
      _ = (Real.sqrt (∫ η : E, Real.exp (-2 * c * ‖η‖ ^ σ)) *
            t ^ (-((Module.finrank ℝ E : ℝ) / σ) * (1 / 1 - 1 / 2)) * ‖gm‖) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hI2_pos.le,
            ← Real.rpow_natCast (t ^ (-((Module.finrank ℝ E : ℝ) / σ) * (1 / 1 - 1 / 2))) 2,
            ← Real.rpow_mul ht.le]
          have hexp : -((Module.finrank ℝ E : ℝ) / σ) * (1 / 1 - 1 / 2) * (2 : ℕ) =
              -((Module.finrank ℝ E : ℝ) / σ) := by push_cast; ring
          rw [hexp]; ring
  · have hm0 : 0 < m := zero_lt_one.trans hm_gt
    set r : ℝ := (1 / m - 1 / 2)⁻¹
    have hinv_sub : 0 < 1 / m - 1 / 2 := by
      rw [sub_pos]; exact (one_div_lt_one_div zero_lt_two hm0).mpr hm2
    have hr_pos : 0 < r := inv_pos.mpr hinv_sub
    have hr_gt2 : 2 < r := by
      rw [← one_div_lt_one_div hr_pos zero_lt_two, one_div, inv_inv]
      have : 1 / m < 1 := by rw [div_lt_one hm0]; exact hm_gt
      linarith
    set m' : ℝ := m / (m - 1)
    have hm1_pos : 0 < m - 1 := sub_pos.mpr hm_gt
    have hm'_pos : 0 < m' := div_pos hm0 hm1_pos
    have hconj_real : Real.HolderConjugate m m' := by
      rw [Real.holderConjugate_iff]
      refine ⟨hm_gt, ?_⟩; dsimp only [m']; field_simp [hm0.ne', hm1_pos.ne']; ring
    have hp_conj : p.conjExponent = ENNReal.ofReal m' := hconj_real.ennrealOfReal.conjExponent_eq
    have hq_conj : Real.HolderConjugate (r / 2) (m' / 2) := by
      rw [Real.holderConjugate_iff]
      have hr2_gt1 : 1 < r / 2 := by linarith
      refine ⟨hr2_gt1, ?_⟩
      have h1 : 1 / (r / 2) = 2 / r := by ring
      have h2 : 1 / (m' / 2) = 2 / m' := by ring
      rw [← one_div, ← one_div, h1, h2]
      have hsum : 1 / m + 1 / m' = 1 := by simpa only [one_div] using hconj_real.inv_add_inv_eq_one
      have hr_inv : 1 / r = 1 / m - 1 / 2 := by rw [one_div, inv_inv]
      have hcomb : 2 / r + 2 / m' = 2 * (1 / r + 1 / m') := by ring
      linarith
    have hint_r : Integrable (fun η : E ↦ Real.exp (-c * r * ‖η‖ ^ σ)) volume := by
      simpa only [neg_mul] using integrable_exp_rpow (E := E) (by positivity : 0 < c * r) hσ
    have hIr_pos : 0 < ∫ η : E, Real.exp (-c * r * ‖η‖ ^ σ) := by
      refine (integral_pos_iff_support_of_nonneg (fun η ↦ (Real.exp_pos _).le) hint_r).mpr ?_
      have hsupp : Function.support (fun η : E ↦ Real.exp (-c * r * ‖η‖ ^ σ)) = Set.univ :=
        Set.eq_univ_of_forall fun η ↦ (Real.exp_pos _).ne'
      rw [hsupp]; simp
    refine ⟨(∫ η : E, Real.exp (-c * r * ‖η‖ ^ σ)) ^ (1 / r),
      Real.rpow_pos_of_pos hIr_pos _, fun {t} ht gm g2 hae ↦ ?_⟩
    set F := MeasureTheory.fourierTransformLp E p hp2 (Complex.ofRealCLM.compLp gm)
    have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume : Measure E) hq_conj
      (f := fun ξ : E ↦ ENNReal.ofReal ((Real.exp (-c * t * ‖ξ‖ ^ σ)) ^ 2))
      (g := fun ξ : E ↦ ENNReal.ofReal (‖F ξ‖ ^ 2)) (by fun_prop) (by fun_prop)
    simp only [Pi.mul_apply] at hholder
    have hlhs_eq : ∫⁻ ξ : E, ENNReal.ofReal ((Real.exp (-c * t * ‖ξ‖ ^ σ)) ^ 2) *
        ENNReal.ofReal (‖F ξ‖ ^ 2) =
        ENNReal.ofReal (∫ ξ : E, (Real.exp (-c * t * ‖ξ‖ ^ σ) *
          ‖(𝓕 (Complex.ofRealCLM.compLp g2) : Lp ℂ 2 (volume : Measure E)) ξ‖) ^ 2) := by
      have hint_g2 : Integrable (fun ξ : E ↦ (Real.exp (-c * t * ‖ξ‖ ^ σ) *
          ‖(𝓕 (Complex.ofRealCLM.compLp g2) : Lp ℂ 2 (volume : Measure E)) ξ‖) ^ 2) volume := by
        refine (integrable_fourier_norm_sq g2).mono'
          (AEStronglyMeasurable.pow
            ((Real.continuous_exp.comp (continuous_const.mul
              (continuous_norm.rpow_const fun _ ↦ Or.inr hσ.le))).aestronglyMeasurable.mul
              (Lp.aestronglyMeasurable _).norm) 2) (.of_forall fun ξ ↦ ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow]
        have hn : -c * t * ‖ξ‖ ^ σ ≤ 0 := by
          have := mul_nonneg (mul_nonneg hc.le ht.le) (Real.rpow_nonneg (norm_nonneg ξ) σ)
          linarith
        exact mul_le_of_le_one_left (sq_nonneg _)
          (pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr hn))
      refine (lintegral_congr_ae ?_).trans
        (ofReal_integral_eq_lintegral_ofReal hint_g2 (.of_forall fun _ ↦ sq_nonneg _)).symm
      filter_upwards [hae_fourier gm g2 hae] with ξ hξ
      rw [← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow, hξ]
    have hterm1 : (∫⁻ ξ : E, (ENNReal.ofReal ((Real.exp (-c * t * ‖ξ‖ ^ σ)) ^ 2)) ^ (r / 2)) ^
        (1 / (r / 2)) =
        ENNReal.ofReal ((t ^ (-((Module.finrank ℝ E : ℝ) / σ)) *
          ∫ η : E, Real.exp (-c * r * ‖η‖ ^ σ)) ^ (2 / r)) := by
      have hint_rt : Integrable (fun ξ : E ↦ Real.exp (-(c * r) * t * ‖ξ‖ ^ σ)) volume := by
        simpa only [neg_mul] using integrable_exp_rpow (E := E) (by positivity : 0 < c * r * t) hσ
      have hcongr : ∫⁻ ξ : E, (ENNReal.ofReal ((Real.exp (-c * t * ‖ξ‖ ^ σ)) ^ 2)) ^ (r / 2) =
          ENNReal.ofReal (∫ ξ : E, Real.exp (-(c * r) * t * ‖ξ‖ ^ σ)) := by
        refine (lintegral_congr_ae (.of_forall fun ξ ↦ ?_)).trans
          (ofReal_integral_eq_lintegral_ofReal hint_rt
            (.of_forall fun _ ↦ (Real.exp_pos _).le)).symm
        have hsq_rpow : ENNReal.ofReal ((Real.exp (-c * t * ‖ξ‖ ^ σ)) ^ 2) ^ (r / 2) =
            ENNReal.ofReal (((Real.exp (-c * t * ‖ξ‖ ^ σ)) ^ ((2 : ℕ) : ℝ)) ^ (r / 2)) := by
          rw [← Real.rpow_natCast _ 2,
            ENNReal.ofReal_rpow_of_nonneg
              (Real.rpow_nonneg (Real.exp_pos _).le ((2 : ℕ) : ℝ)) (by positivity)]
        rw [hsq_rpow, ← Real.rpow_mul (Real.exp_pos _).le, ← Real.exp_mul]
        congr 2; push_cast; ring
      rw [hcongr, integral_exp_rpow_scale (by positivity : 0 < c * r) hσ ht,
        ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
      simp only [neg_mul]
      congr 1; field_simp [hr_pos.ne']
    have hterm2 : (∫⁻ ξ : E, (ENNReal.ofReal (‖F ξ‖ ^ 2)) ^ (m' / 2)) ^ (1 / (m' / 2)) ≤
        ENNReal.ofReal (‖gm‖ ^ 2) := by
      have hp_toReal : p.conjExponent.toReal = m' := by
        rw [hp_conj, ENNReal.toReal_ofReal hm'_pos.le]
      have hp_ne0 : p.conjExponent ≠ 0 := by
        rw [hp_conj]; exact (ENNReal.ofReal_pos.mpr hm'_pos).ne'
      have hp_ne_top : p.conjExponent ≠ ⊤ := by rw [hp_conj]; exact ENNReal.ofReal_ne_top
      have hcongr : ∫⁻ ξ : E, (ENNReal.ofReal (‖F ξ‖ ^ 2)) ^ (m' / 2) =
          eLpNorm F p.conjExponent volume ^ m' := by
        rw [eLpNorm_eq_eLpNorm' hp_ne0 hp_ne_top, eLpNorm'_eq_lintegral_eNorm, hp_toReal,
          ← ENNReal.rpow_mul, one_div_mul_cancel hm'_pos.ne', ENNReal.rpow_one]
        · refine lintegral_congr_ae (.of_forall fun ξ ↦ ?_)
          dsimp only
          have hsq_rpow : ENNReal.ofReal (‖F ξ‖ ^ 2) ^ (m' / 2) =
              ENNReal.ofReal ((‖F ξ‖ ^ ((2 : ℕ) : ℝ)) ^ (m' / 2)) := by
            rw [← Real.rpow_natCast _ 2,
              ENNReal.ofReal_rpow_of_nonneg
                (Real.rpow_nonneg (norm_nonneg _) ((2 : ℕ) : ℝ)) (by positivity)]
          have hexp : ((2 : ℕ) : ℝ) * (m' / 2) = m' := by push_cast; field_simp [hm'_pos.ne']
          rw [hsq_rpow, ← Real.rpow_mul (norm_nonneg _), hexp,
            ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hm'_pos.le, ofReal_norm]
        · exact Lp.aestronglyMeasurable F
      have hlp : eLpNorm F p.conjExponent volume ≤ ENNReal.ofReal ‖gm‖ := by
        have h1 : eLpNorm F p.conjExponent volume = ENNReal.ofReal ‖F‖ := by
          rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top F)]
        exact h1.le.trans (ENNReal.ofReal_le_ofReal (hF_norm_le gm))
      rw [hcongr]
      calc (eLpNorm F p.conjExponent volume ^ m') ^ (1 / (m' / 2))
          = eLpNorm F p.conjExponent volume ^ (2 : ℝ) := by
            rw [← ENNReal.rpow_mul]; congr 1; field_simp [hm'_pos.ne']
        _ ≤ ENNReal.ofReal ‖gm‖ ^ (2 : ℝ) := ENNReal.rpow_le_rpow hlp zero_le_two
        _ = ENNReal.ofReal (‖gm‖ ^ 2) := by
            rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, Real.rpow_two]
    rw [hlhs_eq, hterm1] at hholder
    have hprod := hholder.trans (mul_le_mul_of_nonneg_left hterm2 (by positivity))
    rw [← ENNReal.ofReal_mul (by positivity)] at hprod
    refine ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hprod).trans_eq ?_
    rw [mul_pow, mul_pow,
      ← Real.rpow_natCast ((∫ η : E, Real.exp (-c * r * ‖η‖ ^ σ)) ^ (1 / r)) 2,
      ← Real.rpow_mul hIr_pos.le,
      ← Real.rpow_natCast (t ^ (-((Module.finrank ℝ E : ℝ) / σ) * (1 / m - 1 / 2))) 2,
      ← Real.rpow_mul ht.le]
    have hexp1 : 1 / r * (2 : ℕ) = 2 / r := by push_cast; ring
    have hexp2 : -((Module.finrank ℝ E : ℝ) / σ) * (1 / m - 1 / 2) * (2 : ℕ) =
        -((Module.finrank ℝ E : ℝ) / σ) * (2 / r) := by
      dsimp only [r]; push_cast; field_simp [hinv_sub.ne']
    rw [hexp1, Real.mul_rpow (Real.rpow_nonneg ht.le _) hIr_pos.le, ← Real.rpow_mul ht.le, hexp2]
    ring

private lemma fourier_weighted_norm_sq_le_exp {σ c t B : ℝ} (hσ : 0 < σ)
    (hc : c = (2 * Real.pi) ^ σ / 2) (ht : 0 ≤ t) (_hB : 0 ≤ B)
    {w : Lp ℂ 2 (volume : Measure E)} {m : E → ℝ} (g : Lp ℝ 2 (volume : Measure E))
    (hw : (w : E → ℂ) =ᵐ[volume] fun ξ ↦
      (m ξ : ℝ) • (𝓕 (Complex.ofRealCLM.compLp g) : Lp ℂ 2 (volume : Measure E)) ξ)
    (hm_bdd : ∀ ξ, |m ξ| ≤ B * Real.exp (-t * (2 * Real.pi * ‖ξ‖) ^ σ / 2)) :
    ‖w‖ ^ 2 ≤ B ^ 2 * ∫ ξ : E, (Real.exp (-c * t * ‖ξ‖ ^ σ) *
      ‖(𝓕 (Complex.ofRealCLM.compLp g) : Lp ℂ 2 (volume : Measure E)) ξ‖) ^ 2 := by
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hint_rhs : Integrable (fun ξ : E ↦ (B * (Real.exp (-c * t * ‖ξ‖ ^ σ) *
      ‖(𝓕 (Complex.ofRealCLM.compLp g) : Lp ℂ 2 (volume : Measure E)) ξ‖)) ^ 2) volume := by
    refine ((integrable_fourier_norm_sq g).const_mul (B ^ 2)).mono'
      (AEStronglyMeasurable.pow
        (((Real.continuous_exp.comp (continuous_const.mul
          (continuous_norm.rpow_const fun _ ↦ Or.inr hσ.le))).aestronglyMeasurable.mul
          (Lp.aestronglyMeasurable _).norm).const_mul B) 2)
      (.of_forall fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow, mul_pow]
    have hn : -c * t * ‖ξ‖ ^ σ ≤ 0 := by
      have := mul_nonneg (mul_nonneg hc0 ht) (Real.rpow_nonneg (norm_nonneg ξ) σ)
      linarith
    have hexp_le : (Real.exp (-c * t * ‖ξ‖ ^ σ)) ^ 2 ≤ 1 :=
      pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr hn)
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (sq_nonneg _) hexp_le) (sq_nonneg B)
  have hint_lhs : Integrable (fun ξ : E ↦ ‖w ξ‖ ^ 2) volume := by
    simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
      (Lp.memLp w).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  rw [lp_complex_norm_sq_eq_integral]
  calc ∫ ξ : E, ‖w ξ‖ ^ 2
      ≤ ∫ ξ : E, (B * (Real.exp (-c * t * ‖ξ‖ ^ σ) *
          ‖(𝓕 (Complex.ofRealCLM.compLp g) : Lp ℂ 2 (volume : Measure E)) ξ‖)) ^ 2 := by
        refine integral_mono_ae hint_lhs hint_rhs ?_
        filter_upwards [hw] with ξ h1
        rw [h1, norm_smul, Real.norm_eq_abs]
        refine pow_le_pow_left₀ (by positivity) ?_ 2
        have hexp_eq : -t * (2 * Real.pi * ‖ξ‖) ^ σ / 2 = -c * t * ‖ξ‖ ^ σ := by
          rw [hc, Real.mul_rpow (by positivity) (norm_nonneg ξ)]; ring
        calc |m ξ| * ‖(𝓕 (Complex.ofRealCLM.compLp g) : Lp ℂ 2 (volume : Measure E)) ξ‖
            ≤ (B * Real.exp (-t * (2 * Real.pi * ‖ξ‖) ^ σ / 2)) *
                ‖(𝓕 (Complex.ofRealCLM.compLp g) : Lp ℂ 2 (volume : Measure E)) ξ‖ :=
              mul_le_mul_of_nonneg_right (hm_bdd ξ) (norm_nonneg _)
          _ = B * (Real.exp (-c * t * ‖ξ‖ ^ σ) *
                ‖(𝓕 (Complex.ofRealCLM.compLp g) : Lp ℂ 2 (volume : Measure E)) ξ‖) := by
              rw [hexp_eq]; ring
    _ = B ^ 2 * ∫ ξ : E, (Real.exp (-c * t * ‖ξ‖ ^ σ) *
          ‖(𝓕 (Complex.ofRealCLM.compLp g) : Lp ℂ 2 (volume : Measure E)) ξ‖) ^ 2 := by
        simp_rw [mul_pow]; exact integral_const_mul _ _

/-- Polynomial time decay of the energy `‖(-Δ)^{σ/2} u(t)‖_{L²} + ‖u_t(t)‖_{L²}` for
`L^m ∩ L²` initial velocities (`1 ≤ m < 2`) on any nontrivial space `E`. -/
theorem exists_dampedWaveProp_energy_decay [Nontrivial E] {σ m : ℝ} (hσ : 0 < σ)
    (hm1 : 1 ≤ m) (hm2 : m < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {t : ℝ} (ht : 0 ≤ t)
      (gm : Lp ℝ (ENNReal.ofReal m) (volume : Measure E))
      (g2 : Lp ℝ 2 (volume : Measure E)),
      (gm : E → ℝ) =ᵐ[volume] (g2 : E → ℝ) →
      ‖fracLaplacianHalf hσ.le (dampedWaveProp hσ ht g2)‖ + ‖dampedWavePropDt hσ ht g2‖ ≤
        C * (1 + t) ^ (-((Module.finrank ℝ E : ℝ) / σ) * (1 / m - 1 / 2)) * (‖gm‖ + ‖g2‖) := by
  have : Fact (1 ≤ ENNReal.ofReal m) := ⟨by simpa using ENNReal.ofReal_le_ofReal hm1⟩
  set c : ℝ := (2 * Real.pi) ^ σ / 2
  obtain ⟨K, hK, hdecay⟩ := exists_exp_rpow_mul_norm_le (E := E) hσ (by positivity : 0 < c) hm1 hm2
  set γ : ℝ := ((Module.finrank ℝ E : ℝ) / σ) * (1 / m - 1 / 2)
  have hγ_nonneg : 0 ≤ γ := mul_nonneg (by positivity)
    (sub_nonneg.mpr ((one_div_le_one_div zero_lt_two (by positivity)).mpr hm2.le))
  set C₀ : ℝ := max ((4 / Real.sqrt 3 + 1) * (2 : ℝ) ^ γ) (4 * K * (2 : ℝ) ^ γ)
  refine ⟨C₀, lt_max_of_lt_left (by positivity), fun {t} ht gm g2 hae ↦ ?_⟩
  by_cases ht1 : t ≤ 1
  · have h1t : (1 : ℝ) ≤ (2 : ℝ) ^ γ * (1 + t) ^ (-γ) := by
      have hpow : (1 + t) ^ γ ≤ (2 : ℝ) ^ γ :=
        Real.rpow_le_rpow (by linarith) (by linarith) hγ_nonneg
      rw [Real.rpow_neg (by linarith), inv_eq_one_div, mul_one_div,
        one_le_div (Real.rpow_pos_of_pos (by linarith) _)]
      exact hpow
    calc ‖fracLaplacianHalf hσ.le (dampedWaveProp hσ ht g2)‖ + ‖dampedWavePropDt hσ ht g2‖
        ≤ (4 / Real.sqrt 3 + 1) * ‖g2‖ := norm_dampedWaveProp_energy_le hσ ht g2
      _ ≤ (4 / Real.sqrt 3 + 1) * ((2 : ℝ) ^ γ * (1 + t) ^ (-γ)) * (‖gm‖ + ‖g2‖) := by
          rw [mul_assoc (4 / Real.sqrt 3 + 1)]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          simpa only [one_mul] using mul_le_mul h1t (le_add_of_nonneg_left (norm_nonneg gm))
            (norm_nonneg g2) (by positivity)
      _ = ((4 / Real.sqrt 3 + 1) * (2 : ℝ) ^ γ) * (1 + t) ^ (-γ) * (‖gm‖ + ‖g2‖) := by ring
      _ ≤ C₀ * (1 + t) ^ (-γ) * (‖gm‖ + ‖g2‖) := by gcongr; exact le_max_left _ _
      _ ≤ C₀ * (1 + t) ^ (-((Module.finrank ℝ E : ℝ) / σ) * (1 / m - 1 / 2)) *
            (‖gm‖ + ‖g2‖) := by dsimp only [γ]; rw [neg_mul]
  · push Not at ht1
    have ht_pos : 0 < t := zero_lt_one.trans ht1
    have ht_pow : t ^ (-γ) ≤ (2 : ℝ) ^ γ * (1 + t) ^ (-γ) := by
      have hpow : (1 + t) ^ γ ≤ (2 * t) ^ γ :=
        Real.rpow_le_rpow (by linarith) (by linarith) hγ_nonneg
      rw [Real.mul_rpow zero_le_two ht_pos.le] at hpow
      rw [Real.rpow_neg ht_pos.le, Real.rpow_neg (by linarith), inv_eq_one_div, inv_eq_one_div,
        mul_one_div,
        div_le_div_iff₀ (Real.rpow_pos_of_pos ht_pos γ)
          (Real.rpow_pos_of_pos (by linarith : 0 < 1 + t) γ), one_mul]
      exact hpow
    have hexp_bound : (∫ ξ : E, (Real.exp (-c * t * ‖ξ‖ ^ σ) *
        ‖(𝓕 (Complex.ofRealCLM.compLp g2) : Lp ℂ 2 (volume : Measure E)) ξ‖) ^ 2) ≤
        (K * t ^ (-γ) * ‖gm‖) ^ 2 := by
      have hexp_eq : -γ = -((Module.finrank ℝ E : ℝ) / σ) * (1 / m - 1 / 2) := by
        dsimp only [γ]; ring
      rw [hexp_eq]; exact hdecay ht_pos gm g2 hae
    have hhalf_sq : ‖fracLaplacianHalf hσ.le (dampedWaveProp hσ ht g2)‖ ^ 2 ≤
        (2 * K * t ^ (-γ) * ‖gm‖) ^ 2 := by
      rw [norm_fracLaplacianHalf_eq]
      have hw : ((dampedWaveProp hσ ht g2).weightedFourier : E → ℂ) =ᵐ[volume] fun ξ ↦
          (((2 * Real.pi * ‖ξ‖) ^ σ * dampedWavePosSymbol E σ t ξ : ℝ)) •
            (𝓕 (Complex.ofRealCLM.compLp g2) : Lp ℂ 2 (volume : Measure E)) ξ := by
        filter_upwards [weightedFourier_ae hσ.le (dampedWaveProp hσ ht g2),
          fourierLp_dampedWaveProp hσ ht g2] with ξ h1 h2; rw [h1, h2, smul_smul]
      have h2le : 2 / Real.sqrt 3 ≤ 2 := by
        rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
        linarith [Real.one_le_sqrt.mpr (by norm_num : (1 : ℝ) ≤ 3)]
      have hstep := fourier_weighted_norm_sq_le_exp (E := E) hσ rfl ht zero_le_two g2 hw
        fun ξ ↦ (abs_rpow_mul_dampedWavePosSymbol_le_exp σ t ξ).trans
          (mul_le_mul_of_nonneg_right h2le (Real.exp_pos _).le)
      calc ‖(dampedWaveProp hσ ht g2).weightedFourier‖ ^ 2
          ≤ 2 ^ 2 * (K * t ^ (-γ) * ‖gm‖) ^ 2 :=
            hstep.trans (mul_le_mul_of_nonneg_left hexp_bound (by norm_num))
        _ = (2 * K * t ^ (-γ) * ‖gm‖) ^ 2 := by ring
    have hvel_sq : ‖dampedWavePropDt hσ ht g2‖ ^ 2 ≤ (2 * K * t ^ (-γ) * ‖gm‖) ^ 2 := by
      rw [← norm_ofReal_compLp_two, ← Lp.norm_fourier_eq]
      have h2le : 1 + (Real.sqrt 3)⁻¹ ≤ 2 := by
        rw [inv_eq_one_div]
        linarith [div_le_one_of_le₀ (Real.one_le_sqrt.mpr (by norm_num : (1 : ℝ) ≤ 3))
          (Real.sqrt_nonneg _)]
      have hstep := fourier_weighted_norm_sq_le_exp (E := E) hσ rfl ht zero_le_two g2
        (fourier_dampedWavePropDt hσ ht g2) fun ξ ↦
          (abs_dampedWaveVelSymbol_le_exp σ t ξ).trans
            (mul_le_mul_of_nonneg_right h2le (Real.exp_pos _).le)
      calc ‖𝓕 (Complex.ofRealCLM.compLp (dampedWavePropDt hσ ht g2))‖ ^ 2
          ≤ 2 ^ 2 * (K * t ^ (-γ) * ‖gm‖) ^ 2 :=
            hstep.trans (mul_le_mul_of_nonneg_left hexp_bound (by norm_num))
        _ = (2 * K * t ^ (-γ) * ‖gm‖) ^ 2 := by ring
    have hhalf := le_of_sq_le_sq hhalf_sq (by positivity)
    have hvel := le_of_sq_le_sq hvel_sq (by positivity)
    calc ‖fracLaplacianHalf hσ.le (dampedWaveProp hσ ht g2)‖ + ‖dampedWavePropDt hσ ht g2‖
        ≤ 4 * K * t ^ (-γ) * ‖gm‖ := by linarith
      _ ≤ 4 * K * ((2 : ℝ) ^ γ * (1 + t) ^ (-γ)) * (‖gm‖ + ‖g2‖) := by
          rw [mul_assoc (4 * K) (t ^ (-γ)), mul_assoc (4 * K) ((2 : ℝ) ^ γ * (1 + t) ^ (-γ))]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul ht_pow (le_add_of_nonneg_right (norm_nonneg g2))
              (norm_nonneg gm) (by positivity))
            (by positivity)
      _ = (4 * K * (2 : ℝ) ^ γ) * (1 + t) ^ (-γ) * (‖gm‖ + ‖g2‖) := by ring
      _ ≤ C₀ * (1 + t) ^ (-γ) * (‖gm‖ + ‖g2‖) := by gcongr; exact le_max_right _ _
      _ ≤ C₀ * (1 + t) ^ (-((Module.finrank ℝ E : ℝ) / σ) * (1 / m - 1 / 2)) *
            (‖gm‖ + ‖g2‖) := by dsimp only [γ]; rw [neg_mul]

/-- Polynomial time growth/decay bound of the `L²` position norm `‖(dampedWaveProp hσ ht g2).toLp‖`
for `L^m ∩ L²` initial velocities (`1 ≤ m < 2`) on any nontrivial space `E`. -/
theorem exists_dampedWaveProp_toLp_decay [Nontrivial E] {σ m : ℝ} (hσ : 0 < σ)
    (hm1 : 1 ≤ m) (hm2 : m < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {t : ℝ} (ht : 0 ≤ t)
      (gm : Lp ℝ (ENNReal.ofReal m) (volume : Measure E))
      (g2 : Lp ℝ 2 (volume : Measure E)),
      (gm : E → ℝ) =ᵐ[volume] (g2 : E → ℝ) →
      ‖(dampedWaveProp hσ ht g2).toLp‖ ≤
        C * (1 + t) ^ (1 - ((Module.finrank ℝ E : ℝ) / σ) * (1 / m - 1 / 2)) * (‖gm‖ + ‖g2‖) := by
  have : Fact (1 ≤ ENNReal.ofReal m) := ⟨by simpa using ENNReal.ofReal_le_ofReal hm1⟩
  set c : ℝ := (2 * Real.pi) ^ σ / 2
  obtain ⟨K, hK, hdecay⟩ := exists_exp_rpow_mul_norm_le (E := E) hσ (by positivity : 0 < c) hm1 hm2
  set γ : ℝ := ((Module.finrank ℝ E : ℝ) / σ) * (1 / m - 1 / 2)
  have hγ_nonneg : 0 ≤ γ := mul_nonneg (by positivity)
    (sub_nonneg.mpr ((one_div_le_one_div zero_lt_two (by positivity)).mpr hm2.le))
  set C₀ : ℝ := max ((2 : ℝ) ^ γ) (K * max 1 ((2 : ℝ) ^ (γ - 1)))
  refine ⟨C₀, lt_max_of_lt_left (by positivity), fun {t} ht gm g2 hae ↦ ?_⟩
  by_cases ht1 : t ≤ 1
  · have h1t_pos : 0 < 1 + t := by linarith
    have h1t : 1 + t ≤ (2 : ℝ) ^ γ * (1 + t) ^ (1 - γ) := by
      have hsplit : (1 + t) ^ (1 : ℝ) = (1 + t) ^ γ * (1 + t) ^ (1 - γ) := by
        rw [← Real.rpow_add h1t_pos]; ring_nf
      rw [Real.rpow_one] at hsplit; nth_rw 1 [hsplit]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow h1t_pos.le (by linarith) hγ_nonneg) (Real.rpow_nonneg h1t_pos.le _)
    calc ‖(dampedWaveProp hσ ht g2).toLp‖
        ≤ (1 + t) * ‖g2‖ := norm_dampedWaveProp_toLp_le hσ ht g2
      _ ≤ ((2 : ℝ) ^ γ * (1 + t) ^ (1 - γ)) * (‖gm‖ + ‖g2‖) := by
          have : ‖g2‖ ≤ ‖gm‖ + ‖g2‖ := le_add_of_nonneg_left (norm_nonneg gm)
          nlinarith [norm_nonneg g2]
      _ ≤ C₀ * (1 + t) ^ (1 - γ) * (‖gm‖ + ‖g2‖) := by gcongr; exact le_max_left _ _
  · push Not at ht1
    have ht_pos : 0 < t := zero_lt_one.trans ht1
    have h1t_pos : 0 < 1 + t := by linarith
    have ht_pow : t ^ (1 - γ) ≤ max 1 ((2 : ℝ) ^ (γ - 1)) * (1 + t) ^ (1 - γ) := by
      rcases le_or_gt 0 (1 - γ) with h1γ | h1γ
      · exact (Real.rpow_le_rpow ht_pos.le (by linarith) h1γ).trans
          (le_mul_of_one_le_left (Real.rpow_nonneg h1t_pos.le _) (le_max_left 1 _))
      · have hpow : (1 + t) ^ (1 - γ) ≥ (2 * t) ^ (1 - γ) :=
          Real.rpow_le_rpow_of_nonpos h1t_pos (by linarith) h1γ.le
        rw [Real.mul_rpow zero_le_two ht_pos.le] at hpow
        have hinv : ((2 : ℝ) ^ (1 - γ))⁻¹ = (2 : ℝ) ^ (γ - 1) := by
          rw [← Real.rpow_neg zero_le_two]; congr 1; ring
        have hstep : t ^ (1 - γ) ≤ (2 : ℝ) ^ (γ - 1) * (1 + t) ^ (1 - γ) := by
          rw [← hinv, inv_mul_eq_div, le_div_iff₀' (Real.rpow_pos_of_pos zero_lt_two _)]
          exact hpow
        exact hstep.trans (mul_le_mul_of_nonneg_right (le_max_right 1 _)
          (Real.rpow_nonneg h1t_pos.le _))
    have hexp_bound : (∫ ξ : E, (Real.exp (-c * t * ‖ξ‖ ^ σ) *
        ‖(𝓕 (Complex.ofRealCLM.compLp g2) : Lp ℂ 2 (volume : Measure E)) ξ‖) ^ 2) ≤
        (K * t ^ (-γ) * ‖gm‖) ^ 2 := by
      have hexp_eq : -γ = -((Module.finrank ℝ E : ℝ) / σ) * (1 / m - 1 / 2) := by
        dsimp only [γ]; ring
      rw [hexp_eq]; exact hdecay ht_pos gm g2 hae
    have htoLp_sq : ‖(dampedWaveProp hσ ht g2).toLp‖ ^ 2 ≤ (K * t ^ (1 - γ) * ‖gm‖) ^ 2 := by
      rw [← norm_fourierLp]
      have hstep := fourier_weighted_norm_sq_le_exp (E := E) hσ rfl ht ht g2
        (fourierLp_dampedWaveProp hσ ht g2) (abs_dampedWavePosSymbol_le_exp ht)
      calc ‖(dampedWaveProp hσ ht g2).fourierLp‖ ^ 2
          ≤ t ^ 2 * (K * t ^ (-γ) * ‖gm‖) ^ 2 :=
            hstep.trans (mul_le_mul_of_nonneg_left hexp_bound (sq_nonneg t))
        _ = (K * t ^ (1 - γ) * ‖gm‖) ^ 2 := by
            rw [mul_pow, mul_pow, ← Real.rpow_natCast t 2, ← Real.rpow_natCast (t ^ (-γ)) 2,
              ← Real.rpow_mul ht_pos.le]
            have hrearr : t ^ ((2 : ℕ) : ℝ) * (K ^ 2 * t ^ (-γ * (2 : ℕ)) * ‖gm‖ ^ 2) =
                K ^ 2 * (t ^ ((2 : ℕ) : ℝ) * t ^ (-γ * (2 : ℕ))) * ‖gm‖ ^ 2 := by ring
            have hexp : ((2 : ℕ) : ℝ) + -γ * (2 : ℕ) = (1 - γ) * (2 : ℕ) := by push_cast; ring
            rw [hrearr, ← Real.rpow_add ht_pos, hexp, Real.rpow_mul ht_pos.le, Real.rpow_natCast]
            ring
    have htoLp := le_of_sq_le_sq htoLp_sq (by positivity)
    calc ‖(dampedWaveProp hσ ht g2).toLp‖
        ≤ K * t ^ (1 - γ) * ‖gm‖ := htoLp
      _ ≤ K * (max 1 ((2 : ℝ) ^ (γ - 1)) * (1 + t) ^ (1 - γ)) * (‖gm‖ + ‖g2‖) := by
          rw [mul_assoc K (t ^ (1 - γ)),
            mul_assoc K (max 1 ((2 : ℝ) ^ (γ - 1)) * (1 + t) ^ (1 - γ))]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul ht_pow (le_add_of_nonneg_right (norm_nonneg g2))
              (norm_nonneg gm) (by positivity))
            hK.le
      _ = (K * max 1 ((2 : ℝ) ^ (γ - 1))) * (1 + t) ^ (1 - γ) * (‖gm‖ + ‖g2‖) := by ring
      _ ≤ C₀ * (1 + t) ^ (1 - γ) * (‖gm‖ + ‖g2‖) := by gcongr; exact le_max_right _ _

end LinearEstimates

/-! ### Non-Vacuous Bump Witness on `ℝ` -/

section Witnesses

/-- Non-vacuous witness on `ℝ` (`σ = 1`, `m = 1` and `m = 3 / 2`): a smooth compactly supported
bump function yields nonzero data `gm1 ∈ L¹(ℝ)`, `gm32 ∈ L^{3/2}(ℝ)`, and `g2 ∈ L²(ℝ)` with
nontrivial evolution at `t = 1` and explicit energy and `L²` decay bounds for all `t ≥ 0`. -/
theorem exists_dampedWaveProp_bump_witness_real :
    ∃ (gm1 : Lp ℝ (ENNReal.ofReal 1) (volume : Measure ℝ))
      (gm32 : Lp ℝ (ENNReal.ofReal (3 / 2)) (volume : Measure ℝ))
      (g2 : Lp ℝ 2 (volume : Measure ℝ))
      (C₁ C₂ : ℝ),
      0 < ‖gm1‖ ∧ 0 < ‖gm32‖ ∧ 0 < ‖g2‖ ∧
      0 < C₁ ∧ 0 < C₂ ∧
      (gm1 : ℝ → ℝ) =ᵐ[volume] (g2 : ℝ → ℝ) ∧
      (gm32 : ℝ → ℝ) =ᵐ[volume] (g2 : ℝ → ℝ) ∧
      dampedWaveProp (E := ℝ) (σ := 1) zero_lt_one zero_le_one g2 ≠ 0 ∧
      0 < ‖fracLaplacianHalf (E := ℝ) (s := 1) zero_le_one
        (dampedWaveProp (E := ℝ) (σ := 1) zero_lt_one zero_le_one g2)‖ ∧
      ∀ {t : ℝ} (ht : 0 ≤ t),
        ‖fracLaplacianHalf (E := ℝ) (s := 1) zero_le_one
            (dampedWaveProp (E := ℝ) (σ := 1) zero_lt_one ht g2)‖ +
          ‖dampedWavePropDt (E := ℝ) (σ := 1) zero_lt_one ht g2‖ ≤
            C₁ * (1 + t) ^ (-((Module.finrank ℝ ℝ : ℝ) / 1) * (1 / 1 - 1 / 2)) *
              (‖gm1‖ + ‖g2‖) ∧
        ‖(dampedWaveProp (E := ℝ) (σ := 1) zero_lt_one ht g2).toLp‖ ≤
          C₂ * (1 + t) ^ (1 - ((Module.finrank ℝ ℝ : ℝ) / 1) * (1 / (3 / 2) - 1 / 2)) *
            (‖gm32‖ + ‖g2‖) := by
  have : Fact (1 ≤ ENNReal.ofReal 1) := ⟨by simp⟩
  have : Fact (1 ≤ ENNReal.ofReal (3 / 2)) := ⟨by norm_num⟩
  let b : ContDiffBump (0 : ℝ) :=
    { rIn := 1, rOut := 2, rIn_pos := zero_lt_one, rIn_lt_rOut := one_lt_two }
  have hmem1 : MemLp (b : ℝ → ℝ) (ENNReal.ofReal 1) volume :=
    b.continuous.memLp_of_hasCompactSupport b.hasCompactSupport
  have hmem32 : MemLp (b : ℝ → ℝ) (ENNReal.ofReal (3 / 2)) volume :=
    b.continuous.memLp_of_hasCompactSupport b.hasCompactSupport
  have hmem2 : MemLp (b : ℝ → ℝ) 2 volume :=
    b.continuous.memLp_of_hasCompactSupport b.hasCompactSupport
  let gm1 : Lp ℝ (ENNReal.ofReal 1) volume := hmem1.toLp b
  let gm32 : Lp ℝ (ENNReal.ofReal (3 / 2)) volume := hmem32.toLp b
  let g2 : Lp ℝ 2 volume := hmem2.toLp b
  have hae1 : (gm1 : ℝ → ℝ) =ᵐ[volume] (g2 : ℝ → ℝ) :=
    hmem1.coeFn_toLp.trans hmem2.coeFn_toLp.symm
  have hae32 : (gm32 : ℝ → ℝ) =ᵐ[volume] (g2 : ℝ → ℝ) :=
    hmem32.coeFn_toLp.trans hmem2.coeFn_toLp.symm
  have hg2_ne : g2 ≠ 0 := by
    intro h0
    have h0_ae : (g2 : ℝ → ℝ) =ᵐ[volume] (0 : ℝ → ℝ) := by
      rw [h0]; exact Lp.coeFn_zero ℝ 2 volume
    have hae0 : (b : ℝ → ℝ) =ᵐ[volume] (0 : ℝ → ℝ) :=
      hmem2.coeFn_toLp.symm.trans h0_ae
    have hsub : ball (0 : ℝ) 1 ⊆ {x : ℝ | b x ≠ 0} := fun x hx ↦ by
      change b x ≠ 0; rw [b.one_of_mem_closedBall (ball_subset_closedBall hx)]; exact one_ne_zero
    exact (measure_ball_pos (volume : Measure ℝ) (0 : ℝ) zero_lt_one).ne'
      (measure_mono_null hsub (ae_iff.mp hae0))
  have hgm1_ne : gm1 ≠ 0 := by
    intro h0
    have h0_ae : (gm1 : ℝ → ℝ) =ᵐ[volume] (0 : ℝ → ℝ) := by
      rw [h0]; exact Lp.coeFn_zero ℝ (ENNReal.ofReal 1) volume
    exact hg2_ne (Lp.ext (hae1.symm.trans (h0_ae.trans (Lp.coeFn_zero ℝ 2 volume).symm)))
  have hgm32_ne : gm32 ≠ 0 := by
    intro h0
    have h0_ae : (gm32 : ℝ → ℝ) =ᵐ[volume] (0 : ℝ → ℝ) := by
      rw [h0]; exact Lp.coeFn_zero ℝ (ENNReal.ofReal (3 / 2)) volume
    exact hg2_ne (Lp.ext (hae32.symm.trans (h0_ae.trans (Lp.coeFn_zero ℝ 2 volume).symm)))
  have hprop_ne : dampedWaveProp (E := ℝ) (σ := 1) zero_lt_one zero_le_one g2 ≠ 0 := by
    intro h0
    have hae_sym : ∀ᵐ ξ : ℝ ∂volume, dampedWavePosSymbol ℝ 1 1 ξ •
        (𝓕 (Complex.ofRealCLM.compLp g2) : Lp ℂ 2 (volume : Measure ℝ)) ξ = 0 := by
      filter_upwards [fourierLp_dampedWaveProp (E := ℝ) (σ := 1) zero_lt_one zero_le_one g2,
        Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with ξ hξ hz
      rw [← hξ, h0, fourierLp_zero, hz, Pi.zero_apply]
    have hnull : volume {ξ : ℝ | dampedWavePosSymbol ℝ 1 1 ξ = 0} = 0 := by
      have hsub : {ξ : ℝ | dampedWavePosSymbol ℝ 1 1 ξ = 0} ⊆
          ⋃ k : ℤ, {(k : ℝ) / Real.sqrt 3, -((k : ℝ) / Real.sqrt 3)} := by
        intro ξ hξ
        simp only [Set.mem_ofPred_eq, dampedWavePosSymbol_def, one_mul, Real.rpow_one,
          mul_eq_zero] at hξ
        rcases hξ with h1 | h2
        · exact absurd h1 (Real.exp_pos _).ne'
        · by_cases harg : Real.sqrt 3 / 2 * 1 * (2 * Real.pi * ‖ξ‖) = 0
          · have hξ0 : ξ = 0 := norm_eq_zero.mp ((mul_eq_zero.mp
              (by linarith : (Real.sqrt 3 * Real.pi) * ‖ξ‖ = 0)).resolve_left (by positivity))
            exact mem_iUnion.mpr ⟨0, by simp [hξ0]⟩
          · rw [Real.sinc_of_ne_zero harg, div_eq_zero_iff] at h2
            have hsin : Real.sin (Real.sqrt 3 * Real.pi * |ξ|) = 0 := by
              have : Real.sqrt 3 / 2 * 1 * (2 * Real.pi * ‖ξ‖) = Real.sqrt 3 * Real.pi * |ξ| := by
                rw [Real.norm_eq_abs]; ring
              rw [← this]; exact h2.resolve_right harg
            obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin
            have hsqrt3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
            have habs : |ξ| = (k : ℝ) / Real.sqrt 3 := by
              rw [eq_div_iff hsqrt3, mul_comm]
              exact mul_right_cancel₀ Real.pi_ne_zero (by linarith)
            rcases abs_cases ξ with ⟨habs_eq, _⟩ | ⟨habs_eq, _⟩
            · exact mem_iUnion.mpr ⟨k, Or.inl (by linarith)⟩
            · refine mem_iUnion.mpr ⟨k, Or.inr ?_⟩
              rw [← habs, habs_eq, neg_neg]
              exact Set.mem_singleton ξ
      exact measure_mono_null hsub
        (measure_iUnion_null fun k ↦ (Set.Finite.measure_zero (by simp) _))
    have hae_ne : ∀ᵐ ξ ∂(volume : Measure ℝ), dampedWavePosSymbol ℝ 1 1 ξ ≠ 0 := by
      rw [ae_iff]; simpa only [ne_eq, not_not] using hnull
    have hfour0 : (𝓕 (Complex.ofRealCLM.compLp g2) : Lp ℂ 2 (volume : Measure ℝ)) = 0 := by
      refine Lp.ext ?_
      filter_upwards [hae_sym, hae_ne,
        Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with ξ h1 h2 h3
      rw [Complex.real_smul, mul_eq_zero, Complex.ofReal_eq_zero] at h1
      rw [h3, Pi.zero_apply]; exact h1.resolve_left h2
    have hofReal0 := (Lp.fourierTransformₗᵢ ℝ ℂ).injective (hfour0.trans (map_zero _).symm)
    exact hg2_ne (norm_eq_zero.mp (by rw [← norm_ofReal_compLp_two, hofReal0, norm_zero]))
  obtain ⟨C₁, hC₁, hE_decay⟩ :=
    exists_dampedWaveProp_energy_decay (E := ℝ) (σ := 1) (m := 1) zero_lt_one le_rfl (by norm_num)
  obtain ⟨C₂, hC₂, hL_decay⟩ :=
    exists_dampedWaveProp_toLp_decay (E := ℝ) (σ := 1) (m := 3 / 2) zero_lt_one
      (by norm_num) (by norm_num)
  exact ⟨gm1, gm32, g2, C₁, C₂,
    (norm_pos_iff (a := gm1)).mpr hgm1_ne,
    (norm_pos_iff (a := gm32)).mpr hgm32_ne,
    (norm_pos_iff (a := g2)).mpr hg2_ne,
    hC₁, hC₂, hae1, hae32, hprop_ne,
    norm_pos_iff.mpr fun h0 ↦ hprop_ne (fracLaplacianHalf_eq_zero_imp_eq_zero zero_le_one h0),
    fun {t} ht ↦ ⟨hE_decay ht gm1 g2 hae1, hL_decay ht gm32 g2 hae32⟩⟩

end Witnesses

end PaperLib.RealFracSobolev
