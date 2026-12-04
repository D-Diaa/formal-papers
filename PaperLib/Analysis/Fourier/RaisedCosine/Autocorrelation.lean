module

public import PaperLib.Analysis.Fourier.RaisedCosine.Pulse

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Raised-Cosine Autocorrelation and Plancherel Identity

This module defines the normalized time-domain raised-cosine autocorrelation function
`PaperLib.Fourier.raisedCosineAutocorr` for symbol period `Ts > 0` and roll-off factor `β ∈ [0, 1]`,
establishes its basic algebraic, symmetry, and removable-singularity properties, proves the exact
Plancherel integral identity relating `PaperLib.Fourier.raisedCosineAutocorr` to the
$L^2(\mathbb{R})$ inner product of `PaperLib.Fourier.raisedCosinePulse` and its time shift, and
deduces the sharp uniform bound `|raisedCosineAutocorr Ts β τ| ≤ 1 - β / 4` and global continuity
on `ℝ`.

## Main declarations

* `PaperLib.Fourier.raisedCosineAutocorr`, `PaperLib.Fourier.raisedCosineAutocorr_def`,
  `PaperLib.Fourier.raisedCosineAutocorr_zero`, `PaperLib.Fourier.raisedCosineAutocorr_neg`,
  `PaperLib.Fourier.raisedCosineAutocorr_of_ne`, `PaperLib.Fourier.raisedCosineAutocorr_at_div`,
  `PaperLib.Fourier.raisedCosineAutocorr_at_half_div`,
  `PaperLib.Fourier.raisedCosineAutocorr_beta_zero`: raised-cosine autocorrelation function,
  normalization `1 - β / 4` at `0`, evenness, generic evaluation, removable-singularity evaluations
  at `|τ| = Ts / β` and `|τ| = Ts / (2 * β)`, and reduction at `β = 0`.
* `PaperLib.Fourier.integrable_raisedCosinePulse_mul_shift`,
  `PaperLib.Fourier.integral_raisedCosinePulse_mul_shift`: $L^1(\mathbb{R})$ integrability of
  `t ↦ raisedCosinePulse Ts β t * raisedCosinePulse Ts β (t + τ)` and the exact Plancherel identity
  `(1 / Ts) * ∫ t, raisedCosinePulse Ts β t * raisedCosinePulse Ts β (t + τ) =
    raisedCosineAutocorr Ts β τ`.
* `PaperLib.Fourier.abs_raisedCosineAutocorr_le`,
  `PaperLib.Fourier.continuous_raisedCosineAutocorr`,
  `PaperLib.Fourier.tendsto_raisedCosineAutocorr_zero`: sharp uniform bound
  `|raisedCosineAutocorr Ts β τ| ≤ 1 - β / 4`, everywhere continuity on `ℝ`, and limit at `0`.

## References

* Loukas Grafakos, *Classical Fourier Analysis*, Springer, 2014,
  DOI `10.1007/978-1-4939-1194-3`.
* W. A. Gardner and L. E. Franks, *Characterization of cyclostationary random signal processes*,
  IEEE Trans. Inform. Theory 21 (1975), no. 1, 4–14,
  DOI `10.1109/tit.1975.1055338`.
* Ewa Matusiak and Yonina C. Eldar, *Sub-Nyquist Sampling of Short Pulses*,
  IEEE Trans. Signal Process. 60 (2011), no. 3, 1134–1148,
  DOI `10.1109/tsp.2011.2176934`.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped Interval InnerProductSpace Real

namespace PaperLib.Fourier

/-! ### 1. Definition and Basic API -/

/-- Normalized time-domain raised-cosine autocorrelation function with symbol period `Ts` and
roll-off factor `β`, resolving the removable singularities at `|τ| = Ts / β` (`0 < β`) to
`raisedCosinePulse Ts β τ - (β / 8) * Real.cos (π / β)`. -/
@[expose]
def raisedCosineAutocorr (Ts β τ : ℝ) : ℝ :=
  raisedCosinePulse Ts β τ -
    if 0 < β ∧ |τ| = Ts / β then
      (β / 8) * Real.cos (π / β)
    else
      (β / 4) * Approximation.normSinc (β * τ / Ts) * Real.cos (π * τ / Ts) /
        (1 - (β * τ / Ts) ^ 2)

/-- Definitional formula for `PaperLib.Fourier.raisedCosineAutocorr`. -/
theorem raisedCosineAutocorr_def (Ts β τ : ℝ) :
    raisedCosineAutocorr Ts β τ =
      raisedCosinePulse Ts β τ -
        if 0 < β ∧ |τ| = Ts / β then
          (β / 8) * Real.cos (π / β)
        else
          (β / 4) * Approximation.normSinc (β * τ / Ts) * Real.cos (π * τ / Ts) /
            (1 - (β * τ / Ts) ^ 2) :=
  rfl

/-- Normalization `raisedCosineAutocorr Ts β 0 = 1 - β / 4` at the origin for `0 < Ts`. -/
@[simp]
theorem raisedCosineAutocorr_zero {Ts β : ℝ} (hTs : 0 < Ts) :
    raisedCosineAutocorr Ts β 0 = 1 - β / 4 := by
  rw [raisedCosineAutocorr_def, raisedCosinePulse_zero hTs]
  split_ifs with h
  · exfalso
    have hpos : 0 < Ts / β := div_pos hTs h.1
    have h0 : |(0 : ℝ)| = 0 := abs_zero
    linarith [h.2, h0]
  · simp [Approximation.normSinc_zero]

/-- Even symmetry of `PaperLib.Fourier.raisedCosineAutocorr`. -/
@[simp, grind =]
theorem raisedCosineAutocorr_neg (Ts β τ : ℝ) :
    raisedCosineAutocorr Ts β (-τ) = raisedCosineAutocorr Ts β τ := by
  rw [raisedCosineAutocorr_def, raisedCosineAutocorr_def, raisedCosinePulse_neg]
  simp only [abs_neg, mul_neg, neg_div, Approximation.normSinc_neg, Real.cos_neg, neg_sq]

/-- Evaluation of `PaperLib.Fourier.raisedCosineAutocorr` away from the removable singularities
`0 < β ∧ |τ| = Ts / β`. -/
theorem raisedCosineAutocorr_of_ne {Ts β τ : ℝ} (hτ : ¬ (0 < β ∧ |τ| = Ts / β)) :
    raisedCosineAutocorr Ts β τ =
      raisedCosinePulse Ts β τ -
        (β / 4) * Approximation.normSinc (β * τ / Ts) * Real.cos (π * τ / Ts) /
          (1 - (β * τ / Ts) ^ 2) := by
  rw [raisedCosineAutocorr_def, ite_eq_right hτ]

/-- Value of `PaperLib.Fourier.raisedCosineAutocorr` at the removable singularity `|τ| = Ts / β`
for `0 < β`. -/
theorem raisedCosineAutocorr_at_div {Ts β τ : ℝ} (hβ : 0 < β) (hτ : |τ| = Ts / β) :
    raisedCosineAutocorr Ts β τ =
      raisedCosinePulse Ts β τ - (β / 8) * Real.cos (π / β) := by
  rw [raisedCosineAutocorr_def, ite_eq_left ⟨hβ, hτ⟩]

/-- Reduction of `PaperLib.Fourier.raisedCosineAutocorr` at zero roll-off `β = 0`. -/
@[simp]
theorem raisedCosineAutocorr_beta_zero (Ts τ : ℝ) :
    raisedCosineAutocorr Ts 0 τ = raisedCosinePulse Ts 0 τ := by
  rw [raisedCosineAutocorr_of_ne (by simp)]
  simp

/-- Value of `PaperLib.Fourier.raisedCosineAutocorr` at the pulse singularity
`|τ| = Ts / (2 * β)` for `0 < Ts` and `0 < β`. -/
theorem raisedCosineAutocorr_at_half_div {Ts β τ : ℝ}
    (hTs : 0 < Ts) (hβ : 0 < β) (hτ : |τ| = Ts / (2 * β)) :
    raisedCosineAutocorr Ts β τ =
      (π / 4) * Approximation.normSinc (1 / (2 * β)) -
        (2 * β / (3 * π)) * Real.cos (π / (2 * β)) := by
  have hne : ¬ (0 < β ∧ |τ| = Ts / β) := by
    rintro ⟨_, heq⟩
    have hlt : Ts / (2 * β) < Ts / β := div_lt_div_of_pos_left hTs hβ (by linarith)
    linarith
  rw [raisedCosineAutocorr_of_ne hne, raisedCosinePulse_quarter_pi hβ hτ]
  congr 1
  rcases abs_eq (div_nonneg hTs.le (by positivity : 0 ≤ 2 * β)) |>.mp hτ with hpos | hneg
  · rw [hpos]
    have harg1 : β * (Ts / (2 * β)) / Ts = 1 / 2 := by
      field_simp [hTs.ne', hβ.ne']
    have harg2 : π * (Ts / (2 * β)) / Ts = π / (2 * β) := by
      field_simp [hTs.ne', hβ.ne']
    rw [harg1, harg2, Approximation.normSinc_of_ne_zero (by norm_num)]
    have hsin : Real.sin (π * (1 / 2)) = 1 := by
      rw [show π * (1 / 2 : ℝ) = π / 2 by ring, Real.sin_pi_div_two]
    rw [hsin]
    field_simp [Real.pi_ne_zero]
    ring
  · rw [hneg]
    have harg1 : β * (-(Ts / (2 * β))) / Ts = -(1 / 2) := by
      field_simp [hTs.ne', hβ.ne']
    have harg2 : π * (-(Ts / (2 * β))) / Ts = -(π / (2 * β)) := by
      field_simp [hTs.ne', hβ.ne']
    rw [harg1, harg2, Approximation.normSinc_neg, Real.cos_neg, neg_sq,
      Approximation.normSinc_of_ne_zero (by norm_num)]
    have hsin : Real.sin (π * (1 / 2)) = 1 := by
      rw [show π * (1 / 2 : ℝ) = π / 2 by ring, Real.sin_pi_div_two]
    rw [hsin]
    field_simp [Real.pi_ne_zero]
    ring

/-! ### 2. Plancherel Representation and Trigonometric Evaluation -/

private lemma bochnerFourierInv_exp_mul_raisedCosineSpectrum {Ts β : ℝ}
    (hTs : 0 < Ts) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (τ t : ℝ) :
    MeasureTheory.bochnerFourierInv
        (fun ξ : ℝ ↦ Complex.exp ((ξ * τ : ℂ) * Complex.I) *
          (raisedCosineSpectrum Ts β ξ : ℂ)) t =
      (raisedCosinePulse Ts β (t + τ) : ℂ) := by
  rw [← bochnerFourierInv_raisedCosineSpectrum hTs hβ₀ hβ₁ (t + τ),
    MeasureTheory.bochnerFourierInv_def, MeasureTheory.bochnerFourierInv_def]
  congr 1
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [smul_eq_mul, smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
  congr 2
  simp only [RCLike.inner_apply, conj_trivial]
  push_cast
  ring

private lemma bochnerFourierInv_raisedCosineSpectrum_real_eq {Ts β : ℝ}
    (hTs : 0 < Ts) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (τ : ℝ) :
    (2 / Real.sqrt (2 * π)) *
        ∫ ξ in (0 : ℝ)..(π * (1 + β) / Ts),
          Real.cos (ξ * τ) * raisedCosineSpectrum Ts β ξ =
      raisedCosinePulse Ts β τ := by
  have h := bochnerFourierInv_raisedCosineSpectrum hTs hβ₀ hβ₁ τ
  rw [MeasureTheory.bochnerFourierInv_def, Module.finrank_self ℝ] at h
  let σ₂ : ℝ := π * (1 + β) / Ts
  have hσ₂_nonneg : 0 ≤ σ₂ := by positivity
  let g : ℝ → ℂ := fun ξ ↦
    Complex.exp ((ξ * τ : ℂ) * Complex.I) * (raisedCosineSpectrum Ts β ξ : ℂ)
  have hg_int : Integrable g volume := by
    refine (integrable_raisedCosineSpectrum hTs hβ₀).mono' ?_ (.of_forall fun ξ ↦ ?_)
    · exact (Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable.mul
        (Complex.ofRealCLM.integrable_comp
          (integrable_raisedCosineSpectrum hTs hβ₀)).aestronglyMeasurable
    · have hexp : ‖Complex.exp ((ξ * τ : ℂ) * Complex.I)‖ = 1 := by
        have harg : (ξ * τ : ℂ) * Complex.I = ((ξ * τ : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [harg, Complex.norm_exp_ofReal_mul_I]
      dsimp [g]
      rw [norm_mul, hexp, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (raisedCosineSpectrum_nonneg hTs ξ)]
  have hint_eq : (∫ ξ : ℝ, Complex.exp ((⟪ξ, τ⟫_ℝ : ℂ) * Complex.I) •
        (raisedCosineSpectrum Ts β ξ : ℂ)) = ∫ ξ in (-σ₂)..σ₂, g ξ := by
    have hind : (fun ξ : ℝ ↦ Complex.exp ((⟪ξ, τ⟫_ℝ : ℂ) * Complex.I) •
          (raisedCosineSpectrum Ts β ξ : ℂ)) =
        (Set.Icc (-σ₂) σ₂).indicator g := by
      ext ξ
      by_cases hξ : ξ ∈ Set.Icc (-σ₂) σ₂
      · simp [g, hξ, RCLike.inner_apply, mul_comm]
      · have hlt : σ₂ < |ξ| := by
          rw [Set.mem_Icc, not_and_or, not_le, not_le] at hξ
          rcases hξ with hlt | hlt
          · rw [abs_of_neg (by linarith)]
            linarith
          · exact lt_of_lt_of_le hlt (le_abs_self ξ)
        simp [hξ, raisedCosineSpectrum_eq_zero_of_lt hTs hβ₀ hlt]
    rw [hind, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith)]
  have hcomp : ∫ ξ in (-σ₂)..0, g ξ = ∫ ξ in (0 : ℝ)..σ₂, g (-ξ) := by
    have hc := (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := σ₂) g).symm
    simp only [neg_zero] at hc
    exact hc
  have hsum_eq : (fun ξ : ℝ ↦ g (-ξ) + g ξ) = fun ξ : ℝ ↦
      ((2 * (Real.cos (ξ * τ) * raisedCosineSpectrum Ts β ξ) : ℝ) : ℂ) := by
    ext ξ
    dsimp [g]
    rw [raisedCosineSpectrum_neg]
    have h1 : Complex.exp (((-ξ : ℝ) * τ : ℂ) * Complex.I) =
        Complex.cos (ξ * τ) - Complex.sin (ξ * τ) * Complex.I := by
      rw [show (((-ξ : ℝ) * τ : ℂ) * Complex.I) = ((-(ξ * τ) : ℝ) : ℂ) * Complex.I by
          push_cast; ring,
        Complex.exp_mul_I]
      simp [sub_eq_add_neg]
    have h2 : Complex.exp ((ξ * τ : ℂ) * Complex.I) =
        Complex.cos (ξ * τ) + Complex.sin (ξ * τ) * Complex.I := by
      rw [show ((ξ * τ : ℂ) * Complex.I) = ((ξ * τ : ℝ) : ℂ) * Complex.I by
          push_cast; ring,
        Complex.exp_mul_I]
      simp
    rw [← add_mul, h1, h2]
    push_cast
    ring
  rw [hint_eq, ← intervalIntegral.integral_add_adjacent_intervals
      (hg_int.intervalIntegrable (a := -σ₂) (b := 0))
      (hg_int.intervalIntegrable (a := 0) (b := σ₂)),
    hcomp,
    ← intervalIntegral.integral_add (hg_int.comp_neg.intervalIntegrable (a := 0) (b := σ₂))
      (hg_int.intervalIntegrable (a := 0) (b := σ₂)),
    hsum_eq, intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul,
    Complex.real_smul, ← Complex.ofReal_mul] at h
  have hreal := Complex.ofReal_inj.mp h
  have hpow : (2 * π) ^ (-(1 : ℕ) / 2 : ℝ) = 1 / Real.sqrt (2 * π) := by
    rw [show (-(1 : ℕ) / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (by positivity),
      ← Real.sqrt_eq_rpow, one_div]
  rw [hpow] at hreal
  rw [← hreal]
  dsimp [σ₂]
  ring

private lemma integrable_and_integral_raisedCosinePulse_mul_shift_aux {Ts β : ℝ}
    (hTs : 0 < Ts) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (τ : ℝ) :
    MeasureTheory.Integrable
        (fun t : ℝ ↦ raisedCosinePulse Ts β t * raisedCosinePulse Ts β (t + τ)) ∧
      (1 / Ts) * ∫ t : ℝ, raisedCosinePulse Ts β t * raisedCosinePulse Ts β (t + τ) =
        (2 / Ts) * ∫ ξ in (0 : ℝ)..(π * (1 + β) / Ts),
          Real.cos (ξ * τ) * raisedCosineSpectrum Ts β ξ ^ 2 := by
  let f₁ : ℝ → ℂ := fun ξ ↦ (raisedCosineSpectrum Ts β ξ : ℂ)
  let f₂ : ℝ → ℂ := fun ξ ↦
    Complex.exp ((ξ * τ : ℂ) * Complex.I) * (raisedCosineSpectrum Ts β ξ : ℂ)
  have hf₁_int : Integrable f₁ volume :=
    Complex.ofRealCLM.integrable_comp (integrable_raisedCosineSpectrum hTs hβ₀)
  have hf₁_mem : MemLp f₁ 2 volume :=
    Complex.ofRealCLM.comp_memLp' (memLp_raisedCosineSpectrum hTs hβ₀)
  have hnorm_eq : ∀ ξ : ℝ, ‖f₂ ξ‖ = ‖f₁ ξ‖ := by
    intro ξ
    dsimp [f₁, f₂]
    have hexp : ‖Complex.exp ((ξ * τ : ℂ) * Complex.I)‖ = 1 := by
      have harg : (ξ * τ : ℂ) * Complex.I = ((ξ * τ : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, hexp, one_mul]
  have hf₂_meas : AEStronglyMeasurable f₂ volume :=
    (Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable.mul
      hf₁_int.aestronglyMeasurable
  have hf₂_int : Integrable f₂ volume :=
    hf₁_int.mono hf₂_meas (.of_forall fun ξ ↦ (hnorm_eq ξ).le)
  have hf₂_mem : MemLp f₂ 2 volume :=
    hf₁_mem.mono hf₂_meas (.of_forall fun ξ ↦ (hnorm_eq ξ).le)
  let g₁ : Lp ℂ 2 volume :=
    (MeasureTheory.Lp.bochnerPlancherelEquiv ℝ ℂ).symm (hf₁_mem.toLp f₁)
  let g₂ : Lp ℂ 2 volume :=
    (MeasureTheory.Lp.bochnerPlancherelEquiv ℝ ℂ).symm (hf₂_mem.toLp f₂)
  have hg₁_ae : (⇑g₁ : ℝ → ℂ) =ᵐ[volume]
      fun t : ℝ ↦ (raisedCosinePulse Ts β t : ℂ) := by
    filter_upwards [hf₁_int.coeFn_bochnerPlancherelEquiv_symm_toLp hf₁_mem] with t ht
    rw [ht, bochnerFourierInv_raisedCosineSpectrum hTs hβ₀ hβ₁ t]
  have hg₂_ae : (⇑g₂ : ℝ → ℂ) =ᵐ[volume]
      fun t : ℝ ↦ (raisedCosinePulse Ts β (t + τ) : ℂ) := by
    filter_upwards [hf₂_int.coeFn_bochnerPlancherelEquiv_symm_toLp hf₂_mem] with t ht
    rw [ht, bochnerFourierInv_exp_mul_raisedCosineSpectrum hTs hβ₀ hβ₁ τ t]
  have hinner_g_ae : (fun t : ℝ ↦ ⟪g₁ t, g₂ t⟫_ℂ) =ᵐ[volume]
      fun t : ℝ ↦ ((raisedCosinePulse Ts β t * raisedCosinePulse Ts β (t + τ) : ℝ) : ℂ) := by
    filter_upwards [hg₁_ae, hg₂_ae] with t ht1 ht2
    rw [ht1, ht2, RCLike.inner_apply, Complex.conj_ofReal]
    push_cast
    ring
  have hint_complex : Integrable
      (fun t : ℝ ↦ ((raisedCosinePulse Ts β t * raisedCosinePulse Ts β (t + τ) : ℝ) : ℂ))
      volume :=
    (L2.integrable_inner g₁ g₂).congr hinner_g_ae
  have hint_real : Integrable
      (fun t : ℝ ↦ raisedCosinePulse Ts β t * raisedCosinePulse Ts β (t + τ)) volume := by
    simpa [Function.comp_def] using Complex.reCLM.integrable_comp hint_complex
  refine ⟨hint_real, ?_⟩
  have hplanch : ⟪g₁, g₂⟫_ℂ = ⟪hf₁_mem.toLp f₁, hf₂_mem.toLp f₂⟫_ℂ :=
    (MeasureTheory.Lp.bochnerPlancherelEquiv ℝ ℂ).symm.inner_map_map _ _
  rw [L2.inner_def, L2.inner_def] at hplanch
  have hLHS : (∫ t : ℝ, ⟪g₁ t, g₂ t⟫_ℂ) =
      ((∫ t : ℝ, raisedCosinePulse Ts β t * raisedCosinePulse Ts β (t + τ) : ℝ) : ℂ) := by
    rw [integral_congr_ae hinner_g_ae, integral_complex_ofReal]
  let σ₂ : ℝ := π * (1 + β) / Ts
  have hσ₂_nonneg : 0 ≤ σ₂ := by positivity
  let h : ℝ → ℂ := fun ξ ↦
    Complex.exp ((ξ * τ : ℂ) * Complex.I) * ((raisedCosineSpectrum Ts β ξ ^ 2 : ℝ) : ℂ)
  have hinner_f_ae : (fun ξ : ℝ ↦ ⟪(hf₁_mem.toLp f₁) ξ, (hf₂_mem.toLp f₂) ξ⟫_ℂ) =ᵐ[volume] h := by
    filter_upwards [hf₁_mem.coeFn_toLp, hf₂_mem.coeFn_toLp] with ξ hξ1 hξ2
    rw [hξ1, hξ2]
    dsimp [f₁, f₂, h]
    simp only [Complex.conj_ofReal]
    push_cast
    ring
  have hh_int : Integrable h volume :=
    (L2.integrable_inner (hf₁_mem.toLp f₁) (hf₂_mem.toLp f₂)).congr hinner_f_ae
  have hh_eq_interval : (∫ ξ : ℝ, h ξ) = ∫ ξ in (-σ₂)..σ₂, h ξ := by
    have hind : h = (Set.Icc (-σ₂) σ₂).indicator h := by
      ext ξ
      by_cases hξ : ξ ∈ Set.Icc (-σ₂) σ₂
      · simp [hξ]
      · have hlt : σ₂ < |ξ| := by
          rw [Set.mem_Icc, not_and_or, not_le, not_le] at hξ
          rcases hξ with hlt | hlt
          · rw [abs_of_neg (by linarith)]
            linarith
          · exact lt_of_lt_of_le hlt (le_abs_self ξ)
        simp [h, hξ, raisedCosineSpectrum_eq_zero_of_lt hTs hβ₀ hlt]
    conv_lhs => rw [hind]
    rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith)]
  have hcomp : ∫ ξ in (-σ₂)..0, h ξ = ∫ ξ in (0 : ℝ)..σ₂, h (-ξ) := by
    have hc := (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := σ₂) h).symm
    simp only [neg_zero] at hc
    exact hc
  have hsum_eq : (fun ξ : ℝ ↦ h (-ξ) + h ξ) = fun ξ : ℝ ↦
      ((2 * (Real.cos (ξ * τ) * raisedCosineSpectrum Ts β ξ ^ 2) : ℝ) : ℂ) := by
    ext ξ
    dsimp [h]
    rw [raisedCosineSpectrum_neg]
    have h1 : Complex.exp (((-ξ : ℝ) * τ : ℂ) * Complex.I) =
        Complex.cos (ξ * τ) - Complex.sin (ξ * τ) * Complex.I := by
      rw [show (((-ξ : ℝ) * τ : ℂ) * Complex.I) = ((-(ξ * τ) : ℝ) : ℂ) * Complex.I by
          push_cast; ring,
        Complex.exp_mul_I]
      simp [sub_eq_add_neg]
    have h2 : Complex.exp ((ξ * τ : ℂ) * Complex.I) =
        Complex.cos (ξ * τ) + Complex.sin (ξ * τ) * Complex.I := by
      rw [show ((ξ * τ : ℂ) * Complex.I) = ((ξ * τ : ℝ) : ℂ) * Complex.I by
          push_cast; ring,
        Complex.exp_mul_I]
      simp
    rw [← add_mul, h1, h2]
    push_cast
    ring
  have hRHS : (∫ ξ : ℝ, ⟪(hf₁_mem.toLp f₁) ξ, (hf₂_mem.toLp f₂) ξ⟫_ℂ) =
      ((2 * ∫ ξ in (0 : ℝ)..σ₂,
        Real.cos (ξ * τ) * raisedCosineSpectrum Ts β ξ ^ 2 : ℝ) : ℂ) := by
    rw [integral_congr_ae hinner_f_ae, hh_eq_interval,
      ← intervalIntegral.integral_add_adjacent_intervals
        (hh_int.intervalIntegrable (a := -σ₂) (b := 0))
        (hh_int.intervalIntegrable (a := 0) (b := σ₂)),
      hcomp,
      ← intervalIntegral.integral_add (hh_int.comp_neg.intervalIntegrable (a := 0) (b := σ₂))
        (hh_int.intervalIntegrable (a := 0) (b := σ₂)),
      hsum_eq, intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul]
  rw [hLHS, hRHS] at hplanch
  have hreal_eq : (∫ t : ℝ, raisedCosinePulse Ts β t * raisedCosinePulse Ts β (t + τ)) =
      2 * ∫ ξ in (0 : ℝ)..σ₂, Real.cos (ξ * τ) * raisedCosineSpectrum Ts β ξ ^ 2 :=
    Complex.ofReal_inj.mp hplanch
  rw [hreal_eq]
  ring

private lemma integral_cos_mul_add (a b ω φ : ℝ) :
    ∫ ξ in a..b, Real.cos (ω * ξ + φ) =
      if ω = 0 then (b - a) * Real.cos φ
      else (Real.sin (ω * b + φ) - Real.sin (ω * a + φ)) / ω := by
  by_cases hω : ω = 0
  · subst hω
    simp [intervalIntegral.integral_const]
  · have hderiv : ∀ ξ ∈ Set.uIcc a b,
        HasDerivAt (fun x : ℝ ↦ Real.sin (ω * x + φ) / ω)
          (Real.cos (ω * ξ + φ)) ξ := by
      intro ξ _
      have h1 : HasDerivAt (fun x : ℝ ↦ ω * x + φ) ω ξ := by
        simpa using ((hasDerivAt_id ξ).const_mul ω).add_const φ
      simpa [mul_div_cancel_right₀ _ hω] using
        ((Real.hasDerivAt_sin (ω * ξ + φ)).comp ξ h1).div_const ω
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Real.continuous_cos.comp (by fun_prop)).intervalIntegrable a b),
      ite_eq_right hω, sub_div]

private lemma one_add_cos_sq (θ : ℝ) :
    (1 + Real.cos θ) ^ 2 =
      2 * (1 + Real.cos θ) - (1 / 2) * (1 + Real.cos (2 * θ - π)) := by
  have hcos : Real.cos (2 * θ - π) = -(2 * Real.cos θ ^ 2 - 1) := by
    rw [Real.cos_sub_pi, Real.cos_two_mul]
  rw [hcos]
  ring

private lemma raisedCosineSpectrum_eq_on_transition {Ts β ξ : ℝ}
    (hTs : 0 < Ts) (hβ₁ : β ≤ 1)
    (h1 : π * (1 - β) / Ts ≤ ξ) (h2 : ξ ≤ π * (1 + β) / Ts) :
    raisedCosineSpectrum Ts β ξ =
      (Ts / (2 * Real.sqrt (2 * π))) *
        (1 + Real.cos (Ts / (2 * β) * (ξ - π * (1 - β) / Ts))) := by
  have hσ₁_nonneg : 0 ≤ π * (1 - β) / Ts :=
    div_nonneg (mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hβ₁)) hTs.le
  have hξ_nonneg : 0 ≤ ξ := hσ₁_nonneg.trans h1
  rw [raisedCosineSpectrum_def]
  split_ifs with ha hb
  · have heq : ξ = π * (1 - β) / Ts := le_antisymm (abs_le.mp ha).2 h1
    rw [heq]
    simp only [sub_self, mul_zero, Real.cos_zero]
    ring
  · rw [abs_of_nonneg hξ_nonneg]
  · exfalso
    exact hb (abs_le.mpr ⟨by linarith, h2⟩)

private lemma raisedCosineSpectrum_sq_eq_sub {Ts β ξ : ℝ}
    (hTs : 0 < Ts) (hβ : 0 < β) (hβ₁ : β ≤ 1)
    (h1 : π * (1 - β) / Ts ≤ ξ) (h2 : ξ ≤ π * (1 + β) / Ts) :
    raisedCosineSpectrum Ts β ξ ^ 2 =
      (Ts / Real.sqrt (2 * π)) * raisedCosineSpectrum Ts β ξ -
        (Ts ^ 2 / (16 * π)) * (1 + Real.cos ((Ts / β) * (ξ - π / Ts))) := by
  rw [raisedCosineSpectrum_eq_on_transition hTs hβ₁ h1 h2]
  set θ : ℝ := Ts / (2 * β) * (ξ - π * (1 - β) / Ts)
  have hθ : 2 * θ - π = (Ts / β) * (ξ - π / Ts) := by
    dsimp [θ]
    field_simp [hTs.ne', hβ.ne']
    ring
  have hsq : (Ts / Real.sqrt (2 * π)) ^ 2 = Ts ^ 2 / (2 * π) := by
    rw [div_pow, Real.sq_sqrt (by positivity)]
  calc
    ((Ts / (2 * Real.sqrt (2 * π))) * (1 + Real.cos θ)) ^ 2
      = ((Ts / Real.sqrt (2 * π)) ^ 2 / 4) * (1 + Real.cos θ) ^ 2 := by ring
    _ = ((Ts / Real.sqrt (2 * π)) ^ 2 / 4) *
          (2 * (1 + Real.cos θ) - (1 / 2) * (1 + Real.cos (2 * θ - π))) := by
        rw [one_add_cos_sq]
    _ = (Ts / Real.sqrt (2 * π)) * ((Ts / (2 * Real.sqrt (2 * π))) * (1 + Real.cos θ)) -
          ((Ts / Real.sqrt (2 * π)) ^ 2 / 8) * (1 + Real.cos (2 * θ - π)) := by ring
    _ = (Ts / Real.sqrt (2 * π)) * ((Ts / (2 * Real.sqrt (2 * π))) * (1 + Real.cos θ)) -
          (Ts ^ 2 / (16 * π)) * (1 + Real.cos ((Ts / β) * (ξ - π / Ts))) := by
        rw [hsq, hθ]
        ring

private lemma tail_integral_pos {Ts β τ : ℝ}
    (hTs : 0 < Ts) (hβ : 0 < β) (hτ : 0 ≤ τ) :
    (Ts / (8 * π)) * ∫ ξ in (π * (1 - β) / Ts)..(π * (1 + β) / Ts),
        Real.cos (ξ * τ) * (1 + Real.cos ((Ts / β) * (ξ - π / Ts))) =
      if |τ| = Ts / β then
        (β / 8) * Real.cos (π / β)
      else
        (β / 4) * Approximation.normSinc (β * τ / Ts) * Real.cos (π * τ / Ts) /
          (1 - (β * τ / Ts) ^ 2) := by
  let a : ℝ := π * β / Ts
  let f : ℝ → ℝ := fun ξ ↦
    Real.cos (ξ * τ) * (1 + Real.cos ((Ts / β) * (ξ - π / Ts)))
  have hshift : ∫ ξ in (π * (1 - β) / Ts)..(π * (1 + β) / Ts), f ξ =
      ∫ u in (-a)..a, f (u + π / Ts) := by
    have hcomp := intervalIntegral.integral_comp_add_right (a := -a) (b := a) f (π / Ts)
    have hlow : -a + π / Ts = π * (1 - β) / Ts := by dsimp [a]; ring
    have hhigh : a + π / Ts = π * (1 + β) / Ts := by dsimp [a]; ring
    rw [hlow, hhigh] at hcomp
    exact hcomp.symm
  let g : ℝ → ℝ := fun u ↦ f (u + π / Ts)
  have hg_cont : Continuous g := by dsimp [g, f]; fun_prop
  have hcomp_neg : ∫ u in (-a)..0, g u = ∫ u in (0 : ℝ)..a, g (-u) := by
    have hc := (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := a) g).symm
    simp only [neg_zero] at hc
    exact hc
  have hsym : (fun u : ℝ ↦ g (-u) + g u) = fun u : ℝ ↦
      (2 * Real.cos (π * τ / Ts)) * (Real.cos (u * τ) * (1 + Real.cos ((Ts / β) * u))) := by
    ext u
    dsimp [g, f]
    have hu1 : (-u + π / Ts - π / Ts) = -u := by ring
    have hu2 : (u + π / Ts - π / Ts) = u := by ring
    rw [hu1, hu2, mul_neg, Real.cos_neg]
    have ha1 : (-u + π / Ts) * τ = π * τ / Ts - u * τ := by ring
    have ha2 : (u + π / Ts) * τ = π * τ / Ts + u * τ := by ring
    rw [ha1, ha2, Real.cos_sub, Real.cos_add]
    ring
  let γ : ℝ := Ts / β
  have hγ_pos : 0 < γ := by positivity
  have hprod : (fun u : ℝ ↦ Real.cos (u * τ) * (1 + Real.cos (γ * u))) = fun u : ℝ ↦
      Real.cos (τ * u + 0) +
        ((1 / 2) * Real.cos ((τ + γ) * u + 0) + (1 / 2) * Real.cos ((τ - γ) * u + 0)) := by
    ext u
    have h2 := Real.two_mul_cos_mul_cos (u * τ) (γ * u)
    have hadd : u * τ + γ * u = (τ + γ) * u + 0 := by ring
    have hsub : u * τ - γ * u = (τ - γ) * u + 0 := by ring
    rw [hadd, hsub] at h2
    simp only [add_zero] at h2 ⊢
    rw [mul_comm u τ] at h2 ⊢
    linarith
  have hc1 : IntervalIntegrable (fun u : ℝ ↦ Real.cos (τ * u + 0)) volume 0 a :=
    (Real.continuous_cos.comp (by fun_prop)).intervalIntegrable 0 a
  have hc2 : IntervalIntegrable (fun u : ℝ ↦ Real.cos ((τ + γ) * u + 0)) volume 0 a :=
    (Real.continuous_cos.comp (by fun_prop)).intervalIntegrable 0 a
  have hc3 : IntervalIntegrable (fun u : ℝ ↦ Real.cos ((τ - γ) * u + 0)) volume 0 a :=
    (Real.continuous_cos.comp (by fun_prop)).intervalIntegrable 0 a
  have hint_eq : (Ts / (8 * π)) * ∫ ξ in (π * (1 - β) / Ts)..(π * (1 + β) / Ts), f ξ =
      (Ts / (4 * π)) * Real.cos (π * τ / Ts) *
        ((if τ = 0 then (a - 0) * Real.cos 0
          else (Real.sin (τ * a + 0) - Real.sin (τ * 0 + 0)) / τ) +
         ((1 / 2) * (if τ + γ = 0 then (a - 0) * Real.cos 0
           else (Real.sin ((τ + γ) * a + 0) - Real.sin ((τ + γ) * 0 + 0)) / (τ + γ)) +
          (1 / 2) * (if τ - γ = 0 then (a - 0) * Real.cos 0
           else (Real.sin ((τ - γ) * a + 0) - Real.sin ((τ - γ) * 0 + 0)) / (τ - γ)))) := by
    rw [hshift]
    change (Ts / (8 * π)) * ∫ u in (-a)..a, g u = _
    have hg_neg : IntervalIntegrable (fun u : ℝ ↦ g (-u)) volume 0 a :=
      (hg_cont.comp continuous_neg).intervalIntegrable 0 a
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable (-a) 0) (hg_cont.intervalIntegrable 0 a),
      hcomp_neg,
      ← intervalIntegral.integral_add hg_neg (hg_cont.intervalIntegrable 0 a),
      hsym, intervalIntegral.integral_const_mul]
    change (Ts / (8 * π)) * ((2 * Real.cos (π * τ / Ts)) *
        ∫ u in (0 : ℝ)..a, Real.cos (u * τ) * (1 + Real.cos (γ * u))) = _
    rw [hprod, intervalIntegral.integral_add hc1 ((hc2.const_mul _).add (hc3.const_mul _)),
      intervalIntegral.integral_add (hc2.const_mul _) (hc3.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_cos_mul_add, integral_cos_mul_add, integral_cos_mul_add]
    ring
  rw [hint_eq]
  have hγa : γ * a = π := by
    dsimp [γ, a]
    field_simp [hTs.ne', hβ.ne']
  by_cases hτ0 : τ = 0
  · subst hτ0
    have hne : ¬ (|(0 : ℝ)| = Ts / β) := by
      rw [abs_zero]
      exact (div_pos hTs hβ).ne
    rw [ite_eq_right hne]
    have hgp : (0 : ℝ) + γ ≠ 0 := by linarith
    have hgm : (0 : ℝ) - γ ≠ 0 := by linarith
    rw [ite_eq_left rfl, ite_eq_right hgp, ite_eq_right hgm]
    simp only [sub_zero, Real.cos_zero, mul_one, mul_zero, add_zero, Real.sin_zero, zero_add,
      zero_sub, neg_mul, Real.sin_neg, zero_div, Approximation.normSinc_zero]
    rw [hγa, Real.sin_pi, neg_zero, zero_div, zero_div, mul_zero, add_zero, add_zero]
    dsimp [a]
    field_simp [hTs.ne', Real.pi_ne_zero]
    ring
  · have hτ_pos : 0 < τ := lt_of_le_of_ne hτ (Ne.symm hτ0)
    have htp_ne : τ + γ ≠ 0 := (add_pos hτ_pos hγ_pos).ne'
    by_cases hτγ : τ = γ
    · subst hτγ
      have heq : |γ| = Ts / β := abs_of_pos hγ_pos
      rw [ite_eq_left heq, ite_eq_right hτ0, ite_eq_right htp_ne, ite_eq_left (sub_self γ)]
      simp only [mul_zero, add_zero, Real.sin_zero, sub_zero, Real.cos_zero, mul_one]
      have h2γa : (γ + γ) * a = 2 * π := by
        rw [show (γ + γ) * a = 2 * (γ * a) by ring, hγa]
      have hcos_arg : π * γ / Ts = π / β := by
        dsimp [γ]
        field_simp [hTs.ne', hβ.ne']
      rw [hγa, h2γa, hcos_arg, Real.sin_pi, Real.sin_two_pi, zero_div, zero_div, mul_zero,
        zero_add]
      dsimp [γ, a]
      field_simp [hTs.ne', hβ.ne', Real.pi_ne_zero]
      ring
    · have htm_ne : τ - γ ≠ 0 := sub_ne_zero.mpr hτγ
      have hne : |τ| ≠ Ts / β := by
        rw [abs_of_pos hτ_pos]
        exact hτγ
      rw [ite_eq_right hne, ite_eq_right hτ0, ite_eq_right htp_ne, ite_eq_right htm_ne]
      simp only [mul_zero, add_zero, Real.sin_zero, sub_zero]
      have hsin_p : Real.sin ((τ + γ) * a) = -Real.sin (τ * a) := by
        rw [show (τ + γ) * a = τ * a + γ * a by ring, hγa, Real.sin_add_pi]
      have hsin_m : Real.sin ((τ - γ) * a) = -Real.sin (τ * a) := by
        rw [show (τ - γ) * a = τ * a - γ * a by ring, hγa, Real.sin_sub_pi]
      rw [hsin_p, hsin_m, Approximation.normSinc_of_ne_zero (by positivity)]
      have harg : π * (β * τ / Ts) = τ * a := by
        dsimp [a]
        ring
      rw [harg]
      have h1 : τ * β + Ts ≠ 0 := by positivity
      have h2 : τ * β - Ts ≠ 0 := by
        intro heq
        apply hτγ
        dsimp [γ]
        field_simp [hβ.ne']
        linarith
      have h3 : Ts ^ 2 - τ ^ 2 * β ^ 2 ≠ 0 := by
        have hfac : Ts ^ 2 - τ ^ 2 * β ^ 2 = -(τ * β + Ts) * (τ * β - Ts) := by ring
        rw [hfac]
        exact mul_ne_zero (neg_ne_zero.mpr h1) h2
      dsimp [γ, a]
      field_simp [hTs.ne', hβ.ne', Real.pi_ne_zero, hτ0, h1, h2, h3]
      ring

private lemma freq_integral_eq_raisedCosineAutocorr {Ts β : ℝ}
    (hTs : 0 < Ts) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (τ : ℝ) :
    (2 / Ts) * ∫ ξ in (0 : ℝ)..(π * (1 + β) / Ts),
      Real.cos (ξ * τ) * raisedCosineSpectrum Ts β ξ ^ 2 =
      raisedCosineAutocorr Ts β τ := by
  wlog hτ : 0 ≤ τ generalizing τ
  · have h := this (-τ) (by linarith)
    rw [raisedCosineAutocorr_neg] at h
    refine Eq.trans ?_ h
    congr 1
    refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
    rw [mul_neg, Real.cos_neg]
  rcases eq_or_lt_of_le hβ₀ with rfl | hβ
  · rw [raisedCosineAutocorr_beta_zero,
      ← bochnerFourierInv_raisedCosineSpectrum_real_eq hTs le_rfl hβ₁ τ]
    have hcongr : ∫ ξ in (0 : ℝ)..(π * (1 + 0) / Ts),
          Real.cos (ξ * τ) * raisedCosineSpectrum Ts 0 ξ ^ 2 =
        (Ts / Real.sqrt (2 * π)) * ∫ ξ in (0 : ℝ)..(π * (1 + 0) / Ts),
          Real.cos (ξ * τ) * raisedCosineSpectrum Ts 0 ξ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
      rw [Set.uIcc_of_le (by positivity)] at hξ
      have habs : |ξ| ≤ π * (1 - (0 : ℝ)) / Ts := by
        rw [abs_of_nonneg hξ.1]
        linarith [hξ.2]
      rw [raisedCosineSpectrum_def, ite_eq_left habs]
      ring
    rw [hcongr, ← mul_assoc,
      (show (2 / Ts) * (Ts / Real.sqrt (2 * π)) = 2 / Real.sqrt (2 * π) by
        field_simp [hTs.ne'])]
  · set σ₁ : ℝ := π * (1 - β) / Ts
    set σ₂ : ℝ := π * (1 + β) / Ts
    have hσ₁_nonneg : 0 ≤ σ₁ := div_nonneg (mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hβ₁)) hTs.le
    have hσ₁_le_σ₂ : σ₁ ≤ σ₂ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith) Real.pi_pos.le) hTs.le
    have hspec_sq_int : Integrable (fun ξ : ℝ ↦ raisedCosineSpectrum Ts β ξ ^ 2) volume :=
      (memLp_raisedCosineSpectrum hTs hβ.le).integrable_sq
    have hint1 :
        Integrable (fun ξ : ℝ ↦ Real.cos (ξ * τ) * raisedCosineSpectrum Ts β ξ) volume := by
      refine (integrable_raisedCosineSpectrum hTs hβ.le).mono
        ((Real.continuous_cos.comp (by fun_prop)).aestronglyMeasurable.mul
          (integrable_raisedCosineSpectrum hTs hβ.le).aestronglyMeasurable)
        (.of_forall fun ξ ↦ ?_)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (raisedCosineSpectrum_nonneg hTs ξ)]
      exact mul_le_of_le_one_left (raisedCosineSpectrum_nonneg hTs ξ)
        (Real.abs_cos_le_one _)
    have hint2 : Integrable
        (fun ξ : ℝ ↦ Real.cos (ξ * τ) * raisedCosineSpectrum Ts β ξ ^ 2) volume := by
      refine hspec_sq_int.mono'
        ((Real.continuous_cos.comp (by fun_prop)).aestronglyMeasurable.mul
          hspec_sq_int.aestronglyMeasurable)
        (.of_forall fun ξ ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (raisedCosineSpectrum Ts β ξ))]
      exact mul_le_of_le_one_left (sq_nonneg (raisedCosineSpectrum Ts β ξ))
        (Real.abs_cos_le_one _)
    have hleft : ∫ ξ in (0 : ℝ)..σ₁, Real.cos (ξ * τ) * raisedCosineSpectrum Ts β ξ ^ 2 =
        (Ts / Real.sqrt (2 * π)) *
          ∫ ξ in (0 : ℝ)..σ₁, Real.cos (ξ * τ) * raisedCosineSpectrum Ts β ξ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
      rw [Set.uIcc_of_le hσ₁_nonneg] at hξ
      have habs : |ξ| ≤ σ₁ := by rw [abs_of_nonneg hξ.1]; exact hξ.2
      rw [raisedCosineSpectrum_def, ite_eq_left habs]
      ring
    have hright : ∫ ξ in σ₁..σ₂, Real.cos (ξ * τ) * raisedCosineSpectrum Ts β ξ ^ 2 =
        (Ts / Real.sqrt (2 * π)) *
            (∫ ξ in σ₁..σ₂, Real.cos (ξ * τ) * raisedCosineSpectrum Ts β ξ) -
          (Ts ^ 2 / (16 * π)) *
            ∫ ξ in σ₁..σ₂, Real.cos (ξ * τ) * (1 + Real.cos ((Ts / β) * (ξ - π / Ts))) := by
      have hi1 : IntervalIntegrable
          (fun ξ : ℝ ↦ (Ts / Real.sqrt (2 * π)) *
            (Real.cos (ξ * τ) * raisedCosineSpectrum Ts β ξ)) volume σ₁ σ₂ :=
        (hint1.intervalIntegrable (a := σ₁) (b := σ₂)).const_mul _
      have hi2 : IntervalIntegrable
          (fun ξ : ℝ ↦ (Ts ^ 2 / (16 * π)) *
            (Real.cos (ξ * τ) * (1 + Real.cos ((Ts / β) * (ξ - π / Ts))))) volume σ₁ σ₂ :=
        ((Real.continuous_cos.comp (by fun_prop)).mul
          (continuous_const.add (Real.continuous_cos.comp (by fun_prop)))).intervalIntegrable
            σ₁ σ₂ |>.const_mul _
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub hi1 hi2]
      refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
      rw [Set.uIcc_of_le hσ₁_le_σ₂] at hξ
      rw [raisedCosineSpectrum_sq_eq_sub hTs hβ hβ₁ hξ.1 hξ.2]
      ring
    have hsplit : ∫ ξ in (0 : ℝ)..σ₂, Real.cos (ξ * τ) * raisedCosineSpectrum Ts β ξ ^ 2 =
        (Ts / Real.sqrt (2 * π)) *
            (∫ ξ in (0 : ℝ)..σ₂, Real.cos (ξ * τ) * raisedCosineSpectrum Ts β ξ) -
          (Ts ^ 2 / (16 * π)) *
            ∫ ξ in σ₁..σ₂, Real.cos (ξ * τ) * (1 + Real.cos ((Ts / β) * (ξ - π / Ts))) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
          (hint2.intervalIntegrable (a := 0) (b := σ₁))
          (hint2.intervalIntegrable (a := σ₁) (b := σ₂)),
        hleft, hright, ← add_sub_assoc, ← mul_add,
        intervalIntegral.integral_add_adjacent_intervals
          (hint1.intervalIntegrable (a := 0) (b := σ₁))
          (hint1.intervalIntegrable (a := σ₁) (b := σ₂))]
    rw [hsplit, mul_sub]
    have hterm1 : (2 / Ts) * ((Ts / Real.sqrt (2 * π)) *
        ∫ ξ in (0 : ℝ)..σ₂, Real.cos (ξ * τ) * raisedCosineSpectrum Ts β ξ) =
        raisedCosinePulse Ts β τ := by
      rw [← mul_assoc, (show (2 / Ts) * (Ts / Real.sqrt (2 * π)) = 2 / Real.sqrt (2 * π) by
        field_simp [hTs.ne'])]
      dsimp only [σ₂]
      exact bochnerFourierInv_raisedCosineSpectrum_real_eq hTs hβ.le hβ₁ τ
    have hterm2 : (2 / Ts) * ((Ts ^ 2 / (16 * π)) *
        ∫ ξ in σ₁..σ₂, Real.cos (ξ * τ) * (1 + Real.cos ((Ts / β) * (ξ - π / Ts)))) =
        if |τ| = Ts / β then
          (β / 8) * Real.cos (π / β)
        else
          (β / 4) * Approximation.normSinc (β * τ / Ts) * Real.cos (π * τ / Ts) /
            (1 - (β * τ / Ts) ^ 2) := by
      rw [← mul_assoc, (show (2 / Ts) * (Ts ^ 2 / (16 * π)) = Ts / (8 * π) by
        field_simp [hTs.ne']; ring)]
      exact tail_integral_pos hTs hβ hτ
    rw [hterm1, hterm2, raisedCosineAutocorr_def]
    simp only [hβ, true_and]

/-! ### 3. Main Plancherel Autocorrelation Theorem, Sharp Bound, and Continuity -/

/-- Lebesgue integrability of `t ↦ raisedCosinePulse Ts β t * raisedCosinePulse Ts β (t + τ)` on
`ℝ` for `0 < Ts`, `0 ≤ β ≤ 1`, and any lag `τ : ℝ`. -/
theorem integrable_raisedCosinePulse_mul_shift {Ts β : ℝ}
    (hTs : 0 < Ts) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (τ : ℝ) :
    MeasureTheory.Integrable
      (fun t : ℝ ↦ raisedCosinePulse Ts β t * raisedCosinePulse Ts β (t + τ)) :=
  (integrable_and_integral_raisedCosinePulse_mul_shift_aux hTs hβ₀ hβ₁ τ).1

/-- **Plancherel Autocorrelation Identity**: for `0 < Ts`, `0 ≤ β ≤ 1`, and every lag `τ : ℝ`,
`(1 / Ts) * ∫ t, raisedCosinePulse Ts β t * raisedCosinePulse Ts β (t + τ) =
  raisedCosineAutocorr Ts β τ`. -/
theorem integral_raisedCosinePulse_mul_shift {Ts β : ℝ}
    (hTs : 0 < Ts) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (τ : ℝ) :
    (1 / Ts) * ∫ t : ℝ, raisedCosinePulse Ts β t * raisedCosinePulse Ts β (t + τ) =
      raisedCosineAutocorr Ts β τ :=
  (integrable_and_integral_raisedCosinePulse_mul_shift_aux hTs hβ₀ hβ₁ τ).2.trans
    (freq_integral_eq_raisedCosineAutocorr hTs hβ₀ hβ₁ τ)

/-- Sharp uniform bound `|raisedCosineAutocorr Ts β τ| ≤ 1 - β / 4` for `0 < Ts`, `0 ≤ β ≤ 1`,
and all `τ : ℝ`. -/
theorem abs_raisedCosineAutocorr_le {Ts β : ℝ}
    (hTs : 0 < Ts) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (τ : ℝ) :
    |raisedCosineAutocorr Ts β τ| ≤ 1 - β / 4 := by
  let σ₂ : ℝ := π * (1 + β) / Ts
  have hσ₂_nonneg : 0 ≤ σ₂ := by positivity
  have hspec_int : Integrable (fun ξ : ℝ ↦ raisedCosineSpectrum Ts β ξ ^ 2) volume :=
    (memLp_raisedCosineSpectrum hTs hβ₀).integrable_sq
  have hf_int : Integrable
      (fun ξ : ℝ ↦ Real.cos (ξ * τ) * raisedCosineSpectrum Ts β ξ ^ 2) volume := by
    refine hspec_int.mono'
      ((Real.continuous_cos.comp (by fun_prop)).aestronglyMeasurable.mul
        hspec_int.aestronglyMeasurable)
      (.of_forall fun ξ ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (raisedCosineSpectrum Ts β ξ))]
    exact mul_le_of_le_one_left (sq_nonneg (raisedCosineSpectrum Ts β ξ))
      (Real.abs_cos_le_one _)
  rw [← freq_integral_eq_raisedCosineAutocorr hTs hβ₀ hβ₁ τ,
    abs_mul, abs_of_nonneg (by positivity)]
  calc
    (2 / Ts) * |∫ ξ in (0 : ℝ)..σ₂, Real.cos (ξ * τ) * raisedCosineSpectrum Ts β ξ ^ 2|
      ≤ (2 / Ts) * ∫ ξ in (0 : ℝ)..σ₂, |Real.cos (ξ * τ) * raisedCosineSpectrum Ts β ξ ^ 2| :=
        mul_le_mul_of_nonneg_left (intervalIntegral.abs_integral_le_integral_abs hσ₂_nonneg)
          (by positivity)
    _ ≤ (2 / Ts) * ∫ ξ in (0 : ℝ)..σ₂, raisedCosineSpectrum Ts β ξ ^ 2 := by
        refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on hσ₂_nonneg
          (hf_int.abs.intervalIntegrable (a := 0) (b := σ₂))
          (hspec_int.intervalIntegrable (a := 0) (b := σ₂))
          fun ξ _ ↦ ?_) (by positivity)
        rw [abs_mul, abs_of_nonneg (sq_nonneg (raisedCosineSpectrum Ts β ξ))]
        exact mul_le_of_le_one_left (sq_nonneg (raisedCosineSpectrum Ts β ξ))
          (Real.abs_cos_le_one _)
    _ = (2 / Ts) * ∫ ξ in (0 : ℝ)..σ₂, Real.cos (ξ * 0) * raisedCosineSpectrum Ts β ξ ^ 2 := by
        simp
    _ = raisedCosineAutocorr Ts β 0 :=
        freq_integral_eq_raisedCosineAutocorr hTs hβ₀ hβ₁ 0
    _ = 1 - β / 4 := raisedCosineAutocorr_zero hTs

/-- Continuity of `PaperLib.Fourier.raisedCosineAutocorr` on `ℝ` for `0 < Ts` and `0 ≤ β ≤ 1`. -/
theorem continuous_raisedCosineAutocorr {Ts β : ℝ}
    (hTs : 0 < Ts) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) :
    Continuous (raisedCosineAutocorr Ts β) := by
  let σ₂ : ℝ := π * (1 + β) / Ts
  have hσ₂_nonneg : 0 ≤ σ₂ := by positivity
  let F : ℝ → ℝ → ℝ := fun τ ξ ↦
    (Set.Ioc 0 σ₂).indicator (fun ξ ↦ Real.cos (ξ * τ) * raisedCosineSpectrum Ts β ξ ^ 2) ξ
  have hspec_int : Integrable (fun ξ : ℝ ↦ raisedCosineSpectrum Ts β ξ ^ 2) volume :=
    (memLp_raisedCosineSpectrum hTs hβ₀).integrable_sq
  have hF_meas : ∀ τ : ℝ, AEStronglyMeasurable (F τ) volume := fun τ ↦
    ((Real.continuous_cos.comp (by fun_prop)).aestronglyMeasurable.mul
      hspec_int.aestronglyMeasurable).indicator measurableSet_Ioc
  let bound : ℝ → ℝ := (Set.Ioc 0 σ₂).indicator (fun ξ ↦ raisedCosineSpectrum Ts β ξ ^ 2)
  have hbound_int : Integrable bound volume := hspec_int.indicator measurableSet_Ioc
  have hF_bound : ∀ τ : ℝ, ∀ᵐ ξ ∂volume, ‖F τ ξ‖ ≤ bound ξ := by
    intro τ
    refine .of_forall fun ξ ↦ ?_
    dsimp [F, bound]
    by_cases hξ : ξ ∈ Set.Ioc 0 σ₂
    · rw [Set.indicator_of_mem hξ, Set.indicator_of_mem hξ, abs_mul,
        abs_of_nonneg (sq_nonneg (raisedCosineSpectrum Ts β ξ))]
      exact mul_le_of_le_one_left (sq_nonneg (raisedCosineSpectrum Ts β ξ))
        (Real.abs_cos_le_one _)
    · simp [hξ]
  have hF_cont : ∀ᵐ ξ ∂volume, Continuous (fun τ : ℝ ↦ F τ ξ) := by
    refine .of_forall fun ξ ↦ ?_
    dsimp [F]
    by_cases hξ : ξ ∈ Set.Ioc 0 σ₂
    · simp only [Set.indicator_of_mem hξ]
      fun_prop
    · simp only [Set.indicator_of_notMem hξ]
      exact continuous_const
  have hint_cont : Continuous (fun τ : ℝ ↦ ∫ ξ : ℝ, F τ ξ) :=
    MeasureTheory.continuous_of_dominated hF_meas hF_bound hbound_int hF_cont
  have heq : raisedCosineAutocorr Ts β = fun τ : ℝ ↦ (2 / Ts) * ∫ ξ : ℝ, F τ ξ := by
    ext τ
    rw [← freq_integral_eq_raisedCosineAutocorr hTs hβ₀ hβ₁ τ,
      intervalIntegral.integral_of_le hσ₂_nonneg, ← integral_indicator measurableSet_Ioc]
  rw [heq]
  exact continuous_const.mul hint_cont

/-- Convergence `raisedCosineAutocorr Ts β τ → 1 - β / 4` as `τ → 0` for `0 < Ts` and
`0 ≤ β ≤ 1`. -/
theorem tendsto_raisedCosineAutocorr_zero {Ts β : ℝ}
    (hTs : 0 < Ts) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) :
    Filter.Tendsto (raisedCosineAutocorr Ts β) (nhds 0) (nhds (1 - β / 4)) := by
  have hcont : Filter.Tendsto (raisedCosineAutocorr Ts β) (nhds 0)
      (nhds (raisedCosineAutocorr Ts β 0)) :=
    (continuous_raisedCosineAutocorr hTs hβ₀ hβ₁).continuousAt.tendsto
  rwa [raisedCosineAutocorr_zero hTs] at hcont

end PaperLib.Fourier
