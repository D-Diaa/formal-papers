module

public import PaperLib.Analysis.NonlinearKineticDecoupling.LocalWeights

import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Distribution.SchwartzSpace.Convolution
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Fourier.ChangeOfVariables

/-!
# Local $L^2$ Orthogonality and Scale-1 Local Bernstein Inequality

This module establishes two core spatial-localization estimates for polynomial-weighted $L^q$
averages `weightedAvgLp` of frequency-localized Schwartz functions:
- `weightedAvgLp_two_sum_le_orthog`: local $L^2$ orthogonality without weight-exponent loss for
  $4\rho^{1/2}$-separated $\rho$-paraboloid caps at spatial scale $r \ge \rho^{-1/2}$;
- `weightedAvgLp_bernstein_le`: scale-1 local Bernstein inequality relating `weightedAvgLp p r₁ E₁`
  to `weightedAvgLp 2 r E` for $p \ge 2$ and $1 \le r₁ \le r$.
-/

@[expose] public section

open MeasureTheory Filter Complex ContinuousLinearMap FourierTransform
open scoped ENNReal NNReal SchwartzMap Convolution RealInnerProductSpace Real ContDiff

namespace MeasureTheory

section LocalOrthogonalityAndBernstein

/-- Construct a Schwartz function `ψ₀` on `ℝ^d` whose Fourier transform is supported in
`closedBall 0 (1 / 2)` and which is bounded below by `c₀ > 0` on `closedBall 0 1`. -/
lemma exists_freqCompact_spatialLower (d : ℕ) :
    ∃ (ψ₀ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (c₀ : ℝ), 0 < c₀ ∧
      tsupport ((𝓕 ψ₀ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
          EuclideanSpace ℝ (Fin d) → ℂ) ⊆ Metric.closedBall 0 (1 / 2) ∧
      ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, c₀ ≤ ‖ψ₀ z‖ := by
  let g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := capKernel0 d
  have hg0 : 0 < ‖g 0‖ := by
    have hval : g 0 = ∫ ξ : EuclideanSpace ℝ (Fin d), ((capBumpFun0 d ξ : ℝ) : ℂ) := by
      have h0 : g 0 = 𝓕⁻ (capBump0 d : EuclideanSpace ℝ (Fin d) → ℂ) 0 := by
        change (𝓕⁻ (capBump0 d) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) 0 = _
        rw [SchwartzMap.fourierInv_coe]
      rw [h0, Real.fourierInv_eq]
      simp [capBump0_apply]
    have hreal : g 0 = ((∫ ξ : EuclideanSpace ℝ (Fin d), capBumpFun0 d ξ : ℝ) : ℂ) := by
      rw [hval]
      exact integral_ofReal (f := fun ξ : EuclideanSpace ℝ (Fin d) ↦ capBumpFun0 d ξ)
    rw [hreal, Complex.norm_real]
    have hint_pos : 0 < ∫ ξ : EuclideanSpace ℝ (Fin d), capBumpFun0 d ξ := by
      have hint : Integrable (capBumpFun0 d) volume :=
        (capBumpFun0 d).continuous.integrable_of_hasCompactSupport (capBumpFun0 d).hasCompactSupport
      have hpos_ball : 0 < volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (3 / 8)) :=
        ENNReal.toReal_pos
          (Metric.measure_closedBall_pos volume 0 (by norm_num)).ne'
          measure_closedBall_lt_top.ne
      have hle : volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (3 / 8)) ≤
          ∫ ξ : EuclideanSpace ℝ (Fin d), capBumpFun0 d ξ := by
        calc volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (3 / 8))
            = ∫ _ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (3 / 8), (1 : ℝ) := by
              rw [setIntegral_const, smul_eq_mul, mul_one]
          _ ≤ ∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (3 / 8), capBumpFun0 d ξ := by
              refine setIntegral_mono_on (integrableOn_const measure_closedBall_lt_top.ne)
                hint.integrableOn measurableSet_closedBall fun ξ hξ ↦ ?_
              have h1 := (capBumpFun0 d).one_of_mem_closedBall
                (show ξ ∈ Metric.closedBall 0 (capBumpFun0 d).rIn from hξ)
              linarith
          _ ≤ ∫ ξ : EuclideanSpace ℝ (Fin d), capBumpFun0 d ξ :=
              setIntegral_le_integral hint (ae_of_all _ fun ξ ↦ (capBumpFun0 d).nonneg)
      linarith
    rw [Real.norm_of_nonneg hint_pos.le]
    exact hint_pos
  have hcont : ContinuousAt (fun x ↦ ‖g x‖) 0 := g.continuous.norm.continuousAt
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨η, hη_pos, hη⟩ := hcont (‖g 0‖ / 2) (by linarith)
  let a : ℝ := min 1 (η / 2)
  have ha_pos : 0 < a := lt_min zero_lt_one (by linarith)
  have ha_le1 : a ≤ 1 := min_le_left _ _
  have ha_lt_η : a < η := (min_le_right _ _).trans_lt (by linarith)
  let e : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 a ha_pos.ne')
  let ψ₀ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e g
  refine ⟨ψ₀, ‖g 0‖ / 2, by linarith, ?_, ?_⟩
  · have hF : ((𝓕 ψ₀ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) : EuclideanSpace ℝ (Fin d) → ℂ) =
        fun ξ ↦ (|((e : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)).det)|⁻¹ : ℝ) •
          capBump0 d (a⁻¹ • ξ) := by
      ext ξ
      have h1 := ContinuousLinearEquiv.fourier_comp e (g : EuclideanSpace ℝ (Fin d) → ℂ)
      have h2 : (𝓕 (ψ₀ : EuclideanSpace ℝ (Fin d) → ℂ)) ξ =
          (𝓕 ((g : EuclideanSpace ℝ (Fin d) → ℂ) ∘ e)) ξ := rfl
      rw [SchwartzMap.fourier_coe, h2, h1]
      have hadj : ContinuousLinearMap.adjoint (e.symm : EuclideanSpace ℝ (Fin d) →L[ℝ]
          EuclideanSpace ℝ (Fin d)) ξ = a⁻¹ • ξ := by
        refine ext_inner_right ℝ fun y ↦ ?_
        rw [ContinuousLinearMap.adjoint_inner_left]
        change ⟪ξ, a⁻¹ • y⟫ = ⟪a⁻¹ • ξ, y⟫
        rw [inner_smul_right, inner_smul_left, RCLike.conj_to_real, real_inner_comm]
      have hfg : 𝓕 (g : EuclideanSpace ℝ (Fin d) → ℂ) =
          (capBump0 d : EuclideanSpace ℝ (Fin d) → ℂ) := by
        ext ζ
        rw [← SchwartzMap.fourier_coe]
        change (𝓕 (𝓕⁻ (capBump0 d))) ζ = capBump0 d ζ
        rw [FourierInvPair.fourier_fourierInv_eq]
      simp [hadj, hfg]
    rw [hF]
    refine closure_minimal (fun ξ hξ ↦ ?_) Metric.isClosed_closedBall
    rw [Function.mem_support] at hξ
    have hne : capBump0 d (a⁻¹ • ξ) ≠ 0 := fun h0 ↦ hξ (by simp [h0])
    have hmem : a⁻¹ • ξ ∈ tsupport (capBumpFun0 d) := by
      refine subset_tsupport _ ?_
      rw [Function.mem_support]
      intro h0
      exact hne (by simp [capBump0_apply, h0])
    rw [(capBumpFun0 d).tsupport_eq] at hmem
    rw [Metric.mem_closedBall, dist_zero_right] at hmem ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ha_pos] at hmem
    have hnorm : ‖ξ‖ ≤ a * (1 / 2) := by
      calc ‖ξ‖ = a * (a⁻¹ * ‖ξ‖) := by field_simp [ha_pos.ne']
        _ ≤ a * (1 / 2) := by
          gcongr
          have h7 : a⁻¹ * ‖ξ‖ ≤ 7 / 16 := hmem
          linarith
    nlinarith
  · intro z hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    have hdist : dist (a • z) 0 < η := by
      rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos ha_pos]
      calc a * ‖z‖ ≤ a * 1 := by gcongr
        _ = a := mul_one a
        _ < η := ha_lt_η
    have hdiff := hη hdist
    rw [Real.dist_eq, abs_lt] at hdiff
    change ‖g 0‖ / 2 ≤ ‖g (a • z)‖
    linarith

/-- Frequency-localization containment for the pointwise product `smulLeftCLM ℂ φ f` in the
initial `(d - 1)` coordinates. -/
lemma tsupport_fourier_smulLeftCLM_init_subset {d : ℕ} {ρ₁ ρ₂ : ℝ}
    (c : EuclideanSpace ℝ (Fin (d - 1))) (φ f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (hφ : tsupport ((𝓕 φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
        EuclideanSpace ℝ (Fin d) → ℂ) ⊆ Metric.closedBall 0 ρ₁)
    (hf : tsupport ((𝓕 f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
        EuclideanSpace ℝ (Fin d) → ℂ) ⊆ {ζ | ‖euclidInit ζ - c‖ ≤ ρ₂}) :
    tsupport ((𝓕 (SchwartzMap.smulLeftCLM ℂ (φ : EuclideanSpace ℝ (Fin d) → ℂ) f) :
        𝓢(EuclideanSpace ℝ (Fin d), ℂ)) : EuclideanSpace ℝ (Fin d) → ℂ) ⊆
      {ζ | ‖euclidInit ζ - c‖ ≤ ρ₁ + ρ₂} := by
  have hcl : IsClosed {ζ : EuclideanSpace ℝ (Fin d) | ‖euclidInit ζ - c‖ ≤ ρ₁ + ρ₂} := by
    have hinit : Continuous (euclidInit : EuclideanSpace ℝ (Fin d) →
        EuclideanSpace ℝ (Fin (d - 1))) :=
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ PiLp.continuous_apply 2 _ _)
    exact isClosed_le (continuous_norm.comp (hinit.sub continuous_const)) continuous_const
  refine closure_minimal (fun ξ hξ ↦ ?_) hcl
  rw [Function.mem_support] at hξ
  by_contra hnot
  change ¬ ‖euclidInit ξ - c‖ ≤ ρ₁ + ρ₂ at hnot
  rw [not_le] at hnot
  apply hξ
  rw [SchwartzMap.fourier_smulLeftCLM_apply]
  refine integral_eq_zero_of_ae (ae_of_all _ fun t ↦ ?_)
  by_cases ht : ‖t‖ ≤ ρ₁
  · have hnorm_init : ‖euclidInit t‖ ≤ ‖t‖ := by
      by_cases hd : 0 < d
      · exact norm_euclidInit_le hd t
      · have hd0 : d = 0 := by omega
        subst hd0
        have h0 : euclidInit t = 0 := by ext i; exact Fin.elim0 i
        rw [h0, norm_zero]
        exact norm_nonneg _
    have ht_init : ‖euclidInit t‖ ≤ ρ₁ := hnorm_init.trans ht
    have hsub : ρ₂ < ‖euclidInit (ξ - t) - c‖ := by
      have htri : ‖euclidInit ξ - c‖ ≤ ‖euclidInit (ξ - t) - c‖ + ‖euclidInit t‖ := by
        have heq : euclidInit ξ - c = (euclidInit (ξ - t) - c) + euclidInit t := by
          rw [euclidInit_sub]; abel
        rw [heq]; exact norm_add_le _ _
      linarith
    have hfz : ((𝓕 f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
        EuclideanSpace ℝ (Fin d) → ℂ) (ξ - t) = 0 := by
      by_contra hne
      have hmem := hf (subset_tsupport _ hne)
      exact hsub.not_ge hmem
    simp [hfz]
  · have hφz : ((𝓕 φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
        EuclideanSpace ℝ (Fin d) → ℂ) t = 0 := by
      by_contra hne
      have hmem := hφ (subset_tsupport _ hne)
      rw [Metric.mem_closedBall, dist_zero_right] at hmem
      exact ht hmem
    simp [hφz]

lemma hasTemperateGrowth_fourierChar_inner {d : ℕ} (ζ : EuclideanSpace ℝ (Fin d)) :
    Function.HasTemperateGrowth (fun x : EuclideanSpace ℝ (Fin d) ↦ (𝐞 ⟪x, ζ⟫ : ℂ)) := by
  have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦ (𝐞 ⟪x, ζ⟫ : ℂ)) =
      (fun t : ℝ ↦ Complex.exp (t * Complex.I)) ∘ (fun x : EuclideanSpace ℝ (Fin d) ↦
        2 * π * ⟪x, ζ⟫) := by
    ext x
    simp [Real.fourierChar_apply, mul_assoc]
  rw [heq]
  exact Complex.hasTemperateGrowth_exp_mul_I.comp (by fun_prop)

lemma exists_schwartz_poly_decay {d : ℕ} (g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (E : ℝ) :
    ∃ C > (0 : ℝ), ∀ u : EuclideanSpace ℝ (Fin d), ‖g u‖ ≤ C * (1 + ‖u‖) ^ (-E) := by
  let M : ℕ := Nat.ceil E
  obtain ⟨C₀, hC₀⟩ := g.decay' 0 0
  obtain ⟨CM, hCM⟩ := g.decay' M 0
  let B : ℝ := max 1 (max C₀ CM)
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨2 ^ M * B, by positivity, fun u ↦ ?_⟩
  have h0 : ‖g u‖ ≤ B := by
    have := hC₀ u
    simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at this
    exact this.trans ((le_max_left _ _).trans (le_max_right _ _))
  have hM : ‖u‖ ^ M * ‖g u‖ ≤ B := by
    have := hCM u
    simp only [norm_iteratedFDeriv_zero] at this
    exact this.trans ((le_max_right _ _).trans (le_max_right _ _))
  have h1 : (1 + ‖u‖) ^ M * ‖g u‖ ≤ 2 ^ M * B := by
    by_cases hu : ‖u‖ ≤ 1
    · gcongr; linarith
    · have hu' : 1 < ‖u‖ := not_le.mp hu
      have h2 : (1 + ‖u‖) ^ M ≤ (2 * ‖u‖) ^ M := by gcongr; linarith
      calc (1 + ‖u‖) ^ M * ‖g u‖
          ≤ (2 * ‖u‖) ^ M * ‖g u‖ := by gcongr
        _ = 2 ^ M * (‖u‖ ^ M * ‖g u‖) := by rw [mul_pow]; ring
        _ ≤ 2 ^ M * B := by gcongr
  have h2 : ‖g u‖ ≤ (2 ^ M * B) * (1 + ‖u‖) ^ (-(M : ℝ)) := by
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv,
      le_div_iff₀ (by positivity), mul_comm]
    exact h1
  exact h2.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg u])
      (neg_le_neg (Nat.le_ceil E)))
    (by positivity))

/-- **Local $L^2$ orthogonality without weight-exponent loss**: at scale $r \ge \rho^{-1/2}$,
a sum of Schwartz functions supported in $4\rho^{1/2}$-separated $\rho$-paraboloid caps satisfies
$A_{2, r, E}(\sum f_c)(x) \le C_{d, E} (\sum A_{2, r, E}(f_c)(x)^2)^{1/2}$. -/
theorem weightedAvgLp_two_sum_le_orthog {d : ℕ} {E : ℝ} (hE : (d : ℝ) < E) :
    ∃ C > (0 : ℝ), ∀ {ρ r : ℝ}, 0 < ρ → ρ ^ (-(1 / 2 : ℝ)) ≤ r →
      ∀ (S : Finset (EuclideanSpace ℝ (Fin (d - 1)))),
        (∀ c₁ ∈ S, ∀ c₂ ∈ S, c₁ ≠ c₂ → 4 * ρ ^ (1 / 2 : ℝ) ≤ ‖c₁ - c₂‖) →
        ∀ (f : EuclideanSpace ℝ (Fin (d - 1)) → 𝓢(EuclideanSpace ℝ (Fin d), ℂ)),
          (∀ c ∈ S, tsupport ((𝓕 (f c) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
              EuclideanSpace ℝ (Fin d) → ℂ) ⊆ paraboloidBallCap d c ρ) →
          ∀ x : EuclideanSpace ℝ (Fin d),
            weightedAvgLp 2 r E (fun y ↦ ∑ c ∈ S, f c y) x ≤
              ENNReal.ofReal C *
                finsetL2Norm S (fun c ↦ weightedAvgLp 2 r E (f c) x) := by
  obtain ⟨ψ₀, c₀, hc₀_pos, hψ_supp, hψ_low⟩ := exists_freqCompact_spatialLower d
  have hE_nn : 0 ≤ E := le_trans (Nat.cast_nonneg d) hE.le
  obtain ⟨Cdec, hCdec_pos, hCdec⟩ := exists_schwartz_poly_decay ψ₀ (E / 2)
  have hψ_decay : ∀ u : EuclideanSpace ℝ (Fin d),
      ‖ψ₀ u‖ ^ 2 ≤ Cdec ^ 2 * (1 + ‖u‖) ^ (-E) := fun u ↦ by
    calc ‖ψ₀ u‖ ^ 2
        ≤ (Cdec * (1 + ‖u‖) ^ (-(E / 2))) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hCdec u) 2
      _ = Cdec ^ 2 * ((1 + ‖u‖) ^ (-(E / 2))) ^ 2 := by rw [mul_pow]
      _ = Cdec ^ 2 * (1 + ‖u‖) ^ (-E) := by
          rw [← Real.rpow_natCast ((1 + ‖u‖) ^ (-(E / 2))) 2, ← Real.rpow_mul (by positivity)]
          congr 2; ring
  let B1 : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal
  have hB1_pos : 0 < B1 :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne'
      measure_ball_lt_top.ne
  have hB1_eq : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) = ENNReal.ofReal B1 :=
    (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm
  have hMass_fin : polyWeightMass d E ≠ (∞ : ℝ≥0∞) := polyWeightMass_ne_top hE
  let Mass : ℝ := (polyWeightMass d E).toReal
  have hMass_pos : 0 < Mass := ENNReal.toReal_pos (polyWeightMass_pos d E).ne' hMass_fin
  have hMass_eq : polyWeightMass d E = ENNReal.ofReal Mass :=
    (ENNReal.ofReal_toReal hMass_fin).symm
  let Csq : ℝ := (Cdec ^ 2 * 2 ^ (E + 1) * Mass) / (c₀ ^ 2 * 2 ^ (-E) * B1)
  have hCsq_pos : 0 < Csq := by positivity
  refine ⟨Csq ^ (1 / 2 : ℝ), by positivity, fun {ρ r} hρ hr S hsep f hf x ↦ ?_⟩
  have hr_pos : 0 < r := lt_of_lt_of_le (Real.rpow_pos_of_pos hρ _) hr
  -- Step 1: Scaled window `ψ_r(y) = ψ₀(r⁻¹ • y)` has `tsupport (𝓕 ψ_r) ⊆ closedBall 0 (1 / (2r))`.
  let e : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 r⁻¹ (inv_ne_zero hr_pos.ne'))
  let ψ_r : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e ψ₀
  have hψ_r_supp : tsupport ((𝓕 ψ_r : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
      EuclideanSpace ℝ (Fin d) → ℂ) ⊆ Metric.closedBall 0 (1 / (2 * r)) := by
    have hF : ((𝓕 ψ_r : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) : EuclideanSpace ℝ (Fin d) → ℂ) =
        fun ξ ↦ (|((e : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)).det)|⁻¹ : ℝ) •
          (𝓕 ψ₀ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (r • ξ) := by
      ext ξ
      have h1 := ContinuousLinearEquiv.fourier_comp e (ψ₀ : EuclideanSpace ℝ (Fin d) → ℂ)
      have h2 : (𝓕 (ψ_r : EuclideanSpace ℝ (Fin d) → ℂ)) ξ =
          (𝓕 ((ψ₀ : EuclideanSpace ℝ (Fin d) → ℂ) ∘ e)) ξ := rfl
      rw [SchwartzMap.fourier_coe, h2, h1]
      have hadj : ContinuousLinearMap.adjoint (e.symm : EuclideanSpace ℝ (Fin d) →L[ℝ]
          EuclideanSpace ℝ (Fin d)) ξ = r • ξ := by
        refine ext_inner_right ℝ fun y ↦ ?_
        rw [ContinuousLinearMap.adjoint_inner_left]
        change ⟪ξ, (r⁻¹)⁻¹ • y⟫ = ⟪r • ξ, y⟫
        rw [inv_inv, inner_smul_right, inner_smul_left, RCLike.conj_to_real, real_inner_comm]
      simp [hadj, SchwartzMap.fourier_coe]
    rw [hF]
    refine closure_minimal (fun ξ hξ ↦ ?_) Metric.isClosed_closedBall
    rw [Function.mem_support] at hξ
    have hne : (𝓕 ψ₀ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (r • ξ) ≠ 0 :=
      fun h0 ↦ hξ (by simp [h0])
    have hmem := hψ_supp (subset_tsupport _ hne)
    rw [Metric.mem_closedBall, dist_zero_right] at hmem ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos] at hmem
    rw [le_div_iff₀ (by positivity)]
    linarith
  -- Step 2: For each `z`, `φz(y) = ψ₀(r⁻¹ • (y - z))` is Schwartz with the same Fourier support.
  have hφ_ortho : ∀ z : EuclideanSpace ℝ (Fin d),
      ∫⁻ y, ‖ψ₀ (r⁻¹ • (y - z))‖ₑ ^ (2 : ℝ) * ‖∑ c ∈ S, f c y‖ₑ ^ (2 : ℝ) =
        ∑ c ∈ S, ∫⁻ y, ‖ψ₀ (r⁻¹ • (y - z))‖ₑ ^ (2 : ℝ) * ‖f c y‖ₑ ^ (2 : ℝ) := by
    intro z
    let φz : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
      𝓕⁻ (SchwartzMap.smulLeftCLM ℂ (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (𝐞 ⟪ξ, -z⟫ : ℂ))
        (𝓕 ψ_r))
    have hφz_eval : ∀ y, φz y = ψ₀ (r⁻¹ • (y - z)) := by
      intro y
      have h1 : φz y = 𝓕⁻ (fun ξ : EuclideanSpace ℝ (Fin d) ↦
          (𝐞 ⟪ξ, -z⟫ : ℂ) * (𝓕 ψ_r : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) ξ) y := by
        dsimp only [φz]
        rw [SchwartzMap.fourierInv_coe]
        refine congrFun (congrArg 𝓕⁻ (funext fun ξ ↦ ?_)) y
        rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_fourierChar_inner (-z)),
          smul_eq_mul]
      rw [h1, Real.fourierInv_eq]
      have h2 : (∫ v : EuclideanSpace ℝ (Fin d),
          𝐞 ⟪v, y⟫ • ((𝐞 ⟪v, -z⟫ : ℂ) * (𝓕 ψ_r : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) v)) =
          𝓕⁻ ((𝓕 ψ_r : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) : EuclideanSpace ℝ (Fin d) → ℂ) (y - z) := by
        rw [Real.fourierInv_eq]
        refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
        simp only [Circle.smul_def, smul_eq_mul, ← mul_assoc, ← Circle.coe_mul,
          ← AddChar.map_add_eq_mul, inner_neg_right, ← sub_eq_add_neg, ← inner_sub_right]
      rw [h2, ← SchwartzMap.fourierInv_coe, FourierPair.fourierInv_fourier_eq]
      rfl
    have hφz_supp : tsupport ((𝓕 φz : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
        EuclideanSpace ℝ (Fin d) → ℂ) ⊆ Metric.closedBall 0 (1 / (2 * r)) := by
      have hF : ((𝓕 φz : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) : EuclideanSpace ℝ (Fin d) → ℂ) =
          fun ξ ↦ (𝐞 ⟪ξ, -z⟫ : ℂ) * (𝓕 ψ_r : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) ξ := by
        ext ξ
        dsimp only [φz]
        rw [FourierInvPair.fourier_fourierInv_eq,
          SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_fourierChar_inner (-z)),
          smul_eq_mul]
      rw [hF]
      exact (closure_minimal (fun ξ hξ ↦ subset_tsupport _ (right_ne_zero_of_mul hξ))
        (isClosed_tsupport _)).trans hψ_r_supp
    let g : EuclideanSpace ℝ (Fin (d - 1)) → 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
      fun c ↦ SchwartzMap.smulLeftCLM ℂ (φz : EuclideanSpace ℝ (Fin d) → ℂ) (f c)
    have hdisj : ∀ c₁ ∈ S, ∀ c₂ ∈ S, c₁ ≠ c₂ →
        Disjoint (tsupport ((𝓕 (g c₁) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
            EuclideanSpace ℝ (Fin d) → ℂ))
          (tsupport ((𝓕 (g c₂) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
            EuclideanSpace ℝ (Fin d) → ℂ)) := by
      intro c₁ hc₁ c₂ hc₂ hne
      have hsub : ∀ c ∈ S, tsupport ((𝓕 (g c) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
          EuclideanSpace ℝ (Fin d) → ℂ) ⊆
          {ζ | ‖euclidInit ζ - c‖ ≤ 1 / (2 * r) + ρ ^ (1 / 2 : ℝ)} := fun c hc ↦
        tsupport_fourier_smulLeftCLM_init_subset c φz (f c) hφz_supp
          ((hf c hc).trans fun ζ hζ ↦ hζ.1)
      rw [Set.disjoint_left]
      intro ζ h1 h2
      have hm1 : ‖euclidInit ζ - c₁‖ ≤ 1 / (2 * r) + ρ ^ (1 / 2 : ℝ) := hsub c₁ hc₁ h1
      have hm2 : ‖euclidInit ζ - c₂‖ ≤ 1 / (2 * r) + ρ ^ (1 / 2 : ℝ) := hsub c₂ hc₂ h2
      have hinv : 1 / r ≤ ρ ^ (1 / 2 : ℝ) := by
        rw [one_div, show ρ ^ (1 / 2 : ℝ) = (ρ ^ (-(1 / 2 : ℝ)))⁻¹ by
          rw [Real.rpow_neg hρ.le, inv_inv]]
        exact inv_anti₀ (Real.rpow_pos_of_pos hρ _) hr
      have htri : ‖c₁ - c₂‖ ≤ ‖euclidInit ζ - c₁‖ + ‖euclidInit ζ - c₂‖ := by
        have heq : c₁ - c₂ = -(euclidInit ζ - c₁) + (euclidInit ζ - c₂) := by abel
        rw [heq]; simpa only [norm_neg] using norm_add_le (-(euclidInit ζ - c₁)) (euclidInit ζ - c₂)
      have hsp := hsep c₁ hc₁ c₂ hc₂ hne
      have hρ_pos : 0 < ρ ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hρ _
      linarith [show 1 / (2 * r) = (1 / r) / 2 by ring]
    have horth := congrArg (· ^ (2 : ℝ)) (eLpNorm_sum_two_eq_finsetL2Norm S g hdisj)
    have hL : eLpNorm (fun y ↦ ∑ c ∈ S, g c y) 2 volume ^ (2 : ℝ) =
        ∫⁻ y, ‖ψ₀ (r⁻¹ • (y - z))‖ₑ ^ (2 : ℝ) * ‖∑ c ∈ S, f c y‖ₑ ^ (2 : ℝ) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        (Finset.aestronglyMeasurable_fun_sum S fun c _ ↦ (g c).continuous.aestronglyMeasurable),
        ENNReal.toReal_ofNat, ← ENNReal.rpow_mul, one_div_mul_cancel two_ne_zero, ENNReal.rpow_one]
      refine lintegral_congr fun y ↦ ?_
      have hsum : ∑ c ∈ S, g c y = ψ₀ (r⁻¹ • (y - z)) * ∑ c ∈ S, f c y := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        dsimp only [g]
        rw [SchwartzMap.smulLeftCLM_apply_apply φz.hasTemperateGrowth, smul_eq_mul, hφz_eval]
      rw [hsum, eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ zero_le_two]
    have hR : finsetL2Norm S (fun c ↦ eLpNorm (g c : EuclideanSpace ℝ (Fin d) → ℂ) 2 volume) ^
          (2 : ℝ) =
        ∑ c ∈ S, ∫⁻ y, ‖ψ₀ (r⁻¹ • (y - z))‖ₑ ^ (2 : ℝ) * ‖f c y‖ₑ ^ (2 : ℝ) := by
      simp only [finsetL2Norm_def]
      rw [← ENNReal.rpow_mul, one_div_mul_cancel two_ne_zero, ENNReal.rpow_one]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [← ENNReal.rpow_natCast, show ((2 : ℕ) : ℝ) = 2 by norm_num,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
          (g c).continuous.aestronglyMeasurable,
        ENNReal.toReal_ofNat, ← ENNReal.rpow_mul, one_div_mul_cancel two_ne_zero, ENNReal.rpow_one]
      refine lintegral_congr fun y ↦ ?_
      have hev : g c y = ψ₀ (r⁻¹ • (y - z)) * f c y := by
        dsimp only [g]
        rw [SchwartzMap.smulLeftCLM_apply_apply φz.hasTemperateGrowth, smul_eq_mul, hφz_eval]
      rw [hev, eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ zero_le_two]
    rw [← hL, ← hR]
    exact horth
  -- Step 3: Integrate `hφ_ortho` against `polyWeight r E (z - x)` via Tonelli and compare `G`.
  let G : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun y ↦
    ∫⁻ z, ENNReal.ofReal (polyWeight r E (z - x)) * ‖ψ₀ (r⁻¹ • (y - z))‖ₑ ^ (2 : ℝ)
  have hG_low : ∀ y : EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal (c₀ ^ 2 * 2 ^ (-E) * B1 * r ^ (d : ℝ)) *
          ENNReal.ofReal (polyWeight r E (y - x)) ≤ G y := by
    intro y
    have hball_vol : volume (Metric.closedBall y r) =
        ENNReal.ofReal (r ^ (d : ℝ)) * ENNReal.ofReal B1 := by
      rw [Measure.addHaar_closedBall volume y hr_pos.le, finrank_euclideanSpace_fin,
        Real.rpow_natCast, hB1_eq]
    calc ENNReal.ofReal (c₀ ^ 2 * 2 ^ (-E) * B1 * r ^ (d : ℝ)) *
            ENNReal.ofReal (polyWeight r E (y - x))
        = ENNReal.ofReal (c₀ ^ 2 * 2 ^ (-E) * polyWeight r E (y - x)) *
            volume (Metric.closedBall y r) := by
          rw [hball_vol, ← mul_assoc,
            ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (polyWeight_nonneg hr_pos E _)),
            ← ENNReal.ofReal_mul
              (mul_nonneg (mul_nonneg (by positivity) (polyWeight_nonneg hr_pos E _))
                (by positivity))]
          congr 1; ring
      _ = ∫⁻ _ in Metric.closedBall y r,
            ENNReal.ofReal (c₀ ^ 2 * 2 ^ (-E) * polyWeight r E (y - x)) := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ z in Metric.closedBall y r,
            ENNReal.ofReal (polyWeight r E (z - x)) * ‖ψ₀ (r⁻¹ • (y - z))‖ₑ ^ (2 : ℝ) := by
          refine setLIntegral_mono' measurableSet_closedBall fun z hz ↦ ?_
          rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] at hz
          have hball_u : r⁻¹ • (y - z) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
            rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
              abs_of_pos hr_pos, inv_mul_le_iff₀ hr_pos, mul_one]
            exact hz
          have hψ_z : ENNReal.ofReal (c₀ ^ 2) ≤ ‖ψ₀ (r⁻¹ • (y - z))‖ₑ ^ (2 : ℝ) := by
            rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two,
              Real.rpow_two]
            exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hc₀_pos.le (hψ_low _ hball_u) 2)
          have hpeetre : 2 ^ (-E) * polyWeight r E (y - x) ≤ polyWeight r E (z - x) := by
            have hp := polyWeight_peetre hr_pos hE_nn (y - x) (z - x)
            have hsub_eq : (y - x) - (z - x) = y - z := by abel
            rw [hsub_eq] at hp
            have h1 : (1 + ‖y - z‖ / r) ^ E ≤ 2 ^ E := by
              refine Real.rpow_le_rpow (by positivity) ?_ hE_nn
              have : ‖y - z‖ / r ≤ 1 := (div_le_one hr_pos).mpr hz
              linarith
            have h2 : polyWeight r E (y - x) ≤ 2 ^ E * polyWeight r E (z - x) :=
              hp.trans (mul_le_mul_of_nonneg_right h1 (polyWeight_nonneg hr_pos E _))
            rw [Real.rpow_neg zero_le_two, inv_mul_le_iff₀ (by positivity)]
            exact h2
          calc ENNReal.ofReal (c₀ ^ 2 * 2 ^ (-E) * polyWeight r E (y - x))
              = ENNReal.ofReal (2 ^ (-E) * polyWeight r E (y - x)) * ENNReal.ofReal (c₀ ^ 2) := by
                rw [← ENNReal.ofReal_mul
                  (mul_nonneg (by positivity) (polyWeight_nonneg hr_pos E _))]
                congr 1; ring
            _ ≤ ENNReal.ofReal (polyWeight r E (z - x)) * ‖ψ₀ (r⁻¹ • (y - z))‖ₑ ^ (2 : ℝ) :=
                mul_le_mul' (ENNReal.ofReal_le_ofReal hpeetre) hψ_z
      _ ≤ G y := setLIntegral_le_lintegral _ _
  have hG_up : ∀ y : EuclideanSpace ℝ (Fin d),
      G y ≤ ENNReal.ofReal (Cdec ^ 2 * 2 ^ (E + 1) * Mass * r ^ (d : ℝ)) *
        ENNReal.ofReal (polyWeight r E (y - x)) := by
    intro y
    have hpt : ∀ z : EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (polyWeight r E (z - x)) * ‖ψ₀ (r⁻¹ • (y - z))‖ₑ ^ (2 : ℝ) ≤
          ENNReal.ofReal (Cdec ^ 2 * r ^ (d : ℝ)) *
            (ENNReal.ofReal (polyWeight r E (x - z)) *
              ENNReal.ofReal (polyWeight r E (z - y))) := fun z ↦ by
      have hnorm : ‖ψ₀ (r⁻¹ • (y - z))‖ₑ ^ (2 : ℝ) ≤
          ENNReal.ofReal (Cdec ^ 2 * r ^ (d : ℝ)) * ENNReal.ofReal (polyWeight r E (z - y)) := by
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two,
          Real.rpow_two, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hd1 := hψ_decay (r⁻¹ • (y - z))
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr_pos, inv_mul_eq_div,
          norm_sub_rev] at hd1
        have hpw : r ^ (d : ℝ) * polyWeight r E (z - y) = (1 + ‖z - y‖ / r) ^ (-E) := by
          simp only [polyWeight_apply]
          rw [← mul_assoc, ← Real.rpow_add hr_pos, add_neg_cancel, Real.rpow_zero, one_mul]
        calc ‖ψ₀ (r⁻¹ • (y - z))‖ ^ 2
            ≤ Cdec ^ 2 * (1 + ‖z - y‖ / r) ^ (-E) := hd1
          _ = Cdec ^ 2 * (r ^ (d : ℝ) * polyWeight r E (z - y)) := by rw [hpw]
          _ = Cdec ^ 2 * r ^ (d : ℝ) * polyWeight r E (z - y) := by ring
      have hsym : polyWeight r E (z - x) = polyWeight r E (x - z) := by
        rw [← polyWeight_neg, neg_sub]
      rw [hsym]
      calc ENNReal.ofReal (polyWeight r E (x - z)) * ‖ψ₀ (r⁻¹ • (y - z))‖ₑ ^ (2 : ℝ)
          ≤ ENNReal.ofReal (polyWeight r E (x - z)) *
              (ENNReal.ofReal (Cdec ^ 2 * r ^ (d : ℝ)) *
                ENNReal.ofReal (polyWeight r E (z - y))) := by gcongr
        _ = ENNReal.ofReal (Cdec ^ 2 * r ^ (d : ℝ)) *
              (ENNReal.ofReal (polyWeight r E (x - z)) *
                ENNReal.ofReal (polyWeight r E (z - y))) := by ring
    have hmeas_p : Measurable fun z : EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (polyWeight r E (x - z)) * ENNReal.ofReal (polyWeight r E (z - y)) :=
      (((continuous_polyWeight hr_pos E).comp (continuous_const.sub continuous_id)
        ).measurable.ennreal_ofReal).mul
      (((continuous_polyWeight hr_pos E).comp (continuous_id.sub continuous_const)
        ).measurable.ennreal_ofReal)
    calc G y
        ≤ ∫⁻ z, ENNReal.ofReal (Cdec ^ 2 * r ^ (d : ℝ)) *
            (ENNReal.ofReal (polyWeight r E (x - z)) *
              ENNReal.ofReal (polyWeight r E (z - y))) := lintegral_mono hpt
      _ = ENNReal.ofReal (Cdec ^ 2 * r ^ (d : ℝ)) *
            ∫⁻ z, ENNReal.ofReal (polyWeight r E (x - z)) *
              ENNReal.ofReal (polyWeight r E (z - y)) :=
          lintegral_const_mul _ hmeas_p
      _ ≤ ENNReal.ofReal (Cdec ^ 2 * r ^ (d : ℝ)) *
            (ENNReal.ofReal (2 ^ (E + 1)) * polyWeightMass d E *
              ENNReal.ofReal (polyWeight r E (x - y))) := by
          gcongr; exact lintegral_polyWeight_mul_polyWeight hr_pos hE_nn x y
      _ = ENNReal.ofReal (Cdec ^ 2 * 2 ^ (E + 1) * Mass * r ^ (d : ℝ)) *
            ENNReal.ofReal (polyWeight r E (y - x)) := by
          have hsym : polyWeight r E (x - y) = polyWeight r E (y - x) := by
            rw [← polyWeight_neg, neg_sub]
          rw [hsym, hMass_eq, ← mul_assoc, ← mul_assoc,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 2; ring
  have htonelli : ∀ h : EuclideanSpace ℝ (Fin d) → ℂ, Continuous h →
      ∫⁻ y, G y * ‖h y‖ₑ ^ (2 : ℝ) =
        ∫⁻ z, ENNReal.ofReal (polyWeight r E (z - x)) *
          ∫⁻ y, ‖ψ₀ (r⁻¹ • (y - z))‖ₑ ^ (2 : ℝ) * ‖h y‖ₑ ^ (2 : ℝ) := by
    intro h hh
    have hjoint : Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (polyWeight r E (p.2 - x)) * ‖ψ₀ (r⁻¹ • (p.1 - p.2))‖ₑ ^ (2 : ℝ) *
          ‖h p.1‖ₑ ^ (2 : ℝ) := by
      have hm1 : Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ENNReal.ofReal (polyWeight r E (p.2 - x)) :=
        ((continuous_polyWeight hr_pos E).comp (continuous_snd.sub continuous_const)
          ).measurable.ennreal_ofReal
      have hm2 : Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ‖ψ₀ (r⁻¹ • (p.1 - p.2))‖ₑ ^ (2 : ℝ) :=
        ((ψ₀.continuous.comp ((continuous_const_smul r⁻¹).comp
          (continuous_fst.sub continuous_snd))).eNorm.measurable).pow_const (2 : ℝ)
      have hm3 : Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ‖h p.1‖ₑ ^ (2 : ℝ) :=
        ((hh.comp continuous_fst).eNorm.measurable).pow_const (2 : ℝ)
      exact (hm1.mul hm2).mul hm3
    have hL1 : ∫⁻ y, G y * ‖h y‖ₑ ^ (2 : ℝ) =
        ∫⁻ y, ∫⁻ z, ENNReal.ofReal (polyWeight r E (z - x)) *
          ‖ψ₀ (r⁻¹ • (y - z))‖ₑ ^ (2 : ℝ) * ‖h y‖ₑ ^ (2 : ℝ) := by
      refine lintegral_congr fun y ↦ ?_
      dsimp only [G]
      have hmy : Measurable fun z : EuclideanSpace ℝ (Fin d) ↦
          ENNReal.ofReal (polyWeight r E (z - x)) * ‖ψ₀ (r⁻¹ • (y - z))‖ₑ ^ (2 : ℝ) :=
        (((continuous_polyWeight hr_pos E).comp
          (continuous_id.sub continuous_const)).measurable.ennreal_ofReal).mul
          ((ψ₀.continuous.comp ((continuous_const_smul r⁻¹).comp
            (continuous_const.sub continuous_id))).eNorm.measurable.pow_const (2 : ℝ))
      rw [← lintegral_mul_const _ hmy]
    rw [hL1, lintegral_lintegral_swap hjoint.aemeasurable]
    refine lintegral_congr fun z ↦ ?_
    simp_rw [mul_assoc]
    exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have hsum_cont : Continuous (fun y ↦ ∑ c ∈ S, f c y) := by
    clear hsep hf hφ_ortho
    induction S using Finset.cons_induction with
    | empty => simpa using continuous_const
    | cons a s ha ih =>
      simp only [Finset.sum_cons]
      exact (f a).continuous.add ih
  let low : ℝ := c₀ ^ 2 * 2 ^ (-E) * B1 * r ^ (d : ℝ)
  have hlow_pos : 0 < low := by positivity
  have hsq_ineq : ENNReal.ofReal low * weightedAvgLp 2 r E (fun y ↦ ∑ c ∈ S, f c y) x ^ (2 : ℝ) ≤
      ENNReal.ofReal low * (ENNReal.ofReal Csq *
        ∑ c ∈ S, weightedAvgLp 2 r E (f c) x ^ 2) := by
    have hup_eq : Cdec ^ 2 * 2 ^ (E + 1) * Mass * r ^ (d : ℝ) = low * Csq := by
      dsimp only [low, Csq]
      field_simp [hc₀_pos.ne', hB1_pos.ne', show (2 : ℝ) ^ (-E) ≠ 0 by positivity]
    calc ENNReal.ofReal low * weightedAvgLp 2 r E (fun y ↦ ∑ c ∈ S, f c y) x ^ (2 : ℝ)
        = ∫⁻ y, ENNReal.ofReal low * ENNReal.ofReal (polyWeight r E (y - x)) *
            ‖∑ c ∈ S, f c y‖ₑ ^ (2 : ℝ) := by
          rw [weightedAvgLp_rpow_eq zero_lt_two,
            ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          simp_rw [mul_assoc]
      _ ≤ ∫⁻ y, G y * ‖∑ c ∈ S, f c y‖ₑ ^ (2 : ℝ) :=
          lintegral_mono fun y ↦ by gcongr; exact hG_low y
      _ = ∫⁻ z, ENNReal.ofReal (polyWeight r E (z - x)) *
            ∫⁻ y, ‖ψ₀ (r⁻¹ • (y - z))‖ₑ ^ (2 : ℝ) * ‖∑ c ∈ S, f c y‖ₑ ^ (2 : ℝ) :=
          htonelli _ hsum_cont
      _ = ∫⁻ z, ENNReal.ofReal (polyWeight r E (z - x)) *
            ∑ c ∈ S, ∫⁻ y, ‖ψ₀ (r⁻¹ • (y - z))‖ₑ ^ (2 : ℝ) * ‖f c y‖ₑ ^ (2 : ℝ) := by
          refine lintegral_congr fun z ↦ by rw [hφ_ortho z]
      _ = ∑ c ∈ S, ∫⁻ z, ENNReal.ofReal (polyWeight r E (z - x)) *
            ∫⁻ y, ‖ψ₀ (r⁻¹ • (y - z))‖ₑ ^ (2 : ℝ) * ‖f c y‖ₑ ^ (2 : ℝ) := by
          simp_rw [Finset.mul_sum]
          refine lintegral_finsetSum S fun c _ ↦ ?_
          refine (((continuous_polyWeight hr_pos E).comp
            (continuous_id.sub continuous_const)).measurable.ennreal_ofReal).mul ?_
          have hj : Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
              ‖ψ₀ (r⁻¹ • (p.2 - p.1))‖ₑ ^ (2 : ℝ) * ‖f c p.2‖ₑ ^ (2 : ℝ) :=
            ((ψ₀.continuous.comp ((continuous_const_smul r⁻¹).comp
              (continuous_snd.sub continuous_fst))).eNorm.measurable.pow_const (2 : ℝ)).mul
            (((f c).continuous.comp continuous_snd).eNorm.measurable.pow_const (2 : ℝ))
          exact hj.lintegral_prod_right'
      _ = ∑ c ∈ S, ∫⁻ y, G y * ‖f c y‖ₑ ^ (2 : ℝ) :=
          Finset.sum_congr rfl fun c _ ↦ (htonelli _ (f c).continuous).symm
      _ ≤ ∑ c ∈ S, ∫⁻ y, ENNReal.ofReal (low * Csq) *
            ENNReal.ofReal (polyWeight r E (y - x)) * ‖f c y‖ₑ ^ (2 : ℝ) := by
          refine Finset.sum_le_sum fun c _ ↦ lintegral_mono fun y ↦ ?_
          rw [← hup_eq]; gcongr; exact hG_up y
      _ = ENNReal.ofReal low * (ENNReal.ofReal Csq *
            ∑ c ∈ S, weightedAvgLp 2 r E (f c) x ^ 2) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hlow_pos.le, Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [← ENNReal.rpow_natCast, show ((2 : ℕ) : ℝ) = 2 by norm_num,
            weightedAvgLp_rpow_eq zero_lt_two,
            ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          simp_rw [mul_assoc]
  have hcancel := (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hlow_pos).ne'
    ENNReal.ofReal_ne_top).mp hsq_ineq
  calc weightedAvgLp 2 r E (fun y ↦ ∑ c ∈ S, f c y) x
      = (weightedAvgLp 2 r E (fun y ↦ ∑ c ∈ S, f c y) x ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
        rw [← ENNReal.rpow_mul]; norm_num
    _ ≤ (ENNReal.ofReal Csq * ∑ c ∈ S, weightedAvgLp 2 r E (f c) x ^ 2) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow hcancel (by norm_num)
    _ = ENNReal.ofReal (Csq ^ (1 / 2 : ℝ)) *
          finsetL2Norm S (fun c ↦ weightedAvgLp 2 r E (f c) x) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
          ENNReal.ofReal_rpow_of_nonneg hCsq_pos.le (by norm_num)]
        rfl

/-- **Scale-1 local Bernstein inequality**: for any Schwartz function `f` with Fourier support in
`closedBall 0 R`, and scales `1 ≤ r₁ ≤ r`, we can upgrade `A_{2, r, E}(f)(x₀)` to
`A_{p, r₁, E₁}(f)(x₀)` at cost `C * r ^ (d / 2)` whenever `E > d` and `E₁ > d + p * E / 2`. -/
theorem weightedAvgLp_bernstein_le {d : ℕ} {R p E E₁ : ℝ} (hR : 0 < R) (hp : 2 ≤ p)
    (hE : (d : ℝ) < E) (hE₁ : (d : ℝ) + p * E / 2 < E₁) :
    ∃ C > (0 : ℝ), ∀ {r₁ r : ℝ}, 1 ≤ r₁ → r₁ ≤ r →
      ∀ (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)),
        tsupport ((𝓕 f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
          EuclideanSpace ℝ (Fin d) → ℂ) ⊆ Metric.closedBall 0 R →
        ∀ x₀ : EuclideanSpace ℝ (Fin d),
          weightedAvgLp p r₁ E₁ f x₀ ≤
            ENNReal.ofReal (C * r ^ ((d : ℝ) / 2)) * weightedAvgLp 2 r E f x₀ := by
  have hp0 : 0 < p := by linarith
  have hE_nn : 0 ≤ E := le_trans (Nat.cast_nonneg d) hE.le
  -- Construct a Schwartz multiplier `φR` equal to `1` on `closedBall 0 R`.
  let s : ℝ := 3 / (8 * R)
  have hs_pos : 0 < s := by positivity
  let e : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 s hs_pos.ne')
  let φR : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e (capBump0 d)
  let KR : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := 𝓕⁻ φR
  have hφR_one : ∀ ξ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R, φR ξ = 1 := by
    intro ξ hξ
    rw [Metric.mem_closedBall, dist_zero_right] at hξ
    change capBump0 d (s • ξ) = 1
    rw [capBump0_apply]
    have hnorm : ‖s • ξ‖ ≤ 3 / 8 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos]
      calc s * ‖ξ‖ ≤ s * R := by gcongr
        _ = 3 / 8 := by dsimp only [s]; field_simp [hR.ne']
    have h1 := (capBumpFun0 d).one_of_mem_closedBall
      (show s • ξ ∈ Metric.closedBall 0 (capBumpFun0 d).rIn by
        rw [Metric.mem_closedBall, dist_zero_right]; exact hnorm)
    simp [h1]
  let decExp : ℝ := ((d : ℝ) + 1) / 2 + E / 2
  obtain ⟨CK, hCK_pos, hCK⟩ := exists_schwartz_poly_decay KR decExp
  have hMd1_fin : polyWeightMass d ((d : ℝ) + 1) ≠ (∞ : ℝ≥0∞) :=
    polyWeightMass_ne_top (by linarith)
  let Md1 : ℝ := (polyWeightMass d ((d : ℝ) + 1)).toReal
  have hMd1_pos : 0 < Md1 := ENNReal.toReal_pos (polyWeightMass_pos d _).ne' hMd1_fin
  have hMd1_eq : polyWeightMass d ((d : ℝ) + 1) = ENNReal.ofReal Md1 :=
    (ENNReal.ofReal_toReal hMd1_fin).symm
  let Erem : ℝ := E₁ - p * E / 2
  have hErem : (d : ℝ) < Erem := by dsimp only [Erem]; linarith
  have hMrem_fin : polyWeightMass d Erem ≠ (∞ : ℝ≥0∞) := polyWeightMass_ne_top hErem
  let Mrem : ℝ := (polyWeightMass d Erem).toReal
  have hMrem_pos : 0 < Mrem := ENNReal.toReal_pos (polyWeightMass_pos d Erem).ne' hMrem_fin
  have hMrem_eq : polyWeightMass d Erem = ENNReal.ofReal Mrem :=
    (ENNReal.ofReal_toReal hMrem_fin).symm
  let C : ℝ := Mrem ^ (1 / p) * (CK * Md1 ^ (1 / 2 : ℝ))
  refine ⟨C, by positivity, fun {r₁ r} hr₁ hr f hf x₀ ↦ ?_⟩
  have hr₁_pos : 0 < r₁ := by linarith
  have hr_pos : 0 < r := by linarith
  have hr_ge1 : 1 ≤ r := hr₁.trans hr
  -- Step 1: `f = KR ⋆ f` since `φR = 1` on `tsupport (𝓕 f)`.
  have hconv : ∀ y, f y = (⇑KR ⋆[lsmul ℂ ℂ, volume] ⇑f) y := by
    have hmul : SchwartzMap.fourierMultiplierCLM ℂ (φR : EuclideanSpace ℝ (Fin d) → ℂ) f = f := by
      rw [SchwartzMap.fourierMultiplierCLM_apply]
      have hsmul : SchwartzMap.smulLeftCLM ℂ (φR : EuclideanSpace ℝ (Fin d) → ℂ) (𝓕 f) = 𝓕 f := by
        ext ξ
        rw [SchwartzMap.smulLeftCLM_apply_apply φR.hasTemperateGrowth, smul_eq_mul]
        by_cases h0 : (𝓕 f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) ξ = 0
        · simp [h0]
        · rw [hφR_one ξ (hf (subset_tsupport _ h0)), one_mul]
      rw [hsmul, FourierPair.fourierInv_fourier_eq]
    intro y
    have h1 := congrArg (fun g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) ↦ g y) hmul.symm
    rw [SchwartzMap.fourierMultiplierCLM_eq_convolution, SchwartzMap.convolution_apply] at h1
    exact h1
  -- Step 2: Pointwise bound on `‖f y‖ₑ` in terms of `weightedAvgLp 2 r E f x₀`.
  have hpt : ∀ y : EuclideanSpace ℝ (Fin d),
      ‖f y‖ₑ ≤ ENNReal.ofReal (CK * Md1 ^ (1 / 2 : ℝ) * r ^ ((d : ℝ) / 2)) *
        ENNReal.ofReal ((1 + ‖y - x₀‖ / r) ^ (E / 2)) * weightedAvgLp 2 r E f x₀ := by
    intro y
    have h1 : ‖f y‖ₑ ≤ ∫⁻ z, ‖KR (y - z)‖ₑ * ‖f z‖ₑ := by
      rw [hconv y, MeasureTheory.convolution_def]
      calc ‖∫ z, KR z * f (y - z)‖ₑ
          ≤ ∫⁻ z, ‖KR z * f (y - z)‖ₑ := eNorm_integral_le_lintegral_eNorm _
        _ = ∫⁻ z, ‖KR (y - z)‖ₑ * ‖f z‖ₑ := by
            have hsub := lintegral_sub_left_eq_self (μ := volume)
              (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖KR z * f (y - z)‖ₑ) y
            rw [← hsub]
            refine lintegral_congr fun z ↦ by rw [sub_sub_cancel, eNorm_mul]
    have h2 : ∀ z, ‖KR (y - z)‖ₑ * ‖f z‖ₑ ≤
        ENNReal.ofReal CK *
          (ENNReal.ofReal ((1 + ‖y - z‖) ^ (-(((d : ℝ) + 1) / 2))) *
            (ENNReal.ofReal ((1 + ‖y - z‖) ^ (-(E / 2))) * ‖f z‖ₑ)) := fun z ↦ by
      rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hCK_pos.le,
        ← ENNReal.ofReal_mul (by positivity)]
      gcongr
      rw [← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [mul_assoc, ← Real.rpow_add (by positivity)]
      have := hCK (y - z)
      simpa only [decExp, neg_add] using this
    have hconj : (2 : ℝ).HolderConjugate 2 := by rw [Real.holderConjugate_iff]; norm_num
    have ha_meas : AEMeasurable (fun z : EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal ((1 + ‖y - z‖) ^ (-(((d : ℝ) + 1) / 2)))) volume :=
      (Continuous.rpow_const (continuous_const.add (continuous_const.sub continuous_id).norm)
        fun z ↦ Or.inl (by dsimp; linarith [norm_nonneg (y - z)])
      ).measurable.ennreal_ofReal.aemeasurable
    have hb_meas : AEMeasurable (fun z : EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal ((1 + ‖y - z‖) ^ (-(E / 2))) * ‖f z‖ₑ) volume :=
      ((Continuous.rpow_const (continuous_const.add (continuous_const.sub continuous_id).norm)
        fun z ↦ Or.inl (by dsimp; linarith [norm_nonneg (y - z)])
      ).measurable.ennreal_ofReal.mul f.continuous.eNorm.measurable).aemeasurable
    have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj ha_meas hb_meas
    have hIntA : (∫⁻ z, ENNReal.ofReal ((1 + ‖y - z‖) ^ (-(((d : ℝ) + 1) / 2))) ^ (2 : ℝ)) ^
        (1 / 2 : ℝ) = ENNReal.ofReal (Md1 ^ (1 / 2 : ℝ)) := by
      have hsq : ∀ z : EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal ((1 + ‖y - z‖) ^ (-(((d : ℝ) + 1) / 2))) ^ (2 : ℝ) =
            ENNReal.ofReal (polyWeight 1 ((d : ℝ) + 1) (y - z)) := fun z ↦ by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) zero_le_two,
          ← Real.rpow_mul (by positivity)]
        simp only [polyWeight_apply, Real.one_rpow, one_mul, div_one]
        congr 2; ring
      simp_rw [hsq]
      rw [lintegral_polyWeight_sub_left zero_lt_one ((d : ℝ) + 1) y, hMd1_eq,
        ENNReal.ofReal_rpow_of_nonneg hMd1_pos.le (by norm_num)]
    have hIntB : (∫⁻ z, (ENNReal.ofReal ((1 + ‖y - z‖) ^ (-(E / 2))) * ‖f z‖ₑ) ^ (2 : ℝ)) ^
        (1 / 2 : ℝ) ≤
        ENNReal.ofReal (r ^ ((d : ℝ) / 2)) * ENNReal.ofReal ((1 + ‖y - x₀‖ / r) ^ (E / 2)) *
          weightedAvgLp 2 r E f x₀ := by
      have hbd : ∀ z : EuclideanSpace ℝ (Fin d),
          (ENNReal.ofReal ((1 + ‖y - z‖) ^ (-(E / 2))) * ‖f z‖ₑ) ^ (2 : ℝ) ≤
            ENNReal.ofReal (r ^ (d : ℝ) * (1 + ‖y - x₀‖ / r) ^ E) *
              (ENNReal.ofReal (polyWeight r E (z - x₀)) * ‖f z‖ₑ ^ (2 : ℝ)) := fun z ↦ by
        rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two,
          ENNReal.ofReal_rpow_of_nonneg (by positivity) zero_le_two,
          ← Real.rpow_mul (by positivity), ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        gcongr
        have hexp : -(E / 2) * 2 = -E := by ring
        rw [hexp]
        have hscale : (1 + ‖y - z‖) ^ (-E) ≤ r ^ (d : ℝ) * polyWeight r E (z - y) := by
          simp only [polyWeight_apply]
          rw [← mul_assoc, ← Real.rpow_add hr_pos, add_neg_cancel, Real.rpow_zero, one_mul,
            norm_sub_rev]
          refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
          have : ‖z - y‖ / r ≤ ‖z - y‖ := div_le_self (norm_nonneg _) hr_ge1
          linarith
        have hpeet := polyWeight_peetre hr_pos hE_nn (z - y) (z - x₀)
        have hsub : ‖(z - y) - (z - x₀)‖ = ‖y - x₀‖ := by
          rw [show (z - y) - (z - x₀) = -(y - x₀) by abel, norm_neg]
        rw [hsub] at hpeet
        calc (1 + ‖y - z‖) ^ (-E)
            ≤ r ^ (d : ℝ) * polyWeight r E (z - y) := hscale
          _ ≤ r ^ (d : ℝ) * ((1 + ‖y - x₀‖ / r) ^ E * polyWeight r E (z - x₀)) := by gcongr
          _ = r ^ (d : ℝ) * (1 + ‖y - x₀‖ / r) ^ E * polyWeight r E (z - x₀) := by ring
      calc (∫⁻ z, (ENNReal.ofReal ((1 + ‖y - z‖) ^ (-(E / 2))) * ‖f z‖ₑ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
          ≤ (∫⁻ z, ENNReal.ofReal (r ^ (d : ℝ) * (1 + ‖y - x₀‖ / r) ^ E) *
              (ENNReal.ofReal (polyWeight r E (z - x₀)) * ‖f z‖ₑ ^ (2 : ℝ))) ^ (1 / 2 : ℝ) :=
            ENNReal.rpow_le_rpow (lintegral_mono hbd) (by norm_num)
        _ = (ENNReal.ofReal (r ^ (d : ℝ) * (1 + ‖y - x₀‖ / r) ^ E) *
              ∫⁻ z, ENNReal.ofReal (polyWeight r E (z - x₀)) * ‖f z‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        _ = ENNReal.ofReal (r ^ ((d : ℝ) / 2)) * ENNReal.ofReal ((1 + ‖y - x₀‖ / r) ^ (E / 2)) *
              weightedAvgLp 2 r E f x₀ := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
              ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
              Real.mul_rpow (by positivity) (by positivity),
              ← Real.rpow_mul hr_pos.le, ← Real.rpow_mul (by positivity),
              ENNReal.ofReal_mul (by positivity)]
            simp only [mul_one_div]; rfl
    calc ‖f y‖ₑ
        ≤ ∫⁻ z, ‖KR (y - z)‖ₑ * ‖f z‖ₑ := h1
      _ ≤ ∫⁻ z, ENNReal.ofReal CK *
            (ENNReal.ofReal ((1 + ‖y - z‖) ^ (-(((d : ℝ) + 1) / 2))) *
              (ENNReal.ofReal ((1 + ‖y - z‖) ^ (-(E / 2))) * ‖f z‖ₑ)) := lintegral_mono h2
      _ = ENNReal.ofReal CK *
            ∫⁻ z, ENNReal.ofReal ((1 + ‖y - z‖) ^ (-(((d : ℝ) + 1) / 2))) *
              (ENNReal.ofReal ((1 + ‖y - z‖) ^ (-(E / 2))) * ‖f z‖ₑ) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal CK *
            ((∫⁻ z, ENNReal.ofReal ((1 + ‖y - z‖) ^ (-(((d : ℝ) + 1) / 2))) ^ (2 : ℝ)) ^
              (1 / 2 : ℝ) *
              (∫⁻ z, (ENNReal.ofReal ((1 + ‖y - z‖) ^ (-(E / 2))) * ‖f z‖ₑ) ^ (2 : ℝ)) ^
                (1 / 2 : ℝ)) := by gcongr; exact hcs
      _ ≤ ENNReal.ofReal CK *
            (ENNReal.ofReal (Md1 ^ (1 / 2 : ℝ)) *
              (ENNReal.ofReal (r ^ ((d : ℝ) / 2)) *
                ENNReal.ofReal ((1 + ‖y - x₀‖ / r) ^ (E / 2)) * weightedAvgLp 2 r E f x₀)) := by
          rw [hIntA]; gcongr
      _ = ENNReal.ofReal (CK * Md1 ^ (1 / 2 : ℝ) * r ^ ((d : ℝ) / 2)) *
            ENNReal.ofReal ((1 + ‖y - x₀‖ / r) ^ (E / 2)) * weightedAvgLp 2 r E f x₀ := by
          rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hCK_pos.le,
            ← ENNReal.ofReal_mul (by positivity)]
  -- Step 3: Integrate the `p`-th power against `polyWeight r₁ E₁ (y - x₀)` using `r₁ ≤ r`.
  let K0 : ℝ≥0∞ := ENNReal.ofReal (CK * Md1 ^ (1 / 2 : ℝ) * r ^ ((d : ℝ) / 2)) *
    weightedAvgLp 2 r E f x₀
  have hint_bd : ∫⁻ y, ENNReal.ofReal (polyWeight r₁ E₁ (y - x₀)) * ‖f y‖ₑ ^ p ≤
      K0 ^ p * polyWeightMass d Erem := by
    have hpt_p : ∀ y : EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (polyWeight r₁ E₁ (y - x₀)) * ‖f y‖ₑ ^ p ≤
          K0 ^ p * ENNReal.ofReal (polyWeight r₁ Erem (y - x₀)) := fun y ↦ by
      have hp1 : ‖f y‖ₑ ^ p ≤ K0 ^ p * ENNReal.ofReal ((1 + ‖y - x₀‖ / r) ^ (p * E / 2)) := by
        calc ‖f y‖ₑ ^ p
            ≤ (K0 * ENNReal.ofReal ((1 + ‖y - x₀‖ / r) ^ (E / 2))) ^ p := by
              refine ENNReal.rpow_le_rpow ?_ hp0.le
              have := hpt y
              dsimp only [K0]
              calc ‖f y‖ₑ ≤ _ := this
                _ = ENNReal.ofReal (CK * Md1 ^ (1 / 2 : ℝ) * r ^ ((d : ℝ) / 2)) *
                      weightedAvgLp 2 r E f x₀ *
                      ENNReal.ofReal ((1 + ‖y - x₀‖ / r) ^ (E / 2)) := by ring
          _ = K0 ^ p * ENNReal.ofReal ((1 + ‖y - x₀‖ / r) ^ (E / 2)) ^ p :=
              ENNReal.mul_rpow_of_nonneg _ _ hp0.le
          _ = K0 ^ p * ENNReal.ofReal ((1 + ‖y - x₀‖ / r) ^ (p * E / 2)) := by
              rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le,
                ← Real.rpow_mul (by positivity)]
              congr 3; ring
      calc ENNReal.ofReal (polyWeight r₁ E₁ (y - x₀)) * ‖f y‖ₑ ^ p
          ≤ ENNReal.ofReal (polyWeight r₁ E₁ (y - x₀)) *
              (K0 ^ p * ENNReal.ofReal ((1 + ‖y - x₀‖ / r) ^ (p * E / 2))) := by gcongr
        _ = K0 ^ p * ENNReal.ofReal (polyWeight r₁ E₁ (y - x₀) *
              (1 + ‖y - x₀‖ / r) ^ (p * E / 2)) := by
            rw [mul_left_comm, ← ENNReal.ofReal_mul (polyWeight_nonneg hr₁_pos E₁ _)]
        _ ≤ K0 ^ p * ENNReal.ofReal (polyWeight r₁ Erem (y - x₀)) := by
            gcongr
            simp only [polyWeight_apply]
            rw [mul_assoc]
            gcongr
            have hdiv : ‖y - x₀‖ / r ≤ ‖y - x₀‖ / r₁ :=
              div_le_div_of_nonneg_left (norm_nonneg _) hr₁_pos hr
            calc (1 + ‖y - x₀‖ / r₁) ^ (-E₁) * (1 + ‖y - x₀‖ / r) ^ (p * E / 2)
                ≤ (1 + ‖y - x₀‖ / r₁) ^ (-E₁) * (1 + ‖y - x₀‖ / r₁) ^ (p * E / 2) := by
                  gcongr
              _ = (1 + ‖y - x₀‖ / r₁) ^ (-Erem) := by
                  rw [← Real.rpow_add (by positivity)]; congr 1; dsimp only [Erem]; ring
    calc ∫⁻ y, ENNReal.ofReal (polyWeight r₁ E₁ (y - x₀)) * ‖f y‖ₑ ^ p
        ≤ ∫⁻ y, K0 ^ p * ENNReal.ofReal (polyWeight r₁ Erem (y - x₀)) := lintegral_mono hpt_p
      _ = K0 ^ p * ∫⁻ y, ENNReal.ofReal (polyWeight r₁ Erem (y - x₀)) := by
          have hm : Measurable fun y : EuclideanSpace ℝ (Fin d) ↦
              ENNReal.ofReal (polyWeight r₁ Erem (y - x₀)) :=
            ((continuous_polyWeight hr₁_pos Erem).comp
              (continuous_id.sub continuous_const)).measurable.ennreal_ofReal
          exact lintegral_const_mul _ hm
      _ = K0 ^ p * polyWeightMass d Erem := by
          rw [lintegral_polyWeight_sub_right hr₁_pos Erem x₀]
  simp only [weightedAvgLp_apply]
  calc (∫⁻ y, ENNReal.ofReal (polyWeight r₁ E₁ (y - x₀)) * ‖f y‖ₑ ^ p) ^ (1 / p)
      ≤ (K0 ^ p * polyWeightMass d Erem) ^ (1 / p) := ENNReal.rpow_le_rpow hint_bd (by positivity)
    _ = K0 * ENNReal.ofReal (Mrem ^ (1 / p)) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel hp0.ne', ENNReal.rpow_one, hMrem_eq,
          ENNReal.ofReal_rpow_of_nonneg hMrem_pos.le (by positivity)]
    _ = ENNReal.ofReal (C * r ^ ((d : ℝ) / 2)) * weightedAvgLp 2 r E f x₀ := by
        dsimp only [K0, C]
        rw [mul_right_comm, ← ENNReal.ofReal_mul (by positivity)]
        congr 2; ring

end LocalOrthogonalityAndBernstein

end MeasureTheory
