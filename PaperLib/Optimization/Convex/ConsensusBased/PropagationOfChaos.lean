module

public import PaperLib.Optimization.Convex.ConsensusBased.CoupledMoments

/-!
# Discrete-Time Propagation of Chaos for Isotropic CBO

This module establishes quantitative discrete-time propagation of chaos coupling the `N`-particle
isotropic Euler–Maruyama CBO ensemble `ConsensusBased.isotropicEulerMaruyamaFin` directly to the
coupled i.i.d. discrete-time mean-field ensemble `ConsensusBased.meanFieldParticlesFin` from
`PaperLib.Optimization.Convex.ConsensusBased.CoupledMoments`.

## Main declarations

- `ConsensusBased.localized_coupling_error_le`: localized coupling and Monte Carlo variance bound
  producing a high-probability event `Ω_δ` with `P.real Ω_δᶜ ≤ δ` on which the expected squared
  error of `empiricalMean (isotropicEulerMaruyamaFin ...)` is bounded by `C_MFA * N⁻¹ + 6 * ε`.

## References

- M. Fornasier, T. Klock, and K. Riedl, *Consensus-based optimization methods converge globally*,
  SIAM J. Optim. **34** (2024), no. 3, 2973–3004, Section 3.3 (mean-field approximation).
  DOI: `10.1137/22M1527805`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators RealInnerProductSpace Topology

open ConsensusBased

namespace PaperLib.ConsensusBased

private lemma integral_comp_measurePreserving {α β G : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [NormedAddCommGroup G] [NormedSpace ℝ G] {μ : Measure α} {ν : Measure β}
    {f : α → β} {g : β → G} (hf : MeasurePreserving f μ ν) (hg : AEStronglyMeasurable g ν) :
    ∫ a, g (f a) ∂μ = ∫ b, g b ∂ν := by
  rw [← integral_map hf.measurable.aemeasurable (by rwa [hf.map_eq]), hf.map_eq]

/-! ### One-step coupled contraction and localized propagation of chaos -/

/-- Exact Gaussian expectation and contraction bound for the squared distance between two
isotropic Euler–Maruyama steps driven by the same Gaussian increment `η`. -/
private lemma integral_norm_step_sub_step_sq_le {d : ℕ} {Δt lam σ : ℝ}
    (hΔt : 0 < Δt) (hlam : 0 < lam) (hΔt_lam : Δt * lam ≤ 1)
    (x xbar m mbar : EuclideanSpace ℝ (Fin d)) :
    let γ : Measure (EuclideanSpace ℝ (Fin d)) := stdGaussian (EuclideanSpace ℝ (Fin d))
    Integrable (fun η ↦
        ‖meanFieldStepMap Δt lam σ m (x, η) - meanFieldStepMap Δt lam σ mbar (xbar, η)‖ ^ 2) γ ∧
      ∫ η, ‖meanFieldStepMap Δt lam σ m (x, η) - meanFieldStepMap Δt lam σ mbar (xbar, η)‖ ^ 2 ∂γ ≤
        (1 + 2 * σ ^ 2 * (d : ℝ) * Δt) * ‖x - xbar‖ ^ 2 +
          (lam + 2 * σ ^ 2 * (d : ℝ)) * Δt * ‖m - mbar‖ ^ 2 := by
  dsimp only
  let E := EuclideanSpace ℝ (Fin d)
  let γ : Measure E := stdGaussian E
  set θ : ℝ := Δt * lam
  set D : E := (1 - θ) • (x - xbar) + θ • (m - mbar)
  set c : ℝ := Real.sqrt Δt * σ * (‖m - x‖ - ‖mbar - xbar‖)
  have hdiff (η : E) :
      meanFieldStepMap Δt lam σ m (x, η) - meanFieldStepMap Δt lam σ mbar (xbar, η) =
        D + c • η := by
    rw [meanFieldStepMap_def, meanFieldStepMap_def]
    dsimp [D, c, θ]
    rw [mul_sub, sub_smul, sub_smul, one_smul, smul_sub, smul_sub, smul_sub, smul_sub]
    abel
  have hsq (η : E) :
      ‖D + c • η‖ ^ 2 = ‖D‖ ^ 2 + (2 * c) * ⟪D, η⟫ + c ^ 2 * ‖η‖ ^ 2 := by
    rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hint_lin : Integrable (fun η : E ↦ (2 * c) * ⟪D, η⟫) γ := by
    refine ((integrable_norm_pow_stdGaussian d 1).const_mul (|2 * c| * ‖D‖)).mono'
      ((continuous_const.inner continuous_id).const_mul _).aestronglyMeasurable
      (ae_of_all _ fun η ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, pow_one]
    calc |2 * c| * |⟪D, η⟫| ≤ |2 * c| * (‖D‖ * ‖η‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm D η) (abs_nonneg _)
      _ = |2 * c| * ‖D‖ * ‖η‖ := by ring
  have hint_sq : Integrable (fun η : E ↦ c ^ 2 * ‖η‖ ^ 2) γ :=
    (integrable_norm_pow_stdGaussian d 2).const_mul _
  have hint_all : Integrable (fun η : E ↦ ‖D + c • η‖ ^ 2) γ := by
    simp_rw [hsq]
    exact ((integrable_const _).add hint_lin).add hint_sq
  refine ⟨by simpa only [hdiff] using hint_all, ?_⟩
  simp_rw [hdiff, hsq]
  have hodd : ∫ η : E, (2 * c) * ⟪D, η⟫ ∂γ = 0 :=
    integral_odd_stdGaussian fun η ↦ by simp only [inner_neg_right, mul_neg]
  have hadd1 : Integrable (fun η : E ↦ ‖D‖ ^ 2 + (2 * c) * ⟪D, η⟫) γ :=
    (integrable_const _).add hint_lin
  rw [integral_add hadd1 hint_sq,
    integral_add (integrable_const _) hint_lin,
    integral_const, probReal_univ, one_smul, hodd, add_zero,
    integral_const_mul, integral_norm_sq_stdGaussian d]
  have hθ_nn : 0 ≤ θ := mul_nonneg hΔt.le hlam.le
  have h1θ_nn : 0 ≤ 1 - θ := sub_nonneg.mpr hΔt_lam
  have hD_le : ‖D‖ ^ 2 ≤ ‖x - xbar‖ ^ 2 + θ * ‖m - mbar‖ ^ 2 := by
    have htri : ‖D‖ ≤ (1 - θ) * ‖x - xbar‖ + θ * ‖m - mbar‖ := by
      dsimp [D]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg h1θ_nn, abs_of_nonneg hθ_nn]
    have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    have h2 : ((1 - θ) * ‖x - xbar‖ + θ * ‖m - mbar‖) ^ 2 ≤
        (1 - θ) * ‖x - xbar‖ ^ 2 + θ * ‖m - mbar‖ ^ 2 := by
      have hsq_nn : 0 ≤ (1 - θ) * θ * (‖x - xbar‖ - ‖m - mbar‖) ^ 2 := by positivity
      nlinarith only [hsq_nn]
    have h3 : (1 - θ) * ‖x - xbar‖ ^ 2 ≤ ‖x - xbar‖ ^ 2 := by
      nlinarith only [hθ_nn, sq_nonneg ‖x - xbar‖]
    linarith only [h1, h2, h3]
  have hc_sq : c ^ 2 = Δt * σ ^ 2 * (‖m - x‖ - ‖mbar - xbar‖) ^ 2 := by
    dsimp [c]; rw [mul_pow, mul_pow, Real.sq_sqrt hΔt.le]
  have hdiff_norm : (‖m - x‖ - ‖mbar - xbar‖) ^ 2 ≤ 2 * ‖x - xbar‖ ^ 2 + 2 * ‖m - mbar‖ ^ 2 := by
    have h1 : |‖m - x‖ - ‖mbar - xbar‖| ≤ ‖m - mbar‖ + ‖x - xbar‖ := by
      calc |‖m - x‖ - ‖mbar - xbar‖|
            ≤ ‖(m - x) - (mbar - xbar)‖ := abs_norm_sub_norm_le (m - x) (mbar - xbar)
        _ = ‖(m - mbar) - (x - xbar)‖ := by congr 1; abel
        _ ≤ ‖m - mbar‖ + ‖x - xbar‖ := norm_sub_le (m - mbar) (x - xbar)
    have h2 : (‖m - x‖ - ‖mbar - xbar‖) ^ 2 ≤ (‖m - mbar‖ + ‖x - xbar‖) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    nlinarith only [h2, sq_nonneg (‖m - mbar‖ - ‖x - xbar‖)]
  have hnoise_le : c ^ 2 * (d : ℝ) ≤
      (2 * σ ^ 2 * (d : ℝ) * Δt) * ‖x - xbar‖ ^ 2 +
        (2 * σ ^ 2 * (d : ℝ) * Δt) * ‖m - mbar‖ ^ 2 := by
    rw [hc_sq]
    have hm := mul_le_mul_of_nonneg_left hdiff_norm
      (by positivity : 0 ≤ Δt * σ ^ 2 * (d : ℝ))
    linarith only [hm]
  have he_rhs : (1 + 2 * σ ^ 2 * (d : ℝ) * Δt) * ‖x - xbar‖ ^ 2 +
      (lam + 2 * σ ^ 2 * (d : ℝ)) * Δt * ‖m - mbar‖ ^ 2 =
      ‖x - xbar‖ ^ 2 + θ * ‖m - mbar‖ ^ 2 +
        (2 * σ ^ 2 * (d : ℝ) * Δt) * ‖x - xbar‖ ^ 2 +
        (2 * σ ^ 2 * (d : ℝ) * Δt) * ‖m - mbar‖ ^ 2 := by dsimp [θ]; ring
  linarith only [hD_le, hnoise_le, he_rhs]

/-- Monte Carlo bound for `‖softminPoint f β (Xbar_k p) - meanFieldConsensus ... k‖^2` on the
localized good event `cboCouplingGoodEvent ... k`. -/
private lemma monte_carlo_softmin_error_on_goodEvent
    {d N : ℕ} [NeZero N]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {xStar : EuclideanSpace ℝ (Fin d)}
    {ρ₀ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ρ₀]
    {β Δt lam σ C₄ R R₄ B M₄ z_min : ℝ}
    (hf : IsFKRRegularObjective f xStar)
    (hβ : 0 < β) (hz_min : 0 < z_min)
    (hden : ∀ (x : Fin N → EuclideanSpace ℝ (Fin d)),
      empiricalFourthMoment xStar x ≤ R₄ →
      z_min ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, shiftGibbsWeight f xStar β (x i))
    (k : ℕ)
    (hint4_k : Integrable (fun x ↦ ‖x - xStar‖ ^ 4) (meanFieldLaw f β Δt lam σ ρ₀ k))
    (hM4_k : ∫ x, ‖x - xStar‖ ^ 4 ∂(meanFieldLaw f β Δt lam σ ρ₀ k) ≤ M₄)
    (hmbar_k : ‖meanFieldConsensus f β Δt lam σ ρ₀ k - xStar‖ ≤ B)
    (hgood_R4 : ∀ p ∈ cboCouplingGoodEvent (N := N) f xStar β Δt lam σ C₄ R ρ₀ k,
      empiricalFourthMoment xStar (meanFieldParticlesFin f β Δt lam σ ρ₀ k p.1 p.2) ≤ R₄) :
    let Pk := cboCanonicalLaw N k ρ₀
    let Gk := cboCouplingGoodEvent (N := N) f xStar β Δt lam σ C₄ R ρ₀ k
    IntegrableOn (fun p : cboCanonicalSpace d N k ↦
        ‖softminPoint f β (meanFieldParticlesFin f β Δt lam σ ρ₀ k p.1 p.2) -
          meanFieldConsensus f β Δt lam σ ρ₀ k‖ ^ 2) Gk Pk ∧
      ∫ p in Gk,
          ‖softminPoint f β (meanFieldParticlesFin f β Δt lam σ ρ₀ k p.1 p.2) -
            meanFieldConsensus f β Δt lam σ ρ₀ k‖ ^ 2 ∂Pk ≤
        z_min⁻¹ ^ 2 * (2 * (1 + M₄) + 2 * B ^ 2) * (N : ℝ)⁻¹ := by
  dsimp only
  let E := EuclideanSpace ℝ (Fin d)
  let Pk := cboCanonicalLaw N k ρ₀
  let Gk := cboCouplingGoodEvent (N := N) f xStar β Δt lam σ C₄ R ρ₀ k
  let ρk := meanFieldLaw f β Δt lam σ ρ₀ k
  let mbar := meanFieldConsensus f β Δt lam σ ρ₀ k
  let W : E → E := fun z ↦ shiftGibbsWeight f xStar β z • (z - mbar)
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hGk_meas : MeasurableSet Gk :=
    measurableSet_cboCouplingGoodEvent hf.continuous xStar β Δt lam σ C₄ R ρ₀ k
  have hW_cont : Continuous W :=
    (Real.continuous_exp.comp
      ((continuous_const.mul (hf.continuous.sub continuous_const)).neg)).smul
      (continuous_id.sub continuous_const)
  have hint_norm_k : Integrable (fun z ↦ ‖z‖) ρk :=
    integrable_norm_of_sub_pow_four hint4_k
  obtain ⟨hW_int, hW_zero⟩ :=
    integral_shiftGibbsWeight_sub_meanFieldSoftmin_eq_zero hf.continuous hf.le hβ hint_norm_k
  have hW_sq_bd (z : E) : ‖W z‖ ^ 2 ≤ 2 * (1 + ‖z - xStar‖ ^ 4) + 2 * B ^ 2 := by
    have hw1 : |shiftGibbsWeight f xStar β z| ≤ 1 := by
      rw [abs_of_pos (shiftGibbsWeight_pos f xStar β z)]
      exact shiftGibbsWeight_le_one hf.le hβ.le z
    have hnorm : ‖W z‖ ≤ ‖z - xStar‖ + B := by
      dsimp [W]
      rw [norm_smul, Real.norm_eq_abs]
      have h1 : |shiftGibbsWeight f xStar β z| * ‖z - mbar‖ ≤ 1 * ‖z - mbar‖ :=
        mul_le_mul_of_nonneg_right hw1 (norm_nonneg _)
      have htri : ‖z - mbar‖ ≤ ‖z - xStar‖ + ‖mbar - xStar‖ := by
        simpa only [norm_sub_rev xStar mbar] using norm_sub_le_norm_sub_add_norm_sub z xStar mbar
      linarith only [h1, htri, hmbar_k]
    have hsq1 : ‖W z‖ ^ 2 ≤ 2 * ‖z - xStar‖ ^ 2 + 2 * B ^ 2 := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      nlinarith only [h1, sq_nonneg (‖z - xStar‖ - B)]
    have hsq4 : ‖z - xStar‖ ^ 2 ≤ 1 + ‖z - xStar‖ ^ 4 := by
      nlinarith only [sq_nonneg (‖z - xStar‖ ^ 2 - 1)]
    linarith only [hsq1, hsq4]
  have hW_sq_int : Integrable (fun z ↦ ‖W z‖ ^ 2) ρk := by
    refine (((integrable_const (1 : ℝ)).add hint4_k).const_mul 2 |>.add
        (integrable_const (2 * B ^ 2))).mono'
      (continuous_norm.pow 2 |>.comp hW_cont).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hW_sq_bd z
  have hW_sq_val : ∫ z, ‖W z‖ ^ 2 ∂ρk ≤ 2 * (1 + M₄) + 2 * B ^ 2 := by
    have h14 : Integrable (fun z : E ↦ 2 * (1 + ‖z - xStar‖ ^ 4)) ρk :=
      ((integrable_const (1 : ℝ)).add hint4_k).const_mul 2
    have hmono := integral_mono hW_sq_int (h14.add (integrable_const (2 * B ^ 2))) hW_sq_bd
    dsimp only [Pi.add_apply] at hmono
    rw [integral_add h14 (integrable_const _),
      integral_const_mul, integral_add (integrable_const 1) hint4_k, integral_const,
      integral_const, probReal_univ, one_smul, one_smul] at hmono
    linarith only [hmono, hM4_k]
  obtain ⟨hsum_int, hsum_val⟩ :=
    integral_norm_sum_sq_indep_zero_mean (N := N) hW_cont.measurable hW_int hW_sq_int hW_zero
  have hmp_law : MeasurePreserving
      (fun p : cboCanonicalSpace d N k ↦ meanFieldParticlesFin f β Δt lam σ ρ₀ k p.1 p.2)
      Pk (Measure.pi fun _ : Fin N ↦ ρk) :=
    ⟨(continuous_meanFieldParticlesFin f β Δt lam σ ρ₀ k).measurable,
      hasLaw_meanFieldParticlesFin f β Δt lam σ ρ₀ k⟩
  let dom : cboCanonicalSpace d N k → ℝ := fun p ↦
    z_min⁻¹ ^ 2 * (N : ℝ)⁻¹ ^ 2 *
      ‖∑ i : Fin N, W (meanFieldParticlesFin f β Δt lam σ ρ₀ k p.1 p.2 i)‖ ^ 2
  have hdom_int : Integrable dom Pk :=
    (hmp_law.integrable_comp_of_integrable hsum_int).const_mul _
  have hpt (p : cboCanonicalSpace d N k) (hp : p ∈ Gk) :
      ‖softminPoint f β (meanFieldParticlesFin f β Δt lam σ ρ₀ k p.1 p.2) - mbar‖ ^ 2 ≤ dom p := by
    set x := meanFieldParticlesFin f β Δt lam σ ρ₀ k p.1 p.2
    have hZ_ge : z_min ≤ (N : ℝ)⁻¹ * ∑ j : Fin N, shiftGibbsWeight f xStar β (x j) :=
      hden x (hgood_R4 p hp)
    have hZ_pos : 0 < (N : ℝ)⁻¹ * ∑ j : Fin N, shiftGibbsWeight f xStar β (x j) :=
      hz_min.trans_le hZ_ge
    rw [softminPoint_sub_eq_inv_sum_smul f xStar β x mbar, norm_smul, norm_smul,
      Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hZ_pos), abs_of_pos (inv_pos.mpr hN)]
    have hinv_le : ((N : ℝ)⁻¹ * ∑ j : Fin N, shiftGibbsWeight f xStar β (x j))⁻¹ ≤ z_min⁻¹ :=
      inv_anti₀ hz_min hZ_ge
    have hnorm_le :
        ((N : ℝ)⁻¹ * ∑ j : Fin N, shiftGibbsWeight f xStar β (x j))⁻¹ *
            ((N : ℝ)⁻¹ * ‖∑ i : Fin N, W (x i)‖) ≤
          z_min⁻¹ * ((N : ℝ)⁻¹ * ‖∑ i : Fin N, W (x i)‖) :=
      mul_le_mul_of_nonneg_right hinv_le (mul_nonneg (inv_nonneg.mpr hN.le) (norm_nonneg _))
    refine (pow_le_pow_left₀ (by positivity) hnorm_le 2).trans_eq ?_
    dsimp [dom]
    ring
  have hsm_cont : Continuous (fun p : cboCanonicalSpace d N k ↦
      ‖softminPoint f β (meanFieldParticlesFin f β Δt lam σ ρ₀ k p.1 p.2) - mbar‖ ^ 2) :=
    (continuous_norm.pow 2).comp
      (((continuous_softminPoint hf.continuous β).comp
        (continuous_meanFieldParticlesFin f β Δt lam σ ρ₀ k)).sub continuous_const)
  have hsm_intOn : IntegrableOn (fun p : cboCanonicalSpace d N k ↦
      ‖softminPoint f β (meanFieldParticlesFin f β Δt lam σ ρ₀ k p.1 p.2) - mbar‖ ^ 2) Gk Pk := by
    refine hdom_int.integrableOn.mono' hsm_cont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hGk_meas] with p hp
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hpt p hp
  refine ⟨hsm_intOn, ?_⟩
  have h1 : ∫ p in Gk,
        ‖softminPoint f β (meanFieldParticlesFin f β Δt lam σ ρ₀ k p.1 p.2) - mbar‖ ^ 2 ∂Pk ≤
      ∫ p in Gk, dom p ∂Pk :=
    setIntegral_mono_on hsm_intOn hdom_int.integrableOn hGk_meas hpt
  have h2 : ∫ p in Gk, dom p ∂Pk ≤ ∫ p, dom p ∂Pk :=
    setIntegral_le_integral hdom_int (ae_of_all _ fun _ ↦ by dsimp [dom]; positivity)
  have h3 : ∫ p, dom p ∂Pk = z_min⁻¹ ^ 2 * (∫ z, ‖W z‖ ^ 2 ∂ρk) * (N : ℝ)⁻¹ := by
    dsimp [dom]
    rw [integral_const_mul,
      integral_comp_measurePreserving hmp_law hsum_int.aestronglyMeasurable, hsum_val]
    field_simp [hN.ne']
  have h4 : z_min⁻¹ ^ 2 * (∫ z, ‖W z‖ ^ 2 ∂ρk) * (N : ℝ)⁻¹ ≤
      z_min⁻¹ ^ 2 * (2 * (1 + M₄) + 2 * B ^ 2) * (N : ℝ)⁻¹ :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hW_sq_val (sq_nonneg _)) (inv_nonneg.mpr hN.le)
  linarith

/-- Disintegration of a set integral over `e ⁻¹' (Gk ×ˢ univ)` along the last step equivalence
`cboCanonicalEquivStep d N k`, together with integrability of the conditional slice integral. -/
private lemma setIntegral_preimage_step_eq
    {d N : ℕ} {ρ₀ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ρ₀]
    (k : ℕ) (Gk : Set (cboCanonicalSpace d N k))
    {F : cboCanonicalSpace d N (k + 1) → ℝ}
    (hF : Integrable F (cboCanonicalLaw N (k + 1) ρ₀)) :
    let e := cboCanonicalEquivStep d N k
    let γN : Measure (Fin N → EuclideanSpace ℝ (Fin d)) :=
      Measure.pi fun _ : Fin N ↦ stdGaussian (EuclideanSpace ℝ (Fin d))
    IntegrableOn (fun p ↦ ∫ η, F (e.symm (p, η)) ∂γN) Gk (cboCanonicalLaw N k ρ₀) ∧
      ∫ p in e ⁻¹' (Gk ×ˢ Set.univ), F p ∂(cboCanonicalLaw N (k + 1) ρ₀) =
        ∫ p in Gk, (∫ η, F (e.symm (p, η)) ∂γN) ∂(cboCanonicalLaw N k ρ₀) := by
  dsimp only
  let E := EuclideanSpace ℝ (Fin d)
  let γN : Measure (Fin N → E) := Measure.pi fun _ : Fin N ↦ stdGaussian E
  let Pk := cboCanonicalLaw N k ρ₀
  let P1 := cboCanonicalLaw N (k + 1) ρ₀
  let e := cboCanonicalEquivStep d N k
  have hmp := measurePreserving_cboCanonicalEquivStep d N k ρ₀
  have hfull : Integrable (fun q ↦ F (e.symm q)) (Pk.prod γN) :=
    hmp.symm.integrable_comp_of_integrable hF
  refine ⟨hfull.integral_prod_left.integrableOn, ?_⟩
  have h1 : ∫ p in e ⁻¹' (Gk ×ˢ Set.univ), F p ∂P1 =
      ∫ q in Gk ×ˢ (Set.univ : Set (Fin N → E)), F (e.symm q) ∂(Pk.prod γN) := by
    have hrew : (fun p ↦ F p) = (fun q ↦ F (e.symm q)) ∘ e := by funext p; simp
    rw [hrew]
    exact hmp.setIntegral_preimage_emb e.measurableEmbedding (fun q ↦ F (e.symm q))
      (Gk ×ˢ Set.univ)
  rw [h1, ← Measure.prod_restrict]
  have hint_prod : Integrable (fun q ↦ F (e.symm q))
      ((Pk.restrict Gk).prod (γN.restrict Set.univ)) := by
    rw [Measure.restrict_univ]
    exact hfull.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
  rw [integral_prod _ hint_prod, Measure.restrict_univ]

/-- One-step localized Gronwall inequality for the expected squared coupling distance
`E_k := ∫ p in Gk, N⁻¹ ∑_i ‖X_k p i - Xbar_k p i‖^2 ∂P_k`. -/
private lemma localized_coupling_gronwall_step
    {d N : ℕ} [NeZero N]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {xStar : EuclideanSpace ℝ (Fin d)}
    {ρ₀ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ρ₀]
    {β Δt lam σ C₄ R R₄ L_s C_MC : ℝ}
    (hf : IsFKRRegularObjective f xStar)
    (hΔt : 0 < Δt) (hlam : 0 < lam) (hΔt_lam : Δt * lam ≤ 1)
    (hlip_sm : ∀ (x y : Fin N → EuclideanSpace ℝ (Fin d)),
      empiricalFourthMoment xStar x ≤ R₄ →
      empiricalFourthMoment xStar y ≤ R₄ →
      ‖softminPoint f β x - softminPoint f β y‖ ^ 2 ≤
        L_s * ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖x i - y i‖ ^ 2))
    (k : ℕ)
    (hgood_R4 : ∀ p ∈ cboCouplingGoodEvent (N := N) f xStar β Δt lam σ C₄ R ρ₀ k,
      empiricalFourthMoment xStar (isotropicEulerMaruyamaFin f β Δt lam σ k p.1 p.2) ≤ R₄ ∧
      empiricalFourthMoment xStar (meanFieldParticlesFin f β Δt lam σ ρ₀ k p.1 p.2) ≤ R₄)
    (hD_int_k : Integrable (fun p : cboCanonicalSpace d N k ↦
      (N : ℝ)⁻¹ * ∑ i : Fin N,
        ‖isotropicEulerMaruyamaFin f β Δt lam σ k p.1 p.2 i -
          meanFieldParticlesFin f β Δt lam σ ρ₀ k p.1 p.2 i‖ ^ 2)
      (cboCanonicalLaw N k ρ₀))
    (hD_int_succ : Integrable (fun p : cboCanonicalSpace d N (k + 1) ↦
      (N : ℝ)⁻¹ * ∑ i : Fin N,
        ‖isotropicEulerMaruyamaFin f β Δt lam σ (k + 1) p.1 p.2 i -
          meanFieldParticlesFin f β Δt lam σ ρ₀ (k + 1) p.1 p.2 i‖ ^ 2)
      (cboCanonicalLaw N (k + 1) ρ₀))
    (hMC_int : IntegrableOn (fun p : cboCanonicalSpace d N k ↦
      ‖softminPoint f β (meanFieldParticlesFin f β Δt lam σ ρ₀ k p.1 p.2) -
        meanFieldConsensus f β Δt lam σ ρ₀ k‖ ^ 2)
      (cboCouplingGoodEvent (N := N) f xStar β Δt lam σ C₄ R ρ₀ k)
      (cboCanonicalLaw N k ρ₀))
    (hMC_le : ∫ p in cboCouplingGoodEvent (N := N) f xStar β Δt lam σ C₄ R ρ₀ k,
      ‖softminPoint f β (meanFieldParticlesFin f β Δt lam σ ρ₀ k p.1 p.2) -
        meanFieldConsensus f β Δt lam σ ρ₀ k‖ ^ 2 ∂(cboCanonicalLaw N k ρ₀) ≤
      C_MC * (N : ℝ)⁻¹) :
    let C_G : ℝ := 2 * σ ^ 2 * (d : ℝ) + 2 * (lam + 2 * σ ^ 2 * (d : ℝ)) * L_s
    let C_mc_fac : ℝ := 2 * (lam + 2 * σ ^ 2 * (d : ℝ))
    (∫ p in cboCouplingGoodEvent (N := N) f xStar β Δt lam σ C₄ R ρ₀ (k + 1),
        (N : ℝ)⁻¹ * ∑ i : Fin N,
          ‖isotropicEulerMaruyamaFin f β Δt lam σ (k + 1) p.1 p.2 i -
            meanFieldParticlesFin f β Δt lam σ ρ₀ (k + 1) p.1 p.2 i‖ ^ 2
        ∂(cboCanonicalLaw N (k + 1) ρ₀)) ≤
      (1 + C_G * Δt) *
        (∫ p in cboCouplingGoodEvent (N := N) f xStar β Δt lam σ C₄ R ρ₀ k,
          (N : ℝ)⁻¹ * ∑ i : Fin N,
            ‖isotropicEulerMaruyamaFin f β Δt lam σ k p.1 p.2 i -
              meanFieldParticlesFin f β Δt lam σ ρ₀ k p.1 p.2 i‖ ^ 2
          ∂(cboCanonicalLaw N k ρ₀)) +
        (C_mc_fac * C_MC) * Δt * (N : ℝ)⁻¹ := by
  dsimp only
  let E := EuclideanSpace ℝ (Fin d)
  let γ : Measure E := stdGaussian E
  let γN : Measure (Fin N → E) := Measure.pi fun _ : Fin N ↦ γ
  let Pk := cboCanonicalLaw N k ρ₀
  let P1 := cboCanonicalLaw N (k + 1) ρ₀
  let Gk := cboCouplingGoodEvent (N := N) f xStar β Δt lam σ C₄ R ρ₀ k
  let G1 := cboCouplingGoodEvent (N := N) f xStar β Δt lam σ C₄ R ρ₀ (k + 1)
  let e := cboCanonicalEquivStep d N k
  let A : Set (cboCanonicalSpace d N (k + 1)) := e ⁻¹' (Gk ×ˢ Set.univ)
  let Dk : cboCanonicalSpace d N k → ℝ := fun p ↦
    (N : ℝ)⁻¹ * ∑ i : Fin N,
      ‖isotropicEulerMaruyamaFin f β Δt lam σ k p.1 p.2 i -
        meanFieldParticlesFin f β Δt lam σ ρ₀ k p.1 p.2 i‖ ^ 2
  let D1 : cboCanonicalSpace d N (k + 1) → ℝ := fun p ↦
    (N : ℝ)⁻¹ * ∑ i : Fin N,
      ‖isotropicEulerMaruyamaFin f β Δt lam σ (k + 1) p.1 p.2 i -
        meanFieldParticlesFin f β Δt lam σ ρ₀ (k + 1) p.1 p.2 i‖ ^ 2
  set C_G : ℝ := 2 * σ ^ 2 * (d : ℝ) + 2 * (lam + 2 * σ ^ 2 * (d : ℝ)) * L_s
  set C_mc_fac : ℝ := 2 * (lam + 2 * σ ^ 2 * (d : ℝ))
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hGk_meas : MeasurableSet Gk :=
    measurableSet_cboCouplingGoodEvent hf.continuous xStar β Δt lam σ C₄ R ρ₀ k
  have hsub : G1 ⊆ A := fun p hp ↦ ⟨hp.1, Set.mem_univ _⟩
  have hG1_le_A : ∫ p in G1, D1 p ∂P1 ≤ ∫ p in A, D1 p ∂P1 :=
    setIntegral_mono_set hD_int_succ.integrableOn
      (ae_of_all _ fun _ ↦ mul_nonneg (inv_nonneg.mpr hN.le)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      (Eventually.of_forall hsub)
  obtain ⟨hleft_int, hA_eq⟩ := setIntegral_preimage_step_eq k Gk hD_int_succ
  have hslice_le (p : cboCanonicalSpace d N k) (hp : p ∈ Gk) :
      ∫ η, D1 (e.symm (p, η)) ∂γN ≤
        (1 + C_G * Δt) * Dk p +
          C_mc_fac * Δt *
            ‖softminPoint f β (meanFieldParticlesFin f β Δt lam σ ρ₀ k p.1 p.2) -
              meanFieldConsensus f β Δt lam σ ρ₀ k‖ ^ 2 := by
    set x := isotropicEulerMaruyamaFin f β Δt lam σ k p.1 p.2
    set xbar := meanFieldParticlesFin f β Δt lam σ ρ₀ k p.1 p.2
    set m := softminPoint f β x
    set mtilde := softminPoint f β xbar
    set mbar := meanFieldConsensus f β Δt lam σ ρ₀ k
    have hD1_eq (η : Fin N → E) :
        D1 (e.symm (p, η)) =
          (N : ℝ)⁻¹ * ∑ i : Fin N,
            ‖meanFieldStepMap Δt lam σ m (x i, η i) -
              meanFieldStepMap Δt lam σ mbar (xbar i, η i)‖ ^ 2 := by
      obtain ⟨h1, h2, h3⟩ := cboCanonicalEquivStep_symm_eq p η
      dsimp [D1]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [e]
      rw [h1, h2, h3]
      rfl
    have hi_step (i : Fin N) :=
      integral_norm_step_sub_step_sq_le (σ := σ) hΔt hlam hΔt_lam (x i) (xbar i) m mbar
    have hi_int (i : Fin N) :
        Integrable (fun η : Fin N → E ↦
          ‖meanFieldStepMap Δt lam σ m (x i, η i) -
            meanFieldStepMap Δt lam σ mbar (xbar i, η i)‖ ^ 2) γN :=
      (measurePreserving_eval (fun _ : Fin N ↦ γ) i).integrable_comp_of_integrable (hi_step i).1
    simp_rw [hD1_eq]
    rw [integral_const_mul, MeasureTheory.integral_finsetSum _ fun i _ ↦ hi_int i]
    have hsum_le :
        ∑ i : Fin N, ∫ η : Fin N → E,
            ‖meanFieldStepMap Δt lam σ m (x i, η i) -
              meanFieldStepMap Δt lam σ mbar (xbar i, η i)‖ ^ 2 ∂γN ≤
          ∑ i : Fin N, ((1 + 2 * σ ^ 2 * (d : ℝ) * Δt) * ‖x i - xbar i‖ ^ 2 +
            (lam + 2 * σ ^ 2 * (d : ℝ)) * Δt * ‖m - mbar‖ ^ 2) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hmp_i := measurePreserving_eval (fun _ : Fin N ↦ γ) i
      rw [integral_comp_measurePreserving hmp_i (hi_step i).1.aestronglyMeasurable]
      exact (hi_step i).2
    have havg_le :
        (N : ℝ)⁻¹ * ∑ i : Fin N, ∫ η : Fin N → E,
            ‖meanFieldStepMap Δt lam σ m (x i, η i) -
              meanFieldStepMap Δt lam σ mbar (xbar i, η i)‖ ^ 2 ∂γN ≤
          (1 + 2 * σ ^ 2 * (d : ℝ) * Δt) * Dk p +
            (lam + 2 * σ ^ 2 * (d : ℝ)) * Δt * ‖m - mbar‖ ^ 2 := by
      calc
        _ ≤ (N : ℝ)⁻¹ * ∑ i : Fin N,
            ((1 + 2 * σ ^ 2 * (d : ℝ) * Δt) * ‖x i - xbar i‖ ^ 2 +
              (lam + 2 * σ ^ 2 * (d : ℝ)) * Δt * ‖m - mbar‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hN.le)
        _ = (1 + 2 * σ ^ 2 * (d : ℝ) * Δt) * Dk p +
              (lam + 2 * σ ^ 2 * (d : ℝ)) * Δt * ‖m - mbar‖ ^ 2 := by
          dsimp [Dk, x, xbar]
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, mul_add]
          field_simp [hN.ne']
    have hm_split : ‖m - mbar‖ ^ 2 ≤ 2 * ‖m - mtilde‖ ^ 2 + 2 * ‖mtilde - mbar‖ ^ 2 := by
      have htri : ‖m - mbar‖ ≤ ‖m - mtilde‖ + ‖mtilde - mbar‖ :=
        norm_sub_le_norm_sub_add_norm_sub m mtilde mbar
      have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith only [h1, sq_nonneg (‖m - mtilde‖ - ‖mtilde - mbar‖)]
    obtain ⟨hx4, hxb4⟩ := hgood_R4 p hp
    have hlip_p : ‖m - mtilde‖ ^ 2 ≤ L_s * Dk p := hlip_sm x xbar hx4 hxb4
    have hm_bd : ‖m - mbar‖ ^ 2 ≤ 2 * L_s * Dk p + 2 * ‖mtilde - mbar‖ ^ 2 := by
      linarith only [hm_split, hlip_p]
    have hmul := mul_le_mul_of_nonneg_left hm_bd
      (by positivity : 0 ≤ (lam + 2 * σ ^ 2 * (d : ℝ)) * Δt)
    have he_final :
        (1 + 2 * σ ^ 2 * (d : ℝ) * Δt) * Dk p +
          (lam + 2 * σ ^ 2 * (d : ℝ)) * Δt * (2 * L_s * Dk p + 2 * ‖mtilde - mbar‖ ^ 2) =
        (1 + C_G * Δt) * Dk p + C_mc_fac * Δt * ‖mtilde - mbar‖ ^ 2 := by
      dsimp [C_G, C_mc_fac]; ring
    linarith only [havg_le, hmul, he_final]
  have hrhs_int : IntegrableOn (fun p ↦
      (1 + C_G * Δt) * Dk p + C_mc_fac * Δt *
        ‖softminPoint f β (meanFieldParticlesFin f β Δt lam σ ρ₀ k p.1 p.2) -
          meanFieldConsensus f β Δt lam σ ρ₀ k‖ ^ 2) Gk Pk :=
    (hD_int_k.integrableOn.const_mul _).add (hMC_int.const_mul _)
  have hint_mono :
      ∫ p in Gk, (∫ η, D1 (e.symm (p, η)) ∂γN) ∂Pk ≤
        (1 + C_G * Δt) * (∫ p in Gk, Dk p ∂Pk) +
          C_mc_fac * Δt * ∫ p in Gk,
            ‖softminPoint f β (meanFieldParticlesFin f β Δt lam σ ρ₀ k p.1 p.2) -
              meanFieldConsensus f β Δt lam σ ρ₀ k‖ ^ 2 ∂Pk := by
    have h1 := setIntegral_mono_on hleft_int hrhs_int hGk_meas hslice_le
    rw [integral_add (hD_int_k.integrableOn.const_mul _) (hMC_int.const_mul _),
      integral_const_mul (1 + C_G * Δt), integral_const_mul (C_mc_fac * Δt)] at h1
    exact h1
  have hMC_mul :
      C_mc_fac * Δt * ∫ p in Gk,
          ‖softminPoint f β (meanFieldParticlesFin f β Δt lam σ ρ₀ k p.1 p.2) -
            meanFieldConsensus f β Δt lam σ ρ₀ k‖ ^ 2 ∂Pk ≤
        (C_mc_fac * C_MC) * Δt * (N : ℝ)⁻¹ := by
    have hm := mul_le_mul_of_nonneg_left hMC_le
      (by dsimp [C_mc_fac]; positivity : 0 ≤ C_mc_fac * Δt)
    linarith only [hm]
  linarith only [hG1_le_A, hA_eq, hint_mono, hMC_mul]

/-- Elementary discrete Gronwall lemma: if `E 0 = 0` and `E (k + 1) ≤ (1 + a * Δt) * E k + b * Δt`
for `k < K` with `a ≥ 0, b ≥ 0, Δt ≥ 0`, then `E k ≤ k * Δt * (1 + a * Δt) ^ k * b`. -/
private lemma discrete_gronwall_zero_init {E : ℕ → ℝ} {a b Δt : ℝ} {K : ℕ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hΔt : 0 ≤ Δt)
    (h0 : E 0 = 0)
    (hstep : ∀ k < K, E (k + 1) ≤ (1 + a * Δt) * E k + b * Δt) :
    ∀ k ≤ K, E k ≤ (k : ℝ) * Δt * (1 + a * Δt) ^ k * b := by
  intro k hk
  induction k with
  | zero => simp [h0]
  | succ k ih =>
    have hih := ih (Nat.le_of_succ_le hk)
    have hs := hstep k (Nat.lt_of_succ_le hk)
    have h1a : 1 ≤ 1 + a * Δt := by nlinarith
    have hpow_ge1 : 1 ≤ (1 + a * Δt) ^ (k + 1) := one_le_pow₀ h1a
    have hmul1 : (1 + a * Δt) * E k ≤
        (1 + a * Δt) * ((k : ℝ) * Δt * (1 + a * Δt) ^ k * b) :=
      mul_le_mul_of_nonneg_left hih (by linarith)
    have hmul2 : b * Δt ≤ (1 + a * Δt) ^ (k + 1) * (b * Δt) := by
      have := mul_le_mul_of_nonneg_right hpow_ge1 (mul_nonneg hb hΔt)
      linarith
    have he1 : (1 + a * Δt) * ((k : ℝ) * Δt * (1 + a * Δt) ^ k * b) +
        (1 + a * Δt) ^ (k + 1) * (b * Δt) =
        ((k + 1 : ℕ) : ℝ) * Δt * (1 + a * Δt) ^ (k + 1) * b := by
      push_cast; rw [pow_succ]; ring
    linarith only [hs, hmul1, hmul2, he1]

/-- **Localized discrete-time propagation of chaos**: given objective regularity, a well-prepared
initial law, contractive isotropic parameters, and the uniform mean-field bounds `(B, M₄)` at
inverse temperature `β ≥ β₀` and failure tolerance `δ > 0`, there exist `Δt₀ > 0` and `C_MFA > 0`
such that for all `N, K ≥ 1` and `Δt ≤ Δt₀` with `K * Δt = T`, there exists a measurable event
`Ω_δ ⊆ cboCanonicalSpace d N K` with `P.real Ω_δᶜ ≤ δ` on which
`∫ p in Ω_δ, ‖empiricalMean (X_K p) - xStar‖^2 ∂P ≤ C_MFA * N⁻¹ + 6 * ε`. -/
theorem localized_coupling_error_le
    {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {xStar : EuclideanSpace ℝ (Fin d)}
    {ρ₀ : Measure (EuclideanSpace ℝ (Fin d))} {lam σ ε T β Δt₁ B M₄ δ : ℝ}
    (hf : IsFKRRegularObjective f xStar)
    (hρ₀ : IsWellPreparedInitialLaw ρ₀ xStar)
    (hparams : IsWellPreparedIsotropicParams ρ₀ xStar lam σ ε T)
    (hβ : 0 < β) (hΔt₁ : 0 < Δt₁) (hB : 0 < B) (hM₄ : 0 < M₄) (hδ : 0 < δ)
    (hmf : ∀ (K : ℕ) [NeZero K] (Δt : ℝ), Δt ≤ Δt₁ → (K : ℝ) * Δt = T →
      (∀ k ≤ K,
        meanFieldEnergy xStar (meanFieldLaw f β Δt lam σ ρ₀ k) ≤
          max ε (meanFieldEnergy xStar ρ₀) ∧
        ‖meanFieldConsensus f β Δt lam σ ρ₀ k - xStar‖ ≤ B ∧
        ∫ x, ‖x - xStar‖ ^ 4 ∂(meanFieldLaw f β Δt lam σ ρ₀ k) ≤ M₄) ∧
      meanFieldEnergy xStar (meanFieldLaw f β Δt lam σ ρ₀ K) ≤ ε) :
    ∃ Δt₀ > 0, ∃ C_MFA > 0,
      ∀ (N K : ℕ) [NeZero N] [NeZero K] (Δt : ℝ),
        Δt ≤ Δt₀ → (K : ℝ) * Δt = T →
        ∃ Ω_δ : Set (cboCanonicalSpace d N K),
          MeasurableSet Ω_δ ∧
          (cboCanonicalLaw N K ρ₀).real Ω_δᶜ ≤ δ ∧
          IntegrableOn (fun p : cboCanonicalSpace d N K ↦
              ‖empiricalMean (isotropicEulerMaruyamaFin f β Δt lam σ K p.1 p.2) - xStar‖ ^ 2)
            Ω_δ (cboCanonicalLaw N K ρ₀) ∧
          ∫ p in Ω_δ,
              ‖empiricalMean (isotropicEulerMaruyamaFin f β Δt lam σ K p.1 p.2) - xStar‖ ^ 2
              ∂(cboCanonicalLaw N K ρ₀) ≤
            C_MFA * (N : ℝ)⁻¹ + 6 * ε := by
  let _ := hρ₀.isProbabilityMeasure
  have hlam : 0 < lam := hparams.lam_pos
  have hT : 0 < T := hparams.T_pos
  have hε : 0 < ε := hparams.ε_pos
  have hint4_0 : Integrable (fun x ↦ ‖x - xStar‖ ^ 4) ρ₀ :=
    integrable_norm_sub_pow_four_of_pow_four hρ₀.integrable_norm_pow_four xStar
  obtain ⟨A₁, hA₁, A₂, hA₂, hstep4⟩ := integral_norm_step_pow_four_le d hlam hparams.σ_pos
  obtain ⟨C_m, hC_m, hmom_sm⟩ := norm_softminPoint_sub_pow_four_le hf hβ
  set C₄ : ℝ := A₁ + A₂ * max C_m (B ^ 4) + 1
  have hC₄_pos : 0 < C₄ := by dsimp [C₄]; positivity
  have hC₄_ge1 : A₁ + A₂ * C_m ≤ C₄ := by
    dsimp [C₄]
    have := mul_le_mul_of_nonneg_left (le_max_left C_m (B ^ 4)) hA₂.le
    linarith
  have hC₄_ge2 : A₁ + A₂ * B ^ 4 ≤ C₄ := by
    dsimp [C₄]
    have := mul_le_mul_of_nonneg_left (le_max_right C_m (B ^ 4)) hA₂.le
    linarith
  set J₀ : ℝ := ∫ x, ‖x - xStar‖ ^ 4 ∂ρ₀
  have hJ₀_nn : 0 ≤ J₀ := integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) 4
  set R : ℝ := 2 * (J₀ + 1) / δ + 1
  have hR_pos : 0 < R := by dsimp [R]; positivity
  set R₄ : ℝ := Real.exp (C₄ * T) * R
  have hR₄_nn : 0 ≤ R₄ := by dsimp [R₄]; positivity
  obtain ⟨z_min, hz_min, hden⟩ := softmin_denom_lower_bound hf hβ hR₄_nn
  obtain ⟨L_s, hL_s, hlip_sm⟩ := norm_softminPoint_sub_softminPoint_sq_le hf hβ hR₄_nn
  set C_G : ℝ := 2 * σ ^ 2 * (d : ℝ) + 2 * (lam + 2 * σ ^ 2 * (d : ℝ)) * L_s
  set C_mc_fac : ℝ := 2 * (lam + 2 * σ ^ 2 * (d : ℝ))
  set C_MC : ℝ := z_min⁻¹ ^ 2 * (2 * (1 + M₄) + 2 * B ^ 2)
  set Δt₀ : ℝ := min (min Δt₁ 1) (1 / lam)
  have hΔt₀_pos : 0 < Δt₀ := lt_min (lt_min hΔt₁ zero_lt_one) (one_div_pos.mpr hlam)
  set C_MFA : ℝ := 2 * (T * Real.exp (C_G * T) * (C_mc_fac * C_MC)) + 1
  have hC_MFA_pos : 0 < C_MFA := by dsimp [C_MFA, C_mc_fac, C_MC]; positivity
  refine ⟨Δt₀, hΔt₀_pos, C_MFA, hC_MFA_pos, fun N K _ _ Δt hΔt_le hKT ↦ ?_⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne K))
  have hΔt_pos : 0 < Δt := by
    by_contra h
    push Not at h
    have : (K : ℝ) * Δt ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hK_pos.le h
    linarith
  have hΔt_le1 : Δt ≤ 1 := hΔt_le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hΔt_le_Δt₁ : Δt ≤ Δt₁ := hΔt_le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hΔt_lam : Δt * lam ≤ 1 := by
    have h1 : Δt ≤ 1 / lam := hΔt_le.trans (min_le_right _ _)
    rwa [le_div_iff₀ hlam] at h1
  obtain ⟨hmf_all, hmf_K⟩ := hmf K Δt hΔt_le_Δt₁ hKT
  obtain ⟨hint_mom, hsuper_all⟩ := coupledMomentLyapunov_integrable_and_supermartingale
    (N := N) (K := K) hf.continuous hint4_0 hΔt_pos hC₄_pos hA₁.le hA₂.le
    (hstep4 hΔt_pos hΔt_le1) (hmom_sm N) (fun k hk ↦ (hmf_all k hk).2.1) hB.le hC₄_ge1 hC₄_ge2
  have hint_Y : ∀ k ≤ K,
      Integrable (coupledMomentLyapunov (N := N) f xStar β Δt lam σ C₄ ρ₀ k)
        (cboCanonicalLaw N k ρ₀) := fun k hk ↦ by
    obtain ⟨h1, h2⟩ := hint_mom k hk
    exact (((h1.add (integrable_const 1)).add (h2.add (integrable_const 1))).const_mul _)
  have hmax := supermartingale_maximal_ineq hf.continuous hΔt_pos hC₄_pos hR_pos hint4_0 hint_Y
    (fun k hk p ↦ (hsuper_all k hk p).2)
  -- On goodEvent R k (k ≤ K), both empirical fourth moments are ≤ R₄
  have hgood_R4 : ∀ k ≤ K, ∀ p ∈ cboCouplingGoodEvent (N := N) f xStar β Δt lam σ C₄ R ρ₀ k,
      empiricalFourthMoment xStar (isotropicEulerMaruyamaFin f β Δt lam σ k p.1 p.2) ≤ R₄ ∧
      empiricalFourthMoment xStar (meanFieldParticlesFin f β Δt lam σ ρ₀ k p.1 p.2) ≤ R₄ := by
    intro k hk p hp
    have hY_le : coupledMomentLyapunov f xStar β Δt lam σ C₄ ρ₀ k p ≤ R := by
      cases k with
      | zero => exact hp
      | succ k' => exact hp.2
    have hpow_le : (1 + C₄ * Δt) ^ k ≤ Real.exp (C₄ * T) := by
      have h1 : 1 + C₄ * Δt ≤ Real.exp (C₄ * Δt) := by linarith [Real.add_one_le_exp (C₄ * Δt)]
      calc (1 + C₄ * Δt) ^ k
            ≤ (Real.exp (C₄ * Δt)) ^ k := pow_le_pow_left₀ (by positivity) h1 k
        _ = Real.exp ((k : ℝ) * (C₄ * Δt)) := by rw [← Real.exp_nat_mul]
        _ ≤ Real.exp (C₄ * T) := by
            refine Real.exp_le_exp.mpr ?_
            have hk_le : (k : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hk
            have hm := mul_le_mul_of_nonneg_right hk_le (mul_nonneg hC₄_pos.le hΔt_pos.le)
            linarith [show (K : ℝ) * (C₄ * Δt) = C₄ * T by rw [← hKT]; ring]
    have hsum_le :
        (empiricalFourthMoment xStar (isotropicEulerMaruyamaFin f β Δt lam σ k p.1 p.2) + 1) +
          (empiricalFourthMoment xStar (meanFieldParticlesFin f β Δt lam σ ρ₀ k p.1 p.2) + 1) ≤
          R₄ := by
      have h1C_pow : 0 < (1 + C₄ * Δt) ^ k := pow_pos (by positivity) k
      have hm1 := mul_le_mul_of_nonneg_left hY_le h1C_pow.le
      rw [coupledMomentLyapunov_def, mul_inv_cancel_left₀ h1C_pow.ne'] at hm1
      have hm2 := mul_le_mul_of_nonneg_right hpow_le hR_pos.le
      dsimp [R₄]
      linarith
    have hnn1 := empiricalFourthMoment_nonneg xStar
      (isotropicEulerMaruyamaFin f β Δt lam σ k p.1 p.2)
    have hnn2 := empiricalFourthMoment_nonneg xStar
      (meanFieldParticlesFin f β Δt lam σ ρ₀ k p.1 p.2)
    exact ⟨by linarith, by linarith⟩
  -- Global integrability of the coupling distance D_k for all k ≤ K
  have hD_int : ∀ k ≤ K,
      Integrable (fun p : cboCanonicalSpace d N k ↦
        (N : ℝ)⁻¹ * ∑ i : Fin N,
          ‖isotropicEulerMaruyamaFin f β Δt lam σ k p.1 p.2 i -
            meanFieldParticlesFin f β Δt lam σ ρ₀ k p.1 p.2 i‖ ^ 2)
        (cboCanonicalLaw N k ρ₀) := by
    intro k hk
    obtain ⟨hX4, hB4⟩ := hint_mom k hk
    have hdom : Integrable (fun p : cboCanonicalSpace d N k ↦
        2 * (1 + empiricalFourthMoment xStar (isotropicEulerMaruyamaFin f β Δt lam σ k p.1 p.2)) +
        2 * (1 + empiricalFourthMoment xStar (meanFieldParticlesFin f β Δt lam σ ρ₀ k p.1 p.2)))
        (cboCanonicalLaw N k ρ₀) :=
      (((integrable_const 1).add hX4).const_mul 2).add (((integrable_const 1).add hB4).const_mul 2)
    have hcont : Continuous (fun p : cboCanonicalSpace d N k ↦
        (N : ℝ)⁻¹ * ∑ i : Fin N,
          ‖isotropicEulerMaruyamaFin f β Δt lam σ k p.1 p.2 i -
            meanFieldParticlesFin f β Δt lam σ ρ₀ k p.1 p.2 i‖ ^ 2) :=
      continuous_const.mul (continuous_finsetSum _ fun i _ ↦ (continuous_norm.pow 2).comp
        (((continuous_apply i).comp
          (continuous_isotropicEulerMaruyamaFin hf.continuous β Δt lam σ k)).sub
          ((continuous_apply i).comp (continuous_meanFieldParticlesFin f β Δt lam σ ρ₀ k))))
    refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hN_pos.le)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
    have hsum :
        ∑ i : Fin N, ‖isotropicEulerMaruyamaFin f β Δt lam σ k p.1 p.2 i -
            meanFieldParticlesFin f β Δt lam σ ρ₀ k p.1 p.2 i‖ ^ 2 ≤
          ∑ i : Fin N, (2 * (1 + ‖isotropicEulerMaruyamaFin f β Δt lam σ k p.1 p.2 i - xStar‖ ^ 4) +
            2 * (1 + ‖meanFieldParticlesFin f β Δt lam σ ρ₀ k p.1 p.2 i - xStar‖ ^ 4)) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      set a := ‖isotropicEulerMaruyamaFin f β Δt lam σ k p.1 p.2 i - xStar‖
      set b := ‖meanFieldParticlesFin f β Δt lam σ ρ₀ k p.1 p.2 i - xStar‖
      have htri : ‖isotropicEulerMaruyamaFin f β Δt lam σ k p.1 p.2 i -
          meanFieldParticlesFin f β Δt lam σ ρ₀ k p.1 p.2 i‖ ≤ a + b := by
        simpa only [norm_sub_rev xStar (meanFieldParticlesFin f β Δt lam σ ρ₀ k p.1 p.2 i)] using
          norm_sub_le_norm_sub_add_norm_sub (isotropicEulerMaruyamaFin f β Δt lam σ k p.1 p.2 i)
            xStar (meanFieldParticlesFin f β Δt lam σ ρ₀ k p.1 p.2 i)
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith only [hsq, sq_nonneg (a - b), sq_nonneg (a ^ 2 - 1), sq_nonneg (b ^ 2 - 1)]
    calc
      (N : ℝ)⁻¹ * ∑ i : Fin N,
          ‖isotropicEulerMaruyamaFin f β Δt lam σ k p.1 p.2 i -
            meanFieldParticlesFin f β Δt lam σ ρ₀ k p.1 p.2 i‖ ^ 2
        ≤ (N : ℝ)⁻¹ * ∑ i : Fin N,
            (2 * (1 + ‖isotropicEulerMaruyamaFin f β Δt lam σ k p.1 p.2 i - xStar‖ ^ 4) +
              2 * (1 + ‖meanFieldParticlesFin f β Δt lam σ ρ₀ k p.1 p.2 i - xStar‖ ^ 4)) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hN_pos.le)
      _ = 2 * (1 + empiricalFourthMoment xStar (isotropicEulerMaruyamaFin f β Δt lam σ k p.1 p.2)) +
          2 * (1 + empiricalFourthMoment xStar
            (meanFieldParticlesFin f β Δt lam σ ρ₀ k p.1 p.2)) := by
          rw [empiricalFourthMoment_def, empiricalFourthMoment_def,
            Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, mul_one]
          field_simp [hN_pos.ne']
  -- Gronwall bound on E_k for all k ≤ K
  let Eseq : ℕ → ℝ := fun k ↦
    ∫ p in cboCouplingGoodEvent (N := N) f xStar β Δt lam σ C₄ R ρ₀ k,
      (N : ℝ)⁻¹ * ∑ i : Fin N,
        ‖isotropicEulerMaruyamaFin f β Δt lam σ k p.1 p.2 i -
          meanFieldParticlesFin f β Δt lam σ ρ₀ k p.1 p.2 i‖ ^ 2
      ∂(cboCanonicalLaw N k ρ₀)
  have hE0 : Eseq 0 = 0 := by
    dsimp [Eseq]
    simp
  have hE_step (k : ℕ) (hk : k < K) :
      Eseq (k + 1) ≤ (1 + C_G * Δt) * Eseq k + (C_mc_fac * C_MC * (N : ℝ)⁻¹) * Δt := by
    have hint4_k := integrable_norm_sub_pow_four_meanFieldLaw (f := f) hint4_0 β Δt lam σ k
    obtain ⟨hMC_int, hMC_le⟩ := monte_carlo_softmin_error_on_goodEvent
      (N := N) hf hβ hz_min (hden N) k hint4_k (hmf_all k hk.le).2.2 (hmf_all k hk.le).2.1
      (fun p hp ↦ (hgood_R4 k hk.le p hp).2)
    have hgr := localized_coupling_gronwall_step hf hΔt_pos hlam hΔt_lam (hlip_sm N) k
      (hgood_R4 k hk.le) (hD_int k hk.le) (hD_int (k + 1) hk) hMC_int hMC_le
    linarith only [hgr]
  have hE_K : Eseq K ≤ T * Real.exp (C_G * T) * (C_mc_fac * C_MC) * (N : ℝ)⁻¹ := by
    have hgr := discrete_gronwall_zero_init
      (a := C_G) (b := C_mc_fac * C_MC * (N : ℝ)⁻¹) (Δt := Δt) (K := K)
      (by dsimp [C_G]; positivity) (by dsimp [C_mc_fac, C_MC]; positivity)
      hΔt_pos.le hE0 hE_step K le_rfl
    have hpow_le : (1 + C_G * Δt) ^ K ≤ Real.exp (C_G * T) := by
      have h1 : 1 + C_G * Δt ≤ Real.exp (C_G * Δt) := by linarith [Real.add_one_le_exp (C_G * Δt)]
      calc (1 + C_G * Δt) ^ K
            ≤ (Real.exp (C_G * Δt)) ^ K := pow_le_pow_left₀ (by dsimp [C_G]; positivity) h1 K
        _ = Real.exp ((K : ℝ) * (C_G * Δt)) := by rw [← Real.exp_nat_mul]
        _ = Real.exp (C_G * T) := by congr 1; rw [← hKT]; ring
    have hmul := mul_le_mul_of_nonneg_left hpow_le hT.le
    have hmul2 := mul_le_mul_of_nonneg_right hmul (by dsimp [C_mc_fac, C_MC]; positivity :
      0 ≤ C_mc_fac * C_MC * (N : ℝ)⁻¹)
    rw [hKT] at hgr
    linarith only [hgr, hmul2]
  -- Assemble the final good event Ω_δ = cboCouplingGoodEvent ... K
  let Ω_δ := cboCouplingGoodEvent (N := N) f xStar β Δt lam σ C₄ R ρ₀ K
  let PK := cboCanonicalLaw N K ρ₀
  have hΩ_meas : MeasurableSet Ω_δ :=
    measurableSet_cboCouplingGoodEvent hf.continuous xStar β Δt lam σ C₄ R ρ₀ K
  have hcompl_δ : PK.real Ω_δᶜ ≤ δ := by
    have hmaxK := hmax K le_rfl
    have hY_nn : 0 ≤ ∫ p in Ω_δ, coupledMomentLyapunov f xStar β Δt lam σ C₄ ρ₀ K p ∂PK :=
      setIntegral_nonneg hΩ_meas fun p _ ↦
        coupledMomentLyapunov_nonneg f xStar (by positivity) ρ₀ K p
    have hRP : R * PK.real Ω_δᶜ ≤ 2 * (J₀ + 1) := by linarith only [hmaxK, hY_nn]
    have h2J : 2 * (J₀ + 1) ≤ R * δ := by
      dsimp [R]
      have he : (2 * (J₀ + 1) / δ + 1) * δ = 2 * (J₀ + 1) + δ := by field_simp [hδ.ne']
      linarith only [he, hδ]
    have hRP_le : R * PK.real Ω_δᶜ ≤ R * δ := hRP.trans h2J
    exact le_of_mul_le_mul_left hRP_le hR_pos
  -- Bound ‖empiricalMean X_K - xStar‖^2 ≤ 2 * D_K + 2 * (N⁻¹ ∑ ‖Xbar_K i - xStar‖^2)
  have hXbar_sq_int : Integrable (fun p : cboCanonicalSpace d N K ↦
      (N : ℝ)⁻¹ * ∑ i : Fin N,
        ‖meanFieldParticlesFin f β Δt lam σ ρ₀ K p.1 p.2 i - xStar‖ ^ 2) PK := by
    have hmp_law : MeasurePreserving
        (fun p : cboCanonicalSpace d N K ↦ meanFieldParticlesFin f β Δt lam σ ρ₀ K p.1 p.2)
        PK (Measure.pi fun _ : Fin N ↦ meanFieldLaw f β Δt lam σ ρ₀ K) :=
      ⟨(continuous_meanFieldParticlesFin f β Δt lam σ ρ₀ K).measurable,
        hasLaw_meanFieldParticlesFin f β Δt lam σ ρ₀ K⟩
    have hint2_K := integrable_norm_sub_sq_of_pow_four
      (integrable_norm_sub_pow_four_meanFieldLaw (f := f) hint4_0 β Δt lam σ K)
    refine (integrable_finsetSum _ fun i _ ↦ ?_).const_mul _
    exact ((measurePreserving_eval (fun _ : Fin N ↦ meanFieldLaw f β Δt lam σ ρ₀ K) i).comp
      hmp_law).integrable_comp_of_integrable hint2_K
  have hXbar_sq_val :
      ∫ p : cboCanonicalSpace d N K,
          (N : ℝ)⁻¹ * ∑ i : Fin N,
            ‖meanFieldParticlesFin f β Δt lam σ ρ₀ K p.1 p.2 i - xStar‖ ^ 2 ∂PK =
        2 * meanFieldEnergy xStar (meanFieldLaw f β Δt lam σ ρ₀ K) := by
    have hmp_law : MeasurePreserving
        (fun p : cboCanonicalSpace d N K ↦ meanFieldParticlesFin f β Δt lam σ ρ₀ K p.1 p.2)
        PK (Measure.pi fun _ : Fin N ↦ meanFieldLaw f β Δt lam σ ρ₀ K) :=
      ⟨(continuous_meanFieldParticlesFin f β Δt lam σ ρ₀ K).measurable,
        hasLaw_meanFieldParticlesFin f β Δt lam σ ρ₀ K⟩
    have hint2_K := integrable_norm_sub_sq_of_pow_four
      (integrable_norm_sub_pow_four_meanFieldLaw (f := f) hint4_0 β Δt lam σ K)
    have hi_int (i : Fin N) :
        Integrable (fun p : cboCanonicalSpace d N K ↦
          ‖meanFieldParticlesFin f β Δt lam σ ρ₀ K p.1 p.2 i - xStar‖ ^ 2) PK :=
      ((measurePreserving_eval (fun _ : Fin N ↦ meanFieldLaw f β Δt lam σ ρ₀ K) i).comp
        hmp_law).integrable_comp_of_integrable hint2_K
    rw [integral_const_mul, MeasureTheory.integral_finsetSum _ fun i _ ↦ hi_int i]
    have hi_val (i : Fin N) :
        ∫ p : cboCanonicalSpace d N K,
            ‖meanFieldParticlesFin f β Δt lam σ ρ₀ K p.1 p.2 i - xStar‖ ^ 2 ∂PK =
          ∫ x, ‖x - xStar‖ ^ 2 ∂(meanFieldLaw f β Δt lam σ ρ₀ K) :=
      integral_comp_measurePreserving
        ((measurePreserving_eval (fun _ : Fin N ↦ meanFieldLaw f β Δt lam σ ρ₀ K) i).comp hmp_law)
        hint2_K.aestronglyMeasurable
    simp_rw [hi_val, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [meanFieldEnergy_def]
    field_simp [hN_pos.ne']
  have hpt_emp (p : cboCanonicalSpace d N K) :
      ‖empiricalMean (isotropicEulerMaruyamaFin f β Δt lam σ K p.1 p.2) - xStar‖ ^ 2 ≤
        2 * ((N : ℝ)⁻¹ * ∑ i : Fin N,
          ‖isotropicEulerMaruyamaFin f β Δt lam σ K p.1 p.2 i -
            meanFieldParticlesFin f β Δt lam σ ρ₀ K p.1 p.2 i‖ ^ 2) +
        2 * ((N : ℝ)⁻¹ * ∑ i : Fin N,
          ‖meanFieldParticlesFin f β Δt lam σ ρ₀ K p.1 p.2 i - xStar‖ ^ 2) := by
    set x := isotropicEulerMaruyamaFin f β Δt lam σ K p.1 p.2
    set xbar := meanFieldParticlesFin f β Δt lam σ ρ₀ K p.1 p.2
    have hsub : empiricalMean x - xStar = (N : ℝ)⁻¹ • ∑ i : Fin N, (x i - xStar) := by
      rw [empiricalMean_def, Finset.sum_sub_distrib, smul_sub, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
        inv_mul_cancel₀ hN_pos.ne', one_smul]
    have h1 : ‖empiricalMean x - xStar‖ ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, ‖x i - xStar‖ := by
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hN_pos)]
      exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hN_pos.le)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin N ↦ (1 : ℝ))
      (fun i ↦ ‖x i - xStar‖)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at hcs
    have h2 : ‖empiricalMean x - xStar‖ ^ 2 ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, ‖x i - xStar‖ ^ 2 := by
      have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
      rw [mul_pow] at hsq
      have hmul := mul_le_mul_of_nonneg_left hcs (sq_nonneg (N : ℝ)⁻¹)
      have he : (N : ℝ)⁻¹ ^ 2 * ((N : ℝ) * ∑ i : Fin N, ‖x i - xStar‖ ^ 2) =
          (N : ℝ)⁻¹ * ∑ i : Fin N, ‖x i - xStar‖ ^ 2 := by field_simp [hN_pos.ne']
      linarith only [hsq, hmul, he]
    have h3 : ∑ i : Fin N, ‖x i - xStar‖ ^ 2 ≤
        ∑ i : Fin N, (2 * ‖x i - xbar i‖ ^ 2 + 2 * ‖xbar i - xStar‖ ^ 2) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have htri := norm_sub_le_norm_sub_add_norm_sub (x i) (xbar i) xStar
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith only [hsq, sq_nonneg (‖x i - xbar i‖ - ‖xbar i - xStar‖)]
    have h4 := mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr hN_pos.le)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h4
    linarith only [h2, h4]
  have hrhs_int : Integrable (fun p : cboCanonicalSpace d N K ↦
      2 * ((N : ℝ)⁻¹ * ∑ i : Fin N,
        ‖isotropicEulerMaruyamaFin f β Δt lam σ K p.1 p.2 i -
          meanFieldParticlesFin f β Δt lam σ ρ₀ K p.1 p.2 i‖ ^ 2) +
      2 * ((N : ℝ)⁻¹ * ∑ i : Fin N,
        ‖meanFieldParticlesFin f β Δt lam σ ρ₀ K p.1 p.2 i - xStar‖ ^ 2)) PK :=
    ((hD_int K le_rfl).const_mul 2).add (hXbar_sq_int.const_mul 2)
  have hemp_cont : Continuous (fun p : cboCanonicalSpace d N K ↦
      ‖empiricalMean (isotropicEulerMaruyamaFin f β Δt lam σ K p.1 p.2) - xStar‖ ^ 2) :=
    (continuous_norm.pow 2).comp ((continuous_empiricalMean.comp
      (continuous_isotropicEulerMaruyamaFin hf.continuous β Δt lam σ K)).sub continuous_const)
  have hemp_intOn : IntegrableOn (fun p : cboCanonicalSpace d N K ↦
      ‖empiricalMean (isotropicEulerMaruyamaFin f β Δt lam σ K p.1 p.2) - xStar‖ ^ 2) Ω_δ PK := by
    refine hrhs_int.integrableOn.mono' hemp_cont.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hpt_emp p
  refine ⟨Ω_δ, hΩ_meas, hcompl_δ, hemp_intOn, ?_⟩
  have hD_int_on : IntegrableOn (fun p : cboCanonicalSpace d N K ↦
      (N : ℝ)⁻¹ * ∑ i : Fin N,
        ‖isotropicEulerMaruyamaFin f β Δt lam σ K p.1 p.2 i -
          meanFieldParticlesFin f β Δt lam σ ρ₀ K p.1 p.2 i‖ ^ 2) Ω_δ PK :=
    (hD_int K le_rfl).integrableOn
  have hXbar_int_on : IntegrableOn (fun p : cboCanonicalSpace d N K ↦
      (N : ℝ)⁻¹ * ∑ i : Fin N,
        ‖meanFieldParticlesFin f β Δt lam σ ρ₀ K p.1 p.2 i - xStar‖ ^ 2) Ω_δ PK :=
    hXbar_sq_int.integrableOn
  have hmono := setIntegral_mono_on hemp_intOn hrhs_int.integrableOn hΩ_meas fun p _ ↦ hpt_emp p
  rw [integral_add (hD_int_on.const_mul 2) (hXbar_int_on.const_mul 2),
    integral_const_mul (2 : ℝ), integral_const_mul (2 : ℝ)] at hmono
  have hXbar_on_le :
      ∫ p in Ω_δ, (N : ℝ)⁻¹ * ∑ i : Fin N,
          ‖meanFieldParticlesFin f β Δt lam σ ρ₀ K p.1 p.2 i - xStar‖ ^ 2 ∂PK ≤
        2 * ε := by
    have h1 := setIntegral_le_integral (s := Ω_δ) hXbar_sq_int (ae_of_all _ fun _ ↦
      mul_nonneg (inv_nonneg.mpr hN_pos.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    rw [hXbar_sq_val] at h1
    linarith only [h1, hmf_K]
  have h1N : 0 ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr hN_pos.le
  dsimp [C_MFA]
  linarith only [hmono, hE_K, hXbar_on_le, h1N, hε]

end PaperLib.ConsensusBased
