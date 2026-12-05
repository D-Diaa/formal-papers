module

public import PaperLib.Analysis.Fourier.SpectralConcentration.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import TauCeti.Analysis.Analytic.Inverse
import TauCeti.Analysis.Analytic.Order
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Small-Window Analytic Expansion of Paley–Wiener Interval Concentration

Building on `PaperLib.Analysis.Fourier.SpectralConcentration.Basic`, this module establishes the
local real-analyticity and small-window Taylor asymptotics of
`MeasureTheory.Lp.paleyWienerConcentration` via a rank-one Schur-complement perturbation of the
finite-interval sinc integral operator on $L^2([-1, 1], \mathbb{R})$:

1. **Fourier--operator correspondence**: for $s > 0$, frequency rescaling $\xi = t / 2$ and
   Fubini's theorem express $\int_{-s/2}^{s/2} |f(x)|^2\,\mathrm{d}x$ for
   $f \in \mathrm{PW}^2_{1/2}$ in terms of the real symmetric kernel operator
   $(T_s \varphi)(t) = \frac{1}{2} \int_{-1}^1 \mathrm{sinc}\bigl(\frac{\pi s(t - t')}{2}\bigr)
   \varphi(t')\,\mathrm{d}t'$ on $L^2([-1, 1], \mathbb{R})$.
2. **Entire operator series and rank-one splitting**: the Taylor series of $\mathrm{sinc}$ yields an
   entire operator power series $T_s = P_0 + s^2 A_1 + O(s^4)$ around $s = 0$, where $P_0$ is the
   rank-one orthogonal projection onto constants and $\langle A_1 e_0, e_0\rangle = -\pi^2/36$.
3. **Schur complement and analytic implicit root**: splitting $L^2([-1, 1]) = \mathbb{R} e_0 \oplus
   e_0^\perp$ and applying `AnalyticAt.exists_analyticAt_eventually_eq_zero_iff` to the Schur
   complement $F(s, \mu) = 0$ produces an even real-analytic eigenvalue branch
   $\mu(s) = 1 - \frac{\pi^2}{36}s^2 + O(s^4)$ and eigenvector $v(s) = e_0 + w(s)$ near $s = 0$.
   Orthogonal decomposition along $v(s)$ and $v(s)^\perp$ identifies $\lambda_{1/2}(s) = s\,\mu(s)$
   for small $s > 0$, yielding $\lambda_{1/2}(s) = s - \frac{\pi^2}{36}s^3 + O(s^5)$ and
   $\lambda_{1/2}'(s) = 1 - \frac{\pi^2}{12}s^2 + O(s^4)$ as $s \to 0^+$, together with general
   bandwidth-$B$ versions and quantitative calibration bounds.

## Main declarations

* `MeasureTheory.Lp.exists_analyticOnNhd_eq_paleyWienerConcentration_half`
* `MeasureTheory.Lp.eventually_analyticAt_paleyWienerConcentration_half`,
  `MeasureTheory.Lp.eventually_differentiableAt_paleyWienerConcentration_half`,
  `MeasureTheory.Lp.eventually_analyticAt_paleyWienerConcentration`,
  `MeasureTheory.Lp.eventually_differentiableAt_paleyWienerConcentration`
* `MeasureTheory.Lp.isBigO_paleyWienerConcentration_half_sub`,
  `MeasureTheory.Lp.isBigO_deriv_paleyWienerConcentration_half_sub`,
  `MeasureTheory.Lp.isBigO_paleyWienerConcentration_sub`,
  `MeasureTheory.Lp.isBigO_deriv_paleyWienerConcentration_sub`
* `MeasureTheory.Lp.tendsto_paleyWienerConcentration_half_div_zero_right`,
  `MeasureTheory.Lp.tendsto_paleyWienerConcentration_div_zero_right`,
  `MeasureTheory.Lp.tendsto_deriv_paleyWienerConcentration_half_zero_right`,
  `MeasureTheory.Lp.tendsto_deriv_paleyWienerConcentration_zero_right`
* `MeasureTheory.Lp.exists_small_window_bounds_paleyWienerConcentration_half`
-/

public section
noncomputable section

open MeasureTheory Real Set Filter
open scoped ENNReal NNReal Pointwise Topology InnerProductSpace

namespace MeasureTheory.Lp

section Helpers

private lemma hasSum_real_sinc (x : ℝ) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n * x ^ (2 * n) / (Nat.factorial (2 * n + 1) : ℝ))
      (Real.sinc x) := by
  by_cases hx : x = 0
  · subst hx; rw [Real.sinc_zero]
    convert hasSum_single (0 : ℕ) (f := fun n : ℕ ↦
        (-1 : ℝ) ^ n * (0 : ℝ) ^ (2 * n) / (Nat.factorial (2 * n + 1) : ℝ)) fun n hn ↦ by
      rw [zero_pow (by omega : 2 * n ≠ 0), mul_zero, zero_div]
    norm_num
  · rw [Real.sinc_of_ne_zero hx]
    refine ((Real.hasSum_sin x).div_const x).congr_fun fun n ↦ ?_
    rw [pow_succ]; field_simp [hx]

private lemma sinc_eq_half_integral_cos_local (r : ℝ) :
    Real.sinc r = (2 : ℝ)⁻¹ * ∫ u in (-1 : ℝ)..1, Real.cos (u * r) := by
  by_cases hr : r = 0
  · subst hr; simp; norm_num
  · rw [Real.sinc_of_ne_zero hr]
    have hd : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ Real.sin (t * r) / r) (Real.cos (u * r)) u := fun u _ ↦ by
      convert (((hasDerivAt_id' u).mul_const r).sin).div_const r using 1; field_simp [hr]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun u : ℝ ↦ Real.cos (u * r)).intervalIntegrable (-1) 1)]
    simp [Real.sin_neg]; ring

private lemma integral_Icc_neg_one_one_cexp_mul_I (r : ℝ) :
    ∫ u in Set.Icc (-1 : ℝ) 1, Complex.exp ((r * u : ℝ) * Complex.I) =
      ((2 * Real.sinc r : ℝ) : ℂ) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  have heq : (fun u : ℝ ↦ Complex.exp ((r * u : ℝ) * Complex.I)) =
      fun u : ℝ ↦ (Real.cos (u * r) : ℂ) + Complex.I * (Real.sin (u * r) : ℂ) := by
    ext u; rw [Complex.exp_mul_I, mul_comm r u, Complex.ofReal_cos, Complex.ofReal_sin]; ring
  rw [heq, intervalIntegral.integral_add
    ((by fun_prop : Continuous fun u : ℝ ↦ (Real.cos (u * r) : ℂ)).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun u : ℝ ↦
      Complex.I * (Real.sin (u * r) : ℂ)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_ofReal]
  have hsin0 : ∫ u in (-1 : ℝ)..1, Real.sin (u * r) = 0 := by
    have hneg := intervalIntegral.integral_comp_neg (a := -1) (b := 1)
      (fun u : ℝ ↦ Real.sin (u * r))
    simp only [neg_neg, neg_mul, Real.sin_neg, intervalIntegral.integral_neg] at hneg
    linarith
  have hcos : ∫ u in (-1 : ℝ)..1, Real.cos (u * r) = 2 * Real.sinc r := by
    rw [sinc_eq_half_integral_cos_local r]; ring
  rw [hsin0, hcos]; simp

private abbrev I_unit : Set ℝ := Set.Icc (-1 : ℝ) 1

private abbrev μ_unit : Measure ℝ := volume.restrict I_unit

private instance instIsFiniteMeasure_μ_unit : IsFiniteMeasure μ_unit :=
  ⟨by simp [μ_unit, I_unit, Real.volume_Icc]⟩

private lemma μ_unit_real_univ : μ_unit.real Set.univ = 2 := by
  simp only [μ_unit, I_unit, measureReal_restrict_apply MeasurableSet.univ, univ_inter,
    Real.volume_real_Icc]
  norm_num

private abbrev H_unit : Type := Lp ℝ 2 μ_unit

private def e₀ : H_unit := (memLp_const ((Real.sqrt 2)⁻¹ : ℝ)).toLp fun _ : ℝ ↦ (Real.sqrt 2)⁻¹

private lemma e₀_ae : (e₀ : ℝ → ℝ) =ᵐ[μ_unit] fun _ : ℝ ↦ (Real.sqrt 2)⁻¹ :=
  (memLp_const ((Real.sqrt 2)⁻¹ : ℝ)).coeFn_toLp

private lemma norm_e₀_sq : ‖e₀‖ ^ 2 = 1 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq e₀]
  have hcongr : ∫ t : ℝ, ‖e₀ t‖ ^ 2 ∂μ_unit = ∫ _ : ℝ, (2 : ℝ)⁻¹ ∂μ_unit :=
    integral_congr_ae (e₀_ae.mono fun t ht ↦ by
      dsimp only at ht ⊢
      rw [ht, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)), inv_pow,
        Real.sq_sqrt (by norm_num)])
  rw [hcongr, integral_const, smul_eq_mul, μ_unit_real_univ]; norm_num

private lemma norm_e₀ : ‖e₀‖ = 1 :=
  (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [norm_e₀_sq, one_pow])

private lemma inner_e₀ (φ : H_unit) : ⟪e₀, φ⟫_ℝ = (Real.sqrt 2)⁻¹ * ∫ t : ℝ, φ t ∂μ_unit := by
  rw [L2.inner_def, ← integral_const_mul]
  refine integral_congr_ae (e₀_ae.mono fun t ht ↦ ?_)
  dsimp only at ht ⊢; rw [RCLike.inner_apply, conj_trivial, ht, mul_comm]

private lemma ext_of_inner_eq {X Y : H_unit →L[ℝ] H_unit}
    (h : ∀ φ ψ : H_unit, ⟪X φ, ψ⟫_ℝ = ⟪Y φ, ψ⟫_ℝ) : X = Y := by
  ext1 φ
  have h0 : ⟪X φ - Y φ, X φ - Y φ⟫_ℝ = 0 := by rw [inner_sub_left, h φ _, sub_self]
  exact sub_eq_zero.mp ((@inner_self_eq_zero ℝ H_unit _ _ _).mp h0)

private lemma two_smul_Icc_half : (2 : ℝ) • Set.Icc (-(1 / 2 : ℝ)) (1 / 2) = I_unit := by
  ext t; simp only [mem_smul_set, smul_eq_mul, I_unit, mem_Icc]
  exact ⟨fun ⟨_, ⟨h1, h2⟩, ht⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨h1, h2⟩ ↦ ⟨2⁻¹ * t, ⟨by linarith, by linarith⟩, by ring⟩⟩

private lemma half_smul_I_unit : (2⁻¹ : ℝ) • I_unit = Set.Icc (-(1 / 2 : ℝ)) (1 / 2) := by
  ext ξ; simp only [mem_smul_set, smul_eq_mul, I_unit, mem_Icc]
  exact ⟨fun ⟨_, ⟨h1, h2⟩, hξ⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨h1, h2⟩ ↦ ⟨2 * ξ, ⟨by linarith, by linarith⟩, by ring⟩⟩

private lemma inv_sqrt_two_mul_two_complex :
    (2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ) = (Real.sqrt 2 : ℂ)⁻¹ := by
  have hs2 : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hsq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    norm_cast; exact Real.mul_self_sqrt (by norm_num)
  rw [← hsq, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hs2, mul_one]

end Helpers

section KernelOperator

private def kernelFun (K : ℝ × ℝ → ℝ) (φ : H_unit) (t : ℝ) : ℝ :=
  ∫ t' : ℝ, K (t, t') * φ t' ∂μ_unit

private lemma integrable_kernel_mul (K : ℝ × ℝ → ℝ) (hK : Continuous K) (φ : H_unit) (t : ℝ) :
    Integrable (fun t' : ℝ ↦ K (t, t') * φ t') μ_unit := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hK.comp (continuous_const.prodMk continuous_id)).continuousOn
  refine (((Lp.memLp φ).integrable one_le_two).norm.const_mul C).mono'
    (((hK.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable).mul
      (Lp.aestronglyMeasurable φ))
    ((ae_restrict_iff' measurableSet_Icc).mpr (.of_forall fun t' ht' ↦ by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hC t' ht') (norm_nonneg _)))

private lemma continuousOn_kernelFun (K : ℝ × ℝ → ℝ) (hK : Continuous K) (φ : H_unit) :
    ContinuousOn (kernelFun K φ) I_unit := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hK.continuousOn
  refine continuousOn_of_dominated (bound := fun t' : ℝ ↦ C * ‖φ t'‖)
    (fun t _ ↦ ((hK.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable).mul
      (Lp.aestronglyMeasurable φ))
    (fun t ht ↦ (ae_restrict_iff' measurableSet_Icc).mpr (.of_forall fun t' ht' ↦ by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hC (t, t') ⟨ht, ht'⟩) (norm_nonneg _)))
    (((Lp.memLp φ).integrable one_le_two).norm.const_mul C)
    (.of_forall fun _ ↦
      ((hK.comp (continuous_id.prodMk continuous_const)).continuousOn).mul continuousOn_const)

private lemma kernelFun_bound (K : ℝ × ℝ → ℝ) {M : ℝ}
    (hM : ∀ t ∈ I_unit, ∀ t' ∈ I_unit, |K (t, t')| ≤ M) (φ : H_unit) :
    ∀ᵐ t ∂μ_unit, ‖kernelFun K φ t‖ ≤ M * Real.sqrt 2 * ‖φ‖ := by
  have hφ_int : Integrable (fun t' : ℝ ↦ ‖φ t'‖) μ_unit := ((Lp.memLp φ).integrable one_le_two).norm
  have hL1 := Lp.integral_norm_le_mul_norm φ
  have hsqrt : (μ_unit Set.univ ^ (1 - 1 / (2 : ℝ≥0∞).toReal)).toReal = Real.sqrt 2 := by
    have huniv : μ_unit Set.univ = ENNReal.ofReal 2 := by
      simp [μ_unit, I_unit, Real.volume_Icc]; norm_num
    have h2t : (2 : ℝ≥0∞).toReal = 2 := by simp
    have h2r : ENNReal.ofReal 2 ^ (1 - 1 / (2 : ℝ≥0∞).toReal) =
        ENNReal.ofReal (2 ^ (1 / 2 : ℝ)) := by
      rw [h2t, show (1 - 1 / (2 : ℝ)) = 1 / 2 by norm_num, ENNReal.ofReal_rpow_of_pos (by norm_num)]
    rw [huniv, h2r, ENNReal.toReal_ofReal (by positivity), Real.sqrt_eq_rpow]
  rw [hsqrt] at hL1
  have hM0 : 0 ≤ M := (abs_nonneg (K (0, 0))).trans (hM 0 (by simp [I_unit]) 0 (by simp [I_unit]))
  refine (ae_restrict_iff' measurableSet_Icc).mpr (.of_forall fun t ht ↦ ?_)
  have hmono : ∫ t' : ℝ, ‖K (t, t') * φ t'‖ ∂μ_unit ≤ ∫ t' : ℝ, M * ‖φ t'‖ ∂μ_unit :=
    integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) (hφ_int.const_mul M)
      ((ae_restrict_iff' measurableSet_Icc).mpr (.of_forall fun t' ht' ↦ by
        dsimp only; rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hM t ht t' ht') (norm_nonneg _)))
  calc ‖kernelFun K φ t‖ ≤ ∫ t' : ℝ, ‖K (t, t') * φ t'‖ ∂μ_unit := norm_integral_le_integral_norm _
    _ ≤ ∫ t' : ℝ, M * ‖φ t'‖ ∂μ_unit := hmono
    _ = M * ∫ t' : ℝ, ‖φ t'‖ ∂μ_unit := integral_const_mul _ _
    _ ≤ M * (Real.sqrt 2 * ‖φ‖) := mul_le_mul_of_nonneg_left hL1 hM0
    _ = M * Real.sqrt 2 * ‖φ‖ := by ring

private lemma memLp_kernelFun (K : ℝ × ℝ → ℝ) (hK : Continuous K) {M : ℝ}
    (hM : ∀ t ∈ I_unit, ∀ t' ∈ I_unit, |K (t, t')| ≤ M) (φ : H_unit) :
    MemLp (kernelFun K φ) 2 μ_unit :=
  (MemLp.of_bound ((continuousOn_kernelFun K hK φ).aestronglyMeasurable measurableSet_Icc)
    (M * Real.sqrt 2 * ‖φ‖) (kernelFun_bound K hM φ)).mono_exponent le_top

private lemma norm_kernelFun_toLp_le (K : ℝ × ℝ → ℝ) (hK : Continuous K) {M : ℝ}
    (hM : ∀ t ∈ I_unit, ∀ t' ∈ I_unit, |K (t, t')| ≤ M) (φ : H_unit) :
    ‖(memLp_kernelFun K hK hM φ).toLp (kernelFun K φ)‖ ≤ 2 * M * ‖φ‖ := by
  have hM0 : 0 ≤ M := (abs_nonneg (K (0, 0))).trans (hM 0 (by simp [I_unit]) 0 (by simp [I_unit]))
  have hmem := memLp_kernelFun K hK hM φ
  have h1 : ∫ t : ℝ, ‖(hmem.toLp (kernelFun K φ)) t‖ ^ 2 ∂μ_unit ≤
      ∫ _ : ℝ, (M * Real.sqrt 2 * ‖φ‖) ^ 2 ∂μ_unit := by
    refine integral_mono_ae ((Lp.memLp (hmem.toLp (kernelFun K φ))).norm).integrable_sq
      (integrable_const _) ?_
    filter_upwards [hmem.coeFn_toLp, kernelFun_bound K hM φ] with t ht hbd
    rw [ht]; exact pow_le_pow_left₀ (norm_nonneg _) hbd 2
  rw [Lp.integral_norm_sq_eq_norm_sq, integral_const, smul_eq_mul, μ_unit_real_univ] at h1
  have hsq : ‖hmem.toLp (kernelFun K φ)‖ ^ 2 ≤ (2 * M * ‖φ‖) ^ 2 :=
    h1.trans_eq (by rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring)
  exact le_of_sq_le_sq hsq (by positivity)

private def kernelOp (K : ℝ × ℝ → ℝ) (hK : Continuous K) (M : ℝ)
    (hM : ∀ t ∈ I_unit, ∀ t' ∈ I_unit, |K (t, t')| ≤ M) : H_unit →L[ℝ] H_unit :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦ (memLp_kernelFun K hK hM φ).toLp (kernelFun K φ)
      map_add' := fun φ ψ ↦ Lp.ext (by
        filter_upwards [(memLp_kernelFun K hK hM (φ + ψ)).coeFn_toLp,
          (memLp_kernelFun K hK hM φ).coeFn_toLp, (memLp_kernelFun K hK hM ψ).coeFn_toLp,
          Lp.coeFn_add ((memLp_kernelFun K hK hM φ).toLp (kernelFun K φ))
            ((memLp_kernelFun K hK hM ψ).toLp (kernelFun K ψ))] with t ht1 ht2 ht3 hlp
        rw [ht1, hlp, Pi.add_apply, ht2, ht3]
        dsimp only [kernelFun]
        have hcongr : ∫ t' : ℝ, K (t, t') * (φ + ψ) t' ∂μ_unit =
            ∫ t' : ℝ, (K (t, t') * φ t' + K (t, t') * ψ t') ∂μ_unit := by
          refine integral_congr_ae ((Lp.coeFn_add (μ := μ_unit) φ ψ).mono fun t' ht' ↦ ?_)
          dsimp only at ht' ⊢; rw [ht', Pi.add_apply, mul_add]
        rw [hcongr, integral_add (integrable_kernel_mul K hK φ t)
          (integrable_kernel_mul K hK ψ t)])
      map_smul' := fun c φ ↦ Lp.ext (by
        filter_upwards [(memLp_kernelFun K hK hM (c • φ)).coeFn_toLp,
          (memLp_kernelFun K hK hM φ).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_kernelFun K hK hM φ).toLp (kernelFun K φ))] with t ht1 ht2 hlp
        rw [ht1, RingHom.id_apply, hlp, Pi.smul_apply, smul_eq_mul, ht2]
        dsimp only [kernelFun]
        have hcongr : ∫ t' : ℝ, K (t, t') * (c • φ) t' ∂μ_unit =
            ∫ t' : ℝ, c * (K (t, t') * φ t') ∂μ_unit := by
          refine integral_congr_ae ((Lp.coeFn_smul (μ := μ_unit) c φ).mono fun t' ht' ↦ ?_)
          dsimp only at ht' ⊢; rw [ht', Pi.smul_apply, smul_eq_mul]; ring
        rw [hcongr, integral_const_mul]) }
    (2 * M)
    (norm_kernelFun_toLp_le K hK hM)

private lemma norm_kernelOp_le (K : ℝ × ℝ → ℝ) (hK : Continuous K) (M : ℝ)
    (hM : ∀ t ∈ I_unit, ∀ t' ∈ I_unit, |K (t, t')| ≤ M) :
    ‖kernelOp K hK M hM‖ ≤ 2 * M :=
  LinearMap.mkContinuous_norm_le _
    (mul_nonneg (by norm_num) ((abs_nonneg (K (0, 0))).trans (hM 0 (by simp) 0 (by simp)))) _

private lemma integrable_kernel_prod (K : ℝ × ℝ → ℝ) (hK : Continuous K) {M : ℝ}
    (hM : ∀ t ∈ I_unit, ∀ t' ∈ I_unit, |K (t, t')| ≤ M) (φ ψ : H_unit) :
    Integrable (fun p : ℝ × ℝ ↦ K (p.1, p.2) * (φ p.2 * ψ p.1)) (μ_unit.prod μ_unit) := by
  have hprod : Integrable (fun p : ℝ × ℝ ↦ ‖ψ p.1‖ * ‖φ p.2‖) (μ_unit.prod μ_unit) :=
    ((Lp.memLp ψ).integrable one_le_two).norm.mul_prod ((Lp.memLp φ).integrable one_le_two).norm
  refine (hprod.const_mul M).mono' (hK.aestronglyMeasurable.mul
    (((Lp.aestronglyMeasurable φ).comp_snd).mul ((Lp.aestronglyMeasurable ψ).comp_fst))) ?_
  have hmem : ∀ᵐ p ∂(μ_unit.prod μ_unit), p.1 ∈ I_unit ∧ p.2 ∈ I_unit := by
    rw [μ_unit, Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)
  filter_upwards [hmem] with p hp
  rw [norm_mul, norm_mul, Real.norm_eq_abs, mul_comm ‖φ p.2‖ ‖ψ p.1‖]
  exact mul_le_mul_of_nonneg_right (hM p.1 hp.1 p.2 hp.2) (by positivity)

private lemma inner_kernelOp_eq (K : ℝ × ℝ → ℝ) (hK : Continuous K) (M : ℝ)
    (hM : ∀ t ∈ I_unit, ∀ t' ∈ I_unit, |K (t, t')| ≤ M) (φ ψ : H_unit) :
    ⟪kernelOp K hK M hM φ, ψ⟫_ℝ =
      ∫ p : ℝ × ℝ, K (p.1, p.2) * (φ p.2 * ψ p.1) ∂(μ_unit.prod μ_unit) := by
  rw [L2.inner_def]
  have hcoe : (kernelOp K hK M hM φ : ℝ → ℝ) =ᵐ[μ_unit] kernelFun K φ :=
    (memLp_kernelFun K hK hM φ).coeFn_toLp
  have h1 : ∫ t : ℝ, ⟪(kernelOp K hK M hM φ) t, ψ t⟫_ℝ ∂μ_unit =
      ∫ t : ℝ, (∫ t' : ℝ, K (t, t') * (φ t' * ψ t) ∂μ_unit) ∂μ_unit := by
    refine integral_congr_ae (hcoe.mono fun t ht ↦ ?_)
    dsimp only at ht ⊢
    rw [RCLike.inner_apply, conj_trivial, mul_comm, ht, kernelFun, ← integral_mul_const]
    exact integral_congr_ae (.of_forall fun t' ↦ by ring)
  rw [h1, ← integral_prod _ (integrable_kernel_prod K hK hM φ ψ)]

private lemma kernelOp_symm (K : ℝ × ℝ → ℝ) (hK : Continuous K) (M : ℝ)
    (hM : ∀ t ∈ I_unit, ∀ t' ∈ I_unit, |K (t, t')| ≤ M)
    (hsym : ∀ t t', K (t, t') = K (t', t)) (φ ψ : H_unit) :
    ⟪kernelOp K hK M hM φ, ψ⟫_ℝ = ⟪φ, kernelOp K hK M hM ψ⟫_ℝ := by
  rw [inner_kernelOp_eq, real_inner_comm, inner_kernelOp_eq,
    ← integral_prod_swap (fun p : ℝ × ℝ ↦ K (p.1, p.2) * (ψ p.2 * φ p.1))]
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  dsimp only [Prod.swap]; rw [hsym p.1 p.2]; ring

end KernelOperator

section SincOperator

private def K_T (s : ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.sinc (Real.pi * s * (p.1 - p.2) / 2)

private lemma continuous_K_T (s : ℝ) : Continuous (K_T s) :=
  continuous_const.mul (Real.continuous_sinc.comp (by fun_prop))

private lemma abs_K_T_le (s : ℝ) (t : ℝ) (_ : t ∈ I_unit) (t' : ℝ) (_ : t' ∈ I_unit) :
    |K_T s (t, t')| ≤ 1 / 2 := by
  rw [K_T, abs_mul, abs_of_nonneg (by norm_num)]
  simpa using mul_le_mul_of_nonneg_left (Real.abs_sinc_le_one _) (by norm_num : (0 : ℝ) ≤ 1 / 2)

private def T_op (s : ℝ) : H_unit →L[ℝ] H_unit :=
  kernelOp (K_T s) (continuous_K_T s) (1 / 2) (abs_K_T_le s)

private lemma T_op_symm (s : ℝ) (φ ψ : H_unit) : ⟪T_op s φ, ψ⟫_ℝ = ⟪φ, T_op s ψ⟫_ℝ :=
  kernelOp_symm (K_T s) (continuous_K_T s) (1 / 2) (abs_K_T_le s) (fun t t' ↦ by
    simp only [K_T]
    rw [show Real.pi * s * (t - t') / 2 = -(Real.pi * s * (t' - t) / 2) by ring, Real.sinc_neg])
    φ ψ

private lemma T_op_neg (s : ℝ) : T_op (-s) = T_op s := by
  refine ext_of_inner_eq fun φ ψ ↦ ?_
  rw [T_op, T_op, inner_kernelOp_eq, inner_kernelOp_eq]
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  dsimp only
  rw [K_T, K_T, show Real.pi * (-s) * (p.1 - p.2) / 2 = -(Real.pi * s * (p.1 - p.2) / 2) by ring,
    Real.sinc_neg]

private def P₀ : H_unit →L[ℝ] H_unit := ContinuousLinearMap.smulRight (innerSL ℝ e₀) e₀

private def P_perp : H_unit →L[ℝ] H_unit := ContinuousLinearMap.id ℝ H_unit - P₀

private lemma P₀_apply (φ : H_unit) : P₀ φ = ⟪e₀, φ⟫_ℝ • e₀ := rfl

private lemma P₀_e₀ : P₀ e₀ = e₀ := by
  rw [P₀_apply, real_inner_self_eq_norm_sq, norm_e₀_sq, one_smul]

private lemma P_perp_e₀ : P_perp e₀ = 0 := by simp [P_perp, P₀_e₀]

private lemma P₀_comp_P_perp : P₀ * P_perp = 0 := by
  ext1 φ; simp [P_perp, mul_apply_eq_comp, P₀_apply, inner_sub_right, real_inner_smul_right,
    norm_e₀_sq]

private lemma P_perp_comp_P₀ : P_perp * P₀ = 0 := by
  ext1 φ; simp [mul_apply_eq_comp, P₀_apply, P_perp_e₀]

private lemma inner_e₀_eq_zero_of_P₀_eq_zero {φ : H_unit} (h : P₀ φ = 0) : ⟪φ, e₀⟫_ℝ = 0 := by
  have h1 : ⟪P₀ φ, e₀⟫_ℝ = ⟪φ, e₀⟫_ℝ := by
    rw [P₀_apply, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_e₀_sq, mul_one,
      real_inner_comm]
  rw [← h1, h, inner_zero_left]

private lemma P₀_symm (φ ψ : H_unit) : ⟪P₀ φ, ψ⟫_ℝ = ⟪φ, P₀ ψ⟫_ℝ := by
  rw [P₀_apply, P₀_apply, real_inner_smul_left, real_inner_smul_right, real_inner_comm φ e₀,
    mul_comm]

private def K_A (n : ℕ) (p : ℝ × ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((-1 : ℝ) ^ n * (Real.pi * (p.1 - p.2) / 2) ^ (2 * n) /
    (Nat.factorial (2 * n + 1) : ℝ))

private lemma abs_K_A_le (n : ℕ) (t : ℝ) (ht : t ∈ I_unit) (t' : ℝ) (ht' : t' ∈ I_unit) :
    |K_A n (t, t')| ≤ (1 / 2 : ℝ) * (Real.pi ^ (2 * n) / (Nat.factorial (2 * n + 1) : ℝ)) := by
  rw [K_A, abs_mul, abs_of_nonneg (by positivity), abs_div, abs_mul, abs_pow, abs_neg, abs_one,
    one_pow, one_mul, abs_pow, Nat.abs_cast]
  have hdiff : |t - t'| ≤ 2 := (abs_sub t t').trans (by linarith [abs_le.mpr ht, abs_le.mpr ht'])
  have harg : |Real.pi * (t - t') / 2| ≤ Real.pi := by
    rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc Real.pi * |t - t'| / 2 ≤ Real.pi * 2 / 2 := by gcongr
      _ = Real.pi := by ring
  have hpow := pow_le_pow_left₀ (abs_nonneg _) harg (2 * n)
  gcongr

private lemma continuous_K_A (n : ℕ) : Continuous (K_A n) := by unfold K_A; fun_prop

private def A_op (n : ℕ) : H_unit →L[ℝ] H_unit :=
  kernelOp (K_A n) (continuous_K_A n)
    ((1 / 2 : ℝ) * (Real.pi ^ (2 * n) / (Nat.factorial (2 * n + 1) : ℝ))) (abs_K_A_le n)

private lemma norm_A_op_le (n : ℕ) :
    ‖A_op n‖ ≤ Real.pi ^ (2 * n) / (Nat.factorial (2 * n + 1) : ℝ) := by
  have h := norm_kernelOp_le (K_A n) (continuous_K_A n)
    ((1 / 2 : ℝ) * (Real.pi ^ (2 * n) / (Nat.factorial (2 * n + 1) : ℝ))) (abs_K_A_le n)
  change ‖A_op n‖ ≤ _ at h; linarith

private lemma A_op_zero_eq_P₀ : A_op 0 = P₀ := by
  refine ext_of_inner_eq fun φ ψ ↦ ?_
  rw [A_op, inner_kernelOp_eq]
  simp_rw [show ∀ p : ℝ × ℝ, K_A 0 p = 1 / 2 from fun _ ↦ by simp [K_A]]
  have hprod := integral_prod_mul (μ := μ_unit) (ν := μ_unit) ψ φ
  have hcomm : ∫ p : ℝ × ℝ, (1 / 2 : ℝ) * (φ p.2 * ψ p.1) ∂(μ_unit.prod μ_unit) =
      (1 / 2 : ℝ) * ((∫ t : ℝ, ψ t ∂μ_unit) * (∫ t' : ℝ, φ t' ∂μ_unit)) := by
    rw [integral_const_mul, ← hprod]
    congr 1; exact integral_congr_ae (.of_forall fun p ↦ by ring)
  rw [hcomm, P₀_apply, real_inner_smul_left, inner_e₀, inner_e₀]
  have hsq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num), one_div]
  calc (1 / 2 : ℝ) * ((∫ t : ℝ, ψ t ∂μ_unit) * ∫ t' : ℝ, φ t' ∂μ_unit)
      = ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹) *
          ((∫ t : ℝ, ψ t ∂μ_unit) * ∫ t' : ℝ, φ t' ∂μ_unit) := by rw [hsq]
    _ = ((Real.sqrt 2)⁻¹ * ∫ t' : ℝ, φ t' ∂μ_unit) *
          ((Real.sqrt 2)⁻¹ * ∫ t : ℝ, ψ t ∂μ_unit) := by ring

private lemma T_op_zero_eq_P₀ : T_op 0 = P₀ := by
  rw [← A_op_zero_eq_P₀]
  refine ext_of_inner_eq fun φ ψ ↦ ?_
  rw [T_op, A_op, inner_kernelOp_eq, inner_kernelOp_eq]
  exact integral_congr_ae (.of_forall fun p ↦ by simp [K_T, K_A])

private lemma inner_A_op_one_e₀_e₀ : ⟪A_op 1 e₀, e₀⟫_ℝ = -Real.pi ^ 2 / 36 := by
  rw [A_op, inner_kernelOp_eq]
  have hint : Integrable (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2) (μ_unit.prod μ_unit) := by
    have h1 : IntegrableOn (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2) (I_unit ×ˢ I_unit)
        (volume.prod volume) :=
      ((by fun_prop : Continuous fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2).continuousOn
        |>.integrableOn_compact (isCompact_Icc.prod isCompact_Icc))
    rwa [IntegrableOn, ← Measure.prod_restrict] at h1
  have he2 : ∀ᵐ p ∂(μ_unit.prod μ_unit),
      K_A 1 (p.1, p.2) * (e₀ p.2 * e₀ p.1) = -(Real.pi ^ 2 / 96) * (p.1 - p.2) ^ 2 := by
    have h1 := Measure.quasiMeasurePreserving_fst (μ := μ_unit) (ν := μ_unit) |>.ae e₀_ae
    have h2 := Measure.quasiMeasurePreserving_snd (μ := μ_unit) (ν := μ_unit) |>.ae e₀_ae
    filter_upwards [h1, h2] with p hp1 hp2
    rw [hp1, hp2, K_A]
    have hsq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num), one_div]
    simp only [pow_one, mul_one, Nat.reduceAdd, Nat.factorial_succ, Nat.factorial_zero,
      Nat.cast_mul, Nat.cast_ofNat]
    calc (1 / 2 : ℝ) * (-1 * (Real.pi * (p.1 - p.2) / 2) ^ 2 / (3 * 2)) *
          ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹)
        = (1 / 2 : ℝ) * (-1 * (Real.pi * (p.1 - p.2) / 2) ^ 2 / 6) * (1 / 2) := by
            rw [hsq]; norm_num
      _ = -(Real.pi ^ 2 / 96) * (p.1 - p.2) ^ 2 := by ring
  rw [integral_congr_ae he2, integral_const_mul, integral_prod _ hint]
  have h_inner (t : ℝ) : ∫ t' : ℝ, (t - t') ^ 2 ∂μ_unit = 2 * t ^ 2 + 2 / 3 := by
    rw [μ_unit, I_unit, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num)]
    have hd : ∀ t' ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt (fun x : ℝ ↦ -(t - x) ^ 3 / 3) ((t - t') ^ 2) t' := fun t' _ ↦ by
      convert (((hasDerivAt_id' t').const_sub t).pow 3).neg.div_const 3 using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun x : ℝ ↦ (t - x) ^ 2).intervalIntegrable (-1) 1)]
    ring
  simp_rw [h_inner]
  have h_outer : ∫ t : ℝ, (2 * t ^ 2 + 2 / 3) ∂μ_unit = 8 / 3 := by
    rw [μ_unit, I_unit, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num)]
    have hd : ∀ t ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt (fun x : ℝ ↦ 2 * x ^ 3 / 3 + 2 * x / 3) (2 * t ^ 2 + 2 / 3) t := fun t _ ↦ by
      convert (((hasDerivAt_pow 3 t).const_mul 2).div_const 3).add
        (((hasDerivAt_id' t).const_mul 2).div_const 3) using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun x : ℝ ↦ 2 * x ^ 2 + 2 / 3).intervalIntegrable (-1) 1)]
    norm_num
  rw [h_outer]; ring

private def coeffT (m : ℕ) : H_unit →L[ℝ] H_unit :=
  if Even m then A_op (m / 2) else 0

private lemma norm_coeffT_le (m : ℕ) :
    ‖coeffT m‖ ≤ Real.pi ^ m / (Nat.factorial m : ℝ) := by
  unfold coeffT; split_ifs with hm
  · obtain ⟨k, rfl⟩ := hm
    rw [show k + k = 2 * k by ring, Nat.mul_div_cancel_left _ (by norm_num)]
    have hfact : (Nat.factorial (2 * k) : ℝ) ≤ (Nat.factorial (2 * k + 1) : ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.le_succ (2 * k))
    have hpos : (0 : ℝ) < Nat.factorial (2 * k) := by positivity
    exact (norm_A_op_le k).trans (by gcongr)
  · simp only [_root_.norm_zero]; positivity

private def pT : FormalMultilinearSeries ℝ ℝ (H_unit →L[ℝ] H_unit) :=
  fun m ↦ ContinuousMultilinearMap.mkPiRing ℝ (Fin m) (coeffT m)

private lemma hasFPowerSeriesOnBall_T_op : HasFPowerSeriesOnBall T_op pT 0 ⊤ := by
  have hsumm : ∀ r : ℝ, Summable fun m : ℕ ↦ ‖pT m‖ * |r| ^ m := fun r ↦
    (Real.summable_pow_div_factorial (Real.pi * |r|)).of_nonneg_of_le (fun _ ↦ by positivity)
      fun m ↦ by
        rw [pT, ContinuousMultilinearMap.norm_mkPiRing, mul_pow]
        calc ‖coeffT m‖ * |r| ^ m
            ≤ (Real.pi ^ m / (Nat.factorial m : ℝ)) * |r| ^ m := by
                gcongr; exact norm_coeffT_le m
          _ = Real.pi ^ m * |r| ^ m / (Nat.factorial m : ℝ) := by ring
  have hrad : pT.radius = ⊤ :=
    FormalMultilinearSeries.radius_eq_top_of_summable_norm pT fun r ↦
      (hsumm r).congr fun m ↦ by rw [abs_of_nonneg (NNReal.coe_nonneg r)]
  refine ⟨hrad ▸ le_rfl, WithTop.top_pos, fun {s} _ ↦ ?_⟩
  rw [zero_add]
  have hs_summ : Summable fun m : ℕ ↦ (s ^ m) • coeffT m :=
    Summable.of_norm ((hsumm s).congr fun m ↦ by
      rw [pT, ContinuousMultilinearMap.norm_mkPiRing, norm_smul, Real.norm_eq_abs, abs_pow,
        mul_comm (‖coeffT m‖)])
  set S : H_unit →L[ℝ] H_unit := ∑' m : ℕ, (s ^ m) • coeffT m
  have hS_sum : HasSum (fun m : ℕ ↦ pT m fun _ ↦ s) S := by
    convert hs_summ.hasSum using 1; ext m; simp [pT, ContinuousMultilinearMap.mkPiRing_apply]
  suffices hST : S = T_op s by rwa [← hST]
  refine ext_of_inner_eq fun φ ψ ↦ ?_
  let ev : (H_unit →L[ℝ] H_unit) →L[ℝ] ℝ :=
    { toFun := fun X ↦ ⟪X φ, ψ⟫_ℝ
      map_add' := fun X Y ↦ by simp [inner_add_left]
      map_smul' := fun c X ↦ by simp [real_inner_smul_left]
      cont := ((continuous_id.clm_apply continuous_const).inner continuous_const) }
  have hinj : Function.Injective (fun k : ℕ ↦ 2 * k) := fun a b hab ↦ by
    dsimp only at hab; omega
  have heven_sum : HasSum (fun k : ℕ ↦ s ^ (2 * k) * ⟪A_op k φ, ψ⟫_ℝ) ⟪S φ, ψ⟫_ℝ := by
    have hcomp : HasSum ((fun m : ℕ ↦ ⟪((s ^ m) • coeffT m) φ, ψ⟫_ℝ) ∘ (fun k ↦ 2 * k))
        ⟪S φ, ψ⟫_ℝ := by
      refine (hinj.hasSum_iff fun m hm ↦ ?_).mpr (hs_summ.hasSum.map ev ev.continuous)
      have hodd : ¬ Even m := by rintro ⟨k, rfl⟩; exact hm ⟨k, by dsimp only; ring⟩
      simp [coeffT, hodd]
    exact hcomp.congr_fun fun k ↦ by
      simp [Function.comp_apply, coeffT, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2),
        real_inner_smul_left]
  let G : ℕ → ℝ × ℝ → ℝ := fun k p ↦ (s ^ (2 * k) * K_A k p) * (φ p.2 * ψ p.1)
  have hG_eq : ∀ k : ℕ, s ^ (2 * k) * ⟪A_op k φ, ψ⟫_ℝ = ∫ p : ℝ × ℝ, G k p ∂(μ_unit.prod μ_unit) :=
    fun k ↦ by
      rw [A_op, inner_kernelOp_eq, ← integral_const_mul]
      exact integral_congr_ae (.of_forall fun p ↦ by dsimp only [G]; ring)
  have hG_int : ∀ k : ℕ, Integrable (G k) (μ_unit.prod μ_unit) := fun k ↦ by
    simpa only [G, mul_assoc] using (integrable_kernel_prod (K_A k) (by unfold K_A; fun_prop)
      (abs_K_A_le k) φ ψ).const_mul (s ^ (2 * k))
  have hprod_norm : Integrable (fun p : ℝ × ℝ ↦ ‖φ p.2‖ * ‖ψ p.1‖) (μ_unit.prod μ_unit) :=
    (((Lp.memLp ψ).integrable one_le_two).norm.mul_prod
      ((Lp.memLp φ).integrable one_le_two).norm).congr (.of_forall fun p ↦ mul_comm _ _)
  have hG_sum_norm : Summable fun k : ℕ ↦ ∫ p : ℝ × ℝ, ‖G k p‖ ∂(μ_unit.prod μ_unit) := by
    let C : ℝ := ∫ p : ℝ × ℝ, ‖φ p.2‖ * ‖ψ p.1‖ ∂(μ_unit.prod μ_unit)
    have hfac : Summable fun k : ℕ ↦
        (|s| ^ (2 * k) * (Real.pi ^ (2 * k) / (Nat.factorial (2 * k + 1) : ℝ))) * C := by
      refine Summable.mul_right C ?_
      refine ((Real.summable_pow_div_factorial (Real.pi * |s|)).comp_injective hinj).of_nonneg_of_le
        (fun _ ↦ by positivity) fun k ↦ ?_
      have hle : (Nat.factorial (2 * k) : ℝ) ≤ (Nat.factorial (2 * k + 1) : ℝ) := by
        exact_mod_cast Nat.factorial_le (Nat.le_succ (2 * k))
      have hpos : (0 : ℝ) < Nat.factorial (2 * k) := by positivity
      calc |s| ^ (2 * k) * (Real.pi ^ (2 * k) / (Nat.factorial (2 * k + 1) : ℝ))
          = (Real.pi * |s|) ^ (2 * k) / (Nat.factorial (2 * k + 1) : ℝ) := by rw [mul_pow]; ring
        _ ≤ (Real.pi * |s|) ^ (2 * k) / (Nat.factorial (2 * k) : ℝ) := by gcongr
    refine hfac.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun k ↦ ?_
    have hmem : ∀ᵐ p ∂(μ_unit.prod μ_unit), p.1 ∈ I_unit ∧ p.2 ∈ I_unit := by
      rw [μ_unit, Measure.prod_restrict]
      exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)
    have hle_int : ∫ p : ℝ × ℝ, ‖G k p‖ ∂(μ_unit.prod μ_unit) ≤
        ∫ p : ℝ × ℝ, (|s| ^ (2 * k) * (Real.pi ^ (2 * k) / (Nat.factorial (2 * k + 1) : ℝ))) *
          (‖φ p.2‖ * ‖ψ p.1‖) ∂(μ_unit.prod μ_unit) := by
      refine integral_mono_ae (hG_int k).norm (hprod_norm.const_mul _) ?_
      filter_upwards [hmem] with p hp
      have hk : |K_A k (p.1, p.2)| ≤ Real.pi ^ (2 * k) / (Nat.factorial (2 * k + 1) : ℝ) :=
        (abs_K_A_le k p.1 hp.1 p.2 hp.2).trans
          (mul_le_of_le_one_left (by positivity) (by norm_num))
      calc ‖G k p‖ = |s| ^ (2 * k) * |K_A k p| * (‖φ p.2‖ * ‖ψ p.1‖) := by
            simp only [G, norm_mul, norm_pow, Real.norm_eq_abs]
        _ ≤ |s| ^ (2 * k) * (Real.pi ^ (2 * k) / (Nat.factorial (2 * k + 1) : ℝ)) *
              (‖φ p.2‖ * ‖ψ p.1‖) := by gcongr
    exact hle_int.trans_eq (integral_const_mul _ _)
  have hT_sum : HasSum (fun k : ℕ ↦ s ^ (2 * k) * ⟪A_op k φ, ψ⟫_ℝ) ⟪T_op s φ, ψ⟫_ℝ := by
    simp_rw [hG_eq]
    have hs_int := hasSum_integral_of_summable_integral_norm hG_int hG_sum_norm
    have hlim : (fun p : ℝ × ℝ ↦ ∑' k : ℕ, G k p) =
        fun p : ℝ × ℝ ↦ K_T s (p.1, p.2) * (φ p.2 * ψ p.1) := by
      ext p
      refine ((hasSum_real_sinc (Real.pi * s * (p.1 - p.2) / 2)).mul_right
        ((1 / 2 : ℝ) * (φ p.2 * ψ p.1)) |>.congr_fun fun k ↦ ?_).tsum_eq.trans ?_
      · dsimp only [G, K_A]
        rw [show Real.pi * s * (p.1 - p.2) / 2 = s * (Real.pi * (p.1 - p.2) / 2) by ring,
          mul_pow]; ring
      · dsimp only [K_T]; ring
    have hT_eq : ∫ p : ℝ × ℝ, K_T s (p.1, p.2) * (φ p.2 * ψ p.1) ∂(μ_unit.prod μ_unit) =
        ⟪T_op s φ, ψ⟫_ℝ :=
      (inner_kernelOp_eq (K_T s) (continuous_K_T s) (1 / 2) (abs_K_T_le s) φ ψ).symm
    rwa [hlim, hT_eq] at hs_int
  exact heven_sum.unique hT_sum

private lemma analyticAt_T_op (s : ℝ) : AnalyticAt ℝ T_op s :=
  hasFPowerSeriesOnBall_T_op.analyticAt_of_mem (by simp)

private lemma T_op_taylor_two_isBigO :
    (fun s : ℝ ↦ T_op s - P₀) =O[𝓝 (0 : ℝ)] fun s : ℝ ↦ s ^ 2 := by
  have h := hasFPowerSeriesOnBall_T_op.hasFPowerSeriesAt.isBigO_sub_partialSum_pow 2
  have hpsum : ∀ s : ℝ, pT.partialSum 2 s = P₀ := fun s ↦ by
    simp only [FormalMultilinearSeries.partialSum, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add, pT, ContinuousMultilinearMap.mkPiRing_apply, Fin.prod_const,
      coeffT, show Even 0 by decide, show ¬ Even 1 by decide, ↓reduceIte, Nat.zero_div,
      A_op_zero_eq_P₀, smul_zero, add_zero, pow_zero, one_smul]
  simp_rw [zero_add, hpsum] at h
  exact h.congr_right fun s ↦ by rw [Real.norm_eq_abs, sq_abs]

private lemma T_op_taylor_four_isBigO :
    (fun s : ℝ ↦ T_op s - (P₀ + s ^ 2 • A_op 1)) =O[𝓝 (0 : ℝ)] fun s : ℝ ↦ s ^ 4 := by
  have h := hasFPowerSeriesOnBall_T_op.hasFPowerSeriesAt.isBigO_sub_partialSum_pow 4
  have hpsum : ∀ s : ℝ, pT.partialSum 4 s = P₀ + s ^ 2 • A_op 1 := fun s ↦ by
    simp only [FormalMultilinearSeries.partialSum, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add, pT, ContinuousMultilinearMap.mkPiRing_apply, Fin.prod_const,
      coeffT, show Even 0 by decide, show ¬ Even 1 by decide, show Even 2 by decide,
      show ¬ Even 3 by decide, ↓reduceIte, Nat.zero_div, Nat.div_self (by norm_num : 0 < 2),
      A_op_zero_eq_P₀, smul_zero, add_zero, pow_zero, one_smul]
  simp_rw [zero_add, hpsum] at h
  exact h.congr_right fun s ↦ by rw [Real.norm_eq_abs, (by decide : Even 4).pow_abs]

end SincOperator

section EnergyCorrespondence

private lemma setIntegral_sq_norm_fourier_eq_inner (s : ℝ) (hs : 0 < s) (u v : H_unit) :
    ∫ x in Set.Icc (-s / 2) (s / 2),
      ‖(Real.sqrt 2 : ℂ)⁻¹ * ∫ t : ℝ, ((u t : ℂ) + Complex.I * (v t : ℂ)) *
        Complex.exp (Real.pi * Complex.I * (x : ℂ) * (t : ℂ)) ∂μ_unit‖ ^ 2 =
      s * (⟪T_op s u, u⟫_ℝ + ⟪T_op s v, v⟫_ℝ) := by
  let h : ℝ → ℂ := fun t ↦ (u t : ℂ) + Complex.I * (v t : ℂ)
  have hh_mem : MemLp h 2 μ_unit :=
    (Complex.ofRealCLM.comp_memLp' (Lp.memLp u)).add
      ((Complex.ofRealCLM.comp_memLp' (Lp.memLp v)).const_mul Complex.I)
  have hh_int : Integrable h μ_unit := hh_mem.integrable one_le_two
  have hprod_int : Integrable (fun p : ℝ × ℝ ↦ ‖h p.1‖ * ‖h p.2‖) (μ_unit.prod μ_unit) :=
    hh_int.norm.mul_prod hh_int.norm
  have hexp_diff (a b : ℝ) :
      ‖Complex.exp (Real.pi * Complex.I * (a : ℂ) * (b : ℂ))‖ = 1 := by
    rw [show Real.pi * Complex.I * (a : ℂ) * (b : ℂ) =
      ((Real.pi * a * b : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hint_prod (x : ℝ) : Integrable (fun p : ℝ × ℝ ↦ h p.1 * star (h p.2) *
      Complex.exp (Real.pi * Complex.I * (x : ℂ) * ((p.1 - p.2 : ℝ) : ℂ)))
      (μ_unit.prod μ_unit) := by
    have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ h p.1 * star (h p.2) *
        Complex.exp (Real.pi * Complex.I * (x : ℂ) * ((p.1 - p.2 : ℝ) : ℂ)))
        (μ_unit.prod μ_unit) :=
      (hh_int.aestronglyMeasurable.comp_fst.mul (hh_int.aestronglyMeasurable.comp_snd.star)).mul
        (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_fst.sub continuous_snd)))).aestronglyMeasurable
    refine hprod_int.mono' hmeas (.of_forall fun p ↦ ?_)
    rw [norm_mul, norm_mul, hexp_diff, mul_one, norm_star]
  let G : ℝ → ℂ := fun x ↦ ∫ p : ℝ × ℝ, h p.1 * star (h p.2) *
    Complex.exp (Real.pi * Complex.I * (x : ℂ) * ((p.1 - p.2 : ℝ) : ℂ)) ∂(μ_unit.prod μ_unit)
  have hpt (x : ℝ) : ‖(Real.sqrt 2 : ℂ)⁻¹ * ∫ t : ℝ, h t *
      Complex.exp (Real.pi * Complex.I * (x : ℂ) * (t : ℂ)) ∂μ_unit‖ ^ 2 =
      (2⁻¹ : ℝ) * (G x).re := by
    set z : ℂ := ∫ t : ℝ, h t * Complex.exp (Real.pi * Complex.I * (x : ℂ) * (t : ℂ)) ∂μ_unit
    have hconj : star z = ∫ t' : ℝ, star (h t') *
        Complex.exp (-(Real.pi * Complex.I * (x : ℂ) * (t' : ℂ))) ∂μ_unit := by
      change (starRingEnd ℂ) z = _
      rw [← Complex.conjCLE_apply, ← Complex.conjCLE.integral_comp_comm]
      refine integral_congr_ae (.of_forall fun t' ↦ ?_)
      simp only [Complex.conjCLE_apply, map_mul, Complex.star_def, ← Complex.exp_conj,
        Complex.conj_I, Complex.conj_ofReal]
      congr 2; ring
    have hmul : z * star z = G x := by
      rw [hconj, ← integral_prod_mul]
      refine integral_congr_ae (.of_forall fun p ↦ ?_)
      dsimp only; rw [mul_mul_mul_comm, ← Complex.exp_add]; congr 1; push_cast; ring_nf
    have hc : ‖(Real.sqrt 2 : ℂ)⁻¹‖ ^ 2 = (2⁻¹ : ℝ) := by
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2), inv_pow,
        Real.sq_sqrt (by norm_num)]
    rw [norm_mul, mul_pow, hc, Complex.sq_norm, ← hmul, Complex.star_def, Complex.mul_conj,
      Complex.ofReal_re]
  have hG_cont : Continuous G := continuous_of_dominated
    (bound := fun p : ℝ × ℝ ↦ ‖h p.1‖ * ‖h p.2‖)
    (fun x ↦ (hint_prod x).aestronglyMeasurable)
    (fun x ↦ .of_forall fun p ↦ by rw [norm_mul, norm_mul, hexp_diff, mul_one, norm_star])
    hprod_int (.of_forall fun p ↦ by fun_prop)
  change ∫ x in Set.Icc (-s / 2) (s / 2), ‖(Real.sqrt 2 : ℂ)⁻¹ * ∫ t : ℝ, h t *
    Complex.exp (Real.pi * Complex.I * (x : ℂ) * (t : ℂ)) ∂μ_unit‖ ^ 2 = _
  simp_rw [hpt]
  rw [integral_const_mul]
  simp_rw [← Complex.reCLM_apply]
  rw [Complex.reCLM.integral_comp_comm hG_cont.integrableOn_Icc]
  have hsmul : (s / 2) • I_unit = Set.Icc (-s / 2) (s / 2) := by
    ext x; simp only [mem_smul_set, smul_eq_mul, I_unit, mem_Icc]
    refine ⟨fun ⟨_, ⟨h1, h2⟩, hx⟩ ↦ ⟨by nlinarith, by nlinarith⟩, fun ⟨h1, h2⟩ ↦
      ⟨(s / 2)⁻¹ * x, ⟨?_, ?_⟩, mul_inv_cancel_left₀ (by linarith) x⟩⟩
    · calc (-1 : ℝ) = (s / 2)⁻¹ * (-1 * (s / 2)) := by field_simp [hs.ne']
        _ ≤ (s / 2)⁻¹ * x := by gcongr; linarith
    · calc (s / 2)⁻¹ * x ≤ (s / 2)⁻¹ * (1 * (s / 2)) := by gcongr; linarith
        _ = 1 := by field_simp [hs.ne']
  have hcomp := Measure.setIntegral_comp_smul_of_pos (volume : Measure ℝ) G I_unit (half_pos hs)
  simp only [smul_eq_mul, Module.finrank_self, pow_one, hsmul] at hcomp
  have hG_Icc : ∫ x in Set.Icc (-s / 2) (s / 2), G x =
      (s / 2 : ℝ) • ∫ w : ℝ, G ((s / 2) * w) ∂μ_unit := by
    have h2 := congrArg ((s / 2 : ℝ) • ·) hcomp
    rw [← smul_assoc, smul_eq_mul, mul_inv_cancel₀ (half_pos hs).ne', one_smul] at h2
    exact h2.symm
  rw [hG_Icc, Complex.reCLM_apply, Complex.real_smul, Complex.re_ofReal_mul]
  have h_swap : ∫ w : ℝ, G ((s / 2) * w) ∂μ_unit = ∫ p : ℝ × ℝ, h p.1 * star (h p.2) *
      ((2 * Real.sinc (Real.pi * s * (p.1 - p.2) / 2) : ℝ) : ℂ) ∂(μ_unit.prod μ_unit) := by
    have hint_triple : Integrable (fun q : ℝ × (ℝ × ℝ) ↦ h q.2.1 * star (h q.2.2) *
        Complex.exp (Real.pi * Complex.I * (((s / 2) * q.1 : ℝ) : ℂ) *
          ((q.2.1 - q.2.2 : ℝ) : ℂ))) (μ_unit.prod (μ_unit.prod μ_unit)) := by
      have hmeas : AEStronglyMeasurable (fun q : ℝ × (ℝ × ℝ) ↦ h q.2.1 * star (h q.2.2) *
          Complex.exp (Real.pi * Complex.I * (((s / 2) * q.1 : ℝ) : ℂ) *
            ((q.2.1 - q.2.2 : ℝ) : ℂ))) (μ_unit.prod (μ_unit.prod μ_unit)) :=
        ((hh_int.aestronglyMeasurable.comp_fst.comp_snd.mul
          (hh_int.aestronglyMeasurable.comp_snd.comp_snd.star))).mul
          (Complex.continuous_exp.comp ((continuous_const.mul
            (Complex.continuous_ofReal.comp (continuous_const.mul continuous_fst))).mul
            (Complex.continuous_ofReal.comp ((continuous_fst.comp continuous_snd).sub
              (continuous_snd.comp continuous_snd))))).aestronglyMeasurable
      refine ((integrable_const (1 : ℝ)).mul_prod hprod_int).mono' hmeas (.of_forall fun q ↦ ?_)
      rw [norm_mul, norm_mul, hexp_diff, mul_one, norm_star, one_mul]
    rw [show (fun w : ℝ ↦ G ((s / 2) * w)) = fun w : ℝ ↦ ∫ p : ℝ × ℝ, h p.1 * star (h p.2) *
        Complex.exp (Real.pi * Complex.I * (((s / 2) * w : ℝ) : ℂ) *
          ((p.1 - p.2 : ℝ) : ℂ)) ∂(μ_unit.prod μ_unit) from rfl, integral_integral_swap hint_triple]
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    simp_rw [integral_const_mul]; congr 1
    simp_rw [show ∀ w : ℝ, Real.pi * Complex.I * (((s / 2) * w : ℝ) : ℂ) *
      ((p.1 - p.2 : ℝ) : ℂ) = ((Real.pi * s * (p.1 - p.2) / 2 * w : ℝ) : ℂ) * Complex.I from
        fun w ↦ by push_cast; ring]
    exact integral_Icc_neg_one_one_cexp_mul_I (Real.pi * s * (p.1 - p.2) / 2)
  rw [h_swap, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm]
  swap
  · have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ h p.1 * star (h p.2) *
        ((2 * Real.sinc (Real.pi * s * (p.1 - p.2) / 2) : ℝ) : ℂ)) (μ_unit.prod μ_unit) :=
      (hh_int.aestronglyMeasurable.comp_fst.mul (hh_int.aestronglyMeasurable.comp_snd.star)).mul
        (Complex.continuous_ofReal.comp (continuous_const.mul
          (Real.continuous_sinc.comp (by fun_prop)))).aestronglyMeasurable
    refine (hprod_int.const_mul 2).mono' hmeas (.of_forall fun p ↦ ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (by norm_num), norm_star]
    calc ‖h p.1‖ * ‖h p.2‖ * (2 * |Real.sinc (Real.pi * s * (p.1 - p.2) / 2)|)
        ≤ ‖h p.1‖ * ‖h p.2‖ * (2 * 1) := by gcongr; exact Real.abs_sinc_le_one _
      _ = 2 * (‖h p.1‖ * ‖h p.2‖) := by ring
  have hre_pt : ∀ p : ℝ × ℝ,
      (h p.1 * star (h p.2) * ((2 * Real.sinc (Real.pi * s * (p.1 - p.2) / 2) : ℝ) : ℂ)).re =
        4 * (K_T s (p.1, p.2) * (u p.2 * u p.1 + v p.2 * v p.1)) := fun p ↦ by
    simp only [h, K_T, Complex.star_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im]; ring
  simp_rw [Complex.reCLM_apply, hre_pt, integral_const_mul]
  have hadd : (fun p : ℝ × ℝ ↦ K_T s (p.1, p.2) * (u p.2 * u p.1 + v p.2 * v p.1)) =
      fun p : ℝ × ℝ ↦ K_T s (p.1, p.2) * (u p.2 * u p.1) +
        K_T s (p.1, p.2) * (v p.2 * v p.1) := funext fun p ↦ by ring
  rw [hadd, integral_add (integrable_kernel_prod (K_T s) (continuous_K_T s) (abs_K_T_le s) u u)
    (integrable_kernel_prod (K_T s) (continuous_K_T s) (abs_K_T_le s) v v), T_op,
    inner_kernelOp_eq, inner_kernelOp_eq]
  ring

private lemma setIntegral_sq_norm_fourier_real_eq_inner (s : ℝ) (hs : 0 < s) (u : H_unit) :
    ∫ x in Set.Icc (-s / 2) (s / 2), ‖(Real.sqrt 2 : ℂ)⁻¹ * ∫ t : ℝ, (u t : ℂ) *
      Complex.exp (Real.pi * Complex.I * (x : ℂ) * (t : ℂ)) ∂μ_unit‖ ^ 2 = s * ⟪T_op s u, u⟫_ℝ := by
  have h2 := setIntegral_sq_norm_fourier_eq_inner s hs u 0
  have h0 : ∀ x : ℝ, ‖(Real.sqrt 2 : ℂ)⁻¹ * ∫ t : ℝ,
      ((u t : ℂ) + Complex.I * ((0 : H_unit) t : ℂ)) *
        Complex.exp (Real.pi * Complex.I * (x : ℂ) * (t : ℂ)) ∂μ_unit‖ ^ 2 =
      ‖(Real.sqrt 2 : ℂ)⁻¹ * ∫ t : ℝ, (u t : ℂ) *
        Complex.exp (Real.pi * Complex.I * (x : ℂ) * (t : ℂ)) ∂μ_unit‖ ^ 2 := fun x ↦ by
    congr 2; congr 1
    refine integral_congr_ae ((Lp.coeFn_zero ℝ 2 μ_unit).mono fun t ht ↦ ?_)
    dsimp only at ht ⊢; rw [ht, Pi.zero_apply, Complex.ofReal_zero, mul_zero, add_zero]
  simp_rw [h0, inner_zero_right, add_zero] at h2; exact h2

private lemma mul_inner_T_op_le_paleyWienerConcentration {s : ℝ} (hs : 0 < s)
    {u : H_unit} (hu : ‖u‖ = 1) :
    s * ⟪T_op s u, u⟫_ℝ ≤ paleyWienerConcentration (1 / 2) s := by
  let u₀ : ℝ → ℝ := I_unit.indicator u
  have hu₀_meas : AEStronglyMeasurable u₀ volume :=
    (aestronglyMeasurable_indicator_iff measurableSet_Icc).mpr (Lp.aestronglyMeasurable u)
  have hind_sq : (fun t : ℝ ↦ ‖u₀ t‖ ^ 2) = I_unit.indicator (fun t : ℝ ↦ ‖u t‖ ^ 2) := by
    ext t; by_cases ht : t ∈ I_unit <;> simp [u₀, ht]
  have hu₀_sq_int : Integrable (fun t : ℝ ↦ ‖u₀ t‖ ^ 2) volume :=
    hind_sq ▸ (integrable_indicator_iff measurableSet_Icc).mpr ((Lp.memLp u).norm).integrable_sq
  let g : ℝ → ℂ := fun ξ ↦ (Real.sqrt 2 : ℂ) * (u₀ (2 * ξ) : ℂ)
  have hg_meas : AEStronglyMeasurable g volume :=
    (Complex.ofRealCLM.continuous.comp_aestronglyMeasurable
      (hu₀_meas.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_smul volume
        (by norm_num : (2 : ℝ) ≠ 0)))).const_smul (Real.sqrt 2 : ℂ)
  have hg_sq_eq : (fun ξ : ℝ ↦ ‖g ξ‖ ^ 2) = fun ξ : ℝ ↦ 2 * ‖u₀ (2 * ξ)‖ ^ 2 := by
    ext ξ; rw [norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg 2), mul_pow, Real.sq_sqrt (by norm_num),
      Real.norm_eq_abs]
  have hg_sq_int : Integrable (fun ξ : ℝ ↦ ‖g ξ‖ ^ 2) volume :=
    hg_sq_eq ▸ (hu₀_sq_int.comp_mul_left' (by norm_num : (2 : ℝ) ≠ 0)).const_mul 2
  have hg_mem : MemLp g 2 volume := (memLp_two_iff_integrable_sq_norm hg_meas).mpr hg_sq_int
  have hg_norm : ‖hg_mem.toLp g‖ = 1 := by
    have hsq : ‖hg_mem.toLp g‖ ^ 2 = 1 := by
      rw [MemLp.norm_toLp_sq, hg_sq_eq, Measure.integral_comp_mul_left
        (fun t : ℝ ↦ 2 * ‖u₀ t‖ ^ 2) (2 : ℝ), abs_inv, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        smul_eq_mul, integral_const_mul,
        show (2 : ℝ)⁻¹ * (2 * ∫ t : ℝ, ‖u₀ t‖ ^ 2) = ∫ t : ℝ, ‖u₀ t‖ ^ 2 by ring,
        hind_sq, integral_indicator measurableSet_Icc, ← μ_unit,
        Lp.integral_norm_sq_eq_norm_sq u, hu, one_pow]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [hsq, one_pow])
  let f : Lp ℂ 2 (volume : Measure ℝ) := (Lp.fourierTransformₗᵢ ℝ ℂ).symm (hg_mem.toLp g)
  have hf_norm : ‖f‖ = 1 := by simpa [f] using hg_norm
  have hf_pw : IsPaleyWiener (1 / 2) f := by
    rw [isPaleyWiener_iff, show Lp.fourierTransformₗᵢ ℝ ℂ f = hg_mem.toLp g from
      (Lp.fourierTransformₗᵢ ℝ ℂ).apply_symm_apply _]
    filter_upwards [hg_mem.coeFn_toLp] with ξ hξ hlt
    rw [hξ]
    have hnot : 2 * ξ ∉ I_unit := fun hmem ↦ by
      have habs := abs_le.mpr hmem
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at habs; linarith
    simp [g, u₀, Set.indicator_of_notMem hnot]
  have hf_ext (x : ℝ) : Lp.paleyWienerExt (1 / 2) f (x : ℂ) = (Real.sqrt 2 : ℂ)⁻¹ *
      ∫ t : ℝ, (u t : ℂ) * Complex.exp (Real.pi * Complex.I * (x : ℂ) * (t : ℂ)) ∂μ_unit := by
    rw [Lp.paleyWienerExt_apply, show Lp.fourierTransformₗᵢ ℝ ℂ f = hg_mem.toLp g from
      (Lp.fourierTransformₗᵢ ℝ ℂ).apply_symm_apply _]
    have hcongr : ∫ ξ in Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
        (hg_mem.toLp g) ξ * Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ)) =
        ∫ ξ in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), (Real.sqrt 2 : ℂ) * (u (2 * ξ) : ℂ) *
          Complex.exp (Real.pi * Complex.I * (x : ℂ) * ((2 * ξ : ℝ) : ℂ)) := by
      refine setIntegral_congr_ae measurableSet_Icc (hg_mem.coeFn_toLp.mono fun ξ hξ hξI ↦ ?_)
      rw [hξ]; dsimp only [g, u₀]
      rw [Set.indicator_of_mem
        (show 2 * ξ ∈ I_unit from ⟨by linarith [hξI.1], by linarith [hξI.2]⟩)]
      congr 2; push_cast; ring
    have hcomp := Measure.setIntegral_comp_smul_of_pos (volume : Measure ℝ)
      (fun t : ℝ ↦ (Real.sqrt 2 : ℂ) * (u t : ℂ) *
        Complex.exp (Real.pi * Complex.I * (x : ℂ) * (t : ℂ)))
      (Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) (by norm_num : (0 : ℝ) < 2)
    simp only [smul_eq_mul, Module.finrank_self, pow_one, two_smul_Icc_half] at hcomp
    rw [hcongr, hcomp, ← μ_unit]
    have hmul : (fun t : ℝ ↦ (Real.sqrt 2 : ℂ) * (u t : ℂ) *
        Complex.exp (Real.pi * Complex.I * (x : ℂ) * (t : ℂ))) =
        fun t : ℝ ↦ (Real.sqrt 2 : ℂ) * ((u t : ℂ) *
          Complex.exp (Real.pi * Complex.I * (x : ℂ) * (t : ℂ))) := funext fun t ↦ by ring
    rw [hmul, integral_const_mul, Complex.real_smul, ← mul_assoc, Complex.ofReal_inv,
      Complex.ofReal_ofNat, inv_sqrt_two_mul_two_complex]
  have hE : ∫ x in Set.Icc (-s / 2) (s / 2), ‖f x‖ ^ 2 = s * ⟪T_op s u, u⟫_ℝ := by
    have h1 : ∫ x in Set.Icc (-s / 2) (s / 2), ‖f x‖ ^ 2 =
        ∫ x in Set.Icc (-s / 2) (s / 2), ‖Lp.paleyWienerExt (1 / 2) f (x : ℂ)‖ ^ 2 :=
      setIntegral_congr_ae measurableSet_Icc
        (hf_pw.coeFn_ae_eq_paleyWienerExt.mono fun x hx _ ↦ by rw [hx])
    rw [h1]; simp_rw [hf_ext]; exact setIntegral_sq_norm_fourier_real_eq_inner s hs u
  exact hE ▸ integral_norm_sq_Icc_le_paleyWienerConcentration_of_norm_eq_one s hf_pw hf_norm

private lemma memLp_comp_div_two (fHat : Lp ℂ 2 (volume : Measure ℝ)) (L : ℂ →L[ℝ] ℝ) :
    MemLp (fun t : ℝ ↦ (Real.sqrt 2)⁻¹ * L (fHat (t / 2))) 2 μ_unit := by
  have hL : MemLp (fun ξ : ℝ ↦ L (fHat ξ)) 2 volume := L.comp_memLp' (Lp.memLp fHat)
  have h1 := eLpNorm_comp_smul_two (E := ℝ) (H := ℝ) hL.aestronglyMeasurable (c := (2⁻¹ : ℝ))
    (by norm_num)
  have hcomp : MemLp (fun t : ℝ ↦ L (fHat (t / 2))) 2 volume := by
    rw [memLp_iff, show (fun t : ℝ ↦ L (fHat (t / 2))) = fun t : ℝ ↦ L (fHat ((2⁻¹ : ℝ) • t)) from
      funext fun t ↦ by rw [smul_eq_mul, div_eq_mul_inv, mul_comm], h1]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hL.eLpNorm_lt_top
  exact (hcomp.const_mul (Real.sqrt 2)⁻¹).restrict I_unit

private lemma paleyWienerConcentration_le_mul_of_forall_inner_T_op_le {s M : ℝ} (hs : 0 < s)
    (hM : ∀ φ : H_unit, ⟪T_op s φ, φ⟫_ℝ ≤ M * ‖φ‖ ^ 2) :
    paleyWienerConcentration (1 / 2) s ≤ s * M := by
  rw [paleyWienerConcentration_def]
  have hM0 : 0 ≤ M := by
    have h0 := hM e₀; rw [norm_e₀_sq, mul_one] at h0
    have hnn : 0 ≤ s * ⟪T_op s e₀, e₀⟫_ℝ :=
      (setIntegral_sq_norm_fourier_real_eq_inner s hs e₀) ▸
        setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _
    exact (nonneg_of_mul_nonneg_right hnn hs).trans h0
  refine Real.sSup_le ?_ (by positivity)
  rintro _ ⟨f, ⟨hf_pw, hf_norm⟩, rfl⟩
  dsimp only
  set fHat : Lp ℂ 2 (volume : Measure ℝ) := Lp.fourierTransformₗᵢ ℝ ℂ f
  let u₀ : ℝ → ℝ := fun t ↦ (Real.sqrt 2)⁻¹ * Complex.reCLM (fHat (t / 2))
  let v₀ : ℝ → ℝ := fun t ↦ (Real.sqrt 2)⁻¹ * Complex.imCLM (fHat (t / 2))
  have hu₀_mem : MemLp u₀ 2 μ_unit := memLp_comp_div_two fHat Complex.reCLM
  have hv₀_mem : MemLp v₀ 2 μ_unit := memLp_comp_div_two fHat Complex.imCLM
  let u : H_unit := hu₀_mem.toLp u₀
  let v : H_unit := hv₀_mem.toLp v₀
  have hnorm_sum : ‖u‖ ^ 2 + ‖v‖ ^ 2 = 1 := by
    rw [MemLp.norm_toLp_sq hu₀_mem, MemLp.norm_toLp_sq hv₀_mem]
    simp_rw [Real.norm_eq_abs, sq_abs]
    rw [← integral_add hu₀_mem.integrable_sq hv₀_mem.integrable_sq]
    have hpt_sq : ∀ t : ℝ, u₀ t ^ 2 + v₀ t ^ 2 = 2⁻¹ * ‖fHat (t / 2)‖ ^ 2 := fun t ↦ by
      simp only [u₀, v₀, Complex.reCLM_apply, Complex.imCLM_apply]
      rw [Complex.sq_norm, Complex.normSq_apply]
      have hsq : (Real.sqrt 2)⁻¹ ^ 2 = 2⁻¹ := by rw [inv_pow, Real.sq_sqrt (by norm_num)]
      linear_combination (fHat (t / 2)).re ^ 2 * hsq + (fHat (t / 2)).im ^ 2 * hsq
    simp_rw [hpt_sq, integral_const_mul, μ_unit]
    have hcomp := Measure.setIntegral_comp_smul_of_pos (volume : Measure ℝ)
      (fun ξ : ℝ ↦ ‖fHat ξ‖ ^ 2) I_unit (by norm_num : (0 : ℝ) < 2⁻¹)
    simp only [smul_eq_mul, Module.finrank_self, pow_one, inv_inv, half_smul_I_unit,
      show ∀ t : ℝ, 2⁻¹ * t = t / 2 from fun t ↦ by ring] at hcomp
    rw [hcomp, ← mul_assoc, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_mul]
    have hfull : ∫ ξ in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), ‖fHat ξ‖ ^ 2 = ∫ ξ : ℝ, ‖fHat ξ‖ ^ 2 := by
      rw [← integral_indicator measurableSet_Icc]
      refine integral_congr_ae ?_
      rw [isPaleyWiener_iff] at hf_pw
      filter_upwards [hf_pw] with ξ hξ
      by_cases hmem : ξ ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)
      · rw [Set.indicator_of_mem hmem]
      · rw [Set.indicator_of_notMem hmem]; rw [mem_Icc, ← abs_le] at hmem
        rw [hξ (lt_of_not_ge hmem)]; norm_num
    rw [hfull, Lp.integral_norm_sq_eq_norm_sq fHat,
      (Lp.fourierTransformₗᵢ ℝ ℂ).norm_map f, hf_norm, one_pow]
  have hf_ext (x : ℝ) : Lp.paleyWienerExt (1 / 2) f (x : ℂ) = (Real.sqrt 2 : ℂ)⁻¹ *
      ∫ t : ℝ, ((u t : ℂ) + Complex.I * (v t : ℂ)) *
        Complex.exp (Real.pi * Complex.I * (x : ℂ) * (t : ℂ)) ∂μ_unit := by
    rw [Lp.paleyWienerExt_apply]
    have hcomp' : ∫ ξ in Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
        fHat ξ * Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ)) = (2 : ℝ)⁻¹ •
        ∫ t : ℝ, fHat (t / 2) * Complex.exp (Real.pi * Complex.I * (x : ℂ) * (t : ℂ)) ∂μ_unit := by
      have hcomp := Measure.setIntegral_comp_smul_of_pos (volume : Measure ℝ)
        (fun ξ : ℝ ↦ fHat ξ * Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ)))
        I_unit (by norm_num : (0 : ℝ) < 2⁻¹)
      simp only [smul_eq_mul, Module.finrank_self, pow_one, inv_inv, half_smul_I_unit] at hcomp
      have heq : (fun t : ℝ ↦ fHat (2⁻¹ * t) *
          Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * ((2⁻¹ * t : ℝ) : ℂ))) =
          fun t : ℝ ↦ fHat (t / 2) * Complex.exp (Real.pi * Complex.I * (x : ℂ) * (t : ℂ)) := by
        ext t; rw [show (2⁻¹ : ℝ) * t = t / 2 by ring]; congr 2; push_cast; ring
      rw [← μ_unit, heq] at hcomp
      simpa [← smul_assoc] using (congrArg ((2 : ℝ)⁻¹ • ·) hcomp).symm
    rw [hcomp', Complex.real_smul]
    have hcongr : ∫ t : ℝ, fHat (t / 2) *
        Complex.exp (Real.pi * Complex.I * (x : ℂ) * (t : ℂ)) ∂μ_unit = (Real.sqrt 2 : ℂ) *
        ∫ t : ℝ, ((u t : ℂ) + Complex.I * (v t : ℂ)) *
          Complex.exp (Real.pi * Complex.I * (x : ℂ) * (t : ℂ)) ∂μ_unit := by
      rw [← integral_const_mul]
      refine integral_congr_ae (by
        filter_upwards [hu₀_mem.coeFn_toLp, hv₀_mem.coeFn_toLp] with t htu htv
        rw [htu, htv]
        have hs2 : (Real.sqrt 2 : ℂ) ≠ 0 := by
          exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
        have hinv : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hs2
        have hreim : (Real.sqrt 2 : ℂ) * ((u₀ t : ℂ) + Complex.I * (v₀ t : ℂ)) = fHat (t / 2) := by
          simp only [u₀, v₀, Complex.reCLM_apply, Complex.imCLM_apply]; push_cast
          calc (Real.sqrt 2 : ℂ) * ((Real.sqrt 2 : ℂ)⁻¹ * ↑(fHat (t / 2)).re +
                Complex.I * ((Real.sqrt 2 : ℂ)⁻¹ * ↑(fHat (t / 2)).im))
              = ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)⁻¹) * ↑(fHat (t / 2)).re +
                ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)⁻¹) * (↑(fHat (t / 2)).im * Complex.I) := by
                  ring
            _ = fHat (t / 2) := by rw [hinv, one_mul, one_mul, Complex.re_add_im]
        rw [← mul_assoc, hreim])
    rw [hcongr, ← mul_assoc, Complex.ofReal_inv, Complex.ofReal_ofNat, inv_sqrt_two_mul_two_complex]
  have hE : ∫ x in Set.Icc (-s / 2) (s / 2), ‖f x‖ ^ 2 =
      s * (⟪T_op s u, u⟫_ℝ + ⟪T_op s v, v⟫_ℝ) := by
    have h1 : ∫ x in Set.Icc (-s / 2) (s / 2), ‖f x‖ ^ 2 =
        ∫ x in Set.Icc (-s / 2) (s / 2), ‖Lp.paleyWienerExt (1 / 2) f (x : ℂ)‖ ^ 2 :=
      setIntegral_congr_ae measurableSet_Icc
        (hf_pw.coeFn_ae_eq_paleyWienerExt.mono fun x hx _ ↦ by rw [hx])
    rw [h1]; simp_rw [hf_ext]; exact setIntegral_sq_norm_fourier_eq_inner s hs u v
  rw [hE]
  calc s * (⟪T_op s u, u⟫_ℝ + ⟪T_op s v, v⟫_ℝ)
      ≤ s * (M * ‖u‖ ^ 2 + M * ‖v‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add (hM u) (hM v)) hs.le
    _ = s * M * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by ring
    _ = s * M := by rw [hnorm_sum, mul_one]

end EnergyCorrespondence

section SchurComplement

private def M_op (p : ℝ × ℝ) : H_unit →L[ℝ] H_unit :=
  p.2 • ContinuousLinearMap.id ℝ H_unit - P_perp * T_op p.1 * P_perp

private def invM_op (p : ℝ × ℝ) : H_unit →L[ℝ] H_unit := Ring.inverse (M_op p)

private def w_vec (p : ℝ × ℝ) : H_unit := invM_op p (P_perp (T_op p.1 e₀))

private def F_schur (p : ℝ × ℝ) : ℝ := p.2 - ⟪T_op p.1 e₀, e₀⟫_ℝ - ⟪T_op p.1 (w_vec p), e₀⟫_ℝ

private lemma M_op_zero_one : M_op (0, 1) = (1 : H_unit →L[ℝ] H_unit) := by
  simp only [M_op, one_smul, T_op_zero_eq_P₀, P_perp_comp_P₀, zero_mul, sub_zero]; rfl

private lemma analyticAt_M_op : AnalyticAt ℝ M_op (0, 1) :=
  (analyticAt_snd.smul analyticAt_const).sub ((analyticAt_const.mul
    ((analyticAt_T_op (0, 1).1).comp (analyticAt_fst (p := ((0 : ℝ), (1 : ℝ)))))).mul
      analyticAt_const)

private lemma analyticAt_invM_op : AnalyticAt ℝ invM_op (0, 1) :=
  (show AnalyticAt ℝ Ring.inverse (M_op (0, 1)) from
    M_op_zero_one ▸ analyticAt_inverse (𝕜 := ℝ) (1 : (H_unit →L[ℝ] H_unit)ˣ)).comp analyticAt_M_op

private lemma analyticAt_T_op_fst : AnalyticAt ℝ (fun p : ℝ × ℝ ↦ T_op p.1 e₀) (0, 1) :=
  ((ContinuousLinearMap.id ℝ (H_unit →L[ℝ] H_unit)).analyticAt_bilinear _).comp
    (((analyticAt_T_op (0, 1).1).comp (analyticAt_fst (p := ((0 : ℝ), (1 : ℝ))))).prod
      analyticAt_const)

private lemma analyticAt_w_vec : AnalyticAt ℝ w_vec (0, 1) :=
  ((ContinuousLinearMap.id ℝ (H_unit →L[ℝ] H_unit)).analyticAt_bilinear _).comp
    (analyticAt_invM_op.prod ((P_perp.analyticAt _).comp analyticAt_T_op_fst))

private lemma analyticAt_F_schur : AnalyticAt ℝ F_schur (0, 1) := by
  have hTw : AnalyticAt ℝ (fun p : ℝ × ℝ ↦ T_op p.1 (w_vec p)) (0, 1) :=
    ((ContinuousLinearMap.id ℝ (H_unit →L[ℝ] H_unit)).analyticAt_bilinear _).comp
      (((analyticAt_T_op (0, 1).1).comp (analyticAt_fst (p := ((0 : ℝ), (1 : ℝ))))).prod
        analyticAt_w_vec)
  have h1 : AnalyticAt ℝ (fun p : ℝ × ℝ ↦ ⟪T_op p.1 e₀, e₀⟫_ℝ) (0, 1) := by
    rw [show (fun p : ℝ × ℝ ↦ ⟪T_op p.1 e₀, e₀⟫_ℝ) = fun p ↦ (innerSL ℝ e₀) (T_op p.1 e₀) from
      funext fun p ↦ real_inner_comm _ _]
    exact (innerSL ℝ e₀).analyticAt _ |>.comp analyticAt_T_op_fst
  have h2 : AnalyticAt ℝ (fun p : ℝ × ℝ ↦ ⟪T_op p.1 (w_vec p), e₀⟫_ℝ) (0, 1) := by
    rw [show (fun p : ℝ × ℝ ↦ ⟪T_op p.1 (w_vec p), e₀⟫_ℝ) =
        fun p ↦ (innerSL ℝ e₀) (T_op p.1 (w_vec p)) from funext fun p ↦ real_inner_comm _ _]
    exact (innerSL ℝ e₀).analyticAt _ |>.comp hTw
  exact (analyticAt_snd.sub h1).sub h2

private lemma F_schur_zero_left (μ : ℝ) : F_schur (0, μ) = μ - 1 := by
  have hw0 : w_vec (0, μ) = 0 := by simp [w_vec, T_op_zero_eq_P₀, P₀_e₀, P_perp_e₀]
  have he0 : ⟪T_op 0 e₀, e₀⟫_ℝ = 1 := by
    rw [T_op_zero_eq_P₀, P₀_e₀, real_inner_self_eq_norm_sq, norm_e₀_sq]
  simp only [F_schur, hw0, map_zero, inner_zero_left, sub_zero, he0]

private lemma P₀_comm_M_op (p : ℝ × ℝ) : P₀ * M_op p = M_op p * P₀ := by
  ext1 φ
  have h1 : P₀ (P_perp (T_op p.1 (P_perp φ))) = 0 := by
    change (P₀ * P_perp) (T_op p.1 (P_perp φ)) = 0; rw [P₀_comp_P_perp]; rfl
  have h2 : P_perp (T_op p.1 (P_perp (P₀ φ))) = 0 := by
    change P_perp (T_op p.1 ((P_perp * P₀) φ)) = 0; rw [P_perp_comp_P₀]; simp
  calc (P₀ * M_op p) φ = P₀ (p.2 • φ - P_perp (T_op p.1 (P_perp φ))) := rfl
    _ = p.2 • P₀ φ - 0 := by rw [map_sub, map_smul, h1]
    _ = p.2 • P₀ φ - P_perp (T_op p.1 (P_perp (P₀ φ))) := by rw [h2]
    _ = (M_op p * P₀) φ := rfl

private lemma P₀_w_vec_eq_zero {p : ℝ × ℝ} (hp : IsUnit (M_op p)) : P₀ (w_vec p) = 0 := by
  obtain ⟨u, hu⟩ := hp
  have hu_comm : P₀ * (u⁻¹ : (H_unit →L[ℝ] H_unit)ˣ) = (u⁻¹ : (H_unit →L[ℝ] H_unit)ˣ) * P₀ := calc
    P₀ * (u⁻¹ : (H_unit →L[ℝ] H_unit)ˣ) = (u⁻¹ : _) * (u : _) * P₀ * (u⁻¹ : _) := by simp
    _ = (u⁻¹ : _) * (M_op p * P₀) * (u⁻¹ : _) := by rw [← hu]; simp only [mul_assoc]
    _ = (u⁻¹ : _) * (P₀ * M_op p) * (u⁻¹ : _) := by rw [P₀_comm_M_op]
    _ = (u⁻¹ : _) * (P₀ * ((u : _) * (u⁻¹ : _))) := by rw [← hu]; simp only [mul_assoc]
    _ = (u⁻¹ : _) * P₀ := by simp
  have hinv : invM_op p = (u⁻¹ : (H_unit →L[ℝ] H_unit)ˣ) := by rw [invM_op, ← hu, Ring.inverse_unit]
  calc P₀ (w_vec p) = (P₀ * invM_op p) (P_perp (T_op p.1 e₀)) := rfl
    _ = (invM_op p * P₀) (P_perp (T_op p.1 e₀)) := by rw [hinv, hu_comm]
    _ = invM_op p ((P₀ * P_perp) (T_op p.1 e₀)) := rfl
    _ = 0 := by rw [P₀_comp_P_perp]; simp

private lemma T_op_eigenvector_of_F_schur_eq_zero {p : ℝ × ℝ} (hp : IsUnit (M_op p))
    (hF : F_schur p = 0) : T_op p.1 (e₀ + w_vec p) = p.2 • (e₀ + w_vec p) := by
  have hP₀w : P₀ (w_vec p) = 0 := P₀_w_vec_eq_zero hp
  have hP_perp_w : P_perp (w_vec p) = w_vec p := by
    change w_vec p - P₀ (w_vec p) = w_vec p; rw [hP₀w, sub_zero]
  have hM_w : M_op p (w_vec p) = P_perp (T_op p.1 e₀) := by
    obtain ⟨u, hu⟩ := hp; rw [w_vec, invM_op, ← hu, Ring.inverse_unit]
    change ((u : H_unit →L[ℝ] H_unit) * (u⁻¹ : (H_unit →L[ℝ] H_unit)ˣ)) (P_perp (T_op p.1 e₀)) = _
    simp
  have hP_perp_eq : P_perp (T_op p.1 (e₀ + w_vec p)) = p.2 • w_vec p := by
    have hM_expand : M_op p (w_vec p) = p.2 • w_vec p - P_perp (T_op p.1 (w_vec p)) := by
      simp only [M_op, sub_apply, smul_apply, ContinuousLinearMap.id_apply, mul_apply_eq_comp,
        hP_perp_w]
    rw [hM_expand] at hM_w; rw [map_add, map_add]; exact eq_of_sub_eq_zero (by rw [← hM_w]; abel)
  have hP₀_eq : P₀ (T_op p.1 (e₀ + w_vec p)) = p.2 • e₀ := by
    have hmu : ⟪T_op p.1 (e₀ + w_vec p), e₀⟫_ℝ = p.2 := by
      dsimp only [F_schur] at hF; rw [map_add, inner_add_left]; linarith
    rw [P₀_apply, real_inner_comm, hmu]
  calc T_op p.1 (e₀ + w_vec p)
      = P₀ (T_op p.1 (e₀ + w_vec p)) + P_perp (T_op p.1 (e₀ + w_vec p)) := by simp [P_perp]
    _ = p.2 • e₀ + p.2 • w_vec p := by rw [hP₀_eq, hP_perp_eq]
    _ = p.2 • (e₀ + w_vec p) := (smul_add _ _ _).symm

private lemma small_window_eigenvalue_branch :
    ∃ (r : ℝ) (μ_fn : ℝ → ℝ), 0 < r ∧ AnalyticOnNhd ℝ μ_fn (Set.Ioo (-r) r) ∧
      (∀ s ∈ Set.Ioo (-r) r, μ_fn (-s) = μ_fn s) ∧
      (μ_fn - (fun s : ℝ ↦ 1 - Real.pi ^ 2 / 36 * s ^ 2)) =O[𝓝 (0 : ℝ)] (fun s : ℝ ↦ s ^ 4) ∧
      ∀ s ∈ Set.Ioo (0 : ℝ) r, paleyWienerConcentration (1 / 2) s = s * μ_fn s := by
  have hF0 : F_schur (0, 1) = 0 := by simp [F_schur_zero_left]
  have hdF : deriv (fun z : ℝ ↦ F_schur (0, z)) 1 ≠ 0 := by
    simp_rw [F_schur_zero_left]; rw [((hasDerivAt_id' 1).sub_const 1).deriv]; exact one_ne_zero
  obtain ⟨μ_fn, hμ_an, hμ_zero, hF_eq, hF_iff⟩ :=
    analyticAt_F_schur.exists_analyticAt_eventually_eq_zero_iff hF0 hdF
  change AnalyticAt ℝ μ_fn 0 at hμ_an; change μ_fn 0 = 1 at hμ_zero
  change ∀ᶠ w in 𝓝 (0 : ℝ), F_schur (w, μ_fn w) = 0 at hF_eq
  have hpair_cont : ContinuousAt (fun s : ℝ ↦ (s, μ_fn s)) 0 :=
    continuousAt_id.prodMk hμ_an.continuousAt
  have hμ_even : ∀ᶠ s in 𝓝 (0 : ℝ), μ_fn (-s) = μ_fn s := by
    have hF_iff_neg := (continuous_neg.continuousAt.prodMk hμ_an.continuousAt).eventually
      (by simpa [hμ_zero] using hF_iff)
    filter_upwards [hF_eq, hF_iff_neg] with s hs_eq hs_iff
    exact hs_iff.mp ((by simp only [F_schur, w_vec, invM_op, M_op, T_op_neg] :
      F_schur (-s, μ_fn s) = F_schur (s, μ_fn s)).trans hs_eq)
  have hM_unit : ∀ᶠ s in 𝓝 (0 : ℝ), IsUnit (M_op (s, μ_fn s)) := by
    have hcont : ContinuousAt (fun s : ℝ ↦ M_op (s, μ_fn s)) 0 :=
      analyticAt_M_op.continuousAt.comp_of_eq hpair_cont (by simp [hμ_zero])
    have h0 : ‖(1 : H_unit →L[ℝ] H_unit) - M_op (0, μ_fn 0)‖ < 1 := by
      rw [hμ_zero, M_op_zero_one, sub_self]; simp
    filter_upwards [(continuousAt_const.sub hcont).norm.eventually_lt continuousAt_const h0]
      with s hs_lt
    have hu := isUnit_one_sub_of_norm_lt_one hs_lt; rwa [Pi.sub_apply, sub_sub_cancel] at hu
  have hw_small : ∀ᶠ s in 𝓝 (0 : ℝ), ‖w_vec (s, μ_fn s)‖ ^ 2 ≤ 1 / 4 := by
    have hw_cont : ContinuousAt (fun s : ℝ ↦ w_vec (s, μ_fn s)) 0 :=
      analyticAt_w_vec.continuousAt.comp_of_eq hpair_cont (by simp [hμ_zero])
    have hw0 : ‖w_vec (0, μ_fn 0)‖ ^ 2 < 1 / 4 := by
      have : w_vec (0, μ_fn 0) = 0 := by simp [w_vec, T_op_zero_eq_P₀, P₀_e₀, P_perp_e₀]
      rw [this]; simp
    exact ((hw_cont.norm.pow 2).eventually_lt continuousAt_const hw0).mono fun _ h ↦ h.le
  have hT_small : ∀ᶠ s in 𝓝 (0 : ℝ), ‖T_op s - P₀‖ ≤ 1 / 4 := by
    have hT0 : ‖T_op 0 - P₀‖ < 1 / 4 := by rw [T_op_zero_eq_P₀, sub_self]; simp
    exact (((analyticAt_T_op 0).continuousAt.sub continuousAt_const).norm.eventually_lt
      continuousAt_const hT0).mono fun _ h ↦ h.le
  have hμ_ge : ∀ᶠ s in 𝓝 (0 : ℝ), 3 / 4 ≤ μ_fn s :=
    (continuousAt_const.eventually_lt hμ_an.continuousAt
      (by rw [hμ_zero]; norm_num)).mono fun _ h ↦ h.le
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hμ_an.eventually_analyticAt.and
    (hμ_even.and (hM_unit.and (hF_eq.and (hw_small.and (hT_small.and hμ_ge))))))
  have hIoo_ball : ∀ s ∈ Set.Ioo (-r) r, s ∈ Metric.ball (0 : ℝ) r := fun s ⟨hs1, hs2⟩ ↦ by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]; exact ⟨hs1, hs2⟩
  refine ⟨r, μ_fn, hr, fun s hs ↦ (hball (hIoo_ball s hs)).1,
    fun s hs ↦ (hball (hIoo_ball s hs)).2.1, ?_, fun s ⟨hs0, hsr⟩ ↦ ?_⟩
  · have hw_O : (fun s : ℝ ↦ w_vec (s, μ_fn s)) =O[𝓝 (0 : ℝ)] fun s : ℝ ↦ s ^ 2 := by
      obtain ⟨C₂, hC₂⟩ := Asymptotics.isBigO_iff.mp T_op_taylor_two_isBigO
      have hinv_cont : ContinuousAt (fun s : ℝ ↦ invM_op (s, μ_fn s)) 0 :=
        analyticAt_invM_op.continuousAt.comp_of_eq hpair_cont (by simp [hμ_zero])
      obtain ⟨C₁, hC₁⟩ := Asymptotics.isBigO_iff.mp (hinv_cont.norm.isBigO_one ℝ)
      refine Asymptotics.isBigO_iff.mpr ⟨C₁ * (‖P_perp‖ * C₂), ?_⟩
      filter_upwards [hC₁, hC₂] with s hs1 hs2
      rw [Real.norm_of_nonneg (norm_nonneg _), norm_one, mul_one] at hs1
      have hPperp_T : ‖P_perp (T_op s e₀)‖ ≤ ‖P_perp‖ * (C₂ * ‖s ^ 2‖) := calc
        ‖P_perp (T_op s e₀)‖ = ‖P_perp ((T_op s - P₀) e₀)‖ := by simp [sub_apply, P₀_e₀, P_perp_e₀]
        _ ≤ ‖P_perp‖ * ‖(T_op s - P₀) e₀‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖P_perp‖ * (‖T_op s - P₀‖ * ‖e₀‖) := by gcongr; exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖P_perp‖ * (C₂ * ‖s ^ 2‖) := by rw [norm_e₀, mul_one]; gcongr
      calc ‖w_vec (s, μ_fn s)‖
          ≤ ‖invM_op (s, μ_fn s)‖ * ‖P_perp (T_op s e₀)‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ C₁ * (‖P_perp‖ * (C₂ * ‖s ^ 2‖)) :=
            mul_le_mul hs1 hPperp_T (norm_nonneg _) ((norm_nonneg _).trans hs1)
        _ = C₁ * (‖P_perp‖ * C₂) * ‖s ^ 2‖ := by ring
    have hrem_O : (fun s : ℝ ↦ ⟪T_op s (w_vec (s, μ_fn s)), e₀⟫_ℝ) =O[𝓝 (0 : ℝ)]
        fun s : ℝ ↦ s ^ 4 := by
      obtain ⟨C₁, hC₁⟩ := Asymptotics.isBigO_iff.mp T_op_taylor_two_isBigO
      obtain ⟨C₂, hC₂⟩ := Asymptotics.isBigO_iff.mp hw_O
      refine Asymptotics.isBigO_iff.mpr ⟨C₁ * C₂, ?_⟩
      filter_upwards [hC₁, hC₂, hM_unit] with s hs1 hs2 hs_unit
      have hw_orth : ⟪w_vec (s, μ_fn s), e₀⟫_ℝ = 0 :=
        inner_e₀_eq_zero_of_P₀_eq_zero (P₀_w_vec_eq_zero hs_unit)
      have heq : ⟪T_op s (w_vec (s, μ_fn s)), e₀⟫_ℝ =
          ⟪(T_op s - P₀) (w_vec (s, μ_fn s)), e₀⟫_ℝ := by
        rw [sub_apply, inner_sub_left, P₀_symm, P₀_e₀, hw_orth, sub_zero]
      rw [heq, Real.norm_eq_abs]
      calc |⟪(T_op s - P₀) (w_vec (s, μ_fn s)), e₀⟫_ℝ|
          ≤ ‖(T_op s - P₀) (w_vec (s, μ_fn s))‖ * ‖e₀‖ := abs_real_inner_le_norm _ _
        _ ≤ (‖T_op s - P₀‖ * ‖w_vec (s, μ_fn s)‖) * 1 := by
            rw [norm_e₀]; gcongr; exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ (C₁ * ‖s ^ 2‖) * (C₂ * ‖s ^ 2‖) := by
            rw [mul_one]; exact mul_le_mul hs1 hs2 (norm_nonneg _) ((norm_nonneg _).trans hs1)
        _ = C₁ * C₂ * ‖s ^ 4‖ := by simp only [Real.norm_eq_abs, abs_pow]; ring
    have hmain_O : (fun s : ℝ ↦ ⟪T_op s e₀, e₀⟫_ℝ - (1 - Real.pi ^ 2 / 36 * s ^ 2)) =O[𝓝 (0 : ℝ)]
        fun s : ℝ ↦ s ^ 4 := by
      obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp T_op_taylor_four_isBigO
      refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
      filter_upwards [hC] with s hs
      have heq : ⟪T_op s e₀, e₀⟫_ℝ - (1 - Real.pi ^ 2 / 36 * s ^ 2) =
          ⟪(T_op s - (P₀ + s ^ 2 • A_op 1)) e₀, e₀⟫_ℝ := by
        simp only [sub_apply, add_apply, smul_apply, inner_sub_left, inner_add_left,
          real_inner_smul_left, P₀_e₀, real_inner_self_eq_norm_sq, norm_e₀_sq,
          inner_A_op_one_e₀_e₀]
        ring
      rw [heq, Real.norm_eq_abs]
      calc |⟪(T_op s - (P₀ + s ^ 2 • A_op 1)) e₀, e₀⟫_ℝ|
          ≤ ‖(T_op s - (P₀ + s ^ 2 • A_op 1)) e₀‖ * ‖e₀‖ := abs_real_inner_le_norm _ _
        _ ≤ (‖T_op s - (P₀ + s ^ 2 • A_op 1)‖ * 1) * 1 := by
            rw [norm_e₀]; gcongr
            simpa only [norm_e₀] using ContinuousLinearMap.le_opNorm
              (T_op s - (P₀ + s ^ 2 • A_op 1)) e₀
        _ ≤ C * ‖s ^ 4‖ := by simpa only [mul_one] using hs
    have hdiff_eq : (fun s : ℝ ↦ (⟪T_op s e₀, e₀⟫_ℝ - (1 - Real.pi ^ 2 / 36 * s ^ 2)) +
          ⟪T_op s (w_vec (s, μ_fn s)), e₀⟫_ℝ) =ᶠ[𝓝 (0 : ℝ)]
        (μ_fn - fun s : ℝ ↦ 1 - Real.pi ^ 2 / 36 * s ^ 2) := by
      filter_upwards [hF_eq] with s hs
      dsimp only [F_schur, Pi.sub_apply] at hs ⊢; linarith
    exact (hmain_O.add hrem_O).congr' hdiff_eq EventuallyEq.rfl
  · obtain ⟨_, _, hs_unit, hs_F, hs_w, hs_T, hs_ge⟩ := hball (hIoo_ball s ⟨by linarith, hsr⟩)
    set w := w_vec (s, μ_fn s)
    set v := e₀ + w
    have hw_orth : ⟪w, e₀⟫_ℝ = 0 := inner_e₀_eq_zero_of_P₀_eq_zero (P₀_w_vec_eq_zero hs_unit)
    have hv_norm_sq : ‖v‖ ^ 2 = 1 + ‖w‖ ^ 2 := by
      rw [norm_add_sq_real, norm_e₀_sq, (real_inner_comm _ _).trans hw_orth, mul_zero, add_zero]
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr fun hv0 ↦ by
      have h1 : 0 < ‖v‖ ^ 2 := by rw [hv_norm_sq]; linarith [sq_nonneg ‖w‖]
      rw [hv0, norm_zero, zero_pow two_ne_zero] at h1; exact lt_irrefl 0 h1
    have hv_eig : T_op s v = μ_fn s • v := T_op_eigenvector_of_F_schur_eq_zero hs_unit hs_F
    have h_lower : s * μ_fn s ≤ paleyWienerConcentration (1 / 2) s := by
      let v_unit : H_unit := ‖v‖⁻¹ • v
      have hv_unit_norm : ‖v_unit‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
      have h_in_v : ⟪T_op s v_unit, v_unit⟫_ℝ = μ_fn s := by
        simp only [v_unit, map_smul, hv_eig, real_inner_smul_left, real_inner_smul_right,
          real_inner_self_eq_norm_sq]
        field_simp [hv_pos.ne']
      exact h_in_v ▸ mul_inner_T_op_le_paleyWienerConcentration hs0 hv_unit_norm
    have h_upper : paleyWienerConcentration (1 / 2) s ≤ s * μ_fn s := by
      refine paleyWienerConcentration_le_mul_of_forall_inner_T_op_le hs0 fun φ ↦ ?_
      let c : ℝ := ⟪φ, v⟫_ℝ / ‖v‖ ^ 2
      let z : H_unit := φ - c • v
      have hzv : ⟪z, v⟫_ℝ = 0 := by
        simp only [z, c, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
        field_simp [pow_ne_zero 2 hv_pos.ne']; ring
      have hvz : ⟪v, z⟫_ℝ = 0 := (real_inner_comm _ _).trans hzv
      have hφ_eq : φ = c • v + z := by simp [z]
      have hφ_sq : ‖φ‖ ^ 2 = ‖c • v‖ ^ 2 + ‖z‖ ^ 2 := by
        nth_rw 1 [hφ_eq]
        rw [norm_add_sq_real, real_inner_smul_left, hvz, mul_zero, mul_zero, add_zero]
      have hT_cross : ⟪T_op s (c • v), z⟫_ℝ = 0 := by
        rw [map_smul, hv_eig, real_inner_smul_left, real_inner_smul_left, hvz, mul_zero, mul_zero]
      have hT_cross' : ⟪T_op s z, c • v⟫_ℝ = 0 := by rw [T_op_symm, real_inner_comm, hT_cross]
      have hT_split : ⟪T_op s φ, φ⟫_ℝ = μ_fn s * ‖c • v‖ ^ 2 + ⟪T_op s z, z⟫_ℝ := by
        conv_lhs => rw [hφ_eq]
        rw [map_add, inner_add_left, inner_add_right, inner_add_right, hT_cross, hT_cross',
          add_zero, zero_add, map_smul, hv_eig, real_inner_smul_left, real_inner_smul_right,
          real_inner_smul_left, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, mul_pow,
          sq_abs]; ring
      have hz_P₀ : ⟪P₀ z, z⟫_ℝ ≤ (1 / 4 : ℝ) * ‖z‖ ^ 2 := by
        have hze0 : ⟪z, e₀⟫_ℝ = -⟪z, w⟫_ℝ := by
          linarith [show ⟪z, e₀⟫_ℝ + ⟪z, w⟫_ℝ = 0 from (inner_add_right _ _ _).symm.trans hzv]
        have habs : |⟪z, e₀⟫_ℝ| ≤ ‖z‖ * ‖w‖ := by
          rw [hze0, abs_neg]; exact abs_real_inner_le_norm z w
        rw [show ⟪P₀ z, z⟫_ℝ = |⟪z, e₀⟫_ℝ| ^ 2 by
          rw [P₀_apply, real_inner_smul_left, real_inner_comm e₀ z, ← sq, sq_abs]]
        calc |⟪z, e₀⟫_ℝ| ^ 2 ≤ (‖z‖ * ‖w‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
          _ = ‖w‖ ^ 2 * ‖z‖ ^ 2 := by rw [mul_pow, mul_comm]
          _ ≤ (1 / 4 : ℝ) * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_right hs_w (sq_nonneg _)
      have hz_rem : ⟪(T_op s - P₀) z, z⟫_ℝ ≤ (1 / 4 : ℝ) * ‖z‖ ^ 2 := calc
        ⟪(T_op s - P₀) z, z⟫_ℝ ≤ |⟪(T_op s - P₀) z, z⟫_ℝ| := le_abs_self _
        _ ≤ ‖(T_op s - P₀) z‖ * ‖z‖ := abs_real_inner_le_norm _ _
        _ ≤ (‖T_op s - P₀‖ * ‖z‖) * ‖z‖ := by gcongr; exact ContinuousLinearMap.le_opNorm _ _
        _ = ‖T_op s - P₀‖ * ‖z‖ ^ 2 := by ring
        _ ≤ (1 / 4 : ℝ) * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_right hs_T (sq_nonneg _)
      have hz_bd : ⟪T_op s z, z⟫_ℝ ≤ μ_fn s * ‖z‖ ^ 2 := by
        have hsplit : ⟪T_op s z, z⟫_ℝ = ⟪P₀ z, z⟫_ℝ + ⟪(T_op s - P₀) z, z⟫_ℝ := by
          rw [sub_apply, inner_sub_left]; ring
        calc ⟪T_op s z, z⟫_ℝ ≤ (1 / 4 : ℝ) * ‖z‖ ^ 2 + (1 / 4 : ℝ) * ‖z‖ ^ 2 :=
              hsplit ▸ add_le_add hz_P₀ hz_rem
          _ = (1 / 2 : ℝ) * ‖z‖ ^ 2 := by ring
          _ ≤ (3 / 4 : ℝ) * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
          _ ≤ μ_fn s * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_right hs_ge (sq_nonneg _)
      rw [hT_split, hφ_sq, mul_add]; exact add_le_add_right hz_bd _
    exact le_antisymm h_upper h_lower

private lemma isBigO_deriv_pow_four_of_isBigO_pow_five {R : ℝ → ℝ}
    (hR : AnalyticAt ℝ R 0) (hR5 : R =O[𝓝 (0 : ℝ)] fun s : ℝ ↦ s ^ 5) :
    deriv R =O[𝓝 (0 : ℝ)] fun s : ℝ ↦ s ^ 4 := by
  have hord5 : (5 : ℕ∞) ≤ analyticOrderAt R 0 := by
    have hm := analyticOrderAt_centeredMonomial (𝕜 := ℝ) (z₀ := 0) (n := 5)
    have hpow : analyticOrderAt (fun s : ℝ ↦ s ^ 5) 0 = (5 : ℕ∞) := by
      change analyticOrderAt ((fun x : ℝ ↦ x) ^ 5) 0 = (5 : ℕ∞)
      exact_mod_cast (by simpa only [sub_zero] using hm :
        analyticOrderAt ((fun x : ℝ ↦ x) ^ 5) 0 = ((5 : ℕ) : ℕ∞))
    exact hpow ▸ hR.analyticOrderAt_le_of_isBigO hR5
  have hR0 : R 0 = 0 := tendsto_nhds_unique hR.continuousAt.tendsto
    (hR5.trans_tendsto (by simpa using ((continuous_pow 5).continuousAt (x := (0 : ℝ))).tendsto))
  have hord_deriv : (4 : ℕ∞) ≤ analyticOrderAt (deriv R) 0 :=
    (analyticOrderAt_deriv_ge_iff hR hR0).mpr hord5
  obtain ⟨G, hG_an, hG_eq⟩ := (natCast_le_analyticOrderAt hR.deriv).mp hord_deriv
  have hG_bd : G =O[𝓝 (0 : ℝ)] fun _ : ℝ ↦ (1 : ℝ) :=
    Asymptotics.isBigO_norm_left.mp (hG_an.continuousAt.norm.isBigO_one ℝ)
  have hprod : (fun s : ℝ ↦ s ^ 4 * G s) =O[𝓝 (0 : ℝ)] fun s : ℝ ↦ s ^ 4 := by
    simpa only [mul_one] using (Asymptotics.isBigO_refl (fun s : ℝ ↦ s ^ 4) _).mul hG_bd
  refine hprod.congr' ?_ EventuallyEq.rfl
  filter_upwards [hG_eq] with s hs; simpa [sub_zero, smul_eq_mul] using hs.symm

end SchurComplement

section PublicAPI

private lemma tendsto_two_mul_nhdsGT {B : ℝ} (hB : 0 < B) :
    Tendsto (fun s : ℝ ↦ 2 * B * s) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
  have hc : ContinuousAt (fun s : ℝ ↦ 2 * B * s) 0 := by fun_prop
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,
    eventually_nhdsWithin_iff.mpr (.of_forall fun _ hs ↦ mul_pos (by linarith) hs)⟩
  simpa using hc.continuousWithinAt (s := Set.Ioi (0 : ℝ)) |>.tendsto

private lemma isBigO_comp_two_mul {B : ℝ} (hB : 0 < B) {f : ℝ → ℝ} {k : ℕ}
    (hf : f =O[𝓝[>] (0 : ℝ)] fun s : ℝ ↦ s ^ k) :
    (fun s : ℝ ↦ f (2 * B * s)) =O[𝓝[>] (0 : ℝ)] fun s : ℝ ↦ s ^ k := by
  have hrhs : (fun s : ℝ ↦ (2 * B * s) ^ k) =O[𝓝[>] (0 : ℝ)] fun s : ℝ ↦ s ^ k := by
    refine Asymptotics.isBigO_iff.mpr ⟨(2 * B) ^ k, .of_forall fun s ↦ ?_⟩
    rw [mul_pow, norm_mul, Real.norm_of_nonneg (pow_nonneg (by linarith) k)]
  exact (hf.comp_tendsto (tendsto_two_mul_nhdsGT hB)).trans hrhs

private lemma tendsto_pow_four_nhdsGT :
    Tendsto (fun s : ℝ ↦ s ^ 4) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  (((continuous_pow 4).continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds).trans_eq
    (by norm_num)

/-- Local real-analyticity and odd extension of `λ_{1/2}(s)` near `0`:
there exist `r > 0` and an odd function `Λ_ext : ℝ → ℝ` analytic on `(-r, r)` that agrees with
`paleyWienerConcentration (1 / 2)` on `[0, r)`. -/
theorem exists_analyticOnNhd_eq_paleyWienerConcentration_half :
    ∃ r > (0 : ℝ), ∃ Λ_ext : ℝ → ℝ, AnalyticOnNhd ℝ Λ_ext (Set.Ioo (-r) r) ∧
      (∀ s : ℝ, Λ_ext (-s) = -Λ_ext s) ∧
      ∀ s ∈ Set.Ico 0 r, paleyWienerConcentration (1 / 2) s = Λ_ext s := by
  obtain ⟨r, μ_fn, hr, hμ_an, hμ_even, -, hconc⟩ := small_window_eigenvalue_branch
  let Λ_ext : ℝ → ℝ := fun s ↦ (s * (μ_fn s + μ_fn (-s))) / 2
  refine ⟨r, hr, Λ_ext, fun s hs ↦ ?_, fun s ↦ by simp only [Λ_ext, neg_neg]; ring,
    fun s ⟨hs0, hsr⟩ ↦ ?_⟩
  · have hns : -s ∈ Set.Ioo (-r) r := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    exact (analyticAt_id.mul ((hμ_an s hs).add
      ((hμ_an (-s) hns).comp analyticAt_id.neg))).div_const
  · rcases eq_or_lt_of_le hs0 with rfl | hs_pos
    · simp [Λ_ext]
    · rw [hconc s ⟨hs_pos, hsr⟩]; simp only [Λ_ext, hμ_even s ⟨by linarith, hsr⟩]; ring

/-- `paleyWienerConcentration (1 / 2)` is real-analytic on a right-hand neighborhood `(0, r)` of
`0`. -/
theorem eventually_analyticAt_paleyWienerConcentration_half :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), AnalyticAt ℝ (paleyWienerConcentration (1 / 2)) s := by
  obtain ⟨r, hr, Λ_ext, hΛ_an, -, hΛ_eq⟩ := exists_analyticOnNhd_eq_paleyWienerConcentration_half
  filter_upwards [Ioo_mem_nhdsGT hr] with s hs
  exact (hΛ_an s ⟨by linarith [hs.1], hs.2⟩).congr
    (eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun x hx ↦ (hΛ_eq x ⟨hx.1.le, hx.2⟩).symm)

/-- `paleyWienerConcentration (1 / 2)` is differentiable on a right-hand neighborhood of `0`. -/
theorem eventually_differentiableAt_paleyWienerConcentration_half :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), DifferentiableAt ℝ (paleyWienerConcentration (1 / 2)) s :=
  eventually_analyticAt_paleyWienerConcentration_half.mono fun _ h ↦ h.differentiableAt

/-- For every `0 < B`, `paleyWienerConcentration B` is real-analytic on a right-hand neighborhood
of `0`. -/
theorem eventually_analyticAt_paleyWienerConcentration {B : ℝ} (hB : 0 < B) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), AnalyticAt ℝ (paleyWienerConcentration B) s := by
  filter_upwards [(tendsto_two_mul_nhdsGT hB).eventually
    eventually_analyticAt_paleyWienerConcentration_half] with s hs
  exact (hs.comp (analyticAt_const.mul analyticAt_id)).congr
    (.of_forall fun x ↦ (paleyWienerConcentration_eq_half_mul hB x).symm)

/-- For every `0 < B`, `paleyWienerConcentration B` is differentiable on a right-hand neighborhood
of `0`. -/
theorem eventually_differentiableAt_paleyWienerConcentration {B : ℝ} (hB : 0 < B) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), DifferentiableAt ℝ (paleyWienerConcentration B) s :=
  (eventually_analyticAt_paleyWienerConcentration hB).mono fun _ h ↦ h.differentiableAt

/-- Small-window asymptotic expansion of `λ_{1/2}(s)` as `s → 0⁺`:
`λ_{1/2}(s) = s - (π² / 36) s³ + O(s⁵)`. -/
theorem isBigO_paleyWienerConcentration_half_sub :
    (fun s : ℝ ↦ paleyWienerConcentration (1 / 2) s - (s - Real.pi ^ 2 / 36 * s ^ 3))
      =O[𝓝[>] (0 : ℝ)] (fun s : ℝ ↦ s ^ 5) := by
  obtain ⟨r, μ_fn, hr, -, -, hμ_O, hconc⟩ := small_window_eigenvalue_branch
  have hmul : (fun s : ℝ ↦ s * μ_fn s - (s - Real.pi ^ 2 / 36 * s ^ 3)) =O[𝓝 (0 : ℝ)]
      fun s : ℝ ↦ s ^ 5 :=
    ((Asymptotics.isBigO_refl (fun s : ℝ ↦ s) (𝓝 (0 : ℝ))).mul hμ_O).congr'
      (.of_forall fun s ↦ by simp only [Pi.sub_apply]; ring) (.of_forall fun s ↦ by ring)
  refine (hmul.mono nhdsWithin_le_nhds).congr' ?_ EventuallyEq.rfl
  filter_upwards [Ioo_mem_nhdsGT hr] with s hs; rw [hconc s hs]

/-- Small-window asymptotic expansion of `λ_{1/2}'(s)` as `s → 0⁺`:
`λ_{1/2}'(s) = 1 - (π² / 12) s² + O(s⁴)`. -/
theorem isBigO_deriv_paleyWienerConcentration_half_sub :
    (fun s : ℝ ↦ deriv (paleyWienerConcentration (1 / 2)) s - (1 - Real.pi ^ 2 / 12 * s ^ 2))
      =O[𝓝[>] (0 : ℝ)] (fun s : ℝ ↦ s ^ 4) := by
  obtain ⟨r, μ_fn, hr, hμ_an, -, hμ_O, hconc⟩ := small_window_eigenvalue_branch
  let R : ℝ → ℝ := fun s ↦ s * μ_fn s - (s - Real.pi ^ 2 / 36 * s ^ 3)
  have hR_an : AnalyticAt ℝ R 0 := (analyticAt_id.mul (hμ_an 0 ⟨by linarith, hr⟩)).sub
    (analyticAt_id.sub (analyticAt_const.mul (analyticAt_id.pow 3)))
  have hR5 : R =O[𝓝 (0 : ℝ)] fun s : ℝ ↦ s ^ 5 :=
    ((Asymptotics.isBigO_refl (fun s : ℝ ↦ s) (𝓝 (0 : ℝ))).mul hμ_O).congr'
      (.of_forall fun s ↦ by simp only [R, Pi.sub_apply]; ring) (.of_forall fun s ↦ by ring)
  refine ((isBigO_deriv_pow_four_of_isBigO_pow_five hR_an hR5).mono nhdsWithin_le_nhds).congr'
    ?_ EventuallyEq.rfl
  filter_upwards [Ioo_mem_nhdsGT hr] with s hs
  have hconc_nhds : paleyWienerConcentration (1 / 2) =ᶠ[𝓝 s] fun x ↦ x * μ_fn x :=
    eventually_of_mem (isOpen_Ioo.mem_nhds hs) hconc
  have hdiff_mul := (hasDerivAt_id' s).mul
    (hμ_an s ⟨by linarith [hs.1], hs.2⟩).differentiableAt.hasDerivAt
  have hpoly : HasDerivAt (fun x : ℝ ↦ x - Real.pi ^ 2 / 36 * x ^ 3)
      (1 - Real.pi ^ 2 / 12 * s ^ 2) s := by
    convert (hasDerivAt_id' s).sub ((hasDerivAt_pow 3 s).const_mul (Real.pi ^ 2 / 36)) using 1; ring
  have hR_deriv :
      HasDerivAt R (deriv (fun x ↦ x * μ_fn x) s - (1 - Real.pi ^ 2 / 12 * s ^ 2)) s :=
    (hdiff_mul.differentiableAt.hasDerivAt).sub hpoly
  rw [hR_deriv.deriv, hconc_nhds.deriv_eq]

/-- Small-window asymptotic expansion of `λ_B(s)` for general bandwidth `0 < B`:
`λ_B(s) = 2 B s - (2 π² B³ / 9) s³ + O(s⁵)` as `s → 0⁺`. -/
theorem isBigO_paleyWienerConcentration_sub {B : ℝ} (hB : 0 < B) :
    (fun s : ℝ ↦
        paleyWienerConcentration B s - (2 * B * s - 2 * Real.pi ^ 2 * B ^ 3 / 9 * s ^ 3))
      =O[𝓝[>] (0 : ℝ)] (fun s : ℝ ↦ s ^ 5) :=
  (isBigO_comp_two_mul hB isBigO_paleyWienerConcentration_half_sub).congr_left fun s ↦ by
    rw [paleyWienerConcentration_eq_half_mul hB]; ring

/-- Small-window asymptotic expansion of `λ_B'(s)` for general bandwidth `0 < B`:
`λ_B'(s) = 2 B - (2 π² B³ / 3) s² + O(s⁴)` as `s → 0⁺`. -/
theorem isBigO_deriv_paleyWienerConcentration_sub {B : ℝ} (hB : 0 < B) :
    (fun s : ℝ ↦
        deriv (paleyWienerConcentration B) s - (2 * B - 2 * Real.pi ^ 2 * B ^ 3 / 3 * s ^ 2))
      =O[𝓝[>] (0 : ℝ)] (fun s : ℝ ↦ s ^ 4) :=
  ((isBigO_comp_two_mul hB isBigO_deriv_paleyWienerConcentration_half_sub).const_mul_left
    (2 * B)).congr_left fun s ↦ by rw [deriv_paleyWienerConcentration_eq_two_mul_mul hB]; ring

/-- Right-hand limit `lim_{s → 0⁺} λ_{1/2}(s) / s = 1`. -/
theorem tendsto_paleyWienerConcentration_half_div_zero_right :
    Tendsto (fun s : ℝ ↦ paleyWienerConcentration (1 / 2) s / s) (𝓝[>] 0) (𝓝 1) := by
  have hdiv : (fun s : ℝ ↦ paleyWienerConcentration (1 / 2) s / s - (1 - Real.pi ^ 2 / 36 * s ^ 2))
      =O[𝓝[>] (0 : ℝ)] (fun s : ℝ ↦ s ^ 4) := by
    have h1 := isBigO_paleyWienerConcentration_half_sub.mul
      (Asymptotics.isBigO_refl (fun s : ℝ ↦ s⁻¹) (𝓝[>] 0))
    refine (h1.trans_eventuallyEq ?_).congr' ?_ EventuallyEq.rfl <;>
      · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s); field_simp [hs.ne']
  have htend0 : Tendsto (fun s : ℝ ↦ paleyWienerConcentration (1 / 2) s / s -
      (1 - Real.pi ^ 2 / 36 * s ^ 2)) (𝓝[>] 0) (𝓝 0) :=
    hdiv.trans_tendsto tendsto_pow_four_nhdsGT
  have htend_poly : Tendsto (fun s : ℝ ↦ 1 - Real.pi ^ 2 / 36 * s ^ 2) (𝓝[>] 0) (𝓝 1) :=
    ((by fun_prop : ContinuousAt (fun s : ℝ ↦ 1 - Real.pi ^ 2 / 36 * s ^ 2) 0).tendsto.mono_left
      nhdsWithin_le_nhds).trans_eq (by norm_num)
  simpa using htend0.add htend_poly

/-- Right-hand limit `lim_{s → 0⁺} λ_B(s) / s = 2 B` for `0 < B`. -/
theorem tendsto_paleyWienerConcentration_div_zero_right {B : ℝ} (hB : 0 < B) :
    Tendsto (fun s : ℝ ↦ paleyWienerConcentration B s / s) (𝓝[>] 0) (𝓝 (2 * B)) := by
  have hcomp := (tendsto_paleyWienerConcentration_half_div_zero_right.comp
    (tendsto_two_mul_nhdsGT hB)).const_mul (2 * B)
  simp only [mul_one] at hcomp
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  rw [Function.comp_apply, paleyWienerConcentration_eq_half_mul hB]
  field_simp [(by linarith : (0 : ℝ) < 2 * B).ne', hs.ne']

/-- Right-hand limit `lim_{s → 0⁺} λ_{1/2}'(s) = 1`. -/
theorem tendsto_deriv_paleyWienerConcentration_half_zero_right :
    Tendsto (deriv (paleyWienerConcentration (1 / 2))) (𝓝[>] 0) (𝓝 1) := by
  have htend0 : Tendsto (fun s : ℝ ↦
      deriv (paleyWienerConcentration (1 / 2)) s - (1 - Real.pi ^ 2 / 12 * s ^ 2))
      (𝓝[>] 0) (𝓝 0) :=
    isBigO_deriv_paleyWienerConcentration_half_sub.trans_tendsto tendsto_pow_four_nhdsGT
  have htend_poly : Tendsto (fun s : ℝ ↦ 1 - Real.pi ^ 2 / 12 * s ^ 2) (𝓝[>] 0) (𝓝 1) :=
    ((by fun_prop : ContinuousAt (fun s : ℝ ↦ 1 - Real.pi ^ 2 / 12 * s ^ 2) 0).tendsto.mono_left
      nhdsWithin_le_nhds).trans_eq (by norm_num)
  simpa using htend0.add htend_poly

/-- Right-hand limit `lim_{s → 0⁺} λ_B'(s) = 2 B` for `0 < B`. -/
theorem tendsto_deriv_paleyWienerConcentration_zero_right {B : ℝ} (hB : 0 < B) :
    Tendsto (deriv (paleyWienerConcentration B)) (𝓝[>] 0) (𝓝 (2 * B)) := by
  have hcomp := (tendsto_deriv_paleyWienerConcentration_half_zero_right.comp
    (tendsto_two_mul_nhdsGT hB)).const_mul (2 * B)
  simp only [mul_one] at hcomp
  exact hcomp.congr fun s ↦ by
    rw [Function.comp_apply, deriv_paleyWienerConcentration_eq_two_mul_mul hB]

/-- Quantitative small-window calibration corollary:
there exist `C ≥ 1` and `δ ∈ (0, 1]` with `C * δ² ≤ π² / 24` such that on `(0, δ]`,
`λ_{1/2}'(x) ≤ 1 - (π² / 12) x² + C x⁴` and `λ_{1/2}(x) / x ≤ 1 - (π² / 72) x²`. -/
theorem exists_small_window_bounds_paleyWienerConcentration_half :
    ∃ C ≥ (1 : ℝ), ∃ δ ∈ Set.Ioc (0 : ℝ) 1,
      C * δ ^ 2 ≤ Real.pi ^ 2 / 24 ∧
      ∀ x ∈ Set.Ioc 0 δ,
        deriv (paleyWienerConcentration (1 / 2)) x ≤ 1 - Real.pi ^ 2 / 12 * x ^ 2 + C * x ^ 4 ∧
        paleyWienerConcentration (1 / 2) x / x ≤ 1 - Real.pi ^ 2 / 72 * x ^ 2 := by
  obtain ⟨C₁, hC₁⟩ := Asymptotics.isBigO_iff.mp isBigO_deriv_paleyWienerConcentration_half_sub
  obtain ⟨C₂, hC₂⟩ := Asymptotics.isBigO_iff.mp isBigO_paleyWienerConcentration_half_sub
  obtain ⟨δ₁, hδ₁, hball₁⟩ := (nhdsGT_basis (0 : ℝ)).mem_iff.mp hC₁
  obtain ⟨δ₂, hδ₂, hball₂⟩ := (nhdsGT_basis (0 : ℝ)).mem_iff.mp hC₂
  let C : ℝ := max 1 (max C₁ C₂)
  have hC1 : 1 ≤ C := le_max_left 1 _
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC1
  let δ₀ : ℝ := Real.sqrt (Real.pi ^ 2 / (72 * C))
  let δ : ℝ := min 1 (min (min (δ₁ / 2) (δ₂ / 2)) δ₀)
  have hδ₀_pos : 0 < δ₀ := Real.sqrt_pos.mpr (by positivity)
  have hδ_pos : 0 < δ := lt_min zero_lt_one (lt_min (lt_min (half_pos hδ₁) (half_pos hδ₂)) hδ₀_pos)
  have hδ_lt_δ₁ : δ < δ₁ := ((min_le_right _ _).trans ((min_le_left _ _).trans
    (min_le_left _ _))).trans_lt (half_lt_self hδ₁)
  have hδ_lt_δ₂ : δ < δ₂ := ((min_le_right _ _).trans ((min_le_left _ _).trans
    (min_le_right _ _))).trans_lt (half_lt_self hδ₂)
  have hCδ : C * δ ^ 2 ≤ Real.pi ^ 2 / 72 := by
    calc C * δ ^ 2 ≤ C * δ₀ ^ 2 := by gcongr; exact (min_le_right _ _).trans (min_le_right _ _)
      _ = C * (Real.pi ^ 2 / (72 * C)) := by rw [Real.sq_sqrt (by positivity)]
      _ = Real.pi ^ 2 / 72 := by field_simp [hC_pos.ne']
  refine ⟨C, hC1, δ, ⟨hδ_pos, min_le_left _ _⟩, hCδ.trans (by gcongr; norm_num),
    fun x ⟨hx0, hxδ⟩ ↦ ?_⟩
  have hb₁ := hball₁ ⟨hx0, hxδ.trans_lt hδ_lt_δ₁⟩
  have hb₂ := hball₂ ⟨hx0, hxδ.trans_lt hδ_lt_δ₂⟩
  simp only [mem_ofPred_eq, Real.norm_eq_abs, abs_pow, abs_of_pos hx0] at hb₁ hb₂
  have hb₁' := (le_abs_self _).trans hb₁
  have hb₂' := (le_abs_self _).trans hb₂
  have hC₁_le : C₁ ≤ C := (le_max_left C₁ C₂).trans (le_max_right 1 _)
  have hC₂_le : C₂ ≤ C := (le_max_right C₁ C₂).trans (le_max_right 1 _)
  refine ⟨by linarith [show C₁ * x ^ 4 ≤ C * x ^ 4 by gcongr], ?_⟩
  have hdiv : paleyWienerConcentration (1 / 2) x / x ≤
      1 - Real.pi ^ 2 / 36 * x ^ 2 + C * x ^ 4 := by
    rw [div_le_iff₀ hx0]
    calc paleyWienerConcentration (1 / 2) x ≤ x - Real.pi ^ 2 / 36 * x ^ 3 + C₂ * x ^ 5 := by
          linarith
      _ ≤ x - Real.pi ^ 2 / 36 * x ^ 3 + C * x ^ 5 := by gcongr
      _ = (1 - Real.pi ^ 2 / 36 * x ^ 2 + C * x ^ 4) * x := by ring
  have hCx2 : C * x ^ 2 ≤ Real.pi ^ 2 / 72 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0.le hxδ 2) hC_pos.le).trans hCδ
  linarith [show C * x ^ 4 ≤ Real.pi ^ 2 / 72 * x ^ 2 by
    calc C * x ^ 4 = (C * x ^ 2) * x ^ 2 := by ring
      _ ≤ (Real.pi ^ 2 / 72) * x ^ 2 := mul_le_mul_of_nonneg_right hCx2 (sq_nonneg x)]

end PublicAPI

end MeasureTheory.Lp
