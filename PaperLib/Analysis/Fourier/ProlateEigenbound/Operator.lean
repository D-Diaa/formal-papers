module

public import PaperLib.Analysis.Fourier.ProlateEigenbound.Energy

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Finite-Fourier Integral Operator, Slepian–Pollak Eigenbounds, and Witnesses

Operator-theoretic eigenbounds and concentration theorems for the finite-Fourier integral operator
$(T_\kappa f)(u) = \int_{-1/2}^{1/2} e^{i\kappa u v} f(v)\,dv$ on $L^2([-1/2, 1/2])$:

1. **Plancherel scaling and upper eigenbound**: $\|T_\kappa\|^2 \le 2\pi/\kappa$ for
   $\kappa > 0$.
2. **Non-asymptotic lower eigenbound**:
   $\|T_\kappa\|^2 \ge (2\pi/\kappa)(1 - C\sqrt{\kappa}\,e^{-\kappa/2})$ for $\kappa \ge 4$, via
   dilated `Real.besselIWindow` test functions.
3. **Slepian–Pollak energy concentration**: spectral concentration of `Real.besselIWindow c` on
   $[-c, c]$ and existence of $c$-band-limited $L^2$ functions concentrated on $[-1, 1]$.
4. **Explicit witnesses**: $\|T_0\| = 1$ (sharpness of $\kappa > 0$) and
   $1/64 \le \|T_{64}\|^2 \le 2\pi/64$.

## Main declarations

* `MeasureTheory.finiteFourierKernelOp`, `MeasureTheory.coeFn_finiteFourierKernelOp`,
  `MeasureTheory.norm_finiteFourierKernelOp_le_one`,
  `MeasureTheory.norm_finiteFourierKernelOp_apply_sq_eq`.
* `MeasureTheory.norm_finiteFourierKernelOp_sq_le`,
  `MeasureTheory.exists_norm_finiteFourierKernelOp_sq_ge`,
  `MeasureTheory.exists_besselIWindow_spectral_concentration_ge`,
  `MeasureTheory.exists_isBandLimited_energy_concentration_ge`.
* `MeasureTheory.norm_finiteFourierKernelOp_zero`,
  `MeasureTheory.not_norm_finiteFourierKernelOp_zero_sq_le`,
  `MeasureTheory.norm_finiteFourierKernelOp_sixtyFour_witness`.
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped Nat Topology Real FourierTransform InnerProductSpace

namespace MeasureTheory

/-! ### Section 5: Finite-Fourier integral operator, Slepian–Pollak eigenbound, and witnesses -/

section FiniteFourierOp

private lemma isProbabilityMeasure_prolateInterval :
    IsProbabilityMeasure (volume.restrict (Set.Icc (-1 / 2 : ℝ) (1 / 2))) := by
  refine ⟨?_⟩; rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num

private lemma integrable_besselIWindow_sq (c : ℝ) :
    Integrable (fun t : ℝ ↦ (Real.besselIWindow c t) ^ 2) volume := by
  simpa [Real.norm_eq_abs, sq_abs] using (memLp_two_iff_integrable_sq_norm
    (Real.memLp_two_besselIWindow c).aestronglyMeasurable).mp (Real.memLp_two_besselIWindow c)

private lemma integrable_norm_sq_bochnerFourier {g : ℝ → ℂ} (hg1 : Integrable g volume)
    (hg2 : MemLp g 2 volume) : Integrable (fun w : ℝ ↦ ‖bochnerFourier g w‖ ^ 2) volume :=
  (memLp_two_iff_integrable_sq_norm (hg1.memLp_bochnerFourier_two hg2).aestronglyMeasurable).mp
    (hg1.memLp_bochnerFourier_two hg2)

private lemma ae_integrable_exp_mul_lp (κ : ℝ)
    (f : Lp ℂ 2 (volume.restrict (Set.Icc (-1 / 2 : ℝ) (1 / 2)))) (u : ℝ) :
    Integrable (fun v : ℝ ↦ Complex.exp (Complex.I * ((κ * u * v : ℝ) : ℂ)) * f v)
      (volume.restrict (Set.Icc (-1 / 2 : ℝ) (1 / 2))) := by
  have := isProbabilityMeasure_prolateInterval
  refine ((Lp.memLp f).integrable one_le_two).bdd_mul (c := 1)
    (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun v ↦ ?_)
  rw [show Complex.I * ((κ * u * v : ℝ) : ℂ) = ((κ * u * v : ℝ) : ℂ) * Complex.I by ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma norm_integral_exp_mul_lp_le (κ : ℝ)
    (f : Lp ℂ 2 (volume.restrict (Set.Icc (-1 / 2 : ℝ) (1 / 2)))) (u : ℝ) :
    ‖∫ v : ℝ, Complex.exp (Complex.I * ((κ * u * v : ℝ) : ℂ)) * f v
        ∂(volume.restrict (Set.Icc (-1 / 2 : ℝ) (1 / 2)))‖ ≤ ‖f‖ := by
  have := isProbabilityMeasure_prolateInterval
  let μ := volume.restrict (Set.Icc (-1 / 2 : ℝ) (1 / 2))
  have h1 : ‖∫ v : ℝ, Complex.exp (Complex.I * ((κ * u * v : ℝ) : ℂ)) * f v ∂μ‖ ≤
      ∫ v : ℝ, ‖f v‖ ∂μ :=
    (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (.of_forall fun v ↦ by
      dsimp only; rw [norm_mul,
        show Complex.I * ((κ * u * v : ℝ) : ℂ) = ((κ * u * v : ℝ) : ℂ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]))
  let oneLp : Lp ℝ 2 μ := (memLp_const (1 : ℝ)).toLp (fun _ ↦ 1)
  let normLp : Lp ℝ 2 μ := (Lp.memLp f).norm.toLp (fun v ↦ ‖f v‖)
  have hinner : ∫ v : ℝ, ‖f v‖ ∂μ = ⟪oneLp, normLp⟫_ℝ := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [(memLp_const (1 : ℝ)).coeFn_toLp, (Lp.memLp f).norm.coeFn_toLp] with v h1 h2
    rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_one]
  have hnorm1 : ‖oneLp‖ = 1 := by
    rw [Lp.norm_def, eLpNorm_congr_ae (memLp_const (1 : ℝ)).coeFn_toLp,
      eLpNorm_const (1 : ℝ) two_ne_zero (NeZero.ne _), Measure.restrict_apply_univ,
      Real.volume_Icc]; norm_num
  have hnorm2 : ‖normLp‖ = ‖f‖ := by
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (Lp.memLp f).norm.coeFn_toLp,
      eLpNorm_norm (f := (f : ℝ → ℂ))]; exact Lp.aestronglyMeasurable f
  exact h1.trans (hinner ▸ (real_inner_le_norm oneLp normLp).trans_eq
    (by rw [hnorm1, hnorm2, one_mul]))

private lemma aestronglyMeasurable_finiteFourier_integral (κ : ℝ)
    (f : Lp ℂ 2 (volume.restrict (Set.Icc (-1 / 2 : ℝ) (1 / 2)))) :
    AEStronglyMeasurable (fun u : ℝ ↦ ∫ v : ℝ, Complex.exp (Complex.I * ((κ * u * v : ℝ) : ℂ)) *
        f v ∂(volume.restrict (Set.Icc (-1 / 2 : ℝ) (1 / 2))))
      (volume.restrict (Set.Icc (-1 / 2 : ℝ) (1 / 2))) := by
  have := isProbabilityMeasure_prolateInterval
  have hK : Continuous (Function.uncurry fun u v : ℝ ↦
      Complex.exp (Complex.I * ((κ * u * v : ℝ) : ℂ))) := by unfold Function.uncurry; fun_prop
  exact (hK.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f).comp_snd).integral_prod_right'

private lemma memLp_finiteFourier_integral (κ : ℝ)
    (f : Lp ℂ 2 (volume.restrict (Set.Icc (-1 / 2 : ℝ) (1 / 2)))) :
    MemLp (fun u : ℝ ↦ ∫ v : ℝ, Complex.exp (Complex.I * ((κ * u * v : ℝ) : ℂ)) * f v
        ∂(volume.restrict (Set.Icc (-1 / 2 : ℝ) (1 / 2))))
      2 (volume.restrict (Set.Icc (-1 / 2 : ℝ) (1 / 2))) :=
  have := isProbabilityMeasure_prolateInterval
  (memLp_const ‖f‖).mono (aestronglyMeasurable_finiteFourier_integral κ f)
    (.of_forall fun u ↦ by simpa using norm_integral_exp_mul_lp_le κ f u)

/-- **Finite-Fourier integral operator** `(T_κ f)(u) = ∫_{-1/2}^{1/2} e^{i κ u v} f(v) dv`
acting on `Lp ℂ 2 (volume.restrict (Set.Icc (-1/2) (1/2)))`. -/
def finiteFourierKernelOp (κ : ℝ) :
    Lp ℂ 2 (volume.restrict (Set.Icc (-1 / 2 : ℝ) (1 / 2))) →L[ℂ]
      Lp ℂ 2 (volume.restrict (Set.Icc (-1 / 2 : ℝ) (1 / 2))) :=
  LinearMap.mkContinuous
    { toFun f := (memLp_finiteFourier_integral κ f).toLp
      map_add' f g := by
        rw [← MemLp.toLp_add]; refine MemLp.toLp_congr _ _ (.of_forall fun u ↦ ?_)
        rw [Pi.add_apply, ← integral_add (ae_integrable_exp_mul_lp κ f u)
          (ae_integrable_exp_mul_lp κ g u)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add f g] with v hv; rw [hv, Pi.add_apply, mul_add]
      map_smul' c f := by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ (.of_forall fun u ↦ ?_)
        rw [Pi.smul_apply, smul_eq_mul, ← integral_const_mul]; refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c f] with v hv; rw [hv, Pi.smul_apply, smul_eq_mul]; ring }
    1 fun f ↦ by
      have := isProbabilityMeasure_prolateInterval
      rw [one_mul, Lp.norm_def]; refine ENNReal.toReal_le_of_le_ofReal (norm_nonneg f) ?_
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [eLpNorm_congr_ae (memLp_finiteFourier_integral κ f).coeFn_toLp]
      calc _ ≤ eLpNorm (fun _ : ℝ ↦ ‖f‖) 2 (volume.restrict (Set.Icc (-1 / 2 : ℝ) (1 / 2))) :=
            eLpNorm_mono_ae (aestronglyMeasurable_finiteFourier_integral κ f)
              (.of_forall fun u ↦ by simpa using norm_integral_exp_mul_lp_le κ f u)
        _ = ENNReal.ofReal ‖f‖ := by
            rw [eLpNorm_const ‖f‖ two_ne_zero (NeZero.ne _), Measure.restrict_apply_univ,
              Real.volume_Icc]; norm_num [Real.eNorm_eq_ofReal (norm_nonneg f)]

/-- Almost-everywhere evaluation formula for `MeasureTheory.finiteFourierKernelOp`. -/
theorem coeFn_finiteFourierKernelOp (κ : ℝ)
    (f : Lp ℂ 2 (volume.restrict (Set.Icc (-1 / 2 : ℝ) (1 / 2)))) :
    (⇑(finiteFourierKernelOp κ f) : ℝ → ℂ) =ᵐ[volume.restrict (Set.Icc (-1 / 2 : ℝ) (1 / 2))]
      fun u ↦ ∫ v in Set.Icc (-1 / 2 : ℝ) (1 / 2),
        Complex.exp (Complex.I * ((κ * u * v : ℝ) : ℂ)) * f v :=
  (memLp_finiteFourier_integral κ f).coeFn_toLp

/-- Uniform operator-norm contraction bound `‖finiteFourierKernelOp κ‖ ≤ 1` for all `κ : ℝ`. -/
theorem norm_finiteFourierKernelOp_le_one (κ : ℝ) : ‖finiteFourierKernelOp κ‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

private lemma norm_sq_lp_eq_integral {μ : Measure ℝ} (g : Lp ℂ 2 μ) :
    ‖g‖ ^ 2 = ∫ u : ℝ, ‖g u‖ ^ 2 ∂μ := by
  have hre : ‖g‖ ^ 2 = RCLike.re ⟪g, g⟫_ℂ := (inner_self_eq_norm_sq (𝕜 := ℂ) g).symm
  rw [hre, L2.inner_def, ← integral_re (L2.integrable_inner g g)]
  exact integral_congr_ae (.of_forall fun u ↦ inner_self_eq_norm_sq (𝕜 := ℂ) (g u))

private lemma indicator_lp_integrable_and_memLp
    (f : Lp ℂ 2 (volume.restrict (Set.Icc (-1 / 2 : ℝ) (1 / 2)))) :
    let F : ℝ → ℂ := (Set.Icc (-1 / 2 : ℝ) (1 / 2)).indicator f
    Integrable F volume ∧ MemLp F 2 volume ∧ ∫ v : ℝ, ‖F v‖ ^ 2 = ‖f‖ ^ 2 := by
  intro F; have := isProbabilityMeasure_prolateInterval
  refine ⟨(integrable_indicator_iff measurableSet_Icc).mpr ((Lp.memLp f).integrable one_le_two),
    (memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).mpr (Lp.memLp f), ?_⟩
  rw [norm_sq_lp_eq_integral f, ← integral_indicator measurableSet_Icc]
  exact integral_congr_ae (.of_forall fun v ↦ by
    dsimp only [F]; by_cases hv : v ∈ Icc (-1 / 2 : ℝ) (1 / 2)
    · rw [Set.indicator_of_mem hv, Set.indicator_of_mem hv]
    · rw [Set.indicator_of_notMem hv, Set.indicator_of_notMem hv, norm_zero, zero_pow two_ne_zero])

/-- **Plancherel scaling identity for `finiteFourierKernelOp`**: for `0 < κ`,
`‖finiteFourierKernelOp κ f‖ ^ 2 = (2 * π / κ) * ∫ ξ in [-κ/2, κ/2], ‖(F_B f_ext)(ξ)‖ ^ 2`. -/
theorem norm_finiteFourierKernelOp_apply_sq_eq {κ : ℝ} (hκ : 0 < κ)
    (f : Lp ℂ 2 (volume.restrict (Set.Icc (-1 / 2 : ℝ) (1 / 2)))) :
    ‖finiteFourierKernelOp κ f‖ ^ 2 =
      (2 * Real.pi / κ) *
        ∫ ξ in Set.Icc (-(κ / 2)) (κ / 2),
          ‖bochnerFourier ((Set.Icc (-1 / 2 : ℝ) (1 / 2)).indicator f) ξ‖ ^ 2 := by
  set F : ℝ → ℂ := (Set.Icc (-1 / 2 : ℝ) (1 / 2)).indicator f
  have hpt (u : ℝ) : ∫ v in Set.Icc (-1 / 2 : ℝ) (1 / 2),
        Complex.exp (Complex.I * ((κ * u * v : ℝ) : ℂ)) * f v =
      (Real.sqrt (2 * Real.pi) : ℂ) * bochnerFourier F (-κ * u) := by
    rw [bochnerFourier_def, Module.finrank_self ℝ, Complex.real_smul, ← mul_assoc,
      ← Complex.ofReal_mul]
    have h2pi : Real.sqrt (2 * Real.pi) * (2 * Real.pi) ^ (-(1 : ℕ) / 2 : ℝ) = 1 := by
      rw [show (-(1 : ℕ) / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.sqrt_eq_rpow,
        ← Real.rpow_add (by positivity : (0 : ℝ) < 2 * Real.pi), add_neg_cancel, Real.rpow_zero]
    rw [h2pi, Complex.ofReal_one, one_mul, ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (.of_forall fun v ↦ ?_)
    dsimp only [F]; by_cases hv : v ∈ Icc (-1 / 2 : ℝ) (1 / 2)
    · rw [Set.indicator_of_mem hv, Set.indicator_of_mem hv, RCLike.inner_apply, conj_trivial,
        smul_eq_mul]; congr 2; push_cast; ring
    · rw [Set.indicator_of_notMem hv, Set.indicator_of_notMem hv, smul_zero]
  have hnorm_ae : (fun u : ℝ ↦ ‖(finiteFourierKernelOp κ f) u‖ ^ 2)
      =ᵐ[volume.restrict (Icc (-1 / 2 : ℝ) (1 / 2))]
      fun u ↦ (2 * Real.pi) * ‖bochnerFourier F (-κ * u)‖ ^ 2 := by
    filter_upwards [coeFn_finiteFourierKernelOp κ f] with u hu
    rw [hu, hpt u, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (by positivity)]
  rw [norm_sq_lp_eq_integral (finiteFourierKernelOp κ f), integral_congr_ae hnorm_ae,
    integral_const_mul]
  have himg : (fun u : ℝ ↦ -κ * u) '' Icc (-1 / 2 : ℝ) (1 / 2) = Icc (-(κ / 2)) (κ / 2) := by
    ext ξ; simp only [mem_image, mem_Icc]
    exact ⟨fun ⟨u, ⟨hu1, hu2⟩, hξ⟩ ↦ hξ ▸ ⟨by nlinarith, by nlinarith⟩,
      fun ⟨hξ1, hξ2⟩ ↦ ⟨-κ⁻¹ * ξ, ⟨by nlinarith [mul_inv_cancel₀ hκ.ne'],
        by nlinarith [mul_inv_cancel₀ hκ.ne']⟩, by field_simp [hκ.ne']⟩⟩
  have hderiv : ∀ u ∈ Icc (-1 / 2 : ℝ) (1 / 2),
      HasDerivWithinAt (fun t : ℝ ↦ -κ * t) (-κ) (Icc (-1 / 2 : ℝ) (1 / 2)) u := fun u _ ↦
    (((hasDerivAt_id' u).const_mul (-κ)).congr_deriv (mul_one (-κ))).hasDerivWithinAt
  have hchg := integral_image_eq_integral_abs_deriv_smul measurableSet_Icc hderiv
    (fun _ _ _ _ h ↦ mul_left_cancel₀ (neg_ne_zero.mpr hκ.ne') h)
    (fun ξ : ℝ ↦ ‖bochnerFourier F ξ‖ ^ 2)
  rw [himg] at hchg
  have hchg' : ∫ ξ in Icc (-(κ / 2)) (κ / 2), ‖bochnerFourier F ξ‖ ^ 2 =
      κ * ∫ u in Icc (-1 / 2 : ℝ) (1 / 2), ‖bochnerFourier F (-κ * u)‖ ^ 2 := by
    rw [hchg, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Icc fun u _ ↦ by
      rw [abs_neg, abs_of_pos hκ, smul_eq_mul]
  calc _ = (2 * Real.pi / κ) * (κ * ∫ u in Icc (-1 / 2 : ℝ) (1 / 2),
          ‖bochnerFourier F (-κ * u)‖ ^ 2) := by field_simp [hκ.ne']
    _ = _ := by rw [← hchg']

/-- **Slepian–Pollak upper eigenbound**: for every `0 < κ`,
`‖finiteFourierKernelOp κ‖ ^ 2 ≤ 2 * π / κ`. -/
theorem norm_finiteFourierKernelOp_sq_le {κ : ℝ} (hκ : 0 < κ) :
    ‖finiteFourierKernelOp κ‖ ^ 2 ≤ 2 * Real.pi / κ := by
  have hsqrt : ‖finiteFourierKernelOp κ‖ ≤ Real.sqrt (2 * Real.pi / κ) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun f ↦ ?_
    obtain ⟨hF_int, hF_two, hF_norm⟩ := indicator_lp_integrable_and_memLp f
    have hnorm_sq : ‖finiteFourierKernelOp κ f‖ ^ 2 ≤ (Real.sqrt (2 * Real.pi / κ) * ‖f‖) ^ 2 := by
      rw [norm_finiteFourierKernelOp_apply_sq_eq hκ f, mul_pow, Real.sq_sqrt (by positivity)]
      have hle := setIntegral_le_integral (s := Set.Icc (-(κ / 2)) (κ / 2))
        (integrable_norm_sq_bochnerFourier hF_int hF_two) (.of_forall fun _ ↦ sq_nonneg _)
      calc _ ≤ (2 * Real.pi / κ) * ∫ ξ : ℝ,
              ‖bochnerFourier ((Set.Icc (-1 / 2 : ℝ) (1 / 2)).indicator f) ξ‖ ^ 2 := by gcongr
        _ = (2 * Real.pi / κ) * ‖f‖ ^ 2 := by
            rw [hF_int.integral_norm_sq_bochnerFourier_eq hF_two, hF_norm]
    rw [← Real.sqrt_sq (norm_nonneg _),
      ← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (2 * Real.pi / κ) * ‖f‖)]
    exact Real.sqrt_le_sqrt hnorm_sq
  calc _ ≤ (Real.sqrt (2 * Real.pi / κ)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hsqrt 2
    _ = 2 * Real.pi / κ := Real.sq_sqrt (by positivity)

private lemma integral_split_band {g : ℝ → ℝ} (hg : Integrable g volume) {c : ℝ} (hc : 0 ≤ c) :
    (∫ w in Set.Iio (-c), g w) + (∫ w in Set.Icc (-c) c, g w) + (∫ w in Set.Ioi c, g w) =
      ∫ w : ℝ, g w := by
  have hd1 : Disjoint (Set.Iio (-c)) (Set.Icc (-c) c) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [mem_Iio.mp h1, (mem_Icc.mp h2).1]
  have hd2 : Disjoint (Set.Iio (-c) ∪ Set.Icc (-c) c) (Set.Ioi c) := by
    rw [Iio_union_Icc_eq_Iic (by linarith)]
    exact Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [mem_Iic.mp h1, mem_Ioi.mp h2]
  rw [← setIntegral_union hd1 measurableSet_Icc hg.integrableOn hg.integrableOn,
    ← setIntegral_union hd2 measurableSet_Ioi (hg.integrableOn.union hg.integrableOn)
      hg.integrableOn, Iio_union_Icc_eq_Iic (by linarith), Iic_union_Ioi, setIntegral_univ]

private lemma plancherel_besselIWindow (c : ℝ) :
    Integrable (fun w : ℝ ↦ ‖bochnerFourier (fun t : ℝ ↦ (Real.besselIWindow c t : ℂ)) w‖ ^ 2)
        volume ∧ ∫ w : ℝ, ‖bochnerFourier (fun t : ℝ ↦ (Real.besselIWindow c t : ℂ)) w‖ ^ 2 =
        ∫ t : ℝ, (Real.besselIWindow c t) ^ 2 := by
  let f : ℝ → ℂ := fun t ↦ (Real.besselIWindow c t : ℂ)
  have hf_int : Integrable f volume := (Real.integrable_besselIWindow c).ofReal
  have hf_two : MemLp f 2 volume := (Real.memLp_two_besselIWindow c).ofReal
  refine ⟨integrable_norm_sq_bochnerFourier hf_int hf_two, ?_⟩
  rw [hf_int.integral_norm_sq_bochnerFourier_eq hf_two]
  exact integral_congr_ae (.of_forall fun t ↦ by
    dsimp [f]; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs])

private lemma bochnerFourier_besselIWindow_dilate_two (c ξ : ℝ) :
    bochnerFourier (fun v : ℝ ↦ (Real.besselIWindow c (2 * v) : ℂ)) ξ =
      (1 / 2 : ℂ) * bochnerFourier (fun t : ℝ ↦ (Real.besselIWindow c t : ℂ)) (ξ / 2) := by
  rw [bochnerFourier_def, bochnerFourier_def, Module.finrank_self ℝ]
  have hchg := Measure.integral_comp_mul_left
    (fun t : ℝ ↦ Complex.exp (-(⟪t, ξ / 2⟫_ℝ : ℂ) * Complex.I) • (Real.besselIWindow c t : ℂ)) 2
  rw [abs_of_pos (inv_pos.mpr zero_lt_two)] at hchg
  have hrew : ∫ v : ℝ, Complex.exp (-(⟪v, ξ⟫_ℝ : ℂ) * Complex.I) •
        (Real.besselIWindow c (2 * v) : ℂ) =
      (1 / 2 : ℂ) * ∫ t : ℝ, Complex.exp (-(⟪t, ξ / 2⟫_ℝ : ℂ) * Complex.I) •
        (Real.besselIWindow c t : ℂ) := by
    calc _ = ∫ v : ℝ, Complex.exp (-(⟪2 * v, ξ / 2⟫_ℝ : ℂ) * Complex.I) •
            (Real.besselIWindow c (2 * v) : ℂ) := integral_congr_ae (.of_forall fun v ↦ by
          dsimp only; rw [RCLike.inner_apply, RCLike.inner_apply, conj_trivial, conj_trivial]
          congr 2; push_cast; ring)
      _ = (2⁻¹ : ℝ) • ∫ t : ℝ, Complex.exp (-(⟪t, ξ / 2⟫_ℝ : ℂ) * Complex.I) •
            (Real.besselIWindow c t : ℂ) := hchg
      _ = _ := by rw [Complex.real_smul]; norm_num
  rw [hrew, Complex.real_smul, Complex.real_smul]; ring

private lemma exists_window_spectral_ratio_tail_le :
    ∃ C₀ > 0, ∀ {c : ℝ}, 16 ≤ c → 0 < ∫ t : ℝ, (Real.besselIWindow c t) ^ 2 ∧
      (∫ w in Set.Ioi c, ‖bochnerFourier (fun t : ℝ ↦ (Real.besselIWindow c t : ℂ)) w‖ ^ 2) +
        (∫ w in Set.Iio (-c), ‖bochnerFourier (fun t : ℝ ↦ (Real.besselIWindow c t : ℂ)) w‖ ^ 2) ≤
        C₀ * Real.sqrt c * Real.exp (-2 * c) * ∫ t : ℝ, (Real.besselIWindow c t) ^ 2 := by
  obtain ⟨C₃, hC₃_pos, hC₃⟩ := exists_integral_norm_sq_bochnerFourier_besselIWindow_tail_le
  obtain ⟨C₄, hC₄_pos, hC₄⟩ := Real.exists_integral_besselIWindow_sq_ge
  refine ⟨2 * C₃ / C₄, by positivity, fun {c} hc ↦ ?_⟩
  have hc_pos : 0 < c := by linarith
  obtain ⟨_, _, hIoi_le, hIio_le⟩ := hC₃ (by linarith : 1 ≤ c)
  have hsp := hC₄ hc; refine ⟨lt_of_lt_of_le (by positivity) hsp, ?_⟩
  have hexp : Real.exp (-2 * c) * Real.exp (2 * c) = 1 := by
    rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
  have hpow : Real.sqrt c * c ^ (-(3 / 2 : ℝ)) = c⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hc_pos, ← Real.rpow_neg_one c]; congr 1; norm_num
  have hratio : 2 * C₃ / c = (2 * C₃ / C₄) * Real.sqrt c * Real.exp (-2 * c) *
      (C₄ * c ^ (-(3 / 2 : ℝ)) * Real.exp (2 * c)) := by
    calc 2 * C₃ / c = 2 * C₃ * c⁻¹ * 1 := by rw [div_eq_mul_inv, mul_one]
      _ = 2 * C₃ * (Real.sqrt c * c ^ (-(3 / 2 : ℝ))) *
            (Real.exp (-2 * c) * Real.exp (2 * c)) := by rw [hpow, hexp]
      _ = _ := by field_simp [hC₄_pos.ne']
  calc _ ≤ C₃ / c + C₃ / c := add_le_add hIoi_le hIio_le
    _ = 2 * C₃ / c := by ring
    _ = _ := hratio
    _ ≤ _ := by gcongr

private lemma one_sub_le_zero_of_exp_bound {C x a : ℝ} (hx : 1 ≤ x) (hC : Real.exp a ≤ C)
    (ha : 2 * x ≤ a) : 1 - C * Real.sqrt x * Real.exp (-2 * x) ≤ 0 := by
  have h1 : 1 ≤ Real.sqrt x := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hx
  have h2 : Real.exp (-a) ≤ Real.exp (-2 * x) := Real.exp_le_exp.mpr (by linarith)
  have hC_nn : 0 ≤ C := (Real.exp_pos a).le.trans hC
  have hprod : 1 ≤ C * Real.sqrt x * Real.exp (-2 * x) := by
    calc (1 : ℝ) = Real.exp a * 1 * Real.exp (-a) := by
          rw [mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
      _ ≤ _ := mul_le_mul (mul_le_mul hC h1 zero_le_one hC_nn) h2 (Real.exp_pos _).le
          (mul_nonneg hC_nn (Real.sqrt_nonneg _))
  linarith

/-- **Non-asymptotic Slepian–Pollak lower eigenbound**: there exists a universal constant `C > 0`
such that for all `4 ≤ κ`,
`2 * π / κ * (1 - C * √κ * exp (-κ / 2)) ≤ ‖finiteFourierKernelOp κ‖ ^ 2`. -/
theorem exists_norm_finiteFourierKernelOp_sq_ge :
    ∃ C > 0, ∀ {κ : ℝ}, 4 ≤ κ →
      2 * Real.pi / κ * (1 - C * Real.sqrt κ * Real.exp (-κ / 2)) ≤
        ‖finiteFourierKernelOp κ‖ ^ 2 := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_window_spectral_ratio_tail_le
  set C := max (C₀ / 2) (Real.exp 32 / 2); refine ⟨C, by positivity, fun {κ} hκ ↦ ?_⟩
  have hκ_pos : 0 < κ := by linarith
  rcases lt_or_ge κ 64 with hlt | hge
  · have hsub := one_sub_le_zero_of_exp_bound (x := κ / 4) (C := 2 * C) (a := 32)
      (by linarith) (by have := le_max_right (C₀ / 2) (Real.exp 32 / 2); linarith) (by linarith)
    rw [Real.sqrt_div hκ_pos.le, show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]] at hsub
    rw [show C * Real.sqrt κ * Real.exp (-κ / 2) =
      2 * C * (Real.sqrt κ / 2) * Real.exp (-2 * (κ / 4)) by ring_nf]
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hsub).trans (sq_nonneg _)
  · set c := κ / 4; have hc16 : 16 ≤ c := by dsimp [c]; linarith
    obtain ⟨hsp_pos, htail_le⟩ := hC₀ hc16
    let g : ℝ → ℂ := fun v ↦ (Real.besselIWindow c (2 * v) : ℂ)
    have hg_int : Integrable g volume :=
      ((Real.integrable_besselIWindow c).comp_mul_left' two_ne_zero).ofReal
    have hg_sq : Integrable (fun v : ℝ ↦ ‖g v‖ ^ 2) volume :=
      ((integrable_besselIWindow_sq c).comp_mul_left' two_ne_zero).congr (.of_forall fun v ↦ by
        dsimp [g]; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs])
    have hg_two : MemLp g 2 volume :=
      (memLp_two_iff_integrable_sq_norm hg_int.aestronglyMeasurable).mpr hg_sq
    have hg_supp : ∀ v : ℝ, v ∉ Set.Icc (-1 / 2 : ℝ) (1 / 2) → g v = 0 := fun v hv ↦ by
      have habs : 1 ≤ |2 * v| := by
        rcases abs_cases (2 * v) with ⟨_, h⟩ | ⟨_, h⟩ <;>
          [by_contra!; by_contra!] <;> exact hv ⟨by linarith, by linarith⟩
      dsimp [g]; rw [Real.besselIWindow_eq_zero_of_one_le_abs habs, Complex.ofReal_zero]
    have hg_res := hg_two.restrict (Set.Icc (-1 / 2 : ℝ) (1 / 2))
    let f : Lp ℂ 2 (volume.restrict (Set.Icc (-1 / 2 : ℝ) (1 / 2))) := hg_res.toLp g
    have hf_ae : (Set.Icc (-1 / 2 : ℝ) (1 / 2)).indicator f =ᵐ[volume] g := by
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hg_res.coeFn_toLp] with v hv
      by_cases hmem : v ∈ Icc (-1 / 2 : ℝ) (1 / 2)
      · rw [Set.indicator_of_mem hmem, hv hmem]
      · rw [Set.indicator_of_notMem hmem, hg_supp v hmem]
    have hg_norm : ∫ v : ℝ, ‖g v‖ ^ 2 = (1 / 2 : ℝ) * ∫ t : ℝ, (Real.besselIWindow c t) ^ 2 := by
      have hchg := Measure.integral_comp_mul_left (fun t : ℝ ↦ (Real.besselIWindow c t) ^ 2) 2
      rw [abs_of_pos (inv_pos.mpr zero_lt_two), smul_eq_mul, inv_eq_one_div] at hchg
      rw [← hchg]; exact integral_congr_ae (.of_forall fun v ↦ by
        dsimp [g]; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs])
    have hf_norm_sq : ‖f‖ ^ 2 = (1 / 2 : ℝ) * ∫ t : ℝ, (Real.besselIWindow c t) ^ 2 := by
      rw [← (indicator_lp_integrable_and_memLp f).2.2, ← hg_norm]
      exact integral_congr_ae (hf_ae.mono fun v hv ↦ by dsimp only; rw [hv])
    have hf_pos : 0 < ‖f‖ := by
      have h1 : 0 < ‖f‖ ^ 2 := by rw [hf_norm_sq]; positivity
      rcases (norm_nonneg f).eq_or_lt with h0 | hp
      · rw [← h0, sq, mul_zero] at h1; linarith
      · exact hp
    have hfour_eq : ∀ ξ : ℝ, bochnerFourier ((Set.Icc (-1 / 2 : ℝ) (1 / 2)).indicator f) ξ =
        (1 / 2 : ℂ) * bochnerFourier (fun t : ℝ ↦ (Real.besselIWindow c t : ℂ)) (ξ / 2) :=
      fun ξ ↦ by
      rw [← bochnerFourier_besselIWindow_dilate_two c ξ, bochnerFourier_def, bochnerFourier_def]
      congr 1; exact integral_congr_ae (hf_ae.mono fun v hv ↦ by dsimp only; rw [hv])
    obtain ⟨hF_int, hF_two, hF_norm⟩ := indicator_lp_integrable_and_memLp f
    have hsplit := integral_split_band (integrable_norm_sq_bochnerFourier hF_int hF_two)
      (c := κ / 2) (by positivity)
    rw [hF_int.integral_norm_sq_bochnerFourier_eq hF_two, hF_norm] at hsplit
    have hscale (s t : Set ℝ) (hs : MeasurableSet s) (himg : (fun w : ℝ ↦ 2 * w) '' s = t) :
        ∫ ξ in t, ‖bochnerFourier ((Set.Icc (-1 / 2 : ℝ) (1 / 2)).indicator f) ξ‖ ^ 2 =
          (1 / 2 : ℝ) * ∫ w in s,
            ‖bochnerFourier (fun t : ℝ ↦ (Real.besselIWindow c t : ℂ)) w‖ ^ 2 := by
      rw [← himg, integral_image_eq_integral_abs_deriv_smul hs
        (fun w _ ↦ (((hasDerivAt_id' w).const_mul 2).congr_deriv (mul_one 2)).hasDerivWithinAt)
        (mul_right_injective₀ two_ne_zero).injOn, ← integral_const_mul]
      refine setIntegral_congr_fun hs fun w _ ↦ ?_
      rw [abs_of_pos zero_lt_two, smul_eq_mul, hfour_eq, mul_div_cancel_left₀ _ two_ne_zero,
        norm_mul, Complex.norm_div, norm_one, Complex.norm_ofNat, mul_pow]; ring
    have hIoi_eq := hscale (Ioi c) (Ioi (κ / 2)) measurableSet_Ioi (by
      ext ξ; simp only [mem_image, mem_Ioi]
      exact ⟨fun ⟨w, hw, hξ⟩ ↦ hξ ▸ by dsimp [c] at hw; linarith,
        fun hξ ↦ ⟨ξ / 2, by dsimp [c]; linarith, by ring⟩⟩)
    have hIio_eq := hscale (Iio (-c)) (Iio (-(κ / 2))) measurableSet_Iio (by
      ext ξ; simp only [mem_image, mem_Iio]
      exact ⟨fun ⟨w, hw, hξ⟩ ↦ hξ ▸ by dsimp [c] at hw; linarith,
        fun hξ ↦ ⟨ξ / 2, by dsimp [c]; linarith, by ring⟩⟩)
    have hsqrt_c : Real.sqrt c = Real.sqrt κ / 2 := by
      dsimp [c]; rw [Real.sqrt_div hκ_pos.le,
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
    have htail_f : (∫ ξ in Iio (-(κ / 2)),
          ‖bochnerFourier ((Set.Icc (-1 / 2 : ℝ) (1 / 2)).indicator f) ξ‖ ^ 2) +
        (∫ ξ in Ioi (κ / 2),
          ‖bochnerFourier ((Set.Icc (-1 / 2 : ℝ) (1 / 2)).indicator f) ξ‖ ^ 2) ≤
        (C₀ / 2) * Real.sqrt κ * Real.exp (-κ / 2) * ‖f‖ ^ 2 := by
      rw [hIio_eq, hIoi_eq, ← mul_add, add_comm (∫ w in Iio (-c), _)]
      calc _ ≤ (1 / 2 : ℝ) * (C₀ * Real.sqrt c * Real.exp (-2 * c) *
              ∫ t : ℝ, (Real.besselIWindow c t) ^ 2) := by gcongr
        _ = (C₀ / 2) * Real.sqrt κ * Real.exp (-κ / 2) * ‖f‖ ^ 2 := by
            rw [hf_norm_sq, hsqrt_c, show -2 * c = -κ / 2 by dsimp [c]; ring]; ring
    have hin_ge : (1 - C * Real.sqrt κ * Real.exp (-κ / 2)) * ‖f‖ ^ 2 ≤
        ∫ ξ in Icc (-(κ / 2)) (κ / 2),
          ‖bochnerFourier ((Set.Icc (-1 / 2 : ℝ) (1 / 2)).indicator f) ξ‖ ^ 2 := by
      have : C₀ / 2 ≤ C := le_max_left _ _
      have : (C₀ / 2) * Real.sqrt κ * Real.exp (-κ / 2) * ‖f‖ ^ 2 ≤
          C * Real.sqrt κ * Real.exp (-κ / 2) * ‖f‖ ^ 2 := by gcongr
      linarith
    have hop : ‖finiteFourierKernelOp κ f‖ ^ 2 ≤ ‖finiteFourierKernelOp κ‖ ^ 2 * ‖f‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) ((finiteFourierKernelOp κ).le_opNorm f) 2
    have hres : 2 * Real.pi / κ * (1 - C * Real.sqrt κ * Real.exp (-κ / 2)) * ‖f‖ ^ 2 ≤
        ‖finiteFourierKernelOp κ‖ ^ 2 * ‖f‖ ^ 2 := by
      calc _ = 2 * Real.pi / κ * ((1 - C * Real.sqrt κ * Real.exp (-κ / 2)) * ‖f‖ ^ 2) := by ring
        _ ≤ 2 * Real.pi / κ * ∫ ξ in Icc (-(κ / 2)) (κ / 2),
              ‖bochnerFourier ((Set.Icc (-1 / 2 : ℝ) (1 / 2)).indicator f) ξ‖ ^ 2 := by gcongr
        _ = ‖finiteFourierKernelOp κ f‖ ^ 2 :=
            (norm_finiteFourierKernelOp_apply_sq_eq hκ_pos f).symm
        _ ≤ _ := hop
    exact le_of_mul_le_mul_right hres (pow_pos hf_pos 2)

private lemma besselIWindow_ge_const_on_half {c : ℝ} (hc : 0 < c) :
    ∀ t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
      (c / 2) ^ (-(1 / 4 : ℝ)) / Real.Gamma (3 / 4) ≤ Real.besselIWindow c t := fun t ht ↦ by
  have habs : |t| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h1t_pos : 0 < 1 - t ^ 2 := by nlinarith [abs_le.mp habs]
  have hrpow_ge : 1 ≤ (1 - t ^ 2) ^ (-(1 / 4 : ℝ)) := by
    rw [Real.rpow_neg h1t_pos.le]; exact (one_le_inv₀ (Real.rpow_pos_of_pos h1t_pos _)).mpr
      (Real.rpow_le_one h1t_pos.le (by nlinarith [sq_nonneg t]) (by norm_num))
  have hs := Complex.hasSum_regularizedHGFun_zero_singleton_ofReal_re (3 / 4)
    ((c / 2) ^ 2 * (1 - t ^ 2))
  have h0 : ((c / 2) ^ 2 * (1 - t ^ 2)) ^ 0 /
      (((0 : ℕ)! : ℝ) * Real.Gamma ((3 / 4 : ℝ) + ((0 : ℕ) : ℝ))) = (Real.Gamma (3 / 4 : ℝ))⁻¹ := by
    simp
  have hF_ge : (Real.Gamma (3 / 4 : ℝ))⁻¹ ≤
      (Complex.regularizedHGFun 0 {((3 / 4 : ℝ) : ℂ)} ((c / 2) ^ 2 * (1 - t ^ 2) : ℝ)).re :=
    h0 ▸ le_hasSum hs 0 fun k _ ↦ by
      have := Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k] : (0 : ℝ) < 3 / 4 + k)
      have : 0 ≤ (c / 2) ^ 2 * (1 - t ^ 2) := mul_nonneg (sq_nonneg _) h1t_pos.le; positivity
  have hc2_pos : 0 < (c / 2) ^ (-(1 / 4 : ℝ)) := Real.rpow_pos_of_pos (half_pos hc) _
  have hgam_pos : 0 < Real.Gamma (3 / 4 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  rw [Real.besselIWindow_of_abs_lt_one (lt_of_le_of_lt habs (by norm_num)), div_eq_mul_inv]
  calc _ = (c / 2) ^ (-(1 / 4 : ℝ)) * 1 * (Real.Gamma (3 / 4 : ℝ))⁻¹ := by ring
    _ ≤ _ := by gcongr

private lemma besselIWindow_sq_integral_pos {c : ℝ} (hc : 0 < c) :
    0 < ∫ t : ℝ, (Real.besselIWindow c t) ^ 2 := by
  have hsq_int := integrable_besselIWindow_sq c
  let δ : ℝ := (c / 2) ^ (-(1 / 4 : ℝ)) / Real.Gamma (3 / 4)
  have hδ_pos : 0 < δ :=
    div_pos (Real.rpow_pos_of_pos (half_pos hc) _) (Real.Gamma_pos_of_pos (by norm_num))
  have h1 := setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
    hsq_int.integrableOn measurableSet_Icc fun t ht ↦
      pow_le_pow_left₀ hδ_pos.le (besselIWindow_ge_const_on_half hc t ht) 2
  have h2 := setIntegral_le_integral (s := Set.Icc (-1 / 2 : ℝ) (1 / 2)) hsq_int
    (.of_forall fun _ ↦ sq_nonneg _)
  have h3 : ∫ _ in Set.Icc (-1 / 2 : ℝ) (1 / 2), δ ^ 2 = δ ^ 2 := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by norm_num)]; ring
  linarith [pow_pos hδ_pos 2]

/-- **Slepian–Pollak spectral energy concentration for `Real.besselIWindow` on `[-c, c]`**:
there exists `C > 0` such that for all `1 ≤ c`, `Real.besselIWindow c` has strictly positive
$L^2$ energy and retains at least `1 - C * √c * exp (-2 * c)` of its $L^2$ energy inside
`[-c, c]`. -/
theorem exists_besselIWindow_spectral_concentration_ge :
    ∃ C > 0, ∀ {c : ℝ}, 1 ≤ c →
      0 < (∫ t : ℝ, (Real.besselIWindow c t) ^ 2) ∧
      (1 - C * Real.sqrt c * Real.exp (-2 * c)) * (∫ t : ℝ, (Real.besselIWindow c t) ^ 2) ≤
        ∫ w in Set.Icc (-c) c,
          ‖bochnerFourier (fun t : ℝ ↦ (Real.besselIWindow c t : ℂ)) w‖ ^ 2 := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_window_spectral_ratio_tail_le
  set C := max C₀ (Real.exp 32)
  refine ⟨C, by positivity, fun {c} hc ↦ ⟨besselIWindow_sq_integral_pos (by linarith), ?_⟩⟩
  rcases lt_or_ge c 16 with hlt | hge
  · have hsub_neg :=
      one_sub_le_zero_of_exp_bound (C := C) (a := 32) hc (le_max_right _ _) (by linarith)
    have hnn : 0 ≤ ∫ t : ℝ, (Real.besselIWindow c t) ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
    exact (mul_nonpos_of_nonpos_of_nonneg hsub_neg hnn).trans
      (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)
  · obtain ⟨_, htail⟩ := hC₀ hge; obtain ⟨hhat_int, hplanch⟩ := plancherel_besselIWindow c
    have hsplit := integral_split_band hhat_int (c := c) (by linarith)
    have hC_tail : C₀ * Real.sqrt c * Real.exp (-2 * c) * ∫ t : ℝ, (Real.besselIWindow c t) ^ 2 ≤
        C * Real.sqrt c * Real.exp (-2 * c) * ∫ t : ℝ, (Real.besselIWindow c t) ^ 2 := by
      have : C₀ ≤ C := le_max_left _ _
      have : 0 ≤ ∫ t : ℝ, (Real.besselIWindow c t) ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
      gcongr
    linarith

private lemma norm_sq_symm_toLp {g : ℝ → ℂ} (hg : MemLp g 2 volume) :
    ∫ t : ℝ, ‖((Lp.bochnerPlancherelEquiv ℝ ℂ).symm (hg.toLp g) : ℝ → ℂ) t‖ ^ 2 =
      ∫ w : ℝ, ‖g w‖ ^ 2 := by
  let U := Lp.bochnerPlancherelEquiv ℝ ℂ
  have h1 := norm_sq_lp_eq_integral (U.symm (hg.toLp g))
  have h2 : ‖U.symm (hg.toLp g)‖ ^ 2 = ‖hg.toLp g‖ ^ 2 := by rw [U.symm.norm_map]
  have h3 : ‖hg.toLp g‖ ^ 2 = ∫ w : ℝ, ‖g w‖ ^ 2 := by
    rw [norm_sq_lp_eq_integral]
    exact integral_congr_ae (hg.coeFn_toLp.mono fun w hw ↦ by dsimp only; rw [hw])
  linarith

private lemma integral_sq_bochnerFourier_besselIWindow_Icc_pos {c : ℝ} (hc : 0 < c) :
    0 < ∫ w in Set.Icc (-c) c,
      ‖bochnerFourier (fun t : ℝ ↦ (Real.besselIWindow c t : ℂ)) w‖ ^ 2 := by
  let f : ℝ → ℂ := fun t ↦ (Real.besselIWindow c t : ℂ); let fHat := bochnerFourier f
  have hf_pos : 0 < ∫ t : ℝ, Real.besselIWindow c t := by
    let δ : ℝ := (c / 2) ^ (-(1 / 4 : ℝ)) / Real.Gamma (3 / 4)
    have hδ_pos : 0 < δ :=
      div_pos (Real.rpow_pos_of_pos (half_pos hc) _) (Real.Gamma_pos_of_pos (by norm_num))
    have h1 := setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
      (Real.integrable_besselIWindow c).integrableOn measurableSet_Icc
      (besselIWindow_ge_const_on_half hc)
    have h2 := setIntegral_le_integral (s := Set.Icc (-1 / 2 : ℝ) (1 / 2))
      (Real.integrable_besselIWindow c) (.of_forall (Real.besselIWindow_nonneg hc.le))
    have h3 : ∫ _ in Set.Icc (-1 / 2 : ℝ) (1 / 2), δ = δ := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by norm_num)]; ring
    linarith
  have h0_eq : fHat 0 = (((2 * Real.pi) ^ (-(1 / 2 : ℝ)) *
      ∫ t : ℝ, Real.besselIWindow c t : ℝ) : ℂ) := by
    dsimp only [fHat, f]; rw [bochnerFourier_def, Module.finrank_self ℝ]
    simp only [inner_zero_right, Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero,
      one_smul, integral_complex_ofReal, Complex.real_smul, ← Complex.ofReal_mul]
    congr 2; norm_num
  have h0_pos : 0 < ‖fHat 0‖ ^ 2 := by
    rw [h0_eq, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; positivity
  have hcont : ContinuousAt (fun w : ℝ ↦ ‖fHat w‖ ^ 2) 0 :=
    (((continuous_bochnerFourier_besselIWindow c).norm).pow 2).continuousAt
  obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.mp hcont (‖fHat 0‖ ^ 2 / 2) (by linarith)
  set η := min r c; have hη_pos : 0 < η := lt_min hr_pos hc
  have hsub : Set.Ioo (-η) η ⊆ Set.Icc (-c) c := fun w hw ↦
    ⟨by linarith [hw.1, min_le_right r c], by linarith [hw.2, min_le_right r c]⟩
  have hfin_int := (plancherel_besselIWindow c).1.integrableOn (s := Set.Icc (-c) c)
  have h1 : ∫ _ in Set.Ioo (-η) η, ‖fHat 0‖ ^ 2 / 2 ≤ ∫ w in Set.Ioo (-η) η, ‖fHat w‖ ^ 2 := by
    refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioo_lt_top.ne))
      (hfin_int.mono_set hsub) measurableSet_Ioo fun w hw ↦ ?_
    have hval := hr (x := w) (by
      rw [Real.dist_eq, sub_zero, abs_lt]
      exact ⟨by linarith [hw.1, min_le_left r c], by linarith [hw.2, min_le_left r c]⟩)
    rw [Real.dist_eq] at hval; linarith [(abs_lt.mp hval).1]
  have h2 := setIntegral_mono_set hfin_int
    (ae_restrict_of_forall_mem measurableSet_Icc fun _ _ ↦ sq_nonneg _) (.of_forall hsub)
  have h3 : ∫ _ in Set.Ioo (-η) η, ‖fHat 0‖ ^ 2 / 2 = (2 * η) * (‖fHat 0‖ ^ 2 / 2) := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le (by linarith)]; ring
  linarith [show 0 < (2 * η) * (‖fHat 0‖ ^ 2 / 2) by positivity]

/-- **Slepian–Pollak band-limited energy concentration on `[-1, 1]`**: there exists `C > 0`
such that for every `1 ≤ c`, there exists a nonzero `c`-band-limited function `h : ℝ → ℂ`
(`IsBandLimited c h`) whose $L^2$ energy concentrated in `[-1, 1]` is at least
`1 - C * √c * exp (-2 * c)` of its total $L^2$ energy. -/
theorem exists_isBandLimited_energy_concentration_ge :
    ∃ C > 0, ∀ {c : ℝ}, 1 ≤ c →
      ∃ h : ℝ → ℂ, IsBandLimited c h ∧ Integrable (fun t : ℝ ↦ ‖h t‖ ^ 2) volume ∧
        0 < (∫ t : ℝ, ‖h t‖ ^ 2) ∧
        (1 - C * Real.sqrt c * Real.exp (-2 * c)) * (∫ t : ℝ, ‖h t‖ ^ 2) ≤
          ∫ t in Set.Icc (-1 : ℝ) 1, ‖h t‖ ^ 2 := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_window_spectral_ratio_tail_le
  set C := max (2 * C₀) (Real.exp 32); refine ⟨C, by positivity, fun {c} hc ↦ ?_⟩
  have hc_pos : 0 < c := zero_lt_one.trans_le hc
  let f : ℝ → ℂ := fun t ↦ (Real.besselIWindow c t : ℂ)
  have hf_int : Integrable f volume := (Real.integrable_besselIWindow c).ofReal
  have hf_two : MemLp f 2 volume := (Real.memLp_two_besselIWindow c).ofReal
  let fHat : ℝ → ℂ := bochnerFourier f
  have hfHat_two : MemLp fHat 2 volume := hf_int.memLp_bochnerFourier_two hf_two
  let fHatIn : ℝ → ℂ := (Set.Icc (-c) c).indicator fHat
  let fHatOut : ℝ → ℂ := (Set.Icc (-c) c)ᶜ.indicator fHat
  have hfHatIn_two : MemLp fHatIn 2 volume :=
    hfHat_two.indicator measurableSet_Icc.nullMeasurableSet
  have hfHatOut_two : MemLp fHatOut 2 volume :=
    hfHat_two.indicator measurableSet_Icc.compl.nullMeasurableSet
  let U := Lp.bochnerPlancherelEquiv ℝ ℂ
  let hLp : Lp ℂ 2 volume := U.symm (hfHatIn_two.toLp fHatIn); let h : ℝ → ℂ := (hLp : ℝ → ℂ)
  have hh_bl : IsBandLimited c h := by
    rw [isBandLimited_def]; refine ⟨hfHatIn_two.toLp fHatIn, ?_, Filter.EventuallyEq.refl _ _⟩
    filter_upwards [hfHatIn_two.coeFn_toLp] with w hw hlt
    rw [hw]; exact Set.indicator_of_notMem
      (fun hm ↦ not_le_of_gt (Real.norm_eq_abs w ▸ hlt) (abs_le.mpr hm)) _
  have hh_sq_int : Integrable (fun t : ℝ ↦ ‖h t‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable hLp)).mp (Lp.memLp hLp)
  have hnorm_h : ∫ t : ℝ, ‖h t‖ ^ 2 = ∫ w in Set.Icc (-c) c, ‖fHat w‖ ^ 2 := by
    rw [norm_sq_symm_toLp hfHatIn_two, ← integral_indicator measurableSet_Icc]
    exact integral_congr_ae (.of_forall fun w ↦ by
      dsimp only [fHatIn]; by_cases hw : w ∈ Set.Icc (-c) c
      · rw [Set.indicator_of_mem hw, Set.indicator_of_mem hw]
      · rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem hw,
          norm_zero, zero_pow two_ne_zero])
  have hh_pos : 0 < ∫ t : ℝ, ‖h t‖ ^ 2 :=
    hnorm_h ▸ integral_sq_bochnerFourier_besselIWindow_Icc_pos hc_pos
  refine ⟨h, hh_bl, hh_sq_int, hh_pos, ?_⟩
  rcases lt_or_ge c 16 with hlt | hge
  · have hsub_neg :=
      one_sub_le_zero_of_exp_bound (C := C) (a := 32) hc (le_max_right _ _) (by linarith)
    exact (mul_nonpos_of_nonpos_of_nonneg hsub_neg hh_pos.le).trans
      (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)
  · by_cases hbig : 1 ≤ C * Real.sqrt c * Real.exp (-2 * c)
    · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) hh_pos.le).trans
        (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)
    · push Not at hbig; obtain ⟨_, htail_bd⟩ := hC₀ hge
      have hC_ge : 2 * C₀ ≤ C := le_max_left _ _
      have hC₀_half : C₀ * Real.sqrt c * Real.exp (-2 * c) < 1 / 2 := by
        have h1 : 2 * (C₀ * Real.sqrt c * Real.exp (-2 * c)) ≤
            C * Real.sqrt c * Real.exp (-2 * c) := by
          calc _ = (2 * C₀) * Real.sqrt c * Real.exp (-2 * c) := by ring
            _ ≤ _ := by gcongr
        linarith
      let rLp := U.symm (hfHatOut_two.toLp fHatOut)
      have hdecomp : hf_two.toLp f = hLp + rLp := by
        apply U.injective; rw [map_add]; dsimp only [hLp, rLp]
        rw [U.apply_symm_apply, U.apply_symm_apply]; apply Lp.ext
        filter_upwards [hf_int.coeFn_bochnerPlancherelEquiv_toLp hf_two,
          Lp.coeFn_add (hfHatIn_two.toLp fHatIn) (hfHatOut_two.toLp fHatOut),
          hfHatIn_two.coeFn_toLp, hfHatOut_two.coeFn_toLp] with w hw1 hw2 hw3 hw4
        rw [hw1, hw2, Pi.add_apply, hw3, hw4]
        dsimp only [fHatIn, fHatOut]; by_cases hmem : w ∈ Set.Icc (-c) c
        · rw [Set.indicator_of_mem hmem, Set.indicator_of_notMem (by simp [hmem]), add_zero]
        · rw [Set.indicator_of_notMem hmem, Set.indicator_of_mem hmem, zero_add]
      have hae_outside : ∀ᵐ t : ℝ ∂volume.restrict (Set.Icc (-1 : ℝ) 1)ᶜ,
          ‖h t‖ ^ 2 = ‖(rLp : ℝ → ℂ) t‖ ^ 2 := by
        have hae : (f : ℝ → ℂ) =ᵐ[volume] fun t ↦ h t + (rLp : ℝ → ℂ) t := by
          filter_upwards [hf_two.coeFn_toLp, Lp.coeFn_add hLp rLp] with t ht1 ht2
          rw [← ht1, hdecomp, ht2, Pi.add_apply]
        filter_upwards [ae_restrict_mem measurableSet_Icc.compl, ae_restrict_of_ae hae] with
          t ht1 ht2
        have hf0 : f t = 0 := by
          rw [mem_compl_iff, mem_Icc, ← abs_le] at ht1
          dsimp [f]
          rw [Real.besselIWindow_eq_zero_of_one_le_abs (not_le.mp ht1).le, Complex.ofReal_zero]
        rw [hf0] at ht2; rw [eq_neg_of_add_eq_zero_left ht2.symm, norm_neg]
      obtain ⟨hhat_sq_int, hplanch⟩ := plancherel_besselIWindow c
      have hr_norm : ∫ t : ℝ, ‖(rLp : ℝ → ℂ) t‖ ^ 2 =
          (∫ w in Set.Iio (-c), ‖fHat w‖ ^ 2) + (∫ w in Set.Ioi c, ‖fHat w‖ ^ 2) := by
        have hind_eq : (fun w : ℝ ↦ ‖fHatOut w‖ ^ 2) =
            (Set.Icc (-c) c)ᶜ.indicator (fun w : ℝ ↦ ‖fHat w‖ ^ 2) := by
          ext w; dsimp only [fHatOut]; by_cases hw : w ∈ (Set.Icc (-c) c)ᶜ
          · rw [Set.indicator_of_mem hw, Set.indicator_of_mem hw]
          · rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem hw,
              norm_zero, zero_pow two_ne_zero]
        have hcompl : (Set.Icc (-c) c)ᶜ = Set.Iio (-c) ∪ Set.Ioi c := by
          ext w; simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Iio,
            Set.mem_Ioi, not_and_or, not_le]
        have hdisj : Disjoint (Set.Iio (-c)) (Set.Ioi c) :=
          Set.disjoint_left.mpr fun w h1 h2 ↦ by linarith [mem_Iio.mp h1, mem_Ioi.mp h2]
        rw [norm_sq_symm_toLp hfHatOut_two, hind_eq, integral_indicator measurableSet_Icc.compl,
          hcompl, setIntegral_union hdisj measurableSet_Ioi
            hhat_sq_int.integrableOn hhat_sq_int.integrableOn]
      have htot_split : (∫ t in Set.Icc (-1 : ℝ) 1, ‖h t‖ ^ 2) +
          (∫ t in (Set.Icc (-1 : ℝ) 1)ᶜ, ‖h t‖ ^ 2) = ∫ t : ℝ, ‖h t‖ ^ 2 := by
        rw [← setIntegral_union disjoint_compl_right measurableSet_Icc.compl
          hh_sq_int.integrableOn hh_sq_int.integrableOn, union_compl_self, setIntegral_univ]
      have hout_le_r : ∫ t in (Set.Icc (-1 : ℝ) 1)ᶜ, ‖h t‖ ^ 2 ≤
          ∫ t : ℝ, ‖(rLp : ℝ → ℂ) t‖ ^ 2 := by
        rw [setIntegral_congr_ae measurableSet_Icc.compl
          ((ae_restrict_iff' measurableSet_Icc.compl).mp hae_outside)]
        exact setIntegral_le_integral
          ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable rLp)).mp (Lp.memLp rLp))
          (.of_forall fun _ ↦ sq_nonneg _)
      have h_f_energy := (integral_split_band hhat_sq_int hc_pos.le).trans hplanch
      have h_tail_small :
          (∫ w in Set.Iio (-c), ‖fHat w‖ ^ 2) + (∫ w in Set.Ioi c, ‖fHat w‖ ^ 2) ≤
            (1 / 2 : ℝ) * ∫ t : ℝ, (Real.besselIWindow c t) ^ 2 := by
        have hnn : 0 ≤ ∫ t : ℝ, (Real.besselIWindow c t) ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
        linarith [show C₀ * Real.sqrt c * Real.exp (-2 * c) *
            ∫ t : ℝ, (Real.besselIWindow c t) ^ 2 ≤
            (1 / 2 : ℝ) * ∫ t : ℝ, (Real.besselIWindow c t) ^ 2 by gcongr]
      have hf_le_2h : ∫ t : ℝ, (Real.besselIWindow c t) ^ 2 ≤ 2 * ∫ t : ℝ, ‖h t‖ ^ 2 := by
        linarith [hnorm_h]
      have htail_final : ∫ t in (Set.Icc (-1 : ℝ) 1)ᶜ, ‖h t‖ ^ 2 ≤
          C * Real.sqrt c * Real.exp (-2 * c) * ∫ t : ℝ, ‖h t‖ ^ 2 := by
        calc _ ≤ ∫ t : ℝ, ‖(rLp : ℝ → ℂ) t‖ ^ 2 := hout_le_r
          _ = (∫ w in Set.Iio (-c), ‖fHat w‖ ^ 2) + (∫ w in Set.Ioi c, ‖fHat w‖ ^ 2) := hr_norm
          _ ≤ C₀ * Real.sqrt c * Real.exp (-2 * c) * ∫ t : ℝ, (Real.besselIWindow c t) ^ 2 := by
              linarith
          _ ≤ C₀ * Real.sqrt c * Real.exp (-2 * c) * (2 * ∫ t : ℝ, ‖h t‖ ^ 2) := by gcongr
          _ = (2 * C₀) * Real.sqrt c * Real.exp (-2 * c) * ∫ t : ℝ, ‖h t‖ ^ 2 := by ring
          _ ≤ _ := by gcongr
      linarith

private noncomputable def prolateOneLp :
    Lp ℂ 2 (volume.restrict (Set.Icc (-1 / 2 : ℝ) (1 / 2))) :=
  have := isProbabilityMeasure_prolateInterval; (memLp_const (1 : ℂ)).toLp (fun _ ↦ 1)

private lemma norm_prolateOneLp : ‖prolateOneLp‖ = 1 := by
  have := isProbabilityMeasure_prolateInterval
  rw [prolateOneLp, Lp.norm_def, eLpNorm_congr_ae (memLp_const (1 : ℂ)).coeFn_toLp,
    eLpNorm_const (1 : ℂ) two_ne_zero (NeZero.ne _), Measure.restrict_apply_univ,
    Real.volume_Icc]; norm_num

/-- Witness at `κ = 0`: `‖finiteFourierKernelOp 0‖ = 1`. -/
theorem norm_finiteFourierKernelOp_zero : ‖finiteFourierKernelOp 0‖ = 1 := by
  have := isProbabilityMeasure_prolateInterval
  have hfix : finiteFourierKernelOp 0 prolateOneLp = prolateOneLp := by
    apply Lp.ext
    filter_upwards [coeFn_finiteFourierKernelOp 0 prolateOneLp,
      (memLp_const (1 : ℂ)).coeFn_toLp] with u hu1 hu2
    rw [hu1, show (prolateOneLp : ℝ → ℂ) u = 1 from hu2]
    have hint : ∫ v in Set.Icc (-1 / 2 : ℝ) (1 / 2),
          Complex.exp (Complex.I * ((0 * u * v : ℝ) : ℂ)) * prolateOneLp v =
        ∫ _ in Set.Icc (-1 / 2 : ℝ) (1 / 2), (1 : ℂ) := by
      refine integral_congr_ae ?_
      filter_upwards [(memLp_const (1 : ℂ)).coeFn_toLp] with v hv
      rw [show (prolateOneLp : ℝ → ℂ) v = 1 from hv]; simp
    rw [hint, setIntegral_const, Complex.real_smul,
      Real.volume_real_Icc_of_le (by norm_num)]; norm_num
  have h := (finiteFourierKernelOp 0).le_opNorm prolateOneLp
  rw [hfix, norm_prolateOneLp, mul_one] at h
  exact le_antisymm (norm_finiteFourierKernelOp_le_one 0) h

/-- Sharpness of `0 < κ` in `norm_finiteFourierKernelOp_sq_le`: at `κ = 0`,
`‖finiteFourierKernelOp 0‖ ^ 2 = 1 > 0 = 2 * π / 0`. -/
theorem not_norm_finiteFourierKernelOp_zero_sq_le :
    ¬ ‖finiteFourierKernelOp 0‖ ^ 2 ≤ 2 * Real.pi / 0 := by
  rw [norm_finiteFourierKernelOp_zero, one_pow, div_zero]; norm_num

/-- Positive lower-bound witness at `κ = 64`:
`1 / 64 ≤ ‖finiteFourierKernelOp 64‖ ^ 2`, `0 < ‖finiteFourierKernelOp 64‖`, and
`‖finiteFourierKernelOp 64‖ ^ 2 ≤ 2 * π / 64`. -/
theorem norm_finiteFourierKernelOp_sixtyFour_witness :
    (1 / 64 : ℝ) ≤ ‖finiteFourierKernelOp 64‖ ^ 2 ∧
      0 < ‖finiteFourierKernelOp 64‖ ∧
      ‖finiteFourierKernelOp 64‖ ^ 2 ≤ 2 * Real.pi / 64 := by
  have := isProbabilityMeasure_prolateInterval
  have hre_ge : ∀ u ∈ Set.Icc (-1 / 32 : ℝ) (1 / 32), (1 / 2 : ℝ) ≤
      (∫ v in Set.Icc (-1 / 2 : ℝ) (1 / 2),
        Complex.exp (Complex.I * ((64 * u * v : ℝ) : ℂ)) * prolateOneLp v).re := by
    intro u hu
    have heq : ∫ v in Set.Icc (-1 / 2 : ℝ) (1 / 2),
          Complex.exp (Complex.I * ((64 * u * v : ℝ) : ℂ)) * prolateOneLp v =
        ∫ v in Set.Icc (-1 / 2 : ℝ) (1 / 2),
          Complex.exp (Complex.I * ((64 * u * v : ℝ) : ℂ)) := by
      refine integral_congr_ae ?_; filter_upwards [(memLp_const (1 : ℂ)).coeFn_toLp] with v hv
      rw [show (prolateOneLp : ℝ → ℂ) v = 1 from hv, mul_one]
    have hre_int : (∫ v in Set.Icc (-1 / 2 : ℝ) (1 / 2),
          Complex.exp (Complex.I * ((64 * u * v : ℝ) : ℂ))).re =
        ∫ v in Set.Icc (-1 / 2 : ℝ) (1 / 2), Real.cos (64 * u * v) := by
      rw [← RCLike.re_to_complex, ← integral_re (by fun_prop : Continuous fun v : ℝ ↦
        Complex.exp (Complex.I * ((64 * u * v : ℝ) : ℂ))).integrableOn_Icc]
      refine integral_congr_ae (.of_forall fun v ↦ ?_)
      dsimp only; rw [RCLike.re_to_complex,
        show Complex.I * ((64 * u * v : ℝ) : ℂ) = ((64 * u * v : ℝ) : ℂ) * Complex.I by ring,
        Complex.exp_ofReal_mul_I_re]
    rw [heq, hre_int]
    have hcos_ge : ∀ v ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), (1 / 2 : ℝ) ≤ Real.cos (64 * u * v) :=
      fun v hv ↦ by
        have harg_abs : |64 * u * v| ≤ 1 := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 64)]
          have hu' : |u| ≤ 1 / 32 := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
          have hv' : |v| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hv.1], by linarith [hv.2]⟩
          nlinarith [abs_nonneg u, abs_nonneg v]
        have hsq : (64 * u * v) ^ 2 ≤ 1 := by
          have := sq_abs (64 * u * v); nlinarith [abs_nonneg (64 * u * v)]
        linarith [Real.one_sub_sq_div_two_le_cos (x := 64 * u * v)]
    have hconst : ∫ _ in Set.Icc (-1 / 2 : ℝ) (1 / 2), (1 / 2 : ℝ) = 1 / 2 := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by norm_num)]; norm_num
    have hhalf_int : IntegrableOn (fun _ : ℝ ↦ (1 / 2 : ℝ)) (Set.Icc (-1 / 2 : ℝ) (1 / 2))
        volume := integrableOn_const (hs := measure_Icc_lt_top.ne)
    have hcos_int : IntegrableOn (fun v : ℝ ↦ Real.cos (64 * u * v))
        (Set.Icc (-1 / 2 : ℝ) (1 / 2)) volume :=
      (by fun_prop : Continuous fun v : ℝ ↦ Real.cos (64 * u * v)).integrableOn_Icc
    linarith [setIntegral_mono_on hhalf_int hcos_int measurableSet_Icc hcos_ge]
  have hsub : Set.Icc (-1 / 32 : ℝ) (1 / 32) ⊆ Set.Icc (-1 / 2 : ℝ) (1 / 2) := fun u hu ↦
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hsq_int : Integrable (fun u : ℝ ↦ ‖(finiteFourierKernelOp 64 prolateOneLp) u‖ ^ 2)
      (volume.restrict (Set.Icc (-1 / 2 : ℝ) (1 / 2))) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
  have h1 : (1 / 64 : ℝ) ≤ ‖finiteFourierKernelOp 64 prolateOneLp‖ ^ 2 := by
    have hpt_sq : ∀ᵐ u : ℝ ∂(volume.restrict (Set.Icc (-1 / 32 : ℝ) (1 / 32))),
        (1 / 4 : ℝ) ≤ ‖(finiteFourierKernelOp 64 prolateOneLp) u‖ ^ 2 := by
      filter_upwards [ae_restrict_mem measurableSet_Icc,
        ae_restrict_of_ae_restrict_of_subset hsub
          (coeFn_finiteFourierKernelOp 64 prolateOneLp)] with u hu hfu
      rw [hfu]; linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2)
        ((hre_ge u hu).trans (Complex.re_le_norm _)) 2]
    have hconst : ∫ _ in Set.Icc (-1 / 32 : ℝ) (1 / 32), (1 / 4 : ℝ) = 1 / 64 := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by norm_num)]; norm_num
    have hsq_on : IntegrableOn (fun u : ℝ ↦ ‖(finiteFourierKernelOp 64 prolateOneLp) u‖ ^ 2)
        (Set.Icc (-1 / 32 : ℝ) (1 / 32)) volume := by
      rw [IntegrableOn, ← Measure.restrict_restrict_of_subset hsub]
      exact hsq_int.integrableOn.mono_set hsub
    have hmono1 := integral_mono_ae (integrableOn_const (hs := measure_Icc_lt_top.ne)) hsq_on hpt_sq
    have hmono2 : ∫ u in Set.Icc (-1 / 32 : ℝ) (1 / 32),
          ‖(finiteFourierKernelOp 64 prolateOneLp) u‖ ^ 2 ≤
        ∫ u : ℝ, ‖(finiteFourierKernelOp 64 prolateOneLp) u‖ ^ 2
          ∂(volume.restrict (Set.Icc (-1 / 2 : ℝ) (1 / 2))) := by
      rw [← Measure.restrict_restrict_of_subset hsub]
      exact setIntegral_le_integral hsq_int (.of_forall fun _ ↦ sq_nonneg _)
    rw [norm_sq_lp_eq_integral]; linarith
  have hop : (1 / 64 : ℝ) ≤ ‖finiteFourierKernelOp 64‖ ^ 2 := h1.trans (by
    have h := pow_le_pow_left₀ (norm_nonneg _) ((finiteFourierKernelOp 64).le_opNorm prolateOneLp) 2
    rwa [norm_prolateOneLp, mul_one] at h)
  have hpos : 0 < ‖finiteFourierKernelOp 64‖ := by
    rcases (norm_nonneg (finiteFourierKernelOp 64)).eq_or_lt with h0 | hp
    · rw [← h0, zero_pow two_ne_zero] at hop; norm_num at hop
    · exact hp
  exact ⟨hop, hpos, norm_finiteFourierKernelOp_sq_le (by norm_num)⟩

end FiniteFourierOp

end MeasureTheory

end
