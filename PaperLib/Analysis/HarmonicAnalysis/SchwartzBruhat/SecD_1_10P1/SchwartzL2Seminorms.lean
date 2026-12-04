module

public import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic

/-!
# Fourier–$L^2$ Seminorm Characterization of the Real Schwartz Space

For a complex-valued Schwartz function $\phi \in \mathcal{S}(\mathbb{R}, \mathbb{C})$ and
$m, n \in \mathbb{N}$, define the Fourier–$L^2$ seminorm
$$\nu_{m, n}(\phi) :=
  \|\partial_x^m \mathcal{F}_{\mathbb{R}}(\partial_t^n \phi)\|_{L^2(\mathbb{R}, dx)},$$
where $\mathcal{F}_{\mathbb{R}}$ is Mathlib's Fourier transform (`FourierTransform.fourier`, using
$e^{-2\pi i x y}$) and $\partial$ is the one-dimensional derivative along $1 \in \mathbb{R}$.

By pulling derivatives outside the Fourier transform and applying Plancherel's theorem,
$$\nu_{m, n}(\phi) = (2\pi)^m \|x^m \partial_x^n \phi\|_{L^2(\mathbb{R}, dx)}
  = (2\pi)^m \left(\int_{\mathbb{R}} x^{2m} \|\partial_x^n \phi(x)\|^2\,dx\right)^{1/2}.$$
Each $\nu_{m, n}$ is continuous on $\mathcal{S}(\mathbb{R}, \mathbb{C})$ and hence dominated by a
finite supremum of standard Schwartz sup-seminorms. Conversely, combining the one-dimensional
fundamental theorem of calculus $\|\psi(x)\| \le \int_{\mathbb{R}} \|\psi'(t)\|\,dt$ with the
weighted Cauchy–Schwarz inequality
$$\int_{\mathbb{R}} \|g(t)\|\,dt \le \sqrt{\pi} \bigl(\|g\|_{L^2} + \|t \cdot g(t)\|_{L^2}\bigr)$$
applied to $\psi(x) = x^k \partial_x^n \phi(x)$ bounds every standard sup-seminorm
`SchwartzMap.seminorm ℂ k n` by finitely many $\nu_{m, r}$. Consequently, the family
`fourierL2SeminormFamily` generates the standard locally convex topology of
$\mathcal{S}(\mathbb{R}, \mathbb{C})$ and characterizes von Neumann bounded subsets.

## Main declarations

* `SchwartzMap.iteratedDerivCLM`: iterated one-dimensional derivative on `𝓢(ℝ, ℂ)` as a continuous
  `ℂ`-linear map, with `@[simp]` evaluation `SchwartzMap.iteratedDerivCLM_apply`.
* `SchwartzMap.fourierL2Seminorm`, `SchwartzMap.fourierL2SeminormFamily`: the Fourier–`L²`
  seminorms $\nu_{m, n}$ and their `(ℕ × ℕ)`-indexed seminorm family.
* `SchwartzMap.iteratedDerivCLM_fourier_eq`, `SchwartzMap.fourierL2Seminorm_eq_weighted_L2`,
  `SchwartzMap.fourierL2Seminorm_eq_sqrt_integral`: pulling derivatives through the Fourier
  transform and the resulting weighted Plancherel / integral identities.
* `SchwartzMap.fourierL2Seminorm_le_sup_seminorm`: upper bound of each $\nu_{m, n}$ by finitely
  many standard Schwartz sup-seminorms.
* `SchwartzMap.norm_le_integral_norm_deriv`, `SchwartzMap.integral_norm_le_sqrt_pi_mul_L2`,
  `SchwartzMap.integral_norm_deriv_le_sqrt_pi_mul_L2`: one-dimensional fundamental theorem of
  calculus and weighted Cauchy–Schwarz `L¹`–`L²` estimates on `𝓢(ℝ, ℂ)`.
* `SchwartzMap.schwartzSeminorm_le_fourierL2Seminorm`: reverse bound of every standard Schwartz
  sup-seminorm by finitely many $\nu_{m, r}$.
* `SchwartzMap.withSeminorms_fourierL2SeminormFamily`: the Fourier–`L²` seminorm family generates
  the topology on `𝓢(ℝ, ℂ)`.
* `SchwartzMap.isVonNBounded_iff_fourierL2Seminorm_bddAbove`: a subset of `𝓢(ℝ, ℂ)` is von Neumann
  bounded if and only if every Fourier–`L²` seminorm is bounded above on it.
* `SchwartzMap.fourierL2Seminorm_zero_zero_pos`, `SchwartzMap.fourierL2Seminorm_gaussian_pos`:
  strict positivity on nonzero Schwartz functions and on the standard Gaussian.
-/

public section

noncomputable section

open Filter MeasureTheory
open scoped ENNReal FourierTransform LineDeriv NNReal Real SchwartzMap

namespace SchwartzMap

/-! ### 1. Iterated Derivative Operator on `𝓢(ℝ, ℂ)` -/

/-- The `n`-th iterated one-dimensional derivative on `𝓢(ℝ, ℂ)` as a continuous `ℂ`-linear map,
obtained by iterating the directional derivative along `1 : ℝ`. -/
def iteratedDerivCLM (n : ℕ) : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  (LineDeriv.lineDerivOpCLM ℂ 𝓢(ℝ, ℂ) (1 : ℝ)) ^ n

/-- The `0`-th iterated derivative on `𝓢(ℝ, ℂ)` is the identity map. -/
@[simp]
theorem iteratedDerivCLM_zero :
    iteratedDerivCLM 0 = ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ) :=
  pow_zero _

/-- Stepping the order of `iteratedDerivCLM` differentiates along `1 : ℝ`. -/
theorem iteratedDerivCLM_succ (n : ℕ) (ϕ : 𝓢(ℝ, ℂ)) :
    iteratedDerivCLM (n + 1) ϕ = ∂_{(1 : ℝ)} (iteratedDerivCLM n ϕ) := by
  rw [iteratedDerivCLM, pow_succ', mul_apply_eq_comp]
  rfl

/-- `iteratedDerivCLM n` coincides pointwise with the `n`-fold iterate of `∂_{(1 : ℝ)}`. -/
theorem iteratedDerivCLM_eq_iterate (n : ℕ) (ϕ : 𝓢(ℝ, ℂ)) :
    iteratedDerivCLM n ϕ = (∂_{(1 : ℝ)})^[n] ϕ := by
  induction n with
  | zero => simp
  | succ n ih => rw [iteratedDerivCLM_succ, Function.iterate_succ_apply', ih]

/-- Pointwise evaluation of `iteratedDerivCLM n` is the `n`-th one-dimensional derivative. -/
@[simp]
theorem iteratedDerivCLM_apply (n : ℕ) (ϕ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    iteratedDerivCLM n ϕ x = iteratedDeriv n (ϕ : ℝ → ℂ) x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [iteratedDerivCLM_succ, lineDerivOp_apply_eq_fderiv, fderiv_apply_one_eq_deriv,
      iteratedDeriv_succ]
    congr 1
    ext y
    exact ih y

/-! ### 2. The Fourier–`L²` Seminorm Family -/

/-- The `(m, n)`-th Fourier–`L²` seminorm on `𝓢(ℝ, ℂ)`, sending `ϕ` to
`‖(iteratedDerivCLM m (𝓕 (iteratedDerivCLM n ϕ))).toLp 2 volume‖`. -/
def fourierL2Seminorm (m n : ℕ) : Seminorm ℂ 𝓢(ℝ, ℂ) :=
  (normSeminorm ℂ (Lp ℂ 2 (volume : Measure ℝ))).comp
    ((toLpCLM ℂ ℂ 2 volume).comp
      ((iteratedDerivCLM m).comp
        ((FourierTransform.fourierCLM ℂ 𝓢(ℝ, ℂ)).comp (iteratedDerivCLM n)))).toLinearMap

/-- Evaluation formula for `fourierL2Seminorm`. -/
@[simp]
theorem fourierL2Seminorm_apply (m n : ℕ) (ϕ : 𝓢(ℝ, ℂ)) :
    fourierL2Seminorm m n ϕ = ‖(iteratedDerivCLM m (𝓕 (iteratedDerivCLM n ϕ))).toLp 2 volume‖ := by
  rfl

/-- The `(ℕ × ℕ)`-indexed family of Fourier–`L²` seminorms on `𝓢(ℝ, ℂ)`. -/
def fourierL2SeminormFamily : SeminormFamily ℂ 𝓢(ℝ, ℂ) (ℕ × ℕ) :=
  fun mn ↦ fourierL2Seminorm mn.1 mn.2

/-- Evaluation formula for `fourierL2SeminormFamily`. -/
@[simp]
theorem fourierL2SeminormFamily_apply (mn : ℕ × ℕ) :
    fourierL2SeminormFamily mn = fourierL2Seminorm mn.1 mn.2 := by
  rfl

/-! ### 3. Derivatives of Fourier Transforms and Plancherel Identities -/

private lemma hasTemperateGrowth_pow (m : ℕ) :
    (fun x : ℝ ↦ x ^ m).HasTemperateGrowth := by
  fun_prop

/-- Differentiating the Fourier transform `m` times multiplies the input by `(-2πi x) ^ m` inside
the Fourier transform. -/
theorem iteratedDerivCLM_fourier_eq (m : ℕ) (ψ : 𝓢(ℝ, ℂ)) :
    iteratedDerivCLM m (𝓕 ψ) =
      𝓕 ((-(2 * π * Complex.I)) ^ m • smulLeftCLM ℂ (fun x : ℝ ↦ x ^ m) ψ) := by
  induction m with
  | zero =>
    simp only [iteratedDerivCLM_zero, ContinuousLinearMap.id_apply, pow_zero, one_smul]
    congr 1
    ext x
    simp
  | succ m ih =>
    rw [iteratedDerivCLM_succ, ih, lineDerivOp_fourier_eq]
    congr 1
    ext x
    have hinner : (inner ℝ · (1 : ℝ)).HasTemperateGrowth := by fun_prop
    rw [smul_apply, smulLeftCLM_apply_apply hinner, smul_apply, smul_apply,
      smulLeftCLM_apply_apply (hasTemperateGrowth_pow m),
      smulLeftCLM_apply_apply (hasTemperateGrowth_pow (m + 1))]
    simp only [RCLike.inner_apply, conj_trivial, one_mul, pow_succ',
      RCLike.real_smul_eq_coe_smul (K := ℂ), smul_eq_mul]
    push_cast
    ring

private lemma norm_toLp_two_eq_sqrt_integral (ψ : 𝓢(ℝ, ℂ)) :
    ‖ψ.toLp 2 volume‖ = √(∫ x : ℝ, ‖ψ x‖ ^ 2) := by
  rw [norm_toLp' two_ne_zero ENNReal.ofNat_ne_top, ENNReal.toReal_ofNat, Real.sqrt_eq_rpow]
  simp only [Real.rpow_two, one_div]

/-- Weighted Plancherel identity for `fourierL2Seminorm`: differentiating `𝓕 (∂^n ϕ)` `m` times
and taking the `L²` norm equals `(2π) ^ m` times the `L²` norm of `x ↦ x ^ m • ∂^n ϕ x`. -/
theorem fourierL2Seminorm_eq_weighted_L2 (m n : ℕ) (ϕ : 𝓢(ℝ, ℂ)) :
    fourierL2Seminorm m n ϕ =
      (2 * π) ^ m *
        ‖(smulLeftCLM ℂ (fun x : ℝ ↦ x ^ m) (iteratedDerivCLM n ϕ)).toLp 2 volume‖ := by
  rw [fourierL2Seminorm_apply, iteratedDerivCLM_fourier_eq, norm_fourier_toL2_eq]
  have hsmul :
      ((-(2 * π * Complex.I)) ^ m •
        smulLeftCLM ℂ (fun x : ℝ ↦ x ^ m) (iteratedDerivCLM n ϕ)).toLp 2 volume =
      (-(2 * π * Complex.I)) ^ m •
        (smulLeftCLM ℂ (fun x : ℝ ↦ x ^ m) (iteratedDerivCLM n ϕ)).toLp 2 volume := by
    simpa only [toLpCLM_apply] using
      (toLpCLM ℂ ℂ 2 (volume : Measure ℝ)).map_smul ((-(2 * π * Complex.I)) ^ m)
        (smulLeftCLM ℂ (fun x : ℝ ↦ x ^ m) (iteratedDerivCLM n ϕ))
  rw [hsmul, norm_smul, norm_pow, norm_neg, Complex.norm_mul, Complex.norm_mul,
    Complex.norm_ofNat, Complex.norm_real, Complex.norm_I, Real.norm_of_nonneg Real.pi_pos.le,
    mul_one]

/-- Integral form of the weighted Plancherel identity for `fourierL2Seminorm`. -/
theorem fourierL2Seminorm_eq_sqrt_integral (m n : ℕ) (ϕ : 𝓢(ℝ, ℂ)) :
    fourierL2Seminorm m n ϕ =
      (2 * π) ^ m * √(∫ x : ℝ, x ^ (2 * m) * ‖iteratedDeriv n (ϕ : ℝ → ℂ) x‖ ^ 2) := by
  rw [fourierL2Seminorm_eq_weighted_L2, norm_toLp_two_eq_sqrt_integral]
  congr 2
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [smulLeftCLM_apply_apply (hasTemperateGrowth_pow m), iteratedDerivCLM_apply, norm_smul,
    mul_pow, Real.norm_eq_abs, sq_abs, ← pow_mul, mul_comm m 2]

/-! ### 4. Upper Bound by Standard Schwartz Sup-Seminorms -/

/-- Each Fourier–`L²` seminorm is continuous on `𝓢(ℝ, ℂ)`. -/
theorem continuous_fourierL2Seminorm (m n : ℕ) : Continuous (fourierL2Seminorm m n) := by
  let L : 𝓢(ℝ, ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
    (toLpCLM ℂ ℂ 2 volume).comp
      ((iteratedDerivCLM m).comp
        ((FourierTransform.fourierCLM ℂ 𝓢(ℝ, ℂ)).comp (iteratedDerivCLM n)))
  exact continuous_norm.comp L.continuous

/-- Every Fourier–`L²` seminorm is dominated by a constant multiple of the supremum of finitely
many standard Schwartz sup-seminorms. -/
theorem fourierL2Seminorm_le_sup_seminorm (m n : ℕ) :
    ∃ (s : Finset (ℕ × ℕ)) (C : ℝ≥0),
      fourierL2Seminorm m n ≤ C • s.sup (schwartzSeminormFamily ℂ ℝ ℂ) := by
  obtain ⟨s, C, -, hC⟩ :=
    Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ ℝ ℂ) (fourierL2Seminorm m n)
      (continuous_fourierL2Seminorm m n)
  exact ⟨s, C, hC⟩

/-! ### 5. Reverse Bound via Fundamental Theorem of Calculus and Weighted Cauchy–Schwarz -/

/-- One-dimensional fundamental theorem of calculus estimate for Schwartz functions:
`‖ψ x‖ ≤ ∫ t, ‖deriv ψ t‖` for every `x : ℝ`. -/
theorem norm_le_integral_norm_deriv (ψ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    ‖ψ x‖ ≤ ∫ t : ℝ, ‖deriv (ψ : ℝ → ℂ) t‖ := by
  have hderiv_eq : deriv (ψ : ℝ → ℂ) = ⇑(iteratedDerivCLM 1 ψ) := by
    ext t
    simp [iteratedDeriv_one]
  have hint : Integrable (deriv (ψ : ℝ → ℂ)) volume := by
    rw [hderiv_eq]
    exact (iteratedDerivCLM 1 ψ).integrable
  have hbot : Tendsto (ψ : ℝ → ℂ) atBot (nhds 0) :=
    ψ.tendsto_cocompact.mono_left atBot_le_cocompact
  have hftc : ∫ t in Set.Iic x, deriv (ψ : ℝ → ℂ) t = ψ x := by
    simpa using integral_Iic_of_hasDerivAt_of_tendsto'
      (fun t _ ↦ ψ.hasDerivAt t) hint.integrableOn hbot
  calc ‖ψ x‖
      = ‖∫ t in Set.Iic x, deriv (ψ : ℝ → ℂ) t‖ := by rw [hftc]
    _ ≤ ∫ t in Set.Iic x, ‖deriv (ψ : ℝ → ℂ) t‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t : ℝ, ‖deriv (ψ : ℝ → ℂ) t‖ :=
        setIntegral_le_integral hint.norm (.of_forall fun _ ↦ norm_nonneg _)

/-- Weighted Cauchy–Schwarz `L¹`–`L²` estimate on `𝓢(ℝ, ℂ)`:
`∫ t, ‖g t‖ ≤ √π * (‖g‖_{L²} + ‖t • g‖_{L²})`. -/
theorem integral_norm_le_sqrt_pi_mul_L2 (g : 𝓢(ℝ, ℂ)) :
    ∫ t : ℝ, ‖g t‖ ≤
      √π * (‖g.toLp 2 volume‖ + ‖(smulLeftCLM ℂ (fun t : ℝ ↦ t) g).toLp 2 volume‖) := by
  set w : ℝ → ℝ := fun t ↦ (√(1 + t ^ 2))⁻¹
  set h : ℝ → ℝ := fun t ↦ √(1 + t ^ 2) * ‖g t‖
  have hpos : ∀ t : ℝ, 0 < 1 + t ^ 2 := fun t ↦ by positivity
  have hprod : ∀ t : ℝ, ‖g t‖ = w t * h t := fun t ↦ by
    dsimp only [w, h]
    rw [inv_mul_cancel_left₀ (Real.sqrt_ne_zero'.2 (hpos t))]
  have hw_sq : ∀ t : ℝ, w t ^ (2 : ℝ) = (1 + t ^ 2)⁻¹ := fun t ↦ by
    dsimp only [w]
    rw [Real.rpow_two, inv_pow, Real.sq_sqrt (hpos t).le]
  have hh_sq : ∀ t : ℝ, h t ^ (2 : ℝ) = ‖g t‖ ^ 2 + t ^ 2 * ‖g t‖ ^ 2 := fun t ↦ by
    dsimp only [h]
    rw [Real.rpow_two, mul_pow, Real.sq_sqrt (hpos t).le]
    ring
  have hw_cont : Continuous w :=
    ((continuous_const.add (continuous_pow 2)).sqrt).inv₀ fun t ↦
      Real.sqrt_ne_zero'.2 (hpos t)
  have hw_mem : MemLp w (ENNReal.ofReal 2) volume := by
    rw [show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num,
      memLp_two_iff_integrable_sq hw_cont.aestronglyMeasurable]
    refine integrable_inv_one_add_sq.congr (.of_forall fun t ↦ ?_)
    simpa only [Real.rpow_two] using (hw_sq t).symm
  have hg0 : Integrable (fun t : ℝ ↦ ‖g t‖ ^ 2) volume := by
    simpa using g.integrable_norm_pow_mul_norm_sq (μ := volume) 0
  have hg2 : Integrable (fun t : ℝ ↦ t ^ 2 * ‖g t‖ ^ 2) volume := by
    simpa only [Real.norm_eq_abs, sq_abs] using g.integrable_norm_pow_mul_norm_sq (μ := volume) 2
  have hh_mem : MemLp h (ENNReal.ofReal 2) volume := by
    rw [show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num,
      memLp_two_iff_integrable_sq (by fun_prop : Continuous h).aestronglyMeasurable]
    refine (hg0.add hg2).congr (.of_forall fun t ↦ ?_)
    dsimp only
    rw [Pi.add_apply]
    simpa only [Real.rpow_two] using (hh_sq t).symm
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (.of_forall fun t ↦ inv_nonneg.2 (Real.sqrt_nonneg _))
    (.of_forall fun t ↦ mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    hw_mem hh_mem
  have htg_sq :
      ∫ t : ℝ, ‖(smulLeftCLM ℂ (fun x : ℝ ↦ x) g) t‖ ^ 2 = ∫ t : ℝ, t ^ 2 * ‖g t‖ ^ 2 := by
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only
    have hid : (fun x : ℝ ↦ x).HasTemperateGrowth := by fun_prop
    rw [smulLeftCLM_apply_apply hid, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hw_int : (∫ t : ℝ, w t ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = √π := by
    rw [Real.sqrt_eq_rpow]
    congr 1
    simpa only [hw_sq] using integral_univ_inv_one_add_sq
  have hh_int :
      (∫ t : ℝ, h t ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) =
        √(‖g.toLp 2 volume‖ ^ 2 + ‖(smulLeftCLM ℂ (fun t : ℝ ↦ t) g).toLp 2 volume‖ ^ 2) := by
    rw [Real.sqrt_eq_rpow, norm_toLp_two_eq_sqrt_integral, norm_toLp_two_eq_sqrt_integral,
      Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _),
      Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _), htg_sq, ← integral_add hg0 hg2]
    congr 1
    exact integral_congr_ae (.of_forall hh_sq)
  have hsqrt_le :
      √(‖g.toLp 2 volume‖ ^ 2 + ‖(smulLeftCLM ℂ (fun t : ℝ ↦ t) g).toLp 2 volume‖ ^ 2) ≤
        ‖g.toLp 2 volume‖ + ‖(smulLeftCLM ℂ (fun t : ℝ ↦ t) g).toLp 2 volume‖ := by
    refine (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq (by positivity))
    nlinarith [norm_nonneg (g.toLp 2 volume),
      norm_nonneg ((smulLeftCLM ℂ (fun t : ℝ ↦ t) g).toLp 2 volume)]
  calc ∫ t : ℝ, ‖g t‖
      = ∫ t : ℝ, w t * h t := integral_congr_ae (.of_forall hprod)
    _ ≤ (∫ t : ℝ, w t ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) *
          (∫ t : ℝ, h t ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := hcs
    _ = √π *
          √(‖g.toLp 2 volume‖ ^ 2 + ‖(smulLeftCLM ℂ (fun t : ℝ ↦ t) g).toLp 2 volume‖ ^ 2) := by
        rw [hw_int, hh_int]
    _ ≤ √π * (‖g.toLp 2 volume‖ + ‖(smulLeftCLM ℂ (fun t : ℝ ↦ t) g).toLp 2 volume‖) := by
        gcongr

/-- Specialization of the weighted Cauchy–Schwarz `L¹`–`L²` estimate to the derivative of a
Schwartz function `ψ : 𝓢(ℝ, ℂ)`. -/
theorem integral_norm_deriv_le_sqrt_pi_mul_L2 (ψ : 𝓢(ℝ, ℂ)) :
    ∫ t : ℝ, ‖deriv (ψ : ℝ → ℂ) t‖ ≤
      √π *
        (‖(iteratedDerivCLM 1 ψ).toLp 2 volume‖ +
          ‖(smulLeftCLM ℂ (fun t : ℝ ↦ t) (iteratedDerivCLM 1 ψ)).toLp 2 volume‖) := by
  have h := integral_norm_le_sqrt_pi_mul_L2 (iteratedDerivCLM 1 ψ)
  simpa only [iteratedDerivCLM_apply, iteratedDeriv_one] using h

private lemma norm_weighted_iteratedDeriv_toLp_le_fourierL2Seminorm (m n : ℕ) (ϕ : 𝓢(ℝ, ℂ)) :
    ‖(smulLeftCLM ℂ (fun x : ℝ ↦ x ^ m) (iteratedDerivCLM n ϕ)).toLp 2 volume‖ ≤
      fourierL2Seminorm m n ϕ := by
  rw [fourierL2Seminorm_eq_weighted_L2]
  have hpi : (1 : ℝ) ≤ (2 * π) ^ m := one_le_pow₀ (by linarith [Real.two_le_pi])
  nlinarith [norm_nonneg ((smulLeftCLM ℂ (fun x : ℝ ↦ x ^ m) (iteratedDerivCLM n ϕ)).toLp 2 volume)]

private lemma iteratedDerivCLM_one_smulLeftCLM_pow (k n : ℕ) (ϕ : 𝓢(ℝ, ℂ)) :
    iteratedDerivCLM 1 (smulLeftCLM ℂ (fun t : ℝ ↦ t ^ k) (iteratedDerivCLM n ϕ)) =
      (k : ℝ) • smulLeftCLM ℂ (fun t : ℝ ↦ t ^ (k - 1)) (iteratedDerivCLM n ϕ) +
        smulLeftCLM ℂ (fun t : ℝ ↦ t ^ k) (iteratedDerivCLM (n + 1) ϕ) := by
  ext t
  rw [iteratedDerivCLM_apply, iteratedDeriv_one, add_apply, smul_apply,
    smulLeftCLM_apply_apply (hasTemperateGrowth_pow (k - 1)),
    smulLeftCLM_apply_apply (hasTemperateGrowth_pow k),
    iteratedDerivCLM_apply, iteratedDerivCLM_apply, iteratedDeriv_succ]
  have hfun : (smulLeftCLM ℂ (fun x : ℝ ↦ x ^ k) (iteratedDerivCLM n ϕ) : ℝ → ℂ) =
      (fun x : ℝ ↦ x ^ k) • (iteratedDerivCLM n ϕ : ℝ → ℂ) := by
    ext x
    exact smulLeftCLM_apply_apply (hasTemperateGrowth_pow k) (iteratedDerivCLM n ϕ) x
  have hpow : HasDerivAt (fun x : ℝ ↦ x ^ k) ((k : ℝ) * t ^ (k - 1)) t := by
    cases k with
    | zero => simpa using hasDerivAt_const t (1 : ℝ)
    | succ j => simpa [Nat.add_sub_cancel] using hasDerivAt_pow (j + 1) t
  have hcoe : (iteratedDerivCLM n ϕ : ℝ → ℂ) = iteratedDeriv n (ϕ : ℝ → ℂ) :=
    funext (iteratedDerivCLM_apply n ϕ)
  have hhd := hpow.smul ((iteratedDerivCLM n ϕ).hasDerivAt t)
  rw [hfun, hhd.deriv, add_comm, mul_smul, hcoe]

private lemma smulLeftCLM_id_iteratedDerivCLM_one_smulLeftCLM_pow (k n : ℕ) (ϕ : 𝓢(ℝ, ℂ)) :
    smulLeftCLM ℂ (fun t : ℝ ↦ t)
        (iteratedDerivCLM 1 (smulLeftCLM ℂ (fun t : ℝ ↦ t ^ k) (iteratedDerivCLM n ϕ))) =
      (k : ℝ) • smulLeftCLM ℂ (fun t : ℝ ↦ t ^ k) (iteratedDerivCLM n ϕ) +
        smulLeftCLM ℂ (fun t : ℝ ↦ t ^ (k + 1)) (iteratedDerivCLM (n + 1) ϕ) := by
  rw [iteratedDerivCLM_one_smulLeftCLM_pow]
  ext t
  have hid : (fun x : ℝ ↦ x).HasTemperateGrowth := by fun_prop
  simp only [smulLeftCLM_apply_apply hid, add_apply, smul_apply,
    smulLeftCLM_apply_apply (hasTemperateGrowth_pow (k - 1)),
    smulLeftCLM_apply_apply (hasTemperateGrowth_pow k),
    smulLeftCLM_apply_apply (hasTemperateGrowth_pow (k + 1)), smul_add, smul_smul]
  cases k with
  | zero => simp [pow_one]
  | succ j =>
    rw [Nat.add_sub_cancel]
    congr 1
    · rw [mul_left_comm, ← pow_succ']
    · rw [← pow_succ']

/-- Every standard Schwartz sup-seminorm on `𝓢(ℝ, ℂ)` is dominated by a constant multiple of the
supremum of finitely many Fourier–`L²` seminorms. -/
theorem schwartzSeminorm_le_fourierL2Seminorm (k n : ℕ) :
    ∃ (s : Finset (ℕ × ℕ)) (C : ℝ≥0),
      SchwartzMap.seminorm ℂ k n ≤ C • s.sup fourierL2SeminormFamily := by
  let s : Finset (ℕ × ℕ) := {(k - 1, n), (k, n), (k, n + 1), (k + 1, n + 1)}
  let C : ℝ≥0 := ⟨√π * (2 * (k : ℝ) + 2), by positivity⟩
  refine ⟨s, C, fun ϕ ↦ ?_⟩
  set S : ℝ := s.sup fourierL2SeminormFamily ϕ
  have hS_nonneg : 0 ≤ S := apply_nonneg _ _
  have hle_S : ∀ mn ∈ s, fourierL2Seminorm mn.1 mn.2 ϕ ≤ S := fun mn hmn ↦
    Seminorm.le_def.mp (Finset.le_sup (f := fourierL2SeminormFamily) hmn) ϕ
  have hbound : ∀ mn ∈ s,
      ‖(smulLeftCLM ℂ (fun t : ℝ ↦ t ^ mn.1) (iteratedDerivCLM mn.2 ϕ)).toLp 2 volume‖ ≤ S :=
    fun mn hmn ↦ (norm_weighted_iteratedDeriv_toLp_le_fourierL2Seminorm mn.1 mn.2 ϕ).trans
      (hle_S mn hmn)
  set ψ : 𝓢(ℝ, ℂ) := smulLeftCLM ℂ (fun t : ℝ ↦ t ^ k) (iteratedDerivCLM n ϕ)
  have hcomb : ∀ {f g : 𝓢(ℝ, ℂ)}, ‖f.toLp 2 volume‖ ≤ S → ‖g.toLp 2 volume‖ ≤ S →
      ‖((k : ℝ) • f + g).toLp 2 volume‖ ≤ ((k : ℝ) + 1) * S := by
    intro f g hf hg
    have hlin : ((k : ℝ) • f + g).toLp 2 volume =
        (k : ℝ) • f.toLp 2 volume + g.toLp 2 volume := by
      change (toLpCLM ℝ ℂ 2 volume) ((k : ℝ) • f + g) =
        (k : ℝ) • (toLpCLM ℝ ℂ 2 volume) f + (toLpCLM ℝ ℂ 2 volume) g
      rw [map_add, map_smul]
    rw [hlin]
    calc ‖(k : ℝ) • f.toLp 2 volume + g.toLp 2 volume‖
        ≤ ‖(k : ℝ) • f.toLp 2 volume‖ + ‖g.toLp 2 volume‖ := norm_add_le _ _
      _ = (k : ℝ) * ‖f.toLp 2 volume‖ + ‖g.toLp 2 volume‖ := by
          rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg k)]
      _ ≤ (k : ℝ) * S + S := by gcongr
      _ = ((k : ℝ) + 1) * S := by ring
  have h1 : ‖(iteratedDerivCLM 1 ψ).toLp 2 volume‖ ≤ ((k : ℝ) + 1) * S := by
    rw [iteratedDerivCLM_one_smulLeftCLM_pow]
    exact hcomb (hbound (k - 1, n) (by simp [s])) (hbound (k, n + 1) (by simp [s]))
  have h2 : ‖(smulLeftCLM ℂ (fun t : ℝ ↦ t) (iteratedDerivCLM 1 ψ)).toLp 2 volume‖ ≤
      ((k : ℝ) + 1) * S := by
    rw [smulLeftCLM_id_iteratedDerivCLM_one_smulLeftCLM_pow]
    exact hcomb (hbound (k, n) (by simp [s])) (hbound (k + 1, n + 1) (by simp [s]))
  refine SchwartzMap.seminorm_le_bound' ℂ k n ϕ (by positivity) fun x ↦ ?_
  have hψx : |x| ^ k * ‖iteratedDeriv n (ϕ : ℝ → ℂ) x‖ = ‖ψ x‖ := by
    rw [smulLeftCLM_apply_apply (hasTemperateGrowth_pow k), iteratedDerivCLM_apply, norm_smul,
      Real.norm_eq_abs, abs_pow]
  calc |x| ^ k * ‖iteratedDeriv n (ϕ : ℝ → ℂ) x‖
      = ‖ψ x‖ := hψx
    _ ≤ ∫ t : ℝ, ‖deriv (ψ : ℝ → ℂ) t‖ := norm_le_integral_norm_deriv ψ x
    _ ≤ √π * (‖(iteratedDerivCLM 1 ψ).toLp 2 volume‖ +
          ‖(smulLeftCLM ℂ (fun t : ℝ ↦ t) (iteratedDerivCLM 1 ψ)).toLp 2 volume‖) :=
        integral_norm_deriv_le_sqrt_pi_mul_L2 ψ
    _ ≤ √π * (((k : ℝ) + 1) * S + ((k : ℝ) + 1) * S) := by gcongr
    _ = (C • s.sup fourierL2SeminormFamily) ϕ := by
        change √π * (((k : ℝ) + 1) * S + ((k : ℝ) + 1) * S) = (√π * (2 * (k : ℝ) + 2)) * S
        ring

/-! ### 6. Topology and Von Neumann Boundedness Characterization -/

/-- The family `fourierL2SeminormFamily` of Fourier–`L²` seminorms generates the standard locally
convex topology on `𝓢(ℝ, ℂ)`. -/
theorem withSeminorms_fourierL2SeminormFamily :
    WithSeminorms fourierL2SeminormFamily := by
  refine (schwartz_withSeminorms ℂ ℝ ℂ).congr ?_ ?_
  · intro mn
    obtain ⟨s, C, hC⟩ := fourierL2Seminorm_le_sup_seminorm mn.1 mn.2
    exact ⟨s, C, hC⟩
  · intro kn
    obtain ⟨s, C, hC⟩ := schwartzSeminorm_le_fourierL2Seminorm kn.1 kn.2
    exact ⟨s, C, hC⟩

/-- A subset `B` of `𝓢(ℝ, ℂ)` is von Neumann bounded if and only if every Fourier–`L²` seminorm
`fourierL2Seminorm m n` is bounded above on `B`. -/
theorem isVonNBounded_iff_fourierL2Seminorm_bddAbove (B : Set 𝓢(ℝ, ℂ)) :
    Bornology.IsVonNBounded ℂ B ↔ ∀ m n : ℕ, BddAbove (fourierL2Seminorm m n '' B) := by
  rw [withSeminorms_fourierL2SeminormFamily.isVonNBounded_iff_seminorm_bddAbove, Prod.forall]
  rfl

/-! ### 7. Strict Positivity -/

/-- The `(0, 0)` Fourier–`L²` seminorm is strictly positive on every nonzero Schwartz function. -/
theorem fourierL2Seminorm_zero_zero_pos {ϕ : 𝓢(ℝ, ℂ)} (hϕ : ϕ ≠ 0) :
    0 < fourierL2Seminorm 0 0 ϕ := by
  rw [fourierL2Seminorm_eq_weighted_L2, pow_zero, one_mul, iteratedDerivCLM_zero,
    ContinuousLinearMap.id_apply]
  have h1 : smulLeftCLM ℂ (fun x : ℝ ↦ x ^ 0) ϕ = ϕ := by
    ext x
    simp
  rw [h1, norm_pos_iff]
  intro hzero
  apply hϕ
  exact injective_toLp 2 (volume : Measure ℝ) (hzero.trans (toLpCLM ℂ ℂ 2 volume).map_zero.symm)

/-- The standard Gaussian on `ℝ` has strictly positive `(0, 0)` Fourier–`L²` seminorm. -/
theorem fourierL2Seminorm_gaussian_pos :
    0 < fourierL2Seminorm 0 0 (gaussian (V := ℝ) (b := (1 : ℂ)) (by norm_num)) := by
  refine fourierL2Seminorm_zero_zero_pos fun hzero ↦ ?_
  have h0 := DFunLike.congr_fun hzero 0
  simp at h0

end SchwartzMap
