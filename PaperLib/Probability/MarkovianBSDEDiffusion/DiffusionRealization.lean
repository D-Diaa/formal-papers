module

public import PaperLib.Probability.MarkovianBSDEDiffusion.StoppingBMO

/-!
# Markovian Diffusion Realizations, Aronson Densities, and Stopped BSDE Stability

Infrastructure for uniformly elliptic, spatially Lipschitz multidimensional Markovian diffusions,
two-sided Aronson Gaussian transition densities, $L^1$ and fractional state-increment bounds,
elliptic diffusion generators, stopped BSDE stochastic calculus on Mathlib's
`Matrix.Norms.Frobenius`, shifted standard Brownian motions, and weak forward Kolmogorov adjoint
equations.

## Main declarations

* `PaperLib.ProbabilityTheory.diffusionCovar`,
  `PaperLib.ProbabilityTheory.diffusionCovar_transpose`,
  `PaperLib.ProbabilityTheory.IsRegularDiffusionCoeff`,
  `PaperLib.ProbabilityTheory.IsRegularDiffusionCoeff.mul_frobeniusNormSq_ge`,
  `PaperLib.ProbabilityTheory.IsRegularDiffusionCoeff.mul_frobeniusNormSq_le`,
  `PaperLib.ProbabilityTheory.exists_isRegularDiffusionCoeff_identity`,
  `PaperLib.ProbabilityTheory.not_isRegularDiffusionCoeff_zero_sigma`.
* `PaperLib.ProbabilityTheory.HasAronsonTransitionDensity`,
  `PaperLib.ProbabilityTheory.HasAronsonTransitionDensity.p_pos`,
  `PaperLib.ProbabilityTheory.HasAronsonTransitionDensity.eq_of_ae_eq_comp_of_continuous`,
  `PaperLib.ProbabilityTheory.HasL1IncrementBound`,
  `PaperLib.ProbabilityTheory.HasL1IncrementBound.rpow_increment_le`.
* `PaperLib.ProbabilityTheory.ellipticDiffusionGenerator`,
  `PaperLib.ProbabilityTheory.HasDivergenceFormDriftPairing`.
* `PaperLib.ProbabilityTheory.bsdeProductDrift`,
  `PaperLib.ProbabilityTheory.HasBSDEProductItoFormula`,
  `PaperLib.ProbabilityTheory.HasStoppedBSDEItoFormula`,
  `PaperLib.ProbabilityTheory.HasStoppedBSDEDifferenceIsometry`,
  `PaperLib.ProbabilityTheory.HasStoppedBSDEDifferenceIsometry.z_energy_le`.
* `PaperLib.ProbabilityTheory.IsStandardBrownianOn`,
  `PaperLib.ProbabilityTheory.HasWeakForwardKolmogorovAdjoint`,
  `PaperLib.ProbabilityTheory.HasTransitionDensityAdjoint`.
-/

public section

open Filter MeasureTheory Set ProbabilityTheory
open scoped Matrix Matrix.Norms.Frobenius Topology

namespace PaperLib.ProbabilityTheory

/-! ### Diffusion covariance and regular Markovian diffusion coefficients -/

section RegularDiffusionCoeff
variable {d : ℕ} {T B_b Λ L : ℝ}
  {b : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {σ : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

/-- Instantaneous diffusion covariance $a(t, x) = \sigma(t, x)\,\sigma(t, x)^{\mathsf{T}}$. -/
@[expose] def diffusionCovar (σ : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ := σ t x * (σ t x)ᵀ

/-- Pointwise evaluation of `diffusionCovar` at $(t, x)$. -/
@[simp, grind =] lemma diffusionCovar_apply
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : diffusionCovar σ t x = σ t x * (σ t x)ᵀ := rfl

/-- The instantaneous diffusion covariance is symmetric. -/
theorem diffusionCovar_transpose (σ : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : (diffusionCovar σ t x)ᵀ = diffusionCovar σ t x := by
  simp [diffusionCovar_apply, Matrix.transpose_mul]

/-- Regular Markovian diffusion coefficients $(b, \sigma)$ on $[0, T] \times \mathbb{R}^d$,
requiring joint Borel measurability, uniform boundedness of $b$, uniform ellipticity of $\sigma$,
and uniform spatial Lipschitz regularity. -/
structure IsRegularDiffusionCoeff (T B_b Λ L : ℝ)
    (b : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) : Prop where
  /-- The time horizon $T$ is strictly positive. -/
  horizon_pos : 0 < T
  /-- The uniform drift bound $B_b$ is nonnegative. -/
  bBound_nonneg : 0 ≤ B_b
  /-- The uniform ellipticity constant satisfies $1 \le \Lambda$. -/
  one_le_lambda : 1 ≤ Λ
  /-- The spatial Lipschitz constant $L$ is nonnegative. -/
  lipschitz_nonneg : 0 ≤ L
  /-- Joint Borel measurability of the drift $b$. -/
  measurable_b : Measurable (Function.uncurry b)
  /-- Entrywise joint Borel measurability of the volatility $\sigma$. -/
  measurable_σ : ∀ i j : Fin d,
    Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ σ q.1 q.2 i j)
  /-- Uniform bound $\|b(t, x)\| \le B_b$ on $[0, T] \times \mathbb{R}^d$. -/
  norm_b_le : ∀ {t : ℝ}, t ∈ Icc 0 T → ∀ x, ‖b t x‖ ≤ B_b
  /-- Lower uniform ellipticity bound $\Lambda^{-1}\|v\|^2 \le \|v^{\mathsf{T}}\sigma(t, x)\|^2$. -/
  elliptic_lower : ∀ {t : ℝ}, t ∈ Icc 0 T → ∀ x (v : Fin d → ℝ),
    Λ⁻¹ * dotProduct v v ≤ dotProduct (Matrix.vecMul v (σ t x)) (Matrix.vecMul v (σ t x))
  /-- Upper uniform ellipticity bound $\|v^{\mathsf{T}}\sigma(t, x)\|^2 \le \Lambda\|v\|^2$. -/
  elliptic_upper : ∀ {t : ℝ}, t ∈ Icc 0 T → ∀ x (v : Fin d → ℝ),
    dotProduct (Matrix.vecMul v (σ t x)) (Matrix.vecMul v (σ t x)) ≤ Λ * dotProduct v v
  /-- Spatial $L$-Lipschitz bound for the drift $b(t, \cdot)$ on $[0, T]$. -/
  lipschitz_b : ∀ {t : ℝ}, t ∈ Icc 0 T → ∀ x y, ‖b t x - b t y‖ ≤ L * ‖x - y‖
  /-- Spatial $L$-Lipschitz bound for the volatility $\sigma(t, \cdot)$ on $[0, T]$. -/
  lipschitz_σ : ∀ {t : ℝ}, t ∈ Icc 0 T → ∀ x y, ‖σ t x - σ t y‖ ≤ L * ‖x - y‖

/-- Equivalence characterization of `IsRegularDiffusionCoeff`. -/
@[grind =] lemma isRegularDiffusionCoeff_iff :
    IsRegularDiffusionCoeff T B_b Λ L b σ ↔
      0 < T ∧ 0 ≤ B_b ∧ 1 ≤ Λ ∧ 0 ≤ L ∧ Measurable (Function.uncurry b) ∧
        (∀ i j : Fin d, Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ σ q.1 q.2 i j)) ∧
        (∀ t ∈ Icc 0 T, ∀ x, ‖b t x‖ ≤ B_b) ∧
        (∀ t ∈ Icc 0 T, ∀ x (v : Fin d → ℝ),
          Λ⁻¹ * dotProduct v v ≤ dotProduct (Matrix.vecMul v (σ t x)) (Matrix.vecMul v (σ t x)) ∧
          dotProduct (Matrix.vecMul v (σ t x)) (Matrix.vecMul v (σ t x)) ≤ Λ * dotProduct v v) ∧
        (∀ t ∈ Icc 0 T, ∀ x y, ‖b t x - b t y‖ ≤ L * ‖x - y‖ ∧ ‖σ t x - σ t y‖ ≤ L * ‖x - y‖) :=
  ⟨fun h ↦ ⟨h.horizon_pos, h.bBound_nonneg, h.one_le_lambda, h.lipschitz_nonneg, h.measurable_b,
      h.measurable_σ, fun _ ht ↦ h.norm_b_le ht,
      fun _ ht x v ↦ ⟨h.elliptic_lower ht x v, h.elliptic_upper ht x v⟩,
      fun _ ht x y ↦ ⟨h.lipschitz_b ht x y, h.lipschitz_σ ht x y⟩⟩,
    fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
      fun ht ↦ h.2.2.2.2.2.2.1 _ ht, fun ht x v ↦ (h.2.2.2.2.2.2.2.1 _ ht x v).1,
      fun ht x v ↦ (h.2.2.2.2.2.2.2.1 _ ht x v).2, fun ht x y ↦ (h.2.2.2.2.2.2.2.2 _ ht x y).1,
      fun ht x y ↦ (h.2.2.2.2.2.2.2.2 _ ht x y).2⟩⟩

namespace IsRegularDiffusionCoeff
variable (h : IsRegularDiffusionCoeff T B_b Λ L b σ)
include h

/-- The uniform ellipticity constant $\Lambda$ is strictly positive. -/
lemma lambda_pos : 0 < Λ := zero_lt_one.trans_le h.one_le_lambda

/-- Lower Frobenius ellipticity $\Lambda^{-1} \|A\|_{\mathrm{F}}^2 \le \|A\sigma\|_{\mathrm{F}}^2$.
-/
theorem mul_frobeniusNormSq_ge {N : ℕ} {t : ℝ} (ht : t ∈ Icc 0 T) (x : EuclideanSpace ℝ (Fin d))
    (A : Matrix (Fin N) (Fin d) ℝ) : Λ⁻¹ * ‖A‖ ^ 2 ≤ ‖A * σ t x‖ ^ 2 := by
  rw [frobeniusNorm_sq_eq_sum, frobeniusNorm_sq_eq_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simpa [dotProduct, Matrix.mul_apply, Matrix.vecMul, sq] using h.elliptic_lower ht x (A i)

/-- Upper Frobenius ellipticity $\|A\sigma\|_{\mathrm{F}}^2 \le \Lambda \|A\|_{\mathrm{F}}^2$. -/
theorem mul_frobeniusNormSq_le {N : ℕ} {t : ℝ} (ht : t ∈ Icc 0 T) (x : EuclideanSpace ℝ (Fin d))
    (A : Matrix (Fin N) (Fin d) ℝ) : ‖A * σ t x‖ ^ 2 ≤ Λ * ‖A‖ ^ 2 := by
  rw [frobeniusNorm_sq_eq_sum, frobeniusNorm_sq_eq_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simpa [dotProduct, Matrix.mul_apply, Matrix.vecMul, sq] using h.elliptic_upper ht x (A i)
end IsRegularDiffusionCoeff

/-- Positive witness: $(b, \sigma) = (0, I_d)$ is regular on $[0, T] \times \mathbb{R}^d$. -/
theorem exists_isRegularDiffusionCoeff_identity (hd : 0 < d) (hT : 0 < T) :
    ∃ (b : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (σ : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ),
      σ 0 0 ≠ 0 ∧ IsRegularDiffusionCoeff T 0 1 0 b σ := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  exact ⟨fun _ _ ↦ 0, fun _ _ ↦ 1, one_ne_zero,
    ⟨hT, le_rfl, le_rfl, le_rfl, measurable_const, fun _ _ ↦ measurable_const,
      fun _ _ ↦ by simp, fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp,
      fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩⟩

/-- Negative witness: $\sigma \equiv 0$ violates uniform ellipticity for every $d \ge 1$. -/
theorem not_isRegularDiffusionCoeff_zero_sigma (hd : 0 < d)
    (b : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    ¬ IsRegularDiffusionCoeff T B_b Λ L b (fun _ _ ↦ 0) := by
  intro h
  have hlow := h.elliptic_lower ⟨le_rfl, h.horizon_pos.le⟩ 0 (Pi.single ⟨0, hd⟩ (1 : ℝ))
  simp [dotProduct_single] at hlow; linarith [h.lambda_pos]
end RegularDiffusionCoeff

/-! ### Aronson transition densities and $L^1$ / fractional increment bounds -/

section AronsonAndIncrements
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {T c₁ c₂ α₁ α₂ C_inc : ℝ}
  {P : ℝ → EuclideanSpace ℝ (Fin d) → Measure Ω}
  {X : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Ω → EuclideanSpace ℝ (Fin d)}
  {p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Two-sided Aronson Gaussian transition density on $[0, T]$ with probability laws
$(P^{t, x})$, clamping $X^{t, x}_u = x$ ($u \le t$), law density, and Chapman–Kolmogorov,
consistently restricted to $t \in [0, T]$ / $t \in [0, T)$. -/
structure HasAronsonTransitionDensity (T c₁ c₂ α₁ α₂ : ℝ)
    (P : ℝ → EuclideanSpace ℝ (Fin d) → Measure Ω)
    (X : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Ω → EuclideanSpace ℝ (Fin d))
    (p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop where
  /-- The time horizon $T$ is strictly positive. -/
  horizon_pos : 0 < T
  /-- The lower Aronson prefactor $c_1$ is strictly positive. -/
  c₁_pos : 0 < c₁
  /-- The upper Aronson prefactor $c_2$ is strictly positive. -/
  c₂_pos : 0 < c₂
  /-- The lower Aronson Gaussian exponent $\alpha_1$ is strictly positive. -/
  α₁_pos : 0 < α₁
  /-- The upper Aronson Gaussian exponent $\alpha_2$ is strictly positive. -/
  α₂_pos : 0 < α₂
  /-- Each transition law $P^{t, x}$ ($t \in [0, T]$) is a probability measure. -/
  isProbabilityMeasure : ∀ {t : ℝ}, t ∈ Icc 0 T → ∀ x, IsProbabilityMeasure (P t x)
  /-- Clamping condition $X^{t, x}_u(\omega) = x$ for $u \le t$ and $t \in [0, T]$. -/
  init_eq : ∀ {t : ℝ}, t ∈ Icc 0 T → ∀ x, ∀ {u : ℝ}, u ≤ t → ∀ ω, X t x u ω = x
  /-- Lower two-sided Aronson Gaussian bound for $p(t, x; s, y)$ on $0 \le t < s \le T$. -/
  aronson_lower : ∀ {t s : ℝ}, t ∈ Ico 0 T → s ∈ Ioc t T → ∀ x y,
    c₁ * (s - t) ^ (-(d : ℝ) / 2) * Real.exp (-α₁ * ‖y - x‖ ^ 2 / (s - t)) ≤ p t x s y
  /-- Upper two-sided Aronson Gaussian bound for $p(t, x; s, y)$ on $0 \le t < s \le T$. -/
  aronson_upper : ∀ {t s : ℝ}, t ∈ Ico 0 T → s ∈ Ioc t T → ∀ x y,
    p t x s y ≤ c₂ * (s - t) ^ (-(d : ℝ) / 2) * Real.exp (-α₂ * ‖y - x‖ ^ 2 / (s - t))
  /-- Law density representation of $X^{t, x}_s$ under $P^{t, x}$ for $0 \le t < s \le T$. -/
  law_density : ∀ {t s : ℝ}, t ∈ Ico 0 T → s ∈ Ioc t T → ∀ x,
    ∀ {A : Set (EuclideanSpace ℝ (Fin d))}, MeasurableSet A →
    P t x {ω | X t x s ω ∈ A} = ∫⁻ y in A, ENNReal.ofReal (p t x s y)
  /-- Chapman–Kolmogorov semigroup identity for $p$ on $0 \le t < u < s \le T$. -/
  chapman_kolmogorov : ∀ {t u s : ℝ}, 0 ≤ t → t < u → u < s → s ≤ T → ∀ x y,
    p t x s y = ∫ ξ, p t x u ξ * p u ξ s y

/-- Equivalence characterization of `HasAronsonTransitionDensity`. -/
@[grind =] lemma hasAronsonTransitionDensity_iff :
    HasAronsonTransitionDensity T c₁ c₂ α₁ α₂ P X p ↔
      0 < T ∧ 0 < c₁ ∧ 0 < c₂ ∧ 0 < α₁ ∧ 0 < α₂ ∧
        (∀ t ∈ Icc 0 T, ∀ x, IsProbabilityMeasure (P t x)) ∧
        (∀ t ∈ Icc 0 T, ∀ x, ∀ u ≤ t, ∀ ω, X t x u ω = x) ∧
        (∀ t ∈ Ico 0 T, ∀ s ∈ Ioc t T, ∀ x y,
          c₁ * (s - t) ^ (-(d : ℝ) / 2) * Real.exp (-α₁ * ‖y - x‖ ^ 2 / (s - t)) ≤ p t x s y ∧
          p t x s y ≤ c₂ * (s - t) ^ (-(d : ℝ) / 2) * Real.exp (-α₂ * ‖y - x‖ ^ 2 / (s - t))) ∧
        (∀ t ∈ Ico 0 T, ∀ s ∈ Ioc t T, ∀ x, ∀ A : Set (EuclideanSpace ℝ (Fin d)),
          MeasurableSet A →
          P t x {ω | X t x s ω ∈ A} = ∫⁻ y in A, ENNReal.ofReal (p t x s y)) ∧
        (∀ t u s, 0 ≤ t → t < u → u < s → s ≤ T → ∀ x y, p t x s y = ∫ ξ, p t x u ξ * p u ξ s y) :=
  ⟨fun h ↦ ⟨h.horizon_pos, h.c₁_pos, h.c₂_pos, h.α₁_pos, h.α₂_pos,
      fun _ ht ↦ h.isProbabilityMeasure ht, fun _ ht x _ hu ↦ h.init_eq ht x hu,
      fun _ ht _ hs x y ↦ ⟨h.aronson_lower ht hs x y, h.aronson_upper ht hs x y⟩,
      fun _ ht _ hs x _ hA ↦ h.law_density ht hs x hA,
      fun _ _ _ h0 htu hus hsT ↦ h.chapman_kolmogorov h0 htu hus hsT⟩,
    fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, fun ht ↦ h.2.2.2.2.2.1 _ ht,
      fun {t} ht x {u} hu ↦ h.2.2.2.2.2.2.1 t ht x u hu,
      fun ht hs x y ↦ (h.2.2.2.2.2.2.2.1 _ ht _ hs x y).1,
      fun ht hs x y ↦ (h.2.2.2.2.2.2.2.1 _ ht _ hs x y).2,
      fun {t s} ht hs x {A} hA ↦ h.2.2.2.2.2.2.2.2.1 t ht s hs x A hA,
      fun h0 htu hus hsT ↦ h.2.2.2.2.2.2.2.2.2 _ _ _ h0 htu hus hsT⟩⟩

namespace HasAronsonTransitionDensity
variable (h : HasAronsonTransitionDensity T c₁ c₂ α₁ α₂ P X p)
include h

/-- Strict positivity $p(t, x; s, y) > 0$ for all $0 \le t < s \le T$. -/
theorem p_pos {t s : ℝ} (ht : t ∈ Ico 0 T) (hs : s ∈ Ioc t T)
    (x y : EuclideanSpace ℝ (Fin d)) : 0 < p t x s y :=
  (mul_pos (mul_pos h.c₁_pos (Real.rpow_pos_of_pos (sub_pos.mpr hs.1) _))
    (Real.exp_pos _)).trans_le (h.aronson_lower ht hs x y)

/-- Continuous functions into a Hausdorff space agreeing $P^{t, x}$-a.s. along $X^{t, x}_s$
($0 \le t < s \le T$) coincide everywhere on $\mathbb{R}^d$. -/
theorem eq_of_ae_eq_comp_of_continuous {E : Type*} [TopologicalSpace E] [T2Space E]
    {t s : ℝ} (ht : t ∈ Ico 0 T) (hs : s ∈ Ioc t T) (x : EuclideanSpace ℝ (Fin d))
    {f g : EuclideanSpace ℝ (Fin d) → E} (hf : Continuous f) (hg : Continuous g)
    (hae : ∀ᵐ ω ∂(P t x), f (X t x s ω) = g (X t x s ω)) : f = g := by
  let U : Set (EuclideanSpace ℝ (Fin d)) := {y | f y ≠ g y}
  have hU_open : IsOpen U := isOpen_ne_fun hf hg
  have hzero_P : P t x {ω | X t x s ω ∈ U} = 0 := ae_iff.mp hae
  let low : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦
    c₁ * (s - t) ^ (-(d : ℝ) / 2) * Real.exp (-α₁ * ‖y - x‖ ^ 2 / (s - t))
  have hlow_zero : (∫⁻ y in U, ENNReal.ofReal (low y)) = 0 :=
    le_antisymm ((lintegral_mono fun y ↦ ENNReal.ofReal_le_ofReal (h.aronson_lower ht hs x y)).trans
      (by rw [← h.law_density ht hs x hU_open.measurableSet, hzero_P])) bot_le
  have hvol_zero : volume U = 0 := by
    have hfalse : ∀ᵐ (_ : EuclideanSpace ℝ (Fin d)) ∂(volume.restrict U), False :=
      ((lintegral_eq_zero_iff (ENNReal.continuous_ofReal.measurable.comp
        (by fun_prop : Continuous low).measurable)).mp hlow_zero).mono fun y h1 ↦
        (ENNReal.ofReal_pos.mpr (mul_pos (mul_pos h.c₁_pos
          (Real.rpow_pos_of_pos (sub_pos.mpr hs.1) _)) (Real.exp_pos _))).ne' h1
    rw [ae_iff] at hfalse; simpa [Measure.restrict_apply MeasurableSet.univ] using hfalse
  ext y; by_contra hne
  exact Set.notMem_empty y ((hU_open.measure_eq_zero_iff volume).mp hvol_zero ▸ hne)
end HasAronsonTransitionDensity

/-- Expected $L^1$ state-increment bound $\mathbb{E}^{t, x}[\|X^{t, x}_{t'} - x\|_2] \le
C_{\mathrm{inc}} \sqrt{t' - t}$ on $[0, T]$. -/
structure HasL1IncrementBound (T C_inc : ℝ) (P : ℝ → EuclideanSpace ℝ (Fin d) → Measure Ω)
    (X : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Ω → EuclideanSpace ℝ (Fin d)) : Prop where
  /-- The increment constant $C_{\mathrm{inc}}$ is strictly positive. -/
  const_pos : 0 < C_inc
  /-- Integrability of $\|X^{t, x}_{t'} - x\|$ under $P^{t, x}$ for $0 \le t \le t' \le T$. -/
  integrable_norm_sub : ∀ {t t' : ℝ}, t ∈ Icc 0 T → t' ∈ Icc t T → ∀ x,
    Integrable (fun ω ↦ ‖X t x t' ω - x‖) (P t x)
  /-- Expected $L^1$ increment bound
  $\mathbb{E}^{t, x}[\|X^{t, x}_{t'} - x\|] \le C_{\mathrm{inc}}\sqrt{t' - t}$. -/
  l1_increment_le : ∀ {t t' : ℝ}, t ∈ Icc 0 T → t' ∈ Icc t T → ∀ x,
    (∫ ω, ‖X t x t' ω - x‖ ∂(P t x)) ≤ C_inc * Real.sqrt (t' - t)

/-- Equivalence characterization of `HasL1IncrementBound`. -/
@[grind =] lemma hasL1IncrementBound_iff :
    HasL1IncrementBound T C_inc P X ↔ 0 < C_inc ∧ ∀ t ∈ Icc 0 T, ∀ t' ∈ Icc t T, ∀ x,
      Integrable (fun ω ↦ ‖X t x t' ω - x‖) (P t x) ∧
      (∫ ω, ‖X t x t' ω - x‖ ∂(P t x)) ≤ C_inc * Real.sqrt (t' - t) :=
  ⟨fun h ↦ ⟨h.const_pos, fun _ ht _ ht' x ↦
      ⟨h.integrable_norm_sub ht ht' x, h.l1_increment_le ht ht' x⟩⟩,
    fun h ↦ ⟨h.1, fun ht ht' x ↦ (h.2 _ ht _ ht' x).1, fun ht ht' x ↦ (h.2 _ ht _ ht' x).2⟩⟩

namespace HasL1IncrementBound

/-- Fractional moment bound $\mathbb{E}^{t, x}[\|X^{t, x}_{t'} - x\|_2^\alpha] \le
C_{\mathrm{inc}}^\alpha (t' - t)^{\alpha / 2}$ for $\alpha \in (0, 1]$. -/
theorem rpow_increment_le (h : HasL1IncrementBound T C_inc P X)
    {t t' α : ℝ} (ht : t ∈ Icc 0 T) (ht' : t' ∈ Icc t T) (hα : α ∈ Ioc 0 1)
    (x : EuclideanSpace ℝ (Fin d)) [IsProbabilityMeasure (P t x)] :
    (∫ ω, ‖X t x t' ω - x‖ ^ α ∂(P t x)) ≤ C_inc ^ α * (t' - t) ^ (α / 2) := by
  have hint := h.integrable_norm_sub ht ht' x; have hl1 := h.l1_increment_le ht ht' x
  rcases eq_or_lt_of_le hα.2 with rfl | hα_lt
  · simpa [Real.sqrt_eq_rpow] using hl1
  · rcases eq_or_lt_of_le ht'.1 with rfl | hlt
    · have hzero := le_antisymm (by simpa using hl1)
        (integral_nonneg fun (_ : Ω) ↦ norm_nonneg (X t x t _ - x))
      rw [integral_congr_ae (((integral_eq_zero_iff_of_nonneg (fun _ ↦ norm_nonneg _) hint).mp
        hzero).mono fun ω hω ↦ by simp [hω, Real.zero_rpow hα.1.ne'] :
          (fun ω ↦ ‖X t x t ω - x‖ ^ α) =ᵐ[P t x] (fun _ ↦ (0 : ℝ))), integral_zero]
      simp [Real.zero_rpow (half_pos hα.1).ne']
    · set c : ℝ := C_inc * Real.sqrt (t' - t)
      have hc : 0 < c := mul_pos h.const_pos (Real.sqrt_pos.mpr (sub_pos.mpr hlt))
      have hc_rpow : c ^ α = C_inc ^ α * (t' - t) ^ (α / 2) := by
        rw [Real.mul_rpow h.const_pos.le (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
          ← Real.rpow_mul (sub_nonneg.mpr ht'.1)]; ring_nf
      have hpt : ∀ ω, ‖X t x t' ω - x‖ ^ α ≤
          (α * c ^ α / c) * ‖X t x t' ω - x‖ + (1 - α) * c ^ α := fun ω ↦ by
        have hy := Real.geom_mean_le_arith_mean2_weighted hα.1.le (sub_nonneg.mpr hα.2)
          (div_nonneg (norm_nonneg (X t x t' ω - x)) hc.le) zero_le_one (by ring)
        rw [Real.one_rpow, mul_one, mul_one] at hy
        have hmul := mul_le_mul_of_nonneg_left hy (Real.rpow_nonneg hc.le α)
        rw [Real.div_rpow (norm_nonneg _) hc.le,
          mul_div_cancel₀ _ (Real.rpow_pos_of_pos hc α).ne'] at hmul
        exact hmul.trans_eq (by ring)
      have hg_int := (hint.const_mul (α * c ^ α / c)).add (integrable_const ((1 - α) * c ^ α))
      have hf_int : Integrable (fun ω ↦ ‖X t x t' ω - x‖ ^ α) (P t x) := Integrable.mono' hg_int
        ((Real.continuous_rpow_const hα.1.le).comp_aestronglyMeasurable hint.aestronglyMeasurable)
        (.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]; exact hpt ω)
      calc (∫ ω, ‖X t x t' ω - x‖ ^ α ∂(P t x))
          ≤ ∫ ω, ((α * c ^ α / c) * ‖X t x t' ω - x‖ + (1 - α) * c ^ α) ∂(P t x) :=
            integral_mono hf_int hg_int hpt
        _ = (α * c ^ α / c) * (∫ ω, ‖X t x t' ω - x‖ ∂(P t x)) + (1 - α) * c ^ α := by
            rw [integral_add (hint.const_mul _) (integrable_const _), integral_const_mul,
              MeasureTheory.integral_const, probReal_univ, one_smul]
        _ ≤ (α * c ^ α / c) * c + (1 - α) * c ^ α := by
            gcongr; exact div_nonneg (mul_nonneg hα.1.le (Real.rpow_nonneg hc.le α)) hc.le
        _ = C_inc ^ α * (t' - t) ^ (α / 2) := by rw [← hc_rpow]; field_simp [hc.ne']; ring
end HasL1IncrementBound
end AronsonAndIncrements

/-! ### Elliptic diffusion generator and divergence-form drift pairing -/

section GeneratorAndDriftPairing
variable {d : ℕ} (T : ℝ)
  (b : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (a : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
  (bTilde : ℝ → EuclideanSpace ℝ (Fin d) → (Fin d → ℝ))
  (ψ : EuclideanSpace ℝ (Fin d) → ℝ)

/-- Elliptic diffusion generator $(\mathcal{L}\psi)(t, x) = \sum_k b_k \partial_k \psi +
\frac{1}{2} \sum_{j, k} a_{jk} \partial_j \partial_k \psi$. -/
@[expose] noncomputable def ellipticDiffusionGenerator
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∑ k : Fin d, b t x k * fderiv ℝ ψ x (EuclideanSpace.single k 1)) +
    (1 / 2 : ℝ) * ∑ j : Fin d, ∑ k : Fin d, a t x j k *
      fderiv ℝ (fun y ↦ fderiv ℝ ψ y (EuclideanSpace.single k 1)) x (EuclideanSpace.single j 1)

/-- Pointwise evaluation of `ellipticDiffusionGenerator` at $(t, x)$. -/
@[simp, grind =] lemma ellipticDiffusionGenerator_apply
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ellipticDiffusionGenerator b a ψ t x =
      (∑ k : Fin d, b t x k * fderiv ℝ ψ x (EuclideanSpace.single k 1)) +
        (1 / 2 : ℝ) * ∑ j : Fin d, ∑ k : Fin d, a t x j k *
          fderiv ℝ (fun y ↦ fderiv ℝ ψ y (EuclideanSpace.single k 1)) x
            (EuclideanSpace.single j 1) :=
  rfl

/-- Divergence-form pairing linking $\tilde{b}$ to $(b, a)$ on $[0, T] \times \mathbb{R}^d$. -/
@[expose] def HasDivergenceFormDriftPairing : Prop :=
  ∀ t ∈ Icc 0 T, ∀ ψ χ : EuclideanSpace ℝ (Fin d) → ℝ,
    ContDiff ℝ 2 ψ → HasCompactSupport ψ → ContDiff ℝ 2 χ → HasCompactSupport χ →
    (∫ x, ellipticDiffusionGenerator b a ψ t x * χ x) =
      ∫ x, (-(1 / 2 : ℝ) * (∑ j : Fin d, ∑ k : Fin d, a t x j k *
            fderiv ℝ ψ x (EuclideanSpace.single k 1) * fderiv ℝ χ x (EuclideanSpace.single j 1)) +
          ∑ k : Fin d, bTilde t x k * fderiv ℝ ψ x (EuclideanSpace.single k 1) * χ x)

/-- Equivalence characterization of `HasDivergenceFormDriftPairing`. -/
@[grind =] lemma hasDivergenceFormDriftPairing_iff :
    HasDivergenceFormDriftPairing T b a bTilde ↔
      ∀ t ∈ Icc 0 T, ∀ ψ χ : EuclideanSpace ℝ (Fin d) → ℝ,
        ContDiff ℝ 2 ψ → HasCompactSupport ψ → ContDiff ℝ 2 χ → HasCompactSupport χ →
        (∫ x, ellipticDiffusionGenerator b a ψ t x * χ x) =
          ∫ x, (-(1 / 2 : ℝ) * (∑ j : Fin d, ∑ k : Fin d, a t x j k *
                fderiv ℝ ψ x (EuclideanSpace.single k 1) *
                fderiv ℝ χ x (EuclideanSpace.single j 1)) +
              ∑ k : Fin d, bTilde t x k * fderiv ℝ ψ x (EuclideanSpace.single k 1) * χ x) :=
  Iff.rfl
end GeneratorAndDriftPairing

/-! ### BSDE product Itô, stopped Itô, and stopped difference energy isometry -/

section BSDEItoAndIsometry
section BSDEProductDrift
variable {d N : ℕ} (a : Matrix (Fin d) (Fin d) ℝ) (φ dtL_φ : ℝ) (grad_φ : Fin d → ℝ)
  (h_val : ℝ) (grad_h : EuclideanSpace ℝ (Fin N)) (hess_h : Matrix (Fin N) (Fin N) ℝ)
  (f : EuclideanSpace ℝ (Fin N)) (w : Matrix (Fin N) (Fin d) ℝ)

/-- Pointwise Itô product drift for $\varphi(u, X_u)\,h(v(u, X_u))$ in the $-f\,\mathrm{d}t$
sign convention. -/
@[expose] noncomputable def bsdeProductDrift : ℝ :=
  dtL_φ * h_val + φ * ((1 / 2 : ℝ) * (hess_hᵀ * (w * a * wᵀ)).trace - inner ℝ grad_h f) +
    dotProduct grad_φ (a.mulVec (Matrix.vecMul (fun i ↦ grad_h i) w))

/-- Pointwise evaluation of `bsdeProductDrift`. -/
@[simp, grind =] lemma bsdeProductDrift_apply :
    bsdeProductDrift a φ dtL_φ grad_φ h_val grad_h hess_h f w =
      dtL_φ * h_val + φ * ((1 / 2 : ℝ) * (hess_hᵀ * (w * a * wᵀ)).trace - inner ℝ grad_h f) +
        dotProduct grad_φ (a.mulVec (Matrix.vecMul (fun i ↦ grad_h i) w)) := rfl
end BSDEProductDrift

section BSDEFormulas
variable {d N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
  (P : Measure Ω) (X : ℝ → Ω → EuclideanSpace ℝ (Fin d))
  (a : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (t₁ t₂ t T : ℝ) (τ : Ω → ℝ)
  (φ dtL_φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
  (grad_φ : ℝ → EuclideanSpace ℝ (Fin d) → (Fin d → ℝ))
  (Y : ℝ → Ω → EuclideanSpace ℝ (Fin N)) (W : ℝ → Ω → Matrix (Fin N) (Fin d) ℝ)
  (aProc : ℝ → Ω → Matrix (Fin d) (Fin d) ℝ) (F : ℝ → Ω → EuclideanSpace ℝ (Fin N))
  (h_val : EuclideanSpace ℝ (Fin N) → ℝ)
  (grad_h : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
  (hess_h : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ)
  (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N) →
    Matrix (Fin N) (Fin d) ℝ → EuclideanSpace ℝ (Fin N))
  (v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N))
  (w : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin N) (Fin d) ℝ)
  (y₀ : EuclideanSpace ℝ (Fin N)) (σProc : ℝ → Ω → Matrix (Fin d) (Fin d) ℝ)
  (Y₁ Y₂ : ℝ → Ω → EuclideanSpace ℝ (Fin N)) (W₁ W₂ : ℝ → Ω → Matrix (Fin N) (Fin d) ℝ)
  (F₁ F₂ : ℝ → Ω → EuclideanSpace ℝ (Fin N))

/-- Expected $C^{1, 2} \times C^2$ BSDE product Itô formula on $[t_1, t_2]$ under $P$. -/
@[expose] def HasBSDEProductItoFormula : Prop :=
  let drift := fun u ω ↦ bsdeProductDrift (a u (X u ω)) (φ u (X u ω)) (dtL_φ u (X u ω))
    (grad_φ u (X u ω)) (h_val (v u (X u ω))) (grad_h (v u (X u ω))) (hess_h (v u (X u ω)))
    (f u (X u ω) (v u (X u ω)) (w u (X u ω))) (w u (X u ω))
  let prod := fun u ω ↦ φ u (X u ω) * h_val (v u (X u ω))
  Integrable (fun ω ↦ prod t₂ ω - prod t₁ ω) P ∧ Integrable (fun ω ↦ ∫ u in t₁..t₂, drift u ω) P ∧
    (∫ ω, (prod t₂ ω - prod t₁ ω) ∂P) = ∫ ω, (∫ u in t₁..t₂, drift u ω) ∂P

/-- Equivalence characterization of `HasBSDEProductItoFormula`. -/
@[grind =] lemma hasBSDEProductItoFormula_iff :
    HasBSDEProductItoFormula P X a t₁ t₂ φ dtL_φ grad_φ h_val grad_h hess_h f v w ↔
      let drift := fun u ω ↦ bsdeProductDrift (a u (X u ω)) (φ u (X u ω)) (dtL_φ u (X u ω))
        (grad_φ u (X u ω)) (h_val (v u (X u ω))) (grad_h (v u (X u ω))) (hess_h (v u (X u ω)))
        (f u (X u ω) (v u (X u ω)) (w u (X u ω))) (w u (X u ω))
      let prod := fun u ω ↦ φ u (X u ω) * h_val (v u (X u ω))
      Integrable (fun ω ↦ prod t₂ ω - prod t₁ ω) P ∧
        Integrable (fun ω ↦ ∫ u in t₁..t₂, drift u ω) P ∧
        (∫ ω, (prod t₂ ω - prod t₁ ω) ∂P) = ∫ ω, (∫ u in t₁..t₂, drift u ω) ∂P := Iff.rfl

/-- Stopped $C^2$ BSDE Itô expectation formula up to a $[t, T]$-valued stopping time $\tau$. -/
@[expose] def HasStoppedBSDEItoFormula : Prop :=
  let drift := fun s ω ↦ (1 / 2 : ℝ) * ((hess_h (Y s ω))ᵀ * (W s ω * aProc s ω * (W s ω)ᵀ)).trace -
    inner ℝ (grad_h (Y s ω)) (F s ω)
  t ≤ T ∧ (∀ ω, τ ω ∈ Icc t T) ∧ Integrable (fun ω ↦ h_val (Y (τ ω) ω)) P ∧
    (∀ ω, IntervalIntegrable (fun s ↦ drift s ω) volume t (τ ω)) ∧
    Integrable (fun ω ↦ ∫ s in t..(τ ω), drift s ω) P ∧
    (∫ ω, h_val (Y (τ ω) ω) ∂P) - h_val y₀ = ∫ ω, (∫ s in t..(τ ω), drift s ω) ∂P

/-- Equivalence characterization of `HasStoppedBSDEItoFormula`. -/
@[grind =] lemma hasStoppedBSDEItoFormula_iff :
    HasStoppedBSDEItoFormula P t T τ Y W aProc F h_val grad_h hess_h y₀ ↔
      let drift := fun s ω ↦
        (1 / 2 : ℝ) * ((hess_h (Y s ω))ᵀ * (W s ω * aProc s ω * (W s ω)ᵀ)).trace -
          inner ℝ (grad_h (Y s ω)) (F s ω)
      t ≤ T ∧ (∀ ω, τ ω ∈ Icc t T) ∧ Integrable (fun ω ↦ h_val (Y (τ ω) ω)) P ∧
        (∀ ω, IntervalIntegrable (fun s ↦ drift s ω) volume t (τ ω)) ∧
        Integrable (fun ω ↦ ∫ s in t..(τ ω), drift s ω) P ∧
        (∫ ω, h_val (Y (τ ω) ω) ∂P) - h_val y₀ = ∫ ω, (∫ s in t..(τ ω), drift s ω) ∂P := Iff.rfl

/-- Stopped BSDE difference energy isometry with a.s. pathwise and Bochner integrability guards. -/
@[expose] def HasStoppedBSDEDifferenceIsometry : Prop :=
  let dY := fun u ω ↦ Y₁ u ω - Y₂ u ω; let dW := fun u ω ↦ (W₁ u ω - W₂ u ω) * σProc u ω
  let cr := fun u ω ↦ inner ℝ (dY u ω) (F₁ u ω - F₂ u ω)
  t ≤ T ∧ (∀ ω, τ ω ∈ Icc t T) ∧ Integrable (fun ω ↦ ‖dY t ω‖ ^ 2) P ∧
    Integrable (fun ω ↦ ‖dY (τ ω) ω‖ ^ 2) P ∧
    (∀ᵐ ω ∂P, IntervalIntegrable (fun u ↦ ‖dW u ω‖ ^ 2) volume t (τ ω)) ∧
    Integrable (fun ω ↦ ∫ u in t..(τ ω), ‖dW u ω‖ ^ 2) P ∧
    (∀ᵐ ω ∂P, IntervalIntegrable (fun u ↦ cr u ω) volume t (τ ω)) ∧
    Integrable (fun ω ↦ ∫ u in t..(τ ω), cr u ω) P ∧
    (∫ ω, ‖dY t ω‖ ^ 2 ∂P) + (∫ ω, (∫ u in t..(τ ω), ‖dW u ω‖ ^ 2) ∂P) =
      (∫ ω, ‖dY (τ ω) ω‖ ^ 2 ∂P) + 2 * ∫ ω, (∫ u in t..(τ ω), cr u ω) ∂P

/-- Equivalence characterization of `HasStoppedBSDEDifferenceIsometry`. -/
@[grind =] lemma hasStoppedBSDEDifferenceIsometry_iff :
    HasStoppedBSDEDifferenceIsometry P t T τ σProc Y₁ Y₂ W₁ W₂ F₁ F₂ ↔
      let dY := fun u ω ↦ Y₁ u ω - Y₂ u ω; let dW := fun u ω ↦ (W₁ u ω - W₂ u ω) * σProc u ω
      let cr := fun u ω ↦ inner ℝ (dY u ω) (F₁ u ω - F₂ u ω)
      t ≤ T ∧ (∀ ω, τ ω ∈ Icc t T) ∧ Integrable (fun ω ↦ ‖dY t ω‖ ^ 2) P ∧
        Integrable (fun ω ↦ ‖dY (τ ω) ω‖ ^ 2) P ∧
        (∀ᵐ ω ∂P, IntervalIntegrable (fun u ↦ ‖dW u ω‖ ^ 2) volume t (τ ω)) ∧
        Integrable (fun ω ↦ ∫ u in t..(τ ω), ‖dW u ω‖ ^ 2) P ∧
        (∀ᵐ ω ∂P, IntervalIntegrable (fun u ↦ cr u ω) volume t (τ ω)) ∧
        Integrable (fun ω ↦ ∫ u in t..(τ ω), cr u ω) P ∧
        (∫ ω, ‖dY t ω‖ ^ 2 ∂P) + (∫ ω, (∫ u in t..(τ ω), ‖dW u ω‖ ^ 2) ∂P) =
          (∫ ω, ‖dY (τ ω) ω‖ ^ 2 ∂P) + 2 * ∫ ω, (∫ u in t..(τ ω), cr u ω) ∂P := Iff.rfl
end BSDEFormulas

/-- Stopped elliptic $L^2$ stability bound for BSDE martingale integrands. -/
theorem HasStoppedBSDEDifferenceIsometry.z_energy_le {d N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {t T Λ M_term M_sup : ℝ} {τ : Ω → ℝ}
    {σProc : ℝ → Ω → Matrix (Fin d) (Fin d) ℝ}
    {Y₁ Y₂ F₁ F₂ : ℝ → Ω → EuclideanSpace ℝ (Fin N)} {W₁ W₂ : ℝ → Ω → Matrix (Fin N) (Fin d) ℝ}
    (h : HasStoppedBSDEDifferenceIsometry P t T τ σProc Y₁ Y₂ W₁ W₂ F₁ F₂)
    (hΛ : 0 < Λ) (hM_sup : 0 ≤ M_sup)
    (hell : ∀ ω, ∀ u ∈ Ioc t (τ ω), ∀ A : Matrix (Fin N) (Fin d) ℝ,
      Λ⁻¹ * ‖A‖ ^ 2 ≤ ‖A * σProc u ω‖ ^ 2)
    (hZ_int : ∀ ω, IntervalIntegrable (fun u ↦ ‖W₁ u ω - W₂ u ω‖ ^ 2) volume t (τ ω))
    (hZ_P_int : Integrable (fun ω ↦ ∫ u in t..(τ ω), ‖W₁ u ω - W₂ u ω‖ ^ 2) P)
    (hF_int : ∀ ω, IntervalIntegrable (fun u ↦ ‖F₁ u ω‖ + ‖F₂ u ω‖) volume t (τ ω))
    (hF_P_int : Integrable (fun ω ↦ ∫ u in t..(τ ω), (‖F₁ u ω‖ + ‖F₂ u ω‖)) P)
    (hterm_bdd : ∀ ω, ‖Y₁ (τ ω) ω - Y₂ (τ ω) ω‖ ≤ M_term)
    (hsup_bdd : ∀ ω, ∀ u ∈ Ioc t (τ ω), ‖Y₁ u ω - Y₂ u ω‖ ≤ M_sup) :
    (∫ ω, (∫ u in t..(τ ω), ‖W₁ u ω - W₂ u ω‖ ^ 2) ∂P) ≤
      Λ * (M_term ^ 2 + 2 * M_sup * ∫ ω, (∫ u in t..(τ ω), (‖F₁ u ω‖ + ‖F₂ u ω‖)) ∂P) := by
  obtain ⟨_, hτ_mem, _, hYτ_int, hZσ_int, hZσ_P_int, hCr_int, hCr_P_int, hisom⟩ := h
  have hY0_nn : 0 ≤ ∫ ω, ‖Y₁ t ω - Y₂ t ω‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hmono : ∀ {f g : ℝ → Ω → ℝ},
      (∀ᵐ ω ∂P, IntervalIntegrable (fun u ↦ f u ω) volume t (τ ω)) →
      (∀ᵐ ω ∂P, IntervalIntegrable (fun u ↦ g u ω) volume t (τ ω)) →
      Integrable (fun ω ↦ ∫ u in t..(τ ω), f u ω) P →
      Integrable (fun ω ↦ ∫ u in t..(τ ω), g u ω) P →
      (∀ ω, ∀ u ∈ Ioc t (τ ω), f u ω ≤ g u ω) →
      (∫ ω, (∫ u in t..(τ ω), f u ω) ∂P) ≤ ∫ ω, (∫ u in t..(τ ω), g u ω) ∂P :=
    fun hf hg hPf hPg hfg ↦ integral_mono_ae hPf hPg <| by
      filter_upwards [hf, hg] with ω hfo hgo
      simp_rw [intervalIntegral.integral_of_le (hτ_mem ω).1]
      exact setIntegral_mono_on hfo.1 hgo.1 measurableSet_Ioc (hfg ω)
  have hlow : Λ⁻¹ * (∫ ω, (∫ u in t..(τ ω), ‖W₁ u ω - W₂ u ω‖ ^ 2) ∂P) ≤
      ∫ ω, (∫ u in t..(τ ω), ‖(W₁ u ω - W₂ u ω) * σProc u ω‖ ^ 2) ∂P := by
    have h1 := hZ_P_int.const_mul Λ⁻¹; simp_rw [← intervalIntegral.integral_const_mul] at h1
    simpa only [← integral_const_mul, ← intervalIntegral.integral_const_mul] using
      hmono (Eventually.of_forall fun ω ↦ (hZ_int ω).const_mul Λ⁻¹) hZσ_int h1 hZσ_P_int
        fun ω u hu ↦ hell ω u hu _
  have hterm : (∫ ω, ‖Y₁ (τ ω) ω - Y₂ (τ ω) ω‖ ^ 2 ∂P) ≤ M_term ^ 2 := by
    simpa [MeasureTheory.integral_const, probReal_univ] using integral_mono hYτ_int
      (integrable_const (M_term ^ 2)) fun ω ↦ pow_le_pow_left₀ (norm_nonneg _) (hterm_bdd ω) 2
  have hcross : (∫ ω, (∫ u in t..(τ ω), inner ℝ (Y₁ u ω - Y₂ u ω) (F₁ u ω - F₂ u ω)) ∂P) ≤
      M_sup * ∫ ω, (∫ u in t..(τ ω), (‖F₁ u ω‖ + ‖F₂ u ω‖)) ∂P := by
    have h1 := hF_P_int.const_mul M_sup; simp_rw [← intervalIntegral.integral_const_mul] at h1
    simpa only [← integral_const_mul, ← intervalIntegral.integral_const_mul] using
      hmono hCr_int (Eventually.of_forall fun ω ↦ (hF_int ω).const_mul M_sup) hCr_P_int h1
        fun ω u hu ↦ (real_inner_le_norm _ _).trans <|
          mul_le_mul (hsup_bdd ω u hu) (norm_sub_le _ _) (norm_nonneg _) hM_sup
  rw [← inv_mul_le_iff₀ hΛ]; linarith
end BSDEItoAndIsometry

/-! ### Shifted standard Brownian motion and weak forward Kolmogorov adjoint regularity -/

section BrownianAndForwardAdjoint

/-- Standard $d$-dimensional $(\mathcal{F}_s)$-Brownian motion on $[0, H]$ under probability
measure $P$. -/
structure IsStandardBrownianOn {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (H : ℝ) (ℱ : ℝ → MeasurableSpace Ω)
    (B : ℝ → Ω → EuclideanSpace ℝ (Fin d)) : Prop where
  /-- The underlying measure $P$ is a probability measure. -/
  isProbabilityMeasure : IsProbabilityMeasure P
  /-- The horizon $H$ is nonnegative. -/
  horizon_nonneg : 0 ≤ H
  /-- $\mathcal{F}_s$-measurability of $B_s$ for $s \in [0, H]$. -/
  measurable_at : ∀ s ∈ Icc 0 H, Measurable[ℱ s] (B s)
  /-- Initial condition $B_0 = 0$ $P$-almost surely. -/
  init_ae_zero : ∀ᵐ ω ∂P, B 0 ω = 0
  /-- Sample-path continuity on $[0, H]$ $P$-almost surely. -/
  ae_continuousOn : ∀ᵐ ω ∂P, ContinuousOn (fun s ↦ B s ω) (Icc 0 H)
  /-- Independent centered Gaussian increments with respect to $\mathcal{F}_s$. -/
  gaussian_increments : ∀ s ∈ Icc 0 H, ∀ t, ∀ ht : t ∈ Icc s H,
    (∀ j : Fin d, Measure.map (fun ω ↦ B t ω j - B s ω j) P =
      gaussianReal 0 ⟨t - s, sub_nonneg.mpr ht.1⟩) ∧
    iIndepFun (fun (j : Fin d) ω ↦ B t ω j - B s ω j) P ∧
    Indep (MeasurableSpace.comap (fun ω ↦ B t ω - B s ω) inferInstance) (ℱ s) P

/-- Equivalence characterization of `IsStandardBrownianOn`. -/
@[grind =] lemma isStandardBrownianOn_iff {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {H : ℝ} {ℱ : ℝ → MeasurableSpace Ω}
    {B : ℝ → Ω → EuclideanSpace ℝ (Fin d)} :
    IsStandardBrownianOn P H ℱ B ↔
      IsProbabilityMeasure P ∧ 0 ≤ H ∧ (∀ s ∈ Icc 0 H, Measurable[ℱ s] (B s)) ∧
        (∀ᵐ ω ∂P, B 0 ω = 0) ∧ (∀ᵐ ω ∂P, ContinuousOn (fun s ↦ B s ω) (Icc 0 H)) ∧
        ∀ s ∈ Icc 0 H, ∀ t, ∀ ht : t ∈ Icc s H,
          (∀ j : Fin d, Measure.map (fun ω ↦ B t ω j - B s ω j) P =
            gaussianReal 0 ⟨t - s, sub_nonneg.mpr ht.1⟩) ∧
          iIndepFun (fun (j : Fin d) ω ↦ B t ω j - B s ω j) P ∧
          Indep (MeasurableSpace.comap (fun ω ↦ B t ω - B s ω) inferInstance) (ℱ s) P :=
  ⟨fun h ↦ ⟨h.isProbabilityMeasure, h.horizon_nonneg, h.measurable_at, h.init_ae_zero,
      h.ae_continuousOn, h.gaussian_increments⟩,
    fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩⟩

section ForwardAdjointDefs
variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
  (T B_b Λ L c₁ c₂ α₁ α₂ C_inc B_bTilde : ℝ)
  (b : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (σ : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
  (bTilde : ℝ → EuclideanSpace ℝ (Fin d) → (Fin d → ℝ))
  (P : ℝ → EuclideanSpace ℝ (Fin d) → Measure Ω)
  (X : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Ω → EuclideanSpace ℝ (Fin d))
  (p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
  (gradP : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → (Fin d → ℝ))

/-- Cylinder continuity of $p$, $L^2_{\mathrm{loc}}$ weak spatial gradient, and space-time weak
forward Kolmogorov adjoint equation on every separated cylinder $[t_1, t_2] \times B(x_0, R)$. -/
@[expose] def HasWeakForwardKolmogorovAdjoint : Prop :=
  ∀ s₀ t₁ t₂ R x₀, 0 ≤ t₁ → s₀ < t₁ → t₁ ≤ t₂ → t₂ ≤ T → 0 < R →
    let B := Metric.ball x₀ R
    ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ p s₀ x₀ q.1 q.2) (Icc t₁ t₂ ×ˢ Set.univ) ∧
    (∀ j, Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ gradP s₀ x₀ q.1 q.2 j)) ∧
    (∀ j, IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ (gradP s₀ x₀ q.1 q.2 j) ^ 2)
      (Icc t₁ t₂ ×ˢ B) volume) ∧
    (∀ᵐ t ∂(volume.restrict (Icc t₁ t₂)),
      (∀ j, IntegrableOn (fun x ↦ (gradP s₀ x₀ t x j) ^ 2) B volume) ∧
      ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
        tsupport φ ⊆ B → ∀ j : Fin d,
          (∫ x in B, p s₀ x₀ t x * fderiv ℝ φ x (EuclideanSpace.single j 1)) =
            -(∫ x in B, gradP s₀ x₀ t x j * φ x)) ∧
    ∀ Φ, ContDiff ℝ 1 (Function.uncurry Φ) →
      (∃ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K ∧ K ⊆ B ∧
        ∀ t ∈ Icc t₁ t₂, ∀ x ∉ K, Φ t x = 0) →
      let adj := fun t x ↦
        let g := fun j ↦ fderiv ℝ (Φ t) x (EuclideanSpace.single j 1)
        deriv (fun s ↦ Φ s x) t * p s₀ x₀ t x + dotProduct g (bTilde t x) * p s₀ x₀ t x -
          (1 / 2 : ℝ) * dotProduct g ((diffusionCovar σ t x).mulVec (gradP s₀ x₀ t x))
      IntegrableOn (fun x ↦ Φ t₁ x * p s₀ x₀ t₁ x) B volume ∧
      IntegrableOn (fun x ↦ Φ t₂ x * p s₀ x₀ t₂ x) B volume ∧
      (∀ᵐ t ∂(volume.restrict (Icc t₁ t₂)), IntegrableOn (fun x ↦ adj t x) B volume) ∧
      IntervalIntegrable (fun t ↦ ∫ x in B, adj t x) volume t₁ t₂ ∧
      (∫ x in B, Φ t₂ x * p s₀ x₀ t₂ x) - (∫ x in B, Φ t₁ x * p s₀ x₀ t₁ x) =
        ∫ t in t₁..t₂, ∫ x in B, adj t x

end ForwardAdjointDefs

/-- Regular coefficients, Aronson density, $L^1$ increments, divergence-form drift pairing, and
weak forward Kolmogorov adjoint regularity. -/
structure HasTransitionDensityAdjoint {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (T B_b Λ L c₁ c₂ α₁ α₂ C_inc B_bTilde : ℝ)
    (b : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (bTilde : ℝ → EuclideanSpace ℝ (Fin d) → (Fin d → ℝ))
    (P : ℝ → EuclideanSpace ℝ (Fin d) → Measure Ω)
    (X : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Ω → EuclideanSpace ℝ (Fin d))
    (p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradP : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → (Fin d → ℝ)) : Prop where
  /-- Regularity and joint measurability of $(b, \sigma)$ on $[0, T] \times \mathbb{R}^d$. -/
  regular_coeff : IsRegularDiffusionCoeff T B_b Λ L b σ
  /-- Two-sided Aronson Gaussian transition density on $[0, T]$. -/
  aronson_density : HasAronsonTransitionDensity T c₁ c₂ α₁ α₂ P X p
  /-- Expected $L^1$ state-increment bound on $[0, T]$. -/
  l1_increment_bound : HasL1IncrementBound T C_inc P X
  /-- Joint Borel measurability of $(x, y) \mapsto p(u, x; s, y)$ for $u < s \le T$. -/
  measurable_p : ∀ {u s : ℝ}, u < s → s ≤ T →
    Measurable fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ p u q.1 s q.2
  /-- Uniform bound constant $B_{\tilde{b}} \ge 0$ for the divergence-form drift $\tilde{b}$. -/
  bTildeBound_nonneg : 0 ≤ B_bTilde
  /-- Componentwise joint Borel measurability of $\tilde{b}$. -/
  measurable_bTilde : ∀ k,
    Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ bTilde q.1 q.2 k)
  /-- Uniform entrywise bound $|\tilde{b}_k(t, x)| \le B_{\tilde{b}}$ on
  $[0, T] \times \mathbb{R}^d$. -/
  norm_bTilde_le : ∀ {t : ℝ}, t ∈ Icc 0 T → ∀ x k, |bTilde t x k| ≤ B_bTilde
  /-- Divergence-form drift pairing linking $\tilde{b}$ to $(b, \sigma\sigma^{\mathsf{T}})$. -/
  divergence_drift_pairing : HasDivergenceFormDriftPairing T b (diffusionCovar σ) bTilde
  /-- Weak forward Kolmogorov adjoint regularity for $(p, \nabla p)$. -/
  weak_forward_kolmogorov_adjoint : HasWeakForwardKolmogorovAdjoint T σ bTilde p gradP

section ForwardAdjointAPI
variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {T B_b Λ L c₁ c₂ α₁ α₂ C_inc B_bTilde : ℝ}
  {b : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {σ : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {bTilde : ℝ → EuclideanSpace ℝ (Fin d) → (Fin d → ℝ)}
  {P : ℝ → EuclideanSpace ℝ (Fin d) → Measure Ω}
  {X : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Ω → EuclideanSpace ℝ (Fin d)}
  {p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
  {gradP : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → (Fin d → ℝ)}

/-- Equivalence characterization of `HasWeakForwardKolmogorovAdjoint`. -/
@[grind =] lemma hasWeakForwardKolmogorovAdjoint_iff :
    HasWeakForwardKolmogorovAdjoint T σ bTilde p gradP ↔
      ∀ s₀ t₁ t₂ R x₀, 0 ≤ t₁ → s₀ < t₁ → t₁ ≤ t₂ → t₂ ≤ T → 0 < R →
        let B := Metric.ball x₀ R
        ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ p s₀ x₀ q.1 q.2)
          (Icc t₁ t₂ ×ˢ Set.univ) ∧
        (∀ j, Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ gradP s₀ x₀ q.1 q.2 j)) ∧
        (∀ j, IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ (gradP s₀ x₀ q.1 q.2 j) ^ 2)
          (Icc t₁ t₂ ×ˢ B) volume) ∧
        (∀ᵐ t ∂(volume.restrict (Icc t₁ t₂)),
          (∀ j, IntegrableOn (fun x ↦ (gradP s₀ x₀ t x j) ^ 2) B volume) ∧
          ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
            tsupport φ ⊆ B → ∀ j : Fin d,
              (∫ x in B, p s₀ x₀ t x * fderiv ℝ φ x (EuclideanSpace.single j 1)) =
                -(∫ x in B, gradP s₀ x₀ t x j * φ x)) ∧
        ∀ Φ, ContDiff ℝ 1 (Function.uncurry Φ) →
          (∃ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K ∧ K ⊆ B ∧
            ∀ t ∈ Icc t₁ t₂, ∀ x ∉ K, Φ t x = 0) →
          let adj := fun t x ↦
            let g := fun j ↦ fderiv ℝ (Φ t) x (EuclideanSpace.single j 1)
            deriv (fun s ↦ Φ s x) t * p s₀ x₀ t x + dotProduct g (bTilde t x) * p s₀ x₀ t x -
              (1 / 2 : ℝ) * dotProduct g ((diffusionCovar σ t x).mulVec (gradP s₀ x₀ t x))
          IntegrableOn (fun x ↦ Φ t₁ x * p s₀ x₀ t₁ x) B volume ∧
          IntegrableOn (fun x ↦ Φ t₂ x * p s₀ x₀ t₂ x) B volume ∧
          (∀ᵐ t ∂(volume.restrict (Icc t₁ t₂)), IntegrableOn (fun x ↦ adj t x) B volume) ∧
          IntervalIntegrable (fun t ↦ ∫ x in B, adj t x) volume t₁ t₂ ∧
          (∫ x in B, Φ t₂ x * p s₀ x₀ t₂ x) - (∫ x in B, Φ t₁ x * p s₀ x₀ t₁ x) =
            ∫ t in t₁..t₂, ∫ x in B, adj t x := Iff.rfl

/-- Equivalence characterization of `HasTransitionDensityAdjoint`. -/
@[grind =] lemma hasTransitionDensityAdjoint_iff :
    HasTransitionDensityAdjoint T B_b Λ L c₁ c₂ α₁ α₂ C_inc B_bTilde b σ bTilde P X p gradP ↔
      IsRegularDiffusionCoeff T B_b Λ L b σ ∧
        HasAronsonTransitionDensity T c₁ c₂ α₁ α₂ P X p ∧ HasL1IncrementBound T C_inc P X ∧
        (∀ u s, u < s → s ≤ T →
          Measurable fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ p u q.1 s q.2) ∧
        0 ≤ B_bTilde ∧ (∀ k, Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ bTilde q.1 q.2 k))
        ∧ (∀ t ∈ Icc 0 T, ∀ x k, |bTilde t x k| ≤ B_bTilde) ∧
        HasDivergenceFormDriftPairing T b (diffusionCovar σ) bTilde ∧
        HasWeakForwardKolmogorovAdjoint T σ bTilde p gradP :=
  ⟨fun h ↦ ⟨h.regular_coeff, h.aronson_density, h.l1_increment_bound,
      fun _ _ hus hs ↦ h.measurable_p hus hs, h.bTildeBound_nonneg, h.measurable_bTilde,
      fun _ ht ↦ h.norm_bTilde_le ht, h.divergence_drift_pairing,
      h.weak_forward_kolmogorov_adjoint⟩,
    fun h ↦ ⟨h.1, h.2.1, h.2.2.1, fun hus hs ↦ h.2.2.2.1 _ _ hus hs, h.2.2.2.2.1,
      h.2.2.2.2.2.1, fun ht ↦ h.2.2.2.2.2.2.1 _ ht, h.2.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.2⟩⟩
end ForwardAdjointAPI
end BrownianAndForwardAdjoint

end PaperLib.ProbabilityTheory
