module

public import PaperLib.Dynamics.Hamiltonian.NoncanonicalPoisson.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Continuous-Time Nonlinear Filtering and Feedback Particle Filters

Coordinate differential operators, weighted symmetric-quadratic matrix divergence identities,
deterministic-innovation Fokker–Planck consistency (Yang–Mehta–Meyn), and closed-form multivariate
Kalman–Bucy and nonlinear-sensor Gaussian solutions on $\mathbb{R}^n$ (`Fin n → ℝ`).

## Main declarations

- `diffusionCov`, `matrixColDiv`, `matrixDoubleDiv`, `vecDirectionalDeriv`, `fokkerPlanckOp`,
  `backwardDiffusionGen`, `IsPoissonFilterGain`, `gradGainMatrix`, `IsScalarPoissonPotential`,
  `stratGainCorrection`, `scalarStratGainCorrection`, `kushnerDrift`, `kushnerInnovCoeff`,
  `detFpfControl`, `detFpfDrift`, `IsPoissonFilterGain.detFpfDrift_eq_kushnerDrift`,
  `gaussianVecDensity`, `kalmanBucyPotential`, `isPoissonFilterGain_kalmanBucy_gaussianVecDensity`,
  `stdGaussianDensityVec`, `quadSensorPotential`, `isScalarPoissonPotential_quadSensor_stdGaussian`,
  `vecDirectionalDeriv_quadSensor_ne_divergence_smul_fin_two`.
-/

@[expose] public section
open Filter Matrix MeasureTheory
open scoped Matrix NNReal Topology
open PaperLib

namespace ProbabilityTheory
/-! ### 1. Diffusion covariance, matrix divergences, Fokker–Planck and generator operators -/
section DiffusionAndFokkerPlanck
variable {n m : ℕ}
section DiffusionCov
variable (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
/-- Instantaneous diffusion covariance matrix $a(x) = g(x)\,g(x)^\top \in M_n(\mathbb{R})$. -/
noncomputable def diffusionCov (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ := g x * (g x)ᵀ

theorem diffusionCov_def (x : Fin n → ℝ) : diffusionCov g x = g x * (g x)ᵀ := rfl

@[simp, grind =] theorem diffusionCov_apply (x : Fin n → ℝ) (i j : Fin n) :
    diffusionCov g x i j = ∑ k, g x i k * g x j k := by simp [diffusionCov, Matrix.mul_apply]

/-- `diffusionCov g x` is symmetric at every state `x`. -/
theorem isSymm_diffusionCov (x : Fin n → ℝ) : (diffusionCov g x).IsSymm := by
  rw [Matrix.IsSymm, diffusionCov_def, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- `diffusionCov g x` is positive semidefinite at every state `x`. -/
theorem posSemidef_diffusionCov (x : Fin n → ℝ) : (diffusionCov g x).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
    (isSymm_diffusionCov g x).eq], fun v ↦ ?_⟩
  have hv : (∑ k : Fin m, (∑ i : Fin n, g x i k * v i) * ∑ j : Fin n, g x j k * v j) =
      star v ⬝ᵥ (diffusionCov g x *ᵥ v) := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, diffusionCov_apply]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    calc _ = ∑ i : Fin n, ∑ k : Fin m, ∑ j : Fin n, g x i k * v i * (g x j k * v j) :=
          Finset.sum_comm
      _ = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin m, g x i k * v i * (g x j k * v j) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [← hv]; exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
end DiffusionCov

section MatrixDivs
variable (M : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
/-- Column-divergence vector $\mathrm{div}_{\mathrm{col}}(M)_j(x) = \sum_k \partial_k M_{jk}(x)$. -/
noncomputable def matrixColDiv (x : Fin n → ℝ) : Fin n → ℝ :=
  fun j ↦ ∑ k : Fin n, Dynamics.partialDeriv k (fun y ↦ M y j k) x

theorem matrixColDiv_def (x : Fin n → ℝ) :
    matrixColDiv M x = fun j ↦ ∑ k, Dynamics.partialDeriv k (fun y ↦ M y j k) x := rfl

@[simp, grind =] theorem matrixColDiv_apply (x : Fin n → ℝ) (j : Fin n) :
    matrixColDiv M x j = ∑ k, Dynamics.partialDeriv k (fun y ↦ M y j k) x := rfl

/-- Double divergence $\sum_{k, l} \partial_k \partial_l M_{kl}(x)$ of a square matrix field `M`. -/
noncomputable def matrixDoubleDiv (x : Fin n → ℝ) : ℝ :=
  ∑ k : Fin n, ∑ l : Fin n, Dynamics.partialDeriv k (Dynamics.partialDeriv l (fun z ↦ M z k l)) x

theorem matrixDoubleDiv_def : matrixDoubleDiv M = fun x ↦
    ∑ k, ∑ l, Dynamics.partialDeriv k (Dynamics.partialDeriv l (fun z ↦ M z k l)) x := rfl

@[simp, grind =] theorem matrixDoubleDiv_apply (x : Fin n → ℝ) : matrixDoubleDiv M x =
    ∑ k, ∑ l, Dynamics.partialDeriv k (Dynamics.partialDeriv l (fun z ↦ M z k l)) x := rfl
end MatrixDivs

/-- Double-divergence identity $\sum_{k,l}\partial_k\partial_l M_{kl}(x) =
\mathrm{div}(\mathrm{div}_{\mathrm{col}}(M))(x)$ for `C^2` matrix entries at `x`. -/
theorem matrixDoubleDiv_eq_divergence_matrixColDiv {M : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {x : Fin n → ℝ} (hM : ∀ j k, ContDiffAt ℝ 2 (fun z ↦ M z j k) x) :
    matrixDoubleDiv M x = Dynamics.divergence (matrixColDiv M) x := by
  rw [matrixDoubleDiv_apply, Dynamics.divergence_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact (Dynamics.partialDeriv_finset_sum Finset.univ j
    fun k _ ↦ Dynamics.differentiableAt_partialDeriv (hM j k) k).symm

/-- Directional derivative $((V \cdot \nabla) W)_j(x) = \sum_k V_k(x)\,\partial_k W_j(x)$. -/
noncomputable def vecDirectionalDeriv (V W : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) :
    Fin n → ℝ := fun j ↦ ∑ k : Fin n, V x k * Dynamics.partialDeriv k (fun y ↦ W y j) x

theorem vecDirectionalDeriv_def (V W : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) :
    vecDirectionalDeriv V W x = fun j ↦ ∑ k, V x k * Dynamics.partialDeriv k (W · j) x := rfl

@[simp, grind =] theorem vecDirectionalDeriv_apply (V W : (Fin n → ℝ) → (Fin n → ℝ))
    (x : Fin n → ℝ) (j : Fin n) :
    vecDirectionalDeriv V W x j = ∑ k, V x k * Dynamics.partialDeriv k (W · j) x := rfl

section Operators
variable (f : (Fin n → ℝ) → (Fin n → ℝ)) (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
/-- Forward Fokker–Planck operator $\mathcal{L}(\pi)(x) = -\mathrm{div}(\pi f)(x) +
\frac{1}{2}\sum_{k,l}\partial_k\partial_l(\pi(gg^\top)_{kl})(x)$. -/
noncomputable def fokkerPlanckOp (π : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  -Dynamics.divergence (fun y ↦ π y • f y) x +
    (1 / 2) * matrixDoubleDiv (fun y ↦ π y • diffusionCov g y) x

theorem fokkerPlanckOp_def (π : (Fin n → ℝ) → ℝ) : fokkerPlanckOp f g π = fun x ↦
    -Dynamics.divergence (fun y ↦ π y • f y) x +
      (1 / 2) * matrixDoubleDiv (fun y ↦ π y • diffusionCov g y) x := rfl

@[simp, grind =] theorem fokkerPlanckOp_apply (π : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    fokkerPlanckOp f g π x = -Dynamics.divergence (fun y ↦ π y • f y) x +
      (1 / 2) * matrixDoubleDiv (fun y ↦ π y • diffusionCov g y) x := rfl

/-- Evaluating `fokkerPlanckOp` on the identically zero density yields zero everywhere. -/
@[grind =] theorem fokkerPlanckOp_zero (x : Fin n → ℝ) : fokkerPlanckOp f g 0 x = 0 := by
  have hzc : ∀ k l : Fin n, Dynamics.partialDeriv k (Dynamics.partialDeriv l
      (fun z ↦ ((0 : (Fin n → ℝ) → ℝ) z • diffusionCov g z) k l)) x = 0 := fun k l ↦ by
    simp only [Pi.zero_apply, zero_smul, Matrix.zero_apply]
    rw [show Dynamics.partialDeriv l (fun _ : Fin n → ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 from
      funext fun y ↦ Dynamics.partialDeriv_const l 0 y, Dynamics.partialDeriv_const]
  rw [fokkerPlanckOp_apply, show (fun y ↦ (0 : (Fin n → ℝ) → ℝ) y • f y) = 0 from
      funext fun _ ↦ zero_smul _ _, Dynamics.divergence_zero, matrixDoubleDiv_apply,
    Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦ hzc k l]; ring

/-- `fokkerPlanckOp` commutes unconditionally with scalar multiplication in `π`. -/
theorem fokkerPlanckOp_const_mul (c : ℝ) (π : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    fokkerPlanckOp f g (fun y ↦ c * π y) x = c * fokkerPlanckOp f g π x := by
  have h2 : matrixDoubleDiv (fun y ↦ (c * π y) • diffusionCov g y) x =
      c * matrixDoubleDiv (fun y ↦ π y • diffusionCov g y) x := by
    rw [matrixDoubleDiv_apply, matrixDoubleDiv_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [show (fun z ↦ ((c * π z) • diffusionCov g z) k l) =
        fun z ↦ c * (π z • diffusionCov g z) k l from funext fun _ ↦ by
          simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc],
      show Dynamics.partialDeriv l (fun z ↦ c * (π z • diffusionCov g z) k l) =
        fun y ↦ c * Dynamics.partialDeriv l (fun z ↦ (π z • diffusionCov g z) k l) y from
          funext fun y ↦ Dynamics.partialDeriv_const_mul l c _ y, Dynamics.partialDeriv_const_mul]
  rw [fokkerPlanckOp_apply, fokkerPlanckOp_apply,
    show (fun y ↦ (c * π y) • f y) = fun y ↦ c • (π y • f y) from funext fun _ ↦ mul_smul _ _ _,
    Dynamics.divergence_const_smul, h2]; ring

/-- `fokkerPlanckOp` commutes unconditionally with negation in `π`. -/
theorem fokkerPlanckOp_neg (π : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    fokkerPlanckOp f g (fun y ↦ -π y) x = -fokkerPlanckOp f g π x := by
  simpa only [neg_one_mul] using fokkerPlanckOp_const_mul f g (-1) π x

/-- Backward Kolmogorov generator $\mathcal{L}^*\psi(x) = f(x)\cdot\nabla\psi(x) +
\frac{1}{2}\sum_{k,l}(g(x)g(x)^\top)_{kl}\,\partial_k\partial_l\psi(x)$. -/
noncomputable def backwardDiffusionGen (ψ : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  dotProduct (f x) (Dynamics.grad ψ x) + (1 / 2) * ∑ k : Fin n, ∑ l : Fin n,
    diffusionCov g x k l * Dynamics.partialDeriv k (Dynamics.partialDeriv l ψ) x

theorem backwardDiffusionGen_def (ψ : (Fin n → ℝ) → ℝ) : backwardDiffusionGen f g ψ = fun x ↦
    dotProduct (f x) (Dynamics.grad ψ x) + (1 / 2) * ∑ k : Fin n, ∑ l : Fin n,
      diffusionCov g x k l * Dynamics.partialDeriv k (Dynamics.partialDeriv l ψ) x := rfl

@[simp, grind =] theorem backwardDiffusionGen_apply (ψ : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    backwardDiffusionGen f g ψ x = dotProduct (f x) (Dynamics.grad ψ x) + (1 / 2) *
      ∑ k, ∑ l, diffusionCov g x k l * Dynamics.partialDeriv k (Dynamics.partialDeriv l ψ) x := rfl

/-- The backward Kolmogorov generator vanishes on constant observables. -/
theorem backwardDiffusionGen_const (c : ℝ) (x : Fin n → ℝ) :
    backwardDiffusionGen f g (fun _ ↦ c) x = 0 := by
  rw [backwardDiffusionGen_apply, Dynamics.grad_const, dotProduct_zero,
    Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦ by
      rw [show Dynamics.partialDeriv l (fun _ : Fin n → ℝ ↦ c) = fun _ ↦ 0 from
        funext fun y ↦ Dynamics.partialDeriv_const l c y,
        Dynamics.partialDeriv_const, mul_zero]]; ring
end Operators

private lemma eventually_differentiableAt_of_contDiffAt {φ : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hφ : ContDiffAt ℝ 2 φ x) : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ φ y := by
  rcases hφ.contDiffOn (m := 1) (by norm_num) (by simp) with ⟨u, hu, hcu⟩
  filter_upwards [interior_mem_nhds.mpr hu] with y hy
  exact (hcu.contDiffAt (Filter.mem_of_superset (isOpen_interior.mem_nhds hy)
    interior_subset)).differentiableAt one_ne_zero

/-- Additivity of `fokkerPlanckOp` in `π` for `C^2` densities/diffusions and differentiable `f`. -/
theorem fokkerPlanckOp_add {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ} {π₁ π₂ : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hπ₁ : ContDiffAt ℝ 2 π₁ x) (hπ₂ : ContDiffAt ℝ 2 π₂ x)
    (hf : DifferentiableAt ℝ f x) (hg : ∀ i s, ContDiffAt ℝ 2 (fun y ↦ g y i s) x) :
    fokkerPlanckOp f g (fun y ↦ π₁ y + π₂ y) x =
      fokkerPlanckOp f g π₁ x + fokkerPlanckOp f g π₂ x := by
  have hcA : ∀ k l, ContDiffAt ℝ 2 (fun y ↦ diffusionCov g y k l) x := fun k l ↦ by
    simp only [diffusionCov_apply]; exact ContDiffAt.sum fun s _ ↦ (hg k s).mul (hg l s)
  have hdiv : Dynamics.divergence (fun y ↦ (π₁ y + π₂ y) • f y) x =
      Dynamics.divergence (fun y ↦ π₁ y • f y) x + Dynamics.divergence (fun y ↦ π₂ y • f y) x := by
    rw [show (fun y ↦ (π₁ y + π₂ y) • f y) = fun y ↦ π₁ y • f y + π₂ y • f y from
      funext fun _ ↦ add_smul _ _ _]
    exact Dynamics.divergence_add ((hπ₁.differentiableAt (by norm_num)).smul hf)
      ((hπ₂.differentiableAt (by norm_num)).smul hf)
  have hdd : matrixDoubleDiv (fun y ↦ (π₁ y + π₂ y) • diffusionCov g y) x =
      matrixDoubleDiv (fun y ↦ π₁ y • diffusionCov g y) x +
        matrixDoubleDiv (fun y ↦ π₂ y • diffusionCov g y) x := by
    rw [matrixDoubleDiv_apply, matrixDoubleDiv_apply, matrixDoubleDiv_apply,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hc1 : ContDiffAt ℝ 2 (fun z ↦ (π₁ z • diffusionCov g z) k l) x := hπ₁.mul (hcA k l)
    have hc2 : ContDiffAt ℝ 2 (fun z ↦ (π₂ z • diffusionCov g z) k l) x := hπ₂.mul (hcA k l)
    have hev : Dynamics.partialDeriv l (fun z ↦ ((π₁ z + π₂ z) • diffusionCov g z) k l) =ᶠ[𝓝 x]
        fun y ↦ Dynamics.partialDeriv l (fun z ↦ (π₁ z • diffusionCov g z) k l) y +
          Dynamics.partialDeriv l (fun z ↦ (π₂ z • diffusionCov g z) k l) y := by
      filter_upwards [eventually_differentiableAt_of_contDiffAt hc1,
        eventually_differentiableAt_of_contDiffAt hc2] with y hy₁ hy₂
      simpa only [Matrix.smul_apply, smul_eq_mul, add_mul] using Dynamics.partialDeriv_add l hy₁ hy₂
    rw [Dynamics.partialDeriv_congr_eventuallyEq k hev,
      Dynamics.partialDeriv_add k (Dynamics.differentiableAt_partialDeriv hc1 l)
        (Dynamics.differentiableAt_partialDeriv hc2 l)]
  rw [fokkerPlanckOp_apply, fokkerPlanckOp_apply, fokkerPlanckOp_apply, hdiv, hdd]; ring
end DiffusionAndFokkerPlanck

/-! ### 2. Weighted Poisson filter gains and Wong–Zakai / Stratonovich gain corrections -/

section PoissonGainAndCorrection
variable {n r : ℕ}
/-- Multi-output weighted Poisson filter gain equation
$\mathrm{div}(\pi K_{\bullet m})(x) = -\pi(x)\sum_{s=1}^r (h_s(x) - \hat{h}_s)(R^{-1})_{sm}$. -/
def IsPoissonFilterGain (π : (Fin n → ℝ) → ℝ) (h : (Fin n → ℝ) → (Fin r → ℝ))
    (hHat : Fin r → ℝ) (R : Matrix (Fin r) (Fin r) ℝ)
    (K : (Fin n → ℝ) → Matrix (Fin n) (Fin r) ℝ) : Prop :=
  ∀ m : Fin r, ∀ x : Fin n → ℝ, Dynamics.divergence (fun y ↦ π y • fun k ↦ K y k m) x =
    -π x * ∑ s : Fin r, (h x s - hHat s) * R⁻¹ s m

theorem isPoissonFilterGain_def (π : (Fin n → ℝ) → ℝ) (h : (Fin n → ℝ) → (Fin r → ℝ))
    (hHat : Fin r → ℝ) (R : Matrix (Fin r) (Fin r) ℝ)
    (K : (Fin n → ℝ) → Matrix (Fin n) (Fin r) ℝ) : IsPoissonFilterGain π h hHat R K = (∀ m x,
      Dynamics.divergence (fun y ↦ π y • fun k ↦ K y k m) x =
        -π x * ∑ s : Fin r, (h x s - hHat s) * R⁻¹ s m) := rfl

@[simp, grind =] theorem isPoissonFilterGain_iff {π : (Fin n → ℝ) → ℝ}
    {h : (Fin n → ℝ) → (Fin r → ℝ)} {hHat : Fin r → ℝ} {R : Matrix (Fin r) (Fin r) ℝ}
    {K : (Fin n → ℝ) → Matrix (Fin n) (Fin r) ℝ} : IsPoissonFilterGain π h hHat R K ↔ ∀ m x,
      Dynamics.divergence (fun y ↦ π y • fun k ↦ K y k m) x =
        -π x * ∑ s : Fin r, (h x s - hHat s) * R⁻¹ s m := Iff.rfl

/-- Gradient-potential gain matrix $(\nabla\phi)_{km}(x) = \partial_k \phi_m(x)$. -/
noncomputable def gradGainMatrix (φ : (Fin n → ℝ) → (Fin r → ℝ)) (x : Fin n → ℝ) :
    Matrix (Fin n) (Fin r) ℝ := Matrix.of fun k m ↦ Dynamics.partialDeriv k (fun y ↦ φ y m) x

theorem gradGainMatrix_def (φ : (Fin n → ℝ) → (Fin r → ℝ)) (x : Fin n → ℝ) :
    gradGainMatrix φ x = Matrix.of fun k m ↦ Dynamics.partialDeriv k (fun y ↦ φ y m) x := rfl

@[simp, grind =] theorem gradGainMatrix_apply (φ : (Fin n → ℝ) → (Fin r → ℝ))
    (x : Fin n → ℝ) (k : Fin n) (m : Fin r) :
    gradGainMatrix φ x k m = Dynamics.partialDeriv k (fun y ↦ φ y m) x := rfl

/-- Centered scalar ($r = 1$) Poisson potential equation
$\mathrm{div}(\pi\nabla\phi)(x) = -(h(x) - \hat{h})\pi(x) / R$ with $\int \phi\pi = 0$. -/
def IsScalarPoissonPotential (π h : (Fin n → ℝ) → ℝ) (hHat R : ℝ) (φ : (Fin n → ℝ) → ℝ) : Prop :=
  (∀ x : Fin n → ℝ,
    Dynamics.divergence (fun y ↦ π y • Dynamics.grad φ y) x = -(h x - hHat) * π x / R) ∧
  ∫ x, φ x * π x = 0

theorem isScalarPoissonPotential_def (π h : (Fin n → ℝ) → ℝ) (hHat R : ℝ)
    (φ : (Fin n → ℝ) → ℝ) : IsScalarPoissonPotential π h hHat R φ = ((∀ x,
      Dynamics.divergence (fun y ↦ π y • Dynamics.grad φ y) x = -(h x - hHat) * π x / R) ∧
      ∫ x, φ x * π x = 0) := rfl

@[simp, grind =] theorem isScalarPoissonPotential_iff {π h : (Fin n → ℝ) → ℝ}
    {hHat R : ℝ} {φ : (Fin n → ℝ) → ℝ} : IsScalarPoissonPotential π h hHat R φ ↔ (∀ x,
      Dynamics.divergence (fun y ↦ π y • Dynamics.grad φ y) x = -(h x - hHat) * π x / R) ∧
      ∫ x, φ x * π x = 0 := Iff.rfl

private lemma inv_fin_one_matrix_apply (R : ℝ) (s m : Fin 1) :
    (Matrix.of fun (_ _ : Fin 1) ↦ R)⁻¹ s m = R⁻¹ := by fin_cases s; fin_cases m; simp

/-- Scalar-to-matrix bridge at $r = 1$ between `IsScalarPoissonPotential` and
`IsPoissonFilterGain`. -/
theorem isScalarPoissonPotential_iff_isPoissonFilterGain {π h : (Fin n → ℝ) → ℝ} {hHat R : ℝ}
    {φ : (Fin n → ℝ) → ℝ} : IsScalarPoissonPotential π h hHat R φ ↔
      IsPoissonFilterGain π (fun x (_ : Fin 1) ↦ h x) (fun (_ : Fin 1) ↦ hHat)
        (Matrix.of fun (_ _ : Fin 1) ↦ R) (gradGainMatrix fun y (_ : Fin 1) ↦ φ y) ∧
      ∫ x, φ x * π x = 0 := by
  rw [isScalarPoissonPotential_iff, isPoissonFilterGain_iff]
  refine and_congr ⟨fun hdiv m x ↦ ?_, fun hdiv x ↦ ?_⟩ Iff.rfl
  · fin_cases m; rw [Fin.sum_univ_one, inv_fin_one_matrix_apply]
    simpa only [gradGainMatrix_apply, ← Dynamics.grad_def, div_eq_mul_inv, neg_mul, mul_assoc,
      mul_comm (π x)] using hdiv x
  · have h0 := hdiv 0 x; rw [Fin.sum_univ_one, inv_fin_one_matrix_apply] at h0
    simpa only [gradGainMatrix_apply, ← Dynamics.grad_def, div_eq_mul_inv, neg_mul, mul_assoc,
      mul_comm (π x)] using h0

/-- Every centered scalar Poisson potential induces a Poisson filter gain on `Fin 1`. -/
theorem IsScalarPoissonPotential.isPoissonFilterGain {π h : (Fin n → ℝ) → ℝ} {hHat R : ℝ}
    {φ : (Fin n → ℝ) → ℝ} (hφ : IsScalarPoissonPotential π h hHat R φ) :
    IsPoissonFilterGain π (fun x (_ : Fin 1) ↦ h x) (fun (_ : Fin 1) ↦ hHat)
      (Matrix.of fun (_ _ : Fin 1) ↦ R) (gradGainMatrix fun y (_ : Fin 1) ↦ φ y) :=
  (isScalarPoissonPotential_iff_isPoissonFilterGain.mp hφ).1

/-- Wong–Zakai / Stratonovich directional-derivative gain correction
$q_j(x) = \frac{1}{2}\sum_{k=1}^n \sum_{m,s=1}^r R_{ms}\,K_{ks}(x)\,\partial_k K_{jm}(x)$. -/
noncomputable def stratGainCorrection (R : Matrix (Fin r) (Fin r) ℝ)
    (K : (Fin n → ℝ) → Matrix (Fin n) (Fin r) ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun j ↦ (1 / 2) * ∑ k, ∑ m, ∑ s, R m s * K x k s * Dynamics.partialDeriv k (fun y ↦ K y j m) x

theorem stratGainCorrection_def (R : Matrix (Fin r) (Fin r) ℝ)
    (K : (Fin n → ℝ) → Matrix (Fin n) (Fin r) ℝ) (x : Fin n → ℝ) : stratGainCorrection R K x =
      fun j ↦ (1 / 2) * ∑ k, ∑ m, ∑ s, R m s * K x k s * Dynamics.partialDeriv k (K · j m) x := rfl

@[simp, grind =] theorem stratGainCorrection_apply (R : Matrix (Fin r) (Fin r) ℝ)
    (K : (Fin n → ℝ) → Matrix (Fin n) (Fin r) ℝ) (x : Fin n → ℝ) (j : Fin n) :
    stratGainCorrection R K x j =
      (1 / 2) * ∑ k, ∑ m, ∑ s, R m s * K x k s * Dynamics.partialDeriv k (K · j m) x := rfl

@[simp] theorem stratGainCorrection_const (R : Matrix (Fin r) (Fin r) ℝ)
    (K₀ : Matrix (Fin n) (Fin r) ℝ) (x : Fin n → ℝ) :
    stratGainCorrection R (fun _ ↦ K₀) x = 0 := by
  ext j; rw [stratGainCorrection_apply, Pi.zero_apply,
    Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun s _ ↦ by
      rw [Dynamics.partialDeriv_const, mul_zero], mul_zero]

/-- Scalar-observation ($r = 1$) Stratonovich gain correction
$q^{\mathrm{sc}}_j(x) = \frac{R}{2}\sum_{k=1}^n K_k(x)\,\partial_k K_j(x)$. -/
noncomputable def scalarStratGainCorrection (R : ℝ) (K : (Fin n → ℝ) → (Fin n → ℝ))
    (x : Fin n → ℝ) : Fin n → ℝ :=
  fun j ↦ (R / 2) * ∑ k : Fin n, K x k * Dynamics.partialDeriv k (fun y ↦ K y j) x

theorem scalarStratGainCorrection_def (R : ℝ) (K : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) :
    scalarStratGainCorrection R K x =
      fun j ↦ (R / 2) * ∑ k, K x k * Dynamics.partialDeriv k (K · j) x := rfl

@[simp, grind =] theorem scalarStratGainCorrection_apply (R : ℝ) (K : (Fin n → ℝ) → (Fin n → ℝ))
    (x : Fin n → ℝ) (j : Fin n) : scalarStratGainCorrection R K x j =
      (R / 2) * ∑ k, K x k * Dynamics.partialDeriv k (K · j) x := rfl

/-- Bridge at $r = 1$: `stratGainCorrection` on `Fin 1` reduces to `scalarStratGainCorrection`. -/
theorem stratGainCorrection_fin_one_eq_scalarStratGainCorrection (R : ℝ)
    (K : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) :
    stratGainCorrection (Matrix.of fun (_ _ : Fin 1) ↦ R)
      (fun y ↦ Matrix.of fun k (_ : Fin 1) ↦ K y k) x = scalarStratGainCorrection R K x := by
  ext j; simp only [stratGainCorrection_apply, scalarStratGainCorrection_apply, Fin.sum_univ_one,
    Matrix.of_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
end PoissonGainAndCorrection

/-! ### 3. Weighted quadratic column-divergence rule and deterministic-innovation FPF consistency -/

section WeightedColDivAndDetFPF
variable {n m r : ℕ}
/-- Weighted quadratic column-divergence product rule:
$\mathrm{div}_{\mathrm{col}}(\pi K R K^\top)_j(x) = 2\pi(x)q_j(x) +
\sum_{m,s} K_{jm}(x) R_{ms}\,\mathrm{div}(\pi K_{\bullet s})(x)$. -/
theorem matrixColDiv_smul_quad_eq {π : (Fin n → ℝ) → ℝ}
    {K : (Fin n → ℝ) → Matrix (Fin n) (Fin r) ℝ} {R : Matrix (Fin r) (Fin r) ℝ} {x : Fin n → ℝ}
    (hπ : DifferentiableAt ℝ π x) (hK : ∀ k m, DifferentiableAt ℝ (fun y ↦ K y k m) x)
    (j : Fin n) : matrixColDiv (fun y ↦ π y • (K y * R * (K y)ᵀ)) x j =
      2 * π x * stratGainCorrection R K x j + ∑ m : Fin r, ∑ s : Fin r,
        K x j m * R m s * Dynamics.divergence (fun y ↦ π y • fun k ↦ K y k s) x := by
  let term (m s : Fin r) (k : Fin n) (y : Fin n → ℝ) : ℝ := K y j m * (R m s * (π y * K y k s))
  have hdt : ∀ m s k, DifferentiableAt ℝ (term m s k) x := fun m s k ↦
    (hK j m).fun_mul ((hπ.fun_mul (hK k s)).const_mul (R m s))
  have hentry : ∀ k : Fin n, (fun y ↦ (π y • (K y * R * (K y)ᵀ)) j k) =
      fun y ↦ ∑ m : Fin r, ∑ s : Fin r, term m s k y := fun k ↦ funext fun y ↦ by
    dsimp only [term]; rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Finset.mul_sum]
    simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
  have hcol : matrixColDiv (fun y ↦ π y • (K y * R * (K y)ᵀ)) x j =
      ∑ k : Fin n, ∑ m : Fin r, ∑ s : Fin r,
        (Dynamics.partialDeriv k (fun y ↦ K y j m) x * (R m s * (π x * K x k s)) +
          K x j m * (R m s * Dynamics.partialDeriv k (fun y ↦ π y * K y k s) x)) := by
    rw [matrixColDiv_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hentry k, Dynamics.partialDeriv_finset_sum Finset.univ k fun m _ ↦
      DifferentiableAt.fun_sum (u := Finset.univ) fun s _ ↦ hdt m s k]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Dynamics.partialDeriv_finset_sum Finset.univ k fun s _ ↦ hdt m s k]
    refine Finset.sum_congr rfl fun s _ ↦ ?_; dsimp only [term]
    rw [Dynamics.partialDeriv_mul k (hK j m) ((hπ.fun_mul (hK k s)).const_mul (R m s)),
      Dynamics.partialDeriv_const_mul]
  rw [hcol]; simp only [Finset.sum_add_distrib]; congr 1
  · rw [stratGainCorrection_apply, ← mul_assoc, show 2 * π x * (1 / 2) = π x by ring,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · calc _ = ∑ m : Fin r, ∑ s : Fin r, ∑ k : Fin n,
            K x j m * (R m s * Dynamics.partialDeriv k (fun y ↦ π y * K y k s) x) := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
          rw [Dynamics.divergence_def, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [Pi.smul_apply, smul_eq_mul]; ring

private lemma sum_mul_matrix_mul_eq_one {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ} (hAB : A * B = 1)
    (c : Fin d → ℝ) (i : Fin d) : (∑ l : Fin d, c l * ∑ s : Fin d, A i s * B s l) = c i := by
  have hmul : ∀ l : Fin d, (∑ s : Fin d, A i s * B s l) = (1 : Matrix (Fin d) (Fin d) ℝ) i l :=
    fun l ↦ by rw [← Matrix.mul_apply, hAB]
  simp_rw [hmul, Matrix.one_apply, mul_ite, mul_one, mul_zero]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

section KushnerAndDetFpfDefs
variable (f : (Fin n → ℝ) → (Fin n → ℝ)) (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
  (h : (Fin n → ℝ) → (Fin r → ℝ)) (hHat : Fin r → ℝ) (R : Matrix (Fin r) (Fin r) ℝ)
  (K : (Fin n → ℝ) → Matrix (Fin n) (Fin r) ℝ)
/-- Kushner–Stratonovich drift $\mathcal{L}(\pi)(x) - \pi(x)(h(x) - \hat{h})^\top R^{-1}\hat{h}$. -/
noncomputable def kushnerDrift (π : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  fokkerPlanckOp f g π x - π x * dotProduct (h x - hHat) (R⁻¹ *ᵥ hHat)

theorem kushnerDrift_def (π : (Fin n → ℝ) → ℝ) : kushnerDrift f g h hHat R π = fun x ↦
    fokkerPlanckOp f g π x - π x * dotProduct (h x - hHat) (R⁻¹ *ᵥ hHat) := rfl

@[simp, grind =] theorem kushnerDrift_apply (π : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    kushnerDrift f g h hHat R π x =
      fokkerPlanckOp f g π x - π x * dotProduct (h x - hHat) (R⁻¹ *ᵥ hHat) := rfl

/-- Kushner–Stratonovich innovation multiplier $\pi(x)\sum_s (h_s(x)-\hat{h}_s)R^{-1}_{sm}$. -/
noncomputable def kushnerInnovCoeff (π : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (m : Fin r) : ℝ :=
  π x * ∑ s : Fin r, (h x s - hHat s) * R⁻¹ s m

theorem kushnerInnovCoeff_def (π : (Fin n → ℝ) → ℝ) :
    kushnerInnovCoeff h hHat R π = fun x m ↦ π x * ∑ s : Fin r, (h x s - hHat s) * R⁻¹ s m := rfl

@[simp, grind =] theorem kushnerInnovCoeff_apply (π : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ)
    (m : Fin r) : kushnerInnovCoeff h hHat R π x m = π x * ∑ s, (h x s - hHat s) * R⁻¹ s m := rfl

/-- Yang–Mehta–Meyn deterministic-innovation FPF control
$U_{\mathrm{det}}(x) = -\frac{1}{2} K(x)(h(x) + \hat{h}) + q(x)$. -/
noncomputable def detFpfControl (x : Fin n → ℝ) : Fin n → ℝ :=
  -(1 / 2 : ℝ) • (K x *ᵥ (h x + hHat)) + stratGainCorrection R K x

theorem detFpfControl_def (x : Fin n → ℝ) : detFpfControl h hHat R K x =
    -(1 / 2 : ℝ) • (K x *ᵥ (h x + hHat)) + stratGainCorrection R K x := rfl

@[simp, grind =] theorem detFpfControl_apply (x : Fin n → ℝ) (j : Fin n) :
    detFpfControl h hHat R K x j =
      -(1 / 2) * (K x *ᵥ (h x + hHat)) j + stratGainCorrection R K x j := by simp [detFpfControl]

/-- Deterministic-innovation FPF Fokker–Planck drift
$\mathcal{L}(\pi)(x) - \mathrm{div}(\pi U_{\mathrm{det}})(x) +
\frac{1}{2}\sum_{k,l}\partial_k\partial_l(\pi(KRK^\top)_{kl})(x)$. -/
noncomputable def detFpfDrift (π : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  fokkerPlanckOp f g π x - Dynamics.divergence (fun y ↦ π y • detFpfControl h hHat R K y) x +
    (1 / 2) * matrixDoubleDiv (fun y ↦ π y • (K y * R * (K y)ᵀ)) x

theorem detFpfDrift_def (π : (Fin n → ℝ) → ℝ) :
    detFpfDrift f g h hHat R K π = fun x ↦ fokkerPlanckOp f g π x -
      Dynamics.divergence (fun y ↦ π y • detFpfControl h hHat R K y) x +
      (1 / 2) * matrixDoubleDiv (fun y ↦ π y • (K y * R * (K y)ᵀ)) x := rfl

@[simp, grind =] theorem detFpfDrift_apply (π : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    detFpfDrift f g h hHat R K π x = fokkerPlanckOp f g π x -
      Dynamics.divergence (fun y ↦ π y • detFpfControl h hHat R K y) x +
      (1 / 2) * matrixDoubleDiv (fun y ↦ π y • (K y * R * (K y)ᵀ)) x := rfl
end KushnerAndDetFpfDefs

section PoissonGainTheorems
variable {π : (Fin n → ℝ) → ℝ} {h : (Fin n → ℝ) → (Fin r → ℝ)} {hHat : Fin r → ℝ}
  {R : Matrix (Fin r) (Fin r) ℝ} {K : (Fin n → ℝ) → Matrix (Fin n) (Fin r) ℝ}
/-- Under `IsPoissonFilterGain` and symmetric invertible `R`,
$\mathrm{div}_{\mathrm{col}}(\pi K R K^\top)_j(x) =
2\pi(x)q_j(x) - \pi(x)(K(x)(h(x) - \hat{h}))_j$. -/
theorem IsPoissonFilterGain.matrixColDiv_smul_quad_eq {x : Fin n → ℝ}
    (hGain : IsPoissonFilterGain π h hHat R K)
    (hπ : DifferentiableAt ℝ π x) (hK : ∀ k m, DifferentiableAt ℝ (fun y ↦ K y k m) x)
    (hR : R.IsSymm) (hRdet : IsUnit R.det) (j : Fin n) :
    matrixColDiv (fun y ↦ π y • (K y * R * (K y)ᵀ)) x j =
      2 * π x * stratGainCorrection R K x j - π x * (K x *ᵥ (h x - hHat)) j := by
  rw [ProbabilityTheory.matrixColDiv_smul_quad_eq hπ hK j]
  have hRinv_symm : R⁻¹.IsSymm := by rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hR.eq]
  have hRRinv : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R hRdet
  have hcancel : (∑ m : Fin r, ∑ s : Fin r, K x j m * R m s *
        Dynamics.divergence (fun y ↦ π y • fun k ↦ K y k s) x) =
      -(π x * (K x *ᵥ (h x - hHat)) j) := by
    have hstep : ∀ m : Fin r, (∑ s : Fin r, K x j m * R m s *
          Dynamics.divergence (fun y ↦ π y • fun k ↦ K y k s) x) =
        -π x * K x j m * (h x m - hHat m) := fun m ↦ by
      calc _ = ∑ s : Fin r, ∑ l : Fin r,
              (-π x * K x j m * (h x l - hHat l)) * (R m s * R⁻¹ s l) :=
            Finset.sum_congr rfl fun s _ ↦ by
              rw [hGain s x, Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun l _ ↦ by rw [hRinv_symm.apply l s]; ring
        _ = ∑ l : Fin r, (-π x * K x j m * (h x l - hHat l)) * ∑ s : Fin r, R m s * R⁻¹ s l := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
        _ = _ := sum_mul_matrix_mul_eq_one hRRinv (fun l ↦ -π x * K x j m * (h x l - hHat l)) m
    rw [Finset.sum_congr rfl fun m _ ↦ hstep m,
      show (K x *ᵥ (h x - hHat)) j = ∑ m : Fin r, K x j m * (h x m - hHat m) from rfl,
      Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith [hcancel]

/-- Innovation-term consistency $-\mathrm{div}(\pi K_{\bullet m})(x) =
\pi(x)\sum_s (h_s(x) - \hat{h}_s)(R^{-1})_{sm}$. -/
theorem IsPoissonFilterGain.neg_divergence_eq_kushnerInnovCoeff
    (hGain : IsPoissonFilterGain π h hHat R K) (x : Fin n → ℝ) (m : Fin r) :
    -Dynamics.divergence (fun y ↦ π y • fun k ↦ K y k m) x = kushnerInnovCoeff h hHat R π x m := by
  rw [hGain m x, kushnerInnovCoeff_apply, neg_mul, neg_neg]

/-- Pointwise flux cancellation $-\pi(x) U_{\mathrm{det}}(x) +
\frac{1}{2}\mathrm{div}_{\mathrm{col}}(\pi K R K^\top)(x) = \pi(x) K(x)\hat{h}$. -/
theorem IsPoissonFilterGain.neg_smul_detFpfControl_add_half_matrixColDiv_eq {x : Fin n → ℝ}
    (hGain : IsPoissonFilterGain π h hHat R K)
    (hπ : DifferentiableAt ℝ π x) (hK : ∀ k m, DifferentiableAt ℝ (fun y ↦ K y k m) x)
    (hR : R.IsSymm) (hRdet : IsUnit R.det) :
    -(π x • detFpfControl h hHat R K x) +
        (1 / 2 : ℝ) • matrixColDiv (fun y ↦ π y • (K y * R * (K y)ᵀ)) x = π x • (K x *ᵥ hHat) := by
  ext j; simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, detFpfControl_apply,
    hGain.matrixColDiv_smul_quad_eq hπ hK hR hRdet j]
  have hlin : (K x *ᵥ (h x + hHat)) j - (K x *ᵥ (h x - hHat)) j = 2 * (K x *ᵥ hHat) j := by
    rw [← Pi.sub_apply, ← Matrix.mulVec_sub,
      show h x + hHat - (h x - hHat) = (2 : ℝ) • hHat from funext fun s ↦ by
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring,
      Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  calc -(π x * (-(1 / 2) * (K x *ᵥ (h x + hHat)) j + stratGainCorrection R K x j)) +
        1 / 2 * (2 * π x * stratGainCorrection R K x j - π x * (K x *ᵥ (h x - hHat)) j)
      = (1 / 2) * π x * ((K x *ᵥ (h x + hHat)) j - (K x *ᵥ (h x - hHat)) j) := by ring
    _ = (1 / 2) * π x * (2 * (K x *ᵥ hHat) j) := by rw [hlin]
    _ = π x * (K x *ᵥ hHat) j := by ring

/-- Deterministic-innovation FPF Fokker–Planck consistency (Yang–Mehta–Meyn): under
`IsPoissonFilterGain`, `C^2` regularity of `π` and `K` at `x`, differentiability of `h` at `x`,
and symmetric invertible `R`, `detFpfDrift` equals `kushnerDrift`. -/
theorem IsPoissonFilterGain.detFpfDrift_eq_kushnerDrift (hGain : IsPoissonFilterGain π h hHat R K)
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    {x : Fin n → ℝ} (hπ : ContDiffAt ℝ 2 π x) (hK : ∀ k l, ContDiffAt ℝ 2 (fun y ↦ K y k l) x)
    (hh : DifferentiableAt ℝ h x) (hR : R.IsSymm) (hRdet : IsUnit R.det) :
    detFpfDrift f g h hHat R K π x = kushnerDrift f g h hHat R π x := by
  have hdπ : DifferentiableAt ℝ π x := hπ.differentiableAt (by norm_num)
  have hdK : ∀ k l, DifferentiableAt ℝ (K · k l) x := fun k l ↦ (hK k l).differentiableAt (by simp)
  have hcQuad : ∀ j k, ContDiffAt ℝ 2 (fun y ↦ (π y • (K y * R * (K y)ᵀ)) j k) x := fun j k ↦ by
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply]
    exact hπ.mul (ContDiffAt.sum fun s _ ↦
      (ContDiffAt.sum fun l _ ↦ (hK j l).mul contDiffAt_const).mul (hK k s))
  have hdStrat : DifferentiableAt ℝ (stratGainCorrection R K) x := differentiableAt_pi.mpr fun j ↦
    by rw [show (fun y ↦ stratGainCorrection R K y j) = _ from
         funext fun y ↦ stratGainCorrection_apply R K y j]
       exact (DifferentiableAt.fun_sum (u := Finset.univ) fun k _ ↦
         DifferentiableAt.fun_sum (u := Finset.univ) fun l _ ↦
           DifferentiableAt.fun_sum (u := Finset.univ) fun s _ ↦ ((hdK k s).const_mul _).fun_mul
             (Dynamics.differentiableAt_partialDeriv (hK j l) k)).const_mul (1 / 2)
  have hdKh : DifferentiableAt ℝ (fun y ↦ K y *ᵥ (h y + hHat)) x := differentiableAt_pi.mpr fun j ↦
    by simp only [Matrix.mulVec, dotProduct, Pi.add_apply]
       exact DifferentiableAt.fun_sum (u := Finset.univ) fun l _ ↦
         (hdK j l).fun_mul ((differentiableAt_pi.mp hh l).add_const (hHat l))
  have hdNegU : DifferentiableAt ℝ (fun y ↦ -(π y • detFpfControl h hHat R K y)) x :=
    (hdπ.smul ((hdKh.const_smul (-(1 / 2 : ℝ))).add hdStrat)).neg
  have hdHalfCol : DifferentiableAt ℝ
      (fun y ↦ (1 / 2 : ℝ) • matrixColDiv (fun z ↦ π z • (K z * R * (K z)ᵀ)) y) x :=
    (differentiableAt_pi.mpr fun j ↦ DifferentiableAt.fun_sum (u := Finset.univ) fun k _ ↦
      Dynamics.differentiableAt_partialDeriv (hcQuad j k) k).const_smul (1 / 2 : ℝ)
  have hev_flux : (fun y ↦ -(π y • detFpfControl h hHat R K y) +
      (1 / 2 : ℝ) • matrixColDiv (fun z ↦ π z • (K z * R * (K z)ᵀ)) y) =ᶠ[𝓝 x]
      fun y ↦ π y • (K y *ᵥ hHat) := by
    filter_upwards [eventually_differentiableAt_of_contDiffAt hπ, Filter.eventually_all.mpr
      fun k ↦ Filter.eventually_all.mpr fun l ↦ eventually_differentiableAt_of_contDiffAt (hK k l)]
      with y hyπ hyK using hGain.neg_smul_detFpfControl_add_half_matrixColDiv_eq hyπ hyK hR hRdet
  have hflux_div : -Dynamics.divergence (fun y ↦ π y • detFpfControl h hHat R K y) x +
      (1 / 2) * matrixDoubleDiv (fun y ↦ π y • (K y * R * (K y)ᵀ)) x =
      Dynamics.divergence (fun y ↦ π y • (K y *ᵥ hHat)) x := by
    rw [matrixDoubleDiv_eq_divergence_matrixColDiv hcQuad,
      ← Dynamics.divergence_const_smul (1 / 2 : ℝ),
      ← Dynamics.divergence_neg (fun y ↦ π y • detFpfControl h hHat R K y),
      ← Dynamics.divergence_add hdNegU hdHalfCol, Dynamics.divergence_congr_eventuallyEq hev_flux]
  have hdiv_KhHat : Dynamics.divergence (fun y ↦ π y • (K y *ᵥ hHat)) x =
      -π x * dotProduct (h x - hHat) (R⁻¹ *ᵥ hHat) := by
    have hvec_sum : Dynamics.divergence (fun y ↦ π y • (K y *ᵥ hHat)) x =
        ∑ l : Fin r, hHat l * Dynamics.divergence (fun y ↦ π y • fun k ↦ K y k l) x := by
      rw [Dynamics.divergence_def]
      calc _ = ∑ k : Fin n, ∑ l : Fin r, hHat l * Dynamics.partialDeriv k (fun y ↦ π y * K y k l) x
            := Finset.sum_congr rfl fun k _ ↦ by
              rw [show (fun y ↦ (π y • (K y *ᵥ hHat)) k) = fun y ↦ ∑ l, hHat l * (π y * K y k l)
                  from funext fun y ↦ by rw [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
                                           Finset.mul_sum]
                                         exact Finset.sum_congr rfl fun _ _ ↦ by ring,
                Dynamics.partialDeriv_finset_sum Finset.univ k fun l _ ↦
                  (hdπ.fun_mul (hdK k l)).const_mul (hHat l)]
              exact Finset.sum_congr rfl fun l _ ↦ Dynamics.partialDeriv_const_mul k (hHat l) _ x
        _ = _ := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by
              rw [Dynamics.divergence_def, Finset.mul_sum]; rfl
    rw [hvec_sum]; simp_rw [hGain _ x]
    rw [show dotProduct (h x - hHat) (R⁻¹ *ᵥ hHat) =
        ∑ s : Fin r, (h x s - hHat s) * ∑ l : Fin r, R⁻¹ s l * hHat l from rfl, Finset.mul_sum]
    calc _ = ∑ s : Fin r, ∑ l : Fin r, (-π x) * ((h x s - hHat s) * (R⁻¹ s l * hHat l)) := by
          rw [← Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = _ := Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.mul_sum, Finset.mul_sum]
  rw [detFpfDrift_apply, kushnerDrift_apply]; linarith [hflux_div, hdiv_KhHat]
end PoissonGainTheorems
end WeightedColDivAndDetFPF

/-! ### 4. Multivariate Gaussian / Kalman–Bucy and nonlinear-sensor solutions -/

section GaussianAndKalmanBucy
variable {n r : ℕ}
/-- Multivariate Gaussian density formula on `Fin n → ℝ`:
$\pi_{\mu, S}(x) = (2\pi)^{-n/2} \sqrt{(\det S)^{-1}}
\exp\bigl(-\frac{1}{2}(x - \mu)^\top S^{-1}(x - \mu)\bigr)$. -/
noncomputable def gaussianVecDensity (μ : Fin n → ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) : ℝ := (2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.sqrt S.det⁻¹ *
      Real.exp (-(1 / 2) * dotProduct (x - μ) (S⁻¹ *ᵥ (x - μ)))

theorem gaussianVecDensity_def (μ : Fin n → ℝ) (S : Matrix (Fin n) (Fin n) ℝ) :
    gaussianVecDensity μ S = fun x ↦ (2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.sqrt S.det⁻¹ *
      Real.exp (-(1 / 2) * dotProduct (x - μ) (S⁻¹ *ᵥ (x - μ))) := rfl

@[simp, grind =] theorem gaussianVecDensity_apply (μ : Fin n → ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) : gaussianVecDensity μ S x = (2 * Real.pi) ^ (-(n : ℝ) / 2) *
      Real.sqrt S.det⁻¹ * Real.exp (-(1 / 2) * dotProduct (x - μ) (S⁻¹ *ᵥ (x - μ))) := rfl

/-- `gaussianVecDensity μ S x` is strictly positive whenever `0 < S.det`. -/
theorem gaussianVecDensity_pos (μ : Fin n → ℝ) {S : Matrix (Fin n) (Fin n) ℝ}
    (hdet : 0 < S.det) (x : Fin n → ℝ) : 0 < gaussianVecDensity μ S x := by
  rw [gaussianVecDensity_apply]
  have hp1 : 0 < (2 * Real.pi) ^ (-(n : ℝ) / 2) := Real.rpow_pos_of_pos Real.two_pi_pos _
  have hp2 : 0 < Real.sqrt S.det⁻¹ := Real.sqrt_pos.mpr (inv_pos.mpr hdet)
  positivity

private lemma partialDeriv_shifted_coord (μ : Fin n → ℝ) (k i : Fin n) (x : Fin n → ℝ) :
    Dynamics.partialDeriv k (fun y : Fin n → ℝ ↦ y i - μ i) x = if k = i then 1 else 0 := by
  rw [Dynamics.partialDeriv_sub k (differentiableAt_apply i x) (differentiableAt_const (μ i)),
    Dynamics.partialDeriv_const, sub_zero]
  by_cases hki : k = i
  · subst hki; rw [Dynamics.partialDeriv_coord_self]; simp
  · rw [Dynamics.partialDeriv_coord_of_ne hki]; simp [hki]

/-- Coordinate partial derivative $\partial_k \pi_{\mu, S}(x) =
-(S^{-1}(x - \mu))_k\,\pi_{\mu, S}(x)$ for symmetric `S`. -/
theorem partialDeriv_gaussianVecDensity {μ : Fin n → ℝ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.IsSymm) (k : Fin n) (x : Fin n → ℝ) : Dynamics.partialDeriv k (gaussianVecDensity μ S) x
      = -(S⁻¹ *ᵥ (x - μ)) k * gaussianVecDensity μ S x := by
  have hSinv : S⁻¹.IsSymm := by rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hS.eq]
  let Q : (Fin n → ℝ) → ℝ := fun y ↦ -(1 / 2) * dotProduct (y - μ) (S⁻¹ *ᵥ (y - μ))
  have hQ_eq : Q = fun y ↦ -(1 / 2) * ∑ i, ∑ j, S⁻¹ i j * ((y i - μ i) * (y j - μ j)) :=
    funext fun y ↦ by dsimp only [Q, dotProduct, Matrix.mulVec, Pi.sub_apply]; congr 1
                      refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.mul_sum]
                      exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hd_coord : ∀ i : Fin n, DifferentiableAt ℝ (fun y : Fin n → ℝ ↦ y i - μ i) x :=
    fun i ↦ (differentiableAt_apply i x).sub_const (μ i)
  have hdQ : DifferentiableAt ℝ Q x := by
    rw [hQ_eq]; exact (DifferentiableAt.fun_sum (u := Finset.univ) fun i _ ↦
      DifferentiableAt.fun_sum (u := Finset.univ) fun j _ ↦
        ((hd_coord i).fun_mul (hd_coord j)).const_mul (S⁻¹ i j)).const_mul (-(1 / 2))
  have hpdQ : Dynamics.partialDeriv k Q x = -(S⁻¹ *ᵥ (x - μ)) k := by
    rw [hQ_eq, Dynamics.partialDeriv_const_mul, Dynamics.partialDeriv_finset_sum Finset.univ k
      fun i _ ↦ DifferentiableAt.fun_sum (u := Finset.univ) fun j _ ↦
        ((hd_coord i).fun_mul (hd_coord j)).const_mul (S⁻¹ i j)]
    have hinner : ∀ i : Fin n, Dynamics.partialDeriv k
          (fun y ↦ ∑ j : Fin n, S⁻¹ i j * ((y i - μ i) * (y j - μ j))) x =
        (if k = i then ∑ j, S⁻¹ i j * (x j - μ j) else 0) + S⁻¹ i k * (x i - μ i) := fun i ↦ by
      rw [Dynamics.partialDeriv_finset_sum Finset.univ k fun j _ ↦
        ((hd_coord i).fun_mul (hd_coord j)).const_mul (S⁻¹ i j)]
      have hterm : ∀ j : Fin n, Dynamics.partialDeriv k
          (fun y ↦ S⁻¹ i j * ((y i - μ i) * (y j - μ j))) x =
          (if k = i then S⁻¹ i j * (x j - μ j) else 0) +
            if k = j then S⁻¹ i j * (x i - μ i) else 0 := fun j ↦ by
        rw [Dynamics.partialDeriv_const_mul, Dynamics.partialDeriv_mul k (hd_coord i) (hd_coord j),
          partialDeriv_shifted_coord, partialDeriv_shifted_coord]; split_ifs <;> ring
      simp_rw [hterm, Finset.sum_add_distrib]; simp only [Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte]; congr 1; by_cases hki : k = i <;> simp [hki]
    simp_rw [hinner, Finset.sum_add_distrib]; simp only [Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]
    rw [show (∑ i, S⁻¹ i k * (x i - μ i)) = ∑ j, S⁻¹ k j * (x j - μ j) from
      Finset.sum_congr rfl fun i _ ↦ by rw [hSinv.apply i k],
      show (S⁻¹ *ᵥ (x - μ)) k = ∑ j, S⁻¹ k j * (x j - μ j) from rfl]; ring
  let c : ℝ := (2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.sqrt S.det⁻¹
  have hg_eq : gaussianVecDensity μ S = fun y ↦ c * (Real.exp ∘ Q) y := rfl
  rw [hg_eq, Dynamics.partialDeriv_const_mul,
    Dynamics.partialDeriv_comp_real k Real.differentiable_exp.differentiableAt hdQ,
    congrFun Real.deriv_exp (Q x), hpdQ]; dsimp only [Function.comp_apply]; ring

/-- Gradient of `gaussianVecDensity μ S` for symmetric `S`. -/
theorem grad_gaussianVecDensity {μ : Fin n → ℝ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.IsSymm) (x : Fin n → ℝ) :
    Dynamics.grad (gaussianVecDensity μ S) x = -gaussianVecDensity μ S x • (S⁻¹ *ᵥ (x - μ)) := by
  ext k; rw [Dynamics.grad_apply, partialDeriv_gaussianVecDensity hS k x, Pi.smul_apply,
    smul_eq_mul]; ring

section KalmanBucyPotential
variable (μ : Fin n → ℝ) (S : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin r) (Fin n) ℝ)
  (R : Matrix (Fin r) (Fin r) ℝ)
/-- Linear potential $\phi_m(x) = \sum_k (x_k - \mu_k)(S C^\top R^{-1})_{km}$ generating the
Kalman–Bucy constant gain matrix `S * Cᵀ * R⁻¹`. -/
noncomputable def kalmanBucyPotential (x : Fin n → ℝ) : Fin r → ℝ :=
  fun m ↦ ∑ k : Fin n, (x k - μ k) * (S * Cᵀ * R⁻¹) k m

theorem kalmanBucyPotential_def (x : Fin n → ℝ) :
    kalmanBucyPotential μ S C R x = fun m ↦ ∑ k, (x k - μ k) * (S * Cᵀ * R⁻¹) k m := rfl

@[simp, grind =] theorem kalmanBucyPotential_apply (x : Fin n → ℝ) (m : Fin r) :
    kalmanBucyPotential μ S C R x m = ∑ k, (x k - μ k) * (S * Cᵀ * R⁻¹) k m := rfl

@[simp] theorem gradGainMatrix_kalmanBucyPotential (x : Fin n → ℝ) :
    gradGainMatrix (kalmanBucyPotential μ S C R) x = S * Cᵀ * R⁻¹ := by
  ext j m; rw [gradGainMatrix_apply, show (fun y ↦ kalmanBucyPotential μ S C R y m) =
      fun y ↦ ∑ k : Fin n, (S * Cᵀ * R⁻¹) k m * (y k - μ k) from funext fun y ↦ by
        rw [kalmanBucyPotential_apply]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _,
    Dynamics.partialDeriv_finset_sum Finset.univ j fun k _ ↦
      ((differentiableAt_apply k x).sub_const (μ k)).const_mul _]
  simp_rw [Dynamics.partialDeriv_const_mul, partialDeriv_shifted_coord, mul_ite, mul_one, mul_zero]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- The Stratonovich gain correction vanishes identically for the Kalman–Bucy gain. -/
theorem stratGainCorrection_kalmanBucy (x : Fin n → ℝ) :
    stratGainCorrection R (gradGainMatrix (kalmanBucyPotential μ S C R)) x = 0 := by
  rw [show gradGainMatrix (kalmanBucyPotential μ S C R) = fun _ ↦ S * Cᵀ * R⁻¹ from
    funext fun y ↦ gradGainMatrix_kalmanBucyPotential μ S C R y]
  exact stratGainCorrection_const R (S * Cᵀ * R⁻¹) x
end KalmanBucyPotential

/-- Closed-form multivariate Kalman–Bucy solution to `IsPoissonFilterGain`. -/
theorem isPoissonFilterGain_kalmanBucy_gaussianVecDensity (μ : Fin n → ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsSymm) (hSdet : IsUnit S.det)
    (C : Matrix (Fin r) (Fin n) ℝ) (R : Matrix (Fin r) (Fin r) ℝ) :
    IsPoissonFilterGain (gaussianVecDensity μ S) (fun x ↦ C *ᵥ x) (C *ᵥ μ) R
      (fun _ ↦ S * Cᵀ * R⁻¹) := by
  intro m x; rw [Dynamics.divergence_def]
  let B : Matrix (Fin n) (Fin r) ℝ := Cᵀ * R⁻¹
  have hterm : ∀ k : Fin n, Dynamics.partialDeriv k
        (fun y ↦ (gaussianVecDensity μ S y • fun j ↦ (S * Cᵀ * R⁻¹) j m) k) x =
      -gaussianVecDensity μ S x * ((S⁻¹ *ᵥ (x - μ)) k * (S * B) k m) := fun k ↦ by
    rw [Matrix.mul_assoc S Cᵀ R⁻¹,
      show (fun y ↦ (gaussianVecDensity μ S y • fun j ↦ (S * B) j m) k) =
        fun y ↦ (S * B) k m * gaussianVecDensity μ S y from funext fun _ ↦ mul_comm _ _,
      Dynamics.partialDeriv_const_mul, partialDeriv_gaussianVecDensity hS k x]; ring
  simp_rw [hterm, ← Finset.mul_sum]; congr 1
  have hSinv_symm : S⁻¹.IsSymm := by rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hS.eq]
  have hcancelS : (∑ k : Fin n, (S⁻¹ *ᵥ (x - μ)) k * (S * B) k m) =
      ∑ i : Fin n, (x i - μ i) * B i m := by
    calc _ = ∑ k : Fin n, ∑ i : Fin n, ∑ l : Fin n,
            ((x i - μ i) * B l m) * (S⁻¹ i k * S k l) := Finset.sum_congr rfl fun k _ ↦ by
          rw [show (S⁻¹ *ᵥ (x - μ)) k = ∑ i : Fin n, S⁻¹ k i * (x i - μ i) from rfl,
            Matrix.mul_apply, Finset.sum_mul]
          refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by rw [hSinv_symm.apply k _]; ring
      _ = ∑ i : Fin n, ∑ l : Fin n, ((x i - μ i) * B l m) * ∑ k : Fin n, S⁻¹ i k * S k l := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
      _ = _ := Finset.sum_congr rfl fun i _ ↦ sum_mul_matrix_mul_eq_one
          (Matrix.nonsing_inv_mul S hSdet) (fun l ↦ (x i - μ i) * B l m) i
  rw [hcancelS]
  calc (∑ i : Fin n, (x i - μ i) * B i m)
      = ∑ s : Fin r, ∑ i : Fin n, (C s i * (x i - μ i)) * R⁻¹ s m := by
        rw [← Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [B]; rw [Matrix.mul_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [Matrix.transpose_apply]; ring
    _ = _ := Finset.sum_congr rfl fun s _ ↦ by
        rw [← Finset.sum_mul, show (C *ᵥ x) s - (C *ᵥ μ) s = ∑ i : Fin n, C s i * (x i - μ i)
          from by dsimp only [Matrix.mulVec, dotProduct]; rw [← Finset.sum_sub_distrib]
                  exact Finset.sum_congr rfl fun _ _ ↦ (mul_sub _ _ _).symm]

/-- Positive-definite Kalman–Bucy specialization: `0 < gaussianVecDensity μ S x`,
`gradGainMatrix (kalmanBucyPotential μ S C R)` solves `IsPoissonFilterGain`, and `q = 0`. -/
theorem isPoissonFilterGain_kalmanBucy_of_posDef (μ : Fin n → ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) (C : Matrix (Fin r) (Fin n) ℝ)
    (R : Matrix (Fin r) (Fin r) ℝ) : (∀ x, 0 < gaussianVecDensity μ S x) ∧
      IsPoissonFilterGain (gaussianVecDensity μ S) (fun x ↦ C *ᵥ x) (C *ᵥ μ) R
        (gradGainMatrix (kalmanBucyPotential μ S C R)) ∧
      (∀ x, stratGainCorrection R (gradGainMatrix (kalmanBucyPotential μ S C R)) x = 0) := by
  have hSymm : S.IsSymm := by
    rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hS.isHermitian
  refine ⟨gaussianVecDensity_pos μ hS.det_pos, ?_, stratGainCorrection_kalmanBucy μ S C R⟩
  rw [show gradGainMatrix (kalmanBucyPotential μ S C R) = fun _ ↦ S * Cᵀ * R⁻¹ from
    funext fun y ↦ gradGainMatrix_kalmanBucyPotential μ S C R y]
  exact isPoissonFilterGain_kalmanBucy_gaussianVecDensity μ hSymm
    (isUnit_iff_ne_zero.mpr hS.det_pos.ne') C R

/-! ### 5. Nonlinear-sensor standard Gaussian Poisson potential and 2D directional separation -/

/-- Standard Gaussian density $\pi_0(x) = (2\pi)^{-n/2} \exp\bigl(-\frac{1}{2}\sum_k x_k^2\bigr)$
on `Fin n → ℝ`. -/
noncomputable def stdGaussianDensityVec (x : Fin n → ℝ) : ℝ :=
  (2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-(1 / 2) * ∑ k : Fin n, (x k) ^ 2)

theorem stdGaussianDensityVec_def : stdGaussianDensityVec (n := n) =
    fun x ↦ (2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-(1 / 2) * ∑ k : Fin n, (x k) ^ 2) := rfl

@[simp, grind =] theorem stdGaussianDensityVec_apply (x : Fin n → ℝ) : stdGaussianDensityVec x =
    (2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-(1 / 2) * ∑ k : Fin n, (x k) ^ 2) := rfl

/-- `stdGaussianDensityVec` coincides with `gaussianVecDensity 0 1`. -/
theorem stdGaussianDensityVec_eq_gaussianVecDensity (x : Fin n → ℝ) :
    stdGaussianDensityVec x = gaussianVecDensity 0 (1 : Matrix (Fin n) (Fin n) ℝ) x := by
  rw [stdGaussianDensityVec_apply, gaussianVecDensity_apply, Matrix.det_one, inv_one, Real.sqrt_one,
    mul_one, inv_one, sub_zero, Matrix.one_mulVec]; simp only [dotProduct, sq]

/-- `stdGaussianDensityVec x` is strictly positive for all `x`. -/
theorem stdGaussianDensityVec_pos (x : Fin n → ℝ) : 0 < stdGaussianDensityVec x := by
  rw [stdGaussianDensityVec_eq_gaussianVecDensity]; exact gaussianVecDensity_pos 0 (by simp) x

/-- Partial derivative $\partial_k \pi_0(x) = -x_k\,\pi_0(x)$ of `stdGaussianDensityVec`. -/
theorem partialDeriv_stdGaussianDensityVec (k : Fin n) (x : Fin n → ℝ) :
    Dynamics.partialDeriv k stdGaussianDensityVec x = -x k * stdGaussianDensityVec x := by
  rw [show (stdGaussianDensityVec : (Fin n → ℝ) → ℝ) = gaussianVecDensity 0 1 from
    funext stdGaussianDensityVec_eq_gaussianVecDensity,
    partialDeriv_gaussianVecDensity Matrix.isSymm_one k x, inv_one, sub_zero, Matrix.one_mulVec]

private lemma stdGaussianDensityVec_eq_prod_gaussianPDFReal (x : Fin n → ℝ) :
    stdGaussianDensityVec x = ∏ k : Fin n, gaussianPDFReal 0 1 (x k) := by
  have hfactor : ∀ t : ℝ, gaussianPDFReal 0 1 t =
      (2 * Real.pi) ^ (-(1 / 2 : ℝ)) * Real.exp (-(1 / 2) * t ^ 2) := fun t ↦ by
    rw [gaussianPDFReal_def]; simp only [NNReal.coe_one, mul_one, sub_zero]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg Real.two_pi_pos.le]; congr 2; ring
  simp_rw [hfactor]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum, ← Finset.mul_sum, ← Real.rpow_natCast ((2 * Real.pi) ^ (-(1 / 2 : ℝ))) n,
    ← Real.rpow_mul Real.two_pi_pos.le, stdGaussianDensityVec_apply]; congr 2; ring

private lemma integrable_sq_mul_gaussianPDFReal :
    Integrable (fun t : ℝ ↦ t ^ 2 * gaussianPDFReal 0 1 t) := by
  refine ((integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (-1 : ℝ) < 2)).const_mul (Real.sqrt (2 * Real.pi))⁻¹).congr
    (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only; rw [gaussianPDFReal_def, Real.rpow_two]; simp only [NNReal.coe_one, mul_one, sub_zero]
  rw [show -(t ^ 2) / 2 = -(1 / 2) * t ^ 2 by ring]; ring

private lemma integral_sq_mul_gaussianPDFReal : ∫ t : ℝ, t ^ 2 * gaussianPDFReal 0 1 t = 1 := by
  have hv := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal,
    integral_gaussianReal_eq_integral_smul one_ne_zero] at hv
  simpa only [sub_zero, smul_eq_mul, mul_comm (gaussianPDFReal 0 1 _), NNReal.coe_one] using hv

/-- The standard multivariate Gaussian density integrates to $1$ on `Fin n → ℝ`. -/
theorem integral_stdGaussianDensityVec_eq_one (n : ℕ) :
    ∫ x : Fin n → ℝ, stdGaussianDensityVec x = 1 := by
  simp_rw [stdGaussianDensityVec_eq_prod_gaussianPDFReal]
  rw [MeasureTheory.integral_fintype_prod_volume_eq_prod (fun _ : Fin n ↦ gaussianPDFReal 0 1)]
  exact Finset.prod_eq_one fun _ _ ↦ integral_gaussianPDFReal_eq_one 0 one_ne_zero

private lemma integrable_and_integral_coord_mul_stdGaussian (k : Fin n) (ψ : ℝ → ℝ)
    (hψ : Integrable (fun t : ℝ ↦ ψ t * gaussianPDFReal 0 1 t)) :
    Integrable (fun x : Fin n → ℝ ↦ ψ (x k) * stdGaussianDensityVec x) ∧
      ∫ x : Fin n → ℝ, ψ (x k) * stdGaussianDensityVec x = ∫ t, ψ t * gaussianPDFReal 0 1 t := by
  classical
  let fk : Fin n → ℝ → ℝ := fun i t ↦
    if i = k then ψ t * gaussianPDFReal 0 1 t else gaussianPDFReal 0 1 t
  have hprod : (fun x : Fin n → ℝ ↦ ψ (x k) * stdGaussianDensityVec x) =
      fun x ↦ ∏ i : Fin n, fk i (x i) := funext fun x ↦ by
    have hite : (∏ i : Fin n, if i = k then ψ (x i) else 1) = ψ (x k) := by simp
    rw [stdGaussianDensityVec_eq_prod_gaussianPDFReal, ← hite, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun _ _ ↦ by dsimp only [fk]; split_ifs <;> ring
  refine ⟨?_, ?_⟩
  · rw [hprod, MeasureTheory.volume_pi]
    refine MeasureTheory.Integrable.fintype_prod_dep (𝕜 := ℝ) (E := fun _ : Fin n ↦ ℝ)
      (μ := fun _ ↦ volume) (f := fk) fun i ↦ ?_
    dsimp only [fk]; by_cases hik : i = k <;> simp [hik, hψ, integrable_gaussianPDFReal 0 1]
  · rw [hprod, MeasureTheory.integral_fintype_prod_volume_eq_prod fk, Finset.prod_eq_single k]
    · simp [fk]
    · intro i _ hik; simp [fk, hik, integral_gaussianPDFReal_eq_one 0 one_ne_zero]
    · intro hk; exact absurd (Finset.mem_univ k) hk

/-- Quadratic-sensor Poisson potential
$\phi_{a, R}(x) = \frac{1}{2R}\sum_{k=1}^n a_k (x_k^2 - 1)$ on `Fin n → ℝ`. -/
noncomputable def quadSensorPotential (a : Fin n → ℝ) (R : ℝ) (x : Fin n → ℝ) : ℝ :=
  (1 / (2 * R)) * ∑ k : Fin n, a k * ((x k) ^ 2 - 1)

theorem quadSensorPotential_def (a : Fin n → ℝ) (R : ℝ) :
    quadSensorPotential a R = fun x ↦ (1 / (2 * R)) * ∑ k : Fin n, a k * ((x k) ^ 2 - 1) := rfl

@[simp, grind =] theorem quadSensorPotential_apply (a : Fin n → ℝ) (R : ℝ) (x : Fin n → ℝ) :
    quadSensorPotential a R x = (1 / (2 * R)) * ∑ k : Fin n, a k * ((x k) ^ 2 - 1) := rfl

/-- The coordinate gradient of `quadSensorPotential a R` is $K_k(x) = \frac{a_k}{R} x_k$. -/
theorem grad_quadSensorPotential (a : Fin n → ℝ) (R : ℝ) (x : Fin n → ℝ) :
    Dynamics.grad (quadSensorPotential a R) x = fun k ↦ (a k / R) * x k := by
  ext j
  have hd_sq : ∀ k : Fin n, DifferentiableAt ℝ (fun y : Fin n → ℝ ↦ (y k) ^ 2) x := fun k ↦ by
    rw [show (fun y : Fin n → ℝ ↦ (y k) ^ 2) = fun y ↦ y k * y k from funext fun y ↦ sq (y k)]
    exact (differentiableAt_apply k x).fun_mul (differentiableAt_apply k x)
  rw [Dynamics.grad_apply, quadSensorPotential_def, Dynamics.partialDeriv_const_mul,
    Dynamics.partialDeriv_finset_sum Finset.univ j fun k _ ↦
      ((hd_sq k).sub_const 1).const_mul (a k)]
  have hterm : ∀ k : Fin n, Dynamics.partialDeriv j (fun y : Fin n → ℝ ↦ a k * ((y k) ^ 2 - 1)) x =
      if j = k then 2 * a k * x k else 0 := fun k ↦ by
    rw [Dynamics.partialDeriv_const_mul,
      Dynamics.partialDeriv_sub j (hd_sq k) (differentiableAt_const 1),
      Dynamics.partialDeriv_const, sub_zero, show (fun y : Fin n → ℝ ↦ (y k) ^ 2) =
        fun y ↦ y k * y k from funext fun y ↦ sq (y k),
      Dynamics.partialDeriv_mul j (differentiableAt_apply k x) (differentiableAt_apply k x)]
    by_cases hjk : j = k
    · subst hjk; rw [Dynamics.partialDeriv_coord_self]; simp only [↓reduceIte]; ring
    · rw [Dynamics.partialDeriv_coord_of_ne hjk]; simp [hjk]
  simp_rw [hterm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, one_div, mul_inv]; ring

/-- Expectation $\int_{\mathbb{R}^n} (\sum_k a_k x_k^2)\,\pi_0(x)\,dx = \sum_k a_k$. -/
theorem integral_quadSensor_stdGaussian (a : Fin n → ℝ) :
    ∫ x : Fin n → ℝ, (∑ k : Fin n, a k * (x k) ^ 2) * stdGaussianDensityVec x = ∑ k, a k := by
  have hk := fun k : Fin n ↦ integrable_and_integral_coord_mul_stdGaussian k
    (fun t ↦ t ^ 2) integrable_sq_mul_gaussianPDFReal
  rw [show (fun x : Fin n → ℝ ↦ (∑ k : Fin n, a k * (x k) ^ 2) * stdGaussianDensityVec x) =
      fun x ↦ ∑ k : Fin n, a k * ((x k) ^ 2 * stdGaussianDensityVec x) from funext fun x ↦ by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _,
    integral_finsetSum Finset.univ fun k _ ↦ (hk k).1.const_mul (a k)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul, (hk k).2, integral_sq_mul_gaussianPDFReal, mul_one]

/-- Zero-mean normalization $\int_{\mathbb{R}^n} \phi_{a, R}(x)\,\pi_0(x)\,dx = 0$. -/
theorem integral_quadSensorPotential_mul_stdGaussian (a : Fin n → ℝ) (R : ℝ) :
    ∫ x : Fin n → ℝ, quadSensorPotential a R x * stdGaussianDensityVec x = 0 := by
  have hint_1d : Integrable (fun t : ℝ ↦ (t ^ 2 - 1) * gaussianPDFReal 0 1 t) := by
    rw [show (fun t : ℝ ↦ (t ^ 2 - 1) * gaussianPDFReal 0 1 t) =
      fun t ↦ t ^ 2 * gaussianPDFReal 0 1 t - gaussianPDFReal 0 1 t from funext fun _ ↦ by ring]
    exact integrable_sq_mul_gaussianPDFReal.sub (integrable_gaussianPDFReal 0 1)
  have hint_eq0 : ∫ t : ℝ, (t ^ 2 - 1) * gaussianPDFReal 0 1 t = 0 := by
    rw [show (fun t : ℝ ↦ (t ^ 2 - 1) * gaussianPDFReal 0 1 t) =
        fun t ↦ t ^ 2 * gaussianPDFReal 0 1 t - gaussianPDFReal 0 1 t from funext fun _ ↦ by ring,
      integral_sub integrable_sq_mul_gaussianPDFReal (integrable_gaussianPDFReal 0 1),
      integral_sq_mul_gaussianPDFReal, integral_gaussianPDFReal_eq_one 0 one_ne_zero, sub_self]
  have hk := fun k : Fin n ↦
    integrable_and_integral_coord_mul_stdGaussian k (fun t ↦ t ^ 2 - 1) hint_1d
  rw [show (fun x : Fin n → ℝ ↦ quadSensorPotential a R x * stdGaussianDensityVec x) =
      fun x ↦ ∑ k : Fin n, (a k / (2 * R)) * (((x k) ^ 2 - 1) * stdGaussianDensityVec x) from
        funext fun x ↦ by
          rw [quadSensorPotential_apply, mul_assoc, Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    integral_finsetSum Finset.univ fun k _ ↦ (hk k).1.const_mul _]
  exact Finset.sum_eq_zero fun k _ ↦ by rw [integral_const_mul, (hk k).2, hint_eq0, mul_zero]

/-- `quadSensorPotential a R` satisfies `IsScalarPoissonPotential` for `stdGaussianDensityVec`,
diagonal quadratic sensor $h(x) = \sum_k a_k x_k^2$, and conditional mean $\hat{h} = \sum_k a_k$. -/
theorem isScalarPoissonPotential_quadSensor_stdGaussian (a : Fin n → ℝ) (R : ℝ) :
    IsScalarPoissonPotential stdGaussianDensityVec
      (fun x ↦ ∑ k : Fin n, a k * (x k) ^ 2) (∑ k : Fin n, a k) R (quadSensorPotential a R) := by
  refine ⟨fun x ↦ ?_, integral_quadSensorPotential_mul_stdGaussian a R⟩
  have hdiff_π : DifferentiableAt ℝ stdGaussianDensityVec x := by
    rw [stdGaussianDensityVec_def]
    exact (((DifferentiableAt.fun_sum (u := Finset.univ) fun k _ ↦ by
      rw [show (fun y : Fin n → ℝ ↦ (y k) ^ 2) = fun y ↦ y k * y k from funext fun y ↦ sq (y k)]
      exact (differentiableAt_apply k x).fun_mul (differentiableAt_apply k x)).const_mul
      (-(1 / 2))).exp).const_mul _
  rw [Dynamics.divergence_def]
  have hterm : ∀ k : Fin n, Dynamics.partialDeriv k
        (fun y ↦ (stdGaussianDensityVec y • Dynamics.grad (quadSensorPotential a R) y) k) x =
      (-(a k * (x k) ^ 2 - a k)) * (stdGaussianDensityVec x / R) := fun k ↦ by
    rw [show (fun y ↦ (stdGaussianDensityVec y • Dynamics.grad (quadSensorPotential a R) y) k) =
        fun y ↦ (a k / R) * (stdGaussianDensityVec y * y k) from funext fun y ↦ by
          rw [Pi.smul_apply, smul_eq_mul, grad_quadSensorPotential]; ring,
      Dynamics.partialDeriv_const_mul,
      Dynamics.partialDeriv_mul k hdiff_π (differentiableAt_apply k x),
      partialDeriv_stdGaussianDensityVec, Dynamics.partialDeriv_coord_self]; ring
  simp_rw [hterm]
  rw [← Finset.sum_mul, Finset.sum_neg_distrib, Finset.sum_sub_distrib]; ring

private lemma vecDirectionalDeriv_grad_quadSensorPotential (a : Fin n → ℝ) (R : ℝ)
    (x : Fin n → ℝ) (j : Fin n) : vecDirectionalDeriv (Dynamics.grad (quadSensorPotential a R))
      (Dynamics.grad (quadSensorPotential a R)) x j = (a j / R) ^ 2 * x j := by
  rw [vecDirectionalDeriv_apply]
  have hterm : ∀ k : Fin n, Dynamics.grad (quadSensorPotential a R) x k *
        Dynamics.partialDeriv k (fun y ↦ Dynamics.grad (quadSensorPotential a R) y j) x =
      if k = j then (a j / R) ^ 2 * x j else 0 := fun k ↦ by
    rw [grad_quadSensorPotential, show (fun y ↦ Dynamics.grad (quadSensorPotential a R) y j) =
        fun y ↦ (a j / R) * y j from funext fun y ↦ congrFun (grad_quadSensorPotential a R y) j,
      Dynamics.partialDeriv_const_mul]
    by_cases hkj : k = j
    · subst hkj; rw [Dynamics.partialDeriv_coord_self]; simp only [↓reduceIte]; ring
    · rw [Dynamics.partialDeriv_coord_of_ne hkj]; simp [hkj]
  simp_rw [hterm]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Scalar Stratonovich correction $q^{\mathrm{sc}}_j(x) = \frac{a_j^2}{2R} x_j$ when `R ≠ 0`. -/
theorem scalarStratGainCorrection_quadSensor (a : Fin n → ℝ) {R : ℝ} (hR : R ≠ 0)
    (x : Fin n → ℝ) (j : Fin n) :
    scalarStratGainCorrection R (Dynamics.grad (quadSensorPotential a R)) x j =
      (a j ^ 2 / (2 * R)) * x j := by
  change (R / 2) * vecDirectionalDeriv _ _ x j = _
  rw [vecDirectionalDeriv_grad_quadSensorPotential]; field_simp [hR]

/-- Strict positivity of `scalarStratGainCorrection` at `Pi.single k 1` for `0 < R, a k ≠ 0`. -/
theorem scalarStratGainCorrection_quadSensor_pos {a : Fin n → ℝ} {R : ℝ}
    (hR : 0 < R) {k : Fin n} (hak : a k ≠ 0) :
    0 < scalarStratGainCorrection R (Dynamics.grad (quadSensorPotential a R))
      (Pi.single k 1) k := by
  rw [scalarStratGainCorrection_quadSensor a hR.ne' (Pi.single k 1) k, Pi.single_eq_same, mul_one]
  exact div_pos (sq_pos_of_ne_zero hak) (mul_pos two_pos hR)

/-- Non-vanishing of `scalarStratGainCorrection` whenever `0 < R` and some `a k ≠ 0`. -/
theorem scalarStratGainCorrection_quadSensor_ne_zero {a : Fin n → ℝ} {R : ℝ}
    (hR : 0 < R) {k : Fin n} (hak : a k ≠ 0) :
    scalarStratGainCorrection R (Dynamics.grad (quadSensorPotential a R)) ≠ 0 := fun h0 ↦ by
  have hpos := scalarStratGainCorrection_quadSensor_pos hR hak
  rw [h0, Pi.zero_apply, Pi.zero_apply] at hpos; exact lt_irrefl 0 hpos

/-- In dimension $n = 1$, `(V · ∇) V` coincides identically with `(div V) • V`. -/
theorem vecDirectionalDeriv_self_fin_one (V : (Fin 1 → ℝ) → (Fin 1 → ℝ)) (x : Fin 1 → ℝ) :
    vecDirectionalDeriv V V x = Dynamics.divergence V x • V x := by
  ext j; fin_cases j
  rw [vecDirectionalDeriv_apply, Dynamics.divergence_def, Fin.sum_univ_one, Fin.sum_univ_one,
    Pi.smul_apply, smul_eq_mul]; dsimp; ring

/-- Exact 2D discrepancy $((K \cdot \nabla)K)_j(x) - (\mathrm{div}\,K)(x)\,K_j(x) =
-\frac{a_0 a_1}{R^2} x_j$ for `K = grad (quadSensorPotential a R)`. -/
theorem vecDirectionalDeriv_quadSensor_sub_divergence_smul_fin_two
    (a : Fin 2 → ℝ) (R : ℝ) (x : Fin 2 → ℝ) (j : Fin 2) :
    vecDirectionalDeriv (Dynamics.grad (quadSensorPotential a R))
        (Dynamics.grad (quadSensorPotential a R)) x j -
      (Dynamics.divergence (Dynamics.grad (quadSensorPotential a R)) x •
        Dynamics.grad (quadSensorPotential a R) x) j = -(a 0 * a 1 / R ^ 2) * x j := by
  have hdiv : Dynamics.divergence (Dynamics.grad (quadSensorPotential a R)) x =
      a 0 / R + a 1 / R := by
    rw [Dynamics.divergence_def, Fin.sum_univ_two]
    have hp : ∀ k : Fin 2,
        Dynamics.partialDeriv k (fun y ↦ Dynamics.grad (quadSensorPotential a R) y k) x =
          a k / R := fun k ↦ by
      rw [show (fun y ↦ Dynamics.grad (quadSensorPotential a R) y k) = fun y ↦ (a k / R) * y k
        from funext fun y ↦ congrFun (grad_quadSensorPotential a R y) k,
        Dynamics.partialDeriv_const_mul, Dynamics.partialDeriv_coord_self, mul_one]
    rw [hp 0, hp 1]
  rw [vecDirectionalDeriv_grad_quadSensorPotential, hdiv, Pi.smul_apply, smul_eq_mul,
    grad_quadSensorPotential]
  rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl <;> simp only [div_eq_mul_inv, sq] <;> ring

/-- 2D separation witness: whenever `a 0 ≠ 0`, `a 1 ≠ 0`, and `R ≠ 0`, `(K · ∇) K ≠ (div K) • K`. -/
theorem vecDirectionalDeriv_quadSensor_ne_divergence_smul_fin_two
    {a : Fin 2 → ℝ} {R : ℝ} (ha0 : a 0 ≠ 0) (ha1 : a 1 ≠ 0) (hR : R ≠ 0) :
    vecDirectionalDeriv (Dynamics.grad (quadSensorPotential a R))
      (Dynamics.grad (quadSensorPotential a R)) ≠
      fun x ↦ Dynamics.divergence (Dynamics.grad (quadSensorPotential a R)) x •
        Dynamics.grad (quadSensorPotential a R) x := fun heq ↦ by
  have h0 := vecDirectionalDeriv_quadSensor_sub_divergence_smul_fin_two a R (fun _ ↦ 1) 0
  rw [congrFun (congrFun heq (fun _ ↦ 1)) 0, sub_self, mul_one, eq_comm, neg_eq_zero,
    div_eq_zero_iff] at h0
  exact h0.elim (mul_ne_zero ha0 ha1) (pow_ne_zero 2 hR)

/-- For `a 0 ≠ 0, a 1 ≠ 0, R ≠ 0`, `2 • q_sc ≠ fun x ↦ (R * div K x) • K x` on `Fin 2 → ℝ`. -/
theorem two_smul_scalarStratGainCorrection_quadSensor_ne_divergence_smul_fin_two
    {a : Fin 2 → ℝ} {R : ℝ} (ha0 : a 0 ≠ 0) (ha1 : a 1 ≠ 0) (hR : R ≠ 0) :
    (fun x ↦ (2 : ℝ) • scalarStratGainCorrection R (Dynamics.grad (quadSensorPotential a R)) x) ≠
      fun x ↦ (R * Dynamics.divergence (Dynamics.grad (quadSensorPotential a R)) x) •
        Dynamics.grad (quadSensorPotential a R) x := fun heq ↦
  vecDirectionalDeriv_quadSensor_ne_divergence_smul_fin_two ha0 ha1 hR <| funext fun x ↦ funext
    fun j ↦ mul_left_cancel₀ hR <| by
      have hx := congrFun (congrFun heq x) j
      simp only [Pi.smul_apply, smul_eq_mul, scalarStratGainCorrection_apply,
        vecDirectionalDeriv_apply] at hx ⊢; linarith

/-- Anisotropic non-collinearity in dimension $n = 2$: when `a 0 ≠ 0`, `a 1 ≠ 0`, `a 0 ≠ a 1`,
and `R ≠ 0`, `(K · ∇) K` at `(1, 1)` is not a scalar multiple of `K(1, 1)` for any scalar `c`. -/
theorem vecDirectionalDeriv_quadSensor_not_collinear_fin_two
    {a : Fin 2 → ℝ} {R : ℝ} (ha0 : a 0 ≠ 0) (ha1 : a 1 ≠ 0) (ha01 : a 0 ≠ a 1) (hR : R ≠ 0)
    (c : ℝ) : vecDirectionalDeriv (Dynamics.grad (quadSensorPotential a R))
      (Dynamics.grad (quadSensorPotential a R)) (fun _ ↦ 1) ≠
      c • Dynamics.grad (quadSensorPotential a R) (fun _ ↦ 1) := fun hcol ↦ by
  have heval : ∀ j : Fin 2, (a j / R) ^ 2 = c * (a j / R) := fun j ↦ by
    have hj := congrFun hcol j
    rw [vecDirectionalDeriv_grad_quadSensorPotential, Pi.smul_apply, smul_eq_mul,
      grad_quadSensorPotential] at hj
    simpa only [mul_one] using hj
  have hc0 : a 0 / R = c := mul_right_cancel₀ (div_ne_zero ha0 hR) (by rw [← sq, heval 0])
  have hc1 : a 1 / R = c := mul_right_cancel₀ (div_ne_zero ha1 hR) (by rw [← sq, heval 1])
  exact ha01 ((div_left_inj₀ hR).mp (hc0.trans hc1.symm))
end GaussianAndKalmanBucy

end ProbabilityTheory
