module

public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Defs
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Spatial Mollification, Covariance Stress Tensor, and Calibrated Energy for 3D Navier–Stokes

Foundational horizontal/vertical velocity decomposition, spatial mollification kernels and
convolution, the $2 \times 2$ horizontal Reynolds commutator and covariance stress tensor,
unresolved horizontal variance, and selected-time covariance-calibrated energy functionals
on $\mathbb{R}^3$ and $\mathbb{R}^3 \times \mathbb{R}$. All theorems are proved under
standard Lean axioms.

## Main declarations
* `Vec2`, `horizPart`, `vertPart`, `embedHoriz`, `norm_horizPart_sq_add_vertPart_sq`,
  `norm_horizPart_le`, `norm_embedHoriz`
* `IsSpatialMollifierKernel`, `scaledMollifierKernel`, `isSpatialMollifierKernel_scaled`,
  `kernelMollify`, `spacetimeSpatialMollify`
* `reynoldsCommutator`, `covarianceStress`, `unresolvedVariance`,
  `spacetimeCovarianceStress`, `spacetimeUnresolvedVariance`
* `covarianceStress_quadForm_eq`, `covarianceStress_quadForm_nonneg`,
  `covarianceStress_posSemidef`, `unresolvedVariance_eq_half_mollify_norm_sq_sub`,
  `unresolvedVariance_nonneg`
* `selectedTimeEnergy`, `selectedTimeEnergy_nonneg`, `half_l2_le_selectedTimeEnergy`,
  `selectedTimeEnergy_self`, `selectedTimeEnergy_mono_kappa`

## Source correspondence
* `ns-cov:overview` — module scope and horizontal/vertical conventions.
* `ns-cov:decomp` — `Vec2`, `horizPart`, `vertPart`, `embedHoriz`.
* `ns-cov:pythagoras` — `norm_horizPart_sq_add_vertPart_sq`, `norm_horizPart_le`,
  `horizPart_embedHoriz`, `vertPart_embedHoriz`, `embedHoriz_horizPart_of_vert_eq_zero`,
  `norm_embedHoriz`.
* `ns-cov:mollifier` — `IsSpatialMollifierKernel`, `scaledMollifierKernel`,
  `kernelMollify`, `spacetimeSpatialMollify`.
* `ns-cov:mollifier-props` — `isSpatialMollifierKernel_scaled`, `kernelMollify_const`,
  `kernelMollify_add`, `kernelMollify_smul`, `kernelMollify_nonneg`, `kernelMollify_mono`.
* `ns-cov:stress` — `reynoldsCommutator`, `covarianceStress`, `unresolvedVariance`,
  `spacetimeCovarianceStress`, `spacetimeUnresolvedVariance`.
* `ns-cov:pos-semidef` — `covarianceStress_quadForm_eq`, `covarianceStress_quadForm_nonneg`,
  `covarianceStress_posSemidef`.
* `ns-cov:unresolved-var` — `unresolvedVariance_eq_half_mollify_norm_sq_sub`,
  `unresolvedVariance_nonneg`.
* `ns-cov:energy` — `selectedTimeEnergy`.
* `ns-cov:energy-props` — `selectedTimeEnergy_nonneg`, `half_l2_le_selectedTimeEnergy`,
  `selectedTimeEnergy_self`, `selectedTimeEnergy_mono_kappa`.
-/

public section

noncomputable section

namespace IncompressibleNavierStokes

open MeasureTheory Set

/-! ### Horizontal and vertical decomposition of three-dimensional velocity vectors -/

/-- Two-dimensional horizontal Euclidean space $\mathbb{R}^2$ with the $L^2$ norm. -/
abbrev Vec2 : Type := EuclideanSpace ℝ (Fin 2)

/-- Horizontal projection $v \mapsto (v_1, v_2)$ from $\mathbb{R}^3$ to $\mathbb{R}^2$. -/
def horizPart (v : Vec3) : Vec2 :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ v i.castSucc)

theorem horizPart_def :
    horizPart = fun v : Vec3 ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ v i.castSucc) := by rfl

@[simp] theorem horizPart_apply (v : Vec3) (i : Fin 2) : horizPart v i = v i.castSucc := by rfl

@[simp] theorem horizPart_zero : horizPart 0 = 0 := by
  ext i
  simp

@[simp] theorem horizPart_add (v w : Vec3) : horizPart (v + w) = horizPart v + horizPart w := by
  ext i
  simp

@[simp] theorem horizPart_sub (v w : Vec3) : horizPart (v - w) = horizPart v - horizPart w := by
  ext i
  simp

@[simp] theorem horizPart_smul (c : ℝ) (v : Vec3) : horizPart (c • v) = c • horizPart v := by
  ext i
  simp

/-- Vertical component $v \mapsto v_3$ of a vector in $\mathbb{R}^3$. -/
def vertPart (v : Vec3) : ℝ := v 2

theorem vertPart_def : vertPart = fun v : Vec3 ↦ v 2 := by rfl

theorem vertPart_apply (v : Vec3) : vertPart v = v 2 := by rfl

@[simp] theorem vertPart_zero : vertPart 0 = 0 := by rfl

@[simp] theorem vertPart_add (v w : Vec3) : vertPart (v + w) = vertPart v + vertPart w := by rfl

@[simp] theorem vertPart_sub (v w : Vec3) : vertPart (v - w) = vertPart v - vertPart w := by rfl

@[simp] theorem vertPart_smul (c : ℝ) (v : Vec3) : vertPart (c • v) = c * vertPart v := by rfl

/-- Pythagorean decomposition $\|v_h\|^2 + v_3^2 = \|v\|^2$ on $\mathbb{R}^3$. -/
theorem norm_horizPart_sq_add_vertPart_sq (v : Vec3) :
    ‖horizPart v‖ ^ 2 + (vertPart v) ^ 2 = ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_three]
  simp only [horizPart_apply, vertPart_apply, Real.norm_eq_abs, sq_abs, Fin.castSucc_zero,
    Fin.castSucc_one]

/-- The horizontal projection is $1$-Lipschitz: $\|v_h\| \le \|v\|$. -/
theorem norm_horizPart_le (v : Vec3) : ‖horizPart v‖ ≤ ‖v‖ := by
  have hsq : ‖horizPart v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [← norm_horizPart_sq_add_vertPart_sq v]
    exact le_add_of_nonneg_right (sq_nonneg (vertPart v))
  nlinarith [norm_nonneg (horizPart v), norm_nonneg v]

/-- Canonical horizontal embedding $(v_1, v_2) \mapsto (v_1, v_2, 0)$ into $\mathbb{R}^3$. -/
def embedHoriz (vh : Vec2) : Vec3 :=
  WithLp.toLp 2 ![vh 0, vh 1, 0]

theorem embedHoriz_def :
    embedHoriz = fun vh : Vec2 ↦ WithLp.toLp 2 ![vh 0, vh 1, 0] := by rfl

@[simp] theorem embedHoriz_apply (vh : Vec2) (i : Fin 3) :
    embedHoriz vh i = ![vh 0, vh 1, 0] i := by rfl

@[simp] theorem horizPart_embedHoriz (vh : Vec2) : horizPart (embedHoriz vh) = vh := by
  ext i
  fin_cases i <;> simp

@[simp] theorem vertPart_embedHoriz (vh : Vec2) : vertPart (embedHoriz vh) = 0 := by rfl

/-- A vector in $\mathbb{R}^3$ with vanishing vertical component equals the horizontal embedding
of its horizontal projection. -/
theorem embedHoriz_horizPart_of_vert_eq_zero {v : Vec3} (hv : vertPart v = 0) :
    embedHoriz (horizPart v) = v := by
  ext i
  fin_cases i
  · simp
  · simp
  · simpa [vertPart_apply] using hv.symm

/-- The horizontal embedding is an isometry: $\|(v_h, 0)\| = \|v_h\|$. -/
@[simp] theorem norm_embedHoriz (vh : Vec2) : ‖embedHoriz vh‖ = ‖vh‖ := by
  have hsq : ‖embedHoriz vh‖ ^ 2 = ‖vh‖ ^ 2 := by
    have h := norm_horizPart_sq_add_vertPart_sq (embedHoriz vh)
    simpa using h.symm
  nlinarith [norm_nonneg (embedHoriz vh), norm_nonneg vh]

/-! ### Spatial mollifier kernels and convolution -/

/-- Predicate asserting that $K : \mathbb{R}^3 \to \mathbb{R}$ is a nonnegative normalized
integrable spatial mollifier kernel. -/
def IsSpatialMollifierKernel (K : Vec3 → ℝ) : Prop :=
  AEStronglyMeasurable K volume ∧ (∀ x, 0 ≤ K x) ∧ Integrable K volume ∧ (∫ x, K x = 1)

theorem isSpatialMollifierKernel_def :
    IsSpatialMollifierKernel = fun K : Vec3 → ℝ ↦
      AEStronglyMeasurable K volume ∧ (∀ x, 0 ≤ K x) ∧ Integrable K volume ∧
        (∫ x, K x = 1) := by rfl

@[simp] theorem isSpatialMollifierKernel_iff {K : Vec3 → ℝ} :
    IsSpatialMollifierKernel K ↔
      AEStronglyMeasurable K volume ∧ (∀ x, 0 ≤ K x) ∧ Integrable K volume ∧
        (∫ x, K x = 1) := by rfl

/-- Rescaled spatial mollifier kernel $K_\ell(x) = \ell^{-3} K(\ell^{-1} x)$ at scale $\ell$. -/
def scaledMollifierKernel (K : Vec3 → ℝ) (ℓ : ℝ) (x : Vec3) : ℝ :=
  (ℓ ^ 3)⁻¹ * K (ℓ⁻¹ • x)

theorem scaledMollifierKernel_def (K : Vec3 → ℝ) (ℓ : ℝ) :
    scaledMollifierKernel K ℓ = fun x : Vec3 ↦ (ℓ ^ 3)⁻¹ * K (ℓ⁻¹ • x) := by rfl

@[simp] theorem scaledMollifierKernel_apply (K : Vec3 → ℝ) (ℓ : ℝ) (x : Vec3) :
    scaledMollifierKernel K ℓ x = (ℓ ^ 3)⁻¹ * K (ℓ⁻¹ • x) := by rfl

/-- Positive rescaling preserves the spatial mollifier kernel property in $\mathbb{R}^3$. -/
theorem isSpatialMollifierKernel_scaled {K : Vec3 → ℝ} (hK : IsSpatialMollifierKernel K)
    {ℓ : ℝ} (hℓ : 0 < ℓ) : IsSpatialMollifierKernel (scaledMollifierKernel K ℓ) := by
  rcases hK with ⟨_, hnonneg, hint, hint1⟩
  have hcomp : Integrable (fun x : Vec3 ↦ K (ℓ⁻¹ • x)) volume :=
    (integrable_comp_smul_iff (μ := (volume : Measure Vec3)) K (inv_ne_zero hℓ.ne')).mpr hint
  have hint_scaled : Integrable (scaledMollifierKernel K ℓ) volume :=
    hcomp.const_mul (ℓ ^ 3)⁻¹
  refine ⟨hint_scaled.aestronglyMeasurable, ?_, hint_scaled, ?_⟩
  · intro x
    exact mul_nonneg (inv_nonneg.mpr (pow_nonneg hℓ.le 3)) (hnonneg _)
  · simp only [scaledMollifierKernel_apply]
    rw [integral_const_mul,
      Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure Vec3)) K ℓ⁻¹
        (hR := inv_nonneg.mpr hℓ.le)]
    have hfin : Module.finrank ℝ Vec3 = 3 := finrank_euclideanSpace_fin
    rw [hfin, hint1]
    simp only [smul_eq_mul, mul_one, inv_pow, inv_inv]
    exact inv_mul_cancel₀ (pow_ne_zero 3 hℓ.ne')

/-- Spatial mollification $(K * f)(x) = \int_{\mathbb{R}^3} K(x - y) f(y)\,dy$. -/
def kernelMollify {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K : Vec3 → ℝ) (f : Vec3 → F) (x : Vec3) : F :=
  ∫ y, K (x - y) • f y

theorem kernelMollify_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K : Vec3 → ℝ) (f : Vec3 → F) :
    kernelMollify K f = fun x : Vec3 ↦ ∫ y, K (x - y) • f y := by rfl

theorem kernelMollify_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K : Vec3 → ℝ) (f : Vec3 → F) (x : Vec3) :
    kernelMollify K f x = ∫ y, K (x - y) • f y := by rfl

private lemma integral_kernel_sub_left {K : Vec3 → ℝ} (hK : IsSpatialMollifierKernel K)
    (x : Vec3) : ∫ y, K (x - y) = 1 := by
  rw [MeasureTheory.integral_sub_left_eq_self K volume x]
  exact hK.2.2.2

private lemma integrable_kernel_sub_left {K : Vec3 → ℝ} (hK : IsSpatialMollifierKernel K)
    (x : Vec3) : Integrable (fun y : Vec3 ↦ K (x - y)) volume := by
  have hint : Integrable K volume := hK.2.2.1
  exact hint.comp_sub_left x

/-- Spatial mollification against a normalized kernel reproduces constant fields in a Banach
space. -/
theorem kernelMollify_const {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {K : Vec3 → ℝ} (hK : IsSpatialMollifierKernel K) (c : F) (x : Vec3) :
    kernelMollify K (fun _ ↦ c) x = c := by
  rw [kernelMollify_apply, integral_smul_const, integral_kernel_sub_left hK x, one_smul]

/-- Spatial mollification is additive on integrable weighted fields. -/
theorem kernelMollify_add {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Vec3 → ℝ} {f g : Vec3 → F} {x : Vec3}
    (hf : Integrable (fun y ↦ K (x - y) • f y))
    (hg : Integrable (fun y ↦ K (x - y) • g y)) :
    kernelMollify K (fun y ↦ f y + g y) x = kernelMollify K f x + kernelMollify K g x := by
  simp only [kernelMollify_apply, smul_add]
  exact integral_add hf hg

/-- Spatial mollification commutes with real scalar multiplication. -/
theorem kernelMollify_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K : Vec3 → ℝ) (c : ℝ) (f : Vec3 → F) (x : Vec3) :
    kernelMollify K (fun y ↦ c • f y) x = c • kernelMollify K f x := by
  simp only [kernelMollify_apply, smul_comm (K _) c]
  exact integral_smul c _

/-- Spatial mollification preserves nonnegativity for nonnegative kernels. -/
theorem kernelMollify_nonneg {K f : Vec3 → ℝ} (hK : ∀ z, 0 ≤ K z) (hf : ∀ y, 0 ≤ f y)
    (x : Vec3) : 0 ≤ kernelMollify K f x := by
  rw [kernelMollify_apply]
  exact integral_nonneg fun y ↦ mul_nonneg (hK (x - y)) (hf y)

/-- Spatial mollification is order-preserving for nonnegative kernels on integrable inputs. -/
theorem kernelMollify_mono {K f g : Vec3 → ℝ} {x : Vec3}
    (hK : ∀ z, 0 ≤ K z) (hfg : ∀ y, f y ≤ g y)
    (hf : Integrable (fun y ↦ K (x - y) * f y))
    (hg : Integrable (fun y ↦ K (x - y) * g y)) :
    kernelMollify K f x ≤ kernelMollify K g x := by
  rw [kernelMollify_apply, kernelMollify_apply]
  exact integral_mono hf hg fun y ↦ mul_le_mul_of_nonneg_left (hfg y) (hK (x - y))

/-- Space-time spatial mollification applied to each fixed-time slice $y \mapsto f(y, t)$. -/
def spacetimeSpatialMollify {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K : Vec3 → ℝ) (f : Spacetime3 → F) (z : Spacetime3) : F :=
  kernelMollify K (fun y ↦ f (y, z.2)) z.1

theorem spacetimeSpatialMollify_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K : Vec3 → ℝ) (f : Spacetime3 → F) :
    spacetimeSpatialMollify K f = fun z : Spacetime3 ↦
      kernelMollify K (fun y ↦ f (y, z.2)) z.1 := by rfl

@[simp] theorem spacetimeSpatialMollify_apply {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (K : Vec3 → ℝ) (f : Spacetime3 → F) (z : Spacetime3) :
    spacetimeSpatialMollify K f z = kernelMollify K (fun y ↦ f (y, z.2)) z.1 := by rfl

/-! ### Reynolds commutator, covariance stress tensor, and unresolved variance -/

/-- Horizontal $2 \times 2$ Reynolds commutator
$R_{ij}(x) = (K * u_i)(x) (K * u_j)(x) - (K * (u_i u_j))(x)$. -/
def reynoldsCommutator (K : Vec3 → ℝ) (u : Vec3 → Vec3) (x : Vec3) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    kernelMollify K (fun y ↦ u y i.castSucc) x *
        kernelMollify K (fun y ↦ u y j.castSucc) x -
      kernelMollify K (fun y ↦ u y i.castSucc * u y j.castSucc) x

theorem reynoldsCommutator_def (K : Vec3 → ℝ) (u : Vec3 → Vec3) :
    reynoldsCommutator K u = fun x : Vec3 ↦ Matrix.of fun i j ↦
      kernelMollify K (fun y ↦ u y i.castSucc) x *
          kernelMollify K (fun y ↦ u y j.castSucc) x -
        kernelMollify K (fun y ↦ u y i.castSucc * u y j.castSucc) x := by rfl

@[simp] theorem reynoldsCommutator_apply (K : Vec3 → ℝ) (u : Vec3 → Vec3) (x : Vec3)
    (i j : Fin 2) :
    reynoldsCommutator K u x i j =
      kernelMollify K (fun y ↦ u y i.castSucc) x *
          kernelMollify K (fun y ↦ u y j.castSucc) x -
        kernelMollify K (fun y ↦ u y i.castSucc * u y j.castSucc) x := by rfl

/-- Horizontal $2 \times 2$ covariance stress tensor
$\tau_{ij}(x) = (K * (u_i u_j))(x) - (K * u_i)(x) (K * u_j)(x)$. -/
def covarianceStress (K : Vec3 → ℝ) (u : Vec3 → Vec3) (x : Vec3) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    kernelMollify K (fun y ↦ u y i.castSucc * u y j.castSucc) x -
      kernelMollify K (fun y ↦ u y i.castSucc) x *
        kernelMollify K (fun y ↦ u y j.castSucc) x

theorem covarianceStress_def (K : Vec3 → ℝ) (u : Vec3 → Vec3) :
    covarianceStress K u = fun x : Vec3 ↦ Matrix.of fun i j ↦
      kernelMollify K (fun y ↦ u y i.castSucc * u y j.castSucc) x -
        kernelMollify K (fun y ↦ u y i.castSucc) x *
          kernelMollify K (fun y ↦ u y j.castSucc) x := by rfl

@[simp] theorem covarianceStress_apply (K : Vec3 → ℝ) (u : Vec3 → Vec3) (x : Vec3)
    (i j : Fin 2) :
    covarianceStress K u x i j =
      kernelMollify K (fun y ↦ u y i.castSucc * u y j.castSucc) x -
        kernelMollify K (fun y ↦ u y i.castSucc) x *
          kernelMollify K (fun y ↦ u y j.castSucc) x := by rfl

/-- The covariance stress tensor is the negation of the Reynolds commutator. -/
theorem covarianceStress_eq_neg_reynoldsCommutator (K : Vec3 → ℝ) (u : Vec3 → Vec3) (x : Vec3) :
    covarianceStress K u x = -reynoldsCommutator K u x := by
  ext i j
  simp only [covarianceStress_apply, Matrix.neg_apply, reynoldsCommutator_apply]
  ring

/-- The covariance stress tensor is a symmetric $2 \times 2$ matrix. -/
theorem covarianceStress_isSymm (K : Vec3 → ℝ) (u : Vec3 → Vec3) (x : Vec3) :
    (covarianceStress K u x).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, covarianceStress_apply, mul_comm]

/-- The covariance stress tensor vanishes identically on spatially constant velocity fields. -/
theorem covarianceStress_const {K : Vec3 → ℝ} (hK : IsSpatialMollifierKernel K)
    (c : Vec3) (x : Vec3) : covarianceStress K (fun _ ↦ c) x = 0 := by
  ext i j
  simp [covarianceStress_apply, kernelMollify_const hK]

/-- Unresolved horizontal variance $\kappa(x) = \frac{1}{2} \mathrm{tr}(\tau(x))$. -/
def unresolvedVariance (K : Vec3 → ℝ) (u : Vec3 → Vec3) (x : Vec3) : ℝ :=
  (1 / 2 : ℝ) * Matrix.trace (covarianceStress K u x)

theorem unresolvedVariance_def (K : Vec3 → ℝ) (u : Vec3 → Vec3) :
    unresolvedVariance K u = fun x : Vec3 ↦
      (1 / 2 : ℝ) * Matrix.trace (covarianceStress K u x) := by rfl

theorem unresolvedVariance_apply (K : Vec3 → ℝ) (u : Vec3 → Vec3) (x : Vec3) :
    unresolvedVariance K u x = (1 / 2 : ℝ) * Matrix.trace (covarianceStress K u x) := by rfl

/-- Space-time lift of the horizontal covariance stress tensor. -/
def spacetimeCovarianceStress (K : Vec3 → ℝ) (u : Spacetime3 → Vec3) (z : Spacetime3) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  covarianceStress K (fun y ↦ u (y, z.2)) z.1

theorem spacetimeCovarianceStress_def (K : Vec3 → ℝ) (u : Spacetime3 → Vec3) :
    spacetimeCovarianceStress K u = fun z : Spacetime3 ↦
      covarianceStress K (fun y ↦ u (y, z.2)) z.1 := by rfl

@[simp] theorem spacetimeCovarianceStress_apply (K : Vec3 → ℝ) (u : Spacetime3 → Vec3)
    (z : Spacetime3) :
    spacetimeCovarianceStress K u z = covarianceStress K (fun y ↦ u (y, z.2)) z.1 := by rfl

/-- Space-time lift of the unresolved horizontal variance. -/
def spacetimeUnresolvedVariance (K : Vec3 → ℝ) (u : Spacetime3 → Vec3) (z : Spacetime3) : ℝ :=
  unresolvedVariance K (fun y ↦ u (y, z.2)) z.1

theorem spacetimeUnresolvedVariance_def (K : Vec3 → ℝ) (u : Spacetime3 → Vec3) :
    spacetimeUnresolvedVariance K u = fun z : Spacetime3 ↦
      unresolvedVariance K (fun y ↦ u (y, z.2)) z.1 := by rfl

@[simp] theorem spacetimeUnresolvedVariance_apply (K : Vec3 → ℝ) (u : Spacetime3 → Vec3)
    (z : Spacetime3) :
    spacetimeUnresolvedVariance K u z = unresolvedVariance K (fun y ↦ u (y, z.2)) z.1 := by rfl

private lemma kernelMollify_variance_eq {K f : Vec3 → ℝ} {x : Vec3}
    (hK : IsSpatialMollifierKernel K)
    (hf : Integrable (fun y ↦ K (x - y) * f y))
    (hf2 : Integrable (fun y ↦ K (x - y) * (f y * f y))) :
    kernelMollify K (fun y ↦ f y * f y) x - (kernelMollify K f x) ^ 2 =
      ∫ y, K (x - y) * (f y - kernelMollify K f x) ^ 2 := by
  set m : ℝ := kernelMollify K f x
  have hK_int : Integrable (fun y : Vec3 ↦ K (x - y)) volume := integrable_kernel_sub_left hK x
  have h_sub_int : Integrable (fun y : Vec3 ↦ K (x - y) * (f y * f y) -
      (2 * m) * (K (x - y) * f y)) volume := hf2.sub (hf.const_mul (2 * m))
  have h_m2_int : Integrable (fun y : Vec3 ↦ m ^ 2 * K (x - y)) volume :=
    hK_int.const_mul (m ^ 2)
  have h_expand : (fun y : Vec3 ↦ K (x - y) * (f y - m) ^ 2) =
      fun y ↦ (K (x - y) * (f y * f y) - (2 * m) * (K (x - y) * f y)) +
        m ^ 2 * K (x - y) := by
    ext y
    ring
  rw [h_expand, integral_add h_sub_int h_m2_int,
    integral_sub hf2 (hf.const_mul (2 * m)), integral_const_mul, integral_const_mul,
    integral_kernel_sub_left hK x]
  have hm : ∫ y, K (x - y) * f y = m := by
    simp only [m, kernelMollify_apply, smul_eq_mul]
  have h2 : ∫ y, K (x - y) * (f y * f y) = kernelMollify K (fun y ↦ f y * f y) x := by
    simp only [kernelMollify_apply, smul_eq_mul]
  rw [hm, h2]
  ring

/-- Quadratic-form identity expressing $\xi^\top \tau(x) \xi$ as the mollified variance of the
linear projection $\xi \cdot u_h$. -/
theorem covarianceStress_quadForm_eq {K : Vec3 → ℝ} {u : Vec3 → Vec3} {x : Vec3}
    (hK : IsSpatialMollifierKernel K)
    (hu : ∀ i : Fin 2, Integrable (fun y ↦ K (x - y) * u y i.castSucc))
    (hu2 : ∀ i j : Fin 2, Integrable (fun y ↦ K (x - y) * (u y i.castSucc * u y j.castSucc)))
    (ξ : Fin 2 → ℝ) :
    ∑ i : Fin 2, ∑ j : Fin 2, ξ i * covarianceStress K u x i j * ξ j =
      ∫ y, K (x - y) * (∑ i : Fin 2, ξ i * u y i.castSucc -
        kernelMollify K (fun w ↦ ∑ i : Fin 2, ξ i * u w i.castSucc) x) ^ 2 := by
  let g : Vec3 → ℝ := fun y ↦ ∑ i : Fin 2, ξ i * u y i.castSucc
  have hlin0 : Integrable (fun y ↦ ξ 0 * (K (x - y) * u y (0 : Fin 2).castSucc)) :=
    (hu 0).const_mul (ξ 0)
  have hlin1 : Integrable (fun y ↦ ξ 1 * (K (x - y) * u y (1 : Fin 2).castSucc)) :=
    (hu 1).const_mul (ξ 1)
  have hg_eq : (fun y ↦ K (x - y) * g y) =
      fun y ↦ ξ 0 * (K (x - y) * u y (0 : Fin 2).castSucc) +
        ξ 1 * (K (x - y) * u y (1 : Fin 2).castSucc) := by
    ext y
    simp only [g, Fin.sum_univ_two]
    ring
  have hg_int : Integrable (fun y ↦ K (x - y) * g y) := by
    rw [hg_eq]
    exact hlin0.add hlin1
  have hq00 : Integrable (fun y ↦ (ξ 0 * ξ 0) *
      (K (x - y) * (u y (0 : Fin 2).castSucc * u y (0 : Fin 2).castSucc))) :=
    (hu2 0 0).const_mul (ξ 0 * ξ 0)
  have hq01 : Integrable (fun y ↦ (ξ 0 * ξ 1) *
      (K (x - y) * (u y (0 : Fin 2).castSucc * u y (1 : Fin 2).castSucc))) :=
    (hu2 0 1).const_mul (ξ 0 * ξ 1)
  have hq10 : Integrable (fun y ↦ (ξ 1 * ξ 0) *
      (K (x - y) * (u y (1 : Fin 2).castSucc * u y (0 : Fin 2).castSucc))) :=
    (hu2 1 0).const_mul (ξ 1 * ξ 0)
  have hq11 : Integrable (fun y ↦ (ξ 1 * ξ 1) *
      (K (x - y) * (u y (1 : Fin 2).castSucc * u y (1 : Fin 2).castSucc))) :=
    (hu2 1 1).const_mul (ξ 1 * ξ 1)
  have hg2_eq : (fun y ↦ K (x - y) * (g y * g y)) =
      fun y ↦ ((ξ 0 * ξ 0) * (K (x - y) * (u y (0 : Fin 2).castSucc * u y (0 : Fin 2).castSucc)) +
        (ξ 0 * ξ 1) * (K (x - y) * (u y (0 : Fin 2).castSucc * u y (1 : Fin 2).castSucc))) +
        ((ξ 1 * ξ 0) * (K (x - y) * (u y (1 : Fin 2).castSucc * u y (0 : Fin 2).castSucc)) +
        (ξ 1 * ξ 1) * (K (x - y) * (u y (1 : Fin 2).castSucc * u y (1 : Fin 2).castSucc))) := by
    ext y
    simp only [g, Fin.sum_univ_two]
    ring
  have hg2_int : Integrable (fun y ↦ K (x - y) * (g y * g y)) := by
    rw [hg2_eq]
    exact (hq00.add hq01).add (hq10.add hq11)
  rw [← kernelMollify_variance_eq hK hg_int hg2_int]
  have h_lin : kernelMollify K g x =
      ξ 0 * kernelMollify K (fun y ↦ u y (0 : Fin 2).castSucc) x +
        ξ 1 * kernelMollify K (fun y ↦ u y (1 : Fin 2).castSucc) x := by
    rw [kernelMollify_apply]
    simp only [smul_eq_mul]
    rw [hg_eq, integral_add hlin0 hlin1, integral_const_mul, integral_const_mul]
    simp only [kernelMollify_apply, smul_eq_mul]
  have h_quad : kernelMollify K (fun y ↦ g y * g y) x =
      (ξ 0 * ξ 0) * kernelMollify K (fun y ↦ u y (0 : Fin 2).castSucc *
        u y (0 : Fin 2).castSucc) x +
      (ξ 0 * ξ 1) * kernelMollify K (fun y ↦ u y (0 : Fin 2).castSucc *
        u y (1 : Fin 2).castSucc) x +
      (ξ 1 * ξ 0) * kernelMollify K (fun y ↦ u y (1 : Fin 2).castSucc *
        u y (0 : Fin 2).castSucc) x +
      (ξ 1 * ξ 1) * kernelMollify K (fun y ↦ u y (1 : Fin 2).castSucc *
        u y (1 : Fin 2).castSucc) x := by
    have hq0 : Integrable (fun y ↦
        (ξ 0 * ξ 0) * (K (x - y) * (u y (0 : Fin 2).castSucc * u y (0 : Fin 2).castSucc)) +
        (ξ 0 * ξ 1) * (K (x - y) * (u y (0 : Fin 2).castSucc * u y (1 : Fin 2).castSucc))) :=
      hq00.add hq01
    have hq1 : Integrable (fun y ↦
        (ξ 1 * ξ 0) * (K (x - y) * (u y (1 : Fin 2).castSucc * u y (0 : Fin 2).castSucc)) +
        (ξ 1 * ξ 1) * (K (x - y) * (u y (1 : Fin 2).castSucc * u y (1 : Fin 2).castSucc))) :=
      hq10.add hq11
    rw [kernelMollify_apply]
    simp only [smul_eq_mul]
    rw [hg2_eq, integral_add hq0 hq1, integral_add hq00 hq01, integral_add hq10 hq11,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
    simp only [kernelMollify_apply, smul_eq_mul]
    ring
  rw [h_quad, h_lin, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [covarianceStress_apply]
  ring

/-- Nonnegativity of the quadratic form $\xi^\top \tau(x) \xi \ge 0$ for all
$\xi \in \mathbb{R}^2$. -/
theorem covarianceStress_quadForm_nonneg {K : Vec3 → ℝ} {u : Vec3 → Vec3} {x : Vec3}
    (hK : IsSpatialMollifierKernel K)
    (hu : ∀ i : Fin 2, Integrable (fun y ↦ K (x - y) * u y i.castSucc))
    (hu2 : ∀ i j : Fin 2, Integrable (fun y ↦ K (x - y) * (u y i.castSucc * u y j.castSucc)))
    (ξ : Fin 2 → ℝ) :
    0 ≤ ∑ i : Fin 2, ∑ j : Fin 2, ξ i * covarianceStress K u x i j * ξ j := by
  rw [covarianceStress_quadForm_eq hK hu hu2 ξ]
  exact integral_nonneg fun y ↦ mul_nonneg (hK.2.1 (x - y)) (sq_nonneg _)

/-- The $2 \times 2$ horizontal covariance stress tensor is positive semidefinite. -/
theorem covarianceStress_posSemidef {K : Vec3 → ℝ} {u : Vec3 → Vec3} {x : Vec3}
    (hK : IsSpatialMollifierKernel K)
    (hu : ∀ i : Fin 2, Integrable (fun y ↦ K (x - y) * u y i.castSucc))
    (hu2 : ∀ i j : Fin 2, Integrable (fun y ↦ K (x - y) * (u y i.castSucc * u y j.castSucc))) :
    (covarianceStress K u x).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun ξ ↦ ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, covarianceStress_apply, mul_comm]
  · have h_eq : star ξ ⬝ᵥ Matrix.mulVec (covarianceStress K u x) ξ =
        ∑ i : Fin 2, ∑ j : Fin 2, ξ i * covarianceStress K u x i j * ξ j := by
      simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [h_eq]
    exact covarianceStress_quadForm_nonneg hK hu hu2 ξ

private lemma integrable_kernel_smul_horizPart {K : Vec3 → ℝ} {u : Vec3 → Vec3} {x : Vec3}
    (hu : ∀ i : Fin 2, Integrable (fun y ↦ K (x - y) * u y i.castSucc)) :
    Integrable (fun y ↦ K (x - y) • horizPart (u y)) := by
  have h_eq : (fun y : Vec3 ↦ K (x - y) • horizPart (u y)) =
      fun y ↦ (K (x - y) * u y (0 : Fin 2).castSucc) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        (K (x - y) * u y (1 : Fin 2).castSucc) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext y j
    fin_cases j <;> simp [horizPart_apply]
  rw [h_eq]
  exact ((hu 0).smul_const _).add ((hu 1).smul_const _)

private lemma kernelMollify_horizPart_apply {K : Vec3 → ℝ} {u : Vec3 → Vec3} {x : Vec3}
    (hu : ∀ i : Fin 2, Integrable (fun y ↦ K (x - y) * u y i.castSucc)) (i : Fin 2) :
    kernelMollify K (fun y ↦ horizPart (u y)) x i =
      kernelMollify K (fun y ↦ u y i.castSucc) x := by
  have h_int := integrable_kernel_smul_horizPart hu
  have h_proj := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm h_int
  simpa [kernelMollify_apply, EuclideanSpace.coe_proj, horizPart_apply] using h_proj.symm

/-- Variance identity expressing the unresolved horizontal variance as half the difference
between the mollified horizontal kinetic energy and the kinetic energy of the mollified
horizontal velocity. -/
theorem unresolvedVariance_eq_half_mollify_norm_sq_sub {K : Vec3 → ℝ} {u : Vec3 → Vec3}
    {x : Vec3}
    (hu : ∀ i : Fin 2, Integrable (fun y ↦ K (x - y) * u y i.castSucc))
    (hu2 : ∀ i : Fin 2, Integrable (fun y ↦ K (x - y) * (u y i.castSucc * u y i.castSucc))) :
    unresolvedVariance K u x =
      (1 / 2 : ℝ) * (kernelMollify K (fun y ↦ ‖horizPart (u y)‖ ^ 2) x -
        ‖kernelMollify K (fun y ↦ horizPart (u y)) x‖ ^ 2) := by
  rw [unresolvedVariance_apply, Matrix.trace]
  congr 1
  simp only [Matrix.diag_apply, covarianceStress_apply, Finset.sum_sub_distrib]
  congr 1
  · have h_eq : (fun y : Vec3 ↦ K (x - y) • ‖horizPart (u y)‖ ^ 2) =
        fun y ↦ K (x - y) * (u y (0 : Fin 2).castSucc * u y (0 : Fin 2).castSucc) +
          K (x - y) * (u y (1 : Fin 2).castSucc * u y (1 : Fin 2).castSucc) := by
      ext y
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [horizPart_apply, Real.norm_eq_abs, sq_abs, smul_eq_mul]
      ring
    rw [kernelMollify_apply, h_eq, integral_add (hu2 0) (hu2 1), Fin.sum_univ_two]
    simp only [kernelMollify_apply, smul_eq_mul]
  · rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [kernelMollify_horizPart_apply hu i, Real.norm_eq_abs, sq_abs, sq]

/-- The unresolved horizontal variance is pointwise nonnegative. -/
theorem unresolvedVariance_nonneg {K : Vec3 → ℝ} {u : Vec3 → Vec3} {x : Vec3}
    (hK : IsSpatialMollifierKernel K)
    (hu : ∀ i : Fin 2, Integrable (fun y ↦ K (x - y) * u y i.castSucc))
    (hu2 : ∀ i : Fin 2, Integrable (fun y ↦ K (x - y) * (u y i.castSucc * u y i.castSucc))) :
    0 ≤ unresolvedVariance K u x := by
  rw [unresolvedVariance_apply, Matrix.trace]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ ?_)
  simp only [Matrix.diag_apply, covarianceStress_apply]
  have hvar := kernelMollify_variance_eq hK (hu i) (hu2 i)
  rw [sq] at hvar
  rw [hvar]
  exact integral_nonneg fun y ↦ mul_nonneg (hK.2.1 (x - y)) (sq_nonneg _)

/-! ### Selected-time covariance-calibrated energy functional -/

/-- Selected-time covariance-calibrated relative energy
$E_\varphi(s; U, V) = \frac{1}{2} \int_{\mathbb{R}^3} \varphi(x) \|U(x, s) - V(x, s)\|^2\,dx
+ \int_{\mathbb{R}^3} \varphi(x) \kappa(x, s)\,dx$. -/
def selectedTimeEnergy (φ : Vec3 → ℝ) (κ : Spacetime3 → ℝ) (s : ℝ)
    (U V : Spacetime3 → Vec3) : ℝ :=
  (1 / 2 : ℝ) * (∫ x, φ x * ‖U (x, s) - V (x, s)‖ ^ 2) + ∫ x, φ x * κ (x, s)

theorem selectedTimeEnergy_def (φ : Vec3 → ℝ) (κ : Spacetime3 → ℝ) (s : ℝ) :
    selectedTimeEnergy φ κ s = fun U V : Spacetime3 → Vec3 ↦
      (1 / 2 : ℝ) * (∫ x, φ x * ‖U (x, s) - V (x, s)‖ ^ 2) + ∫ x, φ x * κ (x, s) := by rfl

theorem selectedTimeEnergy_apply (φ : Vec3 → ℝ) (κ : Spacetime3 → ℝ) (s : ℝ)
    (U V : Spacetime3 → Vec3) :
    selectedTimeEnergy φ κ s U V =
      (1 / 2 : ℝ) * (∫ x, φ x * ‖U (x, s) - V (x, s)‖ ^ 2) + ∫ x, φ x * κ (x, s) := by rfl

/-- The selected-time covariance-calibrated energy is nonnegative when the spatial weight
$\varphi$ and the unresolved variance $\kappa(\cdot, s)$ are nonnegative. -/
theorem selectedTimeEnergy_nonneg {φ : Vec3 → ℝ} {κ : Spacetime3 → ℝ} {s : ℝ}
    {U V : Spacetime3 → Vec3} (hφ : ∀ x, 0 ≤ φ x) (hκ : ∀ x, 0 ≤ κ (x, s)) :
    0 ≤ selectedTimeEnergy φ κ s U V := by
  rw [selectedTimeEnergy_apply]
  refine add_nonneg ?_ (integral_nonneg fun x ↦ mul_nonneg (hφ x) (hκ x))
  exact mul_nonneg (by norm_num) (integral_nonneg fun x ↦ mul_nonneg (hφ x) (sq_nonneg _))

/-- The weighted $L^2$ difference energy is dominated by the covariance-calibrated energy
whenever $\varphi \ge 0$ and $\kappa(\cdot, s) \ge 0$. -/
theorem half_l2_le_selectedTimeEnergy {φ : Vec3 → ℝ} {κ : Spacetime3 → ℝ} {s : ℝ}
    {U V : Spacetime3 → Vec3} (hφ : ∀ x, 0 ≤ φ x) (hκ : ∀ x, 0 ≤ κ (x, s)) :
    (1 / 2 : ℝ) * (∫ x, φ x * ‖U (x, s) - V (x, s)‖ ^ 2) ≤
      selectedTimeEnergy φ κ s U V := by
  rw [selectedTimeEnergy_apply]
  exact le_add_of_nonneg_right (integral_nonneg fun x ↦ mul_nonneg (hφ x) (hκ x))

/-- On equal velocity fields, the selected-time calibrated energy reduces to the weighted
unresolved variance integral. -/
@[simp] theorem selectedTimeEnergy_self (φ : Vec3 → ℝ) (κ : Spacetime3 → ℝ) (s : ℝ)
    (U : Spacetime3 → Vec3) :
    selectedTimeEnergy φ κ s U U = ∫ x, φ x * κ (x, s) := by
  simp [selectedTimeEnergy_apply]

/-- The selected-time calibrated energy is monotone in the unresolved variance field $\kappa$. -/
theorem selectedTimeEnergy_mono_kappa {φ : Vec3 → ℝ} {κ₁ κ₂ : Spacetime3 → ℝ} {s : ℝ}
    {U V : Spacetime3 → Vec3} (hφ : ∀ x, 0 ≤ φ x) (hκ : ∀ x, κ₁ (x, s) ≤ κ₂ (x, s))
    (hκ₁ : Integrable (fun x ↦ φ x * κ₁ (x, s)))
    (hκ₂ : Integrable (fun x ↦ φ x * κ₂ (x, s))) :
    selectedTimeEnergy φ κ₁ s U V ≤ selectedTimeEnergy φ κ₂ s U V := by
  rw [selectedTimeEnergy_apply, selectedTimeEnergy_apply]
  exact add_le_add le_rfl
    (integral_mono hκ₁ hκ₂ fun x ↦ mul_le_mul_of_nonneg_left (hκ x) (hφ x))

end IncompressibleNavierStokes
