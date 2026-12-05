module

public import TauCeti.Analysis.PDE.HeatKernel.Basic

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Normalized Gaussian, Gaussian Integral Identities, and Weighted Spaces `X_θ`

Foundational infrastructure for the Ornstein–Uhlenbeck semigroup on `ℝ^N`
(`EuclideanSpace ℝ (Fin N)`) and the Gaussian-weighted Banach spaces `X_θ`:

* the normalized Gaussian `ouGaussian N y = (4π)^{-N/2} exp(-‖y‖² / 4)`, identified with the
  unit-time heat kernel `TauCeti.heatKernel 1 y`,
* the multidimensional shifted Gaussian integral identity (completing the square) and its Mehler and
  power-integral specializations,
* the Gaussian-weighted Banach space `GaussianWeightedSpace N θ` (`X_θ`), realized isometrically via
  the linear isometry equivalence `GaussianWeightedSpace.toBCFLIE` with bounded continuous functions
  `EuclideanSpace ℝ (Fin N) →ᵇ ℝ`, together with monotonicity embeddings `inclusionL`, `L^1`/`L^r`
  bounds, the continuous integral functional `integralCLM`, and the normalized Gaussian element
  `ouGaussianX`,
* the complementary spectral projections `ouProjP` (`f ↦ (∫ f) ρ`) and `ouProjQ` (`I - P`) on `X_θ`
  for `0 < θ ≤ 1`, with their operator-norm bounds and algebraic projection identities.

## Main declarations

* `TauCeti.PDE.ouGaussian`, `TauCeti.PDE.ouGaussian_eq_heatKernel_one`,
  `TauCeti.PDE.ouGaussian_pos`, `TauCeti.PDE.contDiff_ouGaussian`,
  `TauCeti.PDE.integrable_ouGaussian`, `TauCeti.PDE.integral_ouGaussian_eq_one`: normalized Gaussian
  and its basic regularity and mass properties.
* `TauCeti.PDE.integrable_exp_neg_mul_norm_sq`, `TauCeti.PDE.integral_exp_neg_mul_norm_sq`,
  `TauCeti.PDE.integrable_gaussian_shifted`,
  `TauCeti.PDE.integral_gaussian_shifted`, `TauCeti.PDE.integral_gaussian_mehler`,
  `TauCeti.PDE.integral_ouGaussian_rpow`, `TauCeti.PDE.integral_ouGaussian_fujita`: multidimensional
  Gaussian integral identities and power integrals.
* `TauCeti.PDE.GaussianWeightedSpace`, `TauCeti.PDE.GaussianWeightedSpace.toBCFLIE`,
  `TauCeti.PDE.GaussianWeightedSpace.mkOfBound`, `TauCeti.PDE.GaussianWeightedSpace.inclusionL`,
  `TauCeti.PDE.GaussianWeightedSpace.integralCLM`, `TauCeti.PDE.ouGaussianX`: Gaussian-weighted
  Banach space `X_θ`, isometric equivalence with `C_b(ℝ^N)`, monotonicity embedding, integral
  estimates, and normalized Gaussian element.
* `TauCeti.PDE.ouProjP`, `TauCeti.PDE.ouProjQ`, `TauCeti.PDE.norm_ouProjP_le`,
  `TauCeti.PDE.norm_ouProjQ_le`: complementary spectral projections `P` and `Q = I - P` on `X_θ`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open MeasureTheory Real
open scoped BoundedContinuousFunction RealInnerProductSpace

/-! ### Part 1: Normalized Gaussian `ouGaussian` -/

section OuGaussian

/-- The normalized Gaussian `ρ(y) = (4π)^(-N/2) exp(-‖y‖² / 4)` on `ℝ^N`. -/
def ouGaussian (N : ℕ) (y : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (4 * Real.pi) ^ (-(N : ℝ) / 2) * Real.exp (-‖y‖ ^ 2 / 4)

/-- Defining formula for `ouGaussian`. -/
theorem ouGaussian_def (N : ℕ) (y : EuclideanSpace ℝ (Fin N)) :
    ouGaussian N y = (4 * Real.pi) ^ (-(N : ℝ) / 2) * Real.exp (-‖y‖ ^ 2 / 4) := by
  rfl

/-- `ouGaussian N` coincides with the unit-time heat kernel `TauCeti.heatKernel 1` on `ℝ^N`. -/
theorem ouGaussian_eq_heatKernel_one (N : ℕ) (y : EuclideanSpace ℝ (Fin N)) :
    ouGaussian N y = TauCeti.heatKernel 1 y := by
  rw [ouGaussian_def, TauCeti.heatKernel_apply, finrank_euclideanSpace_fin, mul_one, mul_one]

/-- The normalized Gaussian is strictly positive everywhere. -/
theorem ouGaussian_pos (N : ℕ) (y : EuclideanSpace ℝ (Fin N)) : 0 < ouGaussian N y := by
  rw [ouGaussian_eq_heatKernel_one]
  exact TauCeti.heatKernel_pos one_pos y

/-- The normalized Gaussian is smooth of every order `k`. -/
theorem contDiff_ouGaussian (N : ℕ) {k : WithTop ℕ∞} : ContDiff ℝ k (ouGaussian N) := by
  have h : ouGaussian N = (TauCeti.heatKernel 1 : EuclideanSpace ℝ (Fin N) → ℝ) :=
    funext (ouGaussian_eq_heatKernel_one N)
  rw [h]
  exact TauCeti.contDiff_heatKernel 1

/-- The normalized Gaussian is integrable on `ℝ^N`. -/
theorem integrable_ouGaussian (N : ℕ) : Integrable (ouGaussian N) := by
  have h : ouGaussian N = (TauCeti.heatKernel 1 : EuclideanSpace ℝ (Fin N) → ℝ) :=
    funext (ouGaussian_eq_heatKernel_one N)
  rw [h]
  exact TauCeti.integrable_heatKernel one_pos

/-- The normalized Gaussian has total integral `1` on `ℝ^N`. -/
@[simp]
theorem integral_ouGaussian_eq_one (N : ℕ) : ∫ y, ouGaussian N y = 1 := by
  have h : ouGaussian N = (TauCeti.heatKernel 1 : EuclideanSpace ℝ (Fin N) → ℝ) :=
    funext (ouGaussian_eq_heatKernel_one N)
  rw [h]
  exact TauCeti.integral_heatKernel one_pos

end OuGaussian

/-! ### Part 2: Multidimensional Gaussian integral identities -/

section GaussianIntegrals

/-- Multidimensional centred Gaussian integral on `ℝ^N`:
`∫ x, exp (-a * ‖x‖ ^ 2) = (π / a) ^ (N / 2)` for `a > 0`. -/
theorem integral_exp_neg_mul_norm_sq {N : ℕ} {a : ℝ} (ha : 0 < a) :
    ∫ x : EuclideanSpace ℝ (Fin N), Real.exp (-a * ‖x‖ ^ 2) =
      (Real.pi / a) ^ ((N : ℝ) / 2) := by
  simpa only [finrank_euclideanSpace_fin] using
    GaussianFourier.integral_rexp_neg_mul_sq_norm (V := EuclideanSpace ℝ (Fin N)) ha

/-- Integrability of the centred Gaussian `x ↦ exp (-a * ‖x‖ ^ 2)` on `ℝ^N` for `a > 0`. -/
theorem integrable_exp_neg_mul_norm_sq {N : ℕ} {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦ Real.exp (-a * ‖x‖ ^ 2)) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_exp_neg_mul_norm_sq ha]
  positivity

private theorem complete_square_shifted {N : ℕ} {ω b γ : ℝ} (hb : 0 < b) (hγ : 0 < γ)
    (y x : EuclideanSpace ℝ (Fin N)) :
    -‖y - ω • x‖ ^ 2 / (4 * b) - γ * ‖x‖ ^ 2 / 4 =
      -γ * ‖y‖ ^ 2 / (4 * (ω ^ 2 + γ * b)) +
        -((ω ^ 2 + γ * b) / (4 * b)) * ‖x - (ω / (ω ^ 2 + γ * b)) • y‖ ^ 2 := by
  have hD : 0 < ω ^ 2 + γ * b := by positivity
  have h1 : ‖y - ω • x‖ ^ 2 = ‖y‖ ^ 2 - 2 * ω * ⟪y, x⟫ + ω ^ 2 * ‖x‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have h2 : ‖x - (ω / (ω ^ 2 + γ * b)) • y‖ ^ 2 =
      ‖x‖ ^ 2 - 2 * (ω / (ω ^ 2 + γ * b)) * ⟪y, x⟫ +
        (ω / (ω ^ 2 + γ * b)) ^ 2 * ‖y‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm x y, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs]
    ring
  rw [h1, h2]
  field_simp
  ring

/-- Integrability of the shifted Gaussian product `x ↦ exp(-‖y - ω x‖² / (4b) - γ ‖x‖² / 4)` for
`b > 0` and `γ > 0`. -/
theorem integrable_gaussian_shifted {N : ℕ} {ω b γ : ℝ} (hb : 0 < b) (hγ : 0 < γ)
    (y : EuclideanSpace ℝ (Fin N)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦
      Real.exp (-‖y - ω • x‖ ^ 2 / (4 * b) - γ * ‖x‖ ^ 2 / 4)) := by
  have ha : 0 < (ω ^ 2 + γ * b) / (4 * b) := by positivity
  have hfun : (fun x : EuclideanSpace ℝ (Fin N) ↦
      Real.exp (-‖y - ω • x‖ ^ 2 / (4 * b) - γ * ‖x‖ ^ 2 / 4)) =
      fun x ↦ Real.exp (-γ * ‖y‖ ^ 2 / (4 * (ω ^ 2 + γ * b))) *
        Real.exp (-((ω ^ 2 + γ * b) / (4 * b)) * ‖x - (ω / (ω ^ 2 + γ * b)) • y‖ ^ 2) := by
    funext x
    rw [complete_square_shifted hb hγ y x, Real.exp_add]
  rw [hfun]
  exact ((integrable_exp_neg_mul_norm_sq ha).comp_sub_right
    ((ω / (ω ^ 2 + γ * b)) • y)).const_mul _

/-- Multidimensional shifted Gaussian integral identity: for `b > 0`, `γ > 0`, `ω ∈ ℝ`, and
`y ∈ ℝ^N`,
`(4πb)^(-N/2) ∫ exp(-‖y - ω x‖² / (4b) - γ ‖x‖² / 4) dx = D^(-N/2) exp(-γ ‖y‖² / (4D))`
where `D = ω² + γ b`. -/
theorem integral_gaussian_shifted {N : ℕ} {ω b γ : ℝ} (hb : 0 < b) (hγ : 0 < γ)
    (y : EuclideanSpace ℝ (Fin N)) :
    (4 * Real.pi * b) ^ (-(N : ℝ) / 2) *
        ∫ x : EuclideanSpace ℝ (Fin N),
          Real.exp (-‖y - ω • x‖ ^ 2 / (4 * b) - γ * ‖x‖ ^ 2 / 4) =
      (ω ^ 2 + γ * b) ^ (-(N : ℝ) / 2) *
        Real.exp (-γ * ‖y‖ ^ 2 / (4 * (ω ^ 2 + γ * b))) := by
  set D : ℝ := ω ^ 2 + γ * b
  have hD : 0 < D := by positivity
  set a : ℝ := D / (4 * b)
  have ha : 0 < a := by positivity
  have hfun : (fun x : EuclideanSpace ℝ (Fin N) ↦
      Real.exp (-‖y - ω • x‖ ^ 2 / (4 * b) - γ * ‖x‖ ^ 2 / 4)) =
      fun x ↦ Real.exp (-γ * ‖y‖ ^ 2 / (4 * D)) *
        Real.exp (-a * ‖x - (ω / D) • y‖ ^ 2) := by
    funext x
    rw [complete_square_shifted hb hγ y x, Real.exp_add]
  rw [hfun, integral_const_mul,
    integral_sub_right_eq_self (fun x : EuclideanSpace ℝ (Fin N) ↦ Real.exp (-a * ‖x‖ ^ 2)),
    integral_exp_neg_mul_norm_sq ha]
  have hconst : (4 * Real.pi * b) ^ (-(N : ℝ) / 2) * (Real.pi / a) ^ ((N : ℝ) / 2) =
      D ^ (-(N : ℝ) / 2) := by
    have hπa : Real.pi / a = (4 * Real.pi * b) / D := by
      simp only [a]
      field_simp
    rw [hπa, div_rpow (by positivity) hD.le, neg_div, rpow_neg (by positivity),
      rpow_neg hD.le]
    field_simp
  calc
    (4 * Real.pi * b) ^ (-(N : ℝ) / 2) *
        (Real.exp (-γ * ‖y‖ ^ 2 / (4 * D)) * (Real.pi / a) ^ ((N : ℝ) / 2))
      = ((4 * Real.pi * b) ^ (-(N : ℝ) / 2) * (Real.pi / a) ^ ((N : ℝ) / 2)) *
          Real.exp (-γ * ‖y‖ ^ 2 / (4 * D)) := by ring
    _ = D ^ (-(N : ℝ) / 2) * Real.exp (-γ * ‖y‖ ^ 2 / (4 * D)) := by rw [hconst]

/-- Mehler specialization of the shifted Gaussian integral identity (`b = 1 - ω²`, `0 ≤ ω < 1`),
with `D = γ + (1 - γ) ω²`. -/
theorem integral_gaussian_mehler {N : ℕ} {ω γ : ℝ} (hω0 : 0 ≤ ω) (hω1 : ω < 1) (hγ : 0 < γ)
    (y : EuclideanSpace ℝ (Fin N)) :
    (4 * Real.pi * (1 - ω ^ 2)) ^ (-(N : ℝ) / 2) *
        ∫ x : EuclideanSpace ℝ (Fin N),
          Real.exp (-‖y - ω • x‖ ^ 2 / (4 * (1 - ω ^ 2)) - γ * ‖x‖ ^ 2 / 4) =
      (γ + (1 - γ) * ω ^ 2) ^ (-(N : ℝ) / 2) *
        Real.exp (-γ * ‖y‖ ^ 2 / (4 * (γ + (1 - γ) * ω ^ 2))) := by
  have hb : 0 < 1 - ω ^ 2 := by nlinarith
  have hD : ω ^ 2 + γ * (1 - ω ^ 2) = γ + (1 - γ) * ω ^ 2 := by ring
  simpa only [hD] using integral_gaussian_shifted (ω := ω) hb hγ y

/-- Exact `L^q`-power integral of the normalized Gaussian: for `q > 0`,
`∫ (ouGaussian N y) ^ q dy = (4π)^(-N(q - 1)/2) * q^(-N/2)`. -/
theorem integral_ouGaussian_rpow {N : ℕ} {q : ℝ} (hq : 0 < q) :
    ∫ y : EuclideanSpace ℝ (Fin N), (ouGaussian N y) ^ q =
      (4 * Real.pi) ^ (-(N : ℝ) * (q - 1) / 2) * q ^ (-(N : ℝ) / 2) := by
  have h4π : 0 < 4 * Real.pi := by positivity
  have hfun : (fun y : EuclideanSpace ℝ (Fin N) ↦ (ouGaussian N y) ^ q) =
      fun y ↦ ((4 * Real.pi) ^ (-(N : ℝ) / 2)) ^ q * Real.exp (-(q / 4) * ‖y‖ ^ 2) := by
    funext y
    rw [ouGaussian_def, mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul]
    congr 2
    ring
  rw [hfun, integral_const_mul, integral_exp_neg_mul_norm_sq (by positivity : 0 < q / 4)]
  have hπq : Real.pi / (q / 4) = (4 * Real.pi) / q := by field_simp
  rw [hπq, div_rpow h4π.le hq.le, ← rpow_mul h4π.le]
  have hmul : (4 * Real.pi) ^ (-(N : ℝ) / 2 * q) * (4 * Real.pi) ^ ((N : ℝ) / 2) =
      (4 * Real.pi) ^ (-(N : ℝ) * (q - 1) / 2) := by
    rw [← rpow_add h4π]
    congr 1
    ring
  have hneg : q ^ (-(N : ℝ) / 2) = (q ^ ((N : ℝ) / 2))⁻¹ := by
    rw [neg_div, rpow_neg hq.le]
  rw [hneg]
  calc
    (4 * Real.pi) ^ (-(N : ℝ) / 2 * q) * ((4 * Real.pi) ^ ((N : ℝ) / 2) / q ^ ((N : ℝ) / 2))
      = ((4 * Real.pi) ^ (-(N : ℝ) / 2 * q) * (4 * Real.pi) ^ ((N : ℝ) / 2)) *
          (q ^ ((N : ℝ) / 2))⁻¹ := by ring
    _ = (4 * Real.pi) ^ (-(N : ℝ) * (q - 1) / 2) * (q ^ ((N : ℝ) / 2))⁻¹ := by rw [hmul]

/-- Fujita-exponent power integral of the normalized Gaussian: for `0 < N`,
`∫ (ouGaussian N y) ^ (1 + 2/N) dy = (4π)⁻¹ * (1 + 2/N)^(-N/2)`. -/
theorem integral_ouGaussian_fujita {N : ℕ} (hN : 0 < N) :
    ∫ y : EuclideanSpace ℝ (Fin N), (ouGaussian N y) ^ (1 + 2 / (N : ℝ)) =
      (4 * Real.pi)⁻¹ * (1 + 2 / (N : ℝ)) ^ (-(N : ℝ) / 2) := by
  have hN' : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hq : 0 < 1 + 2 / (N : ℝ) := by positivity
  rw [integral_ouGaussian_rpow hq]
  have hexp : -(N : ℝ) * (1 + 2 / (N : ℝ) - 1) / 2 = -1 := by
    field_simp
    ring
  rw [hexp, rpow_neg_one]

end GaussianIntegrals

/-! ### Part 3: Gaussian-weighted Banach space `GaussianWeightedSpace N θ` (`X_θ`) -/

/-- The Gaussian-weighted Banach space `X_θ` of continuous functions `f : ℝ^N → ℝ` with finite norm
`‖f‖_θ = sup_{y ∈ ℝ^N} exp(θ ‖y‖² / 4) |f(y)|`, represented isometrically by the weighted bounded
continuous function `toBCF y = exp(θ ‖y‖² / 4) f(y)`. -/
@[ext]
structure GaussianWeightedSpace (N : ℕ) (θ : ℝ) where
  /-- The underlying weighted bounded continuous function `y ↦ exp(θ ‖y‖² / 4) f(y)`. -/
  toBCF : EuclideanSpace ℝ (Fin N) →ᵇ ℝ

namespace GaussianWeightedSpace

section Basic

variable {N : ℕ} {θ : ℝ}

/-- Underlying unweighted function `y ↦ exp(-θ ‖y‖² / 4) * f.toBCF y`. -/
def toFun (f : GaussianWeightedSpace N θ) (y : EuclideanSpace ℝ (Fin N)) : ℝ :=
  Real.exp (-θ * ‖y‖ ^ 2 / 4) * f.toBCF y

instance instFunLike : FunLike (GaussianWeightedSpace N θ) (EuclideanSpace ℝ (Fin N)) ℝ where
  coe := toFun
  coe_injective f g h := by
    ext y
    have hy := congr_fun h y
    simp only [toFun] at hy
    exact mul_left_cancel₀ (Real.exp_pos _).ne' hy

/-- Function evaluation formula in terms of `toBCF`. -/
theorem coe_apply (f : GaussianWeightedSpace N θ) (y : EuclideanSpace ℝ (Fin N)) :
    f y = Real.exp (-θ * ‖y‖ ^ 2 / 4) * f.toBCF y := by
  rfl

/-- Recovering `toBCF y` from the function value `f y`. -/
@[simp]
theorem toBCF_apply (f : GaussianWeightedSpace N θ) (y : EuclideanSpace ℝ (Fin N)) :
    f.toBCF y = Real.exp (θ * ‖y‖ ^ 2 / 4) * f y := by
  rw [coe_apply, ← mul_assoc, ← Real.exp_add]
  have h : θ * ‖y‖ ^ 2 / 4 + -θ * ‖y‖ ^ 2 / 4 = 0 := by ring
  rw [h, Real.exp_zero, one_mul]

/-- Extensionality by pointwise evaluation of the unweighted function. -/
@[ext]
theorem ext_apply {f g : GaussianWeightedSpace N θ} (h : ∀ y, f y = g y) : f = g :=
  DFunLike.ext f g h

/-- Every element of `GaussianWeightedSpace N θ` is continuous. -/
theorem continuous (f : GaussianWeightedSpace N θ) : Continuous f :=
  ((continuous_const.mul (continuous_norm.pow 2)).div_const 4).rexp.mul f.toBCF.continuous

/-- Every element of `GaussianWeightedSpace N θ` is measurable. -/
theorem measurable (f : GaussianWeightedSpace N θ) : Measurable f :=
  f.continuous.measurable

/-- `toBCF` is injective. -/
theorem toBCF_injective : Function.Injective (toBCF : GaussianWeightedSpace N θ → _) :=
  fun _ _ h ↦ GaussianWeightedSpace.ext h

instance instZero : Zero (GaussianWeightedSpace N θ) := ⟨⟨0⟩⟩

instance instAdd : Add (GaussianWeightedSpace N θ) := ⟨fun f g ↦ ⟨f.toBCF + g.toBCF⟩⟩

instance instNeg : Neg (GaussianWeightedSpace N θ) := ⟨fun f ↦ ⟨-f.toBCF⟩⟩

instance instSub : Sub (GaussianWeightedSpace N θ) := ⟨fun f g ↦ ⟨f.toBCF - g.toBCF⟩⟩

instance instNSMul : SMul ℕ (GaussianWeightedSpace N θ) := ⟨fun n f ↦ ⟨n • f.toBCF⟩⟩

instance instZSMul : SMul ℤ (GaussianWeightedSpace N θ) := ⟨fun z f ↦ ⟨z • f.toBCF⟩⟩

instance instSMul : SMul ℝ (GaussianWeightedSpace N θ) := ⟨fun c f ↦ ⟨c • f.toBCF⟩⟩

instance instNorm : Norm (GaussianWeightedSpace N θ) := ⟨fun f ↦ ‖f.toBCF‖⟩

@[simp] theorem toBCF_zero : (0 : GaussianWeightedSpace N θ).toBCF = 0 := by rfl

@[simp] theorem toBCF_add (f g : GaussianWeightedSpace N θ) :
    (f + g).toBCF = f.toBCF + g.toBCF := by rfl

@[simp] theorem toBCF_neg (f : GaussianWeightedSpace N θ) : (-f).toBCF = -f.toBCF := by rfl

@[simp] theorem toBCF_sub (f g : GaussianWeightedSpace N θ) :
    (f - g).toBCF = f.toBCF - g.toBCF := by rfl

@[simp] theorem toBCF_smul (c : ℝ) (f : GaussianWeightedSpace N θ) :
    (c • f).toBCF = c • f.toBCF := by rfl

@[simp] theorem zero_apply (y : EuclideanSpace ℝ (Fin N)) :
    (0 : GaussianWeightedSpace N θ) y = 0 := by
  rw [coe_apply, toBCF_zero, FunLike.coe_zero, Pi.zero_apply, mul_zero]

@[simp] theorem add_apply (f g : GaussianWeightedSpace N θ) (y : EuclideanSpace ℝ (Fin N)) :
    (f + g) y = f y + g y := by
  rw [coe_apply, toBCF_add, FunLike.coe_add, Pi.add_apply, mul_add, ← coe_apply, ← coe_apply]

@[simp] theorem neg_apply (f : GaussianWeightedSpace N θ) (y : EuclideanSpace ℝ (Fin N)) :
    (-f) y = -f y := by
  rw [coe_apply, toBCF_neg, FunLike.coe_neg, Pi.neg_apply, mul_neg, ← coe_apply]

@[simp] theorem sub_apply (f g : GaussianWeightedSpace N θ) (y : EuclideanSpace ℝ (Fin N)) :
    (f - g) y = f y - g y := by
  rw [coe_apply, toBCF_sub, FunLike.coe_sub, Pi.sub_apply, mul_sub, ← coe_apply, ← coe_apply]

@[simp] theorem smul_apply (c : ℝ) (f : GaussianWeightedSpace N θ)
    (y : EuclideanSpace ℝ (Fin N)) : (c • f) y = c * f y := by
  rw [coe_apply, toBCF_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, ← mul_left_comm,
    ← coe_apply]

instance instAddCommGroup : AddCommGroup (GaussianWeightedSpace N θ) :=
  toBCF_injective.addCommGroup toBCF toBCF_zero toBCF_add toBCF_neg toBCF_sub
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModule : Module ℝ (GaussianWeightedSpace N θ) :=
  toBCF_injective.module ℝ
    { toFun := toBCF, map_zero' := toBCF_zero, map_add' := toBCF_add }
    toBCF_smul

/-- Core normed-space axioms for `GaussianWeightedSpace N θ`, pulled back along `toBCF`. -/
theorem normedSpaceCore : NormedSpace.Core ℝ (GaussianWeightedSpace N θ) where
  norm_nonneg f := norm_nonneg f.toBCF
  norm_smul c f := norm_smul c f.toBCF
  norm_triangle f g := norm_add_le f.toBCF g.toBCF
  norm_eq_zero_iff f := by
    change ‖f.toBCF‖ = 0 ↔ f = 0
    rw [norm_eq_zero]
    exact ⟨fun h ↦ GaussianWeightedSpace.ext h, fun h ↦ by rw [h, toBCF_zero]⟩

instance instNormedAddCommGroup : NormedAddCommGroup (GaussianWeightedSpace N θ) :=
  NormedAddCommGroup.ofCore normedSpaceCore

instance instNormedSpace : NormedSpace ℝ (GaussianWeightedSpace N θ) :=
  NormedSpace.ofCore normedSpaceCore

@[simp] theorem norm_toBCF (f : GaussianWeightedSpace N θ) : ‖f.toBCF‖ = ‖f‖ := by rfl

/-- Canonical linear isometry equivalence between `GaussianWeightedSpace N θ` and
`EuclideanSpace ℝ (Fin N) →ᵇ ℝ`. -/
def toBCFLIE : GaussianWeightedSpace N θ ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin N) →ᵇ ℝ) where
  toFun := toBCF
  invFun g := ⟨g⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

@[simp] theorem toBCFLIE_apply (f : GaussianWeightedSpace N θ) :
    toBCFLIE f = f.toBCF := by rfl

@[simp] theorem toBCFLIE_symm_apply (g : EuclideanSpace ℝ (Fin N) →ᵇ ℝ) :
    (toBCFLIE (N := N) (θ := θ)).symm g = ⟨g⟩ := by rfl

instance instCompleteSpace : CompleteSpace (GaussianWeightedSpace N θ) :=
  (toBCFLIE (N := N) (θ := θ)).toIsometryEquiv.completeSpace_iff.mpr inferInstance

/-- Weighted pointwise bound: `exp(θ ‖y‖² / 4) |f(y)| ≤ ‖f‖`. -/
theorem exp_mul_abs_apply_le (f : GaussianWeightedSpace N θ) (y : EuclideanSpace ℝ (Fin N)) :
    Real.exp (θ * ‖y‖ ^ 2 / 4) * |f y| ≤ ‖f‖ := by
  have h : ‖f.toBCF y‖ ≤ ‖f.toBCF‖ := f.toBCF.norm_coe_le_norm y
  rw [toBCF_apply, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), norm_toBCF] at h
  exact h

/-- Unweighted pointwise decay bound: `|f(y)| ≤ ‖f‖ * exp(-θ ‖y‖² / 4)`. -/
theorem abs_apply_le (f : GaussianWeightedSpace N θ) (y : EuclideanSpace ℝ (Fin N)) :
    |f y| ≤ ‖f‖ * Real.exp (-θ * ‖y‖ ^ 2 / 4) := by
  have h := exp_mul_abs_apply_le f y
  have hmul := mul_le_mul_of_nonneg_right h (Real.exp_pos (-θ * ‖y‖ ^ 2 / 4)).le
  have hexp : Real.exp (θ * ‖y‖ ^ 2 / 4) * Real.exp (-θ * ‖y‖ ^ 2 / 4) = 1 := by
    rw [← Real.exp_add]
    have : θ * ‖y‖ ^ 2 / 4 + -θ * ‖y‖ ^ 2 / 4 = 0 := by ring
    rw [this, Real.exp_zero]
  calc
    |f y| = (Real.exp (θ * ‖y‖ ^ 2 / 4) * |f y|) * Real.exp (-θ * ‖y‖ ^ 2 / 4) := by
      rw [mul_right_comm, hexp, one_mul]
    _ ≤ ‖f‖ * Real.exp (-θ * ‖y‖ ^ 2 / 4) := hmul

/-- Characterization of norm bounds in `GaussianWeightedSpace N θ`: for `0 ≤ C`,
`‖f‖ ≤ C ↔ ∀ y, exp(θ ‖y‖² / 4) |f(y)| ≤ C`. -/
theorem norm_le_iff {f : GaussianWeightedSpace N θ} {C : ℝ} (hC : 0 ≤ C) :
    ‖f‖ ≤ C ↔ ∀ y, Real.exp (θ * ‖y‖ ^ 2 / 4) * |f y| ≤ C := by
  rw [← norm_toBCF, BoundedContinuousFunction.norm_le hC]
  refine forall_congr' fun y ↦ ?_
  rw [toBCF_apply, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]

/-- Construct an element of `GaussianWeightedSpace N θ` from a continuous function satisfying a
uniform Gaussian-weighted bound `exp(θ ‖y‖² / 4) |f(y)| ≤ C`. -/
def mkOfBound (f : EuclideanSpace ℝ (Fin N) → ℝ) (hf : Continuous f) {C : ℝ}
    (hC : ∀ y, Real.exp (θ * ‖y‖ ^ 2 / 4) * |f y| ≤ C) : GaussianWeightedSpace N θ :=
  ⟨BoundedContinuousFunction.ofNormedAddCommGroup
    (fun y ↦ Real.exp (θ * ‖y‖ ^ 2 / 4) * f y)
    (((continuous_const.mul (continuous_norm.pow 2)).div_const 4).rexp.mul hf)
    C
    (fun y ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact hC y)⟩

@[simp]
theorem mkOfBound_apply (f : EuclideanSpace ℝ (Fin N) → ℝ) (hf : Continuous f) {C : ℝ}
    (hC : ∀ y, Real.exp (θ * ‖y‖ ^ 2 / 4) * |f y| ≤ C) (y : EuclideanSpace ℝ (Fin N)) :
    mkOfBound (θ := θ) f hf hC y = f y := by
  rw [coe_apply]
  change Real.exp (-θ * ‖y‖ ^ 2 / 4) * (Real.exp (θ * ‖y‖ ^ 2 / 4) * f y) = f y
  rw [← mul_assoc, ← Real.exp_add]
  have h : -θ * ‖y‖ ^ 2 / 4 + θ * ‖y‖ ^ 2 / 4 = 0 := by ring
  rw [h, Real.exp_zero, one_mul]

/-- Norm bound for a function constructed via `mkOfBound`. -/
theorem norm_mkOfBound_le (f : EuclideanSpace ℝ (Fin N) → ℝ) (hf : Continuous f) {C : ℝ}
    (hC0 : 0 ≤ C) (hC : ∀ y, Real.exp (θ * ‖y‖ ^ 2 / 4) * |f y| ≤ C) :
    ‖mkOfBound (θ := θ) f hf hC‖ ≤ C := by
  rw [norm_le_iff hC0]
  intro y
  rw [mkOfBound_apply]
  exact hC y

private theorem exp_neg_max_weighted_le (N : ℕ) (θ : ℝ) (y : EuclideanSpace ℝ (Fin N)) :
    Real.exp (θ * ‖y‖ ^ 2 / 4) * |Real.exp (-max θ 0 * ‖y‖ ^ 2 / 4)| ≤ 1 := by
  rw [abs_of_pos (Real.exp_pos _), ← Real.exp_add, Real.exp_le_one_iff]
  have hsq : 0 ≤ ‖y‖ ^ 2 / 4 := by positivity
  have hm : θ ≤ max θ 0 := le_max_left θ 0
  nlinarith

/-- Every `GaussianWeightedSpace N θ` is nontrivial, witnessed by `0` and the decaying Gaussian
`y ↦ exp(-max θ 0 * ‖y‖² / 4)` evaluating to `1` at the origin. -/
instance instNontrivial (N : ℕ) (θ : ℝ) : Nontrivial (GaussianWeightedSpace N θ) := by
  refine ⟨⟨0, mkOfBound (θ := θ) (fun y ↦ Real.exp (-max θ 0 * ‖y‖ ^ 2 / 4))
    (((continuous_const.mul (continuous_norm.pow 2)).div_const 4).rexp)
    (exp_neg_max_weighted_le N θ), fun h ↦ ?_⟩⟩
  have h0 := DFunLike.congr_fun h 0
  simp at h0

/-- Pointwise bound in the weaker weight `θ₁ ≤ θ₂`:
`exp(θ₁ ‖y‖² / 4) |f(y)| ≤ ‖f‖_{θ₂}`. -/
private theorem weighted_le_of_le {θ₁ θ₂ : ℝ} (hθ : θ₁ ≤ θ₂)
    (f : GaussianWeightedSpace N θ₂) (y : EuclideanSpace ℝ (Fin N)) :
    Real.exp (θ₁ * ‖y‖ ^ 2 / 4) * |f y| ≤ ‖f‖ := by
  calc
    Real.exp (θ₁ * ‖y‖ ^ 2 / 4) * |f y|
      ≤ Real.exp (θ₂ * ‖y‖ ^ 2 / 4) * |f y| := by
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
        have hsq : 0 ≤ ‖y‖ ^ 2 / 4 := by positivity
        nlinarith
    _ ≤ ‖f‖ := exp_mul_abs_apply_le f y

/-- Continuous linear inclusion `X_{θ₂} →L[ℝ] X_{θ₁}` for `θ₁ ≤ θ₂`, acting as the identity on
underlying functions. -/
def inclusionL {θ₁ θ₂ : ℝ} (hθ : θ₁ ≤ θ₂) :
    GaussianWeightedSpace N θ₂ →L[ℝ] GaussianWeightedSpace N θ₁ :=
  LinearMap.mkContinuous
    ({ toFun := fun f ↦ mkOfBound (θ := θ₁) f f.continuous (weighted_le_of_le hθ f)
       map_add' := fun f g ↦ by ext y; simp
       map_smul' := fun c f ↦ by ext y; simp } :
      GaussianWeightedSpace N θ₂ →ₗ[ℝ] GaussianWeightedSpace N θ₁)
    1
    (fun f ↦ by
      rw [one_mul]
      exact norm_mkOfBound_le (θ := θ₁) f f.continuous (norm_nonneg f) (weighted_le_of_le hθ f))

@[simp]
theorem inclusionL_apply {θ₁ θ₂ : ℝ} (hθ : θ₁ ≤ θ₂)
    (f : GaussianWeightedSpace N θ₂) (y : EuclideanSpace ℝ (Fin N)) :
    inclusionL hθ f y = f y :=
  mkOfBound_apply (θ := θ₁) f f.continuous (weighted_le_of_le hθ f) y

/-- The monotonicity embedding `inclusionL hθ` has operator norm at most `1`. -/
theorem norm_inclusionL_le_one {θ₁ θ₂ : ℝ} (hθ : θ₁ ≤ θ₂) :
    ‖inclusionL (N := N) hθ‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

end Basic

section Integration

variable {N : ℕ} {θ : ℝ}

/-- Every element of `GaussianWeightedSpace N θ` with `θ > 0` is integrable on `ℝ^N`. -/
theorem integrable (hθ : 0 < θ) (f : GaussianWeightedSpace N θ) : Integrable f := by
  have hdom : Integrable (fun y : EuclideanSpace ℝ (Fin N) ↦
      ‖f‖ * Real.exp (-(θ / 4) * ‖y‖ ^ 2)) :=
    (integrable_exp_neg_mul_norm_sq (by positivity : 0 < θ / 4)).const_mul ‖f‖
  refine hdom.mono' f.continuous.aestronglyMeasurable (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, show -(θ / 4) * ‖y‖ ^ 2 = -θ * ‖y‖ ^ 2 / 4 by ring]
  exact abs_apply_le f y

/-- `L^1` bound in `X_θ`: for `θ > 0`, `∫ |f(y)| dy ≤ (4π / θ)^(N / 2) * ‖f‖`. -/
theorem integral_abs_le (hθ : 0 < θ) (f : GaussianWeightedSpace N θ) :
    ∫ y, |f y| ≤ (4 * Real.pi / θ) ^ ((N : ℝ) / 2) * ‖f‖ := by
  have hdom : Integrable (fun y : EuclideanSpace ℝ (Fin N) ↦
      ‖f‖ * Real.exp (-(θ / 4) * ‖y‖ ^ 2)) :=
    (integrable_exp_neg_mul_norm_sq (by positivity : 0 < θ / 4)).const_mul ‖f‖
  have hle : ∫ y, |f y| ≤ ∫ y : EuclideanSpace ℝ (Fin N), ‖f‖ * Real.exp (-(θ / 4) * ‖y‖ ^ 2) := by
    refine integral_mono (f.integrable hθ).abs hdom fun y ↦ ?_
    rw [show -(θ / 4) * ‖y‖ ^ 2 = -θ * ‖y‖ ^ 2 / 4 by ring]
    exact abs_apply_le f y
  refine hle.trans_eq ?_
  rw [integral_const_mul, integral_exp_neg_mul_norm_sq (by positivity : 0 < θ / 4),
    show Real.pi / (θ / 4) = 4 * Real.pi / θ by field_simp, mul_comm]

/-- Bound on the absolute value of the integral: for `θ > 0`,
`|∫ f| ≤ (4π / θ)^(N / 2) * ‖f‖`. -/
theorem abs_integral_le (hθ : 0 < θ) (f : GaussianWeightedSpace N θ) :
    |∫ y, f y| ≤ (4 * Real.pi / θ) ^ ((N : ℝ) / 2) * ‖f‖ :=
  (abs_integral_le_integral_abs (f := f)).trans (integral_abs_le hθ f)

/-- `L^r`-power integral bound in `X_θ`: for `θ > 0` and `1 ≤ r`,
`∫ |f(y)| ^ r dy ≤ (4π / (r * θ))^(N / 2) * ‖f‖ ^ r`. -/
theorem integral_abs_rpow_le (hθ : 0 < θ) {r : ℝ} (hr : 1 ≤ r) (f : GaussianWeightedSpace N θ) :
    ∫ y, |f y| ^ r ≤ (4 * Real.pi / (r * θ)) ^ ((N : ℝ) / 2) * ‖f‖ ^ r := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hdom : Integrable (fun y : EuclideanSpace ℝ (Fin N) ↦
      ‖f‖ ^ r * Real.exp (-(r * θ / 4) * ‖y‖ ^ 2)) :=
    (integrable_exp_neg_mul_norm_sq (by positivity : 0 < r * θ / 4)).const_mul (‖f‖ ^ r)
  have hpw : ∀ y : EuclideanSpace ℝ (Fin N),
      |f y| ^ r ≤ ‖f‖ ^ r * Real.exp (-(r * θ / 4) * ‖y‖ ^ 2) := fun y ↦ by
    calc
      |f y| ^ r ≤ (‖f‖ * Real.exp (-θ * ‖y‖ ^ 2 / 4)) ^ r :=
        rpow_le_rpow (abs_nonneg _) (abs_apply_le f y) hr0.le
      _ = ‖f‖ ^ r * (Real.exp (-θ * ‖y‖ ^ 2 / 4)) ^ r :=
        mul_rpow (norm_nonneg f) (Real.exp_pos _).le
      _ = ‖f‖ ^ r * Real.exp (-(r * θ / 4) * ‖y‖ ^ 2) := by
        rw [← Real.exp_mul]
        congr 2
        ring
  have hint : Integrable (fun y : EuclideanSpace ℝ (Fin N) ↦ |f y| ^ r) := by
    refine hdom.mono' ((f.continuous.abs.rpow_const fun _ ↦ Or.inr hr0.le).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg (abs_nonneg _) _)]
    exact hpw y
  calc
    ∫ y, |f y| ^ r ≤ ∫ y, ‖f‖ ^ r * Real.exp (-(r * θ / 4) * ‖y‖ ^ 2) :=
      integral_mono hint hdom hpw
    _ = (4 * Real.pi / (r * θ)) ^ ((N : ℝ) / 2) * ‖f‖ ^ r := by
      rw [integral_const_mul, integral_exp_neg_mul_norm_sq (by positivity : 0 < r * θ / 4),
        show Real.pi / (r * θ / 4) = 4 * Real.pi / (r * θ) by field_simp, mul_comm]

/-- Integration `f ↦ ∫ f` as a continuous linear functional `X_θ →L[ℝ] ℝ` for `θ > 0`. -/
def integralCLM (hθ : 0 < θ) : GaussianWeightedSpace N θ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    ({ toFun := fun f ↦ ∫ y, f y
       map_add' := fun f g ↦ by
         simpa [add_apply] using integral_add (f.integrable hθ) (g.integrable hθ)
       map_smul' := fun c f ↦ by
         simpa [smul_apply] using integral_const_mul c (fun y ↦ f y) } :
      GaussianWeightedSpace N θ →ₗ[ℝ] ℝ)
    ((4 * Real.pi / θ) ^ ((N : ℝ) / 2))
    (fun f ↦ by
      rw [Real.norm_eq_abs]
      exact abs_integral_le hθ f)

@[simp]
theorem integralCLM_apply (hθ : 0 < θ) (f : GaussianWeightedSpace N θ) :
    integralCLM hθ f = ∫ y, f y := by rfl

/-- Operator norm bound for `integralCLM`: `‖integralCLM hθ‖ ≤ (4π / θ)^(N / 2)`. -/
theorem norm_integralCLM_le (hθ : 0 < θ) :
    ‖integralCLM (N := N) hθ‖ ≤ (4 * Real.pi / θ) ^ ((N : ℝ) / 2) :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

end Integration

end GaussianWeightedSpace

/-! ### Part 4: Normalized Gaussian in `X_θ` and Spectral Projections `P`, `Q` -/

section OuGaussianX

/-- Pointwise bound showing `ouGaussian N ∈ X_θ` for `θ ≤ 1`. -/
private theorem ouGaussian_weighted_le {N : ℕ} {θ : ℝ} (hθ : θ ≤ 1)
    (y : EuclideanSpace ℝ (Fin N)) :
    Real.exp (θ * ‖y‖ ^ 2 / 4) * |ouGaussian N y| ≤ (4 * Real.pi) ^ (-(N : ℝ) / 2) := by
  rw [abs_of_pos (ouGaussian_pos N y), ouGaussian_def]
  calc
    Real.exp (θ * ‖y‖ ^ 2 / 4) * ((4 * Real.pi) ^ (-(N : ℝ) / 2) * Real.exp (-‖y‖ ^ 2 / 4))
      = (4 * Real.pi) ^ (-(N : ℝ) / 2) * Real.exp ((θ - 1) * ‖y‖ ^ 2 / 4) := by
        rw [mul_left_comm, ← Real.exp_add]
        congr 2
        ring
    _ ≤ (4 * Real.pi) ^ (-(N : ℝ) / 2) * 1 := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr ?_) (by positivity)
        have hsq : 0 ≤ ‖y‖ ^ 2 / 4 := by positivity
        nlinarith
    _ = (4 * Real.pi) ^ (-(N : ℝ) / 2) := mul_one _

/-- The normalized Gaussian `ρ` viewed as an element of `GaussianWeightedSpace N θ` for `θ ≤ 1`. -/
def ouGaussianX {N : ℕ} {θ : ℝ} (hθ : θ ≤ 1) : GaussianWeightedSpace N θ :=
  GaussianWeightedSpace.mkOfBound (θ := θ) (ouGaussian N)
    (contDiff_ouGaussian (k := ⊤) N).continuous
    (ouGaussian_weighted_le hθ)

@[simp]
theorem ouGaussianX_apply {N : ℕ} {θ : ℝ} (hθ : θ ≤ 1) (y : EuclideanSpace ℝ (Fin N)) :
    ouGaussianX hθ y = ouGaussian N y :=
  GaussianWeightedSpace.mkOfBound_apply _ _ _ y

/-- Exact `X_θ`-norm of `ouGaussianX`: `‖ρ‖_θ = (4π)^(-N/2)` for `θ ≤ 1`. -/
@[simp]
theorem norm_ouGaussianX {N : ℕ} {θ : ℝ} (hθ : θ ≤ 1) :
    ‖ouGaussianX (N := N) hθ‖ = (4 * Real.pi) ^ (-(N : ℝ) / 2) := by
  apply le_antisymm
  · exact GaussianWeightedSpace.norm_mkOfBound_le _ _ (by positivity) (ouGaussian_weighted_le hθ)
  · have h0 := GaussianWeightedSpace.exp_mul_abs_apply_le (ouGaussianX (N := N) hθ) 0
    simpa [ouGaussianX_apply, ouGaussian_def, abs_of_pos (by positivity : (0 : ℝ) <
      (4 * Real.pi) ^ (-(N : ℝ) / 2))] using h0

/-- The `X_θ`-norm of `ouGaussianX` is at most `1`. -/
theorem norm_ouGaussianX_le_one {N : ℕ} {θ : ℝ} (hθ : θ ≤ 1) :
    ‖ouGaussianX (N := N) hθ‖ ≤ 1 := by
  rw [norm_ouGaussianX]
  have h4π : (1 : ℝ) ≤ 4 * Real.pi := by nlinarith [Real.pi_gt_three]
  exact rpow_le_one_of_one_le_of_nonpos h4π (by linarith [Nat.cast_nonneg (α := ℝ) N])

end OuGaussianX

section SpectralProjections

variable {N : ℕ} {θ : ℝ}

/-- Rank-one spectral projection `P f = (∫ f) • ρ` on `GaussianWeightedSpace N θ` for
`0 < θ ≤ 1`. -/
def ouProjP (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    GaussianWeightedSpace N θ →L[ℝ] GaussianWeightedSpace N θ :=
  (GaussianWeightedSpace.integralCLM (N := N) hθ).smulRight (ouGaussianX hθ1)

/-- Complementary spectral projection `Q = I - P` onto mean-zero functions in
`GaussianWeightedSpace N θ` for `0 < θ ≤ 1`. -/
def ouProjQ (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    GaussianWeightedSpace N θ →L[ℝ] GaussianWeightedSpace N θ :=
  ContinuousLinearMap.id ℝ (GaussianWeightedSpace N θ) - ouProjP hθ hθ1

@[simp]
theorem ouProjP_apply (hθ : 0 < θ) (hθ1 : θ ≤ 1) (f : GaussianWeightedSpace N θ) :
    ouProjP hθ hθ1 f = (∫ y, f y) • ouGaussianX hθ1 := by rfl

@[simp]
theorem ouProjQ_apply (hθ : 0 < θ) (hθ1 : θ ≤ 1) (f : GaussianWeightedSpace N θ) :
    ouProjQ hθ hθ1 f = f - (∫ y, f y) • ouGaussianX hθ1 := by rfl

/-- Decomposition of the identity: `P + Q = I` on `X_θ`. -/
@[simp]
theorem ouProjP_add_ouProjQ (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    ouProjP (N := N) hθ hθ1 + ouProjQ (N := N) hθ hθ1 =
      ContinuousLinearMap.id ℝ (GaussianWeightedSpace N θ) := by
  ext f y
  simp

/-- Operator norm bound for `P`: `‖P‖ ≤ θ^(-N/2)` on `X_θ`. -/
theorem norm_ouProjP_le (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    ‖ouProjP (N := N) hθ hθ1‖ ≤ θ ^ (-(N : ℝ) / 2) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦ ?_
  rw [ouProjP_apply, norm_smul, Real.norm_eq_abs, norm_ouGaussianX]
  have h1 := GaussianWeightedSpace.abs_integral_le hθ f
  have hconst : (4 * Real.pi / θ) ^ ((N : ℝ) / 2) * (4 * Real.pi) ^ (-(N : ℝ) / 2) =
      θ ^ (-(N : ℝ) / 2) := by
    rw [div_rpow (by positivity) hθ.le, neg_div, rpow_neg (by positivity), rpow_neg hθ.le]
    field_simp
  calc
    |∫ y, f y| * (4 * Real.pi) ^ (-(N : ℝ) / 2)
      ≤ ((4 * Real.pi / θ) ^ ((N : ℝ) / 2) * ‖f‖) * (4 * Real.pi) ^ (-(N : ℝ) / 2) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = ((4 * Real.pi / θ) ^ ((N : ℝ) / 2) * (4 * Real.pi) ^ (-(N : ℝ) / 2)) * ‖f‖ := by ring
    _ = θ ^ (-(N : ℝ) / 2) * ‖f‖ := by rw [hconst]

/-- Operator norm bound for `Q`: `‖Q‖ ≤ 1 + θ^(-N/2)` on `X_θ`. -/
theorem norm_ouProjQ_le (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    ‖ouProjQ (N := N) hθ hθ1‖ ≤ 1 + θ ^ (-(N : ℝ) / 2) := by
  rw [ouProjQ]
  calc
    ‖ContinuousLinearMap.id ℝ (GaussianWeightedSpace N θ) - ouProjP hθ hθ1‖
      ≤ ‖ContinuousLinearMap.id ℝ (GaussianWeightedSpace N θ)‖ + ‖ouProjP hθ hθ1‖ :=
        norm_sub_le _ _
    _ ≤ 1 + θ ^ (-(N : ℝ) / 2) :=
        add_le_add ContinuousLinearMap.norm_id_le (norm_ouProjP_le hθ hθ1)

/-- Integral of `P f` equals the integral of `f`. -/
theorem integral_ouProjP (hθ : 0 < θ) (hθ1 : θ ≤ 1) (f : GaussianWeightedSpace N θ) :
    ∫ y, ouProjP hθ hθ1 f y = ∫ y, f y := by
  have hfun : (fun y ↦ ouProjP hθ hθ1 f y) = fun y ↦ (∫ z, f z) * ouGaussian N y := by
    funext y
    simp
  rw [hfun, integral_const_mul, integral_ouGaussian_eq_one, mul_one]

/-- Integral of `Q f` vanishes identically. -/
theorem integral_ouProjQ_eq_zero (hθ : 0 < θ) (hθ1 : θ ≤ 1) (f : GaussianWeightedSpace N θ) :
    ∫ y, ouProjQ hθ hθ1 f y = 0 := by
  have hsub : (fun y ↦ ouProjQ hθ hθ1 f y) = fun y ↦ f y - ouProjP hθ hθ1 f y := by
    funext y
    simp
  rw [hsub, integral_sub (f.integrable hθ) ((ouProjP hθ hθ1 f).integrable hθ),
    integral_ouProjP, sub_self]

/-- Idempotence of `P`: `P ∘ P = P`. -/
@[simp]
theorem ouProjP_comp_ouProjP (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    (ouProjP (N := N) hθ hθ1).comp (ouProjP hθ hθ1) = ouProjP hθ hθ1 := by
  apply ContinuousLinearMap.ext
  intro f
  rw [ContinuousLinearMap.comp_apply, ouProjP_apply, integral_ouProjP, ouProjP_apply]

/-- Orthogonality `P ∘ Q = 0`. -/
@[simp]
theorem ouProjP_comp_ouProjQ (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    (ouProjP (N := N) hθ hθ1).comp (ouProjQ hθ hθ1) = 0 := by
  apply ContinuousLinearMap.ext
  intro f
  rw [ContinuousLinearMap.comp_apply, ouProjP_apply, integral_ouProjQ_eq_zero, zero_smul]
  rfl

/-- Orthogonality `Q ∘ P = 0`. -/
@[simp]
theorem ouProjQ_comp_ouProjP (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    (ouProjQ (N := N) hθ hθ1).comp (ouProjP hθ hθ1) = 0 := by
  apply ContinuousLinearMap.ext
  intro f
  rw [ContinuousLinearMap.comp_apply, ouProjQ_apply, integral_ouProjP, ouProjP_apply, sub_self]
  rfl

/-- Idempotence of `Q`: `Q ∘ Q = Q`. -/
@[simp]
theorem ouProjQ_comp_ouProjQ (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    (ouProjQ (N := N) hθ hθ1).comp (ouProjQ hθ hθ1) = ouProjQ hθ hθ1 := by
  apply ContinuousLinearMap.ext
  intro f
  rw [ContinuousLinearMap.comp_apply, ouProjQ_apply, integral_ouProjQ_eq_zero, zero_smul, sub_zero]

/-- If `∫ f = 0`, then `Q f = f`. -/
theorem ouProjQ_eq_self_of_integral_eq_zero (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    {f : GaussianWeightedSpace N θ} (hf : ∫ y, f y = 0) :
    ouProjQ hθ hθ1 f = f := by
  rw [ouProjQ_apply, hf, zero_smul, sub_zero]

end SpectralProjections

end TauCeti.PDE
