module

public import PaperLib.NumericalAnalysis.FiniteElement.TaylorHood
public import PaperLib.NumericalAnalysis.SaddlePoint.Eigenproblem
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Nitsche Boundary Penalty Coercivity, Trace Eigenvalue Bounds, and Shifted-Boundary Estimates

Reusable mathematical infrastructure for Nitsche boundary-penalty finite element formulations,
discrete generalized trace eigenvalue problems, and Shifted Boundary Method (SBM) geometric
projections and Taylor consistency bounds:

1. **Planar Nitsche boundary-penalty bilinear form and energy norm** (`nitscheBulkGradInner`,
   `nitscheEnergyNormSq`, `nitscheBilinear`): Frobenius gradient inner product, weighted bulk-plus-
   boundary energy norm squared, and symmetric Nitsche boundary-penalty bilinear form on `Vec2`
   with symmetry, diagonal energy identity, and scaling properties.
2. **Young's inequality and Nitsche coercivity** (`two_mul_le_inv_mul_add_mul`,
   `two_mul_integral_inner_normalDeriv_le`, `nitscheBilinear_coercive`,
   `nitscheBilinear_coercive_optimal`): weighted Young absorption of boundary normal-derivative
   cross terms yielding both the rational coercivity constant `(lam - C) / (2 * lam)` and the
   optimal coercivity constant `1 - Real.sqrt (C / lam)` whenever `0 < C < lam`.
3. **Non-coercivity and optimal-threshold sharpness witnesses**
   (`exists_nitscheBilinear_not_coercive_of_le`, `exists_nitscheBilinear_optimal_attained`):
   explicit planar linear divergence-free Couette witnesses demonstrating loss of coercivity for
   `0 ≤ lam ≤ C` and exact attainment of `1 - Real.sqrt (C / lam)` for `0 < C < lam`.
4. **Generalized symmetric trace eigenproblem** (`IsGeneralizedEigenpair`,
   `generalizedRayleighQuotient`, `maxGeneralizedEigenvalue`,
   `rayleighQuotient_le_of_isGeneralizedEigenpair`, `traceQuadForm_le_maxEigenvalue`,
   `penalty_gt_maxGeneralizedEigenvalue`): spectral congruence reduction via the positive-definite
   matrix square root showing `K v = Λ M v` has nonnegative eigenvalues bounded by `C = max Λ` and
   guaranteeing coercivity for `lam = γ * C > C` when `γ > 1` and `C > 0`.
5. **Shifted Boundary Method projection and linear Taylor remainder** (`shiftedDistanceVec`,
   `shiftedLinearTaylor`, `norm_sub_shiftedLinearTaylor_le`, `normalProjectionStep`,
   `dampedNormalStep`, `dampedNormalStep_eq_self_iff`, `abs_dampedNormalStep_le`): second-order
   `O(‖d‖²)` Taylor remainder bound via the integral remainder, fixed-point equivalence of damped
   normal projection with the zero level set, and linear/quadratic signed-distance residual decay.

## Main declarations

* Nitsche forms: `nitscheBulkGradInner`, `nitscheEnergyNormSq`, `nitscheBilinear`,
  `nitscheBilinear_symm`, `nitscheBilinear_self_eq`.
* Coercivity bounds: `two_mul_le_inv_mul_add_mul`, `two_mul_abs_inner_le_inv_mul_add_mul`,
  `two_mul_integral_inner_normalDeriv_le`, `nitscheBilinear_coercive`,
  `nitscheBilinear_coercive_optimal`, `nitscheCoercivityConst_pos`,
  `nitscheOptimalCoercivityConst_pos`, `nitscheCoercivityConst_lt_optimal`.
* Sharpness witnesses: `nitscheTestDomain`, `nitscheTestBoundary`, `nitscheTestBoundaryMeasure`,
  `nitscheTestNormal`, `exists_nitscheBilinear_not_coercive_of_le`,
  `exists_nitscheBilinear_optimal_attained`.
* Generalized trace eigenproblem: `IsGeneralizedEigenpair`, `generalizedRayleighQuotient`,
  `maxGeneralizedEigenvalue`, `rayleighQuotient_le_of_isGeneralizedEigenpair`,
  `generalizedRayleighQuotient_le_maxGeneralizedEigenvalue`, `traceQuadForm_le_maxEigenvalue`,
  `euclideanTraceQuadForm_le_maxEigenvalue`, `penalty_gt_maxGeneralizedEigenvalue`,
  `nitscheCoercive_of_traceEigenvalue`, `exists_traceEigenproblem_fin_two`.
* Shifted Boundary Method: `shiftedDistanceVec`, `shiftedLinearTaylor`,
  `sub_shiftedLinearTaylor_eq_integral`, `norm_sub_shiftedLinearTaylor_le`,
  `norm_sub_shiftedLinearTaylor_distanceVec_le`, `normalProjectionStep`, `dampedNormalStep`,
  `dampedNormalStep_eq_relaxedStep`, `dampedNormalStep_eq_self_iff`,
  `norm_dampedNormalStep_sub_self`, `shiftedLinearTaylor_dampedNormalStep`,
  `abs_dampedNormalStep_le`, `abs_dampedNormalStep_le_of_norm_gradient_eq_one`,
  `abs_dampedNormalStep_le_contract`, `abs_dampedNormalStep_one_le_quadratic`,
  `dampedNormalStep_affine_eq`, `exists_dampedNormalStep_disk_witness`.
-/

@[expose] public section

namespace FiniteElement.NitschePenalty

open PaperLib.FiniteElement.TaylorHood Matrix MeasureTheory
open scoped Gradient InnerProductSpace Matrix

/-! ### 1. Planar Nitsche Boundary-Penalty Bilinear Form and Energy Norm -/

section NitscheForms

/-- Bulk Frobenius gradient inner product `∇u(x) : ∇v(x)` of two planar vector fields. -/
noncomputable def nitscheBulkGradInner (u v : Vec2 → Vec2) (x : Vec2) : ℝ :=
  ⟪grad2D (fun y ↦ u y 0) x, grad2D (fun y ↦ v y 0) x⟫_ℝ +
  ⟪grad2D (fun y ↦ u y 1) x, grad2D (fun y ↦ v y 1) x⟫_ℝ

/-- Definitional expansion of `nitscheBulkGradInner`. -/
theorem nitscheBulkGradInner_def (u v : Vec2 → Vec2) (x : Vec2) :
    nitscheBulkGradInner u v x =
      ⟪grad2D (fun y ↦ u y 0) x, grad2D (fun y ↦ v y 0) x⟫_ℝ +
      ⟪grad2D (fun y ↦ u y 1) x, grad2D (fun y ↦ v y 1) x⟫_ℝ := rfl

/-- `nitscheBulkGradInner` agrees identically with `gradColon2D`. -/
theorem nitscheBulkGradInner_eq_gradColon2D (u v : Vec2 → Vec2) (x : Vec2) :
    nitscheBulkGradInner u v x = gradColon2D u v x := rfl

/-- Symmetry of the bulk Frobenius gradient inner product `nitscheBulkGradInner`. -/
theorem nitscheBulkGradInner_comm (u v : Vec2 → Vec2) (x : Vec2) :
    nitscheBulkGradInner u v x = nitscheBulkGradInner v u x := by
  simp only [nitscheBulkGradInner_def, real_inner_comm]

/-- Diagonal squared-norm formula for `nitscheBulkGradInner u u x`. -/
theorem nitscheBulkGradInner_self_eq (u : Vec2 → Vec2) (x : Vec2) :
    nitscheBulkGradInner u u x =
      ‖grad2D (fun y ↦ u y 0) x‖ ^ 2 + ‖grad2D (fun y ↦ u y 1) x‖ ^ 2 := by
  rw [nitscheBulkGradInner_def, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

/-- Pointwise nonnegativity of the diagonal bulk gradient density `nitscheBulkGradInner u u x`. -/
theorem nitscheBulkGradInner_self_nonneg (u : Vec2 → Vec2) (x : Vec2) :
    0 ≤ nitscheBulkGradInner u u x := by
  rw [nitscheBulkGradInner_self_eq]; positivity

private lemma grad2D_add {φ ψ : Vec2 → ℝ} {x : Vec2}
    (hφ : HasScalarPartialsAt2D φ x) (hψ : HasScalarPartialsAt2D ψ x) :
    grad2D (fun y ↦ φ y + ψ y) x = grad2D φ x + grad2D ψ x := by
  ext i; fin_cases i <;> [exact partialX_add hφ hψ; exact partialY_add hφ hψ]

private lemma grad2D_smul (c : ℝ) {φ : Vec2 → ℝ} {x : Vec2} (hφ : HasScalarPartialsAt2D φ x) :
    grad2D (fun y ↦ c * φ y) x = c • grad2D φ x := by
  ext i; fin_cases i <;> [exact partialX_smul c hφ; exact partialY_smul c hφ]

/-- Left additivity of `nitscheBulkGradInner` under coordinate-partial differentiability. -/
theorem nitscheBulkGradInner_add_left {u₁ u₂ v : Vec2 → Vec2} {x : Vec2}
    (h₁ : HasCoordPartialsAt2D u₁ x) (h₂ : HasCoordPartialsAt2D u₂ x) :
    nitscheBulkGradInner (u₁ + u₂) v x =
      nitscheBulkGradInner u₁ v x + nitscheBulkGradInner u₂ v x := by
  simp only [nitscheBulkGradInner_def, Pi.add_apply, PiLp.add_apply]
  rw [grad2D_add h₁.1 h₂.1, grad2D_add h₁.2 h₂.2, inner_add_left, inner_add_left]; ring

/-- Left scalar linearity of `nitscheBulkGradInner` under coordinate-partial differentiability. -/
theorem nitscheBulkGradInner_smul_left (c : ℝ) {u v : Vec2 → Vec2} {x : Vec2}
    (hu : HasCoordPartialsAt2D u x) :
    nitscheBulkGradInner (c • u) v x = c * nitscheBulkGradInner u v x := by
  simp only [nitscheBulkGradInner_def, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul]
  rw [grad2D_smul c hu.1, grad2D_smul c hu.2, real_inner_smul_left, real_inner_smul_left]; ring

/-- Weighted Nitsche energy norm squared
`‖u‖_{1, h}^2 = ∫_Ω ∇u : ∇u dμΩ + lam ∫_Γ ‖u‖^2 dμΓ`. -/
noncomputable def nitscheEnergyNormSq (Ω Γ : Set Vec2) (μΩ μΓ : Measure Vec2)
    (lam : ℝ) (u : Vec2 → Vec2) : ℝ :=
  ∫ x in Ω, nitscheBulkGradInner u u x ∂μΩ + lam * ∫ x in Γ, ‖u x‖ ^ 2 ∂μΓ

/-- Definitional expansion of `nitscheEnergyNormSq`. -/
theorem nitscheEnergyNormSq_def (Ω Γ : Set Vec2) (μΩ μΓ : Measure Vec2)
    (lam : ℝ) (u : Vec2 → Vec2) :
    nitscheEnergyNormSq Ω Γ μΩ μΓ lam u =
      ∫ x in Ω, nitscheBulkGradInner u u x ∂μΩ + lam * ∫ x in Γ, ‖u x‖ ^ 2 ∂μΓ := rfl

/-- Nonnegativity of `nitscheEnergyNormSq` whenever the penalty parameter `lam` is nonnegative. -/
theorem nitscheEnergyNormSq_nonneg (Ω Γ : Set Vec2) (μΩ μΓ : Measure Vec2)
    {lam : ℝ} (hlam : 0 ≤ lam) (u : Vec2 → Vec2) :
    0 ≤ nitscheEnergyNormSq Ω Γ μΩ μΓ lam u := by
  rw [nitscheEnergyNormSq_def]
  exact add_nonneg (integral_nonneg (nitscheBulkGradInner_self_nonneg u))
    (mul_nonneg hlam (integral_nonneg fun x ↦ sq_nonneg (‖u x‖)))

/-- Quadratic scaling of `nitscheEnergyNormSq` under scalar multiplication `c • u`. -/
theorem nitscheEnergyNormSq_smul {Ω : Set Vec2} (hΩ : MeasurableSet Ω) (Γ : Set Vec2)
    (μΩ μΓ : Measure Vec2) (lam c : ℝ) {u : Vec2 → Vec2}
    (hu : ∀ x ∈ Ω, HasCoordPartialsAt2D u x) :
    nitscheEnergyNormSq Ω Γ μΩ μΓ lam (c • u) =
      c ^ 2 * nitscheEnergyNormSq Ω Γ μΩ μΓ lam u := by
  rw [nitscheEnergyNormSq_def, nitscheEnergyNormSq_def]
  have hbulk : ∫ x in Ω, nitscheBulkGradInner (c • u) (c • u) x ∂μΩ =
      c ^ 2 * ∫ x in Ω, nitscheBulkGradInner u u x ∂μΩ := by
    have hcongr : ∫ x in Ω, nitscheBulkGradInner (c • u) (c • u) x ∂μΩ =
        ∫ x in Ω, c ^ 2 * nitscheBulkGradInner u u x ∂μΩ := by
      refine setIntegral_congr_fun hΩ fun x hx ↦ ?_
      rw [nitscheBulkGradInner_smul_left c (hu x hx), nitscheBulkGradInner_comm,
        nitscheBulkGradInner_smul_left c (hu x hx), nitscheBulkGradInner_comm]
      ring
    rw [hcongr, integral_const_mul]
  have hbdry : ∫ x in Γ, ‖(c • u) x‖ ^ 2 ∂μΓ = c ^ 2 * ∫ x in Γ, ‖u x‖ ^ 2 ∂μΓ := by
    simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, integral_const_mul]
  rw [hbulk, hbdry]; ring

/-- Symmetric Nitsche boundary-penalty bilinear form
`a_h(u, v) = ∫_Ω ∇u : ∇v dμΩ - ∫_Γ ⟨∂u/∂n, v⟩ dμΓ - ∫_Γ ⟨u, ∂v/∂n⟩ dμΓ + lam ∫_Γ ⟨u, v⟩ dμΓ`. -/
noncomputable def nitscheBilinear (Ω Γ : Set Vec2) (μΩ μΓ : Measure Vec2)
    (n : Vec2 → Vec2) (lam : ℝ) (u v : Vec2 → Vec2) : ℝ :=
  ∫ x in Ω, nitscheBulkGradInner u v x ∂μΩ -
  ∫ x in Γ, ⟪normalDerivVec2D u n x, v x⟫_ℝ ∂μΓ -
  ∫ x in Γ, ⟪u x, normalDerivVec2D v n x⟫_ℝ ∂μΓ +
  lam * ∫ x in Γ, ⟪u x, v x⟫_ℝ ∂μΓ

/-- Definitional expansion of `nitscheBilinear`. -/
theorem nitscheBilinear_def (Ω Γ : Set Vec2) (μΩ μΓ : Measure Vec2)
    (n : Vec2 → Vec2) (lam : ℝ) (u v : Vec2 → Vec2) :
    nitscheBilinear Ω Γ μΩ μΓ n lam u v =
      ∫ x in Ω, nitscheBulkGradInner u v x ∂μΩ -
      ∫ x in Γ, ⟪normalDerivVec2D u n x, v x⟫_ℝ ∂μΓ -
      ∫ x in Γ, ⟪u x, normalDerivVec2D v n x⟫_ℝ ∂μΓ +
      lam * ∫ x in Γ, ⟪u x, v x⟫_ℝ ∂μΓ := rfl

/-- Unconditional symmetry `a_h(u, v) = a_h(v, u)` of `nitscheBilinear`. -/
theorem nitscheBilinear_symm (Ω Γ : Set Vec2) (μΩ μΓ : Measure Vec2)
    (n : Vec2 → Vec2) (lam : ℝ) (u v : Vec2 → Vec2) :
    nitscheBilinear Ω Γ μΩ μΓ n lam u v = nitscheBilinear Ω Γ μΩ μΓ n lam v u := by
  have h1 : ∫ x in Ω, nitscheBulkGradInner u v x ∂μΩ = ∫ x in Ω, nitscheBulkGradInner v u x ∂μΩ :=
    integral_congr_ae (Filter.Eventually.of_forall fun x ↦ nitscheBulkGradInner_comm u v x)
  have h2 : ∫ x in Γ, ⟪normalDerivVec2D u n x, v x⟫_ℝ ∂μΓ =
      ∫ x in Γ, ⟪v x, normalDerivVec2D u n x⟫_ℝ ∂μΓ :=
    integral_congr_ae (Filter.Eventually.of_forall fun x ↦ real_inner_comm _ _)
  have h3 : ∫ x in Γ, ⟪u x, normalDerivVec2D v n x⟫_ℝ ∂μΓ =
      ∫ x in Γ, ⟪normalDerivVec2D v n x, u x⟫_ℝ ∂μΓ :=
    integral_congr_ae (Filter.Eventually.of_forall fun x ↦ real_inner_comm _ _)
  have h4 : ∫ x in Γ, ⟪u x, v x⟫_ℝ ∂μΓ = ∫ x in Γ, ⟪v x, u x⟫_ℝ ∂μΓ :=
    integral_congr_ae (Filter.Eventually.of_forall fun x ↦ real_inner_comm _ _)
  rw [nitscheBilinear_def, nitscheBilinear_def, h1, h2, h3, h4]; ring

/-- Exact diagonal energy identity
`a_h(u, u) = ‖u‖_{1, h}^2 - 2 ∫_Γ ⟨∂u/∂n, u⟩ dμΓ`. -/
theorem nitscheBilinear_self_eq (Ω Γ : Set Vec2) (μΩ μΓ : Measure Vec2)
    (n : Vec2 → Vec2) (lam : ℝ) (u : Vec2 → Vec2) :
    nitscheBilinear Ω Γ μΩ μΓ n lam u u =
      nitscheEnergyNormSq Ω Γ μΩ μΓ lam u -
        2 * ∫ x in Γ, ⟪normalDerivVec2D u n x, u x⟫_ℝ ∂μΓ := by
  rw [nitscheBilinear_def, nitscheEnergyNormSq_def]
  simp_rw [real_inner_comm (u _) (normalDerivVec2D u n _), real_inner_self_eq_norm_sq]; ring

end NitscheForms

/-! ### 2. Young's Inequality, Boundary Trace Absorption, and Nitsche Coercivity -/

section NitscheCoercivity

/-- Weighted Young inequality `2 a b ≤ ε⁻¹ a² + ε b²` for any `ε > 0` and `a, b : ℝ`. -/
theorem two_mul_le_inv_mul_add_mul {ε : ℝ} (hε : 0 < ε) (a b : ℝ) :
    2 * a * b ≤ ε⁻¹ * a ^ 2 + ε * b ^ 2 := by
  have hsq : 0 ≤ (a - ε * b) ^ 2 := sq_nonneg (a - ε * b)
  have hid : ε⁻¹ * a ^ 2 + ε * b ^ 2 - 2 * a * b = ε⁻¹ * (a - ε * b) ^ 2 := by
    field_simp [hε.ne']; ring
  have hnonneg : 0 ≤ ε⁻¹ * (a - ε * b) ^ 2 := mul_nonneg (inv_nonneg.mpr hε.le) hsq
  linarith

/-- Weighted inner-product Young inequality `2 |⟪x, y⟫| ≤ ε⁻¹ ‖x‖² + ε ‖y‖²` for `ε > 0`. -/
theorem two_mul_abs_inner_le_inv_mul_add_mul {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] {ε : ℝ} (hε : 0 < ε) (x y : H) :
    2 * |⟪x, y⟫_ℝ| ≤ ε⁻¹ * ‖x‖ ^ 2 + ε * ‖y‖ ^ 2 := by
  have hcs : 2 * |⟪x, y⟫_ℝ| ≤ 2 * ‖x‖ * ‖y‖ := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm x y) (by norm_num)
  exact hcs.trans (two_mul_le_inv_mul_add_mul hε ‖x‖ ‖y‖)

/-- Planar boundary Cauchy–Schwarz and weighted Young bound:
`2 ∫_Γ ⟨∂u/∂n, u⟩ dμΓ ≤ ε⁻¹ ∫_Γ ‖∂u/∂n‖² dμΓ + ε ∫_Γ ‖u‖² dμΓ` for `ε > 0`. -/
theorem two_mul_integral_inner_normalDeriv_le {Γ : Set Vec2} {μΓ : Measure Vec2}
    {n u : Vec2 → Vec2} {ε : ℝ} (hε : 0 < ε)
    (hint_inner : IntegrableOn (fun x ↦ ⟪normalDerivVec2D u n x, u x⟫_ℝ) Γ μΓ)
    (hint_nd : IntegrableOn (fun x ↦ ‖normalDerivVec2D u n x‖ ^ 2) Γ μΓ)
    (hint_u : IntegrableOn (fun x ↦ ‖u x‖ ^ 2) Γ μΓ) :
    2 * ∫ x in Γ, ⟪normalDerivVec2D u n x, u x⟫_ℝ ∂μΓ ≤
      ε⁻¹ * ∫ x in Γ, ‖normalDerivVec2D u n x‖ ^ 2 ∂μΓ +
        ε * ∫ x in Γ, ‖u x‖ ^ 2 ∂μΓ := by
  have hpt : ∀ x : Vec2, 2 * ⟪normalDerivVec2D u n x, u x⟫_ℝ ≤
      ε⁻¹ * ‖normalDerivVec2D u n x‖ ^ 2 + ε * ‖u x‖ ^ 2 := fun x ↦
    (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)).trans
      (two_mul_abs_inner_le_inv_mul_add_mul hε (normalDerivVec2D u n x) (u x))
  have hmono := integral_mono (hint_inner.const_mul 2)
    ((hint_nd.const_mul ε⁻¹).add (hint_u.const_mul ε)) hpt
  simp_rw [Pi.add_apply] at hmono
  rw [integral_const_mul, integral_add (hint_nd.const_mul ε⁻¹) (hint_u.const_mul ε),
    integral_const_mul, integral_const_mul] at hmono
  exact hmono

/-- Positivity of the optimal Nitsche coercivity constant `1 - √(C / lam)` for `0 < C < lam`. -/
theorem nitscheOptimalCoercivityConst_pos {C lam : ℝ} (hC : 0 < C) (hClam : C < lam) :
    0 < 1 - Real.sqrt (C / lam) := by
  have hlam : 0 < lam := lt_trans hC hClam
  have hlt1 : Real.sqrt (C / lam) < 1 :=
    (Real.sqrt_lt' one_pos).mpr (by simpa using (div_lt_one hlam).mpr hClam)
  linarith

/-- Positivity of the rational Nitsche coercivity constant `(lam - C) / (2 * lam)` for
`0 < C < lam`. -/
theorem nitscheCoercivityConst_pos {C lam : ℝ} (hC : 0 < C) (hClam : C < lam) :
    0 < (lam - C) / (2 * lam) :=
  div_pos (sub_pos.mpr hClam) (by linarith)

/-- Strict comparison `(lam - C) / (2 * lam) < 1 - √(C / lam)` between the rational and optimal
Nitsche coercivity constants for `0 < C < lam`. -/
theorem nitscheCoercivityConst_lt_optimal {C lam : ℝ} (hC : 0 < C) (hClam : C < lam) :
    (lam - C) / (2 * lam) < 1 - Real.sqrt (C / lam) := by
  have hlam : 0 < lam := lt_trans hC hClam
  set r : ℝ := Real.sqrt (C / lam)
  have hr_lt : r < 1 := (Real.sqrt_lt' one_pos).mpr (by simpa using (div_lt_one hlam).mpr hClam)
  have hr_sq : r ^ 2 = C / lam := Real.sq_sqrt (div_pos hC hlam).le
  have hsq_pos : 0 < (1 - r) ^ 2 := sq_pos_of_pos (sub_pos.mpr hr_lt)
  have hratio : (lam - C) / (2 * lam) = (1 - r ^ 2) / 2 := by rw [hr_sq]; field_simp [hlam.ne']
  rw [hratio]; linarith

/-- **Optimal Nitsche coercivity theorem**: under the inverse-trace bound
`∫_Γ ‖∂u/∂n‖² dμΓ ≤ C ∫_Ω ∇u : ∇u dμΩ` with `0 < C < lam`, the Nitsche bilinear form is coercive
with optimal constant `1 - √(C / lam) > 0`. -/
theorem nitscheBilinear_coercive_optimal {Ω Γ : Set Vec2} {μΩ μΓ : Measure Vec2}
    {n : Vec2 → Vec2} {C lam : ℝ} (hC : 0 < C) (hClam : C < lam) {u : Vec2 → Vec2}
    (hint_inner : IntegrableOn (fun x ↦ ⟪normalDerivVec2D u n x, u x⟫_ℝ) Γ μΓ)
    (hint_nd : IntegrableOn (fun x ↦ ‖normalDerivVec2D u n x‖ ^ 2) Γ μΓ)
    (hint_u : IntegrableOn (fun x ↦ ‖u x‖ ^ 2) Γ μΓ)
    (htrace : ∫ x in Γ, ‖normalDerivVec2D u n x‖ ^ 2 ∂μΓ ≤
      C * ∫ x in Ω, nitscheBulkGradInner u u x ∂μΩ) :
    (1 - Real.sqrt (C / lam)) * nitscheEnergyNormSq Ω Γ μΩ μΓ lam u ≤
      nitscheBilinear Ω Γ μΩ μΓ n lam u u := by
  have hlam : 0 < lam := lt_trans hC hClam
  set X : ℝ := ∫ x in Ω, nitscheBulkGradInner u u x ∂μΩ
  set Y : ℝ := ∫ x in Γ, ‖u x‖ ^ 2 ∂μΓ
  set Z : ℝ := ∫ x in Γ, ‖normalDerivVec2D u n x‖ ^ 2 ∂μΓ
  set ε : ℝ := Real.sqrt (C * lam)
  have hε : 0 < ε := Real.sqrt_pos.mpr (mul_pos hC hlam)
  have hyoung := two_mul_integral_inner_normalDeriv_le hε hint_inner hint_nd hint_u
  change 2 * ∫ x in Γ, ⟪normalDerivVec2D u n x, u x⟫_ℝ ∂μΓ ≤ ε⁻¹ * Z + ε * Y at hyoung
  have hZ_bound : ε⁻¹ * Z ≤ ε⁻¹ * (C * X) :=
    mul_le_mul_of_nonneg_left htrace (inv_nonneg.mpr hε.le)
  have hcoeff1 : ε⁻¹ * C = Real.sqrt (C / lam) := by
    calc ε⁻¹ * C = √((C * lam)⁻¹) * √(C ^ 2) := by rw [Real.sqrt_inv, Real.sqrt_sq hC.le]
      _ = √((C * lam)⁻¹ * C ^ 2) := (Real.sqrt_mul (by positivity) _).symm
      _ = √(C / lam) := by congr 1; field_simp [hC.ne', hlam.ne']
  have hcoeff2 : ε = Real.sqrt (C / lam) * lam := by
    calc ε = √(C * lam) := rfl
      _ = √(C / lam * lam ^ 2) := by congr 1; field_simp [hlam.ne']
      _ = √(C / lam) * √(lam ^ 2) := Real.sqrt_mul (div_pos hC hlam).le _
      _ = √(C / lam) * lam := by rw [Real.sqrt_sq hlam.le]
  rw [nitscheBilinear_self_eq, nitscheEnergyNormSq_def]
  change (1 - Real.sqrt (C / lam)) * (X + lam * Y) ≤
    X + lam * Y - 2 * ∫ x in Γ, ⟪normalDerivVec2D u n x, u x⟫_ℝ ∂μΓ
  have hcomb : 2 * ∫ x in Γ, ⟪normalDerivVec2D u n x, u x⟫_ℝ ∂μΓ ≤
      Real.sqrt (C / lam) * X + Real.sqrt (C / lam) * lam * Y := by
    calc 2 * ∫ x in Γ, ⟪normalDerivVec2D u n x, u x⟫_ℝ ∂μΓ
        ≤ ε⁻¹ * Z + ε * Y := hyoung
      _ ≤ ε⁻¹ * (C * X) + ε * Y := add_le_add_left hZ_bound (ε * Y)
      _ = Real.sqrt (C / lam) * X + Real.sqrt (C / lam) * lam * Y := by
          rw [← mul_assoc, hcoeff1, hcoeff2]
  linarith

/-- **Rational Nitsche coercivity theorem**: under the inverse-trace bound
`∫_Γ ‖∂u/∂n‖² dμΓ ≤ C ∫_Ω ∇u : ∇u dμΩ` with `0 < C < lam`, the Nitsche bilinear form is coercive
with rational constant `(lam - C) / (2 * lam) > 0`. -/
theorem nitscheBilinear_coercive {Ω Γ : Set Vec2} {μΩ μΓ : Measure Vec2}
    {n : Vec2 → Vec2} {C lam : ℝ} (hC : 0 < C) (hClam : C < lam) {u : Vec2 → Vec2}
    (hint_inner : IntegrableOn (fun x ↦ ⟪normalDerivVec2D u n x, u x⟫_ℝ) Γ μΓ)
    (hint_nd : IntegrableOn (fun x ↦ ‖normalDerivVec2D u n x‖ ^ 2) Γ μΓ)
    (hint_u : IntegrableOn (fun x ↦ ‖u x‖ ^ 2) Γ μΓ)
    (htrace : ∫ x in Γ, ‖normalDerivVec2D u n x‖ ^ 2 ∂μΓ ≤
      C * ∫ x in Ω, nitscheBulkGradInner u u x ∂μΩ) :
    ((lam - C) / (2 * lam)) * nitscheEnergyNormSq Ω Γ μΩ μΓ lam u ≤
      nitscheBilinear Ω Γ μΩ μΓ n lam u u := by
  have hopt := nitscheBilinear_coercive_optimal hC hClam hint_inner hint_nd hint_u htrace
  have hcle : (lam - C) / (2 * lam) ≤ 1 - Real.sqrt (C / lam) :=
    (nitscheCoercivityConst_lt_optimal hC hClam).le
  exact (mul_le_mul_of_nonneg_right hcle
    (nitscheEnergyNormSq_nonneg Ω Γ μΩ μΓ (lt_trans hC hClam).le u)).trans hopt

end NitscheCoercivity

/-! ### 3. Non-Coercivity and Optimal-Threshold Sharpness Witnesses -/

section NitscheSharpness

/-- Rectangular test domain `(0, 1) × (0, C⁻¹)` used to witness sharpness of the Nitsche trace
threshold `lam > C`. -/
def nitscheTestDomain (C : ℝ) : Set Vec2 :=
  {x : Vec2 | x 0 ∈ Set.Ioo 0 1 ∧ x 1 ∈ Set.Ioo 0 C⁻¹}

/-- Top horizontal boundary segment `(0, 1) × {C⁻¹}` of `nitscheTestDomain C`. -/
def nitscheTestBoundary (C : ℝ) : Set Vec2 :=
  {x : Vec2 | x 0 ∈ Set.Ioo 0 1 ∧ x 1 = C⁻¹}

/-- One-dimensional arc-length pushforward measure along `nitscheTestBoundary C`. -/
noncomputable def nitscheTestBoundaryMeasure (C : ℝ) : Measure Vec2 :=
  Measure.map (fun t : ℝ ↦ vec2 t C⁻¹) ((volume : Measure ℝ).restrict (Set.Ioo 0 1))

/-- Constant upward unit normal `(0, 1)` along `nitscheTestBoundary C`. -/
def nitscheTestNormal : Vec2 → Vec2 := fun _ ↦ vec2 0 1

private lemma volume_nitscheTestDomain {C : ℝ} (hC : 0 < C) :
    (volume : Measure Vec2).real (nitscheTestDomain C) = C⁻¹ := by
  let rect : Set (Fin 2 → ℝ) := Set.univ.pi fun i ↦ if i = 0 then Set.Ioo 0 1 else Set.Ioo 0 C⁻¹
  have hpre : (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹' rect = nitscheTestDomain C := by
    ext x; simp [rect, nitscheTestDomain, Fin.forall_fin_two]
  have hm : MeasurableSet rect :=
    MeasurableSet.univ_pi fun i ↦ by split_ifs <;> exact measurableSet_Ioo
  have hvol : (volume : Measure Vec2) (nitscheTestDomain C) = ENNReal.ofReal C⁻¹ := by
    rw [← hpre,
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).measure_preimage
        hm.nullMeasurableSet]
    change (Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ)) rect = _
    rw [Measure.pi_pi]
    simp [Fin.prod_univ_two, Real.volume_Ioo, one_mul, show C⁻¹ - 0 = C⁻¹ by ring]
  rw [measureReal_def, hvol, ENNReal.toReal_ofReal (inv_nonneg.mpr hC.le)]

private lemma measurableSet_nitscheTestBoundary (C : ℝ) :
    MeasurableSet (nitscheTestBoundary C) := by
  have heq : nitscheTestBoundary C =
      (fun x : Vec2 ↦ x 0) ⁻¹' Set.Ioo 0 1 ∩ (fun x : Vec2 ↦ x 1) ⁻¹' {C⁻¹} := rfl
  rw [heq]
  exact ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable measurableSet_Ioo).inter
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable (measurableSet_singleton _))

private lemma nitscheTestBoundaryMeasure_apply (C : ℝ) :
    nitscheTestBoundaryMeasure C (nitscheTestBoundary C) = 1 := by
  let γ : ℝ → Vec2 := fun t ↦ vec2 t C⁻¹
  have hγ_cont : Continuous γ :=
    Continuous.comp (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ))
      (continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_id; exact continuous_const])
  have hpre : γ ⁻¹' nitscheTestBoundary C = Set.Ioo 0 1 := by
    ext t; simp [γ, nitscheTestBoundary]
  rw [nitscheTestBoundaryMeasure, Measure.map_apply hγ_cont.measurable
    (measurableSet_nitscheTestBoundary C), hpre, Measure.restrict_apply_self, Real.volume_Ioo]
  simp

private lemma nitscheTestBoundaryMeasure_real (C : ℝ) :
    (nitscheTestBoundaryMeasure C).real (nitscheTestBoundary C) = 1 := by
  rw [measureReal_def, nitscheTestBoundaryMeasure_apply, ENNReal.toReal_one]

private lemma integrableOn_const_nitscheTestBoundary (C c : ℝ) :
    IntegrableOn (fun _ : Vec2 ↦ c) (nitscheTestBoundary C) (nitscheTestBoundaryMeasure C) :=
  integrableOn_const (by rw [nitscheTestBoundaryMeasure_apply]; exact ENNReal.one_lt_top.ne)

private lemma partialX_coord_one_const (a : ℝ) (x : Vec2) :
    partialX (fun y : Vec2 ↦ y 1 - a) x = 0 := by
  change deriv (fun s : ℝ ↦ (x + s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1 - a) 0 = 0
  rw [show (fun s : ℝ ↦
      (x + s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1 - a) =
    fun _ ↦ x 1 - a from funext fun s ↦ by simp, deriv_const']

private lemma partialY_coord_one_const (a : ℝ) (x : Vec2) :
    partialY (fun y : Vec2 ↦ y 1 - a) x = 1 := by
  have hd : HasDerivAt (fun s : ℝ ↦ (x 1 + s) - a) 1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add (x 1)).sub_const a
  change deriv (fun s : ℝ ↦ (x + s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 - a) 0 = 1
  rw [show (fun s : ℝ ↦
      (x + s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 - a) =
    fun s ↦ (x 1 + s) - a from funext fun s ↦ by simp, hd.deriv]

private def shearField2D (a : ℝ) : Vec2 → Vec2 := fun x ↦ vec2 (x 1 - a) 0

private lemma shearField2D_zero : shearField2D 0 = couetteVelocity2D := by
  ext x i
  fin_cases i
  · change x 1 - 0 = x 1; exact sub_zero (x 1)
  · rfl

private lemma shearField_nitsche_integrals {C : ℝ} (hC : 0 < C) (a : ℝ) :
    let δ : ℝ := C⁻¹ - a
    IsIncompressible2D (shearField2D a) Set.univ ∧
    IntegrableOn (fun x ↦ ⟪normalDerivVec2D (shearField2D a) nitscheTestNormal x,
        shearField2D a x⟫_ℝ)
      (nitscheTestBoundary C) (nitscheTestBoundaryMeasure C) ∧
    IntegrableOn (fun x ↦ ‖normalDerivVec2D (shearField2D a) nitscheTestNormal x‖ ^ 2)
      (nitscheTestBoundary C) (nitscheTestBoundaryMeasure C) ∧
    IntegrableOn (fun x ↦ ‖shearField2D a x‖ ^ 2)
      (nitscheTestBoundary C) (nitscheTestBoundaryMeasure C) ∧
    ∫ x in nitscheTestBoundary C,
        ‖normalDerivVec2D (shearField2D a) nitscheTestNormal x‖ ^ 2 ∂nitscheTestBoundaryMeasure C =
      C * ∫ x in nitscheTestDomain C,
        nitscheBulkGradInner (shearField2D a) (shearField2D a) x ∂volume ∧
    (∀ lam : ℝ, nitscheEnergyNormSq (nitscheTestDomain C) (nitscheTestBoundary C)
      volume (nitscheTestBoundaryMeasure C) lam (shearField2D a) = C⁻¹ + lam * δ ^ 2) ∧
    (∀ lam : ℝ, nitscheBilinear (nitscheTestDomain C) (nitscheTestBoundary C)
      volume (nitscheTestBoundaryMeasure C) nitscheTestNormal lam
      (shearField2D a) (shearField2D a) = C⁻¹ - 2 * δ + lam * δ ^ 2) := by
  intro δ
  have hpx0 : ∀ x, partialX (fun y ↦ shearField2D a y 0) x = 0 := partialX_coord_one_const a
  have hpy0 : ∀ x, partialY (fun y ↦ shearField2D a y 0) x = 1 := partialY_coord_one_const a
  have hpx1 : ∀ x, partialX (fun y ↦ shearField2D a y 1) x = 0 := partialX_const 0
  have hpy1 : ∀ x, partialY (fun y ↦ shearField2D a y 1) x = 0 := partialY_const 0
  have hinc : IsIncompressible2D (shearField2D a) Set.univ := fun x _ ↦ by
    refine ⟨⟨⟨?_, ?_⟩, hasScalarPartialsAt2D_const 0 x⟩, ?_⟩
    · rw [show (fun s : ℝ ↦ shearField2D a
          (x + s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0) =
        fun _ ↦ x 1 - a from funext fun s ↦ by simp [shearField2D]]
      exact differentiableAt_const (x 1 - a)
    · rw [show (fun s : ℝ ↦ shearField2D a
          (x + s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0) =
        fun s ↦ (x 1 + s) - a from funext fun s ↦ by simp [shearField2D]]
      exact ((hasDerivAt_id (0 : ℝ)).const_add (x 1)).sub_const a |>.differentiableAt
    · change partialX (fun y ↦ shearField2D a y 0) x +
        partialY (fun y ↦ shearField2D a y 1) x = 0
      rw [hpx0 x, hpy1 x, add_zero]
  have hbulk_pt : ∀ x, nitscheBulkGradInner (shearField2D a) (shearField2D a) x = 1 := fun x ↦ by
    have hg0 : grad2D (fun y ↦ shearField2D a y 0) x = vec2 0 1 := by
      ext i; fin_cases i <;> [exact hpx0 x; exact hpy0 x]
    have hg1 : grad2D (fun y ↦ shearField2D a y 1) x = vec2 0 0 := by
      ext i; fin_cases i <;> [exact hpx1 x; exact hpy1 x]
    rw [nitscheBulkGradInner_self_eq, hg0, hg1, norm_vec2_sq, norm_vec2_sq]; norm_num
  have hnd_pt : ∀ x, normalDerivVec2D (shearField2D a) nitscheTestNormal x = vec2 1 0 := fun x ↦ by
    change vec2
        (nitscheTestNormal x 0 * partialX (fun y ↦ shearField2D a y 0) x +
          nitscheTestNormal x 1 * partialY (fun y ↦ shearField2D a y 0) x)
        (nitscheTestNormal x 0 * partialX (fun y ↦ shearField2D a y 1) x +
          nitscheTestNormal x 1 * partialY (fun y ↦ shearField2D a y 1) x) = vec2 1 0
    rw [hpx0 x, hpy0 x, hpx1 x, hpy1 x]
    ext i; fin_cases i <;> simp [nitscheTestNormal]
  have hmΓ := measurableSet_nitscheTestBoundary C
  have hu_bdry : ∀ x ∈ nitscheTestBoundary C, shearField2D a x = vec2 δ 0 := fun x hx ↦ by
    ext i; fin_cases i
    · simp only [shearField2D, hx.2, δ]
    · rfl
  have hint_inner : IntegrableOn
      (fun x ↦ ⟪normalDerivVec2D (shearField2D a) nitscheTestNormal x, shearField2D a x⟫_ℝ)
      (nitscheTestBoundary C) (nitscheTestBoundaryMeasure C) :=
    (integrableOn_const_nitscheTestBoundary C δ).congr_fun
      (fun x hx ↦ by rw [hnd_pt x, hu_bdry x hx, inner_vec2]; ring) hmΓ
  have hint_nd : IntegrableOn
      (fun x ↦ ‖normalDerivVec2D (shearField2D a) nitscheTestNormal x‖ ^ 2)
      (nitscheTestBoundary C) (nitscheTestBoundaryMeasure C) :=
    (integrableOn_const_nitscheTestBoundary C 1).congr_fun
      (fun x _ ↦ by rw [hnd_pt x, norm_vec2_sq]; norm_num) hmΓ
  have hint_u : IntegrableOn (fun x ↦ ‖shearField2D a x‖ ^ 2)
      (nitscheTestBoundary C) (nitscheTestBoundaryMeasure C) :=
    (integrableOn_const_nitscheTestBoundary C (δ ^ 2)).congr_fun
      (fun x hx ↦ by rw [hu_bdry x hx, norm_vec2_sq]; ring) hmΓ
  have hbulk_int : ∫ x in nitscheTestDomain C,
      nitscheBulkGradInner (shearField2D a) (shearField2D a) x ∂volume = C⁻¹ := by
    simp_rw [hbulk_pt]
    rw [setIntegral_const, smul_eq_mul, mul_one, volume_nitscheTestDomain hC]
  have hnd_int : ∫ x in nitscheTestBoundary C,
      ‖normalDerivVec2D (shearField2D a) nitscheTestNormal x‖ ^ 2 ∂nitscheTestBoundaryMeasure C =
      1 := by
    have hcongr : ∫ x in nitscheTestBoundary C,
        ‖normalDerivVec2D (shearField2D a) nitscheTestNormal x‖ ^ 2 ∂nitscheTestBoundaryMeasure C =
        ∫ _ in nitscheTestBoundary C, (1 : ℝ) ∂nitscheTestBoundaryMeasure C := by
      refine setIntegral_congr_fun hmΓ fun x _ ↦ ?_
      rw [hnd_pt x, norm_vec2_sq]; norm_num
    rw [hcongr, setIntegral_const, smul_eq_mul, mul_one, nitscheTestBoundaryMeasure_real]
  have hu_int : ∫ x in nitscheTestBoundary C,
      ‖shearField2D a x‖ ^ 2 ∂nitscheTestBoundaryMeasure C = δ ^ 2 := by
    have hcongr : ∫ x in nitscheTestBoundary C,
        ‖shearField2D a x‖ ^ 2 ∂nitscheTestBoundaryMeasure C =
        ∫ _ in nitscheTestBoundary C, δ ^ 2 ∂nitscheTestBoundaryMeasure C := by
      refine setIntegral_congr_fun hmΓ fun x hx ↦ ?_
      rw [hu_bdry x hx, norm_vec2_sq]; ring
    rw [hcongr, setIntegral_const, smul_eq_mul, nitscheTestBoundaryMeasure_real, one_mul]
  have hinner_int : ∫ x in nitscheTestBoundary C,
      ⟪normalDerivVec2D (shearField2D a) nitscheTestNormal x,
        shearField2D a x⟫_ℝ ∂nitscheTestBoundaryMeasure C = δ := by
    have hcongr : ∫ x in nitscheTestBoundary C,
        ⟪normalDerivVec2D (shearField2D a) nitscheTestNormal x,
          shearField2D a x⟫_ℝ ∂nitscheTestBoundaryMeasure C =
        ∫ _ in nitscheTestBoundary C, δ ∂nitscheTestBoundaryMeasure C := by
      refine setIntegral_congr_fun hmΓ fun x hx ↦ ?_
      rw [hnd_pt x, hu_bdry x hx, inner_vec2]; ring
    rw [hcongr, setIntegral_const, smul_eq_mul, nitscheTestBoundaryMeasure_real, one_mul]
  refine ⟨hinc, hint_inner, hint_nd, hint_u, ?_, fun lam ↦ ?_, fun lam ↦ ?_⟩
  · rw [hnd_int, hbulk_int, mul_inv_cancel₀ hC.ne']
  · rw [nitscheEnergyNormSq_def, hbulk_int, hu_int]
  · rw [nitscheBilinear_self_eq, nitscheEnergyNormSq_def, hbulk_int, hu_int, hinner_int]; ring

/-- **Non-coercivity sharpness witness when `0 ≤ lam ≤ C`**: for every `C > 0` and every
`0 ≤ lam ≤ C`, the planar linear divergence-free Couette shear field `u(x, y) = (y, 0)` on
`nitscheTestDomain C` satisfies the exact trace bound
`∫_Γ ‖∂u/∂n‖² dμΓ = C ∫_Ω ∇u : ∇u dμΩ` and `0 < nitscheEnergyNormSq`, while
`nitscheBilinear ≤ 0` — hence no positive coercivity constant `α > 0` can exist. -/
theorem exists_nitscheBilinear_not_coercive_of_le {C lam : ℝ} (hC : 0 < C)
    (hlam0 : 0 ≤ lam) (hlamC : lam ≤ C) :
    ∃ u : Vec2 → Vec2,
      (∀ (c : ℝ) (x y : Vec2), u (c • x + y) = c • u x + u y) ∧
      IsIncompressible2D u Set.univ ∧
      IntegrableOn (fun x ↦ ⟪normalDerivVec2D u nitscheTestNormal x, u x⟫_ℝ)
        (nitscheTestBoundary C) (nitscheTestBoundaryMeasure C) ∧
      IntegrableOn (fun x ↦ ‖normalDerivVec2D u nitscheTestNormal x‖ ^ 2)
        (nitscheTestBoundary C) (nitscheTestBoundaryMeasure C) ∧
      IntegrableOn (fun x ↦ ‖u x‖ ^ 2)
        (nitscheTestBoundary C) (nitscheTestBoundaryMeasure C) ∧
      ∫ x in nitscheTestBoundary C,
          ‖normalDerivVec2D u nitscheTestNormal x‖ ^ 2 ∂nitscheTestBoundaryMeasure C =
        C * ∫ x in nitscheTestDomain C, nitscheBulkGradInner u u x ∂volume ∧
      0 < nitscheEnergyNormSq (nitscheTestDomain C) (nitscheTestBoundary C)
        volume (nitscheTestBoundaryMeasure C) lam u ∧
      nitscheBilinear (nitscheTestDomain C) (nitscheTestBoundary C)
        volume (nitscheTestBoundaryMeasure C) nitscheTestNormal lam u u ≤ 0 ∧
      ∀ α > 0, nitscheBilinear (nitscheTestDomain C) (nitscheTestBoundary C)
        volume (nitscheTestBoundaryMeasure C) nitscheTestNormal lam u u <
        α * nitscheEnergyNormSq (nitscheTestDomain C) (nitscheTestBoundary C)
          volume (nitscheTestBoundaryMeasure C) lam u := by
  have hs := shearField_nitsche_integrals hC 0
  rw [shearField2D_zero] at hs
  obtain ⟨hinc, hint_inner, hint_nd, hint_u, htrace_eq, henergy_fn, hbilin_fn⟩ := hs
  have henergy_pos : 0 < nitscheEnergyNormSq (nitscheTestDomain C) (nitscheTestBoundary C)
      volume (nitscheTestBoundaryMeasure C) lam couetteVelocity2D := by
    rw [henergy_fn lam]
    have hinv_pos : 0 < C⁻¹ := inv_pos.mpr hC
    have hterm_nonneg : 0 ≤ lam * (C⁻¹ - 0) ^ 2 := mul_nonneg hlam0 (sq_nonneg _)
    linarith
  have hbilin_nonpos : nitscheBilinear (nitscheTestDomain C) (nitscheTestBoundary C)
      volume (nitscheTestBoundaryMeasure C) nitscheTestNormal lam couetteVelocity2D
      couetteVelocity2D ≤ 0 := by
    rw [hbilin_fn lam]
    have hfac : C⁻¹ - 2 * (C⁻¹ - 0) + lam * (C⁻¹ - 0) ^ 2 = (lam - C) * (C⁻¹) ^ 2 := by
      field_simp [hC.ne']; ring
    rw [hfac]; exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hlamC) (sq_nonneg _)
  refine ⟨couetteVelocity2D, fun c x y ↦ ?_, hinc, hint_inner, hint_nd, hint_u, htrace_eq,
    henergy_pos, hbilin_nonpos, fun α hα ↦ hbilin_nonpos.trans_lt (mul_pos hα henergy_pos)⟩
  ext i; fin_cases i
  · change (c • x + y) 1 = c * x 1 + y 1; simp
  · change (0 : ℝ) = c * 0 + 0; ring

/-- **Exact optimal coercivity attainment witness for `0 < C < lam`**: for every `0 < C < lam`,
the shifted planar affine divergence-free Couette field
`u(x, y) = (y - (C⁻¹ - √(C * lam)⁻¹), 0)` satisfies the exact trace bound
`∫_Γ ‖∂u/∂n‖² dμΓ = C ∫_Ω ∇u : ∇u dμΩ` and attains exact equality in
`nitscheBilinear_coercive_optimal`:
`a_h(u, u) = (1 - √(C / lam)) ‖u‖_{1, h}^2`. -/
theorem exists_nitscheBilinear_optimal_attained {C lam : ℝ} (hC : 0 < C) (hClam : C < lam) :
    ∃ u : Vec2 → Vec2,
      IsIncompressible2D u Set.univ ∧
      IntegrableOn (fun x ↦ ⟪normalDerivVec2D u nitscheTestNormal x, u x⟫_ℝ)
        (nitscheTestBoundary C) (nitscheTestBoundaryMeasure C) ∧
      IntegrableOn (fun x ↦ ‖normalDerivVec2D u nitscheTestNormal x‖ ^ 2)
        (nitscheTestBoundary C) (nitscheTestBoundaryMeasure C) ∧
      IntegrableOn (fun x ↦ ‖u x‖ ^ 2)
        (nitscheTestBoundary C) (nitscheTestBoundaryMeasure C) ∧
      ∫ x in nitscheTestBoundary C,
          ‖normalDerivVec2D u nitscheTestNormal x‖ ^ 2 ∂nitscheTestBoundaryMeasure C =
        C * ∫ x in nitscheTestDomain C, nitscheBulkGradInner u u x ∂volume ∧
      0 < nitscheEnergyNormSq (nitscheTestDomain C) (nitscheTestBoundary C)
        volume (nitscheTestBoundaryMeasure C) lam u ∧
      nitscheBilinear (nitscheTestDomain C) (nitscheTestBoundary C)
        volume (nitscheTestBoundaryMeasure C) nitscheTestNormal lam u u =
        (1 - Real.sqrt (C / lam)) * nitscheEnergyNormSq (nitscheTestDomain C)
          (nitscheTestBoundary C) volume (nitscheTestBoundaryMeasure C) lam u := by
  have hlam : 0 < lam := lt_trans hC hClam
  let δ : ℝ := (Real.sqrt (C * lam))⁻¹
  let a : ℝ := C⁻¹ - δ
  obtain ⟨hinc, hint_inner, hint_nd, hint_u, htrace_eq, henergy_fn, hbilin_fn⟩ :=
    shearField_nitsche_integrals hC a
  have hδ_diff : C⁻¹ - a = δ := by dsimp [a]; ring
  have hδ_sq : δ ^ 2 = (C * lam)⁻¹ := by
    dsimp [δ]; rw [inv_pow, Real.sq_sqrt (mul_pos hC hlam).le]
  have henergy_eq : nitscheEnergyNormSq (nitscheTestDomain C) (nitscheTestBoundary C)
      volume (nitscheTestBoundaryMeasure C) lam (shearField2D a) = 2 * C⁻¹ := by
    rw [henergy_fn lam, hδ_diff, hδ_sq]; field_simp [hC.ne', hlam.ne']; ring
  have henergy_pos : 0 < nitscheEnergyNormSq (nitscheTestDomain C) (nitscheTestBoundary C)
      volume (nitscheTestBoundaryMeasure C) lam (shearField2D a) := by
    rw [henergy_eq]; positivity
  have hsqrt_rel : C⁻¹ * Real.sqrt (C / lam) = δ := by
    dsimp [δ]
    rw [← Real.sqrt_inv (C * lam), ← Real.sqrt_sq (inv_nonneg.mpr hC.le),
      ← Real.sqrt_mul (sq_nonneg C⁻¹)]
    congr 1; field_simp [hC.ne', hlam.ne']
  refine ⟨shearField2D a, hinc, hint_inner, hint_nd, hint_u, htrace_eq, henergy_pos, ?_⟩
  rw [hbilin_fn lam, henergy_eq, hδ_diff, hδ_sq]
  have hsimp : C⁻¹ - 2 * δ + lam * (C * lam)⁻¹ = 2 * C⁻¹ - 2 * δ := by
    field_simp [hC.ne', hlam.ne']; ring
  rw [hsimp, ← hsqrt_rel]; ring

end NitscheSharpness

/-! ### 4. Generalized Symmetric Trace Eigenproblem and Penalty Selection -/

section TraceEigenproblem

/-- A pair `(lam, v)` is a generalized eigenpair of `(K, M)` when `v ≠ 0` and
`K *ᵥ v = lam • (M *ᵥ v)`. -/
def IsGeneralizedEigenpair {d : ℕ} (K M : Matrix (Fin d) (Fin d) ℝ) (lam : ℝ)
    (v : Fin d → ℝ) : Prop := v ≠ 0 ∧ K *ᵥ v = lam • (M *ᵥ v)

/-- Definitional expansion of `IsGeneralizedEigenpair`. -/
theorem isGeneralizedEigenpair_def {d : ℕ} (K M : Matrix (Fin d) (Fin d) ℝ) (lam : ℝ)
    (v : Fin d → ℝ) : IsGeneralizedEigenpair K M lam v ↔ v ≠ 0 ∧ K *ᵥ v = lam • (M *ᵥ v) := Iff.rfl

@[simp, grind =]
theorem isGeneralizedEigenpair_iff {d : ℕ} (K M : Matrix (Fin d) (Fin d) ℝ) (lam : ℝ)
    (v : Fin d → ℝ) : IsGeneralizedEigenpair K M lam v ↔ v ≠ 0 ∧ K *ᵥ v = lam • (M *ᵥ v) := Iff.rfl

/-- The eigenvector of a generalized eigenpair is nonzero. -/
theorem IsGeneralizedEigenpair.ne_zero {d : ℕ} {K M : Matrix (Fin d) (Fin d) ℝ} {lam : ℝ}
    {v : Fin d → ℝ} (h : IsGeneralizedEigenpair K M lam v) : v ≠ 0 := h.1

/-- Matrix-vector equation `K *ᵥ v = lam • (M *ᵥ v)` of a generalized eigenpair. -/
theorem IsGeneralizedEigenpair.mulVec_eq {d : ℕ} {K M : Matrix (Fin d) (Fin d) ℝ} {lam : ℝ}
    {v : Fin d → ℝ} (h : IsGeneralizedEigenpair K M lam v) : K *ᵥ v = lam • (M *ᵥ v) := h.2

/-- Quadratic form identity `v ⬝ᵥ (K *ᵥ v) = lam * (v ⬝ᵥ (M *ᵥ v))` for a generalized
eigenpair. -/
theorem IsGeneralizedEigenpair.quadForm_eq {d : ℕ} {K M : Matrix (Fin d) (Fin d) ℝ} {lam : ℝ}
    {v : Fin d → ℝ} (h : IsGeneralizedEigenpair K M lam v) :
    v ⬝ᵥ (K *ᵥ v) = lam * (v ⬝ᵥ (M *ᵥ v)) := by rw [h.2, dotProduct_smul, smul_eq_mul]

/-- Every generalized eigenvalue of a symmetric positive-semidefinite matrix `K` relative to a
symmetric positive-definite matrix `M` is nonnegative. -/
theorem IsGeneralizedEigenpair.nonneg_of_posSemidef {d : ℕ} {K M : Matrix (Fin d) (Fin d) ℝ}
    {lam : ℝ} {v : Fin d → ℝ} (hK : K.PosSemidef) (hM : M.PosDef)
    (h : IsGeneralizedEigenpair K M lam v) : 0 ≤ lam := by
  have hKv : 0 ≤ v ⬝ᵥ (K *ᵥ v) := by simpa only [star_trivial] using hK.dotProduct_mulVec_nonneg v
  have hMv : 0 < v ⬝ᵥ (M *ᵥ v) := by simpa only [star_trivial] using hM.dotProduct_mulVec_pos h.1
  rw [h.quadForm_eq] at hKv; exact nonneg_of_mul_nonneg_left hKv hMv

/-- Generalized Rayleigh quotient `(v ⬝ᵥ K *ᵥ v) / (v ⬝ᵥ M *ᵥ v)` of `(K, M)` at `v`. -/
noncomputable def generalizedRayleighQuotient {d : ℕ} (K M : Matrix (Fin d) (Fin d) ℝ)
    (v : Fin d → ℝ) : ℝ := (v ⬝ᵥ (K *ᵥ v)) / (v ⬝ᵥ (M *ᵥ v))

/-- Definitional expansion of `generalizedRayleighQuotient`. -/
theorem generalizedRayleighQuotient_def {d : ℕ} (K M : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) :
    generalizedRayleighQuotient K M v = (v ⬝ᵥ (K *ᵥ v)) / (v ⬝ᵥ (M *ᵥ v)) := rfl

/-- At a generalized eigenpair `(lam, v)` with `M.PosDef`,
`generalizedRayleighQuotient K M v = lam`. -/
theorem generalizedRayleighQuotient_eq_of_isGeneralizedEigenpair {d : ℕ}
    {K M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosDef) {lam : ℝ} {v : Fin d → ℝ}
    (h : IsGeneralizedEigenpair K M lam v) :
    generalizedRayleighQuotient K M v = lam := by
  have hMv : 0 < v ⬝ᵥ (M *ᵥ v) := by simpa only [star_trivial] using hM.dotProduct_mulVec_pos h.1
  rw [generalizedRayleighQuotient_def, h.quadForm_eq, mul_div_cancel_right₀ _ hMv.ne']

/-- Maximum generalized eigenvalue `C = max {Λ | ∃ v ≠ 0, K v = Λ M v}` of the pencil `(K, M)`
(defaulting to `0` when the generalized spectrum is empty). -/
noncomputable def maxGeneralizedEigenvalue {d : ℕ} (K M : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  sSup {lam : ℝ | ∃ v : Fin d → ℝ, IsGeneralizedEigenpair K M lam v}

/-- Definitional expansion of `maxGeneralizedEigenvalue`. -/
theorem maxGeneralizedEigenvalue_def {d : ℕ} (K M : Matrix (Fin d) (Fin d) ℝ) :
    maxGeneralizedEigenvalue K M =
      sSup {lam : ℝ | ∃ v : Fin d → ℝ, IsGeneralizedEigenpair K M lam v} := rfl

private lemma unitary_diag_mul {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℝ) (hU : Uᵀ * U = 1) (f g : n → ℝ) :
    (U * diagonal f * Uᵀ) * (U * diagonal g * Uᵀ) = U * diagonal (fun i ↦ f i * g i) * Uᵀ := by
  calc (U * diagonal f * Uᵀ) * (U * diagonal g * Uᵀ)
      = U * (diagonal f * (Uᵀ * U) * diagonal g) * Uᵀ := by simp only [mul_assoc]
    _ = U * (diagonal f * diagonal g) * Uᵀ := by rw [hU, mul_one]
    _ = U * diagonal (fun i ↦ f i * g i) * Uᵀ := by rw [diagonal_mul_diagonal]

private lemma exists_symm_sqrt_inv {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosDef) :
    ∃ S S_inv : Matrix (Fin d) (Fin d) ℝ,
      S.IsSymm ∧ S_inv.IsSymm ∧ S * S_inv = 1 ∧ S_inv * S = 1 ∧ S * S = M := by
  classical
  let hMH := hM.isHermitian
  let U : Matrix (Fin d) (Fin d) ℝ := (hMH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  let μ : Fin d → ℝ := hMH.eigenvalues
  have hU_left : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hMH.eigenvectorUnitary
  have hU_right : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hMH.eigenvectorUnitary
  have hM_spec : M = U * diagonal μ * Uᵀ := by
    simpa [U, μ, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hMH.spectral_theorem
  let S : Matrix (Fin d) (Fin d) ℝ := U * diagonal (fun i ↦ Real.sqrt (μ i)) * Uᵀ
  let S_inv : Matrix (Fin d) (Fin d) ℝ := U * diagonal (fun i ↦ (Real.sqrt (μ i))⁻¹) * Uᵀ
  have hS_sym : S.IsSymm := by
    rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose]
    simp only [S, mul_assoc]
  have hSi_sym : S_inv.IsSymm := by
    rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose]
    simp only [S_inv, mul_assoc]
  have hSSi : S * S_inv = 1 := by
    rw [unitary_diag_mul U hU_left, show (fun i ↦ Real.sqrt (μ i) * (Real.sqrt (μ i))⁻¹) =
      fun _ ↦ (1 : ℝ) from funext fun i ↦ mul_inv_cancel₀
        (Real.sqrt_ne_zero'.mpr (hM.eigenvalues_pos i)), diagonal_one, mul_one, hU_right]
  have hSiS : S_inv * S = 1 := by
    rw [unitary_diag_mul U hU_left, show (fun i ↦ (Real.sqrt (μ i))⁻¹ * Real.sqrt (μ i)) =
      fun _ ↦ (1 : ℝ) from funext fun i ↦ inv_mul_cancel₀
        (Real.sqrt_ne_zero'.mpr (hM.eigenvalues_pos i)), diagonal_one, mul_one, hU_right]
  have hSSM : S * S = M := by
    rw [unitary_diag_mul U hU_left, show (fun i ↦ Real.sqrt (μ i) * Real.sqrt (μ i)) = μ from
      funext fun i ↦ Real.mul_self_sqrt (hM.eigenvalues_pos i).le, ← hM_spec]
  exact ⟨S, S_inv, hS_sym, hSi_sym, hSSi, hSiS, hSSM⟩

private lemma congruence_reduction {d : ℕ} {K M S S_inv : Matrix (Fin d) (Fin d) ℝ}
    (hK : K.IsSymm) (hS : S.IsSymm) (hSi : S_inv.IsSymm)
    (hSSi : S * S_inv = 1) (hSiS : S_inv * S = 1) (hSSM : S * S = M) :
    let Kt := S_inv * K * S_inv
    Kt.IsSymm ∧
    (∀ v : Fin d → ℝ, (S *ᵥ v) ⬝ᵥ (Kt *ᵥ (S *ᵥ v)) = v ⬝ᵥ (K *ᵥ v)) ∧
    (∀ v : Fin d → ℝ, (S *ᵥ v) ⬝ᵥ (S *ᵥ v) = v ⬝ᵥ (M *ᵥ v)) ∧
    (∀ lam : ℝ, ∀ v : Fin d → ℝ,
      IsGeneralizedEigenpair K M lam v ↔ (S *ᵥ v ≠ 0 ∧ Kt *ᵥ (S *ᵥ v) = lam • (S *ᵥ v))) := by
  intro Kt
  have hKt_sym : Kt.IsSymm := by
    rw [IsSymm, transpose_mul, transpose_mul, hSi.eq, hK.eq]; simp only [Kt, mul_assoc]
  have hquad_K : ∀ v : Fin d → ℝ, (S *ᵥ v) ⬝ᵥ (Kt *ᵥ (S *ᵥ v)) = v ⬝ᵥ (K *ᵥ v) := by
    intro v
    calc (S *ᵥ v) ⬝ᵥ (Kt *ᵥ (S *ᵥ v))
        = (S *ᵥ v) ⬝ᵥ (S_inv *ᵥ (K *ᵥ ((S_inv * S) *ᵥ v))) := by
            simp only [Kt, ← mulVec_mulVec, mul_assoc]
      _ = (S *ᵥ v) ⬝ᵥ (S_inv *ᵥ (K *ᵥ v)) := by rw [hSiS, one_mulVec]
      _ = ((S *ᵥ v) ᵥ* S_inv) ⬝ᵥ (K *ᵥ v) := dotProduct_mulVec _ _ _
      _ = ((S *ᵥ v) ᵥ* S_invᵀ) ⬝ᵥ (K *ᵥ v) := by rw [hSi.eq]
      _ = ((S_inv * S) *ᵥ v) ⬝ᵥ (K *ᵥ v) := by rw [vecMul_transpose, mulVec_mulVec]
      _ = v ⬝ᵥ (K *ᵥ v) := by rw [hSiS, one_mulVec]
  have hquad_M : ∀ v : Fin d → ℝ, (S *ᵥ v) ⬝ᵥ (S *ᵥ v) = v ⬝ᵥ (M *ᵥ v) := by
    intro v
    calc (S *ᵥ v) ⬝ᵥ (S *ᵥ v)
        = ((S *ᵥ v) ᵥ* S) ⬝ᵥ v := dotProduct_mulVec _ _ _
      _ = ((S *ᵥ v) ᵥ* Sᵀ) ⬝ᵥ v := by rw [hS.eq]
      _ = ((S * S) *ᵥ v) ⬝ᵥ v := by rw [vecMul_transpose, mulVec_mulVec]
      _ = (M *ᵥ v) ⬝ᵥ v := by rw [hSSM]
      _ = v ⬝ᵥ (M *ᵥ v) := dotProduct_comm _ _
  refine ⟨hKt_sym, hquad_K, hquad_M, fun lam v ↦ ?_⟩
  have hne_iff : v ≠ 0 ↔ S *ᵥ v ≠ 0 := by
    refine ⟨fun hv h0 ↦ hv ?_, fun h0 hv ↦ h0 (by rw [hv, mulVec_zero])⟩
    calc v = (S_inv * S) *ᵥ v := by rw [hSiS, one_mulVec]
      _ = S_inv *ᵥ (S *ᵥ v) := (mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [h0, mulVec_zero]
  simp only [isGeneralizedEigenpair_iff, hne_iff, and_congr_right_iff]
  intro _
  constructor
  · intro h
    calc Kt *ᵥ (S *ᵥ v)
        = S_inv *ᵥ (K *ᵥ ((S_inv * S) *ᵥ v)) := by simp only [Kt, ← mulVec_mulVec, mul_assoc]
      _ = S_inv *ᵥ (K *ᵥ v) := by rw [hSiS, one_mulVec]
      _ = S_inv *ᵥ (lam • (M *ᵥ v)) := by rw [h]
      _ = lam • (S_inv *ᵥ ((S * S) *ᵥ v)) := by rw [mulVec_smul, hSSM]
      _ = lam • ((S_inv * (S * S)) *ᵥ v) := by rw [mulVec_mulVec]
      _ = lam • (S *ᵥ v) := by rw [← mul_assoc, hSiS, one_mul]
  · intro h
    have hmul := congrArg (S *ᵥ ·) h
    have hlhs : S *ᵥ (Kt *ᵥ (S *ᵥ v)) = K *ᵥ v := by
      calc S *ᵥ (Kt *ᵥ (S *ᵥ v))
          = (S * S_inv) *ᵥ (K *ᵥ ((S_inv * S) *ᵥ v)) := by
              simp only [Kt, ← mulVec_mulVec, mul_assoc]
        _ = K *ᵥ v := by rw [hSSi, hSiS, one_mulVec, one_mulVec]
    have hrhs : S *ᵥ (lam • (S *ᵥ v)) = lam • (M *ᵥ v) := by
      rw [mulVec_smul, mulVec_mulVec, hSSM]
    rwa [hlhs, hrhs] at hmul

private lemma setOf_isGeneralizedEigenpair_eq_range {d : ℕ} {K M S S_inv : Matrix (Fin d) (Fin d) ℝ}
    (hK : K.IsSymm) (hS : S.IsSymm) (hSi : S_inv.IsSymm)
    (hSSi : S * S_inv = 1) (hSiS : S_inv * S = 1) (hSSM : S * S = M) :
    let Kt := S_inv * K * S_inv
    let hKt_sym : Kt.IsSymm := by
      rw [IsSymm, transpose_mul, transpose_mul, hSi.eq, hK.eq]; simp only [Kt, mul_assoc]
    {lam : ℝ | ∃ v : Fin d → ℝ, IsGeneralizedEigenpair K M lam v} =
      Set.range (by classical
        exact (isHermitian_iff_isSymm.mpr hKt_sym).eigenvalues : Fin d → ℝ) := by
  classical
  intro Kt hKt_sym
  obtain ⟨_, _, _, heig⟩ := congruence_reduction hK hS hSi hSSi hSiS hSSM
  let hH := isHermitian_iff_isSymm.mpr hKt_sym
  ext lam
  simp only [Set.mem_ofPred_eq, heig, Set.mem_range]
  constructor
  · rintro ⟨v, hv, hmul⟩
    by_contra hnot
    have hne : ∀ i : Fin d, hH.eigenvalues i ≠ lam := fun i hi ↦ hnot ⟨i, hi⟩
    have hker : ∀ w : Fin d → ℝ, Kt *ᵥ w = lam • w → w = 0 := by
      intro w hw
      let x : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 w
      have hcoord : ∀ i : Fin d, (hH.eigenvalues i - lam) * hH.eigenvectorBasis.repr x i = 0 := by
        intro i
        have h1 : hH.eigenvectorBasis.repr (WithLp.toLp 2 (Kt *ᵥ w)) i =
            hH.eigenvalues i * hH.eigenvectorBasis.repr x i := by
          rw [hH.eigenvectorBasis.repr_apply_apply, hH.eigenvectorBasis.repr_apply_apply]
          simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, x]
          rw [dotProduct_comm, ← hKt_sym.dotProduct_mulVec_comm, hH.mulVec_eigenvectorBasis,
            dotProduct_smul, smul_eq_mul]
        have h2 : hH.eigenvectorBasis.repr (WithLp.toLp 2 (Kt *ᵥ w)) i =
            lam * hH.eigenvectorBasis.repr x i := by
          rw [hw, WithLp.toLp_smul, map_smul, PiLp.smul_apply, smul_eq_mul]
        linarith
      have hzero : ∀ i : Fin d, hH.eigenvectorBasis.repr x i = 0 := fun i ↦
        (mul_eq_zero.mp (hcoord i)).resolve_left (sub_ne_zero.mpr (hne i))
      have hx0 : x = 0 := hH.eigenvectorBasis.repr.injective (by ext i; simpa using hzero i)
      exact congrArg WithLp.ofLp hx0
    exact hv (hker _ hmul)
  · rintro ⟨i, rfl⟩
    let w : Fin d → ℝ := ⇑(hH.eigenvectorBasis i)
    have hSw : S *ᵥ (S_inv *ᵥ w) = w := by rw [mulVec_mulVec, hSSi, one_mulVec]
    refine ⟨S_inv *ᵥ w, ?_, ?_⟩
    · have hw_ne : w ≠ 0 :=
        (WithLp.ofLp_eq_zero 2).ne.2 (hH.eigenvectorBasis.orthonormal.ne_zero i)
      rwa [hSw]
    · rw [hSw]; exact hH.mulVec_eigenvectorBasis i

/-- Every generalized eigenvalue of a symmetric pencil `(K, M)` with `K.IsSymm` and `M.PosDef` is
bounded above by `maxGeneralizedEigenvalue K M`. -/
theorem le_maxGeneralizedEigenvalue_of_isGeneralizedEigenpair {d : ℕ}
    {K M : Matrix (Fin d) (Fin d) ℝ} (hK : K.IsSymm) (hM : M.PosDef)
    {lam : ℝ} {v : Fin d → ℝ} (h : IsGeneralizedEigenpair K M lam v) :
    lam ≤ maxGeneralizedEigenvalue K M := by
  rcases d with _ | d
  · exact absurd (Subsingleton.elim v 0) h.1
  · obtain ⟨S, S_inv, hS, hSi, hSSi, hSiS, hSSM⟩ := exists_symm_sqrt_inv hM
    have hset := setOf_isGeneralizedEigenpair_eq_range hK hS hSi hSSi hSiS hSSM
    rw [maxGeneralizedEigenvalue_def]
    refine le_csSup ?_ ⟨v, h⟩
    rw [hset]; exact (Set.finite_range _).bddAbove

/-- **Generalized Rayleigh quotient upper bound**: for any generalized eigenpair `(lam, v)` of
`(K, M)` with `K.IsSymm` and `M.PosDef`,
`(v ⬝ᵥ K *ᵥ v) / (v ⬝ᵥ M *ᵥ v) ≤ maxGeneralizedEigenvalue K M`. -/
theorem rayleighQuotient_le_of_isGeneralizedEigenpair {d : ℕ}
    {K M : Matrix (Fin d) (Fin d) ℝ} (hK : K.IsSymm) (hM : M.PosDef)
    {lam : ℝ} {v : Fin d → ℝ} (h : IsGeneralizedEigenpair K M lam v) :
    generalizedRayleighQuotient K M v ≤ maxGeneralizedEigenvalue K M := by
  rw [generalizedRayleighQuotient_eq_of_isGeneralizedEigenpair hM h]
  exact le_maxGeneralizedEigenvalue_of_isGeneralizedEigenpair hK hM h

/-- When `K.PosSemidef` and `M.PosDef`, `0 ≤ maxGeneralizedEigenvalue K M`. -/
theorem maxGeneralizedEigenvalue_nonneg {d : ℕ} {K M : Matrix (Fin d) (Fin d) ℝ}
    (hK : K.PosSemidef) (hM : M.PosDef) :
    0 ≤ maxGeneralizedEigenvalue K M := by
  rcases d with _ | d
  · have hempty : {lam : ℝ | ∃ v : Fin 0 → ℝ, IsGeneralizedEigenpair K M lam v} = ∅ := by
      ext lam
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
      exact fun v hv ↦ hv.1 (Subsingleton.elim v 0)
    rw [maxGeneralizedEigenvalue_def, hempty, Real.sSup_empty]
  · obtain ⟨S, S_inv, hS, hSi, hSSi, hSiS, hSSM⟩ := exists_symm_sqrt_inv hM
    have hK_sym : K.IsSymm := hK.isHermitian.isSymm
    have hKt_sym : (S_inv * K * S_inv).IsSymm := by
      rw [IsSymm, transpose_mul, transpose_mul, hSi.eq, hK_sym.eq, mul_assoc]
    have hmem : hKt_sym.maxEigenvalue ∈
        Set.range (by classical
          exact (isHermitian_iff_isSymm.mpr hKt_sym).eigenvalues : Fin (d + 1) → ℝ) := by
      rw [IsSymm.maxEigenvalue_def]
      exact (Set.range_nonempty _).csSup_mem (Set.finite_range _)
    have hset := setOf_isGeneralizedEigenpair_eq_range hK_sym hS hSi hSSi hSiS hSSM
    obtain ⟨v, hv⟩ : hKt_sym.maxEigenvalue ∈
        {lam : ℝ | ∃ v : Fin (d + 1) → ℝ, IsGeneralizedEigenpair K M lam v} := hset ▸ hmem
    exact (hv.nonneg_of_posSemidef hK hM).trans
      (le_maxGeneralizedEigenvalue_of_isGeneralizedEigenpair hK_sym hM hv)

/-- **Trace quadratic form eigenvalue bound**: for symmetric `K` and positive-definite `M`,
every vector `v : Fin d → ℝ` satisfies
`v ⬝ᵥ (K *ᵥ v) ≤ maxGeneralizedEigenvalue K M * (v ⬝ᵥ (M *ᵥ v))`. -/
theorem traceQuadForm_le_maxEigenvalue {d : ℕ} {K M : Matrix (Fin d) (Fin d) ℝ}
    (hK : K.IsSymm) (hM : M.PosDef) (v : Fin d → ℝ) :
    v ⬝ᵥ (K *ᵥ v) ≤ maxGeneralizedEigenvalue K M * (v ⬝ᵥ (M *ᵥ v)) := by
  rcases d with _ | d
  · simp [Subsingleton.elim v 0]
  · obtain ⟨S, S_inv, hS, hSi, hSSi, hSiS, hSSM⟩ := exists_symm_sqrt_inv hM
    obtain ⟨hKt_sym, hquad_K, hquad_M, _⟩ := congruence_reduction hK hS hSi hSSi hSiS hSSM
    have hmax_eq : maxGeneralizedEigenvalue K M = hKt_sym.maxEigenvalue := by
      rw [maxGeneralizedEigenvalue_def, IsSymm.maxEigenvalue_def]
      exact congrArg sSup (setOf_isGeneralizedEigenpair_eq_range hK hS hSi hSSi hSiS hSSM)
    have hray := hKt_sym.dotProduct_mulVec_le_maxEigenvalue_mul (S *ᵥ v)
    rwa [hquad_K, hquad_M, ← hmax_eq] at hray

/-- Euclidean-space version of `traceQuadForm_le_maxEigenvalue` on `EuclideanSpace ℝ (Fin d)`. -/
theorem euclideanTraceQuadForm_le_maxEigenvalue {d : ℕ} {K M : Matrix (Fin d) (Fin d) ℝ}
    (hK : K.IsSymm) (hM : M.PosDef) (v : EuclideanSpace ℝ (Fin d)) :
    ⟪v, WithLp.toLp 2 (K *ᵥ v.ofLp)⟫_ℝ ≤
      maxGeneralizedEigenvalue K M * ⟪v, WithLp.toLp 2 (M *ᵥ v.ofLp)⟫_ℝ := by
  simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] using
    traceQuadForm_le_maxEigenvalue hK hM v.ofLp

/-- Every nonzero vector `v ≠ 0` satisfies
`generalizedRayleighQuotient K M v ≤ maxGeneralizedEigenvalue K M`. -/
theorem generalizedRayleighQuotient_le_maxGeneralizedEigenvalue {d : ℕ}
    {K M : Matrix (Fin d) (Fin d) ℝ} (hK : K.IsSymm) (hM : M.PosDef)
    {v : Fin d → ℝ} (hv : v ≠ 0) :
    generalizedRayleighQuotient K M v ≤ maxGeneralizedEigenvalue K M := by
  have hMv : 0 < v ⬝ᵥ (M *ᵥ v) := by
    simpa only [star_trivial] using hM.dotProduct_mulVec_pos hv
  rw [generalizedRayleighQuotient_def, div_le_iff₀ hMv]
  exact traceQuadForm_le_maxEigenvalue hK hM v

/-- When `C = maxGeneralizedEigenvalue K M > 0` and `γ > 1`, choosing the Nitsche penalty parameter
`lam = γ * C` satisfies `0 < C ∧ C < lam`. -/
theorem penalty_gt_maxGeneralizedEigenvalue {d : ℕ} (K M : Matrix (Fin d) (Fin d) ℝ)
    (hC_pos : 0 < maxGeneralizedEigenvalue K M) {γ : ℝ} (hγ : 1 < γ) :
    let C := maxGeneralizedEigenvalue K M
    let lam := γ * C
    0 < C ∧ C < lam := by
  intro C lam; exact ⟨hC_pos, by nlinarith⟩

/-- **Discrete Nitsche coercivity from the generalized trace eigenproblem**: if a finite element
subspace spanned by `φ : Fin d → Vec2 → Vec2` has boundary normal-derivative Gram matrix `K`
(`K.IsSymm`), bulk gradient stiffness matrix `M` (`M.PosDef`), `C = maxGeneralizedEigenvalue K M`
positive, and `lam = γ * C` with `γ > 1`, then `0 < C < lam` and every expansion
`u = ∑ i, v i • φ i` satisfies both the rational and optimal Nitsche coercivity bounds. -/
theorem nitscheCoercive_of_traceEigenvalue {d : ℕ} {Ω Γ : Set Vec2} {μΩ μΓ : Measure Vec2}
    {n : Vec2 → Vec2} (φ : Fin d → Vec2 → Vec2) (K M : Matrix (Fin d) (Fin d) ℝ)
    (hK : K.IsSymm) (hM : M.PosDef)
    (hK_quad : ∀ v : Fin d → ℝ,
      ∫ x in Γ, ‖normalDerivVec2D (∑ i, v i • φ i) n x‖ ^ 2 ∂μΓ = v ⬝ᵥ (K *ᵥ v))
    (hM_quad : ∀ v : Fin d → ℝ,
      ∫ x in Ω, nitscheBulkGradInner (∑ i, v i • φ i) (∑ i, v i • φ i) x ∂μΩ =
        v ⬝ᵥ (M *ᵥ v))
    (hC_pos : 0 < maxGeneralizedEigenvalue K M) {γ : ℝ} (hγ : 1 < γ)
    (v : Fin d → ℝ)
    (hint_inner : IntegrableOn
      (fun x ↦ ⟪normalDerivVec2D (∑ i, v i • φ i) n x, (∑ i, v i • φ i) x⟫_ℝ) Γ μΓ)
    (hint_nd : IntegrableOn
      (fun x ↦ ‖normalDerivVec2D (∑ i, v i • φ i) n x‖ ^ 2) Γ μΓ)
    (hint_u : IntegrableOn (fun x ↦ ‖(∑ i, v i • φ i) x‖ ^ 2) Γ μΓ) :
    let C := maxGeneralizedEigenvalue K M
    let lam := γ * C
    let u := ∑ i, v i • φ i
    ((lam - C) / (2 * lam)) * nitscheEnergyNormSq Ω Γ μΩ μΓ lam u ≤
      nitscheBilinear Ω Γ μΩ μΓ n lam u u ∧
    (1 - Real.sqrt (C / lam)) * nitscheEnergyNormSq Ω Γ μΩ μΓ lam u ≤
      nitscheBilinear Ω Γ μΩ μΓ n lam u u := by
  intro C lam u
  have hClam : C < lam := by dsimp [lam]; nlinarith
  have htrace : ∫ x in Γ, ‖normalDerivVec2D u n x‖ ^ 2 ∂μΓ ≤
      C * ∫ x in Ω, nitscheBulkGradInner u u x ∂μΩ := by
    rw [hK_quad v, hM_quad v]; exact traceQuadForm_le_maxEigenvalue hK hM v
  exact ⟨nitscheBilinear_coercive hC_pos hClam hint_inner hint_nd hint_u htrace,
    nitscheBilinear_coercive_optimal hC_pos hClam hint_inner hint_nd hint_u htrace⟩

/-- **Concrete `Fin 2` generalized trace eigenproblem witness**: with boundary trace matrix
`K = diagonal ![0, 2]` (symmetric positive semidefinite with kernel) and bulk stiffness matrix
`M = 1` (symmetric positive definite), the generalized eigenvalues of `K v = Λ M v` are `0` and
`2`, giving `C = maxGeneralizedEigenvalue K M = 2 > 0` and `lam = γ * 2 > 2` for every `γ > 1`. -/
theorem exists_traceEigenproblem_fin_two :
    let K : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, 2]
    let M : Matrix (Fin 2) (Fin 2) ℝ := 1
    K.PosSemidef ∧ M.PosDef ∧
      IsGeneralizedEigenpair K M 0 ![1, 0] ∧
      IsGeneralizedEigenpair K M 2 ![0, 1] ∧
      maxGeneralizedEigenvalue K M = 2 ∧
      ∀ γ : ℝ, 1 < γ → 2 < γ * maxGeneralizedEigenvalue K M := by
  dsimp only
  set K : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, 2]
  set M : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hK_sym : K.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [K]
  have hK_psd : K.PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr hK_sym) fun v ↦ ?_
    simp only [K, star_trivial, dotProduct, mulVec_diagonal, Fin.sum_univ_two]
    norm_num; nlinarith [sq_nonneg (v 1)]
  have hM_pd : M.PosDef := PosDef.one
  have heig0 : IsGeneralizedEigenpair K M 0 ![1, 0] := by
    refine ⟨fun h ↦ by have h0 := congrFun h 0; simp at h0, ?_⟩
    ext i; fin_cases i <;> simp [K, M, mulVec_diagonal, one_mulVec]
  have heig2 : IsGeneralizedEigenpair K M 2 ![0, 1] := by
    refine ⟨fun h ↦ by have h1 := congrFun h 1; simp at h1, ?_⟩
    ext i; fin_cases i <;> simp [K, M, mulVec_diagonal, one_mulVec]
  have hmax_ge : 2 ≤ maxGeneralizedEigenvalue K M :=
    le_maxGeneralizedEigenvalue_of_isGeneralizedEigenpair hK_sym hM_pd heig2
  have hmax_le : maxGeneralizedEigenvalue K M ≤ 2 := by
    rw [maxGeneralizedEigenvalue_def]
    refine csSup_le ⟨0, ⟨![1, 0], heig0⟩⟩ ?_
    rintro lam ⟨v, hv, hmul⟩
    have h0 : (0 : ℝ) = lam * v 0 := by
      have h := congrFun hmul 0
      dsimp only [K, M] at h
      rw [mulVec_diagonal, one_mulVec] at h
      simpa using h
    have h1 : 2 * v 1 = lam * v 1 := by
      have h := congrFun hmul 1
      dsimp only [K, M] at h
      rw [mulVec_diagonal, one_mulVec] at h
      simpa using h
    by_cases hv1 : v 1 = 0
    · have hv0 : v 0 ≠ 0 := fun h0' ↦ hv (funext fun i ↦ by fin_cases i <;> simp [h0', hv1])
      have hlam0 : lam = 0 := (mul_eq_zero.mp h0.symm).resolve_right hv0
      linarith
    · have hlam2 : lam = 2 := mul_right_cancel₀ hv1 h1.symm
      linarith
  have hmax_eq : maxGeneralizedEigenvalue K M = 2 := le_antisymm hmax_le hmax_ge
  refine ⟨hK_psd, hM_pd, heig0, heig2, hmax_eq, fun γ hγ ↦ ?_⟩
  rw [hmax_eq]; linarith

end TraceEigenproblem

/-! ### 5. Shifted Boundary Method Distance Vector, Linear Taylor, and Damped Projection -/

section ShiftedBoundary

section DistanceAndTaylor

/-- Shifted Boundary Method (SBM) distance vector `d(x) = π(x) - x` from a surrogate boundary point
`x` to its target boundary point `π(x)`. -/
def shiftedDistanceVec {E : Type*} [Sub E] (π : E → E) (x : E) : E := π x - x

/-- Definitional expansion of `shiftedDistanceVec`. -/
theorem shiftedDistanceVec_def {E : Type*} [Sub E] (π : E → E) (x : E) :
    shiftedDistanceVec π x = π x - x := rfl

@[simp, grind =]
theorem shiftedDistanceVec_apply {E : Type*} [Sub E] (π : E → E) (x : E) :
    shiftedDistanceVec π x = π x - x := rfl

/-- Addition of the SBM distance vector recovers the target boundary point `x + d(x) = π(x)`. -/
theorem add_shiftedDistanceVec {E : Type*} [AddCommGroup E] (π : E → E) (x : E) :
    x + shiftedDistanceVec π x = π x := add_sub_cancel x (π x)

/-- `shiftedDistanceVec π x = 0` if and only if `π x = x`. -/
theorem shiftedDistanceVec_eq_zero_iff {E : Type*} [AddCommGroup E] (π : E → E) (x : E) :
    shiftedDistanceVec π x = 0 ↔ π x = x := sub_eq_zero

/-- Euclidean norm of `shiftedDistanceVec π x` equals `dist (π x) x`. -/
theorem norm_shiftedDistanceVec {E : Type*} [SeminormedAddCommGroup E] (π : E → E) (x : E) :
    ‖shiftedDistanceVec π x‖ = dist (π x) x := (dist_eq_norm (π x) x).symm

/-- First-order linear Taylor approximation `u(x) + D u(x)(d)` used in the Shifted Boundary
Method. -/
noncomputable def shiftedLinearTaylor {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (u : E → F) (x d : E) : F :=
  u x + fderiv ℝ u x d

/-- Definitional expansion of `shiftedLinearTaylor`. -/
theorem shiftedLinearTaylor_def {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (u : E → F) (x d : E) :
    shiftedLinearTaylor u x d = u x + fderiv ℝ u x d := rfl

@[simp, grind =]
theorem shiftedLinearTaylor_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (u : E → F) (x d : E) :
    shiftedLinearTaylor u x d = u x + fderiv ℝ u x d := rfl

/-- At zero shift `d = 0`, `shiftedLinearTaylor u x 0 = u x`. -/
theorem shiftedLinearTaylor_zero {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (u : E → F) (x : E) :
    shiftedLinearTaylor u x 0 = u x := by simp

/-- On a real Hilbert space, `shiftedLinearTaylor` of a scalar field `φ` equals
`φ x + ⟪gradient φ x, d⟫_ℝ`. -/
theorem shiftedLinearTaylor_scalar_eq_inner_gradient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (φ : E → ℝ) (x d : E) :
    shiftedLinearTaylor φ x d = φ x + ⟪gradient φ x, d⟫_ℝ := by
  rw [shiftedLinearTaylor_def, ← toDual_gradient (𝕜 := ℝ) (f := φ) (x := x),
    InnerProductSpace.toDual_apply_apply]

/-- For a differentiable scalar field `φ : Vec2 → ℝ`, the Riesz gradient `gradient φ x` coincides
with `grad2D φ x`. -/
theorem gradient_eq_grad2D {φ : Vec2 → ℝ} {x : Vec2} (hφ : DifferentiableAt ℝ φ x) :
    gradient φ x = grad2D φ x := by
  ext i
  fin_cases i
  · change (gradient φ x) 0 =
      deriv (fun s : ℝ ↦ φ (x + s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) 0
    have h1 : (gradient φ x) 0 = ⟪gradient φ x, EuclideanSpace.single (0 : Fin 2) (1 : ℝ)⟫_ℝ := by
      rw [show EuclideanSpace.single (0 : Fin 2) (1 : ℝ) = vec2 1 0 from by
        ext j; fin_cases j <;> simp, ← vec2_eta (gradient φ x), inner_vec2]; simp
    have hφ0 : DifferentiableAt ℝ φ (x + (0 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := by
      simpa only [zero_smul, add_zero] using hφ
    rw [h1, ← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ),
      toDual_gradient (𝕜 := ℝ) (f := φ) (x := x), hφ0.deriv_comp_add_smul]
    simp
  · change (gradient φ x) 1 =
      deriv (fun s : ℝ ↦ φ (x + s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) 0
    have h1 : (gradient φ x) 1 = ⟪gradient φ x, EuclideanSpace.single (1 : Fin 2) (1 : ℝ)⟫_ℝ := by
      rw [show EuclideanSpace.single (1 : Fin 2) (1 : ℝ) = vec2 0 1 from by
        ext j; fin_cases j <;> simp, ← vec2_eta (gradient φ x), inner_vec2]; simp
    have hφ1 : DifferentiableAt ℝ φ (x + (0 : ℝ) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := by
      simpa only [zero_smul, add_zero] using hφ
    rw [h1, ← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ),
      toDual_gradient (𝕜 := ℝ) (f := φ) (x := x), hφ1.deriv_comp_add_smul]
    simp

/-- On `Vec2`, `shiftedLinearTaylor` of a differentiable scalar field `φ` equals
`φ x + ⟪grad2D φ x, d⟫_ℝ`. -/
theorem shiftedLinearTaylor_vec2_eq_grad2D {φ : Vec2 → ℝ} {x : Vec2}
    (hφ : DifferentiableAt ℝ φ x) (d : Vec2) :
    shiftedLinearTaylor φ x d = φ x + ⟪grad2D φ x, d⟫_ℝ := by
  rw [shiftedLinearTaylor_scalar_eq_inner_gradient φ x d, gradient_eq_grad2D hφ]

/-- **Integral Taylor remainder formula for `shiftedLinearTaylor`**: if `u : E → F` into a Banach
space `F` is `C²` along the segment `[x, x + d]`, then
`u (x + d) - shiftedLinearTaylor u x d = ∫ t in 0..1, (1 - t) • D²u(x + t d)(d, d)`. -/
theorem sub_shiftedLinearTaylor_eq_integral {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {u : E → F} {x d : E} (hu : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 u (x + t • d)) :
    u (x + d) - shiftedLinearTaylor u x d =
      ∫ t in (0 : ℝ)..1, (1 - t) • iteratedFDeriv ℝ 2 u (x + t • d) (fun _ ↦ d) := by
  have h2 : ((1 : ℕ) + 1 : WithTop ℕ∞) = 2 := by norm_cast
  have hu' : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ ((1 : ℕ) + 1) u (x + t • d) := by
    simpa only [h2] using hu
  have htaylor := map_add_eq_sum_add_integral_iteratedFDeriv (n := 1) (f := u) (x := x) (y := d) hu'
  have hsum : (∑ k ∈ Finset.range (1 + 1),
      (Nat.factorial k : ℝ)⁻¹ • iteratedFDeriv ℝ k u x (fun _ ↦ d)) =
      shiftedLinearTaylor u x d := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]; simp
  rw [hsum] at htaylor
  simp only [Nat.factorial_one, Nat.cast_one, inv_one, one_smul, pow_one] at htaylor
  exact sub_eq_of_eq_add' htaylor

/-- **Second-order `O(‖d‖²)` Taylor remainder bound**: if `u : E → F` is `C²` on the segment
`[x, x + d]` with `‖D²u(x + t d)‖ ≤ M` for all `t ∈ [0, 1]`, then
`‖u (x + d) - shiftedLinearTaylor u x d‖ ≤ (M / 2) * ‖d‖ ^ 2`. -/
theorem norm_sub_shiftedLinearTaylor_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {u : E → F} {x d : E} {M : ℝ}
    (hu : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 u (x + t • d))
    (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ 2 u (x + t • d)‖ ≤ M) :
    ‖u (x + d) - shiftedLinearTaylor u x d‖ ≤ (M / 2) * ‖d‖ ^ 2 := by
  rw [sub_shiftedLinearTaylor_eq_integral hu]
  have hpt : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      ‖(1 - t) • iteratedFDeriv ℝ 2 u (x + t • d) (fun _ ↦ d)‖ ≤ (1 - t) * (M * ‖d‖ ^ 2) := by
    intro t ht
    have h1mt : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    rw [norm_smul, Real.norm_of_nonneg h1mt]
    refine mul_le_mul_of_nonneg_left ?_ h1mt
    have hop : ‖iteratedFDeriv ℝ 2 u (x + t • d) (fun _ ↦ d)‖ ≤
        ‖iteratedFDeriv ℝ 2 u (x + t • d)‖ * ‖d‖ ^ 2 := by
      simpa [Finset.prod_const, Finset.card_fin] using
        (iteratedFDeriv ℝ 2 u (x + t • d)).le_opNorm (fun _ : Fin 2 ↦ d)
    exact hop.trans (mul_le_mul_of_nonneg_right (hM t (Set.Ioc_subset_Icc_self ht)) (sq_nonneg _))
  have hint_g : IntervalIntegrable (fun t : ℝ ↦ (1 - t) * (M * ‖d‖ ^ 2)) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  have hle := intervalIntegral.norm_integral_le_of_norm_le (zero_le_one' ℝ)
    (Filter.Eventually.of_forall hpt) hint_g
  have hint_val : ∫ t in (0 : ℝ)..1, (1 - t) * (M * ‖d‖ ^ 2) = (M / 2) * ‖d‖ ^ 2 := by
    rw [intervalIntegral.integral_mul_const]
    have h1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 1 :=
      continuous_const.intervalIntegrable 0 1
    have h2 : IntervalIntegrable (fun t : ℝ ↦ t) volume 0 1 :=
      continuous_id.intervalIntegrable 0 1
    rw [intervalIntegral.integral_sub h1 h2]
    simp only [intervalIntegral.integral_const, sub_zero, one_smul, integral_id, one_pow,
      zero_pow (by decide : 2 ≠ 0)]; ring
  exact hle.trans_eq hint_val

/-- **Shifted Boundary Method `O(‖d(x)‖²)` Taylor consistency bound on open convex domains**:
if `Ω` is open and convex, `u` is `C²` on `Ω` with `‖D²u‖ ≤ M` on `Ω`, and both `x` and `π(x)`
belong to `Ω`, then `‖u (π x) - shiftedLinearTaylor u x (shiftedDistanceVec π x)‖ ≤
(M / 2) * ‖shiftedDistanceVec π x‖ ^ 2`. -/
theorem norm_sub_shiftedLinearTaylor_distanceVec_le {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {Ω : Set E} (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω)
    {u : E → F} (hu : ContDiffOn ℝ 2 u Ω) {M : ℝ} (hM : ∀ y ∈ Ω, ‖iteratedFDeriv ℝ 2 u y‖ ≤ M)
    (π : E → E) {x : E} (hx : x ∈ Ω) (hπx : π x ∈ Ω) :
    ‖u (π x) - shiftedLinearTaylor u x (shiftedDistanceVec π x)‖ ≤
      (M / 2) * ‖shiftedDistanceVec π x‖ ^ 2 := by
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, x + t • shiftedDistanceVec π x ∈ Ω := fun t ht ↦ by
    have hcombo := hΩ_conv hx hπx (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    have heq : (1 - t) • x + t • π x = x + t • shiftedDistanceVec π x := by
      rw [shiftedDistanceVec_def]; module
    rwa [← heq]
  have hbound := norm_sub_shiftedLinearTaylor_le
    (fun t ht ↦ hu.contDiffAt (hΩ_open.mem_nhds (hseg t ht))) (fun t ht ↦ hM _ (hseg t ht))
  rwa [add_shiftedDistanceVec] at hbound

end DistanceAndTaylor

section DampedNormalProjection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Unrelaxed Newton normal projection step `x - (φ(x) / ‖∇φ(x)‖²) ∇φ(x)` toward the zero level
set `{y | φ y = 0}`. -/
noncomputable def normalProjectionStep (φ : E → ℝ) (x : E) : E :=
  x - (φ x / ‖gradient φ x‖ ^ 2) • gradient φ x

/-- Definitional expansion of `normalProjectionStep`. -/
theorem normalProjectionStep_def (φ : E → ℝ) (x : E) :
    normalProjectionStep φ x = x - (φ x / ‖gradient φ x‖ ^ 2) • gradient φ x := rfl

@[simp, grind =]
theorem normalProjectionStep_apply (φ : E → ℝ) (x : E) :
    normalProjectionStep φ x = x - (φ x / ‖gradient φ x‖ ^ 2) • gradient φ x := rfl

/-- Damped level-set normal projection step `x - (ω φ(x) / ‖∇φ(x)‖²) ∇φ(x)` with damping
parameter `ω : ℝ`. -/
noncomputable def dampedNormalStep (φ : E → ℝ) (ω : ℝ) (x : E) : E :=
  x - (ω * φ x / ‖gradient φ x‖ ^ 2) • gradient φ x

/-- Definitional expansion of `dampedNormalStep`. -/
theorem dampedNormalStep_def (φ : E → ℝ) (ω : ℝ) (x : E) :
    dampedNormalStep φ ω x = x - (ω * φ x / ‖gradient φ x‖ ^ 2) • gradient φ x := rfl

@[simp, grind =]
theorem dampedNormalStep_apply (φ : E → ℝ) (ω : ℝ) (x : E) :
    dampedNormalStep φ ω x = x - (ω * φ x / ‖gradient φ x‖ ^ 2) • gradient φ x := rfl

/-- `dampedNormalStep φ ω` coincides with `SaddlePoint.relaxedStep (normalProjectionStep φ) ω`. -/
theorem dampedNormalStep_eq_relaxedStep (φ : E → ℝ) (ω : ℝ) (x : E) :
    dampedNormalStep φ ω x = SaddlePoint.relaxedStep (normalProjectionStep φ) ω x := by
  rw [dampedNormalStep_def, SaddlePoint.relaxedStep_def, normalProjectionStep_def]
  have h1 : ω • (x - (φ x / ‖gradient φ x‖ ^ 2) • gradient φ x) + (1 - ω) • x =
      x - (ω * (φ x / ‖gradient φ x‖ ^ 2)) • gradient φ x := by module
  rw [h1, mul_div_assoc]

/-- At `ω = 0`, `dampedNormalStep φ 0` is the identity map. -/
theorem dampedNormalStep_zero (φ : E → ℝ) (x : E) : dampedNormalStep φ 0 x = x := by simp

/-- At `ω = 1`, `dampedNormalStep φ 1` coincides with `normalProjectionStep φ`. -/
theorem dampedNormalStep_one (φ : E → ℝ) (x : E) :
    dampedNormalStep φ 1 x = normalProjectionStep φ x := by simp

/-- Eikonal / unit-gradient specialization: when `‖gradient φ x‖ = 1`,
`dampedNormalStep φ ω x = x - (ω * φ x) • gradient φ x`. -/
theorem dampedNormalStep_of_norm_gradient_eq_one {φ : E → ℝ} {x : E}
    (hg : ‖gradient φ x‖ = 1) (ω : ℝ) :
    dampedNormalStep φ ω x = x - (ω * φ x) • gradient φ x := by
  rw [dampedNormalStep_def, hg, one_pow, div_one]

/-- **Fixed-point characterization of `dampedNormalStep`**: for `ω ≠ 0` and nondegenerate
gradient `gradient φ x ≠ 0`, `x` is a fixed point of `dampedNormalStep φ ω` if and only if
`φ x = 0` (`x` lies on the zero level set). -/
theorem dampedNormalStep_eq_self_iff {φ : E → ℝ} {ω : ℝ} (hω : ω ≠ 0) {x : E}
    (hg : gradient φ x ≠ 0) :
    dampedNormalStep φ ω x = x ↔ φ x = 0 := by
  rw [dampedNormalStep_def, sub_eq_self, smul_eq_zero, div_eq_zero_iff, mul_eq_zero,
    sq_eq_zero_iff, norm_eq_zero]
  simp [hω, hg]

/-- Displacement vector `dampedNormalStep φ ω x - x` of a damped normal step. -/
theorem dampedNormalStep_sub_self (φ : E → ℝ) (ω : ℝ) (x : E) :
    dampedNormalStep φ ω x - x = -(ω * φ x / ‖gradient φ x‖ ^ 2) • gradient φ x := by
  rw [dampedNormalStep_def, sub_sub_cancel_left, neg_smul]

/-- Euclidean norm of the displacement `dampedNormalStep φ ω x - x` equals
`|ω * φ x| / ‖gradient φ x‖`. -/
theorem norm_dampedNormalStep_sub_self (φ : E → ℝ) (ω : ℝ) (x : E) :
    ‖dampedNormalStep φ ω x - x‖ = |ω * φ x| / ‖gradient φ x‖ := by
  rw [dampedNormalStep_sub_self, norm_smul, Real.norm_eq_abs, abs_neg, abs_div,
    abs_of_nonneg (sq_nonneg ‖gradient φ x‖)]
  by_cases hg : ‖gradient φ x‖ = 0
  · simp [hg]
  · field_simp [hg]

/-- First-order Taylor linearization of `φ` along `dampedNormalStep φ ω x - x` equals
`(1 - ω) * φ x` whenever `gradient φ x ≠ 0`. -/
theorem shiftedLinearTaylor_dampedNormalStep (φ : E → ℝ) {x : E}
    (hg : gradient φ x ≠ 0) (ω : ℝ) :
    shiftedLinearTaylor φ x (dampedNormalStep φ ω x - x) = (1 - ω) * φ x := by
  rw [shiftedLinearTaylor_scalar_eq_inner_gradient φ x, dampedNormalStep_sub_self,
    inner_smul_right, real_inner_self_eq_norm_sq]
  have hgn : ‖gradient φ x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hg)
  field_simp [hgn]; ring

/-- **Second-order Taylor error on the level-set residual after `dampedNormalStep`**: if
`gradient φ x ≠ 0` and `φ` is `C²` with `‖D²φ‖ ≤ M` along the step segment, then
`|φ (dampedNormalStep φ ω x) - (1 - ω) * φ x| ≤ (M * ω² / (2 ‖∇φ(x)‖²)) |φ(x)|²`. -/
theorem abs_sub_one_sub_mul_of_dampedNormalStep_le {φ : E → ℝ} {ω : ℝ} {x : E} {M : ℝ}
    (hg : gradient φ x ≠ 0)
    (hcd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 φ (x + t • (dampedNormalStep φ ω x - x)))
    (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ 2 φ (x + t • (dampedNormalStep φ ω x - x))‖ ≤ M) :
    |φ (dampedNormalStep φ ω x) - (1 - ω) * φ x| ≤
      (M * ω ^ 2 / (2 * ‖gradient φ x‖ ^ 2)) * |φ x| ^ 2 := by
  have htay := norm_sub_shiftedLinearTaylor_le hcd hM
  rw [add_sub_cancel, shiftedLinearTaylor_dampedNormalStep φ hg ω, Real.norm_eq_abs,
    norm_dampedNormalStep_sub_self] at htay
  have hgn : ‖gradient φ x‖ ≠ 0 := norm_ne_zero_iff.mpr hg
  have hrhs : (M / 2) * (|ω * φ x| / ‖gradient φ x‖) ^ 2 =
      (M * ω ^ 2 / (2 * ‖gradient φ x‖ ^ 2)) * |φ x| ^ 2 := by
    rw [div_pow, abs_mul, mul_pow, sq_abs, sq_abs]; field_simp [hgn]
  exact htay.trans_eq hrhs

/-- **Signed-distance residual decay under `dampedNormalStep`**: under `gradient φ x ≠ 0` and
`‖D²φ‖ ≤ M` on the step segment,
`|φ (dampedNormalStep φ ω x)| ≤ |1 - ω| |φ(x)| + (M * ω² / (2 ‖∇φ(x)‖²)) |φ(x)|²`. -/
theorem abs_dampedNormalStep_le {φ : E → ℝ} {ω : ℝ} {x : E} {M : ℝ}
    (hg : gradient φ x ≠ 0)
    (hcd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 φ (x + t • (dampedNormalStep φ ω x - x)))
    (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ 2 φ (x + t • (dampedNormalStep φ ω x - x))‖ ≤ M) :
    |φ (dampedNormalStep φ ω x)| ≤
      |1 - ω| * |φ x| + (M * ω ^ 2 / (2 * ‖gradient φ x‖ ^ 2)) * |φ x| ^ 2 := by
  have hrem := abs_sub_one_sub_mul_of_dampedNormalStep_le hg hcd hM
  have htri : |φ (dampedNormalStep φ ω x)| ≤
      |φ (dampedNormalStep φ ω x) - (1 - ω) * φ x| + |(1 - ω) * φ x| := by
    simpa [sub_add_cancel] using
      abs_add_le (φ (dampedNormalStep φ ω x) - (1 - ω) * φ x) ((1 - ω) * φ x)
  rw [abs_mul] at htri; linarith

/-- **Eikonal signed-distance residual decay**: when `‖gradient φ x‖ = 1` and `ω ≤ 1`,
`|φ (dampedNormalStep φ ω x)| ≤ (1 - ω) |φ(x)| + (M * ω² / 2) |φ(x)|²`. -/
theorem abs_dampedNormalStep_le_of_norm_gradient_eq_one {φ : E → ℝ} {ω : ℝ}
    (hω1 : ω ≤ 1) {x : E} (hg : ‖gradient φ x‖ = 1) {M : ℝ}
    (hcd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 φ (x + t • (dampedNormalStep φ ω x - x)))
    (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ 2 φ (x + t • (dampedNormalStep φ ω x - x))‖ ≤ M) :
    |φ (dampedNormalStep φ ω x)| ≤ (1 - ω) * |φ x| + (M * ω ^ 2 / 2) * |φ x| ^ 2 := by
  have hg_ne : gradient φ x ≠ 0 := norm_ne_zero_iff.mp (by rw [hg]; exact one_ne_zero)
  have h := abs_dampedNormalStep_le hg_ne hcd hM
  rw [abs_of_nonneg (sub_nonneg.mpr hω1), hg, one_pow, mul_one] at h; exact h

/-- **Strict linear contraction of the signed-distance residual**: when `ω ≤ 1` and the
initial residual satisfies `(M * ω² / (2 ‖∇φ(x)‖²)) |φ(x)| ≤ ω - θ`, one step of
`dampedNormalStep φ ω` contracts `|φ|` by at least `1 - θ`:
`|φ (dampedNormalStep φ ω x)| ≤ (1 - θ) * |φ(x)|`. -/
theorem abs_dampedNormalStep_le_contract {φ : E → ℝ} {θ ω : ℝ}
    (hω1 : ω ≤ 1) {x : E} (hg : gradient φ x ≠ 0) {M : ℝ}
    (hcd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 φ (x + t • (dampedNormalStep φ ω x - x)))
    (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ 2 φ (x + t • (dampedNormalStep φ ω x - x))‖ ≤ M)
    (hsmall : (M * ω ^ 2 / (2 * ‖gradient φ x‖ ^ 2)) * |φ x| ≤ ω - θ) :
    |φ (dampedNormalStep φ ω x)| ≤ (1 - θ) * |φ x| := by
  have h := abs_dampedNormalStep_le hg hcd hM
  rw [abs_of_nonneg (sub_nonneg.mpr hω1)] at h
  have hquad : (M * ω ^ 2 / (2 * ‖gradient φ x‖ ^ 2)) * |φ x| ^ 2 ≤ (ω - θ) * |φ x| := by
    rw [show |φ x| ^ 2 = |φ x| * |φ x| from sq _, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hsmall (abs_nonneg (φ x))
  linarith

/-- **Quadratic residual decay at full Newton step `ω = 1`**:
`|φ (dampedNormalStep φ 1 x)| ≤ (M / (2 ‖∇φ(x)‖²)) |φ(x)|²`. -/
theorem abs_dampedNormalStep_one_le_quadratic {φ : E → ℝ} {x : E} (hg : gradient φ x ≠ 0) {M : ℝ}
    (hcd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 φ (x + t • (dampedNormalStep φ 1 x - x)))
    (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ 2 φ (x + t • (dampedNormalStep φ 1 x - x))‖ ≤ M) :
    |φ (dampedNormalStep φ 1 x)| ≤ (M / (2 * ‖gradient φ x‖ ^ 2)) * |φ x| ^ 2 := by
  have h := abs_sub_one_sub_mul_of_dampedNormalStep_le (ω := 1) hg hcd hM
  simpa only [sub_self, zero_mul, sub_zero, one_pow, mul_one] using h

/-- **Exact affine signed-distance residual contraction**: for a hyperplane signed-distance
function `φ y = ⟪n, y⟫_ℝ - c` with `‖n‖ = 1`, `dampedNormalStep φ ω` satisfies
`φ (dampedNormalStep φ ω x) = (1 - ω) * φ x` and projects exactly onto `{φ = 0}` at `ω = 1`. -/
theorem dampedNormalStep_affine_eq {n : E} (hn : ‖n‖ = 1) (c ω : ℝ) (x : E) :
    let φ : E → ℝ := fun y ↦ ⟪n, y⟫_ℝ - c
    gradient φ x = n ∧
    φ (dampedNormalStep φ ω x) = (1 - ω) * φ x ∧
    φ (dampedNormalStep φ 1 x) = 0 := by
  intro φ
  have hfderiv : HasFDerivAt φ (InnerProductSpace.toDual ℝ E n) x := by
    simpa [φ] using ((InnerProductSpace.toDual ℝ E n).hasFDerivAt).sub_const c
  have hgrad : gradient φ x = n := by simpa using hfderiv.hasGradientAt.gradient
  have hval : ∀ τ : ℝ, φ (dampedNormalStep φ τ x) = (1 - τ) * φ x := by
    intro τ
    rw [dampedNormalStep_def, hgrad, hn, one_pow, div_one]
    simp only [φ, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hn, one_pow,
      mul_one]
    ring
  exact ⟨hgrad, hval ω, by simpa using hval 1⟩

/-- **Planar disk signed-distance witness**: for `φ(x) = ‖x‖² - 1` on `Vec2`,
`gradient φ x = 2 • x`, fixed points of `dampedNormalStep φ ω` (`ω ≠ 0`, `x ≠ 0`) characterize
the unit circle `‖x‖ = 1`, and at `x = vec2 2 0` with `ω = 1 / 2`,
`dampedNormalStep φ (1 / 2) (vec2 2 0) = vec2 (13 / 8) 0` strictly reduces `|φ|` from `3` to
`105 / 64`. -/
theorem exists_dampedNormalStep_disk_witness :
    let φ : Vec2 → ℝ := fun x ↦ ‖x‖ ^ 2 - 1
    (∀ x : Vec2, gradient φ x = (2 : ℝ) • x) ∧
    (∀ {ω : ℝ}, ω ≠ 0 → ∀ {x : Vec2}, x ≠ 0 → (dampedNormalStep φ ω x = x ↔ ‖x‖ = 1)) ∧
    dampedNormalStep φ (1 / 2) (vec2 2 0) = vec2 (13 / 8) 0 ∧
    |φ (dampedNormalStep φ (1 / 2) (vec2 2 0))| = 105 / 64 ∧
    |φ (vec2 2 0)| = 3 ∧
    |φ (dampedNormalStep φ (1 / 2) (vec2 2 0))| < |φ (vec2 2 0)| := by
  intro φ
  have hgrad : ∀ x : Vec2, gradient φ x = (2 : ℝ) • x := fun x ↦ by
    have hsq : HasFDerivAt (fun y : Vec2 ↦ ‖y‖ ^ 2)
        ((2 : ℝ) • InnerProductSpace.toDual ℝ Vec2 x) x := by
      rw [hasFDerivAt_iff_isLittleO_nhds_zero]
      have hid : (fun h : Vec2 ↦ ‖x + h‖ ^ 2 - ‖x‖ ^ 2 -
          ((2 : ℝ) • InnerProductSpace.toDual ℝ Vec2 x) h) = fun h : Vec2 ↦ ‖h‖ ^ 2 := by
        ext h
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
          ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right]
        simp [real_inner_comm]; ring
      rw [hid, Asymptotics.isLittleO_iff]
      intro c hc
      filter_upwards [Metric.ball_mem_nhds (0 : Vec2) hc] with h hh
      rw [mem_ball_zero_iff] at hh; rw [Real.norm_of_nonneg (sq_nonneg _), sq]
      exact mul_le_mul_of_nonneg_right hh.le (norm_nonneg h)
    have hgf : HasGradientAt φ ((2 : ℝ) • x) x := by
      rw [hasGradientAt_iff_hasFDerivAt, map_smul]; exact hsq.sub_const (1 : ℝ)
    exact hgf.gradient
  have hfix : ∀ {ω : ℝ}, ω ≠ 0 → ∀ {x : Vec2}, x ≠ 0 →
      (dampedNormalStep φ ω x = x ↔ ‖x‖ = 1) := by
    intro ω hω x hx
    have hg_ne : gradient φ x ≠ 0 := by rw [hgrad x]; exact smul_ne_zero (by norm_num) hx
    rw [dampedNormalStep_eq_self_iff hω hg_ne]
    constructor
    · intro h
      have h1 : (‖x‖ - 1) * (‖x‖ + 1) = 0 := by dsimp [φ] at h; linarith
      rcases mul_eq_zero.mp h1 with h2 | h2
      · linarith
      · linarith [norm_nonneg x]
    · intro h; dsimp [φ]; rw [h, one_pow, sub_self]
  have hstep : dampedNormalStep φ (1 / 2) (vec2 2 0) = vec2 (13 / 8) 0 := by
    rw [dampedNormalStep_def, hgrad (vec2 2 0)]
    have hnorm2 : ‖(2 : ℝ) • vec2 2 0‖ ^ 2 = 16 := by rw [vec2_smul, norm_vec2_sq]; norm_num
    have hphi : φ (vec2 2 0) = 3 := by simp only [φ, norm_vec2_sq]; norm_num
    have ha : (2 : ℝ) - 1 / 2 * 3 / 16 * (2 * 2) = 13 / 8 := by norm_num
    have hb : (0 : ℝ) - 1 / 2 * 3 / 16 * (2 * 0) = 0 := by norm_num
    rw [hnorm2, hphi, vec2_smul, vec2_smul, vec2_sub, ha, hb]
  have hval_step : |φ (dampedNormalStep φ (1 / 2) (vec2 2 0))| = 105 / 64 := by
    rw [hstep]; simp only [φ, norm_vec2_sq]; norm_num
  have hval_init : |φ (vec2 2 0)| = 3 := by simp only [φ, norm_vec2_sq]; norm_num
  refine ⟨hgrad, hfix, hstep, hval_step, hval_init, ?_⟩; linarith

end DampedNormalProjection

end ShiftedBoundary

end FiniteElement.NitschePenalty
