module

public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Legendre
public import PaperLib.NumericalAnalysis.SummationByParts.CurvilinearTensor

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Radau Correction Polynomials and 2D Vector Correction Functions

Reusable mathematical infrastructure for Energy-Stable and Nonlinearly-Stable Flux Reconstruction
(ESFR / NSFR) methods on reference intervals `[-1, 1]` and reference squares `[-1, 1]^2`:

1. **$L^2([-1, 1])$ orthogonality of classical Legendre polynomials**:
   `integral_legendre_mul_eq_zero` for `Polynomial.legendre`.
2. **One-dimensional Radau / DG correction polynomials**: `radauLeftPoly` and `radauRightPoly`
   of degree at most `p + 1` built from `Polynomial.legendre`, endpoint Kronecker interpolation
   (`radauLeftPoly_neg_one`, `radauLeftPoly_one`, `radauRightPoly_neg_one`,
   `radauRightPoly_one`), and exact integration-by-parts lifting identities against polynomials of
   degree at most `p` (`integral_deriv_radauLeftPoly_mul`, `integral_deriv_radauRightPoly_mul`).
3. **Two-dimensional tensor-product vector correction functions**: `tensorVectorCorrection2D`,
   exact polynomial divergence `divTensorVectorCorrection2D`, directional derivative bridge
   `divTensorVectorCorrection2D_eq_deriv_add`, facet Kronecker-delta interpolation predicate
   `IsFacetKroneckerCorrection`, and an explicit all-degree (`p : ℕ`) tensor-product Radau
   vector correction family `radauTensorCorrection2D` (generalized to arbitrary injective facet
   node families by `radauTensorCorrection2DOf`) on `[-1, 1]^2` satisfying
   `isFacetKroneckerCorrection_radauTensorCorrection2DOf` and
   `isFacetKroneckerCorrection_radauTensorCorrection2D`.

Declarations live in the `PaperLib.NumericalAnalysis.FluxReconstruction` namespace (omitting
`FiniteElement` for brevity and stability across downstream flux-reconstruction developments).

## Main declarations

- `PaperLib.NumericalAnalysis.FluxReconstruction.integral_legendre_mul_eq_zero`.
- `PaperLib.NumericalAnalysis.FluxReconstruction.radauLeftPoly`,
  `PaperLib.NumericalAnalysis.FluxReconstruction.radauRightPoly`,
  `PaperLib.NumericalAnalysis.FluxReconstruction.natDegree_radauLeftPoly_le`,
  `PaperLib.NumericalAnalysis.FluxReconstruction.natDegree_radauRightPoly_le`,
  `PaperLib.NumericalAnalysis.FluxReconstruction.radauLeftPoly_neg_one`,
  `PaperLib.NumericalAnalysis.FluxReconstruction.radauLeftPoly_one`,
  `PaperLib.NumericalAnalysis.FluxReconstruction.radauRightPoly_neg_one`,
  `PaperLib.NumericalAnalysis.FluxReconstruction.radauRightPoly_one`,
  `PaperLib.NumericalAnalysis.FluxReconstruction.integral_deriv_radauLeftPoly_mul`,
  `PaperLib.NumericalAnalysis.FluxReconstruction.integral_deriv_radauRightPoly_mul`.
- `PaperLib.NumericalAnalysis.FluxReconstruction.tensorVectorCorrection2D`,
  `PaperLib.NumericalAnalysis.FluxReconstruction.divTensorVectorCorrection2D`,
  `PaperLib.NumericalAnalysis.FluxReconstruction.divTensorVectorCorrection2D_eq_deriv_add`,
  `PaperLib.NumericalAnalysis.FluxReconstruction.IsFacetKroneckerCorrection`,
  `PaperLib.NumericalAnalysis.FluxReconstruction.radauRefFaceNodeOf`,
  `PaperLib.NumericalAnalysis.FluxReconstruction.radauRefFaceNode`,
  `PaperLib.NumericalAnalysis.FluxReconstruction.radauRefFaceNormal`,
  `PaperLib.NumericalAnalysis.FluxReconstruction.radauTensorCorrection2DOf`,
  `PaperLib.NumericalAnalysis.FluxReconstruction.radauTensorCorrection2D`,
`PaperLib.NumericalAnalysis.FluxReconstruction.isFacetKroneckerCorrection_radauTensorCorrection2D`.
-/

public section

open NumericalAnalysis
open scoped Polynomial

namespace PaperLib.NumericalAnalysis.FluxReconstruction

/-! ### 1. Legendre Orthogonality -/

section RadauCorrection1D

/-- **Orthogonality of classical Legendre polynomials on `[-1, 1]`**: for every `q : ℝ[X]`
with `q.natDegree < n`, `∫ ξ in (-1 : ℝ)..1, (Polynomial.legendre n).eval ξ * q.eval ξ = 0`. -/
theorem integral_legendre_mul_eq_zero {n : ℕ} {q : ℝ[X]} (hq : q.natDegree < n) :
    ∫ ξ in (-1 : ℝ)..1, (Polynomial.legendre n).eval ξ * q.eval ξ = 0 := by
  let qUnit : ℝ[X] := q.comp (Polynomial.C (-1 : ℝ) + Polynomial.C (2 : ℝ) * Polynomial.X)
  have hlin : (Polynomial.C (-1 : ℝ) + Polynomial.C (2 : ℝ) * Polynomial.X).natDegree ≤ 1 := by
    refine (Polynomial.natDegree_add_le _ _).trans ?_
    rw [Polynomial.natDegree_C]
    exact max_le (Nat.zero_le 1) (Polynomial.natDegree_mul_le.trans (by simp))
  have hqUnit_deg : qUnit.natDegree < n := by
    have hmul : qUnit.natDegree ≤ q.natDegree * 1 :=
      Polynomial.natDegree_comp_le.trans
        (by simpa using Nat.mul_le_mul_left q.natDegree hlin)
    omega
  have horth := Quadrature.integral_shiftedLegendreReal_mul_eq_zero hqUnit_deg
  have hint := intervalIntegral.smul_integral_comp_add_mul
    (f := fun ξ : ℝ ↦ (Polynomial.legendre n).eval ξ * q.eval ξ) (a := (0 : ℝ)) (b := 1) 2 (-1)
  have h0 : (-1 : ℝ) + 2 * 0 = -1 := by norm_num
  have h1 : (-1 : ℝ) + 2 * 1 = 1 := by norm_num
  rw [h0, h1, smul_eq_mul] at hint
  have hfun : ∀ x : ℝ, (Polynomial.legendre n).eval (-1 + 2 * x) * q.eval (-1 + 2 * x) =
      (-1 : ℝ) ^ n * ((Quadrature.shiftedLegendreReal n).eval x * qUnit.eval x) := fun x ↦ by
    rw [Polynomial.legendre_eval_eq_neg_one_pow_mul_aeval_add_one_div_two]
    have hx : ((-1 + 2 * x) + 1) / 2 = x := by ring
    simp only [qUnit, hx, Quadrature.shiftedLegendreReal_def, Polynomial.aeval_def,
      Polynomial.eval₂_eq_eval_map, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
    rw [Subsingleton.elim (algebraMap ℤ ℝ) (Int.castRingHom ℝ)]
    ring
  simp_rw [hfun, intervalIntegral.integral_const_mul, horth, mul_zero] at hint
  exact hint.symm

/-! ### 2. One-Dimensional Radau Correction Polynomials -/

/-- Left Radau / DG correction polynomial `g_L(ξ) = ((-1)^p / 2) * (P_p(ξ) - P_{p+1}(ξ))`
of degree at most `p + 1` on `[-1, 1]`. -/
noncomputable def radauLeftPoly (p : ℕ) : ℝ[X] :=
  Polynomial.C ((-1 : ℝ) ^ p / 2) * (Polynomial.legendre p - Polynomial.legendre (p + 1))

/-- Right Radau / DG correction polynomial `g_R(ξ) = (1 / 2) * (P_p(ξ) + P_{p+1}(ξ))`
of degree at most `p + 1` on `[-1, 1]`. -/
noncomputable def radauRightPoly (p : ℕ) : ℝ[X] :=
  Polynomial.C (1 / 2 : ℝ) * (Polynomial.legendre p + Polynomial.legendre (p + 1))

theorem radauLeftPoly_def (p : ℕ) :
    radauLeftPoly p =
      Polynomial.C ((-1 : ℝ) ^ p / 2) * (Polynomial.legendre p - Polynomial.legendre (p + 1)) :=
  by rfl

theorem radauRightPoly_def (p : ℕ) :
    radauRightPoly p =
      Polynomial.C (1 / 2 : ℝ) * (Polynomial.legendre p + Polynomial.legendre (p + 1)) := by rfl

@[simp, grind =]
theorem radauLeftPoly_eval (p : ℕ) (ξ : ℝ) :
    (radauLeftPoly p).eval ξ =
      ((-1 : ℝ) ^ p / 2) *
        ((Polynomial.legendre p).eval ξ - (Polynomial.legendre (p + 1)).eval ξ) := by
  simp [radauLeftPoly_def]

@[simp, grind =]
theorem radauRightPoly_eval (p : ℕ) (ξ : ℝ) :
    (radauRightPoly p).eval ξ =
      (1 / 2 : ℝ) * ((Polynomial.legendre p).eval ξ + (Polynomial.legendre (p + 1)).eval ξ) := by
  simp [radauRightPoly_def]

/-- Degree bound `(radauLeftPoly p).natDegree ≤ p + 1`. -/
theorem natDegree_radauLeftPoly_le (p : ℕ) : (radauLeftPoly p).natDegree ≤ p + 1 := by
  rw [radauLeftPoly_def]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine (Polynomial.natDegree_sub_le _ _).trans ?_
  rw [Polynomial.natDegree_legendre, Polynomial.natDegree_legendre]
  exact max_le (Nat.le_succ p) le_rfl

/-- Degree bound `(radauRightPoly p).natDegree ≤ p + 1`. -/
theorem natDegree_radauRightPoly_le (p : ℕ) : (radauRightPoly p).natDegree ≤ p + 1 := by
  rw [radauRightPoly_def]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine (Polynomial.natDegree_add_le _ _).trans ?_
  rw [Polynomial.natDegree_legendre, Polynomial.natDegree_legendre]
  exact max_le (Nat.le_succ p) le_rfl

/-- Left endpoint Kronecker value `g_L(-1) = 1`. -/
@[grind =]
theorem radauLeftPoly_neg_one (p : ℕ) : (radauLeftPoly p).eval (-1) = 1 := by
  rw [radauLeftPoly_eval, Polynomial.legendre_eval_neg_one, Polynomial.legendre_eval_neg_one,
    pow_succ]
  have hsq : ((-1 : ℝ) ^ p) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  linear_combination hsq

/-- Right endpoint Kronecker value `g_L(1) = 0`. -/
@[grind =]
theorem radauLeftPoly_one (p : ℕ) : (radauLeftPoly p).eval 1 = 0 := by
  rw [radauLeftPoly_eval, Polynomial.legendre_eval_one, Polynomial.legendre_eval_one]
  ring

/-- Left endpoint Kronecker value `g_R(-1) = 0`. -/
@[grind =]
theorem radauRightPoly_neg_one (p : ℕ) : (radauRightPoly p).eval (-1) = 0 := by
  rw [radauRightPoly_eval, Polynomial.legendre_eval_neg_one, Polynomial.legendre_eval_neg_one,
    pow_succ]
  ring

/-- Right endpoint Kronecker value `g_R(1) = 1`. -/
@[grind =]
theorem radauRightPoly_one (p : ℕ) : (radauRightPoly p).eval 1 = 1 := by
  rw [radauRightPoly_eval, Polynomial.legendre_eval_one, Polynomial.legendre_eval_one]
  ring

private lemma poly_continuous (r : ℝ[X]) : Continuous fun ξ : ℝ ↦ r.eval ξ :=
  continuous_iff_continuousAt.mpr fun ξ ↦ (r.hasDerivAt ξ).continuousAt

private lemma integral_poly_mul_deriv_eq_zero {n : ℕ} {q : ℝ[X]} (hq : q.natDegree ≤ n) :
    ∫ ξ in (-1 : ℝ)..1, (Polynomial.legendre n).eval ξ * q.derivative.eval ξ = 0 := by
  by_cases hdeg : q.natDegree = 0
  · obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp hdeg
    simp
  · exact integral_legendre_mul_eq_zero
      ((Polynomial.natDegree_derivative_lt hdeg).trans_le hq)

/-- Exact DG lifting identity for `radauLeftPoly p`: for every polynomial `q : ℝ[X]` of degree
at most `p`, `∫ ξ in -1..1, (radauLeftPoly p).derivative.eval ξ * q.eval ξ = -q.eval (-1)`. -/
theorem integral_deriv_radauLeftPoly_mul {p : ℕ} {q : ℝ[X]} (hq : q.natDegree ≤ p) :
    ∫ ξ in (-1 : ℝ)..1, (radauLeftPoly p).derivative.eval ξ * q.eval ξ = -q.eval (-1) := by
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (-1 : ℝ)) (b := 1)
    (u := fun ξ ↦ (radauLeftPoly p).eval ξ) (u' := fun ξ ↦ (radauLeftPoly p).derivative.eval ξ)
    (v := fun ξ ↦ q.eval ξ) (v' := fun ξ ↦ q.derivative.eval ξ)
    (fun ξ _ ↦ (radauLeftPoly p).hasDerivAt ξ) (fun ξ _ ↦ q.hasDerivAt ξ)
    ((poly_continuous (radauLeftPoly p).derivative).intervalIntegrable _ _)
    ((poly_continuous q.derivative).intervalIntegrable _ _)
  rw [radauLeftPoly_one, radauLeftPoly_neg_one, zero_mul, one_mul, zero_sub] at hibp
  have horth : ∫ ξ in (-1 : ℝ)..1, (radauLeftPoly p).eval ξ * q.derivative.eval ξ = 0 := by
    have hfun : ∀ ξ : ℝ, (radauLeftPoly p).eval ξ * q.derivative.eval ξ =
        ((-1 : ℝ) ^ p / 2) * ((Polynomial.legendre p).eval ξ * q.derivative.eval ξ -
          (Polynomial.legendre (p + 1)).eval ξ * q.derivative.eval ξ) := fun ξ ↦ by
      rw [radauLeftPoly_eval]; ring
    simp_rw [hfun, intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_sub
      (f := fun ξ ↦ (Polynomial.legendre p).eval ξ * q.derivative.eval ξ)
      (g := fun ξ ↦ (Polynomial.legendre (p + 1)).eval ξ * q.derivative.eval ξ)
      (((poly_continuous (Polynomial.legendre p)).mul
        (poly_continuous q.derivative)).intervalIntegrable _ _)
      (((poly_continuous (Polynomial.legendre (p + 1))).mul
        (poly_continuous q.derivative)).intervalIntegrable _ _),
      integral_poly_mul_deriv_eq_zero hq,
      integral_poly_mul_deriv_eq_zero (hq.trans (Nat.le_succ p)), sub_self, mul_zero]
  linarith [hibp, horth]

/-- Exact DG lifting identity for `radauRightPoly p`: for every polynomial `q : ℝ[X]` of degree
at most `p`, `∫ ξ in -1..1, (radauRightPoly p).derivative.eval ξ * q.eval ξ = q.eval 1`. -/
theorem integral_deriv_radauRightPoly_mul {p : ℕ} {q : ℝ[X]} (hq : q.natDegree ≤ p) :
    ∫ ξ in (-1 : ℝ)..1, (radauRightPoly p).derivative.eval ξ * q.eval ξ = q.eval 1 := by
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (-1 : ℝ)) (b := 1)
    (u := fun ξ ↦ (radauRightPoly p).eval ξ) (u' := fun ξ ↦ (radauRightPoly p).derivative.eval ξ)
    (v := fun ξ ↦ q.eval ξ) (v' := fun ξ ↦ q.derivative.eval ξ)
    (fun ξ _ ↦ (radauRightPoly p).hasDerivAt ξ) (fun ξ _ ↦ q.hasDerivAt ξ)
    ((poly_continuous (radauRightPoly p).derivative).intervalIntegrable _ _)
    ((poly_continuous q.derivative).intervalIntegrable _ _)
  rw [radauRightPoly_one, radauRightPoly_neg_one, one_mul, zero_mul, sub_zero] at hibp
  have horth : ∫ ξ in (-1 : ℝ)..1, (radauRightPoly p).eval ξ * q.derivative.eval ξ = 0 := by
    have hfun : ∀ ξ : ℝ, (radauRightPoly p).eval ξ * q.derivative.eval ξ =
        (1 / 2 : ℝ) * ((Polynomial.legendre p).eval ξ * q.derivative.eval ξ +
          (Polynomial.legendre (p + 1)).eval ξ * q.derivative.eval ξ) := fun ξ ↦ by
      rw [radauRightPoly_eval]; ring
    simp_rw [hfun, intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_add
      (f := fun ξ ↦ (Polynomial.legendre p).eval ξ * q.derivative.eval ξ)
      (g := fun ξ ↦ (Polynomial.legendre (p + 1)).eval ξ * q.derivative.eval ξ)
      (((poly_continuous (Polynomial.legendre p)).mul
        (poly_continuous q.derivative)).intervalIntegrable _ _)
      (((poly_continuous (Polynomial.legendre (p + 1))).mul
        (poly_continuous q.derivative)).intervalIntegrable _ _),
      integral_poly_mul_deriv_eq_zero hq,
      integral_poly_mul_deriv_eq_zero (hq.trans (Nat.le_succ p)), add_zero, mul_zero]
  linarith [hibp, horth]

end RadauCorrection1D

/-! ### 3. Two-Dimensional Tensor-Product Vector Correction Functions -/

section TensorCorrection2D

/-- Two-dimensional tensor-product vector correction function
`g(ξ, η) = [(χ_{p+1}(ξ) ⊗ χ_p(η)) ĝ₁ᵀ, (χ_p(ξ) ⊗ χ_{p+1}(η)) ĝ₂ᵀ] ∈ ℝ²`. -/
def tensorVectorCorrection2D {Np Np1 : ℕ} (χp : Fin Np → ℝ[X]) (χp1 : Fin Np1 → ℝ[X])
    (gHat1 : Fin Np1 → Fin Np → ℝ) (gHat2 : Fin Np → Fin Np1 → ℝ) (ξ η : ℝ) : ℝ × ℝ :=
  (∑ a : Fin Np1, ∑ b : Fin Np, gHat1 a b * (χp1 a).eval ξ * (χp b).eval η,
    ∑ a : Fin Np, ∑ b : Fin Np1, gHat2 a b * (χp a).eval ξ * (χp1 b).eval η)

theorem tensorVectorCorrection2D_def {Np Np1 : ℕ} (χp : Fin Np → ℝ[X]) (χp1 : Fin Np1 → ℝ[X])
    (gHat1 : Fin Np1 → Fin Np → ℝ) (gHat2 : Fin Np → Fin Np1 → ℝ) :
    tensorVectorCorrection2D χp χp1 gHat1 gHat2 = fun ξ η ↦
      (∑ a : Fin Np1, ∑ b : Fin Np, gHat1 a b * (χp1 a).eval ξ * (χp b).eval η,
        ∑ a : Fin Np, ∑ b : Fin Np1, gHat2 a b * (χp a).eval ξ * (χp1 b).eval η) := by rfl

@[simp, grind =]
theorem tensorVectorCorrection2D_fst {Np Np1 : ℕ} (χp : Fin Np → ℝ[X]) (χp1 : Fin Np1 → ℝ[X])
    (gHat1 : Fin Np1 → Fin Np → ℝ) (gHat2 : Fin Np → Fin Np1 → ℝ) (ξ η : ℝ) :
    (tensorVectorCorrection2D χp χp1 gHat1 gHat2 ξ η).1 =
      ∑ a : Fin Np1, ∑ b : Fin Np, gHat1 a b * (χp1 a).eval ξ * (χp b).eval η := by rfl

@[simp, grind =]
theorem tensorVectorCorrection2D_snd {Np Np1 : ℕ} (χp : Fin Np → ℝ[X]) (χp1 : Fin Np1 → ℝ[X])
    (gHat1 : Fin Np1 → Fin Np → ℝ) (gHat2 : Fin Np → Fin Np1 → ℝ) (ξ η : ℝ) :
    (tensorVectorCorrection2D χp χp1 gHat1 gHat2 ξ η).2 =
      ∑ a : Fin Np, ∑ b : Fin Np1, gHat2 a b * (χp a).eval ξ * (χp1 b).eval η := by rfl

/-- Reference-space divergence `∇^r · g(ξ, η) = ∂_ξ g₁(ξ, η) + ∂_η g₂(ξ, η)` of a 2D
tensor-product vector correction function. -/
noncomputable def divTensorVectorCorrection2D {Np Np1 : ℕ} (χp : Fin Np → ℝ[X])
    (χp1 : Fin Np1 → ℝ[X]) (gHat1 : Fin Np1 → Fin Np → ℝ) (gHat2 : Fin Np → Fin Np1 → ℝ)
    (ξ η : ℝ) : ℝ :=
  (∑ a : Fin Np1, ∑ b : Fin Np, gHat1 a b * (χp1 a).derivative.eval ξ * (χp b).eval η) +
    (∑ a : Fin Np, ∑ b : Fin Np1, gHat2 a b * (χp a).eval ξ * (χp1 b).derivative.eval η)

theorem divTensorVectorCorrection2D_def {Np Np1 : ℕ} (χp : Fin Np → ℝ[X]) (χp1 : Fin Np1 → ℝ[X])
    (gHat1 : Fin Np1 → Fin Np → ℝ) (gHat2 : Fin Np → Fin Np1 → ℝ) :
    divTensorVectorCorrection2D χp χp1 gHat1 gHat2 = fun ξ η ↦
      (∑ a : Fin Np1, ∑ b : Fin Np, gHat1 a b * (χp1 a).derivative.eval ξ * (χp b).eval η) +
        (∑ a : Fin Np, ∑ b : Fin Np1, gHat2 a b * (χp a).eval ξ * (χp1 b).derivative.eval η) :=
  by rfl

@[grind =]
theorem divTensorVectorCorrection2D_apply {Np Np1 : ℕ} (χp : Fin Np → ℝ[X])
    (χp1 : Fin Np1 → ℝ[X]) (gHat1 : Fin Np1 → Fin Np → ℝ) (gHat2 : Fin Np → Fin Np1 → ℝ)
    (ξ η : ℝ) :
    divTensorVectorCorrection2D χp χp1 gHat1 gHat2 ξ η =
      (∑ a : Fin Np1, ∑ b : Fin Np, gHat1 a b * (χp1 a).derivative.eval ξ * (χp b).eval η) +
        (∑ a : Fin Np, ∑ b : Fin Np1, gHat2 a b * (χp a).eval ξ * (χp1 b).derivative.eval η) :=
  by rfl

/-- Exact calculus bridge: `divTensorVectorCorrection2D` equals `∂_ξ g₁ + ∂_η g₂`. -/
theorem divTensorVectorCorrection2D_eq_deriv_add {Np Np1 : ℕ} (χp : Fin Np → ℝ[X])
    (χp1 : Fin Np1 → ℝ[X]) (gHat1 : Fin Np1 → Fin Np → ℝ) (gHat2 : Fin Np → Fin Np1 → ℝ)
    (ξ η : ℝ) :
    divTensorVectorCorrection2D χp χp1 gHat1 gHat2 ξ η =
      deriv (fun s ↦ (tensorVectorCorrection2D χp χp1 gHat1 gHat2 s η).1) ξ +
        deriv (fun t ↦ (tensorVectorCorrection2D χp χp1 gHat1 gHat2 ξ t).2) η := by
  have h1 : HasDerivAt (fun s ↦ (tensorVectorCorrection2D χp χp1 gHat1 gHat2 s η).1)
      (∑ a : Fin Np1, ∑ b : Fin Np, gHat1 a b * (χp1 a).derivative.eval ξ * (χp b).eval η) ξ := by
    simp_rw [tensorVectorCorrection2D_fst]
    refine HasDerivAt.fun_sum fun a _ ↦ HasDerivAt.fun_sum fun b _ ↦ ?_
    exact (((χp1 a).hasDerivAt ξ).const_mul (gHat1 a b)).mul_const ((χp b).eval η)
  have h2 : HasDerivAt (fun t ↦ (tensorVectorCorrection2D χp χp1 gHat1 gHat2 ξ t).2)
      (∑ a : Fin Np, ∑ b : Fin Np1, gHat2 a b * (χp a).eval ξ * (χp1 b).derivative.eval η) η := by
    simp_rw [tensorVectorCorrection2D_snd]
    refine HasDerivAt.fun_sum fun a _ ↦ HasDerivAt.fun_sum fun b _ ↦ ?_
    exact ((χp1 b).hasDerivAt η).const_mul (gHat2 a b * (χp a).eval ξ)
  rw [h1.deriv, h2.deriv, divTensorVectorCorrection2D_apply]

/-- Facet Kronecker-delta normal boundary interpolation condition for vector correction functions
`g f k : ℝ × ℝ → ℝ × ℝ` on facet quadrature nodes `ξf f k` and reference normals `nf f k`:
`g^{f,k}(ξ_{f_i, k_j}) · n̂_{f_i, k_j} = δ_{f f_i} δ_{k k_j}`. -/
def IsFacetKroneckerCorrection {Nf Nfp : ℕ} (g : Fin Nf → Fin Nfp → ℝ × ℝ → ℝ × ℝ)
    (ξf : Fin Nf → Fin Nfp → ℝ × ℝ) (nf : Fin Nf → Fin Nfp → ℝ × ℝ) : Prop :=
  ∀ f k f' k',
    (g f k (ξf f' k')).1 * (nf f' k').1 + (g f k (ξf f' k')).2 * (nf f' k').2 =
      if f = f' ∧ k = k' then 1 else 0

theorem isFacetKroneckerCorrection_def {Nf Nfp : ℕ} (g : Fin Nf → Fin Nfp → ℝ × ℝ → ℝ × ℝ)
    (ξf : Fin Nf → Fin Nfp → ℝ × ℝ) (nf : Fin Nf → Fin Nfp → ℝ × ℝ) :
    IsFacetKroneckerCorrection g ξf nf =
      ∀ f k f' k',
        (g f k (ξf f' k')).1 * (nf f' k').1 + (g f k (ξf f' k')).2 * (nf f' k').2 =
          if f = f' ∧ k = k' then 1 else 0 := by rfl

theorem isFacetKroneckerCorrection_iff {Nf Nfp : ℕ} (g : Fin Nf → Fin Nfp → ℝ × ℝ → ℝ × ℝ)
    (ξf : Fin Nf → Fin Nfp → ℝ × ℝ) (nf : Fin Nf → Fin Nfp → ℝ × ℝ) :
    IsFacetKroneckerCorrection g ξf nf ↔
      ∀ f k f' k',
        (g f k (ξf f' k')).1 * (nf f' k').1 + (g f k (ξf f' k')).2 * (nf f' k').2 =
          if f = f' ∧ k = k' then 1 else 0 := Iff.rfl

/-- Reference facet GLL quadrature node on `[-1, 1]^2` for face `f : Fin 4` (`0`: bottom
`η = -1`, `1`: right `ξ = 1`, `2`: top `η = 1`, `3`: left `ξ = -1`) and node `k : Fin (p + 1)`. -/
noncomputable def radauRefFaceNode (p : ℕ) (f : Fin 4) (k : Fin (p + 1)) : ℝ × ℝ :=
  let s := SummationByParts.gllRefNodes p k
  match f with
  | 0 => (s, -1)
  | 1 => (1, s)
  | 2 => (s, 1)
  | 3 => (-1, s)

/-- Outward unit normal vector on `[-1, 1]^2` for face `f : Fin 4` and node `k : Fin (p + 1)`. -/
def radauRefFaceNormal (p : ℕ) (f : Fin 4) (_ : Fin (p + 1)) : ℝ × ℝ :=
  match f with
  | 0 => (0, -1)
  | 1 => (1, 0)
  | 2 => (0, 1)
  | 3 => (-1, 0)

theorem radauRefFaceNode_def (p : ℕ) (f : Fin 4) (k : Fin (p + 1)) :
    radauRefFaceNode p f k =
      let s := SummationByParts.gllRefNodes p k
      match f with
      | 0 => (s, -1)
      | 1 => (1, s)
      | 2 => (s, 1)
      | 3 => (-1, s) := by rfl

theorem radauRefFaceNormal_def (p : ℕ) (f : Fin 4) (k : Fin (p + 1)) :
    radauRefFaceNormal p f k =
      match f with
      | 0 => (0, -1)
      | 1 => (1, 0)
      | 2 => (0, 1)
      | 3 => (-1, 0) := by rfl

/-- Explicit 2D tensor-product Radau vector correction function `g^{f,k}(ξ, η)` on `[-1, 1]^2`
of polynomial degree `(p + 1, p)` / `(p, p + 1)` associated with face `f : Fin 4` and GLL facet
node `k : Fin (p + 1)`. -/
noncomputable def radauTensorCorrection2D (p : ℕ) (f : Fin 4) (k : Fin (p + 1))
    (ξ η : ℝ) : ℝ × ℝ :=
  let lag := Lagrange.basis Finset.univ (SummationByParts.gllRefNodes p) k
  match f with
  | 0 => (0, -(lag.eval ξ * (radauLeftPoly p).eval η))
  | 1 => ((radauRightPoly p).eval ξ * lag.eval η, 0)
  | 2 => (0, lag.eval ξ * (radauRightPoly p).eval η)
  | 3 => (-((radauLeftPoly p).eval ξ * lag.eval η), 0)

theorem radauTensorCorrection2D_def (p : ℕ) (f : Fin 4) (k : Fin (p + 1)) :
    radauTensorCorrection2D p f k = fun ξ η ↦
      let lag := Lagrange.basis Finset.univ (SummationByParts.gllRefNodes p) k
      match f with
      | 0 => (0, -(lag.eval ξ * (radauLeftPoly p).eval η))
      | 1 => ((radauRightPoly p).eval ξ * lag.eval η, 0)
      | 2 => (0, lag.eval ξ * (radauRightPoly p).eval η)
      | 3 => (-((radauLeftPoly p).eval ξ * lag.eval η), 0) := by rfl

private lemma lagrange_gll_kronecker (p : ℕ) (k k' : Fin (p + 1)) :
    (Lagrange.basis Finset.univ (SummationByParts.gllRefNodes p) k).eval
        (SummationByParts.gllRefNodes p k') =
      if k = k' then 1 else 0 := by
  have hinj := SummationByParts.injective_gllRefNodes p
  by_cases hkk' : k = k'
  · subst hkk'
    simp [Lagrange.eval_basis_self hinj.injOn (Finset.mem_univ k)]
  · simp [hkk', Lagrange.eval_basis_of_ne hkk' (Finset.mem_univ k')]

/-- **All-degree 2D tensor-product Radau correction theorem**: for every polynomial degree
`p : ℕ`, `radauTensorCorrection2D p` satisfies the facet Kronecker-delta normal boundary condition
`IsFacetKroneckerCorrection` across all 4 faces and `p + 1` GLL facet nodes of `[-1, 1]^2`. -/
theorem isFacetKroneckerCorrection_radauTensorCorrection2D (p : ℕ) :
    IsFacetKroneckerCorrection (fun f k x ↦ radauTensorCorrection2D p f k x.1 x.2)
      (radauRefFaceNode p) (radauRefFaceNormal p) := by
  rw [isFacetKroneckerCorrection_iff]
  intro f k f' k'
  fin_cases f <;> fin_cases f' <;>
    simp only [radauTensorCorrection2D, radauRefFaceNode, radauRefFaceNormal,
      lagrange_gll_kronecker, radauLeftPoly_neg_one, radauLeftPoly_one,
      radauRightPoly_neg_one, radauRightPoly_one] <;>
    simp

end TensorCorrection2D

end PaperLib.NumericalAnalysis.FluxReconstruction
