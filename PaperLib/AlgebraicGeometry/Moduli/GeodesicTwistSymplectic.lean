module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Complex.Wirtinger.Basic

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Complex.Wirtinger.Radial

/-!
# Geodesic Twist Beltrami Differentials and Wolpert's Weil--Petersson Symplectic Theorem

Standard Lean axioms analytic and symplectic infrastructure deriving Wolpert's magic formula
$\omega^{\mathrm{WP}} = \omega^{\mathrm{FN}}$ from annular Fenchel--Nielsen geodesic twists and
length-twist Weil--Petersson duality (`namespace PaperLib.AlgebraicGeometry`):

1. **Annular Fenchel--Nielsen twist trivialization, Beltrami differential, and quadratic
   differential pairing**:
   `PaperLib.AlgebraicGeometry.annularTwistTrivialization`,
   `PaperLib.AlgebraicGeometry.annularTwistBeltrami`,
   `PaperLib.AlgebraicGeometry.conjWirtinger_deriv_annularTwistTrivialization`,
   `PaperLib.AlgebraicGeometry.quadraticDiffCircleIntegral`,
   `PaperLib.AlgebraicGeometry.quadraticDiffCircleIntegral_eq_neg_mul_polar`,
   `PaperLib.AlgebraicGeometry.annularTwistBeltrami_pairing_eq`,
   `PaperLib.AlgebraicGeometry.annularTwistBeltrami_pairing_eq_neg_one`,
   `PaperLib.AlgebraicGeometry.annularTwistBeltrami_pairing_eq_one`, and
   `PaperLib.AlgebraicGeometry.annularTwistBeltrami_pairing_eq_of_cutoff`.
2. **Hyperbolic cylinder conformal metric and radial Liouville curvature equation**:
   `PaperLib.AlgebraicGeometry.hyperbolicCylinderDensity`,
   `PaperLib.AlgebraicGeometry.hyperbolicCylinderDensity_at_waist`,
   `PaperLib.AlgebraicGeometry.hyperbolicCylinderDensity_liouville_ode`, and
   `PaperLib.AlgebraicGeometry.eventually_hyperbolicCylinderDensity_liouville_ode`.
3. **Weil--Petersson Hermitian pairing, Fenchel--Nielsen symplectic form, and Wolpert's theorem**:
   `PaperLib.AlgebraicGeometry.wpHermitianPairing`,
   `PaperLib.AlgebraicGeometry.wpSymplecticForm`,
   `PaperLib.AlgebraicGeometry.fenchelNielsenSymplecticForm`,
   `PaperLib.AlgebraicGeometry.wpSymplecticForm_twist_twist_eq_zero`,
   `PaperLib.AlgebraicGeometry.wpSymplecticForm_length_length_eq_zero`,
   `PaperLib.AlgebraicGeometry.wpSymplecticForm_twist_length_eq`,
   `PaperLib.AlgebraicGeometry.wpSymplecticForm_eq_fenchelNielsenSymplecticForm`,
   `PaperLib.AlgebraicGeometry.wirtinger_tau_eq_neg_I_wp`, and
   `PaperLib.AlgebraicGeometry.deriv_length_twist_skew`.

## Main definitions

* `PaperLib.AlgebraicGeometry.annularTwistTrivialization`,
  `PaperLib.AlgebraicGeometry.annularTwistBeltrami`,
  `PaperLib.AlgebraicGeometry.quadraticDiffCircleIntegral`
* `PaperLib.AlgebraicGeometry.hyperbolicCylinderDensity`
* `PaperLib.AlgebraicGeometry.wpHermitianPairing`,
  `PaperLib.AlgebraicGeometry.wpSymplecticForm`,
  `PaperLib.AlgebraicGeometry.fenchelNielsenSymplecticForm`

## Main results

* `PaperLib.AlgebraicGeometry.conjWirtinger_deriv_annularTwistTrivialization`,
  `PaperLib.AlgebraicGeometry.quadraticDiffCircleIntegral_eq_neg_mul_polar`,
  `PaperLib.AlgebraicGeometry.annularTwistBeltrami_pairing_eq`,
  `PaperLib.AlgebraicGeometry.annularTwistBeltrami_pairing_eq_neg_one`,
  `PaperLib.AlgebraicGeometry.annularTwistBeltrami_pairing_eq_one`,
  `PaperLib.AlgebraicGeometry.annularTwistBeltrami_pairing_eq_of_cutoff`
* `PaperLib.AlgebraicGeometry.hyperbolicCylinderDensity_at_waist`,
  `PaperLib.AlgebraicGeometry.hyperbolicCylinderDensity_liouville_ode`,
  `PaperLib.AlgebraicGeometry.eventually_hyperbolicCylinderDensity_liouville_ode`
* `PaperLib.AlgebraicGeometry.wpSymplecticForm_twist_twist_eq_zero`,
  `PaperLib.AlgebraicGeometry.wpSymplecticForm_length_length_eq_zero`,
  `PaperLib.AlgebraicGeometry.wpSymplecticForm_twist_length_eq`,
  `PaperLib.AlgebraicGeometry.wpSymplecticForm_eq_fenchelNielsenSymplecticForm`,
  `PaperLib.AlgebraicGeometry.wirtinger_tau_eq_neg_I_wp`,
  `PaperLib.AlgebraicGeometry.deriv_length_twist_skew`

## References

* Scott A. Wolpert, *The Fenchel-Nielsen Deformation*, Annals of Mathematics 115 (1982), no. 3,
  501–528 (`doi:10.2307/2007011`).
* Scott A. Wolpert, *On the Symplectic Geometry of Deformations of a Hyperbolic Surface*, Annals of
  Mathematics 117 (1983), no. 2, 207–234 (`doi:10.2307/2007075`).
* Scott A. Wolpert, *On the Weil-Petersson Geometry of the Moduli Space of Curves*, American
  Journal of Mathematics 107 (1985), no. 4, 969–997 (`doi:10.2307/2374363`).
* John Hamal Hubbard, *Teichmüller Theory and Applications to Geometry, Topology, and Dynamics*,
  Matrix Editions, 2016.
* Yoichi Imayoshi and Masahiko Taniguchi, *An Introduction to Teichmüller Spaces*, Springer, 1992
  (`doi:10.1007/978-4-431-68174-8`).
-/

public section

noncomputable section

open Complex MeasureTheory Set Metric Filter Topology
open scoped ComplexConjugate Real Interval

namespace PaperLib.AlgebraicGeometry

/-! ### 1. Annular Fenchel--Nielsen Twist Beltrami Differential and Quadratic Differentials -/

/-- Quasiconformal annular twist trivialization `z ↦ exp(i * sign * (τ / r₀) * h(‖z‖)) * z`
along an annular collar of waist radius `r₀` with radial cutoff `h`. -/
@[expose] def annularTwistTrivialization (r₀ : ℝ) (h : ℝ → ℝ) (sign : ℝ) (z : ℂ) (τ : ℝ) : ℂ :=
  Complex.exp (Complex.I * ↑(sign * (τ / r₀) * h ‖z‖)) * z

/-- Definitional unfolding of `annularTwistTrivialization`. -/
theorem annularTwistTrivialization_def (r₀ : ℝ) (h : ℝ → ℝ) (sign : ℝ) (z : ℂ) (τ : ℝ) :
    annularTwistTrivialization r₀ h sign z τ =
      Complex.exp (Complex.I * ↑(sign * (τ / r₀) * h ‖z‖)) * z :=
  rfl

@[simp, grind =]
theorem annularTwistTrivialization_zero (r₀ : ℝ) (h : ℝ → ℝ) (sign : ℝ) (z : ℂ) :
    annularTwistTrivialization r₀ h sign z 0 = z := by
  simp [annularTwistTrivialization]

/-- Infinitesimal Beltrami coefficient
`μ(z) = i * (sign / 2) * (z² / (‖z‖ * r₀)) * h'(‖z‖)` associated to an annular twist of waist
radius `r₀` and radial cutoff derivative `h'`. -/
@[expose] def annularTwistBeltrami (r₀ : ℝ) (h' : ℝ → ℝ) (sign : ℝ) (z : ℂ) : ℂ :=
  Complex.I * (sign / 2) * (z ^ 2 / (↑‖z‖ * ↑r₀)) * ↑(h' ‖z‖)

/-- Definitional unfolding of `annularTwistBeltrami`. -/
theorem annularTwistBeltrami_def (r₀ : ℝ) (h' : ℝ → ℝ) (sign : ℝ) (z : ℂ) :
    annularTwistBeltrami r₀ h' sign z =
      Complex.I * (sign / 2) * (z ^ 2 / (↑‖z‖ * ↑r₀)) * ↑(h' ‖z‖) :=
  rfl

/-- Evaluation of `annularTwistBeltrami` in polar coordinates `z = r * exp(i * θ)` for `0 < r`. -/
theorem annularTwistBeltrami_polar {r₀ r θ : ℝ} (hr : 0 < r) (hr₀ : r₀ ≠ 0) (h' : ℝ → ℝ)
    (sign : ℝ) :
    annularTwistBeltrami r₀ h' sign (↑r * Complex.exp (Complex.I * ↑θ)) =
      Complex.I * (sign / 2) * (↑r / ↑r₀) * Complex.exp (2 * Complex.I * ↑θ) * ↑(h' r) := by
  have hnorm : ‖(↑r : ℂ) * Complex.exp (Complex.I * ↑θ)‖ = r := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, mul_comm (Complex.I),
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hrC : (↑r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hr₀C : (↑r₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₀
  rw [annularTwistBeltrami_def, hnorm, mul_pow, ← Complex.exp_nat_mul]
  have hexp : (↑(2 : ℕ) : ℂ) * (Complex.I * ↑θ) = 2 * Complex.I * ↑θ := by
    push_cast
    ring
  rw [hexp]
  field_simp [hrC, hr₀C]

/-- The `τ`-derivative at `τ = 0` of `annularTwistTrivialization` is the infinitesimal twist
vector field `z ↦ i * (sign * h(‖z‖) / r₀) * z`. -/
theorem hasDerivAt_annularTwistTrivialization (r₀ : ℝ) (h : ℝ → ℝ) (sign : ℝ) (z : ℂ) :
    HasDerivAt (annularTwistTrivialization r₀ h sign z)
      (Complex.I * ↑(sign * h ‖z‖ / r₀) * z) 0 := by
  have hlin : HasDerivAt (fun τ : ℝ ↦ sign * (τ / r₀) * h ‖z‖) (sign * h ‖z‖ / r₀) 0 := by
    have h1 : HasDerivAt (fun τ : ℝ ↦ τ * (sign * h ‖z‖ / r₀)) (1 * (sign * h ‖z‖ / r₀)) 0 :=
      (hasDerivAt_id (0 : ℝ)).mul_const _
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h1
  have hexp : HasDerivAt
      (fun τ : ℝ ↦ Complex.exp (Complex.I * ↑(sign * (τ / r₀) * h ‖z‖)))
      (Complex.exp (Complex.I * ↑(sign * (0 / r₀) * h ‖z‖)) *
        (Complex.I * ↑(sign * h ‖z‖ / r₀))) 0 :=
    ((hlin.ofReal_comp).const_mul Complex.I).cexp
  have hfn_eq : (fun τ : ℝ ↦ Complex.exp (Complex.I * ↑(sign * (τ / r₀) * h ‖z‖)) * z) =
      annularTwistTrivialization r₀ h sign z :=
    rfl
  rw [← hfn_eq]
  exact (hexp.mul_const z).congr_deriv (by simp)

@[simp, grind =]
theorem deriv_annularTwistTrivialization_zero (r₀ : ℝ) (h : ℝ → ℝ) (sign : ℝ) (z : ℂ) :
    deriv (annularTwistTrivialization r₀ h sign z) 0 =
      Complex.I * ↑(sign * h ‖z‖ / r₀) * z :=
  (hasDerivAt_annularTwistTrivialization r₀ h sign z).deriv

/-- For `z ≠ 0`, `r₀ ≠ 0`, and `DifferentiableAt ℝ h ‖z‖`, the `∂_{\bar z}` Wirtinger derivative
at `z` of `w ↦ deriv (annularTwistTrivialization r₀ h sign w) 0` equals
`annularTwistBeltrami r₀ (deriv h) sign z`. -/
theorem conjWirtinger_deriv_annularTwistTrivialization
    {r₀ : ℝ} {h : ℝ → ℝ} {sign : ℝ} {z : ℂ}
    (hz : z ≠ 0) (hr₀ : r₀ ≠ 0) (hh : DifferentiableAt ℝ h ‖z‖) :
    TauCeti.conjWirtingerDeriv
      (fun w ↦ deriv (annularTwistTrivialization r₀ h sign w) 0) z 1 =
      annularTwistBeltrami r₀ (deriv h) sign z := by
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hsq_pos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos hnorm_pos
  let C : ℝ → ℝ := fun u ↦ (sign / r₀) * h (Real.sqrt u)
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (‖z‖ ^ 2))) (‖z‖ ^ 2) :=
    Real.hasDerivAt_sqrt hsq_pos.ne'
  have hh' : HasDerivAt h (deriv h ‖z‖) (Real.sqrt (‖z‖ ^ 2)) := by
    rw [Real.sqrt_sq hnorm_pos.le]
    exact hh.hasDerivAt
  have hC : HasDerivAt C ((sign / r₀) * (deriv h ‖z‖ * (2 * ‖z‖)⁻¹)) (‖z‖ ^ 2) := by
    refine ((hh'.comp (‖z‖ ^ 2) hsqrt).const_mul (sign / r₀)).congr_deriv ?_
    rw [Real.sqrt_sq hnorm_pos.le]
    ring
  have hrad : TauCeti.conjWirtingerDeriv (fun w : ℂ ↦ (C (‖w‖ ^ 2) : ℂ)) z 1 =
      ↑((sign / r₀) * (deriv h ‖z‖ * (2 * ‖z‖)⁻¹)) * z :=
    TauCeti.conjWirtingerDeriv_ofReal_comp_norm_sq_apply_one hC
  have hCeq : (fun w : ℂ ↦ (C (‖w‖ ^ 2) : ℂ)) =
      fun w : ℂ ↦ ↑(sign * h ‖w‖ / r₀) := by
    ext w
    simp only [C, Real.sqrt_sq (norm_nonneg w)]
    ring_nf
  have hf_diff : DifferentiableAt ℝ (fun w : ℂ ↦ (C (‖w‖ ^ 2) : ℂ)) z :=
    (TauCeti.hasFDerivAt_ofReal_comp_norm_sq hC).differentiableAt
  have hsmul : TauCeti.conjWirtingerDeriv
      (fun w : ℂ ↦ Complex.I * ↑(sign * h ‖w‖ / r₀)) z 1 =
      Complex.I * (↑((sign / r₀) * (deriv h ‖z‖ * (2 * ‖z‖)⁻¹)) * z) := by
    have h1 : (fun w : ℂ ↦ Complex.I * ↑(sign * h ‖w‖ / r₀)) =
        Complex.I • fun w : ℂ ↦ (C (‖w‖ ^ 2) : ℂ) := by
      ext w
      simp [hCeq]
    rw [h1, TauCeti.conjWirtingerDeriv_const_smul, smul_apply, hrad, smul_eq_mul]
  have hsmul_diff : DifferentiableAt ℝ (fun w : ℂ ↦ Complex.I * ↑(sign * h ‖w‖ / r₀)) z := by
    have h1 : (fun w : ℂ ↦ Complex.I * ↑(sign * h ‖w‖ / r₀)) =
        fun w : ℂ ↦ Complex.I * (C (‖w‖ ^ 2) : ℂ) := by
      ext w
      rw [← congrFun hCeq w]
    rw [h1]
    exact hf_diff.const_mul Complex.I
  have hid_diff : DifferentiableAt ℂ (fun w : ℂ ↦ w) z := differentiableAt_id
  have hfn : (fun w ↦ deriv (annularTwistTrivialization r₀ h sign w) 0) =
      fun w ↦ (Complex.I * ↑(sign * h ‖w‖ / r₀)) * w := by
    ext w
    exact deriv_annularTwistTrivialization_zero r₀ h sign w
  rw [hfn, TauCeti.conjWirtingerDeriv_fun_mul hsmul_diff (hid_diff.restrictScalars ℝ),
    hid_diff.conjWirtingerDeriv_eq_zero]
  simp only [add_apply, smul_apply, zero_apply, mul_zero, zero_add, smul_eq_mul]
  change z * (TauCeti.conjWirtingerDeriv
    (fun w : ℂ ↦ Complex.I * ↑(sign * h ‖w‖ / r₀)) z) 1 =
    annularTwistBeltrami r₀ (deriv h) sign z
  rw [hsmul, annularTwistBeltrami_def]
  have hnormC : (↑‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_pos.ne'
  have hr₀C : (↑r₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₀
  push_cast
  field_simp [hnormC, hr₀C]

/-- Arc-length circle integral
`∫_{0}^{2π r₀} φ(r₀ e^{i t / r₀}) (i e^{i t / r₀})² dt` of a holomorphic quadratic differential
`φ(z) dz²` along the waist circle `|z| = r₀`. -/
@[expose] def quadraticDiffCircleIntegral (r₀ : ℝ) (φ : ℂ → ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..(2 * Real.pi * r₀),
    φ (↑r₀ * Complex.exp (Complex.I * ↑(t / r₀))) *
      (Complex.I * Complex.exp (Complex.I * ↑(t / r₀))) ^ 2

/-- Definitional unfolding of `quadraticDiffCircleIntegral`. -/
theorem quadraticDiffCircleIntegral_def (r₀ : ℝ) (φ : ℂ → ℂ) :
    quadraticDiffCircleIntegral r₀ φ =
      ∫ t in (0 : ℝ)..(2 * Real.pi * r₀),
        φ (↑r₀ * Complex.exp (Complex.I * ↑(t / r₀))) *
          (Complex.I * Complex.exp (Complex.I * ↑(t / r₀))) ^ 2 :=
  rfl

/-- Change of variables `t = r₀ θ` expressing `quadraticDiffCircleIntegral r₀ φ` in angular
coordinates on `[0, 2π]`. -/
theorem quadraticDiffCircleIntegral_eq_neg_mul_polar {r₀ : ℝ} (hr₀ : r₀ ≠ 0) (φ : ℂ → ℂ) :
    quadraticDiffCircleIntegral r₀ φ =
      -↑r₀ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (2 * Complex.I * ↑θ) * φ (↑r₀ * Complex.exp (Complex.I * ↑θ)) := by
  let F : ℝ → ℂ := fun θ ↦
    φ (↑r₀ * Complex.exp (Complex.I * ↑θ)) * (Complex.I * Complex.exp (Complex.I * ↑θ)) ^ 2
  have hsub : quadraticDiffCircleIntegral r₀ φ =
      r₀ • ∫ θ in (0 : ℝ)..(2 * Real.pi), F θ := by
    rw [quadraticDiffCircleIntegral_def]
    have hcomp := intervalIntegral.integral_comp_div (a := 0) (b := 2 * Real.pi * r₀) F hr₀
    rw [zero_div, mul_div_cancel_right₀ _ hr₀] at hcomp
    exact hcomp
  have hFeq : ∀ θ : ℝ,
      F θ = -(Complex.exp (2 * Complex.I * ↑θ) * φ (↑r₀ * Complex.exp (Complex.I * ↑θ))) := by
    intro θ
    dsimp [F]
    rw [mul_pow, Complex.I_sq, ← Complex.exp_nat_mul]
    have hexp : (↑(2 : ℕ) : ℂ) * (Complex.I * ↑θ) = 2 * Complex.I * ↑θ := by
      push_cast
      ring
    rw [hexp]
    ring
  simp_rw [hFeq, intervalIntegral.integral_neg, Complex.real_smul] at hsub
  rw [hsub]
  ring

private lemma circleIntegral_mul_id_eq_polar {r : ℝ} (φ : ℂ → ℂ) :
    (∮ z in C(0, r), z * φ z) =
      Complex.I * ↑r ^ 2 * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (2 * Complex.I * ↑θ) * φ (↑r * Complex.exp (Complex.I * ↑θ)) := by
  rw [circleIntegral]
  have hcongr : ∀ θ : ℝ,
      deriv (circleMap 0 r) θ • (circleMap 0 r θ * φ (circleMap 0 r θ)) =
        (Complex.I * ↑r ^ 2) *
          (Complex.exp (2 * Complex.I * ↑θ) * φ (↑r * Complex.exp (Complex.I * ↑θ))) := by
    intro θ
    rw [deriv_circleMap, smul_eq_mul]
    simp only [circleMap, zero_add]
    have hexp : Complex.exp (↑θ * Complex.I) * Complex.exp (↑θ * Complex.I) =
        Complex.exp (2 * Complex.I * ↑θ) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    calc
      (↑r * Complex.exp (↑θ * Complex.I) * Complex.I) *
          (↑r * Complex.exp (↑θ * Complex.I) * φ (↑r * Complex.exp (↑θ * Complex.I))) =
          (Complex.I * ↑r ^ 2) *
            ((Complex.exp (↑θ * Complex.I) * Complex.exp (↑θ * Complex.I)) *
              φ (↑r * Complex.exp (Complex.I * ↑θ))) := by
          rw [mul_comm (Complex.I) (↑θ : ℂ)]
          ring
      _ = (Complex.I * ↑r ^ 2) *
            (Complex.exp (2 * Complex.I * ↑θ) * φ (↑r * Complex.exp (Complex.I * ↑θ))) := by
          rw [hexp]
  simp_rw [hcongr, intervalIntegral.integral_const_mul]

private lemma polar_quadDiff_radius_invariant {r₁ r₀ r₂ r : ℝ} (hr₁ : 0 < r₁)
    (hr₁₀ : r₁ < r₀) (hr₀₂ : r₀ < r₂) (hr : r ∈ Ioo r₁ r₂)
    {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ {z | r₁ < ‖z‖ ∧ ‖z‖ < r₂}) :
    ↑r ^ 2 * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (2 * Complex.I * ↑θ) * φ (↑r * Complex.exp (Complex.I * ↑θ)) =
    ↑r₀ ^ 2 * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (2 * Complex.I * ↑θ) * φ (↑r₀ * Complex.exp (Complex.I * ↑θ)) := by
  let U : Set ℂ := {z | r₁ < ‖z‖ ∧ ‖z‖ < r₂}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hψ : DifferentiableOn ℂ (fun z : ℂ ↦ z * φ z) U :=
    differentiableOn_id.mul hφ
  let a : ℝ := min r r₀
  let b : ℝ := max r r₀
  have ha_pos : 0 < a := lt_min (hr₁.trans hr.1) (hr₁.trans hr₁₀)
  have hab : a ≤ b := min_le_max
  have hclosed_sub : closedBall (0 : ℂ) b \ ball 0 a ⊆ U := by
    intro z hz
    simp only [Set.mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, not_lt] at hz
    refine ⟨?_, ?_⟩
    · exact lt_of_lt_of_le (lt_min hr.1 hr₁₀) hz.2
    · exact lt_of_le_of_lt hz.1 (max_lt hr.2 hr₀₂)
  have hcauchy : (∮ z in C(0, b), z * φ z) = ∮ z in C(0, a), z * φ z :=
    Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable ha_pos hab countable_empty
      (hψ.continuousOn.mono hclosed_sub) fun z hz ↦
      hψ.differentiableAt (hU_open.mem_nhds (hclosed_sub (Set.sdiff_subset_sdiff
        ball_subset_closedBall ball_subset_closedBall hz.1)))
  have hrr₀ : (∮ z in C(0, r), z * φ z) = ∮ z in C(0, r₀), z * φ z := by
    rcases le_total r r₀ with hle | hle
    · have ha' : a = r := min_eq_left hle
      have hb' : b = r₀ := max_eq_right hle
      rw [ha', hb'] at hcauchy
      exact hcauchy.symm
    · have ha' : a = r₀ := min_eq_right hle
      have hb' : b = r := max_eq_left hle
      rw [ha', hb'] at hcauchy
      exact hcauchy
  rw [circleIntegral_mul_id_eq_polar, circleIntegral_mul_id_eq_polar] at hrr₀
  exact mul_left_cancel₀ Complex.I_ne_zero (by linear_combination hrr₀)

private lemma intervalIntegral_deriv_cutoff_eq_one {r₁ r₂ : ℝ} (hr₁₂ : r₁ < r₂)
    {h : ℝ → ℝ} (hh : ContDiffOn ℝ 1 h (Icc r₁ r₂)) (hh₁ : h r₁ = 0) (hh₂ : h r₂ = 1) :
    ∫ r in r₁..r₂, deriv h r = 1 := by
  have hdiff_on : DifferentiableOn ℝ h (Icc r₁ r₂) := hh.differentiableOn one_ne_zero
  have hderiv_at : ∀ r ∈ Ioo r₁ r₂, HasDerivAt h (deriv h r) r := by
    intro r hr
    exact ((hdiff_on r (Ioo_subset_Icc_self hr)).differentiableAt
      (Icc_mem_nhds hr.1 hr.2)).hasDerivAt
  have hcont_within :
      ContinuousOn (fun r ↦ ftaylorSeriesWithin ℝ h (Icc r₁ r₂) r 1 (fun _ ↦ 1))
        (Icc r₁ r₂) := by
    have h1 : ContinuousOn (fun r ↦ ftaylorSeriesWithin ℝ h (Icc r₁ r₂) r 1) (Icc r₁ r₂) :=
      (hh.ftaylorSeriesWithin (uniqueDiffOn_Icc hr₁₂)).cont 1 le_rfl
    exact (continuous_eval_const (fun _ : Fin 1 ↦ (1 : ℝ))).comp_continuousOn h1
  have hderiv_eq : EqOn (fun r ↦ ftaylorSeriesWithin ℝ h (Icc r₁ r₂) r 1 (fun _ ↦ 1))
      (deriv h) (Ioo r₁ r₂) := by
    intro r hr
    change ftaylorSeriesWithin ℝ h (Icc r₁ r₂) r 1 (fun _ ↦ 1) = deriv h r
    have h1 : ftaylorSeriesWithin ℝ h (Icc r₁ r₂) r 1 =
        iteratedFDerivWithin ℝ 1 h (Icc r₁ r₂) r := rfl
    have h2 : iteratedFDerivWithin ℝ 1 h (Icc r₁ r₂) r = iteratedFDeriv ℝ 1 h r := by
      have hinter : Icc r₁ r₂ ∩ Ioo r₁ r₂ = Ioo r₁ r₂ := inter_eq_right.mpr Ioo_subset_Icc_self
      rw [← iteratedFDerivWithin_inter_open isOpen_Ioo hr, hinter,
        iteratedFDerivWithin_of_isOpen 1 isOpen_Ioo hr]
    rw [h1, h2, iteratedFDeriv_one_apply]
    rfl
  have hint_within : IntervalIntegrable
      (fun r ↦ ftaylorSeriesWithin ℝ h (Icc r₁ r₂) r 1 (fun _ ↦ 1)) volume r₁ r₂ :=
    hcont_within.intervalIntegrable_of_Icc hr₁₂.le
  have hint : IntervalIntegrable (deriv h) volume r₁ r₂ := by
    refine hint_within.congr_ae ?_
    rw [uIoc_of_le hr₁₂.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact (ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦ hderiv_eq hr
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr₁₂.le hh.continuousOn hderiv_at hint,
    hh₂, hh₁, sub_zero]

/-- **Annular Fenchel--Nielsen Twist Beltrami Pairing Formula**: for `0 < r₁ < r₀ < r₂`, any
holomorphic function `φ` on the open annulus `{z | r₁ < ‖z‖ ∧ ‖z‖ < r₂}`, and any `C¹` radial
cutoff `h` on `[r₁, r₂]` with `h(r₁) = 0` and `h(r₂) = 1`, pairing the annular twist Beltrami
differential against the quadratic differential `φ(z) dz²` yields
`-sign * (i / 2) * ∮_{|z|=r₀} φ(z) dz`. -/
theorem annularTwistBeltrami_pairing_eq {r₁ r₀ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₀ : r₁ < r₀)
    (hr₀₂ : r₀ < r₂) {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ {z | r₁ < ‖z‖ ∧ ‖z‖ < r₂})
    {h : ℝ → ℝ} (hh : ContDiffOn ℝ 1 h (Icc r₁ r₂)) (hh₁ : h r₁ = 0) (hh₂ : h r₂ = 1)
    (sign : ℝ) :
    ∫ r in r₁..r₂, ∫ θ in (0 : ℝ)..(2 * Real.pi),
      annularTwistBeltrami r₀ (deriv h) sign (↑r * Complex.exp (Complex.I * ↑θ)) *
        φ (↑r * Complex.exp (Complex.I * ↑θ)) * ↑r =
      -↑sign * (Complex.I / 2) * quadraticDiffCircleIntegral r₀ φ := by
  have hr₀ : r₀ ≠ 0 := (hr₁.trans hr₁₀).ne'
  have hr₁₂ : r₁ < r₂ := hr₁₀.trans hr₀₂
  let I₀ : ℂ := ∫ θ in (0 : ℝ)..(2 * Real.pi),
    Complex.exp (2 * Complex.I * ↑θ) * φ (↑r₀ * Complex.exp (Complex.I * ↑θ))
  have hinner : EqOn
      (fun r : ℝ ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi),
        annularTwistBeltrami r₀ (deriv h) sign (↑r * Complex.exp (Complex.I * ↑θ)) *
          φ (↑r * Complex.exp (Complex.I * ↑θ)) * ↑r)
      (fun r : ℝ ↦
        (↑(deriv h r) : ℂ) * (Complex.I * (↑sign / 2) * ↑r₀ * I₀))
      (Ioo r₁ r₂) := by
    intro r hr
    have hr_pos : 0 < r := hr₁.trans hr.1
    have hcongr : ∀ θ : ℝ,
        annularTwistBeltrami r₀ (deriv h) sign (↑r * Complex.exp (Complex.I * ↑θ)) *
          φ (↑r * Complex.exp (Complex.I * ↑θ)) * ↑r =
        (Complex.I * (↑sign / 2) / ↑r₀ * ↑(deriv h r)) *
          (↑r ^ 2 * (Complex.exp (2 * Complex.I * ↑θ) *
            φ (↑r * Complex.exp (Complex.I * ↑θ)))) := by
      intro θ
      rw [annularTwistBeltrami_polar hr_pos hr₀]
      ring
    simp_rw [hcongr, intervalIntegral.integral_const_mul]
    rw [polar_quadDiff_radius_invariant hr₁ hr₁₀ hr₀₂ hr hφ]
    have hr₀C : (↑r₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₀
    dsimp only [I₀]
    field_simp [hr₀C]
  rw [intervalIntegral.integral_congr_Ioo_of_le hr₁₂.le hinner,
    intervalIntegral.integral_mul_const]
  have hcut : (∫ r in r₁..r₂, (↑(deriv h r) : ℂ)) = 1 := by
    have hre : (∫ r in r₁..r₂, ((deriv h r : ℝ) : ℂ)) =
        ((∫ r in r₁..r₂, deriv h r : ℝ) : ℂ) :=
      intervalIntegral.integral_ofReal
    rw [hre, intervalIntegral_deriv_cutoff_eq_one hr₁₂ hh hh₁ hh₂, Complex.ofReal_one]
  rw [hcut, one_mul, quadraticDiffCircleIntegral_eq_neg_mul_polar hr₀ φ]
  dsimp only [I₀]
  ring

/-- Specialization of `annularTwistBeltrami_pairing_eq` to `sign = -1`. -/
theorem annularTwistBeltrami_pairing_eq_neg_one {r₁ r₀ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₀ : r₁ < r₀)
    (hr₀₂ : r₀ < r₂) {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ {z | r₁ < ‖z‖ ∧ ‖z‖ < r₂})
    {h : ℝ → ℝ} (hh : ContDiffOn ℝ 1 h (Icc r₁ r₂)) (hh₁ : h r₁ = 0) (hh₂ : h r₂ = 1) :
    ∫ r in r₁..r₂, ∫ θ in (0 : ℝ)..(2 * Real.pi),
      annularTwistBeltrami r₀ (deriv h) (-1) (↑r * Complex.exp (Complex.I * ↑θ)) *
        φ (↑r * Complex.exp (Complex.I * ↑θ)) * ↑r =
      (Complex.I / 2) * quadraticDiffCircleIntegral r₀ φ := by
  rw [annularTwistBeltrami_pairing_eq hr₁ hr₁₀ hr₀₂ hφ hh hh₁ hh₂ (-1)]
  simp

/-- Specialization of `annularTwistBeltrami_pairing_eq` to `sign = 1`. -/
theorem annularTwistBeltrami_pairing_eq_one {r₁ r₀ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₀ : r₁ < r₀)
    (hr₀₂ : r₀ < r₂) {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ {z | r₁ < ‖z‖ ∧ ‖z‖ < r₂})
    {h : ℝ → ℝ} (hh : ContDiffOn ℝ 1 h (Icc r₁ r₂)) (hh₁ : h r₁ = 0) (hh₂ : h r₂ = 1) :
    ∫ r in r₁..r₂, ∫ θ in (0 : ℝ)..(2 * Real.pi),
      annularTwistBeltrami r₀ (deriv h) 1 (↑r * Complex.exp (Complex.I * ↑θ)) *
        φ (↑r * Complex.exp (Complex.I * ↑θ)) * ↑r =
      -(Complex.I / 2) * quadraticDiffCircleIntegral r₀ φ := by
  rw [annularTwistBeltrami_pairing_eq hr₁ hr₁₀ hr₀₂ hφ hh hh₁ hh₂ 1]
  simp

/-- Cutoff independence of the annular twist Beltrami pairing for any two `C¹` radial cutoffs
`h₁, h₂` on `[r₁, r₂]` interpolating from `0` at `r₁` to `1` at `r₂`. -/
theorem annularTwistBeltrami_pairing_eq_of_cutoff {r₁ r₀ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₀ : r₁ < r₀)
    (hr₀₂ : r₀ < r₂) {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ {z | r₁ < ‖z‖ ∧ ‖z‖ < r₂})
    {h₁ h₂ : ℝ → ℝ} (hh₁ : ContDiffOn ℝ 1 h₁ (Icc r₁ r₂))
    (hh₂ : ContDiffOn ℝ 1 h₂ (Icc r₁ r₂)) (h₁_left : h₁ r₁ = 0) (h₁_right : h₁ r₂ = 1)
    (h₂_left : h₂ r₁ = 0) (h₂_right : h₂ r₂ = 1) (sign : ℝ) :
    ∫ r in r₁..r₂, ∫ θ in (0 : ℝ)..(2 * Real.pi),
      annularTwistBeltrami r₀ (deriv h₁) sign (↑r * Complex.exp (Complex.I * ↑θ)) *
        φ (↑r * Complex.exp (Complex.I * ↑θ)) * ↑r =
    ∫ r in r₁..r₂, ∫ θ in (0 : ℝ)..(2 * Real.pi),
      annularTwistBeltrami r₀ (deriv h₂) sign (↑r * Complex.exp (Complex.I * ↑θ)) *
        φ (↑r * Complex.exp (Complex.I * ↑θ)) * ↑r := by
  rw [annularTwistBeltrami_pairing_eq hr₁ hr₁₀ hr₀₂ hφ hh₁ h₁_left h₁_right sign,
    annularTwistBeltrami_pairing_eq hr₁ hr₁₀ hr₀₂ hφ hh₂ h₂_left h₂_right sign]

/-! ### 2. Hyperbolic Cylinder Metric Density and Radial Liouville Equation -/

/-- Conformal metric density `ρ(r) = r₀² / (r² cos²(√2 r₀ log(r / r₀)))` of a hyperbolic
cylinder with core geodesic waist at `|z| = r₀`. -/
@[expose] def hyperbolicCylinderDensity (r₀ r : ℝ) : ℝ :=
  r₀ ^ 2 / (r ^ 2 * Real.cos (Real.sqrt 2 * r₀ * Real.log (r / r₀)) ^ 2)

/-- Definitional unfolding of `hyperbolicCylinderDensity`. -/
theorem hyperbolicCylinderDensity_def (r₀ r : ℝ) :
    hyperbolicCylinderDensity r₀ r =
      r₀ ^ 2 / (r ^ 2 * Real.cos (Real.sqrt 2 * r₀ * Real.log (r / r₀)) ^ 2) :=
  rfl

/-- At the waist circle `r = r₀` (`r₀ ≠ 0`), the hyperbolic cylinder density equals `1`. -/
@[simp, grind =]
theorem hyperbolicCylinderDensity_at_waist {r₀ : ℝ} (hr₀ : r₀ ≠ 0) :
    hyperbolicCylinderDensity r₀ r₀ = 1 := by
  simp [hyperbolicCylinderDensity, div_self hr₀, div_self (pow_ne_zero 2 hr₀)]

/-- Radial Liouville / constant curvature `-1` ODE
`r ∂_r (r ∂_r log ρ(r)) = 4 r² ρ(r)` satisfied by `hyperbolicCylinderDensity r₀` wherever
`0 < r` and `cos(√2 r₀ log(r / r₀)) ≠ 0`. -/
theorem hyperbolicCylinderDensity_liouville_ode {r₀ r : ℝ} (hr : 0 < r)
    (hcos : Real.cos (Real.sqrt 2 * r₀ * Real.log (r / r₀)) ≠ 0) :
    r * deriv (fun x ↦ x * deriv (fun y ↦ Real.log (hyperbolicCylinderDensity r₀ y)) x) r =
      4 * r ^ 2 * hyperbolicCylinderDensity r₀ r := by
  by_cases hr₀ : r₀ = 0
  · subst hr₀
    simp [hyperbolicCylinderDensity]
  · let u : ℝ → ℝ := fun y ↦ Real.sqrt 2 * r₀ * Real.log (y / r₀)
    have hu_deriv : ∀ {x : ℝ}, 0 < x → HasDerivAt u (Real.sqrt 2 * r₀ / x) x := by
      intro x hx
      have hdiv : HasDerivAt (fun y : ℝ ↦ y / r₀) (1 / r₀) x := by
        simpa [div_eq_mul_inv] using (hasDerivAt_id x).mul_const r₀⁻¹
      have hdiv_ne : x / r₀ ≠ 0 := div_ne_zero hx.ne' hr₀
      have hlog : HasDerivAt (fun y : ℝ ↦ Real.log (y / r₀)) ((x / r₀)⁻¹ * (1 / r₀)) x := by
        simpa [Function.comp_def] using (Real.hasDerivAt_log hdiv_ne).comp x hdiv
      refine (hlog.const_mul (Real.sqrt 2 * r₀)).congr_deriv ?_
      field_simp [hx.ne', hr₀]
    have hinner_deriv : ∀ {x : ℝ}, 0 < x → Real.cos (u x) ≠ 0 →
        deriv (fun y ↦ Real.log (hyperbolicCylinderDensity r₀ y)) x =
          (-2 + 2 * Real.sqrt 2 * r₀ * Real.tan (u x)) / x := by
      intro x hx hcosx
      let g : ℝ → ℝ := fun y ↦ r₀ ^ 2 / (y ^ 2 * Real.cos (u y) ^ 2)
      have hcos_deriv : HasDerivAt (fun y ↦ Real.cos (u y))
          (-Real.sin (u x) * (Real.sqrt 2 * r₀ / x)) x :=
        (Real.hasDerivAt_cos (u x)).comp x (hu_deriv hx)
      have hcos_sq : HasDerivAt (fun y ↦ Real.cos (u y) ^ 2)
          (2 * Real.cos (u x) ^ 1 * (-Real.sin (u x) * (Real.sqrt 2 * r₀ / x))) x :=
        hcos_deriv.pow 2
      have hy_sq : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x ^ 1) x :=
        ((hasDerivAt_id x).pow 2).congr_deriv (by simp)
      have hden : HasDerivAt (fun y ↦ y ^ 2 * Real.cos (u y) ^ 2)
          ((2 * x ^ 1) * Real.cos (u x) ^ 2 +
            x ^ 2 * (2 * Real.cos (u x) ^ 1 * (-Real.sin (u x) * (Real.sqrt 2 * r₀ / x)))) x :=
        hy_sq.mul hcos_sq
      have hden_ne : x ^ 2 * Real.cos (u x) ^ 2 ≠ 0 :=
        mul_ne_zero (pow_ne_zero 2 hx.ne') (pow_ne_zero 2 hcosx)
      have hg : HasDerivAt g
          ((-r₀ ^ 2 * ((2 * x ^ 1) * Real.cos (u x) ^ 2 +
            x ^ 2 * (2 * Real.cos (u x) ^ 1 * (-Real.sin (u x) * (Real.sqrt 2 * r₀ / x))))) /
            (x ^ 2 * Real.cos (u x) ^ 2) ^ 2) x :=
        (hden.inv hden_ne).const_mul (r₀ ^ 2) |>.congr_deriv (by ring)
      have hgx_ne : g x ≠ 0 := div_ne_zero (pow_ne_zero 2 hr₀) hden_ne
      have hlogg : HasDerivAt (fun y ↦ Real.log (g y))
          ((g x)⁻¹ * ((-r₀ ^ 2 * ((2 * x ^ 1) * Real.cos (u x) ^ 2 +
            x ^ 2 * (2 * Real.cos (u x) ^ 1 * (-Real.sin (u x) * (Real.sqrt 2 * r₀ / x))))) /
            (x ^ 2 * Real.cos (u x) ^ 2) ^ 2)) x :=
        (Real.hasDerivAt_log hgx_ne).comp x hg
      have hgeq : (fun y ↦ Real.log (hyperbolicCylinderDensity r₀ y)) = fun y ↦ Real.log (g y) :=
        rfl
      rw [hgeq, hlogg.deriv]
      dsimp only [g]
      rw [Real.tan_eq_sin_div_cos]
      field_simp [hx.ne', hr₀, hcosx]
      ring
    have hopen : IsOpen {x : ℝ | 0 < x ∧ Real.cos (u x) ≠ 0} := by
      have hcont : ContinuousOn (fun x : ℝ ↦ Real.cos (u x)) (Ioi 0) := by
        refine Real.continuous_cos.comp_continuousOn ?_
        refine continuousOn_const.mul ?_
        refine Real.continuousOn_log.comp (continuousOn_id.div_const r₀) ?_
        intro x hx
        exact div_ne_zero (ne_of_gt hx) hr₀
      exact hcont.isOpen_inter_preimage (isOpen_Ioi : IsOpen (Ioi (0 : ℝ)))
        (isOpen_compl_singleton : IsOpen ({(0 : ℝ)}ᶜ))
    have hnhds : {x : ℝ | 0 < x ∧ Real.cos (u x) ≠ 0} ∈ 𝓝 r :=
      hopen.mem_nhds ⟨hr, hcos⟩
    have hev : (fun x ↦ x * deriv (fun y ↦ Real.log (hyperbolicCylinderDensity r₀ y)) x) =ᶠ[𝓝 r]
        fun x ↦ -2 + 2 * Real.sqrt 2 * r₀ * Real.tan (u x) := by
      filter_upwards [hnhds] with x hx
      rw [hinner_deriv hx.1 hx.2, mul_div_cancel₀ _ hx.1.ne']
    have htan : HasDerivAt (fun x ↦ -2 + 2 * Real.sqrt 2 * r₀ * Real.tan (u x))
        (2 * Real.sqrt 2 * r₀ * ((1 / Real.cos (u r) ^ 2) * (Real.sqrt 2 * r₀ / r))) r := by
      have htan_eq : (fun x : ℝ ↦ Real.tan (u x)) =
          fun x : ℝ ↦ Real.sin (u x) / Real.cos (u x) := by
        ext x
        exact Real.tan_eq_sin_div_cos (u x)
      have hsin : HasDerivAt (fun x ↦ Real.sin (u x))
          (Real.cos (u r) * (Real.sqrt 2 * r₀ / r)) r :=
        (Real.hasDerivAt_sin (u r)).comp r (hu_deriv hr)
      have hcos' : HasDerivAt (fun x ↦ Real.cos (u x))
          (-Real.sin (u r) * (Real.sqrt 2 * r₀ / r)) r :=
        (Real.hasDerivAt_cos (u r)).comp r (hu_deriv hr)
      have hdiv : HasDerivAt (fun x ↦ Real.tan (u x))
          ((Real.cos (u r) * (Real.sqrt 2 * r₀ / r) * Real.cos (u r) -
            Real.sin (u r) * (-Real.sin (u r) * (Real.sqrt 2 * r₀ / r))) /
            Real.cos (u r) ^ 2) r := by
        rw [htan_eq]
        exact hsin.div hcos' hcos
      have h1 : HasDerivAt (fun x ↦ Real.tan (u x))
          ((1 / Real.cos (u r) ^ 2) * (Real.sqrt 2 * r₀ / r)) r := by
        refine hdiv.congr_deriv ?_
        have hsc : Real.sin (u r) ^ 2 + Real.cos (u r) ^ 2 = 1 := Real.sin_sq_add_cos_sq (u r)
        calc
          (Real.cos (u r) * (Real.sqrt 2 * r₀ / r) * Real.cos (u r) -
              Real.sin (u r) * (-Real.sin (u r) * (Real.sqrt 2 * r₀ / r))) /
              Real.cos (u r) ^ 2 =
              ((Real.sin (u r) ^ 2 + Real.cos (u r) ^ 2) / Real.cos (u r) ^ 2) *
                (Real.sqrt 2 * r₀ / r) := by ring
          _ = (1 / Real.cos (u r) ^ 2) * (Real.sqrt 2 * r₀ / r) := by rw [hsc]
      simpa using (h1.const_mul (2 * Real.sqrt 2 * r₀)).const_add (-2)
    rw [hev.deriv_eq, htan.deriv, hyperbolicCylinderDensity_def]
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    dsimp only [u]
    calc
      r * (2 * Real.sqrt 2 * r₀ * (1 / Real.cos (Real.sqrt 2 * r₀ * Real.log (r / r₀)) ^ 2 *
          (Real.sqrt 2 * r₀ / r))) =
          2 * (Real.sqrt 2 ^ 2) * r₀ ^ 2 /
            Real.cos (Real.sqrt 2 * r₀ * Real.log (r / r₀)) ^ 2 := by
          field_simp [hr.ne', hcos]
      _ = 4 * r ^ 2 * (r₀ ^ 2 / (r ^ 2 * Real.cos (Real.sqrt 2 * r₀ * Real.log (r / r₀)) ^ 2)) := by
          rw [hsq2]
          field_simp [hr.ne', hcos]
          norm_num

/-- Neighborhood version of `hyperbolicCylinderDensity_liouville_ode` near the waist `r = r₀`
for `0 < r₀`. -/
theorem eventually_hyperbolicCylinderDensity_liouville_ode {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∀ᶠ r in 𝓝 r₀,
      r * deriv (fun x ↦ x * deriv (fun y ↦ Real.log (hyperbolicCylinderDensity r₀ y)) x) r =
        4 * r ^ 2 * hyperbolicCylinderDensity r₀ r := by
  have hcont : ContinuousAt
      (fun r : ℝ ↦ Real.cos (Real.sqrt 2 * r₀ * Real.log (r / r₀))) r₀ := by
    have hdiv : ContinuousAt (fun r : ℝ ↦ r / r₀) r₀ := continuousAt_id.div_const r₀
    have hlog : ContinuousAt (fun r : ℝ ↦ Real.log (r / r₀)) r₀ :=
      ContinuousAt.comp (f := fun r : ℝ ↦ r / r₀)
        (Real.continuousAt_log (div_ne_zero hr₀.ne' hr₀.ne')) hdiv
    exact Real.continuous_cos.continuousAt.comp (continuousAt_const.mul hlog)
  have hcos₀ : Real.cos (Real.sqrt 2 * r₀ * Real.log (r₀ / r₀)) ≠ 0 := by
    simp [div_self hr₀.ne']
  filter_upwards [Ioi_mem_nhds hr₀, hcont.eventually_ne hcos₀] with r hr hcos
  exact hyperbolicCylinderDensity_liouville_ode hr hcos

/-! ### 3. Weil--Petersson Hermitian Form and Wolpert's Theorem (`ω^{WP} = ω^{FN}`) -/

/-- Weil--Petersson Hermitian inner product
`⟨u, v⟩_{WP} = ∑_{κ, μ} G_{κ μ} u^κ \overline{v^μ}` on `Fin N → ℂ`. -/
@[expose] def wpHermitianPairing {N : ℕ} (G : Matrix (Fin N) (Fin N) ℂ) (u v : Fin N → ℂ) : ℂ :=
  ∑ κ, ∑ μ, G κ μ * u κ * star (v μ)

/-- Definitional unfolding of `wpHermitianPairing`. -/
theorem wpHermitianPairing_def {N : ℕ} (G : Matrix (Fin N) (Fin N) ℂ) (u v : Fin N → ℂ) :
    wpHermitianPairing G u v = ∑ κ, ∑ μ, G κ μ * u κ * star (v μ) :=
  rfl

/-- Real Weil--Petersson symplectic 2-form
`ω^{WP}(u, v) = Re(i ∑_{κ, μ} G_{κ μ} (u^κ \overline{v^μ} - v^κ \overline{u^μ}))` on
`Fin N → ℂ`. -/
@[expose] def wpSymplecticForm {N : ℕ} (G : Matrix (Fin N) (Fin N) ℂ) (u v : Fin N → ℂ) : ℝ :=
  (Complex.I * ∑ κ, ∑ μ, G κ μ * (u κ * star (v μ) - v κ * star (u μ))).re

/-- Definitional unfolding of `wpSymplecticForm`. -/
theorem wpSymplecticForm_def {N : ℕ} (G : Matrix (Fin N) (Fin N) ℂ) (u v : Fin N → ℂ) :
    wpSymplecticForm G u v =
      (Complex.I * ∑ κ, ∑ μ, G κ μ * (u κ * star (v μ) - v κ * star (u μ))).re :=
  rfl

/-- Fenchel--Nielsen canonical Darboux 2-form
`ω^{FN}(u, v) = ∑_j (dℓ_j ∧ dτ_j)(u, v) = -∑_j (dτ_j(u) dℓ_j(v) - dτ_j(v) dℓ_j(u))`. -/
@[expose] def fenchelNielsenSymplecticForm {N : ℕ}
    (dℓ dτ : Fin N → (Fin N → ℂ) →ₗ[ℝ] ℝ) (u v : Fin N → ℂ) : ℝ :=
  -∑ j, (dτ j u * dℓ j v - dτ j v * dℓ j u)

/-- Definitional unfolding of `fenchelNielsenSymplecticForm`. -/
theorem fenchelNielsenSymplecticForm_def {N : ℕ}
    (dℓ dτ : Fin N → (Fin N → ℂ) →ₗ[ℝ] ℝ) (u v : Fin N → ℂ) :
    fenchelNielsenSymplecticForm dℓ dτ u v = -∑ j, (dτ j u * dℓ j v - dτ j v * dℓ j u) :=
  rfl

/-- Conjugate symmetry of `wpHermitianPairing` for a Hermitian matrix `G`. -/
theorem wpHermitianPairing_conj_symm {N : ℕ} {G : Matrix (Fin N) (Fin N) ℂ}
    (hG : G.IsHermitian) (u v : Fin N → ℂ) :
    star (wpHermitianPairing G v u) = wpHermitianPairing G u v := by
  simp only [wpHermitianPairing, star_sum, star_mul, star_star]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun κ _ ↦ Finset.sum_congr rfl fun μ _ ↦ ?_
  have hentry : star (G μ κ) = G κ μ := hG.apply κ μ
  rw [hentry]
  ring

/-- For a Hermitian matrix `G`, `wpSymplecticForm G u v = -2 * (wpHermitianPairing G u v).im`. -/
theorem wpSymplecticForm_eq_neg_two_mul_im {N : ℕ} {G : Matrix (Fin N) (Fin N) ℂ}
    (hG : G.IsHermitian) (u v : Fin N → ℂ) :
    wpSymplecticForm G u v = -2 * (wpHermitianPairing G u v).im := by
  have hdiff : ∑ κ, ∑ μ, G κ μ * (u κ * star (v μ) - v κ * star (u μ)) =
      wpHermitianPairing G u v - wpHermitianPairing G v u := by
    simp only [wpHermitianPairing, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun κ _ ↦ Finset.sum_congr rfl fun μ _ ↦ ?_
    ring
  rw [wpSymplecticForm_def, hdiff, ← wpHermitianPairing_conj_symm hG u v,
    ← neg_sub (wpHermitianPairing G v u), Complex.star_def, Complex.sub_conj]
  simp

/-- Skew-symmetry of `wpSymplecticForm`. -/
theorem wpSymplecticForm_skew {N : ℕ} (G : Matrix (Fin N) (Fin N) ℂ) (u v : Fin N → ℂ) :
    wpSymplecticForm G u v = -wpSymplecticForm G v u := by
  simp only [wpSymplecticForm_def, ← Complex.neg_re, ← mul_neg, ← Finset.sum_neg_distrib]
  congr 2
  refine Finset.sum_congr rfl fun κ _ ↦ Finset.sum_congr rfl fun μ _ ↦ ?_
  ring

@[simp]
theorem wpSymplecticForm_self {N : ℕ} (G : Matrix (Fin N) (Fin N) ℂ) (u : Fin N → ℂ) :
    wpSymplecticForm G u u = 0 := by
  simp [wpSymplecticForm_def]

private lemma wpHermitianPairing_add_left {N : ℕ} (G : Matrix (Fin N) (Fin N) ℂ)
    (u₁ u₂ v : Fin N → ℂ) :
    wpHermitianPairing G (u₁ + u₂) v =
      wpHermitianPairing G u₁ v + wpHermitianPairing G u₂ v := by
  simp only [wpHermitianPairing, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun κ _ ↦ Finset.sum_congr rfl fun μ _ ↦ ?_
  ring

private lemma wpHermitianPairing_add_right {N : ℕ} (G : Matrix (Fin N) (Fin N) ℂ)
    (u v₁ v₂ : Fin N → ℂ) :
    wpHermitianPairing G u (v₁ + v₂) =
      wpHermitianPairing G u v₁ + wpHermitianPairing G u v₂ := by
  simp only [wpHermitianPairing, Pi.add_apply, star_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun κ _ ↦ Finset.sum_congr rfl fun μ _ ↦ ?_
  ring

private lemma wpHermitianPairing_smul_left {N : ℕ} (G : Matrix (Fin N) (Fin N) ℂ)
    (c : ℂ) (u v : Fin N → ℂ) :
    wpHermitianPairing G (c • u) v = c * wpHermitianPairing G u v := by
  simp only [wpHermitianPairing, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun κ _ ↦ Finset.sum_congr rfl fun μ _ ↦ ?_
  ring

private lemma wpHermitianPairing_smul_right {N : ℕ} (G : Matrix (Fin N) (Fin N) ℂ)
    (u : Fin N → ℂ) (c : ℂ) (v : Fin N → ℂ) :
    wpHermitianPairing G u (c • v) = star c * wpHermitianPairing G u v := by
  simp only [wpHermitianPairing, Pi.smul_apply, smul_eq_mul, star_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun κ _ ↦ Finset.sum_congr rfl fun μ _ ↦ ?_
  ring

private lemma wpSymplecticForm_add_left {N : ℕ} {G : Matrix (Fin N) (Fin N) ℂ}
    (hG : G.IsHermitian) (u₁ u₂ v : Fin N → ℂ) :
    wpSymplecticForm G (u₁ + u₂) v = wpSymplecticForm G u₁ v + wpSymplecticForm G u₂ v := by
  simp only [wpSymplecticForm_eq_neg_two_mul_im hG, wpHermitianPairing_add_left, Complex.add_im]
  ring

private lemma wpSymplecticForm_add_right {N : ℕ} {G : Matrix (Fin N) (Fin N) ℂ}
    (hG : G.IsHermitian) (u v₁ v₂ : Fin N → ℂ) :
    wpSymplecticForm G u (v₁ + v₂) = wpSymplecticForm G u v₁ + wpSymplecticForm G u v₂ := by
  simp only [wpSymplecticForm_eq_neg_two_mul_im hG, wpHermitianPairing_add_right, Complex.add_im]
  ring

private lemma wpSymplecticForm_real_smul_left {N : ℕ} {G : Matrix (Fin N) (Fin N) ℂ}
    (hG : G.IsHermitian) (c : ℝ) (u v : Fin N → ℂ) :
    wpSymplecticForm G (c • u) v = c * wpSymplecticForm G u v := by
  have hc : (c • u : Fin N → ℂ) = (c : ℂ) • u := by
    ext i
    simp [Complex.real_smul]
  rw [wpSymplecticForm_eq_neg_two_mul_im hG, hc, wpHermitianPairing_smul_left,
    wpSymplecticForm_eq_neg_two_mul_im hG, Complex.mul_im]
  simp
  ring

private lemma wpSymplecticForm_real_smul_right {N : ℕ} {G : Matrix (Fin N) (Fin N) ℂ}
    (hG : G.IsHermitian) (u : Fin N → ℂ) (c : ℝ) (v : Fin N → ℂ) :
    wpSymplecticForm G u (c • v) = c * wpSymplecticForm G u v := by
  have hc : (c • v : Fin N → ℂ) = (c : ℂ) • v := by
    ext i
    simp [Complex.real_smul]
  rw [wpSymplecticForm_eq_neg_two_mul_im hG, hc, wpHermitianPairing_smul_right,
    wpSymplecticForm_eq_neg_two_mul_im hG]
  simp
  ring

private lemma fenchelNielsenSymplecticForm_add_left {N : ℕ}
    (dℓ dτ : Fin N → (Fin N → ℂ) →ₗ[ℝ] ℝ) (u₁ u₂ v : Fin N → ℂ) :
    fenchelNielsenSymplecticForm dℓ dτ (u₁ + u₂) v =
      fenchelNielsenSymplecticForm dℓ dτ u₁ v + fenchelNielsenSymplecticForm dℓ dτ u₂ v := by
  simp only [fenchelNielsenSymplecticForm, map_add, ← neg_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma fenchelNielsenSymplecticForm_add_right {N : ℕ}
    (dℓ dτ : Fin N → (Fin N → ℂ) →ₗ[ℝ] ℝ) (u v₁ v₂ : Fin N → ℂ) :
    fenchelNielsenSymplecticForm dℓ dτ u (v₁ + v₂) =
      fenchelNielsenSymplecticForm dℓ dτ u v₁ + fenchelNielsenSymplecticForm dℓ dτ u v₂ := by
  simp only [fenchelNielsenSymplecticForm, map_add, ← neg_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma fenchelNielsenSymplecticForm_smul_left {N : ℕ}
    (dℓ dτ : Fin N → (Fin N → ℂ) →ₗ[ℝ] ℝ) (c : ℝ) (u v : Fin N → ℂ) :
    fenchelNielsenSymplecticForm dℓ dτ (c • u) v = c * fenchelNielsenSymplecticForm dℓ dτ u v := by
  simp only [fenchelNielsenSymplecticForm, map_smul, smul_eq_mul, mul_neg, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma fenchelNielsenSymplecticForm_smul_right {N : ℕ}
    (dℓ dτ : Fin N → (Fin N → ℂ) →ₗ[ℝ] ℝ) (u : Fin N → ℂ) (c : ℝ) (v : Fin N → ℂ) :
    fenchelNielsenSymplecticForm dℓ dτ u (c • v) = c * fenchelNielsenSymplecticForm dℓ dτ u v := by
  simp only [fenchelNielsenSymplecticForm, map_smul, smul_eq_mul, mul_neg, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma basis_expansion_std {N : ℕ} (v : Fin N → ℂ) :
    v = ∑ κ : Fin N,
      ((v κ).re • (Pi.single κ (1 : ℂ) : Fin N → ℂ) +
        (v κ).im • (Pi.single κ Complex.I : Fin N → ℂ)) := by
  ext i
  simp [Finset.sum_apply, Finset.sum_add_distrib, Pi.single_apply, Complex.re_add_im]

private lemma realLinear_apply_half_eq_re_wirtinger {N : ℕ}
    (φ : (Fin N → ℂ) →ₗ[ℝ] ℝ) (v : Fin N → ℂ) :
    φ v / 2 =
      (∑ κ : Fin N, v κ *
        ((φ (Pi.single κ 1) - Complex.I * φ (Pi.single κ Complex.I)) / 2)).re := by
  have hv : φ v =
      ∑ κ : Fin N, ((v κ).re * φ (Pi.single κ 1) + (v κ).im * φ (Pi.single κ Complex.I)) := by
    conv_lhs => rw [basis_expansion_std v]
    simp [map_sum, map_add, map_smul, smul_eq_mul]
  rw [hv, Complex.re_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun κ _ ↦ ?_
  simp [Complex.mul_re]
  ring

/-- Vanishing of the Weil--Petersson symplectic form on Fenchel--Nielsen twist vectors:
`ω^{WP}(∂/∂τ_j, ∂/∂τ_k) = 0`. -/
theorem wpSymplecticForm_twist_twist_eq_zero {N : ℕ} {G : Matrix (Fin N) (Fin N) ℂ}
    (hG : G.IsHermitian) {T : Fin N → (Fin N → ℂ)}
    (hinv : ∃ σ : (Fin N → ℂ) →ₗ[ℝ] (Fin N → ℂ),
      (∀ u v, wpHermitianPairing G (σ u) (σ v) = star (wpHermitianPairing G u v)) ∧
      (∀ j, σ (T j) = -T j))
    (j k : Fin N) :
    wpSymplecticForm G (T j) (T k) = 0 := by
  obtain ⟨σ, hσ_conj, hσT⟩ := hinv
  have hreal : star (wpHermitianPairing G (T j) (T k)) = wpHermitianPairing G (T j) (T k) := by
    rw [← hσ_conj, hσT j, hσT k]
    have hneg : ∀ u : Fin N → ℂ, (-u : Fin N → ℂ) = (-1 : ℂ) • u := fun u ↦ by ext i; simp
    rw [hneg (T j), hneg (T k), wpHermitianPairing_smul_left, wpHermitianPairing_smul_right]
    simp
  have him : (wpHermitianPairing G (T j) (T k)).im = 0 := by
    have h := congrArg Complex.im hreal
    simp only [Complex.star_def, Complex.conj_im] at h
    linarith
  rw [wpSymplecticForm_eq_neg_two_mul_im hG, him, mul_zero]

/-- Vanishing of the Weil--Petersson symplectic form on Fenchel--Nielsen length vectors:
`ω^{WP}(∂/∂ℓ_k, ∂/∂ℓ_m) = 0`. -/
theorem wpSymplecticForm_length_length_eq_zero {N : ℕ} {G : Matrix (Fin N) (Fin N) ℂ}
    (hG : G.IsHermitian) {L : Fin N → (Fin N → ℂ)}
    (hinv : ∃ σ : (Fin N → ℂ) →ₗ[ℝ] (Fin N → ℂ),
      (∀ u v, wpHermitianPairing G (σ u) (σ v) = star (wpHermitianPairing G u v)) ∧
      (∀ m, σ (L m) = L m))
    (k m : Fin N) :
    wpSymplecticForm G (L k) (L m) = 0 := by
  obtain ⟨σ, hσ_conj, hσL⟩ := hinv
  have hreal : star (wpHermitianPairing G (L k) (L m)) = wpHermitianPairing G (L k) (L m) := by
    rw [← hσ_conj, hσL k, hσL m]
  have him : (wpHermitianPairing G (L k) (L m)).im = 0 := by
    have h := congrArg Complex.im hreal
    simp only [Complex.star_def, Complex.conj_im] at h
    linarith
  rw [wpSymplecticForm_eq_neg_two_mul_im hG, him, mul_zero]

/-- Length-twist Weil--Petersson symplectic pairing:
`ω^{WP}(∂/∂τ_j, ∂/∂ℓ_m) = -δ_{jm}`. -/
theorem wpSymplecticForm_twist_length_eq {N : ℕ} {G : Matrix (Fin N) (Fin N) ℂ}
    (hG : G.IsHermitian) {dℓ : Fin N → (Fin N → ℂ) →ₗ[ℝ] ℝ}
    {L T : Fin N → (Fin N → ℂ)}
    (hdℓL : ∀ k m, dℓ k (L m) = if k = m then 1 else 0)
    (hduality : ∀ j κ, wpHermitianPairing G (Pi.single κ 1) (T j) =
      -Complex.I * (∑ α, (dℓ j (Pi.single α 1) - Complex.I * dℓ j (Pi.single α Complex.I)) / 2 *
        (if α = κ then 1 else 0)))
    (j m : Fin N) :
    wpSymplecticForm G (T j) (L m) = -(if j = m then 1 else 0) := by
  have hpair : wpHermitianPairing G (L m) (T j) =
      -Complex.I * ∑ κ : Fin N, L m κ *
        ((dℓ j (Pi.single κ 1) - Complex.I * dℓ j (Pi.single κ Complex.I)) / 2) := by
    rw [wpHermitianPairing_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun κ _ ↦ ?_
    have hd := hduality j κ
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hd
    have hinner : ∑ μ : Fin N, G κ μ * L m κ * star (T j μ) =
        L m κ * wpHermitianPairing G (Pi.single κ 1) (T j) := by
      rw [wpHermitianPairing_def, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      rw [Finset.sum_eq_single κ]
      · simp
        ring
      · intro x _ hxk
        simp [hxk]
      · intro hmem
        exact absurd (Finset.mem_univ κ) hmem
    rw [hinner, hd]
    ring
  have himLT : (wpHermitianPairing G (L m) (T j)).im = -(dℓ j (L m) / 2) := by
    rw [hpair, Complex.mul_im]
    simp [realLinear_apply_half_eq_re_wirtinger (dℓ j) (L m)]
  have himTL : (wpHermitianPairing G (T j) (L m)).im = dℓ j (L m) / 2 := by
    have hstar := congrArg Complex.im (wpHermitianPairing_conj_symm hG (T j) (L m))
    simp only [Complex.star_def, Complex.conj_im] at hstar
    linarith
  rw [wpSymplecticForm_eq_neg_two_mul_im hG, himTL, hdℓL j m]
  ring

/-- **Wolpert's Magic Formula (`ω^{WP} = ω^{FN}`)**: under length-twist Weil--Petersson duality
and anti-holomorphic involution symmetry of the Fenchel--Nielsen coordinate frame, the
Weil--Petersson symplectic form coincides identically with the canonical Fenchel--Nielsen Darboux
2-form `∑_j dℓ_j ∧ dτ_j`. -/
theorem wpSymplecticForm_eq_fenchelNielsenSymplecticForm {N : ℕ}
    {G : Matrix (Fin N) (Fin N) ℂ} (hG : G.IsHermitian)
    {dℓ dτ : Fin N → (Fin N → ℂ) →ₗ[ℝ] ℝ} {L T : Fin N → (Fin N → ℂ)}
    (hdℓL : ∀ k m, dℓ k (L m) = if k = m then 1 else 0)
    (hdℓT : ∀ k j, dℓ k (T j) = 0)
    (hdτL : ∀ k m, dτ k (L m) = 0)
    (hdτT : ∀ k j, dτ k (T j) = if k = j then 1 else 0)
    (hbasis : ∀ v : Fin N → ℂ, v = ∑ m, dℓ m v • L m + ∑ j, dτ j v • T j)
    (hduality : ∀ j κ, wpHermitianPairing G (Pi.single κ 1) (T j) =
      -Complex.I * (∑ α, (dℓ j (Pi.single α 1) - Complex.I * dℓ j (Pi.single α Complex.I)) / 2 *
        (if α = κ then 1 else 0)))
    (hinv : ∃ σ : (Fin N → ℂ) →ₗ[ℝ] (Fin N → ℂ),
      (∀ u v, wpHermitianPairing G (σ u) (σ v) = star (wpHermitianPairing G u v)) ∧
      (∀ m, σ (L m) = L m) ∧ (∀ j, σ (T j) = -T j))
    (u v : Fin N → ℂ) :
    wpSymplecticForm G u v = fenchelNielsenSymplecticForm dℓ dτ u v := by
  obtain ⟨σ, hσ_conj, hσL, hσT⟩ := hinv
  have hTT : ∀ j k, wpSymplecticForm G (T j) (T k) = 0 :=
    wpSymplecticForm_twist_twist_eq_zero hG ⟨σ, hσ_conj, hσT⟩
  have hLL : ∀ k m, wpSymplecticForm G (L k) (L m) = 0 :=
    wpSymplecticForm_length_length_eq_zero hG ⟨σ, hσ_conj, hσL⟩
  have hTL : ∀ j m, wpSymplecticForm G (T j) (L m) = -(if j = m then 1 else 0) :=
    wpSymplecticForm_twist_length_eq hG hdℓL hduality
  have hLT : ∀ m j, wpSymplecticForm G (L m) (T j) = if j = m then 1 else 0 := by
    intro m j
    rw [wpSymplecticForm_skew, hTL, neg_neg]
  let diff : (Fin N → ℂ) → (Fin N → ℂ) → ℝ := fun a b ↦
    wpSymplecticForm G a b - fenchelNielsenSymplecticForm dℓ dτ a b
  have hdiff_add_left : ∀ a₁ a₂ b, diff (a₁ + a₂) b = diff a₁ b + diff a₂ b := by
    intro a₁ a₂ b
    simp only [diff, wpSymplecticForm_add_left hG, fenchelNielsenSymplecticForm_add_left]
    ring
  have hdiff_add_right : ∀ a b₁ b₂, diff a (b₁ + b₂) = diff a b₁ + diff a b₂ := by
    intro a b₁ b₂
    simp only [diff, wpSymplecticForm_add_right hG, fenchelNielsenSymplecticForm_add_right]
    ring
  have hdiff_smul_left : ∀ (c : ℝ) a b, diff (c • a) b = c * diff a b := by
    intro c a b
    simp only [diff, wpSymplecticForm_real_smul_left hG, fenchelNielsenSymplecticForm_smul_left]
    ring
  have hdiff_smul_right : ∀ a (c : ℝ) b, diff a (c • b) = c * diff a b := by
    intro a c b
    simp only [diff, wpSymplecticForm_real_smul_right hG,
      fenchelNielsenSymplecticForm_smul_right]
    ring
  have hdiff_sum_left : ∀ (s : Finset (Fin N)) (f : Fin N → Fin N → ℂ) b,
      diff (∑ i ∈ s, f i) b = ∑ i ∈ s, diff (f i) b := by
    intro s f b
    induction s using Finset.induction_on with
    | empty =>
      have h0 : diff 0 b = 0 := by
        have := hdiff_smul_left 0 0 b
        simpa using this
      simp [h0]
    | insert x s hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx, hdiff_add_left, ih]
  have hdiff_sum_right : ∀ a (s : Finset (Fin N)) (f : Fin N → Fin N → ℂ),
      diff a (∑ i ∈ s, f i) = ∑ i ∈ s, diff a (f i) := by
    intro a s f
    induction s using Finset.induction_on with
    | empty =>
      have h0 : diff a 0 = 0 := by
        have := hdiff_smul_right a 0 0
        simpa using this
      simp [h0]
    | insert x s hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx, hdiff_add_right, ih]
  have hdiff_LL : ∀ m k, diff (L m) (L k) = 0 := by
    intro m k
    simp [diff, hLL, fenchelNielsenSymplecticForm, hdτL]
  have hdiff_TT : ∀ j l, diff (T j) (T l) = 0 := by
    intro j l
    simp [diff, hTT, fenchelNielsenSymplecticForm, hdℓT]
  have hdiff_TL : ∀ j k, diff (T j) (L k) = 0 := by
    intro j k
    by_cases hjk : j = k <;>
      simp [diff, hTL, fenchelNielsenSymplecticForm, hdτT, hdℓL, hdτL, hdℓT, hjk, eq_comm]
  have hdiff_LT : ∀ m l, diff (L m) (T l) = 0 := by
    intro m l
    by_cases hml : m = l <;>
      simp [diff, hLT, fenchelNielsenSymplecticForm, hdτL, hdℓT, hdτT, hdℓL, hml, eq_comm]
  suffices hzero : diff u v = 0 from sub_eq_zero.mp hzero
  conv_lhs => rw [hbasis u, hbasis v]
  rw [hdiff_add_left, hdiff_add_right, hdiff_add_right]
  simp only [hdiff_sum_left, hdiff_sum_right, hdiff_smul_left, hdiff_smul_right,
    hdiff_LL, hdiff_LT, hdiff_TL, hdiff_TT, mul_zero, Finset.sum_const_zero, add_zero]

/-- Dual complex gradient identity for the Fenchel--Nielsen twist coordinate:
`∂_{s^α} τ^j = -i ⟨∂/∂s^α, ∂/∂ℓ^j⟩_{WP}`. -/
theorem wirtinger_tau_eq_neg_I_wp {N : ℕ} {G : Matrix (Fin N) (Fin N) ℂ} (hG : G.IsHermitian)
    {dℓ dτ : Fin N → (Fin N → ℂ) →ₗ[ℝ] ℝ} {L T : Fin N → (Fin N → ℂ)}
    (hdℓL : ∀ k m, dℓ k (L m) = if k = m then 1 else 0)
    (hdℓT : ∀ k j, dℓ k (T j) = 0)
    (hdτL : ∀ k m, dτ k (L m) = 0)
    (hdτT : ∀ k j, dτ k (T j) = if k = j then 1 else 0)
    (hbasis : ∀ v : Fin N → ℂ, v = ∑ m, dℓ m v • L m + ∑ j, dτ j v • T j)
    (hduality : ∀ j κ, wpHermitianPairing G (Pi.single κ 1) (T j) =
      -Complex.I * (∑ α, (dℓ j (Pi.single α 1) - Complex.I * dℓ j (Pi.single α Complex.I)) / 2 *
        (if α = κ then 1 else 0)))
    (hinv : ∃ σ : (Fin N → ℂ) →ₗ[ℝ] (Fin N → ℂ),
      (∀ u v, wpHermitianPairing G (σ u) (σ v) = star (wpHermitianPairing G u v)) ∧
      (∀ m, σ (L m) = L m) ∧ (∀ j, σ (T j) = -T j))
    (j α : Fin N) :
    (dτ j (Pi.single α 1) - Complex.I * dτ j (Pi.single α Complex.I)) / 2 =
      -Complex.I * wpHermitianPairing G (Pi.single α 1) (L j) := by
  have hdτ_eq : ∀ w : Fin N → ℂ, dτ j w = 2 * (wpHermitianPairing G w (L j)).im := by
    intro w
    have h1 := wpSymplecticForm_eq_fenchelNielsenSymplecticForm hG hdℓL hdℓT hdτL hdτT
      hbasis hduality hinv w (L j)
    rw [wpSymplecticForm_eq_neg_two_mul_im hG] at h1
    simp only [fenchelNielsenSymplecticForm, hdℓL, hdτL, mul_ite, mul_one, mul_zero] at h1
    simp at h1
    linarith
  have hie : (Pi.single α Complex.I : Fin N → ℂ) = Complex.I • Pi.single α (1 : ℂ) := by
    ext i
    simp [Pi.single_apply]
  rw [hdτ_eq (Pi.single α 1), hdτ_eq (Pi.single α Complex.I), hie, wpHermitianPairing_smul_left]
  set Z : ℂ := wpHermitianPairing G (Pi.single α 1) (L j)
  apply Complex.ext
  · simp [Z]
  · simp [Z]
    ring

/-- Skew-symmetry of geodesic length derivatives along Hamiltonian twist vector fields:
if `∂_{s^α} ℓ(γ) = i ⟨∂/∂s^α, T_γ⟩_{WP}` and `∂_{s^α} ℓ(δ) = i ⟨∂/∂s^α, T_δ⟩_{WP}`, then
`dℓ_γ(T_δ) = -dℓ_δ(T_γ)`. -/
theorem deriv_length_twist_skew {N : ℕ} {G : Matrix (Fin N) (Fin N) ℂ} (hG : G.IsHermitian)
    (dℓγ dℓδ : (Fin N → ℂ) →ₗ[ℝ] ℝ) (Tγ Tδ : Fin N → ℂ)
    (hγ : ∀ α, wpHermitianPairing G (Pi.single α 1) Tγ =
      -Complex.I * ((dℓγ (Pi.single α 1) - Complex.I * dℓγ (Pi.single α Complex.I)) / 2))
    (hδ : ∀ α, wpHermitianPairing G (Pi.single α 1) Tδ =
      -Complex.I * ((dℓδ (Pi.single α 1) - Complex.I * dℓδ (Pi.single α Complex.I)) / 2)) :
    dℓγ Tδ = -dℓδ Tγ := by
  have hformula : ∀ (φ : (Fin N → ℂ) →ₗ[ℝ] ℝ) (T v : Fin N → ℂ),
      (∀ α, wpHermitianPairing G (Pi.single α 1) T =
        -Complex.I * ((φ (Pi.single α 1) - Complex.I * φ (Pi.single α Complex.I)) / 2)) →
      φ v = wpSymplecticForm G v T := by
    intro φ T v hT
    have h1 := realLinear_apply_half_eq_re_wirtinger φ v
    have hsum : ∑ α : Fin N, v α *
        ((φ (Pi.single α 1) - Complex.I * φ (Pi.single α Complex.I)) / 2) =
        Complex.I * wpHermitianPairing G v T := by
      have hterm : ∀ α : Fin N,
          v α * ((φ (Pi.single α 1) - Complex.I * φ (Pi.single α Complex.I)) / 2) =
          Complex.I * (v α * wpHermitianPairing G (Pi.single α 1) T) := by
        intro α
        rw [hT α]
        calc
          v α * ((φ (Pi.single α 1) - Complex.I * φ (Pi.single α Complex.I)) / 2) =
              -(Complex.I ^ 2) * (v α * ((φ (Pi.single α 1) -
                Complex.I * φ (Pi.single α Complex.I)) / 2)) := by
              rw [Complex.I_sq]
              ring
          _ = Complex.I * (v α * (-Complex.I * ((φ (Pi.single α 1) -
                Complex.I * φ (Pi.single α Complex.I)) / 2))) := by
              ring
      simp_rw [hterm, ← Finset.mul_sum]
      congr 1
      rw [wpHermitianPairing_def]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [wpHermitianPairing_def, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      rw [Finset.sum_eq_single α]
      · simp
        ring
      · intro x _ hxa
        simp [hxa]
      · intro hmem
        exact absurd (Finset.mem_univ α) hmem
    rw [hsum, Complex.mul_re] at h1
    simp only [Complex.I_re, zero_mul, Complex.I_im, one_mul, zero_sub] at h1
    rw [wpSymplecticForm_eq_neg_two_mul_im hG]
    linarith
  rw [hformula dℓγ Tγ Tδ hγ, hformula dℓδ Tδ Tγ hδ, wpSymplecticForm_skew]

end PaperLib.AlgebraicGeometry
