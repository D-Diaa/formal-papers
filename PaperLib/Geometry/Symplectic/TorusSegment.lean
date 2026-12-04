module

public import PaperLib.Geometry.Symplectic.ProductFibration
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Geometry.Contact.Isotropic
public import TauCeti.Geometry.Contact.Sphere
public import TauCeti.Geometry.Symplectic.Lagrangian.Exact

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Manifold.Immersion.Differential

/-!
# Torus Segments, Power Radial Forms, Legendrian Product Tori, and Reeb Chords

Exact Lagrangian geometry of torus segments over curves in $\pi_m \colon \mathbb{C}^n \to
\mathbb{C}$, $\pi_m(z) = \prod_i z_i$ (`TauCeti.productFibration`), and Legendrian product tori
$T_\pm \subset S^{2n-1}$ with their Reeb chord classification: (1) power radial 1-form $\lambda_n$
(`TauCeti.powerRadialForm`, `TauCeti.powerRadialOneForm`), $d\lambda_n = \omega_n$, and equinorm
pullback $\lambda_0(z)(v) = \lambda_n(\pi_m(z))(d\pi_m(z)(v))$; (2) torus segments $T_\gamma$
(`TauCeti.torusSegment`, `TauCeti.torusSegmentPath`), Lagrangian tangents, fiber-curve vanishing of
$\lambda_0$, and exactness (`TauCeti.isExactLagrangianMap_torusSegmentParam`); (3) Legendrian tori
$T_\pm$ (`TauCeti.legendrianProductTorus`) in `TauCeti.SymplecticForm.sphereContactForm` (Reeb field
$2 i z$, or $i z$ for $2\alpha$) and Reeb chord classifications ($T_+ \to T_-$ at $(2k+1)\pi/(2n)$,
min $\pi/(2n)$; $T_\pm \to T_\pm$ at $k\pi/n$, min $\pi/n$).

## Main declarations

- `TauCeti.powerRadialForm`, `TauCeti.powerRadialOneForm`, `TauCeti.powerRadialAreaForm`,
  `TauCeti.extDeriv_powerRadialOneForm_apply`, `TauCeti.extDeriv_powerRadialOneForm_pos`,
  `TauCeti.radialPrimitive_stdComplexEuclideanSymplecticForm_eq_powerRadialForm`,
  `TauCeti.radialPrimitive_diag_nthRoot_pullback`
- `TauCeti.torusSegment`, `TauCeti.torusSegmentPath`, `TauCeti.torusSegmentMap`,
  `TauCeti.range_torusSegmentMap_eq_torusSegmentPath`, `TauCeti.torusLieSubalgebra`,
  `TauCeti.torusInfinitesimalGen`, `TauCeti.torusVerticalTangent`, `TauCeti.torusSegmentTangent`,
  `TauCeti.isLagrangian_torusSegmentTangent`, `TauCeti.torusSegmentParam`,
  `TauCeti.isLagrangianImmersion_torusSegmentParam`
- `TauCeti.radialPrimitive_deriv_eq_zero_of_mem_equinormFiber`,
  `TauCeti.intervalIntegral_radialPrimitive_eq_zero_of_mem_equinormFiber`,
  `TauCeti.intervalIntegral_radialPrimitive_torusSegment_lift`,
  `TauCeti.eq_intervalIntegral_radialPrimitive_of_eq_powerRadialForm`,
  `TauCeti.isExactLagrangianMap_torusSegmentParam`
- `TauCeti.legendrianProductTorus`, `TauCeti.disjoint_legendrianProductTorus`,
  `TauCeti.mvfderiv_reebVectorField_sphereContactForm_complex`,
  `TauCeti.isLegendrianImmersion_legendrianProductTorus`, `TauCeti.hopfReebFlow`,
  `TauCeti.unitHopfReebFlow`, `TauCeti.hopfReebFlow_mem_legendrianProductTorus_false_iff`,
  `TauCeti.le_of_pos_of_hopfReebFlow_mem_false`,
  `TauCeti.hopfReebFlow_mem_legendrianProductTorus_self_iff`
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Metric Module Set Topology
open scoped BigOperators ComplexConjugate ContDiff InnerProductSpace Manifold

namespace TauCeti

private lemma finrank_euclideanSpace_complex_aux (n : ℕ) :
    Module.finrank ℝ (EuclideanSpace ℂ (Fin n)) = 2 * n := by
  rw [← Module.finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ (Fin n)), Complex.finrank_real_complex,
    finrank_euclideanSpace_fin]
private lemma contDiff_circleExp_linear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) : ContDiff ℝ ∞ (fun x : E ↦ (Circle.exp (L x) : ℂ)) := by
  rw [show (fun x : E ↦ (Circle.exp (L x) : ℂ)) = fun x ↦ Complex.exp ((L x : ℂ) * Complex.I) by
    ext x; rw [Circle.coe_exp]]
  exact ((Complex.ofRealCLM.contDiff.comp L.contDiff).mul contDiff_const).cexp
private lemma hasFDerivAt_circleExp_linear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) (x : E) : HasFDerivAt (fun y : E ↦ (Circle.exp (L y) : ℂ))
      ((Circle.exp (L x) : ℂ) • ((Complex.ofRealCLM.smulRight Complex.I).comp L)) x := by
  let Lc : E →L[ℝ] ℂ := (Complex.ofRealCLM.smulRight Complex.I).comp L
  have hLc : HasFDerivAt (fun y : E ↦ (L y : ℂ) * Complex.I) Lc x := by
    rw [show (fun y : E ↦ (L y : ℂ) * Complex.I) = Lc by
      ext y; simp [Lc, ContinuousLinearMap.smulRight_apply]]; exact Lc.hasFDerivAt
  rw [show (fun y : E ↦ (Circle.exp (L y) : ℂ)) = fun y ↦ Complex.exp ((L y : ℂ) * Complex.I) by
    ext y; rw [Circle.coe_exp]]; simpa [Circle.coe_exp] using hLc.cexp

/-! ### 1. Power Radial 1-Form $\lambda_n$ and Area Form $\omega_n$ -/
section PowerRadialForm

/-- The power radial 1-form $\lambda_n(z)(v) = \frac{z.\mathrm{re}\,v.\mathrm{im} -
z.\mathrm{im}\,v.\mathrm{re}}{2 (|z|^2)^{(n-1)/n}}$ on $\mathbb{C} \setminus \{0\}$. -/
def powerRadialForm (n : ℕ) (z v : ℂ) : ℝ :=
  (z.re * v.im - z.im * v.re) / (2 * (‖z‖ ^ 2) ^ (((n : ℝ) - 1) / (n : ℝ)))
theorem powerRadialForm_def (n : ℕ) (z v : ℂ) : powerRadialForm n z v =
    (z.re * v.im - z.im * v.re) / (2 * (‖z‖ ^ 2) ^ (((n : ℝ) - 1) / (n : ℝ))) := rfl
/-- Expression of `powerRadialForm` in terms of `stdComplexSymplecticForm`. -/
theorem powerRadialForm_eq_stdComplexSymplecticForm (n : ℕ) (z v : ℂ) : powerRadialForm n z v =
    stdComplexSymplecticForm z v / (2 * (‖z‖ ^ 2) ^ (((n : ℝ) - 1) / (n : ℝ))) := by
  rw [powerRadialForm, stdComplexSymplecticForm_apply]
@[simp] theorem powerRadialForm_zero_right (n : ℕ) (z : ℂ) : powerRadialForm n z 0 = 0 := by
  simp [powerRadialForm]
@[simp] theorem powerRadialForm_one (z v : ℂ) :
    powerRadialForm 1 z v = stdComplexSymplecticForm z v / 2 := by
  simp [powerRadialForm, stdComplexSymplecticForm_apply]
/-- Additivity of `powerRadialForm` in the tangent vector argument. -/
theorem powerRadialForm_add_right (n : ℕ) (z v w : ℂ) :
    powerRadialForm n z (v + w) = powerRadialForm n z v + powerRadialForm n z w := by
  simp only [powerRadialForm, Complex.add_re, Complex.add_im]; ring
/-- Real homogeneity of `powerRadialForm` in the tangent vector argument. -/
theorem powerRadialForm_smul_right (n : ℕ) (z : ℂ) (a : ℝ) (v : ℂ) :
    powerRadialForm n z (a • v) = a * powerRadialForm n z v := by
  simp only [powerRadialForm, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im]; ring

/-- The power radial 1-form $\lambda_n$ packaged as a model-space 1-form on $\mathbb{C}$. -/
def powerRadialOneForm (n : ℕ) (z : ℂ) : ℂ [⋀^Fin 1]→L[ℝ] ℝ :=
  ((‖z‖ ^ 2) ^ (((n : ℝ) - 1) / (n : ℝ)))⁻¹ • ContinuousLinearMap.liouvilleFormCLM
    stdComplexSymplecticForm.toBilinForm.toContinuousBilinearMap z
@[simp, grind =] theorem powerRadialOneForm_apply (n : ℕ) (z v : ℂ) :
    powerRadialOneForm n z ![v] = powerRadialForm n z v := by
  simp only [powerRadialOneForm, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    ContinuousLinearMap.liouvilleFormCLM_apply, Matrix.cons_val_zero,
    LinearMap.toContinuousBilinearMap_apply]
  change ((‖z‖ ^ 2) ^ (((n : ℝ) - 1) / (n : ℝ)))⁻¹ * (2⁻¹ * stdComplexSymplecticForm z v) = _
  rw [stdComplexSymplecticForm_apply, powerRadialForm]; ring

private lemma real_norm_sq_complex_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring
private lemma contDiff_norm_sq_complex : ContDiff ℝ ∞ (fun z : ℂ ↦ ‖z‖ ^ 2) := by
  rw [funext real_norm_sq_complex_eq]
  exact (Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2)

/-- `powerRadialOneForm n` is $C^k$ smooth on $\mathbb{C} \setminus \{0\}$. -/
theorem contDiffOn_powerRadialOneForm (n : ℕ) {k : WithTop ℕ∞} (hk : k ≤ ∞) :
    ContDiffOn ℝ k (powerRadialOneForm n) {z : ℂ | z ≠ 0} :=
  (((contDiff_norm_sq_complex.of_le hk).contDiffOn.rpow_const_of_ne fun _ hz ↦
      pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)).inv fun _ hz ↦
      (Real.rpow_pos_of_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hz)) _).ne').smul
    ((ContinuousLinearMap.liouvilleFormCLM
      stdComplexSymplecticForm.toBilinForm.toContinuousBilinearMap).contDiff.of_le hk).contDiffOn
/-- Differentiability of `powerRadialOneForm n` at any nonzero $z \in \mathbb{C}$. -/
theorem differentiableAt_powerRadialOneForm (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    DifferentiableAt ℝ (powerRadialOneForm n) z :=
  ((contDiffOn_powerRadialOneForm n (k := 1) (by simp)).differentiableOn one_ne_zero z
    hz).differentiableAt (isOpen_ne.mem_nhds hz)

/-- The power radial area 2-form $\omega_n(z)(v, w) =
\frac{1}{n} (|z|^2)^{-(n-1)/n} \omega_{\mathbb{C}}(v, w)$ on $\mathbb{C} \setminus \{0\}$. -/
def powerRadialAreaForm (n : ℕ) (z v w : ℂ) : ℝ :=
  (1 / (n : ℝ)) * (‖z‖ ^ 2) ^ (-(((n : ℝ) - 1) / (n : ℝ))) * stdComplexSymplecticForm v w
theorem powerRadialAreaForm_def (n : ℕ) (z v w : ℂ) : powerRadialAreaForm n z v w =
    (1 / (n : ℝ)) * (‖z‖ ^ 2) ^ (-(((n : ℝ) - 1) / (n : ℝ))) * stdComplexSymplecticForm v w := rfl

private lemma hasFDerivAt_norm_sq_complex (z : ℂ) :
    HasFDerivAt (fun w : ℂ ↦ ‖w‖ ^ 2)
      ((2 : ℝ) • ((z.re : ℝ) • Complex.reCLM + (z.im : ℝ) • Complex.imCLM)) z := by
  rw [show (fun w : ℂ ↦ ‖w‖ ^ 2) = fun w : ℂ ↦ w.re * w.re + w.im * w.im by
    ext w; rw [real_norm_sq_complex_eq, sq, sq]]
  refine (((Complex.reCLM.hasFDerivAt (x := z)).mul (Complex.reCLM.hasFDerivAt (x := z))).add
    ((Complex.imCLM.hasFDerivAt (x := z)).mul (Complex.imCLM.hasFDerivAt (x := z)))).congr_fderiv
    (by ext v; simp [Complex.reCLM_apply, Complex.imCLM_apply]; ring)

/-- Exterior derivative of `powerRadialOneForm n` at $z \neq 0$ for $n \ge 1$: $d\lambda_n =
\omega_n$. -/
theorem extDeriv_powerRadialOneForm_apply {n : ℕ} (hn : 1 ≤ n) {z : ℂ} (hz : z ≠ 0) (v w : ℂ) :
    extDeriv (powerRadialOneForm n) z ![v, w] = powerRadialAreaForm n z v w := by
  set p : ℝ := ((n : ℝ) - 1) / (n : ℝ); set f : ℂ → ℝ := fun y ↦ (‖y‖ ^ 2) ^ (-p)
  let L := ContinuousLinearMap.liouvilleFormCLM
    stdComplexSymplecticForm.toBilinForm.toContinuousBilinearMap
  have hf_eq : powerRadialOneForm n = f • L := by
    ext y u; change ((‖y‖ ^ 2) ^ p)⁻¹ * L y u = f y * L y u
    rw [show f y = ((‖y‖ ^ 2) ^ p)⁻¹ from Real.rpow_neg (sq_nonneg ‖y‖) p]
  have hns_pos : 0 < ‖z‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hz)
  have hf_fd := (hasFDerivAt_norm_sq_complex z).rpow_const (p := -p) (Or.inl hns_pos.ne')
  rw [hf_eq, extDeriv_function_smul hf_fd.differentiableAt L.differentiableAt]
  have hdL : extDeriv L z ![v, w] = v.re * w.im - v.im * w.re :=
    (ContinuousLinearMap.extDeriv_liouvilleFormCLM_apply_of_skew _ two_ne_zero
      (fun a b ↦ by simpa using (stdComplexSymplecticForm.neg_eq b a).symm) z ![v, w]).trans
      (by simp [stdComplexSymplecticForm_apply])
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    hdL, ContinuousAlternatingMap.alternatizeUncurryFin_apply_pair,
    ContinuousLinearMap.smulRight_apply, hf_fd.fderiv, ContinuousLinearMap.liouvilleFormCLM_apply,
    LinearMap.toContinuousBilinearMap_apply, FunLike.coe_smul, add_apply, Pi.smul_apply,
    Complex.reCLM_apply, Complex.imCLM_apply, L]
  rw [show stdComplexSymplecticForm.toBilinForm z w = z.re * w.im - z.im * w.re from
      stdComplexSymplecticForm_apply z w,
    show stdComplexSymplecticForm.toBilinForm z v = z.re * v.im - z.im * v.re from
      stdComplexSymplecticForm_apply z v, powerRadialAreaForm, stdComplexSymplecticForm_apply]
  have hrpow_mul : (‖z‖ ^ 2) ^ (-p - 1) * (z.re ^ 2 + z.im ^ 2) = (‖z‖ ^ 2) ^ (-p) := by
    rw [← real_norm_sq_complex_eq]; nth_rw 2 [← Real.rpow_one (‖z‖ ^ 2)]
    rw [← Real.rpow_add hns_pos]; congr 1; ring
  have hcross : (z.re * v.re + z.im * v.im) * (z.re * w.im - z.im * w.re) -
      (z.re * w.re + z.im * w.im) * (z.re * v.im - z.im * v.re) =
      (z.re ^ 2 + z.im ^ 2) * (v.re * w.im - v.im * w.re) := by ring
  have hp_one : 1 - p = 1 / (n : ℝ) := by
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [p]; field_simp [hn0]; ring
  calc f z * (v.re * w.im - v.im * w.re) +
      (-p * (‖z‖ ^ 2) ^ (-p - 1) * (2 * (z.re * v.re + z.im * v.im)) *
          (2⁻¹ * (z.re * w.im - z.im * w.re)) -
        -p * (‖z‖ ^ 2) ^ (-p - 1) * (2 * (z.re * w.re + z.im * w.im)) *
          (2⁻¹ * (z.re * v.im - z.im * v.re)))
      = f z * (v.re * w.im - v.im * w.re) -
          p * ((‖z‖ ^ 2) ^ (-p - 1) * (z.re ^ 2 + z.im ^ 2)) * (v.re * w.im - v.im * w.re) := by
        linear_combination -p * (‖z‖ ^ 2) ^ (-p - 1) * hcross
    _ = 1 / (n : ℝ) * (‖z‖ ^ 2) ^ (-(((n : ℝ) - 1) / (n : ℝ))) *
          (v.re * w.im - v.im * w.re) := by rw [hrpow_mul, ← hp_one]; ring

/-- Positivity of $d\lambda_n$ on $(v, i v)$ for $n \ge 1$, $z \neq 0$, and $v \neq 0$. -/
theorem extDeriv_powerRadialOneForm_pos {n : ℕ} (hn : 1 ≤ n) {z v : ℂ} (hz : z ≠ 0)
    (hv : v ≠ 0) : 0 < extDeriv (powerRadialOneForm n) z ![v, Complex.I * v] := by
  rw [extDeriv_powerRadialOneForm_apply hn hz, powerRadialAreaForm]
  have hmod := stdComplexSymplecticForm_apply_ofComplexModule v
  rw [AlmostComplexStructure.ofComplexModule_apply, smul_eq_mul] at hmod
  exact mul_pos (mul_pos (by positivity)
    (Real.rpow_pos_of_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hz)) _))
    (by rwa [hmod, Complex.normSq_pos])

/-- **Master pullback identity for $\lambda_0$ and $\lambda_n$**: at any equinorm point
$z \in \mathbb{C}^n \setminus \pi_m^{-1}(0)$ ($n \ge 1$) and any $v \in \mathbb{C}^n$,
$\lambda_0(z)(v) = \lambda_n(\pi_m(z))(d\pi_m(z)(v))$. -/
theorem radialPrimitive_stdComplexEuclideanSymplecticForm_eq_powerRadialForm {n : ℕ}
    (hn : 1 ≤ n) {z : EuclideanSpace ℂ (Fin n)} (hz : productFibration n z ≠ 0)
    (heq : ∀ i j : Fin n, ‖z i‖ = ‖z j‖) (v : EuclideanSpace ℂ (Fin n)) :
    (stdComplexEuclideanSymplecticForm n).radialPrimitive.1 z ![v] =
      powerRadialForm n (productFibration n z) (fderiv ℝ (productFibration n) z v) := by
  let i₀ : Fin n := ⟨0, hn⟩
  set w : ℂ := productFibration n z; set u : ℂ := fderiv ℝ (productFibration n) z v
  have hr_pow : ‖z i₀‖ ^ n = ‖w‖ := by
    have hprod : ∏ j : Fin n, ‖z j‖ = ‖w‖ := by
      change ∏ j : Fin n, ‖z j‖ = ‖productFibration n z‖; rw [productFibration_def, norm_prod]
    rwa [Finset.prod_congr rfl (fun j _ ↦ heq j i₀), Finset.prod_const, Finset.card_univ,
      Fintype.card_fin] at hprod
  have hr_sq : ‖z i₀‖ ^ 2 = (‖w‖ ^ 2) ^ ((1 : ℝ) / (n : ℝ)) := by
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpow2 : (‖z i₀‖ ^ 2) ^ n = ‖w‖ ^ 2 := by rw [← pow_mul, mul_comm, pow_mul, hr_pow]
    calc ‖z i₀‖ ^ 2 = ((‖z i₀‖ ^ 2) ^ (n : ℝ)) ^ ((1 : ℝ) / (n : ℝ)) := by
          rw [← Real.rpow_mul (sq_nonneg _), mul_one_div_cancel hn0, Real.rpow_one]
      _ = (‖w‖ ^ 2) ^ ((1 : ℝ) / (n : ℝ)) := by rw [Real.rpow_natCast, hpow2]
  have hinner_eq : (inner ℂ z v : ℂ) = ((‖z i₀‖ ^ 2 : ℝ) : ℂ) * (u / w) := by
    have hu : u = w * ∑ k : Fin n, v k / z k := by
      dsimp [u, w]; rw [fderiv_real_productFibration_apply, ← fderiv_productFibration_apply,
        fderiv_productFibration_apply_of_ne_zero hz v]
    rw [hu, mul_div_cancel_left₀ _ hz, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk_ne : z k ≠ 0 := fun h ↦ hz (Finset.prod_eq_zero (Finset.mem_univ k) h)
    have hk_norm : star (z k) * z k = ((‖z i₀‖ ^ 2 : ℝ) : ℂ) := by
      rw [RCLike.star_def, Complex.conj_mul', heq k i₀, Complex.ofReal_pow]
    change v k * star (z k) = ((‖z i₀‖ ^ 2 : ℝ) : ℂ) * (v k / z k)
    rw [← hk_norm]; field_simp [hk_ne]
  have hrad_im : (stdComplexEuclideanSymplecticForm n).radialPrimitive.1 z ![v] =
      2⁻¹ * (inner ℂ z v).im :=
    (SymplecticForm.radialPrimitive_apply (stdComplexEuclideanSymplecticForm n) z v).trans
      (congrArg (2⁻¹ * ·) (stdComplexEuclideanSymplecticForm_eq_im_inner z v))
  have him_div : (u / w).im = (w.re * u.im - w.im * u.re) / (‖w‖ ^ 2) := by
    have hw : conj w * w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.conj_mul', Complex.ofReal_pow]
    rw [show u / w = (conj w * u) / ((‖w‖ ^ 2 : ℝ) : ℂ) by rw [← hw]; field_simp [hz],
      Complex.div_ofReal_im, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
  rw [hrad_im, hinner_eq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    him_div, hr_sq, powerRadialForm]
  have hrpow_sub : (‖w‖ ^ 2) ^ ((1 : ℝ) / (n : ℝ)) / (‖w‖ ^ 2) =
      ((‖w‖ ^ 2) ^ (((n : ℝ) - 1) / (n : ℝ)))⁻¹ := by
    have hns_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hz)
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hns_pos, ← Real.rpow_neg hns_pos.le]
    congr 1; field_simp [hn0]; ring
  calc 2⁻¹ * ((‖w‖ ^ 2) ^ ((1 : ℝ) / (n : ℝ)) * ((w.re * u.im - w.im * u.re) / ‖w‖ ^ 2))
      = 2⁻¹ * (w.re * u.im - w.im * u.re) * ((‖w‖ ^ 2) ^ ((1 : ℝ) / (n : ℝ)) / ‖w‖ ^ 2) := by ring
    _ = (w.re * u.im - w.im * u.re) / (2 * (‖w‖ ^ 2) ^ (((n : ℝ) - 1) / (n : ℝ))) := by
        rw [hrpow_sub]; ring

/-- Pullback of $\lambda_0$ along any smooth diagonal $n$-th root branch ($g(t)^n = \gamma(t)$)
equals $\lambda_n(\gamma(t))(\gamma'(t))$, independently of the branch $g$. -/
theorem radialPrimitive_diag_nthRoot_pullback {n : ℕ} (hn : 1 ≤ n) {g γ : ℝ → ℂ} {t : ℝ}
    (hg : DifferentiableAt ℝ g t) (hpow : (fun s ↦ g s ^ n) =ᶠ[𝓝 t] γ) (hγ : γ t ≠ 0) :
    (stdComplexEuclideanSymplecticForm n).radialPrimitive.1
        (WithLp.toLp 2 fun _ : Fin n ↦ g t) ![WithLp.toLp 2 fun _ : Fin n ↦ deriv g t] =
      powerRadialForm n (γ t) (deriv γ t) := by
  let z : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 fun _ : Fin n ↦ g t
  let v : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 fun _ : Fin n ↦ deriv g t
  have hpi_z : productFibration n z = γ t := by
    rw [productFibration_def]; simp [z, Finset.prod_const, hpow.eq_of_nhds]
  have hderiv_γ : HasDerivAt γ (n * g t ^ (n - 1) * deriv g t) t :=
    ((hg.hasDerivAt.pow n).congr_deriv (by ring)).congr_of_eventuallyEq hpow.symm
  have hfd_v : fderiv ℝ (productFibration n) z v = deriv γ t := by
    rw [fderiv_real_productFibration_apply, hderiv_γ.deriv]
    have hterm : ∀ k : Fin n, v k * ∏ j ∈ Finset.univ.erase k, z j =
        g t ^ (n - 1) * deriv g t := fun k ↦ by
      have hcard : (Finset.univ.erase k : Finset (Fin n)).card = n - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
      simp only [z, v, Finset.prod_const, hcard]; ring
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  rw [radialPrimitive_stdComplexEuclideanSymplecticForm_eq_powerRadialForm hn
    (hpi_z ▸ hγ) (fun _ _ ↦ rfl) v, hpi_z, hfd_v]
end PowerRadialForm

/-! ### 2. Torus Segment $T_\gamma$, Parametrization, and Lagrangian Tangent Spaces -/
section TorusSegment

/-- The torus segment over $S \subseteq \mathbb{C}$. -/
def torusSegment (n : ℕ) (S : Set ℂ) : Set (EuclideanSpace ℂ (Fin n)) :=
  {z | productFibration n z ∈ S ∧ ∀ i j : Fin n, ‖z i‖ = ‖z j‖}
@[simp, grind =] theorem mem_torusSegment_iff (n : ℕ) (S : Set ℂ) (z : EuclideanSpace ℂ (Fin n)) :
    z ∈ torusSegment n S ↔ productFibration n z ∈ S ∧ ∀ i j : Fin n, ‖z i‖ = ‖z j‖ := Iff.rfl
@[simp] theorem torusSegment_singleton (n : ℕ) (w : ℂ) :
    torusSegment n {w} = equinormFiber n w := by ext z; simp [mem_equinormFiber_iff]
/-- Every equinorm fiber over $w \in S$ is contained in `torusSegment n S`. -/
theorem equinormFiber_subset_torusSegment {n : ℕ} {S : Set ℂ} {w : ℂ} (hw : w ∈ S) :
    equinormFiber n w ⊆ torusSegment n S := fun z hz ↦
  ⟨(mem_equinormFiber_iff n w z).mp hz |>.1 ▸ hw, (mem_equinormFiber_iff n w z).mp hz |>.2⟩
/-- Decomposition of `torusSegment n S` as the union of equinorm fibers over $w \in S$. -/
theorem torusSegment_eq_iUnion_equinormFiber (n : ℕ) (S : Set ℂ) :
    torusSegment n S = ⋃ w ∈ S, equinormFiber n w := by ext z; simp [mem_equinormFiber_iff]
/-- Invariance of `torusSegment n S` under the action of `unitaryProductOneSubgroup n`. -/
theorem torusSegment_smul_mem {n : ℕ} {S : Set ℂ} (ζ : unitaryProductOneSubgroup n)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ torusSegment n S) : ζ • z ∈ torusSegment n S := by
  refine ⟨by rw [productFibration_unitaryProductOneSubgroup_smul]; exact hz.1, fun i j ↦ ?_⟩
  change ‖((ζ : Fin n → Circle) • z) i‖ = ‖((ζ : Fin n → Circle) • z) j‖
  rw [norm_circlePi_smul_apply, norm_circlePi_smul_apply]; exact hz.2 i j

/-- The torus segment $T_\gamma$ over a curve $\gamma \colon \mathbb{R} \to \mathbb{C}$. -/
def torusSegmentPath (n : ℕ) (γ : ℝ → ℂ) : Set (EuclideanSpace ℂ (Fin n)) :=
  torusSegment n (Set.range γ)
@[simp] theorem mem_torusSegmentPath_iff (n : ℕ) (γ : ℝ → ℂ) (z : EuclideanSpace ℂ (Fin n)) :
    z ∈ torusSegmentPath n γ ↔
      productFibration n z ∈ Set.range γ ∧ ∀ i j : Fin n, ‖z i‖ = ‖z j‖ := Iff.rfl

/-- Explicit map $(t, \zeta) \mapsto \zeta \cdot (g(t), \dots, g(t))$ from a lift $g$. -/
def torusSegmentMap (n : ℕ) (g : ℝ → ℂ) (t : ℝ) (ζ : unitaryProductOneSubgroup n) :
    EuclideanSpace ℂ (Fin n) := ζ • WithLp.toLp 2 (fun _ : Fin n ↦ g t)
@[simp, grind =] theorem torusSegmentMap_apply (n : ℕ) (g : ℝ → ℂ) (t : ℝ)
    (ζ : unitaryProductOneSubgroup n) (i : Fin n) :
    torusSegmentMap n g t ζ i = ((ζ : Fin n → Circle) i : ℂ) * g t := rfl
/-- Values of `torusSegmentMap n g` lie in `torusSegmentPath n γ` whenever $g(t)^n = \gamma(t)$. -/
theorem torusSegmentMap_mem_torusSegmentPath {n : ℕ} {g γ : ℝ → ℂ}
    (hpow : ∀ t, g t ^ n = γ t) (t : ℝ) (ζ : unitaryProductOneSubgroup n) :
    torusSegmentMap n g t ζ ∈ torusSegmentPath n γ := by
  refine torusSegment_smul_mem ζ ⟨?_, fun _ _ ↦ rfl⟩
  rw [productFibration_def]; simp [Finset.prod_const, hpow t]

/-- Surjectivity of `torusSegmentMap n g` onto `torusSegmentPath n γ` when $g(t)^n = \gamma(t)$. -/
theorem range_torusSegmentMap_eq_torusSegmentPath {n : ℕ} {g γ : ℝ → ℂ}
    (hpow : ∀ t, g t ^ n = γ t) :
    Set.range (fun p : ℝ × unitaryProductOneSubgroup n ↦ torusSegmentMap n g p.1 p.2) =
      torusSegmentPath n γ := by
  ext z; refine ⟨fun ⟨⟨t, ζ⟩, h⟩ ↦ h ▸ torusSegmentMap_mem_torusSegmentPath hpow t ζ, ?_⟩
  rintro ⟨⟨t, ht⟩, heq⟩
  have hz_eq : z ∈ equinormFiber n (γ t) := ⟨ht.symm, heq⟩
  have hdiag_eq : (WithLp.toLp 2 fun _ : Fin n ↦ g t) ∈ equinormFiber n (γ t) :=
    ⟨by rw [productFibration_def]; simp [Finset.prod_const, hpow t], fun _ _ ↦ rfl⟩
  by_cases hγ : γ t = 0
  · by_cases hn : n = 0
    · subst hn; exact ⟨⟨t, 1⟩, Subsingleton.elim _ _⟩
    · have hg0 : g t = 0 := eq_zero_of_pow_eq_zero (by rw [hpow t, hγ])
      have hz0 : ∀ i : Fin n, z i = 0 := fun i ↦ norm_eq_zero.mp (eq_zero_of_pow_eq_zero
        (by simpa [hγ] using norm_pow_of_mem_equinormFiber hz_eq i))
      refine ⟨⟨t, 1⟩, ?_⟩; ext i; simp [torusSegmentMap, hg0, hz0 i]
  · obtain ⟨ζ, hζ, hsmul⟩ := exists_mem_unitaryProductOneSubgroup_smul_eq hγ hdiag_eq hz_eq
    exact ⟨⟨t, ⟨ζ, hζ⟩⟩, hsmul⟩

/-- The Lie algebra $\mathfrak{t}^{n-1} = \{c \in \mathbb{R}^n \mid \sum_i c_i = 0\}$ of
$T^{n-1}$. -/
def torusLieSubalgebra (n : ℕ) : Submodule ℝ (Fin n → ℝ) where
  carrier := {c | ∑ i : Fin n, c i = 0}
  add_mem' {a b} ha hb := by
    have ha' : ∑ i : Fin n, a i = 0 := ha; have hb' : ∑ i : Fin n, b i = 0 := hb
    change ∑ i : Fin n, (a + b) i = 0; simp [Finset.sum_add_distrib, ha', hb']
  zero_mem' := by simp
  smul_mem' r {a} ha := by
    have ha' : ∑ i : Fin n, a i = 0 := ha
    change ∑ i : Fin n, (r • a) i = 0; simp [← Finset.mul_sum, ha']
@[simp, grind =] theorem mem_torusLieSubalgebra_iff (n : ℕ) (c : Fin n → ℝ) :
    c ∈ torusLieSubalgebra n ↔ ∑ i : Fin n, c i = 0 := Iff.rfl
/-- Dimension of `torusLieSubalgebra n` for $n \ge 1$. -/
theorem finrank_torusLieSubalgebra {n : ℕ} (hn : 1 ≤ n) :
    Module.finrank ℝ (torusLieSubalgebra n) = n - 1 := by
  let sumLM : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun c ↦ ∑ i : Fin n, c i, map_add' := fun _ _ ↦ Finset.sum_add_distrib,
      map_smul' := fun r c ↦ by simp [Finset.mul_sum] }
  have hker : torusLieSubalgebra n = LinearMap.ker sumLM := by ext c; rfl
  have hsurj : LinearMap.range sumLM = ⊤ := Submodule.eq_top_iff'.mpr fun r ↦
    ⟨fun i ↦ if i = ⟨0, hn⟩ then r else 0, by simp [sumLM]⟩
  have hrk := LinearMap.finrank_range_add_finrank_ker sumLM
  rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_fin_fun, ← hker] at hrk; omega

/-- Infinitesimal generator $(c_k i z_k)_{k=1}^n$ of the $(S^1)^n$-action on $\mathbb{C}^n$. -/
def torusInfinitesimalGen (n : ℕ) (z : EuclideanSpace ℂ (Fin n)) (c : Fin n → ℝ) :
    EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 fun k : Fin n ↦ ((c k : ℂ) * Complex.I) * z k
@[simp, grind =] theorem torusInfinitesimalGen_apply (n : ℕ) (z : EuclideanSpace ℂ (Fin n))
    (c : Fin n → ℝ) (k : Fin n) : torusInfinitesimalGen n z c k = ((c k : ℂ) * Complex.I) * z k :=
  rfl
/-- `torusInfinitesimalGen n z` as a real linear map. -/
def torusInfinitesimalGenLM (n : ℕ) (z : EuclideanSpace ℂ (Fin n)) :
    (Fin n → ℝ) →ₗ[ℝ] EuclideanSpace ℂ (Fin n) where
  toFun := torusInfinitesimalGen n z
  map_add' c₁ c₂ := by
    ext k; simp only [torusInfinitesimalGen_apply, Pi.add_apply, PiLp.add_apply, Complex.ofReal_add]
    ring
  map_smul' a c := by
    ext k; simp only [torusInfinitesimalGen_apply, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul,
      Complex.real_smul, Complex.ofReal_mul, RingHom.id_apply]; ring
@[simp] theorem torusInfinitesimalGenLM_apply (n : ℕ) (z : EuclideanSpace ℂ (Fin n))
    (c : Fin n → ℝ) : torusInfinitesimalGenLM n z c = torusInfinitesimalGen n z c := rfl

/-- Exponential map from `torusLieSubalgebra n` lands in `unitaryProductOneSubgroup n`. -/
theorem circleExp_mem_unitaryProductOneSubgroup {n : ℕ} {c : Fin n → ℝ}
    (hc : c ∈ torusLieSubalgebra n) :
    (fun k : Fin n ↦ Circle.exp (c k)) ∈ unitaryProductOneSubgroup n := by
  rw [mem_unitaryProductOneSubgroup_iff]; simp only [Circle.coe_exp, ← Complex.exp_sum]
  have hc0 : (∑ k : Fin n, (c k : ℂ)) = 0 := by
    exact_mod_cast (mem_torusLieSubalgebra_iff n c).mp hc
  rw [← Finset.sum_mul, hc0, zero_mul, Complex.exp_zero]

/-- Vertical tangent subspace $V_z^{\mathrm{tor}} \le \mathbb{C}^n$ generated by $T^{n-1}$. -/
def torusVerticalTangent (n : ℕ) (z : EuclideanSpace ℂ (Fin n)) :
    Submodule ℝ (EuclideanSpace ℂ (Fin n)) :=
  Submodule.map (torusInfinitesimalGenLM n z) (torusLieSubalgebra n)
@[simp, grind =] theorem mem_torusVerticalTangent_iff (n : ℕ) (z v : EuclideanSpace ℂ (Fin n)) :
    v ∈ torusVerticalTangent n z ↔
      ∃ c ∈ torusLieSubalgebra n, torusInfinitesimalGen n z c = v := Iff.rfl

/-- Inclusion of `torusVerticalTangent n z` into `productVerticalSubspace n z`. -/
theorem torusVerticalTangent_le_productVerticalSubspace (n : ℕ) (z : EuclideanSpace ℂ (Fin n)) :
    torusVerticalTangent n z ≤ productVerticalSubspace n z := by
  rintro _ ⟨c, hc, rfl⟩
  rw [mem_productVerticalSubspace_iff_fderiv_complex, fderiv_productFibration_apply]
  have hsum : (∑ k : Fin n, ((torusInfinitesimalGenLM n z c) k) *
      ∏ j ∈ Finset.univ.erase k, z j) =
      (∑ k : Fin n, ((c k : ℂ) * Complex.I) * productFibration n z) :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [torusInfinitesimalGenLM_apply, torusInfinitesimalGen_apply, mul_assoc,
        Finset.mul_prod_erase Finset.univ z (Finset.mem_univ k), productFibration_def]
  have hc0 : (∑ k : Fin n, (c k : ℂ)) = 0 := by
    exact_mod_cast (mem_torusLieSubalgebra_iff n c).mp hc
  rw [hsum, ← Finset.sum_mul, ← Finset.sum_mul, hc0, zero_mul, zero_mul]

/-- Symplectic isotropy of `torusVerticalTangent n z`. -/
theorem isIsotropic_torusVerticalTangent (n : ℕ) (z : EuclideanSpace ℂ (Fin n)) :
    (stdComplexEuclideanSymplecticForm n).IsIsotropic (torusVerticalTangent n z) := by
  rw [SymplecticForm.isIsotropic_iff]; rintro _ ⟨c₁, _, rfl⟩ _ ⟨c₂, _, rfl⟩
  rw [stdComplexEuclideanSymplecticForm_eq_im_inner, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct]
  have hre : (∑ k : Fin n, ((torusInfinitesimalGenLM n z c₂) k) *
      star ((torusInfinitesimalGenLM n z c₁) k)) =
      ((∑ k : Fin n, c₁ k * c₂ k * ‖z k‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [torusInfinitesimalGenLM_apply, torusInfinitesimalGen_apply, RCLike.star_def,
      map_mul, Complex.conj_ofReal, Complex.conj_I]
    have hzz : z k * conj (z k) = ((‖z k‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj', Complex.ofReal_pow]
    calc (((c₂ k : ℂ) * Complex.I) * z k) * ((c₁ k : ℂ) * -Complex.I * conj (z k))
        = (c₁ k : ℂ) * (c₂ k : ℂ) * (-Complex.I * Complex.I) * (z k * conj (z k)) := by ring
      _ = ((c₁ k * c₂ k * ‖z k‖ ^ 2 : ℝ) : ℂ) := by
          rw [neg_mul, Complex.I_mul_I, neg_neg, hzz]; push_cast; ring
  change (∑ k : Fin n, ((torusInfinitesimalGenLM n z c₂) k) *
      star ((torusInfinitesimalGenLM n z c₁) k)).im = 0
  rw [hre, Complex.ofReal_im]

/-- Injectivity of `torusInfinitesimalGenLM n z` away from $\pi_m^{-1}(0)$. -/
theorem injective_torusInfinitesimalGenLM {n : ℕ} {z : EuclideanSpace ℂ (Fin n)}
    (hz : productFibration n z ≠ 0) : Function.Injective (torusInfinitesimalGenLM n z) := by
  rw [injective_iff_map_eq_zero]; intro c hc; ext k
  have hk_ne : z k ≠ 0 := fun h ↦ hz (Finset.prod_eq_zero (Finset.mem_univ k) h)
  have hck := congrArg (fun u : EuclideanSpace ℂ (Fin n) ↦ u k) hc
  simp only [torusInfinitesimalGenLM_apply, torusInfinitesimalGen_apply, PiLp.zero_apply,
    mul_eq_zero, Complex.I_ne_zero, or_false, Complex.ofReal_eq_zero] at hck
  exact hck.resolve_right hk_ne
/-- Dimension of `torusVerticalTangent n z` away from $\pi_m^{-1}(0)$ ($n \ge 1$). -/
theorem finrank_torusVerticalTangent {n : ℕ} (hn : 1 ≤ n) {z : EuclideanSpace ℂ (Fin n)}
    (hz : productFibration n z ≠ 0) : Module.finrank ℝ (torusVerticalTangent n z) = n - 1 := by
  rw [torusVerticalTangent, LinearEquiv.finrank_eq
    (Submodule.equivMapOfInjective (torusInfinitesimalGenLM n z)
      (injective_torusInfinitesimalGenLM hz) (torusLieSubalgebra n)).symm,
    finrank_torusLieSubalgebra hn]

/-- Tangent space model $(\mathbb{R} \cdot u) \sqcup V_z^{\mathrm{tor}}$ of a torus segment. -/
def torusSegmentTangent (n : ℕ) (z u : EuclideanSpace ℂ (Fin n)) :
    Submodule ℝ (EuclideanSpace ℂ (Fin n)) := (ℝ ∙ u) ⊔ torusVerticalTangent n z
theorem torusSegmentTangent_def (n : ℕ) (z u : EuclideanSpace ℂ (Fin n)) :
    torusSegmentTangent n z u = (ℝ ∙ u) ⊔ torusVerticalTangent n z := rfl

/-- Symplectic isotropy of `torusSegmentTangent n z u` for $u \in H_z$ away from $\pi_m^{-1}(0)$. -/
theorem isIsotropic_torusSegmentTangent {n : ℕ} {z u : EuclideanSpace ℂ (Fin n)}
    (hz : productFibration n z ≠ 0) (hu : u ∈ productHorizontalSubspace n z) :
    (stdComplexEuclideanSymplecticForm n).IsIsotropic (torusSegmentTangent n z u) := by
  rw [SymplecticForm.isIsotropic_iff]; intro x₁ hx₁ x₂ hx₂
  rw [torusSegmentTangent, Submodule.mem_sup] at hx₁ hx₂
  obtain ⟨_, ha₁, v₁, hv₁, rfl⟩ := hx₁; obtain ⟨_, ha₂, v₂, hv₂, rfl⟩ := hx₂
  obtain ⟨r₁, rfl⟩ := Submodule.mem_span_singleton.mp ha₁
  obtain ⟨r₂, rfl⟩ := Submodule.mem_span_singleton.mp ha₂
  have h1 : stdComplexEuclideanSymplecticForm n (r₁ • u) (r₂ • u) = 0 := by
    rw [stdComplexEuclideanSymplecticForm_apply, smul_comm Complex.I r₁ u,
      realInnerC_real_smul_left, realInnerC_real_smul_right, realInnerC_I_smul_self,
      mul_zero, mul_zero]
  have h2 : stdComplexEuclideanSymplecticForm n (r₁ • u) v₂ = 0 := by
    rw [stdComplexEuclideanSymplecticForm_apply, smul_comm Complex.I r₁ u,
      realInnerC_real_smul_left, ← stdComplexEuclideanSymplecticForm_apply,
      stdComplexEuclideanSymplecticForm_eq_zero_of_mem_horizontal_of_mem_vertical hz hu
        (torusVerticalTangent_le_productVerticalSubspace n z hv₂), mul_zero]
  have h3 : stdComplexEuclideanSymplecticForm n v₁ (r₂ • u) = 0 := by
    rw [← (stdComplexEuclideanSymplecticForm n).neg_eq, stdComplexEuclideanSymplecticForm_apply,
      smul_comm Complex.I r₂ u, realInnerC_real_smul_left,
      ← stdComplexEuclideanSymplecticForm_apply,
      stdComplexEuclideanSymplecticForm_eq_zero_of_mem_horizontal_of_mem_vertical hz hu
        (torusVerticalTangent_le_productVerticalSubspace n z hv₁), mul_zero, neg_zero]
  have h4 :=
    (SymplecticForm.isIsotropic_iff.mp (isIsotropic_torusVerticalTangent n z)) v₁ hv₁ v₂ hv₂
  rw [stdComplexEuclideanSymplecticForm_apply, smul_add, realInnerC_add_left,
    realInnerC_add_right, realInnerC_add_right]
  change (stdComplexEuclideanSymplecticForm n (r₁ • u) (r₂ • u) +
      stdComplexEuclideanSymplecticForm n (r₁ • u) v₂) +
      (stdComplexEuclideanSymplecticForm n v₁ (r₂ • u) +
        stdComplexEuclideanSymplecticForm n v₁ v₂) = 0
  rw [h1, h2, h3, h4]; ring

/-- **Lagrangian tangent-space theorem**: for $n \ge 1$, $z \notin \pi_m^{-1}(0)$, and
$u \in H_z \setminus \{0\}$, `torusSegmentTangent n z u` is Lagrangian. -/
theorem isLagrangian_torusSegmentTangent {n : ℕ} (hn : 1 ≤ n)
    {z u : EuclideanSpace ℂ (Fin n)} (hz : productFibration n z ≠ 0)
    (hu : u ∈ productHorizontalSubspace n z) (hu0 : u ≠ 0) :
    (stdComplexEuclideanSymplecticForm n).IsLagrangian (torusSegmentTangent n z u) := by
  have hcomp := isCompl_productVerticalSubspace_productHorizontalSubspace hn hz
  have hdisj : Disjoint (ℝ ∙ u) (torusVerticalTangent n z) :=
    hcomp.disjoint.symm.mono (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu))
      (torusVerticalTangent_le_productVerticalSubspace n z)
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq (ℝ ∙ u) (torusVerticalTangent n z)
  rw [hdisj.eq_bot, finrank_bot, add_zero, finrank_span_singleton hu0,
    finrank_torusVerticalTangent hn hz] at hmod
  have hdim : 2 * Module.finrank ℝ (torusSegmentTangent n z u) =
      Module.finrank ℝ (EuclideanSpace ℂ (Fin n)) := by
    rw [torusSegmentTangent, hmod, finrank_euclideanSpace_complex_aux]; omega
  exact (isIsotropic_torusSegmentTangent hz hu).isLagrangian_of_finrank hdim

/-- Equivariance of `productHorizontalVec` under coordinatewise $(S^1)^n$-multiplication. -/
theorem productHorizontalVec_circlePi_smul {n : ℕ} (ζ : Fin n → Circle)
    (z : EuclideanSpace ℂ (Fin n)) :
    productHorizontalVec n (ζ • z) = ζ • productHorizontalVec n z := by
  ext i; rw [productHorizontalVec_apply, circlePi_smul_apply, circlePi_smul_apply,
    productHorizontalVec_apply, star_mul', mul_inv_rev,
    RCLike.star_def, ← Circle.coe_inv_eq_conj, Circle.coe_inv, inv_inv, mul_comm]
/-- Equivariance of `productHorizontalSubspace` under coordinatewise $(S^1)^n$-multiplication. -/
theorem circlePi_smul_mem_productHorizontalSubspace {n : ℕ} (ζ : Fin n → Circle)
    {z u : EuclideanSpace ℂ (Fin n)} (hu : u ∈ productHorizontalSubspace n z) :
    ζ • u ∈ productHorizontalSubspace n (ζ • z) := by
  obtain ⟨c, rfl⟩ := (mem_productHorizontalSubspace_iff z u).mp hu
  rw [show ζ • (c • productHorizontalVec n z) = c • (ζ • productHorizontalVec n z) by
    ext i; simp [circlePi_smul_apply, smul_eq_mul]; ring, ← productHorizontalVec_circlePi_smul]
  exact smul_productHorizontalVec_mem_productHorizontalSubspace _ c

/-- Along any regular $n$-th root lift $g(t)^n = \gamma(t)$ ($\gamma(t) \neq 0$,
$\gamma'(t) \neq 0$), the lifted velocity is nonzero horizontal and `torusSegmentTangent` is
Lagrangian. -/
theorem isLagrangian_torusSegmentTangent_of_nthRoot {n : ℕ} (hn : 1 ≤ n) {g γ : ℝ → ℂ} {t : ℝ}
    (hg : DifferentiableAt ℝ g t) (hpow : (fun s ↦ g s ^ n) =ᶠ[𝓝 t] γ)
    (hγ : γ t ≠ 0) (hγ' : deriv γ t ≠ 0) (ζ : unitaryProductOneSubgroup n) :
    let z := torusSegmentMap n g t ζ
    let u : EuclideanSpace ℂ (Fin n) :=
      (ζ : Fin n → Circle) • WithLp.toLp 2 fun _ : Fin n ↦ deriv g t
    u ∈ productHorizontalSubspace n z ∧ u ≠ 0 ∧
      (stdComplexEuclideanSymplecticForm n).IsLagrangian (torusSegmentTangent n z u) := by
  intro z u
  let z₀ : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 fun _ : Fin n ↦ g t
  let u₀ : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 fun _ : Fin n ↦ deriv g t
  have hg_ne : g t ≠ 0 := fun h0 ↦ hγ (by simpa [h0, zero_pow (by omega : n ≠ 0)] using
    hpow.eq_of_nhds.symm)
  have hderiv_γ : HasDerivAt γ (n * g t ^ (n - 1) * deriv g t) t :=
    ((hg.hasDerivAt.pow n).congr_deriv (by ring)).congr_of_eventuallyEq hpow.symm
  have hg'_ne : deriv g t ≠ 0 := fun h0 ↦ hγ' (by simpa [h0] using hderiv_γ.deriv)
  have hu₀_mem : u₀ ∈ productHorizontalSubspace n z₀ := by
    rw [mem_productHorizontalSubspace_iff]; refine ⟨deriv g t * star (g t), ?_⟩
    ext i; simp only [u₀, z₀, PiLp.smul_apply, smul_eq_mul, productHorizontalVec_apply]
    rw [mul_assoc, mul_inv_cancel₀ (star_ne_zero.mpr hg_ne), mul_one]
  have hu_mem := circlePi_smul_mem_productHorizontalSubspace (ζ : Fin n → Circle) hu₀_mem
  have hu_ne : u ≠ 0 := fun h0 ↦ by
    have hnorm := congrArg norm h0; rw [norm_circlePi_smul, norm_zero] at hnorm
    exact hg'_ne (congrArg (fun w : EuclideanSpace ℂ (Fin n) ↦ w ⟨0, hn⟩) (norm_eq_zero.mp hnorm))
  have hz_ne : productFibration n z ≠ 0 := by
    rw [show z = ζ • z₀ from rfl, productFibration_unitaryProductOneSubgroup_smul,
      productFibration_def]; simp [z₀, Finset.prod_const, hpow.eq_of_nhds, hγ]
  exact ⟨hu_mem, hu_ne, isLagrangian_torusSegmentTangent hn hz_ne hu_mem hu_ne⟩

/-- Smooth parametrization of `torusSegmentPath n γ` on $\mathbb{R} \times \mathfrak{t}^{n-1}$. -/
def torusSegmentParam (n : ℕ) (g : ℝ → ℂ) (ζ₀ : unitaryProductOneSubgroup n)
    (p : ℝ × torusLieSubalgebra n) : EuclideanSpace ℂ (Fin n) :=
  (fun k : Fin n ↦ Circle.exp (p.2.1 k)) • (ζ₀ • WithLp.toLp 2 (fun _ : Fin n ↦ g p.1))
private lemma torusSegmentParam_eq_map {n : ℕ} (g : ℝ → ℂ) (ζ₀ : unitaryProductOneSubgroup n)
    (p : ℝ × torusLieSubalgebra n) :
    torusSegmentParam n g ζ₀ p = torusSegmentMap n g p.1
      ⟨fun k ↦ Circle.exp (p.2.1 k) * (ζ₀ : Fin n → Circle) k,
        mul_mem (circleExp_mem_unitaryProductOneSubgroup p.2.2) ζ₀.2⟩ := by
  ext k; change (Circle.exp (p.2.1 k) : ℂ) * (((ζ₀ : Fin n → Circle) k : ℂ) * g p.1) =
    ((Circle.exp (p.2.1 k) * (ζ₀ : Fin n → Circle) k : Circle) : ℂ) * g p.1
  rw [Circle.coe_mul, mul_assoc]
/-- `torusSegmentParam n g ζ₀` lands in `torusSegmentPath n γ` whenever $g(t)^n = \gamma(t)$. -/
theorem torusSegmentParam_mem_torusSegmentPath {n : ℕ} {g γ : ℝ → ℂ}
    (hpow : ∀ t, g t ^ n = γ t) (ζ₀ : unitaryProductOneSubgroup n)
    (p : ℝ × torusLieSubalgebra n) :
    torusSegmentParam n g ζ₀ p ∈ torusSegmentPath n γ := by
  rw [torusSegmentParam_eq_map]; exact torusSegmentMap_mem_torusSegmentPath hpow p.1 _

private lemma contDiff_torusSegmentParam {n : ℕ} {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g)
    (ζ₀ : unitaryProductOneSubgroup n) : ContDiff ℝ ∞ (torusSegmentParam n g ζ₀) :=
  (WithLp.linearEquiv 2 ℝ (Fin n → ℂ)).symm.toContinuousLinearEquiv.contDiff.comp
    (contDiff_pi.mpr fun k ↦ (contDiff_circleExp_linear
      (((ContinuousLinearMap.proj k).comp (Submodule.subtypeL (torusLieSubalgebra n))).comp
        (ContinuousLinearMap.snd ℝ ℝ (torusLieSubalgebra n)))).mul
      (contDiff_const.mul (hg.comp contDiff_fst)))

private lemma hasFDerivAt_torusSegmentParam_aux {n : ℕ} {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g)
    (ζ₀ : unitaryProductOneSubgroup n) (p : ℝ × torusLieSubalgebra n) :
    HasFDerivAt (torusSegmentParam n g ζ₀)
      (ContinuousLinearMap.smulRight (ContinuousLinearMap.fst ℝ ℝ (torusLieSubalgebra n))
          ((fun k ↦ Circle.exp (p.2.1 k) * (ζ₀ : Fin n → Circle) k) •
            WithLp.toLp 2 (fun _ : Fin n ↦ deriv g p.1)) +
        ((torusInfinitesimalGenLM n (torusSegmentParam n g ζ₀ p)).toContinuousLinearMap.comp
          (Submodule.subtypeL (torusLieSubalgebra n))).comp
          (ContinuousLinearMap.snd ℝ ℝ (torusLieSubalgebra n))) p := by
  let ζ : Fin n → Circle := fun k ↦ Circle.exp (p.2.1 k) * (ζ₀ : Fin n → Circle) k
  let u : EuclideanSpace ℂ (Fin n) := ζ • WithLp.toLp 2 (fun _ : Fin n ↦ deriv g p.1)
  let z : EuclideanSpace ℂ (Fin n) := torusSegmentParam n g ζ₀ p
  have hcoord : ∀ k : Fin n, HasFDerivAt
      (fun q : ℝ × torusLieSubalgebra n ↦
        (Circle.exp (q.2.1 k) : ℂ) * (((ζ₀ : Fin n → Circle) k : ℂ) * g q.1))
      ((ContinuousLinearMap.fst ℝ ℝ (torusLieSubalgebra n)).smulRight ((ζ k : ℂ) * deriv g p.1) +
        (((ContinuousLinearMap.proj k).comp (Submodule.subtypeL (torusLieSubalgebra n))).comp
          (ContinuousLinearMap.snd ℝ ℝ (torusLieSubalgebra n))).smulRight (Complex.I * z k)) p := by
    intro k
    let Lk := ((ContinuousLinearMap.proj k).comp (Submodule.subtypeL (torusLieSubalgebra n))).comp
      (ContinuousLinearMap.snd ℝ ℝ (torusLieSubalgebra n))
    have hg_fd : HasFDerivAt
        (fun q : ℝ × torusLieSubalgebra n ↦ ((ζ₀ : Fin n → Circle) k : ℂ) * g q.1)
        ((ContinuousLinearMap.fst ℝ ℝ (torusLieSubalgebra n)).smulRight
          (((ζ₀ : Fin n → Circle) k : ℂ) * deriv g p.1)) p :=
      ((((hg.differentiable (by simp) p.1).hasDerivAt.hasFDerivAt).comp p
        (ContinuousLinearMap.fst ℝ ℝ (torusLieSubalgebra n)).hasFDerivAt).const_mul
          (((ζ₀ : Fin n → Circle) k : ℂ))).congr_fderiv (ContinuousLinearMap.ext fun q ↦ by
            simp [ContinuousLinearMap.smulRight_apply, Complex.real_smul]; ring)
    refine ((hasFDerivAt_circleExp_linear Lk p).mul hg_fd).congr_fderiv
      (ContinuousLinearMap.ext fun q ↦ ?_)
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, Submodule.coe_subtypeL, Submodule.coe_subtype,
      Lk, Complex.ofRealCLM_apply, smul_eq_mul, Complex.real_smul]
    have hz_k : z k = (Circle.exp (p.2.1 k) : ℂ) * (((ζ₀ : Fin n → Circle) k : ℂ) * g p.1) := rfl
    have hζ_k : (ζ k : ℂ) = (Circle.exp (p.2.1 k) : ℂ) * ((ζ₀ : Fin n → Circle) k : ℂ) := rfl
    rw [hz_k, hζ_k]; ring
  refine ((WithLp.linearEquiv 2 ℝ (Fin n → ℂ)).symm.toContinuousLinearMap.hasFDerivAt.comp
    p (hasFDerivAt_pi.mpr hcoord)).congr_fderiv (ContinuousLinearMap.ext fun q ↦ ?_)
  ext k; change (q.1 : ℂ) * ((ζ k : ℂ) * deriv g p.1) + (q.2.1 k : ℂ) * (Complex.I * z k) =
    q.1 • u k + ((q.2.1 k : ℂ) * Complex.I) * z k
  have hu_k : u k = (ζ k : ℂ) * deriv g p.1 := rfl; rw [hu_k, Complex.real_smul]; ring

/-- **Lagrangian immersion theorem for `torusSegmentParam`** over a regular smooth curve. -/
theorem isLagrangianImmersion_torusSegmentParam {n : ℕ} (hn : 1 ≤ n) {g γ : ℝ → ℂ}
    (hg : ContDiff ℝ ∞ g) (hpow : ∀ t, g t ^ n = γ t) (hγ : ∀ t, γ t ≠ 0)
    (hγ' : ∀ t, deriv γ t ≠ 0) (ζ₀ : unitaryProductOneSubgroup n) :
    (stdComplexEuclideanSymplecticForm n).isNondegenerate_constSmooth.IsLagrangianImmersion
      𝓘(ℝ, ℝ × torusLieSubalgebra n) (torusSegmentParam n g ζ₀) := by
  have hcont : ContMDiff 𝓘(ℝ, ℝ × torusLieSubalgebra n) 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) ∞
      (torusSegmentParam n g ζ₀) := (contDiff_torusSegmentParam hg ζ₀).contMDiff
  have hz_ne_at : ∀ p : ℝ × torusLieSubalgebra n,
      productFibration n (torusSegmentParam n g ζ₀ p) ≠ 0 := fun p ↦ by
    rw [torusSegmentParam_eq_map g ζ₀ p, torusSegmentMap,
      productFibration_unitaryProductOneSubgroup_smul, productFibration_def]
    simp [Finset.prod_const, hpow p.1, hγ p.1]
  have hlag_at := fun p : ℝ × torusLieSubalgebra n ↦ isLagrangian_torusSegmentTangent_of_nthRoot hn
    (hg.differentiable (by simp) p.1) (Filter.Eventually.of_forall hpow) (hγ p.1) (hγ' p.1)
    ⟨_, mul_mem (circleExp_mem_unitaryProductOneSubgroup p.2.2) ζ₀.2⟩
  have hinj : ∀ p : ℝ × torusLieSubalgebra n,
      Function.Injective (mfderiv 𝓘(ℝ, ℝ × torusLieSubalgebra n)
        𝓘(ℝ, EuclideanSpace ℂ (Fin n)) (torusSegmentParam n g ζ₀) p) := fun p ↦ by
    have hfd := hasFDerivAt_torusSegmentParam_aux hg ζ₀ p
    have hlag := hlag_at p; have hz_eq := torusSegmentParam_eq_map g ζ₀ p
    have hcomp := isCompl_productVerticalSubspace_productHorizontalSubspace hn (hz_ne_at p)
    rw [injective_iff_map_eq_zero]; intro q h0
    have hmf : mfderiv 𝓘(ℝ, ℝ × torusLieSubalgebra n) 𝓘(ℝ, EuclideanSpace ℂ (Fin n))
        (torusSegmentParam n g ζ₀) p q =
        fderiv ℝ (torusSegmentParam n g ζ₀) p q := by rw [mfderiv_eq_fderiv]; rfl
    rw [hmf, hfd.fderiv] at h0
    let u : EuclideanSpace ℂ (Fin n) :=
      (fun k ↦ Circle.exp (p.2.1 k) * (ζ₀ : Fin n → Circle) k) •
        WithLp.toLp 2 (fun _ : Fin n ↦ deriv g p.1)
    have h0' : q.1 • u + torusInfinitesimalGen n (torusSegmentParam n g ζ₀ p) q.2.1 = 0 := h0
    have hmem_both : q.1 • u ∈
        productHorizontalSubspace n (torusSegmentParam n g ζ₀ p) ⊓
          productVerticalSubspace n (torusSegmentParam n g ζ₀ p) :=
      ⟨Submodule.smul_mem _ q.1 (hz_eq ▸ hlag.1),
        (eq_neg_of_add_eq_zero_left h0') ▸ Submodule.neg_mem _
          (torusVerticalTangent_le_productVerticalSubspace n _ ⟨q.2.1, q.2.2, rfl⟩)⟩
    rw [inf_comm, hcomp.disjoint.eq_bot, Submodule.mem_bot, smul_eq_zero] at hmem_both
    have hdt : q.1 = 0 := hmem_both.resolve_right hlag.2.1
    rw [hdt, zero_smul, zero_add] at h0'
    exact Prod.ext hdt (Subtype.ext
      (injective_torusInfinitesimalGenLM (hz_ne_at p) (h0'.trans (map_zero _).symm)))
  have hiso : (stdComplexEuclideanSymplecticForm n).isNondegenerate_constSmooth.IsIsotropicMap
      𝓘(ℝ, ℝ × torusLieSubalgebra n) (torusSegmentParam n g ζ₀) := by
    rw [SmoothTwoForm.IsNondegenerate.isIsotropicMap_iff]; intro p v w
    rw [(stdComplexEuclideanSymplecticForm n).eval₂_constSmooth_mfderiv_eq]
    have hfd := hasFDerivAt_torusSegmentParam_aux hg ζ₀ p
    have hlag := hlag_at p; have hz_eq := torusSegmentParam_eq_map g ζ₀ p
    have hmem : ∀ q : TangentSpace 𝓘(ℝ, ℝ × torusLieSubalgebra n) p,
        mvfderiv 𝓘(ℝ, ℝ × torusLieSubalgebra n) (torusSegmentParam n g ζ₀) p q ∈
          torusSegmentTangent n (torusSegmentParam n g ζ₀ p)
            ((fun k ↦ Circle.exp (p.2.1 k) * (ζ₀ : Fin n → Circle) k) •
              WithLp.toLp 2 (fun _ : Fin n ↦ deriv g p.1)) := fun q ↦ by
      have hmv : mvfderiv 𝓘(ℝ, ℝ × torusLieSubalgebra n) (torusSegmentParam n g ζ₀) p q =
          fderiv ℝ (torusSegmentParam n g ζ₀) p q := by
        rw [mvfderiv_apply_eq_mfderiv_apply, mfderiv_eq_fderiv]; rfl
      rw [hmv, hfd.fderiv]; let q' : ℝ × torusLieSubalgebra n := q
      exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.smul_mem _ q'.1
        (Submodule.mem_span_singleton_self _))) (Submodule.mem_sup_right ⟨q'.2.1, q'.2.2, rfl⟩)
    exact (SymplecticForm.isIsotropic_iff.mp
      (isIsotropic_torusSegmentTangent (hz_ne_at p) (hz_eq ▸ hlag.1))) _ (hmem v) _ (hmem w)
  have hdim : 2 * Module.finrank ℝ (ℝ × torusLieSubalgebra n) =
      Module.finrank ℝ (EuclideanSpace ℂ (Fin n)) := by
    rw [Module.finrank_prod, Module.finrank_self, finrank_torusLieSubalgebra hn,
      finrank_euclideanSpace_complex_aux]; omega
  exact SmoothTwoForm.IsNondegenerate.isLagrangianImmersion_iff.mpr
    ⟨hcont.isImmersion_of_injective_mfderiv (by simp) hinj,
      hiso.isLagrangianMap_of_finrank hinj hdim⟩
end TorusSegment

/-! ### 3. Vanishing of $\lambda_0$ on Fibers and Exactness of $T_\gamma$ -/
section Exactness

/-- **Fiber-curve vanishing of $\lambda_0$**: every differentiable curve in a single equinorm fiber
$F_{\mathrm{eq}}(w)$ satisfies $\lambda_0(c(t))(c'(t)) = 0$ pointwise. -/
theorem radialPrimitive_deriv_eq_zero_of_mem_equinormFiber {n : ℕ} {w : ℂ}
    {c : ℝ → EuclideanSpace ℂ (Fin n)} {t : ℝ} (hc : DifferentiableAt ℝ c t)
    (hmem : ∀ s, c s ∈ equinormFiber n w) :
    (stdComplexEuclideanSymplecticForm n).radialPrimitive.1 (c t) ![deriv c t] = 0 := by
  by_cases hn : n = 0
  · subst hn
    refine (radialPrimitive_stdComplexEuclideanSymplecticForm_apply (c t) (deriv c t)).trans ?_
    rw [realInnerC_eq_sum]; simp
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    by_cases hw : w = 0
    · have hc0 : c t = 0 := by
        ext i; exact norm_eq_zero.mp (eq_zero_of_pow_eq_zero
          (by simpa [hw] using norm_pow_of_mem_equinormFiber (hmem t) i))
      refine (radialPrimitive_stdComplexEuclideanSymplecticForm_apply (c t) (deriv c t)).trans ?_
      rw [hc0, smul_zero, realInnerC_zero_left, mul_zero]
    · have hcomp := (differentiable_real_productFibration n (c t)).hasFDerivAt.comp_hasDerivAt t
        hc.hasDerivAt
      rw [show productFibration n ∘ c = fun _ ↦ w from funext fun s ↦ (hmem s).1] at hcomp
      have heq := radialPrimitive_stdComplexEuclideanSymplecticForm_eq_powerRadialForm hn1
        ((hmem t).1 ▸ hw) (hmem t).2 (deriv c t)
      rwa [hcomp.unique (hasDerivAt_const t w), powerRadialForm_zero_right] at heq

/-- Integral of $\lambda_0$ along any curve lying in a single equinorm fiber vanishes. -/
theorem intervalIntegral_radialPrimitive_eq_zero_of_mem_equinormFiber {n : ℕ} {w : ℂ}
    {c : ℝ → EuclideanSpace ℂ (Fin n)} (hc : Differentiable ℝ c)
    (hmem : ∀ s, c s ∈ equinormFiber n w) (a b : ℝ) :
    ∫ t in a..b,
      (stdComplexEuclideanSymplecticForm n).radialPrimitive.1 (c t) ![deriv c t] = 0 := by
  simp_rw [fun t ↦ radialPrimitive_deriv_eq_zero_of_mem_equinormFiber (hc t) hmem]; simp

/-- Pointwise evaluation of $\lambda_0(c(t))(c'(t))$ along any differentiable equinorm curve
avoiding $\pi_m^{-1}(0)$. -/
theorem radialPrimitive_deriv_of_equinorm {n : ℕ} (hn : 1 ≤ n)
    {c : ℝ → EuclideanSpace ℂ (Fin n)} {t : ℝ} (hc : DifferentiableAt ℝ c t)
    (hz : productFibration n (c t) ≠ 0) (heq : ∀ i j : Fin n, ‖c t i‖ = ‖c t j‖) :
    (stdComplexEuclideanSymplecticForm n).radialPrimitive.1 (c t) ![deriv c t] =
      powerRadialForm n (productFibration n (c t)) (deriv (productFibration n ∘ c) t) := by
  rw [((differentiable_real_productFibration n (c t)).hasFDerivAt.comp_hasDerivAt t
    hc.hasDerivAt).deriv]
  exact radialPrimitive_stdComplexEuclideanSymplecticForm_eq_powerRadialForm hn hz heq (deriv c t)

/-- **Reduction of $\int \lambda_0$ on torus-segment lifts**: along any equinorm lift $c$ of
$\gamma(t) \neq 0$, $\int_a^b \lambda_0(c(t))(c'(t))\,dt =
\int_a^b \lambda_n(\gamma(t))(\gamma'(t))\,dt$, independently of the fiber path in $T^{n-1}$. -/
theorem intervalIntegral_radialPrimitive_torusSegment_lift {n : ℕ} (hn : 1 ≤ n) {γ : ℝ → ℂ}
    {c : ℝ → EuclideanSpace ℂ (Fin n)} (hc : Differentiable ℝ c)
    (hproj : ∀ t, productFibration n (c t) = γ t)
    (heq : ∀ t i j, ‖c t i‖ = ‖c t j‖) (hγ : ∀ t, γ t ≠ 0) (a b : ℝ) :
    ∫ t in a..b, (stdComplexEuclideanSymplecticForm n).radialPrimitive.1 (c t) ![deriv c t] =
      ∫ t in a..b, powerRadialForm n (γ t) (deriv γ t) := by
  have hpt : ∀ t, (stdComplexEuclideanSymplecticForm n).radialPrimitive.1 (c t) ![deriv c t] =
      powerRadialForm n (γ t) (deriv γ t) := fun t ↦ by
    rw [radialPrimitive_deriv_of_equinorm hn (hc t) (hproj t ▸ hγ t) (heq t), hproj t,
      show productFibration n ∘ c = γ from funext hproj]
  simp_rw [hpt]

/-- **Action / Hamiltonian-isotopy reduction criterion**: equality of base $\lambda_n$-integrals
implies equality of $\lambda_0$-action integrals along arbitrary torus-segment lifts. -/
theorem eq_intervalIntegral_radialPrimitive_of_eq_powerRadialForm {n : ℕ} (hn : 1 ≤ n)
    {γ₁ γ₂ : ℝ → ℂ} {c₁ c₂ : ℝ → EuclideanSpace ℂ (Fin n)}
    (hc₁ : Differentiable ℝ c₁) (hc₂ : Differentiable ℝ c₂)
    (hproj₁ : ∀ t, productFibration n (c₁ t) = γ₁ t)
    (hproj₂ : ∀ t, productFibration n (c₂ t) = γ₂ t)
    (heq₁ : ∀ t i j, ‖c₁ t i‖ = ‖c₁ t j‖) (heq₂ : ∀ t i j, ‖c₂ t i‖ = ‖c₂ t j‖)
    (hγ₁ : ∀ t, γ₁ t ≠ 0) (hγ₂ : ∀ t, γ₂ t ≠ 0) {a b : ℝ}
    (hint : ∫ t in a..b, powerRadialForm n (γ₁ t) (deriv γ₁ t) =
      ∫ t in a..b, powerRadialForm n (γ₂ t) (deriv γ₂ t)) :
    ∫ t in a..b, (stdComplexEuclideanSymplecticForm n).radialPrimitive.1 (c₁ t) ![deriv c₁ t] =
      ∫ t in a..b,
        (stdComplexEuclideanSymplecticForm n).radialPrimitive.1 (c₂ t) ![deriv c₂ t] := by
  rw [intervalIntegral_radialPrimitive_torusSegment_lift hn hc₁ hproj₁ heq₁ hγ₁,
    intervalIntegral_radialPrimitive_torusSegment_lift hn hc₂ hproj₂ heq₂ hγ₂, hint]

private lemma contDiff_of_hasDerivAt {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {h : ℝ → ℝ} (hh : ∀ t, HasDerivAt h (φ t) t) : ContDiff ℝ ∞ h := by
  rw [contDiff_infty]; intro m; induction m with
  | zero => exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun t ↦ (hh t).continuousAt)
  | succ m _ =>
    rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 by norm_cast,
      contDiff_succ_iff_fderiv]
    refine ⟨fun t ↦ (hh t).differentiableAt, by simp, ?_⟩
    rw [show fderiv ℝ h = fun t ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight (φ t) from
      funext fun t ↦ ContinuousLinearMap.ext fun _ ↦ by
        rw [(hh t).hasFDerivAt.fderiv]; simp [smul_eq_mul]]
    exact (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ContinuousLinearMap.id ℝ ℝ)).contDiff.comp
      (hφ.of_le (by simp))

/-- **Exactness of `torusSegmentParam`** with primitive
$h(t, \theta) = \int_0^t \lambda_n(\gamma(s))(\gamma'(s))\,ds$. -/
theorem isExactLagrangianMap_torusSegmentParam {n : ℕ} (hn : 1 ≤ n) {g γ : ℝ → ℂ}
    (hg : ContDiff ℝ ∞ g) (hpow : ∀ t, g t ^ n = γ t) (hγ : ∀ t, γ t ≠ 0)
    (hγ' : ∀ t, deriv γ t ≠ 0) (ζ₀ : unitaryProductOneSubgroup n) :
    (stdComplexEuclideanSymplecticForm n).isNondegenerate_constSmooth.IsExactLagrangianMap
      𝓘(ℝ, ℝ × torusLieSubalgebra n) (stdComplexEuclideanSymplecticForm n).radialPrimitive
      (torusSegmentParam n g ζ₀)
      (fun p ↦ ∫ s in (0 : ℝ)..p.1, powerRadialForm n (γ s) (deriv γ s)) := by
  have hL := (isLagrangianImmersion_torusSegmentParam hn hg hpow hγ hγ' ζ₀).isLagrangianMap
  have hγ_contDiff : ContDiff ℝ ∞ γ := by
    rw [show γ = fun t ↦ g t ^ n from funext fun t ↦ (hpow t).symm]; exact hg.pow n
  have hderiv_contDiff : ContDiff ℝ ∞ (deriv γ) := by
    have hderiv_eq : deriv γ = fun t ↦ (n : ℂ) * g t ^ (n - 1) * deriv g t := funext fun t ↦ by
      have hd : HasDerivAt (fun s ↦ g s ^ n) ((n : ℂ) * g t ^ (n - 1) * deriv g t) t :=
        ((hg.differentiable (by simp) t).hasDerivAt.pow n).congr_deriv (by ring)
      exact (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ (hpow s).symm)).deriv
    have hdg : ContDiff ℝ ∞ (deriv g) := by
      rw [show deriv g = fun t ↦ fderiv ℝ g t 1 from funext fun t ↦
        ((hasFDerivAt_iff_hasDerivAt).mp (hg.differentiable (by simp) t).hasFDerivAt).deriv.symm]
      exact (ContinuousLinearMap.apply ℝ ℂ (1 : ℝ)).contDiff.comp (hg.fderiv_right (m := ∞) le_rfl)
    rw [hderiv_eq]; exact (contDiff_const.mul (hg.pow (n - 1))).mul hdg
  let φ : ℝ → ℝ := fun s ↦ powerRadialForm n (γ s) (deriv γ s)
  have hφ_contDiff : ContDiff ℝ ∞ φ := by
    have hnum : ContDiff ℝ ∞
        (fun s : ℝ ↦ (γ s).re * (deriv γ s).im - (γ s).im * (deriv γ s).re) :=
      ((Complex.reCLM.contDiff.comp hγ_contDiff).mul
        (Complex.imCLM.contDiff.comp hderiv_contDiff)).sub
        ((Complex.imCLM.contDiff.comp hγ_contDiff).mul
          (Complex.reCLM.contDiff.comp hderiv_contDiff))
    have hden : ContDiff ℝ ∞ (fun s : ℝ ↦ 2 * (‖γ s‖ ^ 2) ^ (((n : ℝ) - 1) / (n : ℝ))) :=
      contDiff_const.mul ((contDiff_norm_sq_complex.comp hγ_contDiff).rpow_const_of_ne fun s ↦
        pow_ne_zero 2 (norm_ne_zero_iff.mpr (hγ s)))
    exact hnum.div hden fun s ↦ mul_ne_zero two_ne_zero
      (Real.rpow_pos_of_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (hγ s))) _).ne'
  have hh_deriv : ∀ t : ℝ, HasDerivAt (fun r : ℝ ↦ ∫ s in (0 : ℝ)..r, φ s) (φ t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hφ_contDiff.continuous.intervalIntegrable 0 t)
      (hφ_contDiff.continuous.stronglyMeasurableAtFilter _ _) hφ_contDiff.continuous.continuousAt
  refine ⟨hL, ((contDiff_of_hasDerivAt hφ_contDiff hh_deriv).comp contDiff_fst).contMDiff, ?_⟩
  funext p; ext v
  let H : ℝ × torusLieSubalgebra n → ℝ := fun q ↦ ∫ s in (0 : ℝ)..q.1, φ s
  rw [show v = ![v 0] from funext fun i ↦ by fin_cases i; rfl, mpullback_apply,
    show (fun i : Fin 1 ↦ mfderiv 𝓘(ℝ, ℝ × torusLieSubalgebra n) 𝓘(ℝ, EuclideanSpace ℂ (Fin n))
        (torusSegmentParam n g ζ₀) p (![v 0] i)) =
      ![mfderiv 𝓘(ℝ, ℝ × torusLieSubalgebra n) 𝓘(ℝ, EuclideanSpace ℂ (Fin n))
        (torusSegmentParam n g ζ₀) p (v 0)] from funext fun i ↦ by fin_cases i; rfl,
    mextDeriv_ofFunction_apply H p (v 0)]
  let q0 : ℝ × torusLieSubalgebra n := v 0
  have hmf_rhs : mfderiv 𝓘(ℝ, ℝ × torusLieSubalgebra n) 𝓘(ℝ, ℝ) H p (v 0) = q0.1 * φ p.1 := by
    rw [mfderiv_eq_fderiv]; change fderiv ℝ H p q0 = q0.1 * φ p.1
    have hh_fd : HasFDerivAt H
        ((ContinuousLinearMap.fst ℝ ℝ (torusLieSubalgebra n)).smulRight (φ p.1)) p :=
      (((hh_deriv p.1).hasFDerivAt).comp p
        (ContinuousLinearMap.fst ℝ ℝ (torusLieSubalgebra n)).hasFDerivAt).congr_fderiv
        (ContinuousLinearMap.ext fun _ ↦ by simp [ContinuousLinearMap.smulRight_apply])
    rw [hh_fd.fderiv]; simp [ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  have hmf_lhs : (stdComplexEuclideanSymplecticForm n).radialPrimitive.1
      (torusSegmentParam n g ζ₀ p)
      ![mfderiv 𝓘(ℝ, ℝ × torusLieSubalgebra n) 𝓘(ℝ, EuclideanSpace ℂ (Fin n))
        (torusSegmentParam n g ζ₀) p (v 0)] =
      (stdComplexEuclideanSymplecticForm n).radialPrimitive.1
        (torusSegmentParam n g ζ₀ p) ![fderiv ℝ (torusSegmentParam n g ζ₀) p q0] := by
    rw [mfderiv_eq_fderiv]; rfl
  rw [hmf_rhs, hmf_lhs]
  let z := torusSegmentParam n g ζ₀ p
  have hcomp_eq : productFibration n ∘ torusSegmentParam n g ζ₀ = fun q ↦ γ q.1 := funext fun q ↦ by
    rw [Function.comp_apply, torusSegmentParam_eq_map g ζ₀ q, torusSegmentMap,
      productFibration_unitaryProductOneSubgroup_smul, productFibration_def]
    simp [Finset.prod_const, hpow q.1]
  have hz_pi : productFibration n z = γ p.1 := congrFun hcomp_eq p
  rw [radialPrimitive_stdComplexEuclideanSymplecticForm_eq_powerRadialForm hn (hz_pi ▸ hγ p.1)
    (torusSegmentParam_mem_torusSegmentPath hpow ζ₀ p).2, hz_pi]
  have hcomp_fd := (differentiable_real_productFibration n z).hasFDerivAt.comp p
    (hasFDerivAt_torusSegmentParam_aux hg ζ₀ p).differentiableAt.hasFDerivAt
  have hrhs_fd := ((hγ_contDiff.differentiable (by simp) p.1).hasDerivAt.hasFDerivAt).comp p
    (ContinuousLinearMap.fst ℝ ℝ (torusLieSubalgebra n)).hasFDerivAt
  rw [hcomp_eq] at hcomp_fd
  have hpi_deriv : fderiv ℝ (productFibration n) z
      (fderiv ℝ (torusSegmentParam n g ζ₀) p q0) = q0.1 • deriv γ p.1 := by
    simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply] using
      congrArg (fun L : (ℝ × torusLieSubalgebra n) →L[ℝ] ℂ ↦ L q0) (hcomp_fd.unique hrhs_fd)
  rw [hpi_deriv, powerRadialForm_smul_right]
end Exactness

/-! ### 4. Legendrian Product Tori $T_\pm \subset S^{2n-1}$ and Reeb Chords -/
section LegendrianToriAndReebChords

/-- The Legendrian product torus $T_+$ (`pos = true`) or $T_-$ (`pos = false`) in $S^{2n-1}$. -/
def legendrianProductTorus (n : ℕ) (pos : Bool) :
    Set (Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :=
  {z | (∀ i j : Fin n, ‖(z : EuclideanSpace ℂ (Fin n)) i‖ =
      ‖(z : EuclideanSpace ℂ (Fin n)) j‖) ∧ (productFibration n z).im = 0 ∧
    if pos then 0 < (productFibration n z).re else (productFibration n z).re < 0}
@[simp, grind =] theorem mem_legendrianProductTorus_iff (n : ℕ) (pos : Bool)
    (z : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
    z ∈ legendrianProductTorus n pos ↔
      (∀ i j : Fin n, ‖(z : EuclideanSpace ℂ (Fin n)) i‖ =
        ‖(z : EuclideanSpace ℂ (Fin n)) j‖) ∧ (productFibration n z).im = 0 ∧
      if pos then 0 < (productFibration n z).re else (productFibration n z).re < 0 := Iff.rfl
theorem mem_legendrianProductTorus_true_iff (n : ℕ)
    (z : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
    z ∈ legendrianProductTorus n true ↔
      (∀ i j : Fin n, ‖(z : EuclideanSpace ℂ (Fin n)) i‖ =
        ‖(z : EuclideanSpace ℂ (Fin n)) j‖) ∧
      (productFibration n z).im = 0 ∧ 0 < (productFibration n z).re := Iff.rfl
theorem mem_legendrianProductTorus_false_iff (n : ℕ)
    (z : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
    z ∈ legendrianProductTorus n false ↔
      (∀ i j : Fin n, ‖(z : EuclideanSpace ℂ (Fin n)) i‖ =
        ‖(z : EuclideanSpace ℂ (Fin n)) j‖) ∧
      (productFibration n z).im = 0 ∧ (productFibration n z).re < 0 := Iff.rfl
/-- Disjointness of $T_+$ and $T_-$ in $S^{2n-1}$. -/
theorem disjoint_legendrianProductTorus (n : ℕ) :
    Disjoint (legendrianProductTorus n true) (legendrianProductTorus n false) :=
  Set.disjoint_left.mpr fun _ hz1 hz2 ↦ absurd hz1.2.2 (not_lt.mpr hz2.2.2.le)
@[simp]
theorem legendrianProductTorus_fin_zero (pos : Bool) : legendrianProductTorus 0 pos = ∅ := by
  ext z; have h1 : ‖(z : EuclideanSpace ℂ (Fin 0))‖ = 1 := norm_eq_of_mem_sphere z
  rw [Subsingleton.elim (z : EuclideanSpace ℂ (Fin 0)) 0, norm_zero] at h1; norm_num at h1

/-- Induced action of `Fin n → Circle` on $S^{2n-1}$. -/
def circlePiSphereSMul {n : ℕ} (ζ : Fin n → Circle)
    (z : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
    Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 :=
  ⟨ζ • (z : EuclideanSpace ℂ (Fin n)), by
    rw [mem_sphere_zero_iff_norm, norm_circlePi_smul]; exact norm_eq_of_mem_sphere z⟩
@[simp] theorem coe_circlePiSphereSMul {n : ℕ} (ζ : Fin n → Circle)
    (z : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
    (circlePiSphereSMul ζ z : EuclideanSpace ℂ (Fin n)) = ζ • (z : EuclideanSpace ℂ (Fin n)) := rfl
/-- Invariance of `legendrianProductTorus n pos` under `unitaryProductOneSubgroup n`. -/
theorem circlePiSphereSMul_mem_legendrianProductTorus {n : ℕ} {pos : Bool}
    (ζ : unitaryProductOneSubgroup n) {z : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1}
    (hz : z ∈ legendrianProductTorus n pos) :
    circlePiSphereSMul (ζ : Fin n → Circle) z ∈ legendrianProductTorus n pos := by
  refine ⟨fun i j ↦ ?_, ?_, ?_⟩
  · simp only [coe_circlePiSphereSMul, norm_circlePi_smul_apply]; exact hz.1 i j
  · change (productFibration n (ζ • (z : EuclideanSpace ℂ (Fin n)))).im = 0
    rw [productFibration_unitaryProductOneSubgroup_smul]; exact hz.2.1
  · change if pos then 0 < (productFibration n (ζ • (z : EuclideanSpace ℂ (Fin n)))).re
      else (productFibration n (ζ • (z : EuclideanSpace ℂ (Fin n)))).re < 0
    rw [productFibration_unitaryProductOneSubgroup_smul]; exact hz.2.2

/-- Every point $z \in T_\pm$ ($n \ge 1$) has coordinate norms $1/\sqrt{n}$. -/
theorem norm_coord_of_mem_legendrianProductTorus {n : ℕ} (hn : 1 ≤ n) {pos : Bool}
    {z : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1} (hz : z ∈ legendrianProductTorus n pos)
    (i : Fin n) : ‖(z : EuclideanSpace ℂ (Fin n)) i‖ = 1 / Real.sqrt n := by
  have hnorm1 : ‖(z : EuclideanSpace ℂ (Fin n))‖ ^ 2 = 1 := by
    rw [norm_eq_of_mem_sphere z, one_pow]
  rw [EuclideanSpace.norm_sq_eq, Finset.sum_congr rfl (fun j _ ↦ by rw [hz.1 j i]),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hnorm1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsq : ‖(z : EuclideanSpace ℂ (Fin n)) i‖ ^ 2 = (1 / Real.sqrt n) ^ 2 := by
    rw [one_div, inv_pow, Real.sq_sqrt hn_pos.le]; exact eq_inv_of_mul_eq_one_right (by linarith)
  nlinarith [norm_nonneg ((z : EuclideanSpace ℂ (Fin n)) i), show 0 ≤ 1 / Real.sqrt n by positivity]

private lemma abs_re_of_im_eq_zero {w : ℂ} (hw : w.im = 0) : |w.re| = ‖w‖ := by
  rw [Complex.norm_def, Complex.normSq_apply, hw, mul_zero, add_zero, ← sq, Real.sqrt_sq_eq_abs]
/-- On $T_+ \subset S^{2n-1}$ ($n \ge 1$), $\pi_m(z) = (1/\sqrt{n})^n$. -/
theorem productFibration_of_mem_legendrianProductTorus_true {n : ℕ} (hn : 1 ≤ n)
    {z : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1}
    (hz : z ∈ legendrianProductTorus n true) :
    productFibration n (z : EuclideanSpace ℂ (Fin n)) = (((1 / Real.sqrt n) ^ n : ℝ) : ℂ) := by
  have hnorm : ‖productFibration n (z : EuclideanSpace ℂ (Fin n))‖ = (1 / Real.sqrt n) ^ n := by
    rw [productFibration_def, norm_prod]; simp_rw [norm_coord_of_mem_legendrianProductTorus hn hz]
    simp
  refine Complex.ext ?_ (hz.2.1.trans (Complex.ofReal_im _).symm)
  rw [Complex.ofReal_re, ← hnorm, ← abs_re_of_im_eq_zero hz.2.1, abs_of_pos hz.2.2]
/-- On $T_- \subset S^{2n-1}$ ($n \ge 1$), $\pi_m(z) = -(1/\sqrt{n})^n$. -/
theorem productFibration_of_mem_legendrianProductTorus_false {n : ℕ} (hn : 1 ≤ n)
    {z : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1}
    (hz : z ∈ legendrianProductTorus n false) :
    productFibration n (z : EuclideanSpace ℂ (Fin n)) = -(((1 / Real.sqrt n) ^ n : ℝ) : ℂ) := by
  have hnorm : ‖productFibration n (z : EuclideanSpace ℂ (Fin n))‖ = (1 / Real.sqrt n) ^ n := by
    rw [productFibration_def, norm_prod]; simp_rw [norm_coord_of_mem_legendrianProductTorus hn hz]
    simp
  refine Complex.ext ?_ (hz.2.1.trans (by rw [Complex.neg_im, Complex.ofReal_im, neg_zero]))
  rw [Complex.neg_re, Complex.ofReal_re, ← hnorm, ← abs_re_of_im_eq_zero hz.2.1, abs_of_neg hz.2.2]
  ring

/-- Compatibility $\omega_0(u, i v) = \langle u, v \rangle_{\mathbb{R}}$ on $\mathbb{C}^n$. -/
theorem stdComplexEuclideanSymplecticForm_I_smul_right_eq_real_inner {n : ℕ}
    (u v : EuclideanSpace ℂ (Fin n)) :
    stdComplexEuclideanSymplecticForm n u (Complex.I • v) = ⟪u, v⟫_ℝ := by
  rw [stdComplexEuclideanSymplecticForm_I_smul_right]
  linarith [norm_add_sq_real u v, norm_sq_add_realInnerC u v]
/-- **Reeb vector field of `sphereContactForm` on $S^{2n-1}$**: $R_\alpha(z) = 2 i z$. -/
theorem mvfderiv_reebVectorField_sphereContactForm_complex {n : ℕ}
    [Fact (Module.finrank ℝ (EuclideanSpace ℂ (Fin n)) = (2 * n - 1) + 1)]
    (z : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
    mvfderiv (𝓡 (2 * n - 1))
        ((↑) : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → EuclideanSpace ℂ (Fin n)) z
        (((stdComplexEuclideanSymplecticForm n).sphereContactForm (2 * n - 1)).reebVectorField z) =
      (2 : ℝ) • (Complex.I • (z : EuclideanSpace ℂ (Fin n))) :=
  (stdComplexEuclideanSymplecticForm n).mvfderiv_reebVectorField_sphereContactForm
    (n := 2 * n - 1) stdComplexEuclideanSymplecticForm_I_smul_right_eq_real_inner z
/-- **Reeb vector field of $2\alpha$ on $S^{2n-1}$**: $R_{2\alpha}(z) = i z$. -/
theorem mvfderiv_reebVectorField_two_smul_sphereContactForm_complex {n : ℕ}
    [Fact (Module.finrank ℝ (EuclideanSpace ℂ (Fin n)) = (2 * n - 1) + 1)]
    (z : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
    mvfderiv (𝓡 (2 * n - 1))
        ((↑) : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → EuclideanSpace ℂ (Fin n)) z
        (((2 : ℝ) • (stdComplexEuclideanSymplecticForm n).sphereContactForm
          (2 * n - 1)).reebVectorField z) =
      Complex.I • (z : EuclideanSpace ℂ (Fin n)) := by
  have hcontact :=
    (stdComplexEuclideanSymplecticForm n).isContactForm_sphereContactForm (n := 2 * n - 1)
  rw [hcontact.reebVectorField_smul (by norm_num), map_smul,
    mvfderiv_reebVectorField_sphereContactForm_complex z, smul_smul]; norm_num

/-- Vanishing of $\lambda_0(z)$ on $T^{n-1}$ infinitesimal generators at any equinorm point $z$. -/
theorem radialPrimitive_torusInfinitesimalGen_eq_zero {n : ℕ} {z : EuclideanSpace ℂ (Fin n)}
    (heq : ∀ i j : Fin n, ‖z i‖ = ‖z j‖) {c : Fin n → ℝ} (hc : c ∈ torusLieSubalgebra n) :
    (stdComplexEuclideanSymplecticForm n).radialPrimitive.1 z ![torusInfinitesimalGen n z c] =
      0 := by
  by_cases hn : n = 0
  · subst hn
    refine (radialPrimitive_stdComplexEuclideanSymplecticForm_apply z _).trans ?_
    rw [realInnerC_eq_sum]; simp
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    let i₀ : Fin n := ⟨0, hn1⟩
    have h0 : stdComplexEuclideanSymplecticForm n z (torusInfinitesimalGen n z c) = 0 := by
      rw [stdComplexEuclideanSymplecticForm_eq_im_inner, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct]
      have hsum : (∑ k : Fin n, torusInfinitesimalGen n z c k * star (z k)) =
          (((‖z i₀‖ ^ 2 * ∑ k : Fin n, c k : ℝ) : ℂ) * Complex.I) := by
        rw [Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hzz : z k * conj (z k) = ((‖z i₀‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.mul_conj', heq k i₀, Complex.ofReal_pow]
        simp only [torusInfinitesimalGen_apply, RCLike.star_def]
        calc (((c k : ℂ) * Complex.I) * z k) * conj (z k)
            = (z k * conj (z k)) * (c k : ℂ) * Complex.I := by ring
          _ = (((‖z i₀‖ ^ 2 * c k : ℝ) : ℂ) * Complex.I) := by rw [hzz]; push_cast; ring
      have hc0 : ∑ k : Fin n, c k = 0 := (mem_torusLieSubalgebra_iff n c).mp hc
      change (∑ k : Fin n, torusInfinitesimalGen n z c k * star (z k)).im = 0
      rw [hsum, hc0, mul_zero, Complex.ofReal_zero, zero_mul, Complex.zero_im]
    exact (SymplecticForm.radialPrimitive_apply (stdComplexEuclideanSymplecticForm n)
      z (torusInfinitesimalGen n z c)).trans (by rw [h0, mul_zero])

/-- Smooth parametrization of `legendrianProductTorus n pos` by $\mathfrak{t}^{n-1}$. -/
def legendrianTorusParam (n : ℕ) (z₀ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1)
    (θ : torusLieSubalgebra n) : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 :=
  circlePiSphereSMul (fun k ↦ Circle.exp (θ.1 k)) z₀
/-- `legendrianTorusParam n z₀` lands in `legendrianProductTorus n pos` whenever $z_0 \in T_\pm$. -/
theorem legendrianTorusParam_mem_legendrianProductTorus {n : ℕ} {pos : Bool}
    {z₀ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1}
    (hz₀ : z₀ ∈ legendrianProductTorus n pos) (θ : torusLieSubalgebra n) :
    legendrianTorusParam n z₀ θ ∈ legendrianProductTorus n pos :=
  circlePiSphereSMul_mem_legendrianProductTorus
    ⟨fun k ↦ Circle.exp (θ.1 k), circleExp_mem_unitaryProductOneSubgroup θ.2⟩ hz₀

private lemma contDiff_coe_legendrianTorusParam {n : ℕ}
    (z₀ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
    ContDiff ℝ ∞ (fun θ : torusLieSubalgebra n ↦
      (legendrianTorusParam n z₀ θ : EuclideanSpace ℂ (Fin n))) :=
  (WithLp.linearEquiv 2 ℝ (Fin n → ℂ)).symm.toContinuousLinearEquiv.contDiff.comp
    (contDiff_pi.mpr fun k ↦ (contDiff_circleExp_linear
      ((ContinuousLinearMap.proj k).comp (Submodule.subtypeL (torusLieSubalgebra n)))).mul
      contDiff_const)

private lemma hasFDerivAt_coe_legendrianTorusParam {n : ℕ}
    (z₀ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1) (θ : torusLieSubalgebra n) :
    HasFDerivAt (fun φ : torusLieSubalgebra n ↦
        (legendrianTorusParam n z₀ φ : EuclideanSpace ℂ (Fin n)))
      ((torusInfinitesimalGenLM n
          (legendrianTorusParam n z₀ θ : EuclideanSpace ℂ (Fin n))).toContinuousLinearMap.comp
        (Submodule.subtypeL (torusLieSubalgebra n))) θ := by
  let z := (legendrianTorusParam n z₀ θ : EuclideanSpace ℂ (Fin n))
  have hcoord : ∀ k : Fin n, HasFDerivAt
      (fun φ : torusLieSubalgebra n ↦
        (Circle.exp (φ.1 k) : ℂ) * (z₀ : EuclideanSpace ℂ (Fin n)) k)
      (((ContinuousLinearMap.proj k).comp (Submodule.subtypeL (torusLieSubalgebra n))).smulRight
        (Complex.I * z k)) θ := fun k ↦ by
    let Lk := (ContinuousLinearMap.proj k).comp (Submodule.subtypeL (torusLieSubalgebra n))
    refine ((hasFDerivAt_circleExp_linear Lk θ).mul_const
      ((z₀ : EuclideanSpace ℂ (Fin n)) k)).congr_fderiv (ContinuousLinearMap.ext fun c ↦ ?_)
    simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, Submodule.coe_subtypeL, Submodule.coe_subtype,
      FunLike.coe_smul, Pi.smul_apply, Lk, Complex.ofRealCLM_apply, smul_eq_mul, Complex.real_smul]
    have hzk : z k = (Circle.exp (θ.1 k) : ℂ) * (z₀ : EuclideanSpace ℂ (Fin n)) k := rfl
    rw [hzk]; ring
  refine ((WithLp.linearEquiv 2 ℝ (Fin n → ℂ)).symm.toContinuousLinearMap.hasFDerivAt.comp
    θ (hasFDerivAt_pi.mpr hcoord)).congr_fderiv (ContinuousLinearMap.ext fun c ↦ ?_)
  ext k; change (c.1 k : ℂ) * (Complex.I * z k) = ((c.1 k : ℂ) * Complex.I) * z k; ring

/-- **Legendrian immersion theorem for $T_\pm \subset S^{2n-1}$**. -/
theorem isLegendrianImmersion_legendrianProductTorus {n : ℕ} (hn : 1 ≤ n)
    [Fact (Module.finrank ℝ (EuclideanSpace ℂ (Fin n)) = (2 * n - 1) + 1)]
    {pos : Bool} {z₀ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1}
    (hz₀ : z₀ ∈ legendrianProductTorus n pos) :
    IsLegendrianImmersion 𝓘(ℝ, torusLieSubalgebra n)
      (((stdComplexEuclideanSymplecticForm n).sphereContactForm (2 * n - 1)).kerDistribution)
      (legendrianTorusParam n z₀) := by
  let α := (stdComplexEuclideanSymplecticForm n).sphereContactForm (2 * n - 1)
  have hsmooth : ContMDiff 𝓘(ℝ, torusLieSubalgebra n) (𝓡 (2 * n - 1)) ∞
      (legendrianTorusParam n z₀) :=
    (contDiff_coe_legendrianTorusParam z₀).contMDiff.codRestrict_sphere
      fun θ ↦ (legendrianTorusParam n z₀ θ).2
  have hchain : ∀ (θ : torusLieSubalgebra n) (c : TangentSpace 𝓘(ℝ, torusLieSubalgebra n) θ),
      mvfderiv (𝓡 (2 * n - 1))
        ((↑) : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → EuclideanSpace ℂ (Fin n))
        (legendrianTorusParam n z₀ θ)
        (mfderiv 𝓘(ℝ, torusLieSubalgebra n) (𝓡 (2 * n - 1)) (legendrianTorusParam n z₀) θ c) =
      torusInfinitesimalGen n (legendrianTorusParam n z₀ θ : EuclideanSpace ℂ (Fin n))
        (c : torusLieSubalgebra n).1 := fun θ c ↦ by
    let c' : torusLieSubalgebra n := c
    have hcoe_md := ((contMDiff_coe_sphere (m := ∞) (n := 2 * n - 1)).contMDiffAt
      (x := legendrianTorusParam n z₀ θ)).mdifferentiableAt (by simp)
    have hcomp := DFunLike.congr_fun
      (mfderiv_comp θ hcoe_md (hsmooth.contMDiffAt.mdifferentiableAt (by simp))) c
    rw [ContinuousLinearMap.comp_apply] at hcomp
    have hlhs : mfderiv 𝓘(ℝ, torusLieSubalgebra n) 𝓘(ℝ, EuclideanSpace ℂ (Fin n))
        (((↑) : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → EuclideanSpace ℂ (Fin n)) ∘
          legendrianTorusParam n z₀) θ c =
        fderiv ℝ (fun φ ↦ (legendrianTorusParam n z₀ φ : EuclideanSpace ℂ (Fin n))) θ c' := by
      rw [mfderiv_eq_fderiv]; rfl
    rw [mvfderiv_apply_eq_mfderiv_apply, ← hcomp, hlhs,
      (hasFDerivAt_coe_legendrianTorusParam z₀ θ).fderiv]; rfl
  have hinj : ∀ θ : torusLieSubalgebra n,
      Function.Injective (mfderiv 𝓘(ℝ, torusLieSubalgebra n) (𝓡 (2 * n - 1))
        (legendrianTorusParam n z₀) θ) := fun θ ↦ by
    rw [injective_iff_map_eq_zero]; intro c hc
    have hgen : torusInfinitesimalGen n
        (legendrianTorusParam n z₀ θ : EuclideanSpace ℂ (Fin n))
        (c : torusLieSubalgebra n).1 = 0 := by rw [← hchain θ c, hc, map_zero]
    have hne : ∀ k : Fin n,
        (legendrianTorusParam n z₀ θ : EuclideanSpace ℂ (Fin n)) k ≠ 0 := fun k hk ↦ by
      have hcoord := norm_coord_of_mem_legendrianProductTorus hn
        (legendrianTorusParam_mem_legendrianProductTorus hz₀ θ) k
      rw [hk, norm_zero] at hcoord; linarith [show 0 < 1 / Real.sqrt n by positivity]
    let c' : torusLieSubalgebra n := c
    have hc' : c' = 0 := Subtype.ext (funext fun k ↦ by
      have hk0 := congrArg (fun u : EuclideanSpace ℂ (Fin n) ↦ u k) hgen
      simp only [torusInfinitesimalGen_apply, PiLp.zero_apply, mul_eq_zero, Complex.I_ne_zero,
        or_false, Complex.ofReal_eq_zero] at hk0
      exact hk0.resolve_right (hne k))
    exact hc'
  have hhoriz : IsHorizontalMap 𝓘(ℝ, torusLieSubalgebra n) α.kerDistribution
      (legendrianTorusParam n z₀) := by
    rw [isHorizontalMap_iff_range_mfderiv_le]; intro θ; rintro _ ⟨c, rfl⟩
    rw [SmoothForm.mem_kerDistribution, SymplecticForm.sphereContactForm_apply,
      ContinuousLinearMap.coe_coe, hchain θ c]
    let c' : torusLieSubalgebra n := c
    exact (SymplecticForm.radialPrimitive_apply (stdComplexEuclideanSymplecticForm n)
      (legendrianTorusParam n z₀ θ : EuclideanSpace ℂ (Fin n)) _).symm.trans
      (radialPrimitive_torusInfinitesimalGen_eq_zero
        (legendrianTorusParam_mem_legendrianProductTorus hz₀ θ).1 c'.2)
  have hdim : 2 * Module.finrank ℝ (torusLieSubalgebra n) + 1 =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 * n - 1))) := by
    rw [finrank_torusLieSubalgebra hn, finrank_euclideanSpace_fin]; omega
  exact ⟨(stdComplexEuclideanSymplecticForm n).isContactForm_sphereContactForm
      |>.isContactDistribution_kerDistribution,
    hsmooth.isImmersion_of_injective_mfderiv (by simp) hinj, hhoriz, hdim⟩

/-- The Hopf / Reeb flow $t \mapsto e^{2 i t} \cdot z$ of `sphereContactForm` on $S^{2n-1}$. -/
def hopfReebFlow (n : ℕ) (t : ℝ) (z : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
    Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 :=
  ⟨Complex.exp ((2 * t : ℝ) * Complex.I) • (z : EuclideanSpace ℂ (Fin n)), by
    rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact norm_eq_of_mem_sphere z⟩
@[simp] theorem coe_hopfReebFlow (n : ℕ) (t : ℝ)
    (z : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
    (hopfReebFlow n t z : EuclideanSpace ℂ (Fin n)) =
      Complex.exp ((2 * t : ℝ) * Complex.I) • (z : EuclideanSpace ℂ (Fin n)) := rfl
/-- The unit-speed Hopf / Reeb flow $t \mapsto e^{i t} \cdot z$ of $2\alpha$ on $S^{2n-1}$. -/
def unitHopfReebFlow (n : ℕ) (t : ℝ) (z : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
    Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 :=
  ⟨Complex.exp ((t : ℝ) * Complex.I) • (z : EuclideanSpace ℂ (Fin n)), by
    rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact norm_eq_of_mem_sphere z⟩
@[simp] theorem coe_unitHopfReebFlow (n : ℕ) (t : ℝ)
    (z : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
    (unitHopfReebFlow n t z : EuclideanSpace ℂ (Fin n)) =
      Complex.exp ((t : ℝ) * Complex.I) • (z : EuclideanSpace ℂ (Fin n)) := rfl
/-- Rescaling relation `hopfReebFlow n t z = unitHopfReebFlow n (2 * t) z`. -/
theorem hopfReebFlow_eq_unitHopfReebFlow (n : ℕ) (t : ℝ)
    (z : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
    hopfReebFlow n t z = unitHopfReebFlow n (2 * t) z := rfl

/-- Time derivative of `unitHopfReebFlow` in $\mathbb{C}^n$ equals $i z(t)$. -/
theorem hasDerivAt_coe_unitHopfReebFlow (n : ℕ)
    (z : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (unitHopfReebFlow n s z : EuclideanSpace ℂ (Fin n)))
      (Complex.I • (unitHopfReebFlow n t z : EuclideanSpace ℂ (Fin n))) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * Complex.I) Complex.I t := by
    simpa using ((Complex.ofRealCLM.hasFDerivAt (x := t)).hasDerivAt).mul_const Complex.I
  refine ((hlin.cexp).smul_const (z : EuclideanSpace ℂ (Fin n))).congr_deriv ?_
  ext k; simp only [coe_unitHopfReebFlow, PiLp.smul_apply, smul_eq_mul]; ring
/-- Time derivative of `hopfReebFlow` in $\mathbb{C}^n$ equals $2 i z(t)$. -/
theorem hasDerivAt_coe_hopfReebFlow (n : ℕ)
    (z : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (hopfReebFlow n s z : EuclideanSpace ℂ (Fin n)))
      ((2 : ℝ) • (Complex.I • (hopfReebFlow n t z : EuclideanSpace ℂ (Fin n)))) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ ((2 * s : ℝ) : ℂ) * Complex.I) ((2 : ℂ) * Complex.I) t :=
    ((((Complex.ofRealCLM.hasFDerivAt (x := t)).hasDerivAt.const_mul (2 : ℂ)).mul_const
      Complex.I).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
        simp [Complex.ofReal_mul])).congr_deriv (by simp)
  refine ((hlin.cexp).smul_const (z : EuclideanSpace ℂ (Fin n))).congr_deriv ?_
  ext k; simp only [coe_hopfReebFlow, PiLp.smul_apply, smul_eq_mul, Complex.real_smul]
  push_cast; ring

private lemma productFibration_unitHopfReebFlow {n : ℕ}
    (z : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1) (θ : ℝ) :
    productFibration n (unitHopfReebFlow n θ z : EuclideanSpace ℂ (Fin n)) =
      Complex.exp (((n : ℝ) * θ : ℝ) * Complex.I) *
        productFibration n (z : EuclideanSpace ℂ (Fin n)) := by
  rw [coe_unitHopfReebFlow, productFibration_smul, ← Complex.exp_nat_mul]
  congr 2; push_cast; ring
private lemma unitHopfReebFlow_coord_equinorm {n : ℕ}
    {z : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1}
    (heq : ∀ i j : Fin n, ‖(z : EuclideanSpace ℂ (Fin n)) i‖ =
      ‖(z : EuclideanSpace ℂ (Fin n)) j‖) (θ : ℝ) (i j : Fin n) :
    ‖(unitHopfReebFlow n θ z : EuclideanSpace ℂ (Fin n)) i‖ =
      ‖(unitHopfReebFlow n θ z : EuclideanSpace ℂ (Fin n)) j‖ := by
  simp only [coe_unitHopfReebFlow, PiLp.smul_apply, smul_eq_mul, norm_mul,
    Complex.norm_exp_ofReal_mul_I, one_mul]; exact heq i j
private lemma exp_mul_real_re_im (x r : ℝ) :
    (Complex.exp ((x : ℝ) * Complex.I) * (r : ℂ)).re = r * Real.cos x ∧
      (Complex.exp ((x : ℝ) * Complex.I) * (r : ℂ)).im = r * Real.sin x :=
  ⟨by rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
        Complex.exp_ofReal_mul_I_re, mul_comm],
    by rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add,
        Complex.exp_ofReal_mul_I_im, mul_comm]⟩
private lemma sin_zero_cos_pos_iff (x : ℝ) : (Real.sin x = 0 ∧ 0 < Real.cos x) ↔ Real.cos x = 1 :=
  ⟨fun ⟨hs, hc⟩ ↦ (sq_eq_one_iff.mp (by
      have h := Real.sin_sq_add_cos_sq x; rw [hs] at h; linarith)).resolve_right (by linarith),
    fun hc ↦ ⟨sq_eq_zero_iff.mp (by
      have h := Real.sin_sq_add_cos_sq x; rw [hc] at h; linarith), by linarith⟩⟩
private lemma sin_zero_cos_neg_iff (x : ℝ) :
    (Real.sin x = 0 ∧ Real.cos x < 0) ↔ Real.cos x = -1 :=
  ⟨fun ⟨hs, hc⟩ ↦ (sq_eq_one_iff.mp (by
      have h := Real.sin_sq_add_cos_sq x; rw [hs] at h; linarith)).resolve_left (by linarith),
    fun hc ↦ ⟨sq_eq_zero_iff.mp (by
      have h := Real.sin_sq_add_cos_sq x; rw [hc] at h; linarith), by linarith⟩⟩

/-- **Reeb chord classification $T_+ \to T_-$ (unit-Reeb normalization)**. -/
theorem unitHopfReebFlow_mem_legendrianProductTorus_false_iff {n : ℕ} (hn : 1 ≤ n)
    {z : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1}
    (hz : z ∈ legendrianProductTorus n true) (θ : ℝ) :
    unitHopfReebFlow n θ z ∈ legendrianProductTorus n false ↔
      ∃ k : ℤ, (n : ℝ) * θ = (2 * (k : ℝ) + 1) * Real.pi := by
  let r : ℝ := (1 / Real.sqrt n) ^ n
  have hr_pos : 0 < r := by positivity
  have hpi := productFibration_unitHopfReebFlow z θ
  rw [productFibration_of_mem_legendrianProductTorus_true hn hz] at hpi
  obtain ⟨hre0, him0⟩ := exp_mul_real_re_im ((n : ℝ) * θ) r
  rw [mem_legendrianProductTorus_false_iff, hpi, hre0, him0,
    and_iff_right (unitHopfReebFlow_coord_equinorm hz.1 θ), mul_eq_zero, or_iff_right hr_pos.ne',
    mul_neg_iff, or_iff_left (fun h ↦ absurd h.1 (not_lt_of_gt hr_pos)), and_iff_right hr_pos,
    sin_zero_cos_neg_iff, Real.cos_eq_neg_one_iff]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, by linarith⟩, fun ⟨k, hk⟩ ↦ ⟨k, by linarith⟩⟩
/-- **Reeb chord classification $T_+ \to T_-$ for `sphereContactForm`**. -/
theorem hopfReebFlow_mem_legendrianProductTorus_false_iff {n : ℕ} (hn : 1 ≤ n)
    {z : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1}
    (hz : z ∈ legendrianProductTorus n true) (t : ℝ) :
    hopfReebFlow n t z ∈ legendrianProductTorus n false ↔
      ∃ k : ℤ, 2 * (n : ℝ) * t = (2 * (k : ℝ) + 1) * Real.pi := by
  rw [hopfReebFlow_eq_unitHopfReebFlow,
    unitHopfReebFlow_mem_legendrianProductTorus_false_iff hn hz]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, by linarith⟩, fun ⟨k, hk⟩ ↦ ⟨k, by linarith⟩⟩

/-- Minimal positive Reeb chord $t = \pi / (2n)$ carries $T_+$ into $T_-$. -/
theorem hopfReebFlow_pi_div_two_mul_mem_false {n : ℕ} (hn : 1 ≤ n)
    {z : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1}
    (hz : z ∈ legendrianProductTorus n true) :
    hopfReebFlow n (Real.pi / (2 * n)) z ∈ legendrianProductTorus n false := by
  rw [hopfReebFlow_mem_legendrianProductTorus_false_iff hn hz]; refine ⟨0, ?_⟩
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); push_cast; field_simp [hn0]; ring
/-- Minimal positive chord time lower bound $T_+ \to T_-$ for `sphereContactForm`. -/
theorem le_of_pos_of_hopfReebFlow_mem_false {n : ℕ} (hn : 1 ≤ n)
    {z : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1}
    (hz : z ∈ legendrianProductTorus n true) {t : ℝ} (ht : 0 < t)
    (hmem : hopfReebFlow n t z ∈ legendrianProductTorus n false) : Real.pi / (2 * n) ≤ t := by
  obtain ⟨k, hk⟩ := (hopfReebFlow_mem_legendrianProductTorus_false_iff hn hz t).mp hmem
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hk_pos : 0 < 2 * (k : ℝ) + 1 :=
    pos_of_mul_pos_left (by rw [← hk]; positivity) Real.pi_pos.le
  have hk_int : (0 : ℤ) ≤ k := by
    by_contra hlt; linarith [show (k : ℝ) ≤ -1 by exact_mod_cast (show k ≤ -1 by omega)]
  have hle : Real.pi ≤ 2 * (n : ℝ) * t := by
    rw [hk]; exact le_mul_of_one_le_left Real.pi_pos.le
      (by linarith [show (0 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk_int])
  exact (div_le_iff₀ (by positivity)).mpr (by linarith)

/-- Minimal positive Reeb chord $t = \pi / n$ from $T_+$ to $T_-$ in the unit-Reeb normalization. -/
theorem unitHopfReebFlow_pi_div_mem_false_and_min {n : ℕ} (hn : 1 ≤ n)
    {z : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1}
    (hz : z ∈ legendrianProductTorus n true) :
    unitHopfReebFlow n (Real.pi / n) z ∈ legendrianProductTorus n false ∧
      ∀ t : ℝ, 0 < t → unitHopfReebFlow n t z ∈ legendrianProductTorus n false →
        Real.pi / n ≤ t := by
  refine ⟨?_, fun t ht hmem ↦ ?_⟩
  · have h := hopfReebFlow_pi_div_two_mul_mem_false hn hz
    rw [hopfReebFlow_eq_unitHopfReebFlow] at h; convert h using 2; ring
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have h := le_of_pos_of_hopfReebFlow_mem_false hn hz (t := t / 2) (by linarith) (by
      rw [hopfReebFlow_eq_unitHopfReebFlow, mul_div_cancel₀ _ two_ne_zero]; exact hmem)
    exact (div_le_iff₀ hn_pos).mpr
      (by linarith [(div_le_iff₀ (show (0 : ℝ) < 2 * n by positivity)).mp h])

/-- **Return Reeb chord classification $T_\pm \to T_\pm$ (unit-Reeb normalization)**. -/
theorem unitHopfReebFlow_mem_legendrianProductTorus_self_iff {n : ℕ} (hn : 1 ≤ n) {pos : Bool}
    {z : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1}
    (hz : z ∈ legendrianProductTorus n pos) (θ : ℝ) :
    unitHopfReebFlow n θ z ∈ legendrianProductTorus n pos ↔
      ∃ k : ℤ, (n : ℝ) * θ = 2 * (k : ℝ) * Real.pi := by
  let r : ℝ := (1 / Real.sqrt n) ^ n
  have hr_pos : 0 < r := by positivity
  have hpi := productFibration_unitHopfReebFlow z θ
  obtain ⟨hre0, him0⟩ := exp_mul_real_re_im ((n : ℝ) * θ) r
  have hpos_iff : ((productFibration n (unitHopfReebFlow n θ z : EuclideanSpace ℂ (Fin n))).im = 0 ∧
      (if pos then 0 < (productFibration n (unitHopfReebFlow n θ z : EuclideanSpace ℂ (Fin n))).re
        else (productFibration n (unitHopfReebFlow n θ z : EuclideanSpace ℂ (Fin n))).re < 0)) ↔
      Real.cos ((n : ℝ) * θ) = 1 := by
    cases pos <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · rw [hpi, productFibration_of_mem_legendrianProductTorus_false hn hz, mul_neg, Complex.neg_im,
        Complex.neg_re, him0, hre0, neg_eq_zero, neg_lt_zero, mul_eq_zero, or_iff_right hr_pos.ne',
        mul_pos_iff_of_pos_left hr_pos, sin_zero_cos_pos_iff]
    · rw [hpi, productFibration_of_mem_legendrianProductTorus_true hn hz, him0, hre0, mul_eq_zero,
        or_iff_right hr_pos.ne', mul_pos_iff_of_pos_left hr_pos, sin_zero_cos_pos_iff]
  rw [mem_legendrianProductTorus_iff, and_iff_right (unitHopfReebFlow_coord_equinorm hz.1 θ),
    hpos_iff, Real.cos_eq_one_iff]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, by linarith⟩, fun ⟨k, hk⟩ ↦ ⟨k, by linarith⟩⟩
/-- **Return Reeb chord classification $T_\pm \to T_\pm$ for `sphereContactForm`**. -/
theorem hopfReebFlow_mem_legendrianProductTorus_self_iff {n : ℕ} (hn : 1 ≤ n) {pos : Bool}
    {z : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1}
    (hz : z ∈ legendrianProductTorus n pos) (t : ℝ) :
    hopfReebFlow n t z ∈ legendrianProductTorus n pos ↔
      ∃ k : ℤ, 2 * (n : ℝ) * t = 2 * (k : ℝ) * Real.pi := by
  rw [hopfReebFlow_eq_unitHopfReebFlow,
    unitHopfReebFlow_mem_legendrianProductTorus_self_iff hn hz]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, by linarith⟩, fun ⟨k, hk⟩ ↦ ⟨k, by linarith⟩⟩

/-- Minimal positive return chord $t = \pi / n$ from $T_\pm$ to itself for `sphereContactForm`. -/
theorem hopfReebFlow_pi_div_mem_self_and_min {n : ℕ} (hn : 1 ≤ n) {pos : Bool}
    {z : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1}
    (hz : z ∈ legendrianProductTorus n pos) :
    hopfReebFlow n (Real.pi / n) z ∈ legendrianProductTorus n pos ∧
      ∀ t : ℝ, 0 < t → hopfReebFlow n t z ∈ legendrianProductTorus n pos → Real.pi / n ≤ t := by
  refine ⟨?_, fun t ht hmem ↦ ?_⟩
  · rw [hopfReebFlow_mem_legendrianProductTorus_self_iff hn hz]; refine ⟨1, ?_⟩
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); push_cast; field_simp [hn0]
  · obtain ⟨k, hk⟩ := (hopfReebFlow_mem_legendrianProductTorus_self_iff hn hz t).mp hmem
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hpos : 0 < 2 * (k : ℝ) * Real.pi := by rw [← hk]; positivity
    have hk0 : (0 : ℤ) < k := by exact_mod_cast (by nlinarith [Real.pi_pos] : 0 < (k : ℝ))
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ k by omega)
    have hle : 2 * Real.pi ≤ 2 * (n : ℝ) * t := by rw [hk]; nlinarith [Real.pi_pos]
    exact (div_le_iff₀ hn_pos).mpr (by linarith)
end LegendrianToriAndReebChords

/-! ### 5. Concrete `[Nontrivial]` Witnesses on $\mathbb{C}^2$ -/
section Witnesses

/-- Base point $(1/\sqrt{2}, 1/\sqrt{2}) \in S^3 \subset \mathbb{C}^2$. -/
def fin2InvSqrt2 : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 :=
  ⟨WithLp.toLp 2 ![(1 / Real.sqrt 2 : ℂ), (1 / Real.sqrt 2 : ℂ)], by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
      EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hsq : ‖(1 / Real.sqrt 2 : ℂ)‖ ^ 2 = 1 / 2 := by
      rw [show (1 / Real.sqrt 2 : ℂ) = (((1 / Real.sqrt 2 : ℝ) : ℂ)) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, sq_abs, one_div, inv_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    rw [hsq]; norm_num⟩
/-- Membership $(1/\sqrt{2}, 1/\sqrt{2}) \in T_+ \subset S^3$. -/
theorem fin2InvSqrt2_mem_legendrianProductTorus_true :
    fin2InvSqrt2 ∈ legendrianProductTorus 2 true := by
  refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl,
    by simp [fin2InvSqrt2, productFibration_fin_two], ?_⟩
  simp only [fin2InvSqrt2, productFibration_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show (1 / Real.sqrt 2 : ℂ) = (((1 / Real.sqrt 2 : ℝ) : ℂ)) by push_cast; rfl,
    ← Complex.ofReal_mul, Complex.ofReal_re, ← sq, one_div, inv_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- Minimal Reeb chord witness on $S^3$: `hopfReebFlow` at $t = \pi/4$ (equivalently
`unitHopfReebFlow` at $t = \pi/2$) reaches $(i/\sqrt{2}, i/\sqrt{2}) \in T_-$, while
`unitHopfReebFlow` at $t = \pi/4$ is $(e^{i\pi/4}/\sqrt{2}, e^{i\pi/4}/\sqrt{2}) \notin T_-$. -/
theorem hopfReebFlow_fin2InvSqrt2_pi_div_four_mem_false :
    hopfReebFlow 2 (Real.pi / 4) fin2InvSqrt2 ∈ legendrianProductTorus 2 false ∧
      (hopfReebFlow 2 (Real.pi / 4) fin2InvSqrt2 : EuclideanSpace ℂ (Fin 2)) =
        WithLp.toLp 2 ![Complex.I / Real.sqrt 2, Complex.I / Real.sqrt 2] ∧
      unitHopfReebFlow 2 (Real.pi / 2) fin2InvSqrt2 = hopfReebFlow 2 (Real.pi / 4) fin2InvSqrt2 ∧
      unitHopfReebFlow 2 (Real.pi / 4) fin2InvSqrt2 ∉ legendrianProductTorus 2 false := by
  have hmem : hopfReebFlow 2 (Real.pi / 4) fin2InvSqrt2 ∈ legendrianProductTorus 2 false := by
    have h0 := hopfReebFlow_pi_div_two_mul_mem_false (by omega : 1 ≤ 2)
      fin2InvSqrt2_mem_legendrianProductTorus_true
    rwa [show Real.pi / (2 * ((2 : ℕ) : ℝ)) = Real.pi / 4 by push_cast; ring] at h0
  have heq : (hopfReebFlow 2 (Real.pi / 4) fin2InvSqrt2 : EuclideanSpace ℂ (Fin 2)) =
      WithLp.toLp 2 ![Complex.I / Real.sqrt 2, Complex.I / Real.sqrt 2] := by
    have hexp : Complex.exp (((2 * (Real.pi / 4) : ℝ) : ℂ) * Complex.I) = Complex.I := by
      rw [show ((2 * (Real.pi / 4) : ℝ) : ℂ) * Complex.I = (Real.pi / 2 : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_pi_div_two_mul_I]
    ext i; fin_cases i <;>
      · change Complex.exp (((2 * (Real.pi / 4) : ℝ) : ℂ) * Complex.I) * (1 / Real.sqrt 2 : ℂ) =
          Complex.I / Real.sqrt 2; rw [hexp, mul_one_div]
  have hnot : unitHopfReebFlow 2 (Real.pi / 4) fin2InvSqrt2 ∉ legendrianProductTorus 2 false := by
    rw [unitHopfReebFlow_mem_legendrianProductTorus_false_iff (by omega : 1 ≤ 2)
      fin2InvSqrt2_mem_legendrianProductTorus_true]
    rintro ⟨k, hk⟩
    have hk2 : 2 * (k : ℝ) + 1 = 1 / 2 := mul_right_cancel₀ Real.pi_ne_zero
      (by rw [← hk]; push_cast; ring)
    have hk_int : (4 * k + 1 : ℤ) = 0 := by
      exact_mod_cast (show ((4 * k + 1 : ℤ) : ℝ) = 0 by push_cast; linarith)
    omega
  exact ⟨hmem, heq, by rw [hopfReebFlow_eq_unitHopfReebFlow]; congr 1; ring, hnot⟩

/-- Concrete evaluations of `powerRadialForm 2` and `extDeriv (powerRadialOneForm 2)`. -/
theorem powerRadialForm_fin2_witness :
    powerRadialForm 2 1 Complex.I = 1 / 2 ∧
      powerRadialForm 2 4 (2 * Complex.I) = 1 ∧
      extDeriv (powerRadialOneForm 2) 1 ![1, Complex.I] = 1 / 2 := by
  refine ⟨by simp [powerRadialForm], ?_, ?_⟩
  · rw [powerRadialForm]
    have hp : (‖(4 : ℂ)‖ ^ 2) ^ ((((2 : ℕ) : ℝ) - 1) / ((2 : ℕ) : ℝ)) = 4 := by
      rw [show ‖(4 : ℂ)‖ ^ 2 = (4 : ℝ) ^ 2 by norm_num,
        show ((((2 : ℕ) : ℝ) - 1) / ((2 : ℕ) : ℝ)) = 1 / 2 by norm_num,
        ← Real.sqrt_eq_rpow, Real.sqrt_sq (by norm_num)]
    rw [hp]; simp; norm_num
  · rw [extDeriv_powerRadialOneForm_apply (by omega : 1 ≤ 2) one_ne_zero 1 Complex.I,
      powerRadialAreaForm]; simp [stdComplexSymplecticForm_apply]

/-- Vanishing of $\lambda_0$ and its action integral along the anti-diagonal fiber loop
$\theta \mapsto (e^{i\theta}, e^{-i\theta})$ in $F_{\mathrm{eq}}(1) \subset \mathbb{C}^2$. -/
theorem radialPrimitive_unitCircleAntiDiag_eq_zero (a b : ℝ) :
    let c : ℝ → EuclideanSpace ℂ (Fin 2) := fun θ ↦
      WithLp.toLp 2 ![(Circle.exp θ : ℂ), (Circle.exp (-θ) : ℂ)]
    (∀ θ, c θ ∈ equinormFiber 2 1) ∧
      (∀ θ, (stdComplexEuclideanSymplecticForm 2).radialPrimitive.1 (c θ) ![deriv c θ] = 0) ∧
      (∫ θ in a..b,
        (stdComplexEuclideanSymplecticForm 2).radialPrimitive.1 (c θ) ![deriv c θ]) = 0 := by
  intro c
  have hmem : ∀ θ, c θ ∈ equinormFiber 2 1 := fun θ ↦ ⟨by
      simp [c, productFibration_fin_two, Circle.coe_exp],
    fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [c]⟩
  have hdiff : Differentiable ℝ c :=
    ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℂ)).symm.toContinuousLinearEquiv.contDiff.comp
      (contDiff_pi.mpr fun i ↦ by
        fin_cases i
        · exact contDiff_circleExp_linear (ContinuousLinearMap.id ℝ ℝ)
        · exact contDiff_circleExp_linear (-ContinuousLinearMap.id ℝ ℝ))).differentiable (by simp)
  exact ⟨hmem, fun θ ↦ radialPrimitive_deriv_eq_zero_of_mem_equinormFiber (hdiff θ) hmem,
    intervalIntegral_radialPrimitive_eq_zero_of_mem_equinormFiber hdiff hmem a b⟩
end Witnesses

end TauCeti
end
