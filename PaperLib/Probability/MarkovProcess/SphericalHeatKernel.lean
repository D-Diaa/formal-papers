module

public import PaperLib.Probability.StochasticGeometry.SphericalCap
public import PaperLib.Probability.MarkovProcess.SphericalUltraspherical
public import Mathlib.Analysis.Analytic.Basic

import PaperLib.Geometry.Riemannian.SphereLaplacian
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Spectral Heat Kernels on Round Spheres, Ultraspherical Profile, and Heat Equation

Standard Lean axioms spectral heat-kernel theory on the unit round sphere
`S^d = Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1` (`d : ℕ`), equipped with
Laplace–Beltrami operator `Δ_{S^d}`, Riemannian surface measure `volume.toSphere`, total area
`TauCeti.roundSphereVolume d`, and uniform probability measure `uniformSphereMeasure`:

1. **Definitions and spectral summability**:
   `PaperLib.ProbabilityTheory.sphericalHeatKernel`,
   `PaperLib.ProbabilityTheory.radialHeatProfile`,
   `PaperLib.ProbabilityTheory.sphericalHeatSemigroup`, and
   `PaperLib.ProbabilityTheory.sphericalHeatMeasure`, with uniform Weierstrass convergence, joint
   continuity on `(0, ∞) × S^d × S^d`, symmetry, `O(d + 1)`-invariance, and two-point
   inner-product invariance.
2. **Spectral reproduction, unit mass, and Chapman–Kolmogorov semigroup**:
   for `Y ∈ sphericalHarmonicSubmodule (Fin (d + 1)) k`,
   `∫ y, P^{(d)}_t(x, y) Y(y) dvol = exp(-λ_{d, k} t) Y(x)`, unit integral `1`, and
   `∫ z, P^{(d)}_s(x, z) P^{(d)}_t(z, y) dvol = P^{(d)}_{s+t}(x, y)`.
3. **Entire ultraspherical radial representation and classical heat equation (`1 ≤ d`)**:
   `P^{(d)}_t(x, y) = radialHeatProfile d t ⟪x, y⟫`, where `radialHeatProfile d t` extends to
   an entire real-analytic function on `ℝ`, satisfies the exact dimension-shift derivative identity
   `deriv (radialHeatProfile d t) s = 2π exp(-d t) radialHeatProfile (d + 2) t s`, gives
   `ContMDiff (𝓡 d) 𝓘(ℝ) ⊤ (sphericalHeatKernel d t x)`, and solves
   `∂_t P^{(d)}_t(x, y) = Δ_{S^d, y} P^{(d)}_t(x, y)` everywhere on `(0, ∞) × S^d × S^d`.

## Main definitions

* `PaperLib.ProbabilityTheory.sphericalHeatKernel`,
  `PaperLib.ProbabilityTheory.radialHeatProfile`,
  `PaperLib.ProbabilityTheory.sphericalHeatSemigroup`,
  `PaperLib.ProbabilityTheory.sphericalHeatMeasure`.

## Main results

* `PaperLib.ProbabilityTheory.summable_sphericalHeatKernel_series`,
  `PaperLib.ProbabilityTheory.continuousOn_sphericalHeatKernel`,
  `PaperLib.ProbabilityTheory.sphericalHeatKernel_symm`,
  `PaperLib.ProbabilityTheory.sphericalHeatKernel_unitSphereEquiv`,
  `PaperLib.ProbabilityTheory.sphericalHeatKernel_eq_of_inner_eq`.
* `PaperLib.ProbabilityTheory.integral_sphericalHeatKernel_mul_harmonic`,
  `PaperLib.ProbabilityTheory.integral_sphericalHeatKernel`,
  `PaperLib.ProbabilityTheory.chapmanKolmogorov_sphericalHeatKernel`.
* `PaperLib.ProbabilityTheory.sphericalHeatKernel_eq_radialHeatProfile`,
  `PaperLib.ProbabilityTheory.analyticOnNhd_radialHeatProfile`,
  `PaperLib.ProbabilityTheory.hasDerivAt_radialHeatProfile`,
  `PaperLib.ProbabilityTheory.contMDiff_sphericalHeatKernel`,
  `PaperLib.ProbabilityTheory.hasDerivAt_sphericalHeatKernel_time`,
  `PaperLib.ProbabilityTheory.laplaceBeltrami_sphericalHeatKernel`,
  `PaperLib.ProbabilityTheory.hasDerivAt_sphericalHeatKernel_eq_laplaceBeltrami`.

## References

* I. Chavel, *Eigenvalues in Riemannian Geometry*, Pure and Applied Mathematics, vol. 115,
  Academic Press, 1984 (DOI: `10.1016/s0079-8169(08)x6051-9`).
* E. P. Hsu, *Stochastic Analysis on Manifolds*, Graduate Studies in Mathematics, vol. 38,
  American Mathematical Society, 2002 (DOI: `10.1090/gsm/038`).
* E. M. Stein and G. Weiss, *Introduction to Fourier Analysis on Euclidean Spaces*, Princeton
  Mathematical Series, vol. 32, Princeton University Press, 1972
  (DOI: `10.1515/9781400883899`).
* G. E. Andrews, R. Askey, and R. Roy, *Special Functions*, Encyclopedia of Mathematics and its
  Applications, vol. 71, Cambridge University Press, 1999 (DOI: `10.1017/cbo9781107325937`).
* K. Coulibaly-Pasquier and L. Miclo, *On the evolution by duality of domains on manifolds*,
  Mém. Soc. Math. Fr. (N.S.) 171 (2021) (DOI: `10.24033/msmf.479`).
-/

public section

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Module ProbabilityTheory Real Set TauCeti
open TauCeti.Probability TopologicalSpace
open scoped ContDiff ENNReal Manifold NNReal ProbabilityTheory RealInnerProductSpace Topology

namespace PaperLib.ProbabilityTheory

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-! ### 1. Definitions and Spectral Summability Bounds -/

/-- Spectral spherical heat kernel $P^{(d)}_t(x, y)$ of $\Delta_{\mathbb{S}^d}$ with respect to
Riemannian surface measure $\mathrm{vol}_{\mathbb{S}^d}$:
$(|\mathbb{S}^d|)^{-1} \sum_{k=0}^\infty \mathrm{e}^{-\lambda_{d,k} t} Z_k(y, x)$ for $t > 0$,
and $0$ for $t \le 0$. -/
@[expose] def sphericalHeatKernel (d : ℕ) (t : ℝ)
    (x y : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) : ℝ :=
  if 0 < t then
    (TauCeti.roundSphereVolume d)⁻¹ * ∑' k : ℕ,
      Real.exp (-sphericalEigenvalue d k * t) *
        (MvPolynomial.zonalHarmonic k x :
          C(sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ℝ)) y
  else 0

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.sphericalHeatKernel`. -/
theorem sphericalHeatKernel_def (d : ℕ) (t : ℝ)
    (x y : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    sphericalHeatKernel d t x y =
      if 0 < t then
        (TauCeti.roundSphereVolume d)⁻¹ * ∑' k : ℕ,
          Real.exp (-sphericalEigenvalue d k * t) *
            (MvPolynomial.zonalHarmonic k x :
              C(sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ℝ)) y
      else 0 := rfl

@[simp, grind =]
theorem sphericalHeatKernel_of_nonpos (d : ℕ) {t : ℝ} (ht : t ≤ 0)
    (x y : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    sphericalHeatKernel d t x y = 0 := by
  simp [sphericalHeatKernel_def, not_lt.mpr ht]

theorem sphericalHeatKernel_of_pos (d : ℕ) {t : ℝ} (ht : 0 < t)
    (x y : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    sphericalHeatKernel d t x y =
      (TauCeti.roundSphereVolume d)⁻¹ * ∑' k : ℕ,
        Real.exp (-sphericalEigenvalue d k * t) *
          (MvPolynomial.zonalHarmonic k x :
            C(sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ℝ)) y := by
  simp [sphericalHeatKernel_def, ht]

/-- Entire ultraspherical radial heat profile $f_{d, t}(s) = |\mathbb{S}^d|^{-1} \sum_{k=0}^\infty
\mathrm{e}^{-\lambda_{d,k} t} p_{d,k}(s)$ for $t > 0$ (`0` for $t \le 0$). -/
@[expose] def radialHeatProfile (d : ℕ) (t s : ℝ) : ℝ :=
  if 0 < t then
    (TauCeti.roundSphereVolume d)⁻¹ * ∑' k : ℕ,
      Real.exp (-sphericalEigenvalue d k * t) * (sphericalZonalPoly d k).eval s
  else 0

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.radialHeatProfile`. -/
theorem radialHeatProfile_def (d : ℕ) (t s : ℝ) :
    radialHeatProfile d t s =
      if 0 < t then
        (TauCeti.roundSphereVolume d)⁻¹ * ∑' k : ℕ,
          Real.exp (-sphericalEigenvalue d k * t) * (sphericalZonalPoly d k).eval s
      else 0 := rfl

@[simp, grind =]
theorem radialHeatProfile_of_nonpos (d : ℕ) {t : ℝ} (ht : t ≤ 0) (s : ℝ) :
    radialHeatProfile d t s = 0 := by
  simp [radialHeatProfile_def, not_lt.mpr ht]

theorem radialHeatProfile_of_pos (d : ℕ) {t : ℝ} (ht : 0 < t) (s : ℝ) :
    radialHeatProfile d t s =
      (TauCeti.roundSphereVolume d)⁻¹ * ∑' k : ℕ,
        Real.exp (-sphericalEigenvalue d k * t) * (sphericalZonalPoly d k).eval s := by
  simp [radialHeatProfile_def, ht]

/-- Heat semigroup $(T_t \varphi)(x) = \int_{\mathbb{S}^d} P^{(d)}_t(x, y) \varphi(y)\,
\mathrm{vol}_{\mathbb{S}^d}(\mathrm{d}y)$ on `S^d`. -/
@[expose] def sphericalHeatSemigroup (d : ℕ) (t : ℝ)
    (φ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) : ℝ :=
  ∫ y : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
    sphericalHeatKernel d t x y * φ y
      ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.sphericalHeatSemigroup`. -/
theorem sphericalHeatSemigroup_def (d : ℕ) (t : ℝ)
    (φ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    sphericalHeatSemigroup d t φ x =
      ∫ y : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        sphericalHeatKernel d t x y * φ y
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere := rfl

/-- Heat-kernel measure $\nu^x_t = P^{(d)}_t(x, \cdot)\,\mathrm{vol}_{\mathbb{S}^d}$ on `S^d`. -/
@[expose] def sphericalHeatMeasure (d : ℕ) (t : ℝ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    Measure (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :=
  (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere.withDensity
    (fun y ↦ ENNReal.ofReal (sphericalHeatKernel d t x y))

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.sphericalHeatMeasure`. -/
theorem sphericalHeatMeasure_def (d : ℕ) (t : ℝ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    sphericalHeatMeasure d t x =
      (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere.withDensity
        (fun y ↦ ENNReal.ofReal (sphericalHeatKernel d t x y)) := rfl

private lemma summable_exp_mul_poly (d m : ℕ) {t₀ R : ℝ} (ht₀ : 0 < t₀) (hR : 0 ≤ R) :
    Summable fun k : ℕ ↦
      Real.exp (-sphericalEigenvalue d k * t₀) * (((k : ℝ) + 1) ^ m * R ^ k) := by
  let R₁ : ℝ := max R 1
  have hR₁ : 1 ≤ R₁ := le_max_right R 1
  obtain ⟨K, hK⟩ := exists_nat_gt (Real.log (2 * R₁) / (t₀ / 4))
  let C : ℝ := (2 : ℝ) ^ m * ((m.factorial : ℝ) / (t₀ / 4) ^ m)
  have hgeom : Summable fun k : ℕ ↦ C * (1 / 2 : ℝ) ^ k :=
    (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left C
  refine Summable.of_norm_bounded_eventually_nat hgeom
    (eventually_atTop.mpr ⟨max K 2, fun k hk ↦ ?_⟩)
  have hkK : K ≤ k := (le_max_left K 2).trans hk
  have hk2 : 2 ≤ k := (le_max_right K 2).trans hk
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hpos : 0 ≤ Real.exp (-sphericalEigenvalue d k * t₀) * (((k : ℝ) + 1) ^ m * R ^ k) := by
    positivity
  rw [Real.norm_of_nonneg hpos]
  have heig : (k : ℝ) ^ 2 * t₀ / 2 ≤ sphericalEigenvalue d k * t₀ :=
    le_of_eq_of_le (by ring)
      (mul_le_mul_of_nonneg_right (sphericalEigenvalue_ge_half_sq d hk2) ht₀.le)
  have hexp_split : Real.exp (-sphericalEigenvalue d k * t₀) ≤
      Real.exp (-(k : ℝ) ^ 2 * t₀ / 4) * Real.exp (-(k : ℝ) ^ 2 * t₀ / 4) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hk_pow : ((k : ℝ) + 1) ^ m ≤ (2 : ℝ) ^ m * (k : ℝ) ^ m := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) m
  have hk_sq_pow : (k : ℝ) ^ m ≤ ((k : ℝ) ^ 2) ^ m := by
    refine pow_le_pow_left₀ (by positivity) (by nlinarith) m
  have hfac := Real.pow_div_factorial_le_exp ((k : ℝ) ^ 2 * t₀ / 4) (by positivity) m
  have hpoly_exp : Real.exp (-(k : ℝ) ^ 2 * t₀ / 4) * ((k : ℝ) + 1) ^ m ≤ C := by
    have hmul_pow : (k : ℝ) ^ m * (t₀ / 4) ^ m ≤
        (m.factorial : ℝ) * Real.exp ((k : ℝ) ^ 2 * t₀ / 4) := by
      have h1 : (k : ℝ) ^ m * (t₀ / 4) ^ m ≤ ((k : ℝ) ^ 2 * (t₀ / 4)) ^ m := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right hk_sq_pow (by positivity)
      rw [show (k : ℝ) ^ 2 * (t₀ / 4) = (k : ℝ) ^ 2 * t₀ / 4 by ring] at h1
      have h2 := mul_le_mul_of_nonneg_left hfac (Nat.cast_nonneg (α := ℝ) m.factorial)
      rw [mul_div_cancel₀ _ (by positivity)] at h2
      exact h1.trans h2
    have hle1 : Real.exp (-(k : ℝ) ^ 2 * t₀ / 4) * (k : ℝ) ^ m ≤
        (m.factorial : ℝ) / (t₀ / 4) ^ m := by
      rw [show -(k : ℝ) ^ 2 * t₀ / 4 = -((k : ℝ) ^ 2 * t₀ / 4) by ring, Real.exp_neg,
        le_div_iff₀ (by positivity), mul_assoc, inv_mul_le_iff₀ (Real.exp_pos _)]
      exact hmul_pow.trans_eq (mul_comm _ _)
    calc Real.exp (-(k : ℝ) ^ 2 * t₀ / 4) * ((k : ℝ) + 1) ^ m
        ≤ Real.exp (-(k : ℝ) ^ 2 * t₀ / 4) * ((2 : ℝ) ^ m * (k : ℝ) ^ m) :=
            mul_le_mul_of_nonneg_left hk_pow (Real.exp_pos _).le
      _ = (2 : ℝ) ^ m * (Real.exp (-(k : ℝ) ^ 2 * t₀ / 4) * (k : ℝ) ^ m) := by ring
      _ ≤ C := mul_le_mul_of_nonneg_left hle1 (by positivity)
  have htail_exp : Real.exp (-(k : ℝ) ^ 2 * t₀ / 4) * R ^ k ≤ (1 / 2 : ℝ) ^ k := by
    have hlog_le : Real.log (2 * R₁) ≤ (K : ℝ) * (t₀ / 4) :=
      ((div_lt_iff₀ (by positivity : 0 < t₀ / 4)).mp hK).le
    have hK_le : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkK
    have hkl : (k : ℝ) * Real.log (2 * R₁) ≤ (k : ℝ) ^ 2 * t₀ / 4 := by
      calc (k : ℝ) * Real.log (2 * R₁)
          ≤ (k : ℝ) * ((K : ℝ) * (t₀ / 4)) :=
              mul_le_mul_of_nonneg_left hlog_le (Nat.cast_nonneg k)
        _ ≤ (k : ℝ) * ((k : ℝ) * (t₀ / 4)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hK_le (by positivity)) (Nat.cast_nonneg k)
        _ = (k : ℝ) ^ 2 * t₀ / 4 := by ring
    have hexp_ge : (2 * R₁) ^ k ≤ Real.exp ((k : ℝ) ^ 2 * t₀ / 4) := by
      calc (2 * R₁) ^ k
          = (Real.exp (Real.log (2 * R₁))) ^ k := by rw [Real.exp_log (by positivity)]
        _ = Real.exp ((k : ℝ) * Real.log (2 * R₁)) := by rw [← Real.exp_nat_mul]
        _ ≤ Real.exp ((k : ℝ) ^ 2 * t₀ / 4) := Real.exp_le_exp.mpr hkl
    have h2R : (2 : ℝ) ^ k * R ^ k ≤ Real.exp ((k : ℝ) ^ 2 * t₀ / 4) := by
      calc (2 : ℝ) ^ k * R ^ k
          ≤ (2 : ℝ) ^ k * R₁ ^ k :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR (le_max_left R 1) k) (by positivity)
        _ = (2 * R₁) ^ k := by rw [← mul_pow]
        _ ≤ Real.exp ((k : ℝ) ^ 2 * t₀ / 4) := hexp_ge
    have hinv : Real.exp (-(k : ℝ) ^ 2 * t₀ / 4) * ((2 : ℝ) ^ k * R ^ k) ≤ 1 := by
      rw [show -(k : ℝ) ^ 2 * t₀ / 4 = -((k : ℝ) ^ 2 * t₀ / 4) by ring, Real.exp_neg]
      exact inv_mul_le_one_of_le₀ h2R (Real.exp_pos _).le
    calc Real.exp (-(k : ℝ) ^ 2 * t₀ / 4) * R ^ k
        = (Real.exp (-(k : ℝ) ^ 2 * t₀ / 4) * ((2 : ℝ) ^ k * R ^ k)) * (1 / 2 : ℝ) ^ k := by
            rw [mul_assoc _ ((2 : ℝ) ^ k * R ^ k), mul_right_comm ((2 : ℝ) ^ k) (R ^ k),
              ← mul_pow, mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0), one_pow, one_mul]
      _ ≤ 1 * (1 / 2 : ℝ) ^ k := mul_le_mul_of_nonneg_right hinv (by positivity)
      _ = (1 / 2 : ℝ) ^ k := one_mul _
  calc Real.exp (-sphericalEigenvalue d k * t₀) * (((k : ℝ) + 1) ^ m * R ^ k)
      ≤ (Real.exp (-(k : ℝ) ^ 2 * t₀ / 4) * Real.exp (-(k : ℝ) ^ 2 * t₀ / 4)) *
          (((k : ℝ) + 1) ^ m * R ^ k) := mul_le_mul_of_nonneg_right hexp_split (by positivity)
    _ = (Real.exp (-(k : ℝ) ^ 2 * t₀ / 4) * ((k : ℝ) + 1) ^ m) *
          (Real.exp (-(k : ℝ) ^ 2 * t₀ / 4) * R ^ k) := by ring
    _ ≤ C * (1 / 2 : ℝ) ^ k := mul_le_mul hpoly_exp htail_exp (by positivity) (by positivity)

private lemma abs_zonalHarmonic_le_pow (d k : ℕ)
    (x y : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    |(MvPolynomial.zonalHarmonic k x :
        C(sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ℝ)) y| ≤ ((k : ℝ) + 1) ^ d := by
  refine (MvPolynomial.abs_zonalHarmonic_apply_le k x y).trans ?_
  exact_mod_cast finrank_harmonicSubmodule_le_pow d k

private lemma norm_heatTerm_le {d k : ℕ} {t₀ t : ℝ} (ht₀ : t₀ ≤ t)
    (x y : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    ‖Real.exp (-sphericalEigenvalue d k * t) *
        (MvPolynomial.zonalHarmonic k x :
          C(sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ℝ)) y‖ ≤
      Real.exp (-sphericalEigenvalue d k * t₀) * (((k : ℝ) + 1) ^ d * (1 : ℝ) ^ k) := by
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs, one_pow, mul_one]
  refine mul_le_mul (Real.exp_le_exp.mpr ?_) (abs_zonalHarmonic_le_pow d k x y)
    (abs_nonneg _) (Real.exp_pos _).le
  have heig : 0 ≤ sphericalEigenvalue d k := sphericalEigenvalue_nonneg d k
  nlinarith

/-! ### 2. Spectral Convergence, Joint Continuity, Symmetry, and Orthogonal Invariance -/

/-- Absolute summability of the spectral series for `sphericalHeatKernel d t x y` at every
`t > 0`. -/
theorem summable_sphericalHeatKernel_series (d : ℕ) {t : ℝ} (ht : 0 < t)
    (x y : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    Summable fun k : ℕ ↦ Real.exp (-sphericalEigenvalue d k * t) *
      (MvPolynomial.zonalHarmonic k x :
        C(sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ℝ)) y :=
  Summable.of_norm_bounded (summable_exp_mul_poly d d ht zero_le_one) fun _ ↦
    norm_heatTerm_le le_rfl x y

private lemma continuous_zonalHarmonic_uncurry (d k : ℕ) :
    Continuous fun p : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ×
        sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
      (MvPolynomial.zonalHarmonic k p.1 :
        C(sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ℝ)) p.2 := by
  let b := stdOrthonormalBasis ℝ (MvPolynomial.sphericalHarmonicLpSubmodule (Fin (d + 1)) k)
  let Y (j) : C(sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ℝ) :=
    (MvPolynomial.sphericalHarmonicEquivLp k).symm (b j)
  have heq : (fun p : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ×
        sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
      (MvPolynomial.zonalHarmonic k p.1 :
        C(sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ℝ)) p.2) =
      fun p ↦ ∑ j, Y j p.2 * Y j p.1 := by
    ext p
    exact MvPolynomial.zonalHarmonic_apply_eq_sum_orthonormalBasis k b p.1 p.2
  rw [heq]
  have hterm : ∀ j, Continuous (fun p : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ×
      sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦ Y j p.2 * Y j p.1) := fun j ↦
    ((Y j).continuous.comp continuous_snd).mul ((Y j).continuous.comp continuous_fst)
  fun_prop

/-- Joint continuity of `(t, x, y) ↦ sphericalHeatKernel d t x y` on `(0, ∞) × S^d × S^d`. -/
theorem continuousOn_sphericalHeatKernel (d : ℕ) :
    ContinuousOn
      (fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ×
          sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
        sphericalHeatKernel d p.1 p.2.1 p.2.2)
      (Set.Ioi 0 ×ˢ Set.univ) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_iff_continuousAt.mpr fun p ↦ ?_
  have hp_pos : 0 < p.1.1 := p.2.1
  let t₀ : ℝ := p.1.1 / 2
  have ht₀ : 0 < t₀ := half_pos hp_pos
  have hsum_cont : ContinuousOn
      (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ×
          sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
        ∑' k : ℕ, Real.exp (-sphericalEigenvalue d k * q.1) *
          (MvPolynomial.zonalHarmonic k q.2.1 :
            C(sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ℝ)) q.2.2)
      (Set.Ici t₀ ×ˢ Set.univ) :=
    continuousOn_tsum
      (fun k ↦ ((Real.continuous_exp.comp
          (continuous_const.mul continuous_fst)).mul
        ((continuous_zonalHarmonic_uncurry d k).comp continuous_snd)).continuousOn)
      (summable_exp_mul_poly d d ht₀ zero_le_one)
      (fun _ _ hq ↦ norm_heatTerm_le hq.1 _ _)
  have hkern_on : ContinuousOn
      (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ×
          sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
        sphericalHeatKernel d q.1 q.2.1 q.2.2)
      (Set.Ioi t₀ ×ˢ Set.univ) :=
    (continuousOn_const.mul (hsum_cont.mono (prod_mono_left Set.Ioi_subset_Ici_self))).congr
      fun q hq ↦ sphericalHeatKernel_of_pos d (ht₀.trans hq.1) q.2.1 q.2.2
  have hopen : IsOpen (Set.Ioi t₀ ×ˢ
      (Set.univ : Set (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ×
        sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1))) :=
    isOpen_Ioi.prod isOpen_univ
  have hp_mem : p.1 ∈ Set.Ioi t₀ ×ˢ
      (Set.univ : Set (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ×
        sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)) := ⟨half_lt_self hp_pos, trivial⟩
  exact (hkern_on.continuousAt (hopen.mem_nhds hp_mem)).comp continuous_subtype_val.continuousAt

/-- Spatial continuity of `y ↦ sphericalHeatKernel d t x y` for every `t : ℝ` and `x ∈ S^d`. -/
@[fun_prop]
theorem continuous_sphericalHeatKernel_right (d : ℕ) (t : ℝ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    Continuous (fun y ↦ sphericalHeatKernel d t x y) := by
  by_cases ht : 0 < t
  · have hc : Continuous (fun y : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦ (t, x, y)) := by
      fun_prop
    refine (continuousOn_sphericalHeatKernel d).comp_continuous hc fun y ↦ ⟨ht, trivial⟩
  · simp_rw [sphericalHeatKernel_of_nonpos d (not_lt.mp ht)]
    exact continuous_const

/-- Symmetry of the spherical heat kernel: `P^{(d)}_t(x, y) = P^{(d)}_t(y, x)`. -/
theorem sphericalHeatKernel_symm (d : ℕ) (t : ℝ)
    (x y : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    sphericalHeatKernel d t x y = sphericalHeatKernel d t y x := by
  by_cases ht : 0 < t
  · simp_rw [sphericalHeatKernel_of_pos d ht, MvPolynomial.zonalHarmonic_symm _ x y]
  · simp [sphericalHeatKernel_of_nonpos d (not_lt.mp ht)]

/-- Orthogonal invariance of `sphericalHeatKernel`: `P^{(d)}_t(U x, U y) = P^{(d)}_t(x, y)`. -/
theorem sphericalHeatKernel_unitSphereEquiv (d : ℕ) (t : ℝ)
    (U : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)))
    (x y : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    sphericalHeatKernel d t (U.unitSphereEquiv x) (U.unitSphereEquiv y) =
      sphericalHeatKernel d t x y := by
  by_cases ht : 0 < t
  · simp_rw [sphericalHeatKernel_of_pos d ht, MvPolynomial.zonalHarmonic_map_linearIsometryEquiv]
  · simp [sphericalHeatKernel_of_nonpos d (not_lt.mp ht)]

/-- Two-point inner-product invariance: if `⟪x₁, y₁⟫ = ⟪x₂, y₂⟫`, then
`P^{(d)}_t(x₁, y₁) = P^{(d)}_t(x₂, y₂)`. -/
theorem sphericalHeatKernel_eq_of_inner_eq (d : ℕ) (t : ℝ)
    {x₁ y₁ x₂ y₂ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1}
    (hinner : ⟪(x₁ : EuclideanSpace ℝ (Fin (d + 1))), (y₁ : EuclideanSpace ℝ (Fin (d + 1)))⟫ =
      ⟪(x₂ : EuclideanSpace ℝ (Fin (d + 1))), (y₂ : EuclideanSpace ℝ (Fin (d + 1)))⟫) :
    sphericalHeatKernel d t x₁ y₁ = sphericalHeatKernel d t x₂ y₂ := by
  obtain ⟨U, rfl, rfl⟩ := exists_linearIsometryEquiv_sphere_eq_of_inner_eq hinner
  exact (sphericalHeatKernel_unitSphereEquiv d t U x₁ y₁).symm

/-! ### 3. Spectral Reproduction, Unit Mass, and Chapman–Kolmogorov Semigroup -/

private lemma integral_toSphere_zonalHarmonic_mul (d k : ℕ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    (Y : MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) k) :
    ∫ y : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        (MvPolynomial.zonalHarmonic k x).1 y * Y.1 y
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere =
      TauCeti.roundSphereVolume d * Y.1 x := by
  rw [MvPolynomial.toSphere_volume_fin_succ_eq_smul_uniformSphereMeasure, integral_smul_measure,
    ENNReal.toReal_ofReal (TauCeti.roundSphereVolume_pos d).le, smul_eq_mul,
    MvPolynomial.integral_zonalHarmonic_mul]

private lemma integral_toSphere_zonalHarmonic_mul_of_ne (d : ℕ) {k m : ℕ} (hkm : k ≠ m)
    (x : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    (Y : MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) m) :
    ∫ y : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        (MvPolynomial.zonalHarmonic k x).1 y * Y.1 y
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere = 0 := by
  obtain ⟨P, hP, hPx⟩ :=
    MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp (MvPolynomial.zonalHarmonic k x).2
  obtain ⟨Q, hQ, hQY⟩ := MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp Y.2
  rw [← hPx, ← hQY]
  exact MvPolynomial.integral_sphereEval_mul_toSphere_eq_zero_of_ne hP hQ hkm

/-- **Spectral reproduction**: for `t > 0`, `x ∈ S^d`, and any spherical harmonic
`Y ∈ sphericalHarmonicSubmodule (Fin (d + 1)) m`,
`∫ y, P^{(d)}_t(x, y) Y(y) dvol = exp(-λ_{d, m} t) Y(x)`. -/
theorem integral_sphericalHeatKernel_mul_harmonic (d m : ℕ) {t : ℝ} (ht : 0 < t)
    (x : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    (Y : MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) m) :
    ∫ y : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        sphericalHeatKernel d t x y * Y.1 y
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere =
      Real.exp (-sphericalEigenvalue d m * t) * Y.1 x := by
  let μ := (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere
  let F : ℕ → sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ := fun k y ↦
    Real.exp (-sphericalEigenvalue d k * t) * (MvPolynomial.zonalHarmonic k x).1 y * Y.1 y
  have hF_int (k : ℕ) : Integrable (F k) μ :=
    (((continuous_const.mul (MvPolynomial.zonalHarmonic k x).1.continuous).mul
      Y.1.continuous).integrable_of_hasCompactSupport (.of_compactSpace _))
  have hF_sum : Summable fun k ↦ ∫ y, ‖F k y‖ ∂μ := by
    let M : ℝ := ‖Y.1‖ * TauCeti.roundSphereVolume d
    have hM : 0 ≤ M := mul_nonneg (norm_nonneg _) (TauCeti.roundSphereVolume_pos d).le
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      ((summable_exp_mul_poly d d ht zero_le_one).mul_left M)
    have hle : ∫ y, ‖F k y‖ ∂μ ≤
        ∫ _ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
          (Real.exp (-sphericalEigenvalue d k * t) * (((k : ℝ) + 1) ^ d * (1 : ℝ) ^ k)) *
            ‖Y.1‖ ∂μ := by
      refine integral_mono (hF_int k).norm (integrable_const _) fun y ↦ ?_
      dsimp only [F]
      rw [norm_mul]
      refine mul_le_mul (norm_heatTerm_le le_rfl x y)
        (ContinuousMap.norm_coe_le_norm Y.1 y) (norm_nonneg _) (by positivity)
    rw [integral_const, MvPolynomial.toSphere_volume_fin_succ_real_univ] at hle
    simpa only [M, smul_eq_mul] using hle.trans_eq (by ring)
  have hrew : (fun y : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
        sphericalHeatKernel d t x y * Y.1 y) =
      fun y ↦ (TauCeti.roundSphereVolume d)⁻¹ * ∑' k, F k y := by
    ext y
    rw [sphericalHeatKernel_of_pos d ht, mul_assoc, ← tsum_mul_right]
  rw [hrew, integral_const_mul, ← integral_tsum_of_summable_integral_norm hF_int hF_sum]
  have hterm (k : ℕ) : ∫ y, F k y ∂μ =
      if k = m then
        Real.exp (-sphericalEigenvalue d m * t) * (TauCeti.roundSphereVolume d * Y.1 x)
      else 0 := by
    have hmul : F k = fun y ↦ Real.exp (-sphericalEigenvalue d k * t) *
        ((MvPolynomial.zonalHarmonic k x).1 y * Y.1 y) := by
      ext y; dsimp [F]; ring
    rw [hmul, integral_const_mul]
    by_cases hkm : k = m
    · subst hkm
      rw [ite_eq_left rfl, integral_toSphere_zonalHarmonic_mul d k x Y]
    · rw [ite_eq_right hkm, integral_toSphere_zonalHarmonic_mul_of_ne d hkm x Y, mul_zero]
  simp_rw [hterm, tsum_ite_eq]
  have hvol : TauCeti.roundSphereVolume d ≠ 0 := (TauCeti.roundSphereVolume_pos d).ne'
  field_simp [hvol]

/-- Unit total mass of the spherical heat kernel:
`∫ y, P^{(d)}_t(x, y) dvol = 1` for all `d : ℕ`, `t > 0`, and `x ∈ S^d`. -/
theorem integral_sphericalHeatKernel (d : ℕ) {t : ℝ} (ht : 0 < t)
    (x : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    ∫ y : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, sphericalHeatKernel d t x y
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere = 1 := by
  have hY₀ : (1 : C(sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ℝ)) ∈
      MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) 0 := by
    simpa using MvPolynomial.sphereEval_one_mem_sphericalHarmonicSubmodule_zero (σ := Fin (d + 1))
  let Y₀ : MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) 0 := ⟨1, hY₀⟩
  simpa [Y₀] using integral_sphericalHeatKernel_mul_harmonic d 0 ht x Y₀

/-- **Chapman–Kolmogorov semigroup identity**: for all `d : ℕ`, `s > 0`, `t > 0`, and `x, y ∈ S^d`,
`∫ z, P^{(d)}_s(x, z) P^{(d)}_t(z, y) dvol = P^{(d)}_{s+t}(x, y)`. -/
theorem chapmanKolmogorov_sphericalHeatKernel (d : ℕ) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (x y : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    ∫ z : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        sphericalHeatKernel d s x z * sphericalHeatKernel d t z y
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere =
      sphericalHeatKernel d (s + t) x y := by
  let μ := (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere
  let F : ℕ → sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ := fun k z ↦
    sphericalHeatKernel d s x z * (Real.exp (-sphericalEigenvalue d k * t) *
      (MvPolynomial.zonalHarmonic k y).1 z)
  have hF_int (k : ℕ) : Integrable (F k) μ :=
    ((continuous_sphericalHeatKernel_right d s x).mul
      (continuous_const.mul
        (MvPolynomial.zonalHarmonic k y).1.continuous)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  obtain ⟨z₀, -, hz₀⟩ := isCompact_univ.exists_isMaxOn
    ⟨x, mem_univ x⟩ (continuous_sphericalHeatKernel_right d s x).continuousOn.norm
  have hF_sum : Summable fun k ↦ ∫ z, ‖F k z‖ ∂μ := by
    let M : ℝ := ‖sphericalHeatKernel d s x z₀‖ * TauCeti.roundSphereVolume d
    have hM : 0 ≤ M := mul_nonneg (norm_nonneg _) (TauCeti.roundSphereVolume_pos d).le
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      ((summable_exp_mul_poly d d ht zero_le_one).mul_left M)
    have hle : ∫ z, ‖F k z‖ ∂μ ≤
        ∫ _ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
          ‖sphericalHeatKernel d s x z₀‖ *
            (Real.exp (-sphericalEigenvalue d k * t) * (((k : ℝ) + 1) ^ d * (1 : ℝ) ^ k)) ∂μ := by
      refine integral_mono (hF_int k).norm (integrable_const _) fun z ↦ ?_
      dsimp only [F]
      rw [norm_mul]
      exact mul_le_mul (hz₀ (mem_univ z)) (norm_heatTerm_le le_rfl y z) (norm_nonneg _)
        (norm_nonneg _)
    rw [integral_const, MvPolynomial.toSphere_volume_fin_succ_real_univ] at hle
    simpa only [M, smul_eq_mul] using hle.trans_eq (by ring)
  have hrew : (fun z : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
        sphericalHeatKernel d s x z * sphericalHeatKernel d t z y) =
      fun z ↦ (TauCeti.roundSphereVolume d)⁻¹ * ∑' k, F k z := by
    ext z
    rw [sphericalHeatKernel_symm d t z y, sphericalHeatKernel_of_pos d ht,
      mul_left_comm, ← tsum_mul_left]
  rw [hrew, integral_const_mul, ← integral_tsum_of_summable_integral_norm hF_int hF_sum,
    sphericalHeatKernel_of_pos d (add_pos hs ht)]
  congr 1
  refine tsum_congr fun k ↦ ?_
  have hrew_k : F k = fun z ↦ Real.exp (-sphericalEigenvalue d k * t) *
      (sphericalHeatKernel d s x z * (MvPolynomial.zonalHarmonic k y).1 z) := by
    ext z; dsimp [F]; ring
  rw [hrew_k, integral_const_mul,
    integral_sphericalHeatKernel_mul_harmonic d k hs x (MvPolynomial.zonalHarmonic k y),
    MvPolynomial.zonalHarmonic_symm k y x, mul_add, Real.exp_add]
  ring

/-! ### 4. Ultraspherical Identity, Entire Radial Profile, and Heat Equation (`1 ≤ d`) -/

/-- **Ultraspherical representation (`1 ≤ d`)**: `P^{(d)}_t(x, y) = radialHeatProfile d t ⟪x, y⟫`
for all `t : ℝ` and `x, y ∈ S^d`. -/
theorem sphericalHeatKernel_eq_radialHeatProfile {d : ℕ} (hd : 1 ≤ d) (t : ℝ)
    (x y : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    sphericalHeatKernel d t x y =
      radialHeatProfile d t
        ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (y : EuclideanSpace ℝ (Fin (d + 1)))⟫ := by
  by_cases ht : 0 < t
  · simp_rw [sphericalHeatKernel_of_pos d ht, radialHeatProfile_of_pos d ht,
      zonalHarmonic_eq_eval_sphericalZonalPoly hd]
  · simp [not_lt.mp ht]

private lemma summable_zonalCoeff_mul_pow {d : ℕ} (hd : 1 ≤ d) {t R : ℝ} (ht : 0 < t)
    (hR : 0 ≤ R) :
    Summable fun p : Σ _ : ℕ, ℕ ↦
      Real.exp (-sphericalEigenvalue d p.1 * t) *
        sphericalZonalCoeff d p.1 p.2 * ((-1 / 2 : ℝ) ^ p.2 * R ^ p.2) := by
  let u : ℕ → ℝ := fun k ↦
    (2 : ℝ) ^ d * (Real.exp (-sphericalEigenvalue d k * t) *
      (((k : ℝ) + 1) ^ (d + 1) * (16 * (R + 1)) ^ k))
  have hu : Summable u :=
    (summable_exp_mul_poly d (d + 1) (t₀ := t) (R := 16 * (R + 1)) ht
      (by positivity)).mul_left ((2 : ℝ) ^ d)
  refine ((summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)).mpr ⟨fun k ↦ ?_, ?_⟩).of_norm
  · refine summable_of_ne_finset_zero (s := Finset.range (k + 1)) fun j hj ↦ ?_
    rw [Finset.mem_range, not_lt] at hj
    simp [sphericalZonalCoeff_eq_zero_of_gt d k hj]
  · refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _)
      (fun k ↦ ?_) hu
    have htsum : ∑' j : ℕ, ‖Real.exp (-sphericalEigenvalue d k * t) *
          sphericalZonalCoeff d k j * ((-1 / 2 : ℝ) ^ j * R ^ j)‖ =
        ∑ j ∈ Finset.range (k + 1), ‖Real.exp (-sphericalEigenvalue d k * t) *
          sphericalZonalCoeff d k j * ((-1 / 2 : ℝ) ^ j * R ^ j)‖ := by
      refine tsum_eq_sum fun j hj ↦ ?_
      rw [Finset.mem_range, not_lt] at hj
      simp [sphericalZonalCoeff_eq_zero_of_gt d k hj]
    rw [htsum]
    have hterm : ∀ j ∈ Finset.range (k + 1),
        ‖Real.exp (-sphericalEigenvalue d k * t) *
          sphericalZonalCoeff d k j * ((-1 / 2 : ℝ) ^ j * R ^ j)‖ ≤
        (2 : ℝ) ^ d * (Real.exp (-sphericalEigenvalue d k * t) *
          (((k : ℝ) + 1) ^ d * (16 * (R + 1)) ^ k)) := fun j hj ↦ by
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs,
        norm_mul, norm_pow, norm_pow, Real.norm_eq_abs, Real.norm_of_nonneg hR]
      have ha : |sphericalZonalCoeff d k j| ≤
          ((k : ℝ) + 1) ^ d * (2 : ℝ) ^ (4 * k + d) :=
        (abs_sphericalZonalCoeff_le hd k j).trans
          (mul_le_mul_of_nonneg_right (mod_cast finrank_harmonicSubmodule_le_pow d k)
            (by positivity))
      have hhalf : |(-1 / 2 : ℝ)| ^ j ≤ 1 := pow_le_one₀ (abs_nonneg _) (by norm_num)
      have hpow2 : (2 : ℝ) ^ (4 * k + d) = (2 : ℝ) ^ d * (16 : ℝ) ^ k := by
        rw [pow_add, pow_mul, mul_comm]
        norm_num
      have hRk : R ^ j ≤ (R + 1) ^ k :=
        (pow_le_pow_left₀ hR (by linarith) j).trans (pow_le_pow_right₀ (by linarith) hjk)
      calc Real.exp (-sphericalEigenvalue d k * t) * |sphericalZonalCoeff d k j| *
            (|(-1 / 2 : ℝ)| ^ j * R ^ j)
          ≤ Real.exp (-sphericalEigenvalue d k * t) *
              (((k : ℝ) + 1) ^ d * (2 : ℝ) ^ (4 * k + d)) * (1 * (R + 1) ^ k) :=
            mul_le_mul (mul_le_mul_of_nonneg_left ha (Real.exp_pos _).le)
              (mul_le_mul hhalf hRk (by positivity) zero_le_one) (by positivity) (by positivity)
        _ = (2 : ℝ) ^ d * (Real.exp (-sphericalEigenvalue d k * t) *
              (((k : ℝ) + 1) ^ d * (16 * (R + 1)) ^ k)) := by
            rw [hpow2, mul_pow]; ring
    calc ∑ j ∈ Finset.range (k + 1), ‖Real.exp (-sphericalEigenvalue d k * t) *
            sphericalZonalCoeff d k j * ((-1 / 2 : ℝ) ^ j * R ^ j)‖
        ≤ ∑ _j ∈ Finset.range (k + 1), (2 : ℝ) ^ d * (Real.exp (-sphericalEigenvalue d k * t) *
            (((k : ℝ) + 1) ^ d * (16 * (R + 1)) ^ k)) := Finset.sum_le_sum hterm
      _ = u k := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          dsimp only [u]; rw [pow_succ']; push_cast; ring

private lemma summable_exp_mul_zonalCoeff {d : ℕ} (hd : 1 ≤ d) {t : ℝ} (ht : 0 < t) (j : ℕ) :
    Summable fun k : ℕ ↦ ‖Real.exp (-sphericalEigenvalue d k * t) * sphericalZonalCoeff d k j‖ := by
  have hu : Summable fun k : ℕ ↦ (2 : ℝ) ^ d *
      (Real.exp (-sphericalEigenvalue d k * t) * (((k : ℝ) + 1) ^ d * (16 : ℝ) ^ k)) :=
    (summable_exp_mul_poly d d (t₀ := t) (R := (16 : ℝ)) ht (by positivity)).mul_left
      ((2 : ℝ) ^ d)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hu
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
  have ha : |sphericalZonalCoeff d k j| ≤ ((k : ℝ) + 1) ^ d * (2 : ℝ) ^ (4 * k + d) :=
    (abs_sphericalZonalCoeff_le hd k j).trans
      (mul_le_mul_of_nonneg_right (mod_cast finrank_harmonicSubmodule_le_pow d k) (by positivity))
  have hpow2 : (2 : ℝ) ^ (4 * k + d) = (2 : ℝ) ^ d * (16 : ℝ) ^ k := by
    rw [pow_add, pow_mul, mul_comm]; norm_num
  calc Real.exp (-sphericalEigenvalue d k * t) * |sphericalZonalCoeff d k j|
      ≤ Real.exp (-sphericalEigenvalue d k * t) * (((k : ℝ) + 1) ^ d * (2 : ℝ) ^ (4 * k + d)) :=
        mul_le_mul_of_nonneg_left ha (Real.exp_pos _).le
    _ = (2 : ℝ) ^ d *
          (Real.exp (-sphericalEigenvalue d k * t) * (((k : ℝ) + 1) ^ d * (16 : ℝ) ^ k)) := by
        rw [hpow2]; ring

/-- **Entire real-analyticity (`1 ≤ d`)**: for every `t > 0`, `radialHeatProfile d t` is
real-analytic everywhere on `ℝ`. -/
theorem analyticOnNhd_radialHeatProfile {d : ℕ} (hd : 1 ≤ d) {t : ℝ} (ht : 0 < t) :
    AnalyticOnNhd ℝ (radialHeatProfile d t) Set.univ := by
  let c : ℕ → ℝ := fun j ↦ (TauCeti.roundSphereVolume d)⁻¹ * (-1 / 2 : ℝ) ^ j *
    ∑' k : ℕ, Real.exp (-sphericalEigenvalue d k * t) * sphericalZonalCoeff d k j
  let p : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ c
  have hsum_R (R : ℝ≥0) : Summable fun j : ℕ ↦ ‖p j‖ * (R : ℝ) ^ j := by
    simp only [p, FormalMultilinearSeries.ofScalars_norm]
    have hsig := summable_zonalCoeff_mul_pow hd ht R.coe_nonneg
    have hcomp : Summable fun j : ℕ ↦ (TauCeti.roundSphereVolume d)⁻¹ *
        ∑' k : ℕ, ‖Real.exp (-sphericalEigenvalue d k * t) *
          sphericalZonalCoeff d k j * ((-1 / 2 : ℝ) ^ j * (R : ℝ) ^ j)‖ := by
      let e : (Σ _ : ℕ, ℕ) ≃ (Σ _ : ℕ, ℕ) :=
        { toFun := fun q ↦ ⟨q.2, q.1⟩
          invFun := fun q ↦ ⟨q.2, q.1⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
      have he := e.summable_iff.mpr hsig.norm
      exact (((summable_sigma_of_nonneg fun _ ↦ norm_nonneg _).mp he).2).mul_left _
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun j ↦ ?_) hcomp
    rw [Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr (TauCeti.roundSphereVolume_pos d).le)]
    have hts : |∑' k : ℕ, Real.exp (-sphericalEigenvalue d k * t) * sphericalZonalCoeff d k j| *
        (|(-1 / 2 : ℝ) ^ j| * (R : ℝ) ^ j) ≤
        ∑' k : ℕ, ‖Real.exp (-sphericalEigenvalue d k * t) *
          sphericalZonalCoeff d k j * ((-1 / 2 : ℝ) ^ j * (R : ℝ) ^ j)‖ := by
      have hbd : |∑' k : ℕ, Real.exp (-sphericalEigenvalue d k * t) * sphericalZonalCoeff d k j| ≤
          ∑' k : ℕ, ‖Real.exp (-sphericalEigenvalue d k * t) * sphericalZonalCoeff d k j‖ :=
        norm_tsum_le_tsum_norm (summable_exp_mul_zonalCoeff hd ht j)
      calc |∑' k : ℕ, Real.exp (-sphericalEigenvalue d k * t) * sphericalZonalCoeff d k j| *
            (|(-1 / 2 : ℝ) ^ j| * (R : ℝ) ^ j)
          ≤ (∑' k : ℕ, ‖Real.exp (-sphericalEigenvalue d k * t) * sphericalZonalCoeff d k j‖) *
              (|(-1 / 2 : ℝ) ^ j| * (R : ℝ) ^ j) := by gcongr
        _ = (∑' k : ℕ, ‖Real.exp (-sphericalEigenvalue d k * t) * sphericalZonalCoeff d k j‖) *
              ‖(-1 / 2 : ℝ) ^ j * (R : ℝ) ^ j‖ := by
            rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg R.coe_nonneg _)]
        _ = ∑' k : ℕ, ‖Real.exp (-sphericalEigenvalue d k * t) *
              sphericalZonalCoeff d k j * ((-1 / 2 : ℝ) ^ j * (R : ℝ) ^ j)‖ := by
            rw [← tsum_mul_right]
            simp_rw [← norm_mul]
    calc (TauCeti.roundSphereVolume d)⁻¹ * |(-1 / 2 : ℝ) ^ j| *
          |∑' k : ℕ, Real.exp (-sphericalEigenvalue d k * t) * sphericalZonalCoeff d k j| *
          (R : ℝ) ^ j
        = (TauCeti.roundSphereVolume d)⁻¹ *
            (|∑' k : ℕ, Real.exp (-sphericalEigenvalue d k * t) * sphericalZonalCoeff d k j| *
              (|(-1 / 2 : ℝ) ^ j| * (R : ℝ) ^ j)) := by ring
      _ ≤ (TauCeti.roundSphereVolume d)⁻¹ *
            ∑' k : ℕ, ‖Real.exp (-sphericalEigenvalue d k * t) *
              sphericalZonalCoeff d k j * ((-1 / 2 : ℝ) ^ j * (R : ℝ) ^ j)‖ := by
          gcongr
          exact inv_nonneg.mpr (TauCeti.roundSphereVolume_pos d).le
  have hrad : p.radius = ⊤ :=
    ENNReal.eq_top_of_forall_nnreal_le fun R ↦ p.le_radius_of_summable (hsum_R R)
  have hp_an : AnalyticOnNhd ℝ p.sum Set.univ := by
    have hball := (p.hasFPowerSeriesOnBall (hrad ▸ ENNReal.zero_lt_top)).analyticOnNhd
    simpa [hrad, Metric.eball_top] using hball
  have hcomp : AnalyticOnNhd ℝ (fun s : ℝ ↦ p.sum (s - 1)) Set.univ :=
    hp_an.comp (analyticOnNhd_id.sub analyticOnNhd_const) (Set.mapsTo_univ _ _)
  refine hcomp.congr isOpen_univ fun s _ ↦ ?_
  let f : ℕ → ℕ → ℝ := fun k j ↦ Real.exp (-sphericalEigenvalue d k * t) *
    sphericalZonalCoeff d k j * ((-1 / 2 : ℝ) ^ j * (s - 1) ^ j)
  have hf_sum : Summable (Function.uncurry f) := by
    have hsig : Summable fun q : Σ _ : ℕ, ℕ ↦ ‖f q.1 q.2‖ := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun q ↦ ?_)
        (summable_zonalCoeff_mul_pow hd ht (abs_nonneg (s - 1))).norm
      simp only [f, norm_mul, norm_pow, Real.norm_eq_abs, abs_abs, le_rfl]
    exact (Equiv.sigmaEquivProd ℕ ℕ).symm.summable_iff.mpr hsig.of_norm
  have hf_comm := hf_sum.tsum_comm' (fun k ↦ by
      refine summable_of_ne_finset_zero (s := Finset.range (k + 1)) fun j hj ↦ ?_
      rw [Finset.mem_range, not_lt] at hj
      simp [f, sphericalZonalCoeff_eq_zero_of_gt d k hj])
    (fun j ↦ ((summable_exp_mul_zonalCoeff hd ht j).of_norm).mul_right _)
  have hlhs : p.sum (s - 1) = (TauCeti.roundSphereVolume d)⁻¹ * ∑' j : ℕ, ∑' k : ℕ, f k j := by
    change FormalMultilinearSeries.ofScalarsSum c (s - 1) = _
    rw [FormalMultilinearSeries.ofScalars_sum_eq]
    simp_rw [smul_eq_mul, c, mul_assoc]
    rw [tsum_mul_left]
    congr 1
    refine tsum_congr fun j ↦ ?_
    dsimp only [f]
    rw [← tsum_mul_right, ← tsum_mul_left]
    refine tsum_congr fun k ↦ by ring
  have hrhs : radialHeatProfile d t s =
      (TauCeti.roundSphereVolume d)⁻¹ * ∑' k : ℕ, ∑' j : ℕ, f k j := by
    rw [radialHeatProfile_of_pos d ht]
    congr 1
    refine tsum_congr fun k ↦ ?_
    rw [tsum_eq_sum (s := Finset.range (k + 1)) fun j hj ↦ by
      rw [Finset.mem_range, not_lt] at hj
      simp [f, sphericalZonalCoeff_eq_zero_of_gt d k hj], sphericalZonalPoly_def,
      Polynomial.eval_finsetSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [f]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_X]
    have hlin : (1 / 2 * (1 - s)) ^ j = (-1 / 2 : ℝ) ^ j * (s - 1) ^ j := by
      rw [← mul_pow]; congr 1; ring
    rw [hlin]; ring
  rw [hrhs, hlhs, hf_comm]

private lemma abs_eval_sphericalZonalPoly_le {d : ℕ} (hd : 1 ≤ d) (k : ℕ) {s R : ℝ}
    (hR : 0 ≤ R) (hs : |s| ≤ R) :
    |(sphericalZonalPoly d k).eval s| ≤
      (2 : ℝ) ^ d * (((k : ℝ) + 1) ^ (d + 1) * (16 * (1 + R)) ^ k) := by
  rw [sphericalZonalPoly_def, Polynomial.eval_finsetSum]
  have hterm : ∀ j ∈ Finset.range (k + 1),
      |(Polynomial.C (sphericalZonalCoeff d k j) *
          (Polynomial.C (1 / 2 : ℝ) * (1 - Polynomial.X)) ^ j).eval s| ≤
        (2 : ℝ) ^ d * (((k : ℝ) + 1) ^ d * (16 * (1 + R)) ^ k) := fun j hj ↦ by
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_X, abs_mul, abs_pow]
    have ha : |sphericalZonalCoeff d k j| ≤ ((k : ℝ) + 1) ^ d * (2 : ℝ) ^ (4 * k + d) :=
      (abs_sphericalZonalCoeff_le hd k j).trans
        (mul_le_mul_of_nonneg_right (mod_cast finrank_harmonicSubmodule_le_pow d k) (by positivity))
    have hbase : |1 / 2 * (1 - s)| ≤ 1 + R := by
      calc |1 / 2 * (1 - s)| = (1 / 2 : ℝ) * |1 - s| := by rw [abs_mul]; norm_num
        _ ≤ 1 * (1 + |s|) :=
            mul_le_mul (by norm_num) ((abs_sub 1 s).trans_eq (by rw [abs_one]))
              (abs_nonneg _) zero_le_one
        _ ≤ 1 + R := by linarith
    have hpow : (|(1 / 2 : ℝ)| * |1 - s|) ^ j ≤ (1 + R) ^ k := by
      rw [← abs_mul]
      exact (pow_le_pow_left₀ (abs_nonneg _) hbase j).trans (pow_le_pow_right₀ (by linarith) hjk)
    have hpow2 : (2 : ℝ) ^ (4 * k + d) = (2 : ℝ) ^ d * (16 : ℝ) ^ k := by
      rw [pow_add, pow_mul, mul_comm]; norm_num
    calc |sphericalZonalCoeff d k j| * (|(1 / 2 : ℝ)| * |1 - s|) ^ j
        ≤ (((k : ℝ) + 1) ^ d * (2 : ℝ) ^ (4 * k + d)) * (1 + R) ^ k :=
          mul_le_mul ha hpow (by positivity) (by positivity)
      _ = (2 : ℝ) ^ d * (((k : ℝ) + 1) ^ d * (16 * (1 + R)) ^ k) := by
          rw [hpow2, mul_pow]; ring
  calc |∑ j ∈ Finset.range (k + 1), (Polynomial.C (sphericalZonalCoeff d k j) *
          (Polynomial.C (1 / 2 : ℝ) * (1 - Polynomial.X)) ^ j).eval s|
      ≤ ∑ j ∈ Finset.range (k + 1), |(Polynomial.C (sphericalZonalCoeff d k j) *
          (Polynomial.C (1 / 2 : ℝ) * (1 - Polynomial.X)) ^ j).eval s| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Finset.range (k + 1),
          (2 : ℝ) ^ d * (((k : ℝ) + 1) ^ d * (16 * (1 + R)) ^ k) := Finset.sum_le_sum hterm
    _ = (2 : ℝ) ^ d * (((k : ℝ) + 1) ^ (d + 1) * (16 * (1 + R)) ^ k) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, pow_succ']; push_cast; ring

private lemma abs_eval_deriv_sphericalZonalPoly_le {d' : ℕ} (hd' : 1 ≤ d') (k : ℕ) {s R : ℝ}
    (hR : 0 ≤ R) (hs : |s| ≤ R) :
    |(sphericalZonalPoly d' k).derivative.eval s| ≤
      (2 : ℝ) ^ (d' + 2) * ((d' : ℝ) + 1) * (((k : ℝ) + 1) ^ (d' + 3) * (16 * (1 + R)) ^ k) := by
  rcases k with _ | m
  · rw [sphericalZonalPoly_def, Finset.sum_range_one, pow_zero, mul_one,
      Polynomial.derivative_C, Polynomial.eval_zero, abs_zero]
    positivity
  · rw [derivative_sphericalZonalPoly_succ hd' m, Polynomial.eval_mul, Polynomial.eval_C,
      abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (d' : ℝ) + 1)]
    have hpoly := abs_eval_sphericalZonalPoly_le (by omega : 1 ≤ d' + 2) m hR hs
    have hm1 : ((m : ℝ) + 1) ^ ((d' + 2 : ℕ) + 1) ≤ ((m + 1 : ℕ) + 1 : ℝ) ^ (d' + 3) := by
      rw [show (d' + 2 : ℕ) + 1 = d' + 3 from by omega]
      exact pow_le_pow_left₀ (by positivity) (by push_cast; linarith) _
    have hpow_le : (16 * (1 + R)) ^ m ≤ (16 * (1 + R)) ^ (m + 1) :=
      pow_le_pow_right₀ (by linarith) (Nat.le_succ m)
    calc ((d' : ℝ) + 1) * |(sphericalZonalPoly (d' + 2) m).eval s|
        ≤ ((d' : ℝ) + 1) * ((2 : ℝ) ^ (d' + 2) *
            (((m : ℝ) + 1) ^ ((d' + 2 : ℕ) + 1) * (16 * (1 + R)) ^ m)) := by gcongr
      _ ≤ ((d' : ℝ) + 1) * ((2 : ℝ) ^ (d' + 2) *
            (((m + 1 : ℕ) + 1 : ℝ) ^ (d' + 3) * (16 * (1 + R)) ^ (m + 1))) := by gcongr
      _ = (2 : ℝ) ^ (d' + 2) * ((d' : ℝ) + 1) *
            (((m + 1 : ℕ) + 1 : ℝ) ^ (d' + 3) * (16 * (1 + R)) ^ (m + 1)) := by ring

/-- Dimension-`2` shift formula for unit sphere area:
`|S^{d+2}| = 2 π / (d + 1) * |S^d|`. -/
theorem roundSphereVolume_add_two (d : ℕ) :
    TauCeti.roundSphereVolume (d + 2) =
      2 * Real.pi / ((d : ℝ) + 1) * TauCeti.roundSphereVolume d := by
  rw [TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma,
    TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma]
  have hd_pos : (0 : ℝ) < ((d : ℝ) + 1) / 2 := by positivity
  have hpi : Real.pi ^ ((((d + 2 : ℕ) : ℝ) + 1) / 2) =
      Real.pi ^ (((d : ℝ) + 1) / 2) * Real.pi := by
    rw [show (((d + 2 : ℕ) : ℝ) + 1) / 2 = ((d : ℝ) + 1) / 2 + 1 by push_cast; ring,
      Real.rpow_add Real.pi_pos, Real.rpow_one]
  have hgam : Real.Gamma ((((d + 2 : ℕ) : ℝ) + 1) / 2) =
      (((d : ℝ) + 1) / 2) * Real.Gamma (((d : ℝ) + 1) / 2) := by
    rw [show (((d + 2 : ℕ) : ℝ) + 1) / 2 = ((d : ℝ) + 1) / 2 + 1 by push_cast; ring,
      Real.Gamma_add_one hd_pos.ne']
  have hGne : Real.Gamma (((d : ℝ) + 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hd_pos).ne'
  rw [hpi, hgam]
  field_simp [hGne, hd_pos.ne']

private lemma radialHeatProfile_hasDerivAt_aux {d : ℕ} (hd : 1 ≤ d) {t : ℝ} (ht : 0 < t)
    (s : ℝ) :
    HasDerivAt (radialHeatProfile d t)
        (2 * Real.pi * Real.exp (-(d : ℝ) * t) * radialHeatProfile (d + 2) t s) s ∧
      HasDerivAt (radialHeatProfile d t)
        ((TauCeti.roundSphereVolume d)⁻¹ * ∑' k : ℕ, Real.exp (-sphericalEigenvalue d k * t) *
          (sphericalZonalPoly d k).derivative.eval s) s := by
  let R : ℝ := |s| + 1
  have hR : 0 ≤ R := by positivity
  let u : ℕ → ℝ := fun k ↦
    (2 : ℝ) ^ (d + 2) * ((d : ℝ) + 1) * (Real.exp (-sphericalEigenvalue d k * t) *
      (((k : ℝ) + 1) ^ (d + 3) * (16 * (1 + R)) ^ k))
  have hu : Summable u :=
    (summable_exp_mul_poly d (d + 3) (t₀ := t) (R := 16 * (1 + R)) ht
      (by positivity)).mul_left ((2 : ℝ) ^ (d + 2) * ((d : ℝ) + 1))
  have hderiv_k (k : ℕ) (z : ℝ) (_ : z ∈ Metric.ball s 1) :
      HasDerivAt
        (fun x : ℝ ↦ Real.exp (-sphericalEigenvalue d k * t) * (sphericalZonalPoly d k).eval x)
        (Real.exp (-sphericalEigenvalue d k * t) * (sphericalZonalPoly d k).derivative.eval z) z :=
    ((sphericalZonalPoly d k).hasDerivAt z).const_mul _
  have hbd (k : ℕ) (z : ℝ) (hz : z ∈ Metric.ball s 1) :
      ‖Real.exp (-sphericalEigenvalue d k * t) * (sphericalZonalPoly d k).derivative.eval z‖ ≤
        u k := by
    have hzR : |z| ≤ R := by
      have hd1 : |z - s| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hz
      have htri : |z| ≤ |z - s| + |s| := by simpa [sub_add_cancel] using abs_add_le (z - s) s
      dsimp only [R]; linarith
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
    calc Real.exp (-sphericalEigenvalue d k * t) * |(sphericalZonalPoly d k).derivative.eval z|
        ≤ Real.exp (-sphericalEigenvalue d k * t) * ((2 : ℝ) ^ (d + 2) * ((d : ℝ) + 1) *
            (((k : ℝ) + 1) ^ (d + 3) * (16 * (1 + R)) ^ k)) :=
          mul_le_mul_of_nonneg_left (abs_eval_deriv_sphericalZonalPoly_le hd k hR hzR)
            (Real.exp_pos _).le
      _ = u k := by dsimp only [u]; ring
  have hsum0 : Summable fun k : ℕ ↦
      Real.exp (-sphericalEigenvalue d k * t) * (sphericalZonalPoly d k).eval s := by
    have h0 := (summable_exp_mul_poly d (d + 1) (t₀ := t) (R := 16 * (1 + R)) ht
      (by positivity)).mul_left ((2 : ℝ) ^ d)
    refine Summable.of_norm_bounded h0 fun k ↦ ?_
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
    have hsR : |s| ≤ R := by dsimp only [R]; linarith [abs_nonneg s]
    have hpoly := abs_eval_sphericalZonalPoly_le hd k hR hsR
    simpa [mul_assoc, mul_left_comm] using mul_le_mul_of_nonneg_left hpoly (Real.exp_pos _).le
  have hts : HasDerivAt (fun x : ℝ ↦ ∑' k : ℕ,
        Real.exp (-sphericalEigenvalue d k * t) * (sphericalZonalPoly d k).eval x)
      (∑' k : ℕ, Real.exp (-sphericalEigenvalue d k * t) *
        (sphericalZonalPoly d k).derivative.eval s) s :=
    hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball (convex_ball s 1).isPreconnected
      hderiv_k hbd (Metric.mem_ball_self zero_lt_one) hsum0 (Metric.mem_ball_self zero_lt_one)
  have hprof : HasDerivAt (radialHeatProfile d t)
      ((TauCeti.roundSphereVolume d)⁻¹ * ∑' k : ℕ, Real.exp (-sphericalEigenvalue d k * t) *
        (sphericalZonalPoly d k).derivative.eval s) s := by
    have heq : radialHeatProfile d t = fun x ↦ (TauCeti.roundSphereVolume d)⁻¹ *
        ∑' k : ℕ, Real.exp (-sphericalEigenvalue d k * t) * (sphericalZonalPoly d k).eval x :=
      funext fun x ↦ radialHeatProfile_of_pos d ht x
    rw [heq]; exact hts.const_mul _
  have hshift : (TauCeti.roundSphereVolume d)⁻¹ * ∑' k : ℕ,
        Real.exp (-sphericalEigenvalue d k * t) * (sphericalZonalPoly d k).derivative.eval s =
      2 * Real.pi * Real.exp (-(d : ℝ) * t) * radialHeatProfile (d + 2) t s := by
    have hsumm : Summable fun k : ℕ ↦
        Real.exp (-sphericalEigenvalue d k * t) * (sphericalZonalPoly d k).derivative.eval s :=
      Summable.of_norm_bounded hu fun k ↦ hbd k s (Metric.mem_ball_self zero_lt_one)
    rw [hsumm.tsum_eq_zero_add, show (sphericalZonalPoly d 0).derivative = 0 by
        rw [sphericalZonalPoly_def]; simp, Polynomial.eval_zero, mul_zero, zero_add]
    have hrew : (fun m : ℕ ↦ Real.exp (-sphericalEigenvalue d (m + 1) * t) *
          (sphericalZonalPoly d (m + 1)).derivative.eval s) =
        fun m : ℕ ↦ (((d : ℝ) + 1) * Real.exp (-(d : ℝ) * t)) *
          (Real.exp (-sphericalEigenvalue (d + 2) m * t) *
            (sphericalZonalPoly (d + 2) m).eval s) := by
      ext m
      rw [derivative_sphericalZonalPoly_succ hd m, sphericalEigenvalue_add_two d m,
        Polynomial.eval_mul, Polynomial.eval_C,
        show -(sphericalEigenvalue (d + 2) m + (d : ℝ)) * t =
          (-(d : ℝ) * t) + (-sphericalEigenvalue (d + 2) m * t) by ring,
        Real.exp_add]
      ring
    rw [hrew, tsum_mul_left, radialHeatProfile_of_pos (d + 2) ht s, roundSphereVolume_add_two d]
    have hvol : TauCeti.roundSphereVolume d ≠ 0 := (TauCeti.roundSphereVolume_pos d).ne'
    have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hvol, hd1]
  exact ⟨by rwa [← hshift], hprof⟩

/-- **Dimension-shift derivative identity (`1 ≤ d`)**: for `t > 0` and `s : ℝ`,
`HasDerivAt (radialHeatProfile d t) (2 * π * exp (-d * t) * radialHeatProfile (d + 2) t s) s`. -/
theorem hasDerivAt_radialHeatProfile {d : ℕ} (hd : 1 ≤ d) {t : ℝ} (ht : 0 < t) (s : ℝ) :
    HasDerivAt (radialHeatProfile d t)
      (2 * Real.pi * Real.exp (-(d : ℝ) * t) * radialHeatProfile (d + 2) t s) s :=
  (radialHeatProfile_hasDerivAt_aux hd ht s).1

/-- Smoothness (`C^⊤`) in the second variable `y ↦ sphericalHeatKernel d t x y` (`1 ≤ d`). -/
theorem contMDiff_sphericalHeatKernel {d : ℕ} (hd : 1 ≤ d) (t : ℝ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    ContMDiff (𝓡 d) 𝓘(ℝ) ⊤ (sphericalHeatKernel d t x) := by
  by_cases ht : 0 < t
  · have hcomp : sphericalHeatKernel d t x = radialHeatProfile d t ∘
        (innerSL ℝ (x : EuclideanSpace ℝ (Fin (d + 1))) ∘
          ((↑) : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 →
            EuclideanSpace ℝ (Fin (d + 1)))) := by
      ext y; rw [sphericalHeatKernel_eq_radialHeatProfile hd t x y]; rfl
    rw [hcomp]
    exact ((analyticOnNhd_radialHeatProfile hd ht).contDiff.contMDiff.comp
      ((innerSL ℝ (x : EuclideanSpace ℝ (Fin (d + 1)))).contDiff.contMDiff.comp
        contMDiff_coe_sphere))
  · simp_rw [show sphericalHeatKernel d t x = fun _ ↦ 0 from
      funext fun y ↦ sphericalHeatKernel_of_nonpos d (not_lt.mp ht) x y]
    exact contMDiff_const

/-- Time derivative of `τ ↦ sphericalHeatKernel d τ x y` at `t > 0`. -/
theorem hasDerivAt_sphericalHeatKernel_time (d : ℕ) {t : ℝ} (ht : 0 < t)
    (x y : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    HasDerivAt (fun τ : ℝ ↦ sphericalHeatKernel d τ x y)
      ((TauCeti.roundSphereVolume d)⁻¹ * ∑' k : ℕ,
        (-sphericalEigenvalue d k * Real.exp (-sphericalEigenvalue d k * t)) *
          (MvPolynomial.zonalHarmonic k x :
            C(sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ℝ)) y) t := by
  let t₀ : ℝ := t / 2
  let r : ℝ := t / 2
  have ht₀ : 0 < t₀ := half_pos ht
  let u : ℕ → ℝ := fun k ↦ ((d : ℝ) + 1) *
    (Real.exp (-sphericalEigenvalue d k * t₀) * (((k : ℝ) + 1) ^ (d + 2) * (1 : ℝ) ^ k))
  have hu : Summable u :=
    (summable_exp_mul_poly d (d + 2) (t₀ := t₀) (R := (1 : ℝ)) ht₀ zero_le_one).mul_left
      ((d : ℝ) + 1)
  have hderiv_k (k : ℕ) (τ : ℝ) (_ : τ ∈ Metric.ball t r) :
      HasDerivAt (fun s : ℝ ↦ Real.exp (-sphericalEigenvalue d k * s) *
          (MvPolynomial.zonalHarmonic k x : C(_, ℝ)) y)
        ((-sphericalEigenvalue d k * Real.exp (-sphericalEigenvalue d k * τ)) *
          (MvPolynomial.zonalHarmonic k x : C(_, ℝ)) y) τ :=
    (((hasDerivAt_id τ).const_mul (-sphericalEigenvalue d k)).exp.mul_const
      ((MvPolynomial.zonalHarmonic k x : C(_, ℝ)) y)).congr_deriv (by simp only [id_eq]; ring)
  have hbd (k : ℕ) (τ : ℝ) (hτ : τ ∈ Metric.ball t r) :
      ‖(-sphericalEigenvalue d k * Real.exp (-sphericalEigenvalue d k * τ)) *
        (MvPolynomial.zonalHarmonic k x : C(_, ℝ)) y‖ ≤ u k := by
    have hτ_ge : t₀ ≤ τ := by
      have hd1 : |τ - t| < r := by simpa [Metric.mem_ball, Real.dist_eq] using hτ
      dsimp only [t₀, r] at hd1 ⊢; linarith [(abs_lt.mp hd1).1]
    have heig_le : sphericalEigenvalue d k ≤ ((d : ℝ) + 1) * ((k : ℝ) + 1) ^ 2 := by
      rw [sphericalEigenvalue_def]
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
      have hdk2 : 0 ≤ (d : ℝ) * (k : ℝ) ^ 2 := by positivity
      nlinarith
    have hpow2 : (1 : ℝ) ^ k = 1 := one_pow k
    rw [norm_mul, norm_mul, norm_neg, Real.norm_of_nonneg (sphericalEigenvalue_nonneg d k),
      Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
    have hexp_le : Real.exp (-sphericalEigenvalue d k * τ) ≤
        Real.exp (-sphericalEigenvalue d k * t₀) :=
      Real.exp_le_exp.mpr (by nlinarith [sphericalEigenvalue_nonneg d k])
    calc sphericalEigenvalue d k * Real.exp (-sphericalEigenvalue d k * τ) *
          |(MvPolynomial.zonalHarmonic k x : C(_, ℝ)) y|
        ≤ (((d : ℝ) + 1) * ((k : ℝ) + 1) ^ 2) *
            Real.exp (-sphericalEigenvalue d k * t₀) * ((k : ℝ) + 1) ^ d := by
          exact mul_le_mul (mul_le_mul heig_le hexp_le (Real.exp_pos _).le (by positivity))
            (abs_zonalHarmonic_le_pow d k x y) (abs_nonneg _) (by positivity)
      _ = u k := by
          dsimp only [u]; rw [hpow2, mul_one, pow_add]; ring
  have hsum0 : Summable fun k : ℕ ↦
      Real.exp (-sphericalEigenvalue d k * t) * (MvPolynomial.zonalHarmonic k x : C(_, ℝ)) y :=
    summable_sphericalHeatKernel_series d ht x y
  have hts : HasDerivAt (fun τ : ℝ ↦ ∑' k : ℕ,
        Real.exp (-sphericalEigenvalue d k * τ) * (MvPolynomial.zonalHarmonic k x : C(_, ℝ)) y)
      (∑' k : ℕ, (-sphericalEigenvalue d k * Real.exp (-sphericalEigenvalue d k * t)) *
        (MvPolynomial.zonalHarmonic k x : C(_, ℝ)) y) t :=
    hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball (convex_ball t r).isPreconnected
      hderiv_k hbd (Metric.mem_ball_self (half_pos ht)) hsum0 (Metric.mem_ball_self (half_pos ht))
  refine (hts.const_mul (TauCeti.roundSphereVolume d)⁻¹).congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds t (half_pos ht)] with τ hτ
  have hd1 : |τ - t| < r := by simpa [Metric.mem_ball, Real.dist_eq] using hτ
  have hτ_pos : 0 < τ := by dsimp only [r] at hd1; linarith [(abs_lt.mp hd1).1]
  exact sphericalHeatKernel_of_pos d hτ_pos x y

/-- Spatial Laplace–Beltrami identity for `sphericalHeatKernel d t x` (`1 ≤ d`, `t > 0`). -/
theorem laplaceBeltrami_sphericalHeatKernel {d : ℕ} (hd : 1 ≤ d) {t : ℝ} (ht : 0 < t)
    (x y : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    TauCeti.Manifold.laplaceBeltrami (𝓡 d) (sphericalHeatKernel d t x) y =
      (TauCeti.roundSphereVolume d)⁻¹ * ∑' k : ℕ,
        (-sphericalEigenvalue d k * Real.exp (-sphericalEigenvalue d k * t)) *
          (sphericalZonalPoly d k).eval
            ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (y : EuclideanSpace ℝ (Fin (d + 1)))⟫ := by
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let s : ℝ := ⟪(x : E), (y : E)⟫
  let f : ℝ → ℝ := radialHeatProfile d t
  let g1 : ℕ → ℝ := fun k ↦
    Real.exp (-sphericalEigenvalue d k * t) * (sphericalZonalPoly d k).derivative.eval s
  let g2 : ℕ → ℝ := fun k ↦
    Real.exp (-sphericalEigenvalue d k * t) * (sphericalZonalPoly d k).derivative.derivative.eval s
  let R : ℝ := |s| + 1
  have hR : 0 ≤ R := by positivity
  have hsum_bd (d' : ℕ) (hd' : 1 ≤ d') : Summable fun k : ℕ ↦
      Real.exp (-sphericalEigenvalue d' k * t) * (sphericalZonalPoly d' k).derivative.eval s := by
    let u : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ (d' + 2) * ((d' : ℝ) + 1) *
      (Real.exp (-sphericalEigenvalue d' k * t) *
        (((k : ℝ) + 1) ^ (d' + 3) * (16 * (1 + R)) ^ k))
    have hu : Summable u :=
      (summable_exp_mul_poly d' (d' + 3) (t₀ := t) (R := 16 * (1 + R)) ht
        (by positivity)).mul_left ((2 : ℝ) ^ (d' + 2) * ((d' : ℝ) + 1))
    refine Summable.of_norm_bounded hu fun k ↦ ?_
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
    have hsR : |s| ≤ R := by dsimp only [R]; linarith [abs_nonneg s]
    calc Real.exp (-sphericalEigenvalue d' k * t) * |(sphericalZonalPoly d' k).derivative.eval s|
        ≤ Real.exp (-sphericalEigenvalue d' k * t) * ((2 : ℝ) ^ (d' + 2) * ((d' : ℝ) + 1) *
            (((k : ℝ) + 1) ^ (d' + 3) * (16 * (1 + R)) ^ k)) :=
          mul_le_mul_of_nonneg_left (abs_eval_deriv_sphericalZonalPoly_le hd' k hR hsR)
            (Real.exp_pos _).le
      _ = u k := by dsimp only [u]; ring
  have hg1_sum : Summable g1 := hsum_bd d hd
  have hg1_d2 : Summable fun m : ℕ ↦ Real.exp (-sphericalEigenvalue (d + 2) m * t) *
      (sphericalZonalPoly (d + 2) m).derivative.eval s := hsum_bd (d + 2) (by omega)
  have hg2_sum : Summable g2 := by
    have hshift : Summable fun m : ℕ ↦ g2 (m + 1) := by
      have hrew : (fun m : ℕ ↦ g2 (m + 1)) = fun m : ℕ ↦
          (((d : ℝ) + 1) * Real.exp (-(d : ℝ) * t)) *
            (Real.exp (-sphericalEigenvalue (d + 2) m * t) *
              (sphericalZonalPoly (d + 2) m).derivative.eval s) := by
        ext m
        have hderiv2 : (sphericalZonalPoly d (m + 1)).derivative.derivative =
            Polynomial.C ((d : ℝ) + 1) * (sphericalZonalPoly (d + 2) m).derivative := by
          rw [derivative_sphericalZonalPoly_succ hd m, Polynomial.derivative_C_mul]
        dsimp only [g2]
        rw [hderiv2, Polynomial.eval_mul, Polynomial.eval_C, sphericalEigenvalue_add_two d m,
          show -(sphericalEigenvalue (d + 2) m + (d : ℝ)) * t =
            (-(d : ℝ) * t) + (-sphericalEigenvalue (d + 2) m * t) by ring,
          Real.exp_add]
        ring
      rw [hrew]; exact hg1_d2.mul_left _
    exact (summable_nat_add_iff 1).mp hshift
  have hf1_all : deriv f = fun z : ℝ ↦
      2 * Real.pi * Real.exp (-(d : ℝ) * t) * radialHeatProfile (d + 2) t z :=
    funext fun z ↦ (hasDerivAt_radialHeatProfile hd ht z).deriv
  have hderiv1 : deriv f s = (TauCeti.roundSphereVolume d)⁻¹ * ∑' k : ℕ, g1 k :=
    (radialHeatProfile_hasDerivAt_aux hd ht s).2.deriv
  have hderiv2 : deriv (deriv f) s = (TauCeti.roundSphereVolume d)⁻¹ * ∑' k : ℕ, g2 k := by
    rw [hf1_all]
    have hd2 := (radialHeatProfile_hasDerivAt_aux (by omega : 1 ≤ d + 2) ht s).2.const_mul
      (2 * Real.pi * Real.exp (-(d : ℝ) * t))
    rw [hd2.deriv, hg2_sum.tsum_eq_zero_add]
    have hg20 : g2 0 = 0 := by
      dsimp only [g2]
      rw [sphericalZonalPoly_def]
      simp
    rw [hg20, zero_add]
    have hrew : (fun m : ℕ ↦ g2 (m + 1)) = fun m : ℕ ↦
        (((d : ℝ) + 1) * Real.exp (-(d : ℝ) * t)) *
          (Real.exp (-sphericalEigenvalue (d + 2) m * t) *
            (sphericalZonalPoly (d + 2) m).derivative.eval s) := by
      ext m
      have hderiv2 : (sphericalZonalPoly d (m + 1)).derivative.derivative =
          Polynomial.C ((d : ℝ) + 1) * (sphericalZonalPoly (d + 2) m).derivative := by
        rw [derivative_sphericalZonalPoly_succ hd m, Polynomial.derivative_C_mul]
      dsimp only [g2]
      rw [hderiv2, Polynomial.eval_mul, Polynomial.eval_C, sphericalEigenvalue_add_two d m,
        show -(sphericalEigenvalue (d + 2) m + (d : ℝ)) * t =
          (-(d : ℝ) * t) + (-sphericalEigenvalue (d + 2) m * t) by ring,
        Real.exp_add]
      ring
    rw [hrew, tsum_mul_left, roundSphereVolume_add_two d]
    have hvol : TauCeti.roundSphereVolume d ≠ 0 := (TauCeti.roundSphereVolume_pos d).ne'
    have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hvol, hd1]
  have hlap_comp : TauCeti.Manifold.laplaceBeltrami (𝓡 d) (sphericalHeatKernel d t x) y =
      (1 - s ^ 2) * deriv (deriv f) s - (d : ℝ) * s * deriv f s := by
    have hf_c2 : ContDiffAt ℝ 2 f ⟪(x : E), (y : E)⟫ :=
      ((analyticOnNhd_radialHeatProfile hd ht).contDiff (n := 2)).contDiffAt
    have hfun : sphericalHeatKernel d t x =
        fun z : sphere (0 : E) 1 ↦ f ⟪(x : E), (z : E)⟫ :=
      funext fun z ↦ sphericalHeatKernel_eq_radialHeatProfile hd t x z
    rw [hfun]
    simpa [s, f] using
      TauCeti.Manifold.laplaceBeltrami_comp_inner_coe_sphere (n := d) x hf_c2 (q := y)
  rw [hlap_comp, hderiv1, hderiv2]
  have heig : ((1 - s ^ 2) * ((TauCeti.roundSphereVolume d)⁻¹ * ∑' k, g2 k) -
      (d : ℝ) * s * ((TauCeti.roundSphereVolume d)⁻¹ * ∑' k, g1 k)) =
      (TauCeti.roundSphereVolume d)⁻¹ *
        ∑' k : ℕ, ((1 - s ^ 2) * g2 k - (d : ℝ) * s * g1 k) := by
    rw [mul_left_comm (1 - s ^ 2), mul_left_comm ((d : ℝ) * s), ← mul_sub, ← tsum_mul_left,
      ← tsum_mul_left, ← (hg2_sum.mul_left (1 - s ^ 2)).tsum_sub (hg1_sum.mul_left ((d : ℝ) * s))]
  rw [heig]
  congr 1
  refine tsum_congr fun k ↦ ?_
  dsimp only [g1, g2]
  have hode := eval_sphericalZonalPoly_ode hd k s
  linear_combination Real.exp (-sphericalEigenvalue d k * t) * hode

/-- **Exact spherical heat equation (`1 ≤ d`)**: for every `t > 0` and `x, y ∈ S^d`,
`∂_t P^{(d)}_t(x, y) = Δ_{S^d, y} P^{(d)}_t(x, y)`. -/
theorem hasDerivAt_sphericalHeatKernel_eq_laplaceBeltrami {d : ℕ} (hd : 1 ≤ d) {t : ℝ}
    (ht : 0 < t) (x y : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    HasDerivAt (fun τ : ℝ ↦ sphericalHeatKernel d τ x y)
      (TauCeti.Manifold.laplaceBeltrami (𝓡 d) (sphericalHeatKernel d t x) y) t := by
  have ht_deriv := hasDerivAt_sphericalHeatKernel_time d ht x y
  have hlap := laplaceBeltrami_sphericalHeatKernel hd ht x y
  simp_rw [zonalHarmonic_eq_eval_sphericalZonalPoly hd] at ht_deriv
  rwa [hlap]

end PaperLib.ProbabilityTheory

end
