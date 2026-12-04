module

public import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.HilbertBasis
public import PaperLib.Dynamics.DistributedDelay.ErlangChain

import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Map
import TauCeti.MeasureTheory.Function.Lp.CastMeasure
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Half-Line Laguerre Functions and the Exponential Shapelet Basis

This module develops half-line orthonormal Laguerre functions and Bergé's exponential shapelet
basis for distributed-delay memory kernels on `L²((0, ∞))`:

* **Half-line Laguerre functions and exponential shapelets**: defines `Dynamics.halfLineLaguerreFun`
  of order `α > -1` and scale `β > 0` by multiplying the `Gamma(α + 1, 2 / β)`-orthonormal Laguerre
  polynomials by `√(gammaPDFReal (α + 1) (2 / β))`, specializes to `α = 0` to obtain the
  exponential shapelets `Dynamics.exponentialShapelet`, and defines the shapelet expansion
  coefficients `Dynamics.exponentialShapeletCoeff` and finite partial sums
  `Dynamics.exponentialShapeletPartialSum`.
* **Unitary weight-stripping isomorphism and `L²((0, ∞))` Hilbert basis**: constructs the linear
  isometric equivalence `Dynamics.gammaToHalfLineL2Equiv` from
  `Lp 𝕜 2 (gammaMeasure (α + 1) (2 / β))` onto `Lp 𝕜 2 (volume.restrict (Set.Ioi 0))` via
  `TauCeti.weightL2Isometry`, transports the Gamma-weighted Laguerre Hilbert basis along it to
  obtain `Dynamics.halfLineLaguerreHilbertBasis` and `Dynamics.exponentialShapeletHilbertBasis`,
  and establishes half-line `L²` orthonormality, unconditional `HasSum` expansion, `L²` partial-sum
  convergence, and Parseval's identity.
* **Gamma-PDF superposition, constant total integral, sparsity, and memory convergence**:
  decomposes every `exponentialShapelet β n` as an explicit finite binomial combination of
  integer-shape Gamma densities `gammaPDFReal (k + 1) (1 / β)`, proves `L¹` integrability with
  `n`-independent total integral `√(2 * β)`, exhibits exact single-mode sparsity for the matched
  exponential delay kernel `gammaPDFReal 1 (1 / T)`, and proves quantitative Cauchy–Schwarz bounds
  and convergence for truncated shapelet distributed-memory integrals.

## Main declarations

* `Dynamics.halfLineLaguerreFun`, `Dynamics.halfLineLaguerreFun_def`,
  `Dynamics.halfLineLaguerreFun_of_neg`, `Dynamics.halfLineLaguerreFun_of_pos`,
  `Dynamics.measurable_halfLineLaguerreFun`.
* `Dynamics.exponentialShapelet`, `Dynamics.exponentialShapelet_def`,
  `Dynamics.exponentialShapelet_of_neg`, `Dynamics.exponentialShapelet_of_nonneg`,
  `Dynamics.exponentialShapelet_zero_index`, `Dynamics.exponentialShapelet_one_index`,
  `Dynamics.exponentialShapelet_eq_halfLineLaguerreFun_of_pos`,
  `Dynamics.exponentialShapelet_ae_eq_halfLineLaguerreFun_Ioi`,
  `Dynamics.measurable_exponentialShapelet`, `Dynamics.continuousOn_exponentialShapelet_Ici`.
* `Dynamics.exponentialShapeletCoeff`, `Dynamics.exponentialShapeletCoeff_def`,
  `Dynamics.exponentialShapeletCoeff_zero_right`, `Dynamics.exponentialShapeletCoeff_add`,
  `Dynamics.exponentialShapeletCoeff_smul`, `Dynamics.exponentialShapeletCoeff_neg`,
  `Dynamics.exponentialShapeletPartialSum`, `Dynamics.exponentialShapeletPartialSum_def`,
  `Dynamics.exponentialShapeletPartialSum_zero`, `Dynamics.exponentialShapeletPartialSum_succ`,
  `Dynamics.exponentialShapeletPartialSum_of_neg`.
* `Dynamics.gammaToHalfLineL2Equiv`, `Dynamics.coeFn_gammaToHalfLineL2Equiv`,
  `Dynamics.coeFn_gammaToHalfLineL2Equiv_symm`,
  `Dynamics.halfLineLaguerreHilbertBasis`, `Dynamics.halfLineLaguerreHilbertBasis_apply`,
  `Dynamics.coeFn_halfLineLaguerreHilbertBasis`,
  `Dynamics.exponentialShapeletHilbertBasis`, `Dynamics.exponentialShapeletHilbertBasis_def`,
  `Dynamics.coeFn_exponentialShapeletHilbertBasis`, `Dynamics.memLp_exponentialShapelet_Ioi`,
  `Dynamics.integral_Ioi_exponentialShapelet_mul`,
  `Dynamics.repr_exponentialShapeletHilbertBasis_real`, `Dynamics.hasSum_exponentialShapelet`,
  `Dynamics.memLp_exponentialShapeletPartialSum_Ioi`,
  `Dynamics.tendsto_lp_exponentialShapeletPartialSum`,
  `Dynamics.tendsto_eLpNorm_sub_exponentialShapeletPartialSum`,
  `Dynamics.hasSum_sq_exponentialShapeletCoeff`, `Dynamics.summable_sq_exponentialShapeletCoeff`,
  `Dynamics.tsum_sq_exponentialShapeletCoeff`.
* `Dynamics.exponentialShapelet_eq_sum_gammaPDFReal`,
  `Dynamics.exponentialShapelet_eq_sum_erlangKernel`,
  `Dynamics.distributedMemory_exponentialShapelet_eq_sum`,
  `Dynamics.integrable_exponentialShapelet`,
  `Dynamics.integrableOn_exponentialShapelet_Ioi`, `Dynamics.integral_Ioi_exponentialShapelet`,
  `Dynamics.integral_exponentialShapelet`, `Dynamics.exponentialShapeletCoeff_gammaPDFReal_one`,
  `Dynamics.exponentialShapeletCoeff_gammaPDFReal_one_zero`,
  `Dynamics.exponentialShapeletCoeff_gammaPDFReal_one_succ`, `Dynamics.memLp_gammaPDFReal_one_Ioi`,
  `Dynamics.integral_Ioi_sq_gammaPDFReal_one`,
  `Dynamics.abs_integral_Ioi_sub_exponentialShapeletPartialSum_le`,
  `Dynamics.tendsto_integral_Ioi_exponentialShapeletPartialSum_mul`.
-/

public section

open Finset Filter MeasureTheory Polynomial ProbabilityTheory
open scoped ENNReal InnerProductSpace Nat Topology

namespace Dynamics

/-! ### Section 1: Half-Line Laguerre Functions, Exponential Shapelets, and Coefficients -/

section Definitions

private lemma gammaPDFReal_of_neg_aux {a r t : ℝ} (ht : t < 0) :
    gammaPDFReal a r t = 0 := by
  rw [gammaPDFReal, ite_eq_right (not_le.mpr ht)]

/-- The `n`-th half-line orthonormal Laguerre function $\psi_n^{(\alpha)}(\cdot; \beta)$ of order
`α` and scale `β`, obtained by multiplying the `Gamma(α + 1, 2 / β)`-orthonormal Laguerre
polynomial by the square root of the corresponding real Gamma density. -/
noncomputable def halfLineLaguerreFun (α β : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  Real.sqrt (gammaPDFReal (α + 1) (2 / β) t) *
    (orthonormalLaguerrePoly (α + 1) (2 / β) n).eval t

/-- Definitional expansion of `Dynamics.halfLineLaguerreFun`. -/
theorem halfLineLaguerreFun_def (α β : ℝ) (n : ℕ) (t : ℝ) :
    halfLineLaguerreFun α β n t =
      Real.sqrt (gammaPDFReal (α + 1) (2 / β) t) *
        (orthonormalLaguerrePoly (α + 1) (2 / β) n).eval t := (rfl)

/-- Every half-line Laguerre function vanishes strictly below the origin. -/
@[simp, grind =]
theorem halfLineLaguerreFun_of_neg {α β : ℝ} (n : ℕ) {t : ℝ} (ht : t < 0) :
    halfLineLaguerreFun α β n t = 0 := by
  rw [halfLineLaguerreFun_def, gammaPDFReal_of_neg_aux ht, Real.sqrt_zero, zero_mul]

/-- Closed-form expression for `halfLineLaguerreFun α β n t` on `(0, ∞)` when `-1 < α` and
`0 < β`. -/
theorem halfLineLaguerreFun_of_pos {α β : ℝ} (hα : -1 < α) (hβ : 0 < β) (n : ℕ)
    {t : ℝ} (ht : 0 < t) :
    halfLineLaguerreFun α β n t =
      Real.sqrt ((2 / β) ^ (α + 1) / Real.Gamma (α + 1)) * t ^ (α / 2) * Real.exp (-t / β) *
        (orthonormalLaguerrePoly (α + 1) (2 / β) n).eval t := by
  have hc_nonneg : 0 ≤ (2 / β) ^ (α + 1) / Real.Gamma (α + 1) :=
    div_nonneg (Real.rpow_nonneg (div_pos two_pos hβ).le _)
      (Real.Gamma_pos_of_pos (by linarith)).le
  have ht_pow : Real.sqrt (t ^ α) = t ^ (α / 2) := by
    have hsq : (t ^ (α / 2)) ^ 2 = t ^ α := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]; congr 1; ring
    rw [← hsq, Real.sqrt_sq (Real.rpow_nonneg ht.le _)]
  have hexp_sqrt : Real.sqrt (Real.exp (-(2 / β * t))) = Real.exp (-t / β) := by
    have hsq : Real.exp (-t / β) ^ 2 = Real.exp (-(2 / β * t)) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [← hsq, Real.sqrt_sq (Real.exp_pos _).le]
  rw [halfLineLaguerreFun_def, TauCeti.Probability.gammaPDFReal_of_nonneg ht.le,
    add_sub_cancel_right, Real.sqrt_mul (mul_nonneg hc_nonneg (Real.rpow_nonneg ht.le _)),
    Real.sqrt_mul hc_nonneg, ht_pow, hexp_sqrt]

/-- Borel measurability of `halfLineLaguerreFun α β n`. -/
@[fun_prop]
theorem measurable_halfLineLaguerreFun (α β : ℝ) (n : ℕ) :
    Measurable (halfLineLaguerreFun α β n) :=
  (measurable_gammaPDFReal (α + 1) (2 / β)).sqrt.mul
    (orthonormalLaguerrePoly (α + 1) (2 / β) n).continuous.measurable

/-- The `n`-th exponential shapelet $\psi_n(\cdot; \beta)$ at scale `β`, supported on `[0, ∞)` and
given there by $(-1)^n \sqrt{2/\beta}\, \mathrm{e}^{-t/\beta}\, L_n^{(0)}(2t/\beta)$. -/
noncomputable def exponentialShapelet (β : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  if 0 ≤ t then
    (-1 : ℝ) ^ n * Real.sqrt (2 / β) * Real.exp (-t / β) * (genLaguerre ℝ 0 n).eval (2 * t / β)
  else 0

/-- Definitional expansion of `Dynamics.exponentialShapelet`. -/
theorem exponentialShapelet_def (β : ℝ) (n : ℕ) (t : ℝ) :
    exponentialShapelet β n t =
      if 0 ≤ t then
        (-1 : ℝ) ^ n * Real.sqrt (2 / β) * Real.exp (-t / β) *
          (genLaguerre ℝ 0 n).eval (2 * t / β)
      else 0 := (rfl)

/-- Every exponential shapelet vanishes on `(-∞, 0)`. -/
@[simp, grind =]
theorem exponentialShapelet_of_neg {β : ℝ} (n : ℕ) {t : ℝ} (ht : t < 0) :
    exponentialShapelet β n t = 0 := by rw [exponentialShapelet_def, ite_eq_right (not_le.mpr ht)]

/-- Formula for `exponentialShapelet β n t` on `[0, ∞)`. -/
theorem exponentialShapelet_of_nonneg {β : ℝ} (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    exponentialShapelet β n t = (-1 : ℝ) ^ n * Real.sqrt (2 / β) * Real.exp (-t / β) *
      (genLaguerre ℝ 0 n).eval (2 * t / β) := by rw [exponentialShapelet_def, ite_eq_left ht]

/-- At index `0`, the exponential shapelet on `[0, ∞)` is the normalized exponential mode
`√(2 / β) * exp (-t / β)`. -/
@[simp]
theorem exponentialShapelet_zero_index {β : ℝ} {t : ℝ} (ht : 0 ≤ t) :
    exponentialShapelet β 0 t = Real.sqrt (2 / β) * Real.exp (-t / β) := by
  rw [exponentialShapelet_of_nonneg 0 ht, pow_zero, one_mul, genLaguerre_zero, eval_one, mul_one]

/-- At index `1`, the exponential shapelet on `[0, ∞)` equals
`-√(2 / β) * exp (-t / β) * (1 - 2 * t / β)`. -/
theorem exponentialShapelet_one_index {β : ℝ} {t : ℝ} (ht : 0 ≤ t) :
    exponentialShapelet β 1 t = -Real.sqrt (2 / β) * Real.exp (-t / β) * (1 - 2 * t / β) := by
  rw [exponentialShapelet_of_nonneg 1 ht, pow_one, genLaguerre_one, zero_add, eval_sub, eval_C,
    eval_X]; ring

/-- On `(0, ∞)` with `0 < β`, `exponentialShapelet β n` coincides pointwise with the order-zero
half-line Laguerre function `halfLineLaguerreFun 0 β n`. -/
theorem exponentialShapelet_eq_halfLineLaguerreFun_of_pos {β : ℝ} (hβ : 0 < β) (n : ℕ)
    {t : ℝ} (ht : 0 < t) : exponentialShapelet β n t = halfLineLaguerreFun 0 β n t := by
  rw [exponentialShapelet_of_nonneg n ht.le,
    halfLineLaguerreFun_of_pos (by norm_num : (-1 : ℝ) < 0) hβ n ht, orthonormalLaguerrePoly_def]
  have hch : Ring.choose ((n : ℝ) + (0 + 1) - 1) n = 1 := by
    rw [show (n : ℝ) + (0 + 1) - 1 = (n : ℝ) by ring, Ring.choose_natCast, Nat.choose_self,
      Nat.cast_one]
  rw [hch, Real.sqrt_one, div_one, zero_add, sub_self, Real.rpow_one, Real.Gamma_one, div_one,
    zero_div, Real.rpow_zero, mul_one, eval_mul, eval_C, eval_comp, eval_mul, eval_C, eval_X,
    show 2 / β * t = 2 * t / β by ring]; ring

/-- `exponentialShapelet β n` agrees almost everywhere on `(0, ∞)` with
`halfLineLaguerreFun 0 β n`. -/
theorem exponentialShapelet_ae_eq_halfLineLaguerreFun_Ioi {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    exponentialShapelet β n =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] halfLineLaguerreFun 0 β n :=
  (ae_restrict_mem measurableSet_Ioi).mono fun _ ht ↦
    exponentialShapelet_eq_halfLineLaguerreFun_of_pos hβ n ht

/-- Borel measurability of `exponentialShapelet β n`. -/
@[fun_prop]
theorem measurable_exponentialShapelet (β : ℝ) (n : ℕ) : Measurable (exponentialShapelet β n) :=
  Measurable.ite measurableSet_Ici (((measurable_const.mul (by fun_prop)).mul
    ((genLaguerre ℝ 0 n).continuous.measurable.comp (by fun_prop)))) measurable_const

/-- Continuity of `exponentialShapelet β n` on the closed nonnegative half-line `[0, ∞)`. -/
theorem continuousOn_exponentialShapelet_Ici (β : ℝ) (n : ℕ) :
    ContinuousOn (exponentialShapelet β n) (Set.Ici (0 : ℝ)) :=
  ContinuousOn.congr (((continuous_const.mul (by fun_prop)).mul
    ((genLaguerre ℝ 0 n).continuous.comp (by fun_prop))).continuousOn)
    fun _ ht ↦ exponentialShapelet_of_nonneg n ht

/-- The `n`-th exponential shapelet coefficient $c_n(\kappa; \beta) = \int_0^\infty \psi_n(t; \beta)
\kappa(t)\,\mathrm{d}t$ of a real kernel `κ` at scale `β`. -/
noncomputable def exponentialShapeletCoeff (β : ℝ) (κ : ℝ → ℝ) (n : ℕ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), exponentialShapelet β n t * κ t

/-- Definitional expansion of `Dynamics.exponentialShapeletCoeff`. -/
theorem exponentialShapeletCoeff_def (β : ℝ) (κ : ℝ → ℝ) (n : ℕ) :
    exponentialShapeletCoeff β κ n = ∫ t in Set.Ioi (0 : ℝ), exponentialShapelet β n t * κ t :=
  (rfl)

/-- All exponential shapelet coefficients of the zero kernel vanish. -/
@[simp, grind =]
theorem exponentialShapeletCoeff_zero_right (β : ℝ) (n : ℕ) :
    exponentialShapeletCoeff β 0 n = 0 := by simp [exponentialShapeletCoeff_def]

/-- Additivity of `exponentialShapeletCoeff` in the kernel argument under `IntegrableOn`. -/
theorem exponentialShapeletCoeff_add {β : ℝ} {κ₁ κ₂ : ℝ → ℝ} {n : ℕ}
    (h₁ : IntegrableOn (fun t ↦ exponentialShapelet β n t * κ₁ t) (Set.Ioi (0 : ℝ)))
    (h₂ : IntegrableOn (fun t ↦ exponentialShapelet β n t * κ₂ t) (Set.Ioi (0 : ℝ))) :
    exponentialShapeletCoeff β (κ₁ + κ₂) n =
      exponentialShapeletCoeff β κ₁ n + exponentialShapeletCoeff β κ₂ n := by
  simp only [exponentialShapeletCoeff_def, Pi.add_apply, mul_add]; exact integral_add h₁ h₂

/-- Scalar homogeneity of `exponentialShapeletCoeff` in the kernel argument. -/
@[simp]
theorem exponentialShapeletCoeff_smul (β c : ℝ) (κ : ℝ → ℝ) (n : ℕ) :
    exponentialShapeletCoeff β (c • κ) n = c * exponentialShapeletCoeff β κ n := by
  simp only [exponentialShapeletCoeff_def, Pi.smul_apply, smul_eq_mul, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring

/-- Negation covariance of `exponentialShapeletCoeff` in the kernel argument. -/
@[simp]
theorem exponentialShapeletCoeff_neg (β : ℝ) (κ : ℝ → ℝ) (n : ℕ) :
    exponentialShapeletCoeff β (-κ) n = -exponentialShapeletCoeff β κ n := by
  simpa [neg_one_smul] using exponentialShapeletCoeff_smul β (-1) κ n

/-- The `N`-th truncated exponential shapelet expansion
$\kappa_N(t) = \sum_{n = 0}^N c_n(\kappa; \beta)\, \psi_n(t; \beta)$. -/
noncomputable def exponentialShapeletPartialSum (β : ℝ) (κ : ℝ → ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (N + 1), exponentialShapeletCoeff β κ n * exponentialShapelet β n t

/-- Definitional expansion of `Dynamics.exponentialShapeletPartialSum`. -/
theorem exponentialShapeletPartialSum_def (β : ℝ) (κ : ℝ → ℝ) (N : ℕ) (t : ℝ) :
    exponentialShapeletPartialSum β κ N t =
      ∑ n ∈ Finset.range (N + 1), exponentialShapeletCoeff β κ n * exponentialShapelet β n t :=
  (rfl)

/-- At truncation order `0`, `exponentialShapeletPartialSum` reduces to the `n = 0` mode. -/
@[simp, grind =]
theorem exponentialShapeletPartialSum_zero (β : ℝ) (κ : ℝ → ℝ) (t : ℝ) :
    exponentialShapeletPartialSum β κ 0 t =
      exponentialShapeletCoeff β κ 0 * exponentialShapelet β 0 t := by
  simp [exponentialShapeletPartialSum_def]

/-- Step-one recursion for `exponentialShapeletPartialSum`. -/
theorem exponentialShapeletPartialSum_succ (β : ℝ) (κ : ℝ → ℝ) (N : ℕ) (t : ℝ) :
    exponentialShapeletPartialSum β κ (N + 1) t = exponentialShapeletPartialSum β κ N t +
      exponentialShapeletCoeff β κ (N + 1) * exponentialShapelet β (N + 1) t := by
  rw [exponentialShapeletPartialSum_def, Finset.sum_range_succ, ← exponentialShapeletPartialSum_def]

/-- Every truncated shapelet expansion vanishes strictly below `0`. -/
@[simp, grind =]
theorem exponentialShapeletPartialSum_of_neg {β : ℝ} (κ : ℝ → ℝ) (N : ℕ) {t : ℝ} (ht : t < 0) :
    exponentialShapeletPartialSum β κ N t = 0 := by simp [exponentialShapeletPartialSum_def, ht]

end Definitions

/-! ### Section 2: Unitary Weight-Stripping Isomorphism and Half-Line `L²` Hilbert Basis -/

section HilbertBasis

private lemma ae_pos_gammaPDFReal_Ioi {α β : ℝ} (hα : -1 < α) (hβ : 0 < β) :
    ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)), 0 < gammaPDFReal (α + 1) (2 / β) t :=
  (ae_restrict_mem measurableSet_Ioi).mono fun _ ht ↦
    gammaPDFReal_pos (by linarith) (div_pos two_pos hβ) ht

private lemma gammaMeasure_eq_Ioi_withDensity_ofReal (α β : ℝ) :
    gammaMeasure (α + 1) (2 / β) =
      (volume.restrict (Set.Ioi (0 : ℝ))).withDensity
        fun t ↦ ENNReal.ofReal (gammaPDFReal (α + 1) (2 / β) t) :=
  TauCeti.Probability.gammaMeasure_eq_withDensity_restrict_Ioi (α + 1) (2 / β)

private lemma restrict_Ioi_ac_gammaMeasure {α β : ℝ} (hα : -1 < α) (hβ : 0 < β) :
    volume.restrict (Set.Ioi (0 : ℝ)) ≪ gammaMeasure (α + 1) (2 / β) := by
  rw [gammaMeasure_eq_Ioi_withDensity_ofReal α β]
  exact absolutelyContinuous_withDensity_ofReal
    (measurable_gammaPDFReal (α + 1) (2 / β)).aemeasurable (ae_pos_gammaPDFReal_Ioi hα hβ)

private lemma gammaMeasure_ac_restrict_Ioi (α β : ℝ) :
    gammaMeasure (α + 1) (2 / β) ≪ volume.restrict (Set.Ioi (0 : ℝ)) := by
  rw [gammaMeasure_eq_Ioi_withDensity_ofReal α β]
  exact withDensity_absolutelyContinuous _ _

/-- **Unitary weight-stripping isomorphism**: multiplication by
`√(gammaPDFReal (α + 1) (2 / β) t)` defines a surjective `𝕜`-linear isometric equivalence from the
weighted space `Lp 𝕜 2 (gammaMeasure (α + 1) (2 / β))` onto `Lp 𝕜 2 (volume.restrict (Set.Ioi 0))`
for `-1 < α` and `0 < β`. -/
noncomputable def gammaToHalfLineL2Equiv (𝕜 : Type*) [RCLike 𝕜] {α β : ℝ}
    (hα : -1 < α) (hβ : 0 < β) :
    Lp 𝕜 2 (gammaMeasure (α + 1) (2 / β)) ≃ₗᵢ[𝕜] Lp 𝕜 2 (volume.restrict (Set.Ioi (0 : ℝ))) :=
  (TauCeti.castLpₗᵢ (𝕜 := 𝕜) (gammaMeasure_eq_Ioi_withDensity_ofReal α β)).trans
    (TauCeti.weightL2Isometry 𝕜 (volume.restrict (Set.Ioi (0 : ℝ)))
      (gammaPDFReal (α + 1) (2 / β)) (ae_pos_gammaPDFReal_Ioi hα hβ)
      (measurable_gammaPDFReal (α + 1) (2 / β)).aemeasurable)

/-- Almost-everywhere evaluation of `gammaToHalfLineL2Equiv` on `(0, ∞)`. -/
theorem coeFn_gammaToHalfLineL2Equiv (𝕜 : Type*) [RCLike 𝕜] {α β : ℝ}
    (hα : -1 < α) (hβ : 0 < β) (f : Lp 𝕜 2 (gammaMeasure (α + 1) (2 / β))) :
    ⇑(gammaToHalfLineL2Equiv 𝕜 hα hβ f) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      fun t ↦ Real.sqrt (gammaPDFReal (α + 1) (2 / β) t) • f t := by
  unfold gammaToHalfLineL2Equiv; simp only [LinearIsometryEquiv.trans_apply]
  filter_upwards [TauCeti.coeFn_weightL2Isometry 𝕜 (volume.restrict (Set.Ioi (0 : ℝ)))
    (gammaPDFReal (α + 1) (2 / β)) (ae_pos_gammaPDFReal_Ioi hα hβ)
    (measurable_gammaPDFReal (α + 1) (2 / β)).aemeasurable
    (TauCeti.castLpₗᵢ (𝕜 := 𝕜) (gammaMeasure_eq_Ioi_withDensity_ofReal α β) f)] with t ht
  rw [ht, TauCeti.coeFn_castLpₗᵢ]

/-- Almost-everywhere evaluation of `(gammaToHalfLineL2Equiv 𝕜 hα hβ).symm` under
`gammaMeasure (α + 1) (2 / β)`. -/
theorem coeFn_gammaToHalfLineL2Equiv_symm (𝕜 : Type*) [RCLike 𝕜] {α β : ℝ}
    (hα : -1 < α) (hβ : 0 < β) (g : Lp 𝕜 2 (volume.restrict (Set.Ioi (0 : ℝ)))) :
    ⇑((gammaToHalfLineL2Equiv 𝕜 hα hβ).symm g) =ᵐ[gammaMeasure (α + 1) (2 / β)]
      fun t ↦ (Real.sqrt (gammaPDFReal (α + 1) (2 / β) t))⁻¹ • g t := by
  unfold gammaToHalfLineL2Equiv
  simp only [LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.trans_apply]
  filter_upwards [(TauCeti.coeFn_weightL2Isometry_symm 𝕜 (volume.restrict (Set.Ioi (0 : ℝ)))
    (gammaPDFReal (α + 1) (2 / β)) (ae_pos_gammaPDFReal_Ioi hα hβ)
    (measurable_gammaPDFReal (α + 1) (2 / β)).aemeasurable g).filter_mono
    (gammaMeasure_ac_restrict_Ioi α β).ae_le] with t ht
  rw [TauCeti.castLpₗᵢ_symm, TauCeti.coeFn_castLpₗᵢ, ht]

/-- **Complete half-line Laguerre Hilbert basis** of `Lp 𝕜 2 (volume.restrict (Set.Ioi 0))` for
`-1 < α` and `0 < β`, constructed by transporting `Polynomial.laguerreHilbertBasis` across
`Dynamics.gammaToHalfLineL2Equiv`. -/
noncomputable def halfLineLaguerreHilbertBasis (𝕜 : Type*) [RCLike 𝕜] {α β : ℝ}
    (hα : -1 < α) (hβ : 0 < β) : HilbertBasis ℕ 𝕜 (Lp 𝕜 2 (volume.restrict (Set.Ioi (0 : ℝ)))) :=
  (laguerreHilbertBasis 𝕜 (by linarith : 0 < α + 1) (div_pos two_pos hβ)).mapₗᵢ
    (gammaToHalfLineL2Equiv 𝕜 hα hβ)

/-- Evaluation of `halfLineLaguerreHilbertBasis` at index `n` as the isometric image of the `n`-th
Gamma-Laguerre basis vector. -/
@[simp]
theorem halfLineLaguerreHilbertBasis_apply (𝕜 : Type*) [RCLike 𝕜] {α β : ℝ}
    (hα : -1 < α) (hβ : 0 < β) (n : ℕ) :
    halfLineLaguerreHilbertBasis 𝕜 hα hβ n = gammaToHalfLineL2Equiv 𝕜 hα hβ
      (laguerreHilbertBasis 𝕜 (by linarith : 0 < α + 1) (div_pos two_pos hβ) n) := by
  unfold halfLineLaguerreHilbertBasis; rw [HilbertBasis.mapₗᵢ_apply]

/-- Almost-everywhere representative of `halfLineLaguerreHilbertBasis 𝕜 hα hβ n` on `(0, ∞)`. -/
theorem coeFn_halfLineLaguerreHilbertBasis (𝕜 : Type*) [RCLike 𝕜] {α β : ℝ}
    (hα : -1 < α) (hβ : 0 < β) (n : ℕ) :
    ⇑(halfLineLaguerreHilbertBasis 𝕜 hα hβ n) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      fun t ↦ algebraMap ℝ 𝕜 (halfLineLaguerreFun α β n t) := by
  rw [halfLineLaguerreHilbertBasis_apply]
  have hlag := (coeFn_laguerreHilbertBasis 𝕜 (by linarith : 0 < α + 1)
    (div_pos two_pos hβ) n).filter_mono (restrict_Ioi_ac_gammaMeasure hα hβ).ae_le
  filter_upwards [coeFn_gammaToHalfLineL2Equiv 𝕜 hα hβ _, hlag] with t ht hpt
  rw [ht, hpt, Algebra.smul_def, ← map_mul, ← halfLineLaguerreFun_def]

/-- **Complete exponential shapelet Hilbert basis** of `Lp 𝕜 2 (volume.restrict (Set.Ioi 0))` at
scale `0 < β` (`α = 0`). -/
noncomputable def exponentialShapeletHilbertBasis (𝕜 : Type*) [RCLike 𝕜] {β : ℝ} (hβ : 0 < β) :
    HilbertBasis ℕ 𝕜 (Lp 𝕜 2 (volume.restrict (Set.Ioi (0 : ℝ)))) :=
  halfLineLaguerreHilbertBasis 𝕜 (by norm_num : (-1 : ℝ) < 0) hβ

/-- Definitional expansion of `Dynamics.exponentialShapeletHilbertBasis`. -/
theorem exponentialShapeletHilbertBasis_def (𝕜 : Type*) [RCLike 𝕜] {β : ℝ} (hβ : 0 < β) :
    exponentialShapeletHilbertBasis 𝕜 hβ =
      halfLineLaguerreHilbertBasis 𝕜 (by norm_num : (-1 : ℝ) < 0) hβ := (rfl)

/-- Almost-everywhere representative of `exponentialShapeletHilbertBasis 𝕜 hβ n` on `(0, ∞)`. -/
theorem coeFn_exponentialShapeletHilbertBasis (𝕜 : Type*) [RCLike 𝕜] {β : ℝ}
    (hβ : 0 < β) (n : ℕ) :
    ⇑(exponentialShapeletHilbertBasis 𝕜 hβ n) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      fun t ↦ algebraMap ℝ 𝕜 (exponentialShapelet β n t) := by
  rw [exponentialShapeletHilbertBasis_def]
  filter_upwards [coeFn_halfLineLaguerreHilbertBasis 𝕜 (by norm_num : (-1 : ℝ) < 0) hβ n,
    exponentialShapelet_ae_eq_halfLineLaguerreFun_Ioi hβ n] with t ht hψ
  rw [ht, hψ]

private lemma coeFn_exponentialShapeletHilbertBasis_real {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    ⇑(exponentialShapeletHilbertBasis ℝ hβ n) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      exponentialShapelet β n :=
  (coeFn_exponentialShapeletHilbertBasis ℝ hβ n).mono fun _ ht ↦ by simpa using ht

/-- Every exponential shapelet belongs to `L²((0, ∞))` for `0 < β`. -/
theorem memLp_exponentialShapelet_Ioi {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    MemLp (exponentialShapelet β n) 2 (volume.restrict (Set.Ioi (0 : ℝ))) :=
  (Lp.memLp (exponentialShapeletHilbertBasis ℝ hβ n)).ae_eq
    (coeFn_exponentialShapeletHilbertBasis_real hβ n)

/-- **Pairwise `L²((0, ∞))` orthonormality of exponential shapelets**:
$\int_0^\infty \psi_i(t; \beta)\psi_j(t; \beta)\,\mathrm{d}t = \delta_{i j}$. -/
theorem integral_Ioi_exponentialShapelet_mul {β : ℝ} (hβ : 0 < β) (i j : ℕ) :
    ∫ t in Set.Ioi (0 : ℝ), exponentialShapelet β i t * exponentialShapelet β j t =
      if i = j then 1 else 0 := by
  rw [← orthonormal_iff_ite.mp (exponentialShapeletHilbertBasis ℝ hβ).orthonormal i j, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_exponentialShapeletHilbertBasis_real hβ i,
    coeFn_exponentialShapeletHilbertBasis_real hβ j] with t hi hj
  rw [hi, hj, RCLike.inner_apply, conj_trivial, mul_comm]

/-- For every real kernel `κ ∈ L²((0, ∞))`, the `n`-th Hilbert-basis coordinate of `hκ.toLp κ`
with respect to `exponentialShapeletHilbertBasis ℝ hβ` equals `exponentialShapeletCoeff β κ n`. -/
theorem repr_exponentialShapeletHilbertBasis_real {β : ℝ} (hβ : 0 < β) {κ : ℝ → ℝ}
    (hκ : MemLp κ 2 (volume.restrict (Set.Ioi (0 : ℝ)))) (n : ℕ) :
    (exponentialShapeletHilbertBasis ℝ hβ).repr (hκ.toLp κ) n = exponentialShapeletCoeff β κ n := by
  rw [HilbertBasis.repr_apply_apply, L2.inner_def, exponentialShapeletCoeff_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_exponentialShapeletHilbertBasis_real hβ n, hκ.coeFn_toLp] with t hψ ht
  rw [hψ, ht, RCLike.inner_apply, conj_trivial, mul_comm]

/-- **Unconditional `L²((0, ∞))` Hilbert-basis expansion** of a square-integrable kernel `κ` in
the exponential shapelets at scale `0 < β`. -/
theorem hasSum_exponentialShapelet {β : ℝ} (hβ : 0 < β) {κ : ℝ → ℝ}
    (hκ : MemLp κ 2 (volume.restrict (Set.Ioi (0 : ℝ)))) :
    HasSum (fun n : ℕ ↦ exponentialShapeletCoeff β κ n • exponentialShapeletHilbertBasis ℝ hβ n)
      (hκ.toLp κ) := by
  simpa only [repr_exponentialShapeletHilbertBasis_real hβ hκ] using
    (exponentialShapeletHilbertBasis ℝ hβ).hasSum_repr (hκ.toLp κ)

/-- Every truncated shapelet expansion `exponentialShapeletPartialSum β κ N` belongs to
`L²((0, ∞))` for `0 < β`. -/
theorem memLp_exponentialShapeletPartialSum_Ioi {β : ℝ} (hβ : 0 < β) (κ : ℝ → ℝ) (N : ℕ) :
    MemLp (exponentialShapeletPartialSum β κ N) 2 (volume.restrict (Set.Ioi (0 : ℝ))) :=
  memLp_finsetSum (Finset.range (N + 1)) fun n _ ↦
    (memLp_exponentialShapelet_Ioi hβ n).const_mul (exponentialShapeletCoeff β κ n)

private lemma toLp_exponentialShapeletPartialSum_eq {β : ℝ} (hβ : 0 < β) (κ : ℝ → ℝ) (N : ℕ) :
    (memLp_exponentialShapeletPartialSum_Ioi hβ κ N).toLp (exponentialShapeletPartialSum β κ N) =
      ∑ n ∈ Finset.range (N + 1),
        exponentialShapeletCoeff β κ n • exponentialShapeletHilbertBasis ℝ hβ n := by
  refine Lp.ext ?_
  have hsum_ae := Lp.coeFn_fun_finsetSum (Finset.range (N + 1))
    (fun n ↦ exponentialShapeletCoeff β κ n • exponentialShapeletHilbertBasis ℝ hβ n)
  have hterms : ∀ n ∈ Finset.range (N + 1),
      ⇑(exponentialShapeletCoeff β κ n • exponentialShapeletHilbertBasis ℝ hβ n) =ᵐ[
        volume.restrict (Set.Ioi (0 : ℝ))]
      fun t ↦ exponentialShapeletCoeff β κ n * exponentialShapelet β n t := fun n _ ↦ by
    filter_upwards [Lp.coeFn_smul (exponentialShapeletCoeff β κ n)
      (exponentialShapeletHilbertBasis ℝ hβ n),
      coeFn_exponentialShapeletHilbertBasis_real hβ n] with t hsmul hψ
    rw [hsmul, Pi.smul_apply, hψ, smul_eq_mul]
  filter_upwards [MemLp.coeFn_toLp (memLp_exponentialShapeletPartialSum_Ioi hβ κ N), hsum_ae,
    (ae_ball_iff (Finset.countable_toSet _)).mpr hterms] with t hL hR hall
  rw [hL, hR, exponentialShapeletPartialSum_def]
  exact Finset.sum_congr rfl fun n hn ↦ (hall n hn).symm

/-- Convergence in `Lp ℝ 2 (volume.restrict (Set.Ioi 0))` of the truncated shapelet partial sums
to `hκ.toLp κ` as `N → ∞`. -/
theorem tendsto_lp_exponentialShapeletPartialSum {β : ℝ} (hβ : 0 < β) {κ : ℝ → ℝ}
    (hκ : MemLp κ 2 (volume.restrict (Set.Ioi (0 : ℝ)))) :
    Tendsto (fun N : ℕ ↦ (memLp_exponentialShapeletPartialSum_Ioi hβ κ N).toLp
      (exponentialShapeletPartialSum β κ N)) atTop (𝓝 (hκ.toLp κ)) := by
  simp_rw [toLp_exponentialShapeletPartialSum_eq hβ κ]
  exact (hasSum_exponentialShapelet hβ hκ).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

private lemma toReal_eLpNorm_sub_partialSum_eq_norm {β : ℝ} (hβ : 0 < β) {κ : ℝ → ℝ}
    (hκ : MemLp κ 2 (volume.restrict (Set.Ioi (0 : ℝ)))) (N : ℕ) :
    (eLpNorm (fun t ↦ κ t - exponentialShapeletPartialSum β κ N t) 2
      (volume.restrict (Set.Ioi (0 : ℝ)))).toReal =
    ‖hκ.toLp κ - (memLp_exponentialShapeletPartialSum_Ioi hβ κ N).toLp
      (exponentialShapeletPartialSum β κ N)‖ := by
  have hsub : MemLp (fun t ↦ κ t - exponentialShapeletPartialSum β κ N t) 2
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    hκ.sub (memLp_exponentialShapeletPartialSum_Ioi hβ κ N)
  have htoLp : hsub.toLp (fun t ↦ κ t - exponentialShapeletPartialSum β κ N t) =
      hκ.toLp κ - (memLp_exponentialShapeletPartialSum_Ioi hβ κ N).toLp
        (exponentialShapeletPartialSum β κ N) :=
    MemLp.toLp_sub hκ (memLp_exponentialShapeletPartialSum_Ioi hβ κ N)
  rw [← Lp.norm_toLp _ hsub, htoLp]

private lemma tendsto_norm_toLp_sub_partialSum {β : ℝ} (hβ : 0 < β) {κ : ℝ → ℝ}
    (hκ : MemLp κ 2 (volume.restrict (Set.Ioi (0 : ℝ)))) :
    Tendsto (fun N : ℕ ↦ ‖hκ.toLp κ -
      (memLp_exponentialShapeletPartialSum_Ioi hβ κ N).toLp
        (exponentialShapeletPartialSum β κ N)‖) atTop (𝓝 0) := by
  simpa only [norm_sub_rev] using
    tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_lp_exponentialShapeletPartialSum hβ hκ)

/-- Convergence of the `L²((0, ∞))` seminorm `eLpNorm (κ - κ_N) 2` to `0` as `N → ∞`. -/
theorem tendsto_eLpNorm_sub_exponentialShapeletPartialSum {β : ℝ} (hβ : 0 < β) {κ : ℝ → ℝ}
    (hκ : MemLp κ 2 (volume.restrict (Set.Ioi (0 : ℝ)))) :
    Tendsto (fun N : ℕ ↦ eLpNorm (fun t ↦ κ t - exponentialShapeletPartialSum β κ N t) 2
      (volume.restrict (Set.Ioi (0 : ℝ)))) atTop (𝓝 0) := by
  have heq : ∀ N : ℕ,
      eLpNorm (fun t ↦ κ t - exponentialShapeletPartialSum β κ N t) 2
        (volume.restrict (Set.Ioi (0 : ℝ))) =
      ENNReal.ofReal ‖hκ.toLp κ - (memLp_exponentialShapeletPartialSum_Ioi hβ κ N).toLp
        (exponentialShapeletPartialSum β κ N)‖ := fun N ↦ by
    have hsub : MemLp (fun t ↦ κ t - exponentialShapeletPartialSum β κ N t) 2
        (volume.restrict (Set.Ioi (0 : ℝ))) :=
      hκ.sub (memLp_exponentialShapeletPartialSum_Ioi hβ κ N)
    rw [← toReal_eLpNorm_sub_partialSum_eq_norm hβ hκ N,
      ENNReal.ofReal_toReal hsub.eLpNorm_ne_top]
  simp_rw [heq]
  have hcont := (ENNReal.continuous_ofReal.tendsto 0).comp
    (tendsto_norm_toLp_sub_partialSum hβ hκ)
  rwa [ENNReal.ofReal_zero] at hcont

/-- **Parseval's identity (`HasSum` form)** for exponential shapelets on `(0, ∞)`. -/
theorem hasSum_sq_exponentialShapeletCoeff {β : ℝ} (hβ : 0 < β) {κ : ℝ → ℝ}
    (hκ : MemLp κ 2 (volume.restrict (Set.Ioi (0 : ℝ)))) :
    HasSum (fun n : ℕ ↦ exponentialShapeletCoeff β κ n ^ 2)
      (∫ t in Set.Ioi (0 : ℝ), κ t ^ 2) := by
  have hparseval := (exponentialShapeletHilbertBasis ℝ hβ).hasSum_inner_mul_inner
    (hκ.toLp κ) (hκ.toLp κ)
  have hterm : (fun n : ℕ ↦ ⟪hκ.toLp κ, exponentialShapeletHilbertBasis ℝ hβ n⟫_ℝ *
      ⟪exponentialShapeletHilbertBasis ℝ hβ n, hκ.toLp κ⟫_ℝ) =
      fun n : ℕ ↦ exponentialShapeletCoeff β κ n ^ 2 := by
    ext n; rw [real_inner_comm _ (hκ.toLp κ), ← sq, ← HilbertBasis.repr_apply_apply,
      repr_exponentialShapeletHilbertBasis_real hβ hκ n]
  have hrhs : ⟪hκ.toLp κ, hκ.toLp κ⟫_ℝ = ∫ t in Set.Ioi (0 : ℝ), κ t ^ 2 :=
    integral_congr_ae (hκ.coeFn_toLp.mono fun t ht ↦ by
      dsimp only at ht ⊢; rw [ht, RCLike.inner_apply, conj_trivial, sq])
  rwa [hterm, hrhs] at hparseval

/-- Square-summability of the exponential shapelet coefficients of any `κ ∈ L²((0, ∞))`. -/
theorem summable_sq_exponentialShapeletCoeff {β : ℝ} (hβ : 0 < β) {κ : ℝ → ℝ}
    (hκ : MemLp κ 2 (volume.restrict (Set.Ioi (0 : ℝ)))) :
    Summable fun n : ℕ ↦ exponentialShapeletCoeff β κ n ^ 2 :=
  (hasSum_sq_exponentialShapeletCoeff hβ hκ).summable

/-- **Parseval's identity (`tsum` form)**:
$\sum_{n = 0}^\infty c_n(\kappa; \beta)^2 = \int_0^\infty \kappa(t)^2\,\mathrm{d}t$. -/
theorem tsum_sq_exponentialShapeletCoeff {β : ℝ} (hβ : 0 < β) {κ : ℝ → ℝ}
    (hκ : MemLp κ 2 (volume.restrict (Set.Ioi (0 : ℝ)))) :
    (∑' n : ℕ, exponentialShapeletCoeff β κ n ^ 2) = ∫ t in Set.Ioi (0 : ℝ), κ t ^ 2 :=
  (hasSum_sq_exponentialShapeletCoeff hβ hκ).tsum_eq

end HilbertBasis

/-! ### Section 3: Gamma-PDF Superposition, Total Integral, Sparsity, and Memory Convergence -/

section GammaSuperpositionAndMemory

/-- **Finite Gamma-PDF superposition**: for `0 < β`, every `exponentialShapelet β n` decomposes
pointwise on `ℝ` as a finite binomial linear combination of the integer-shape Gamma probability
densities `gammaPDFReal (k + 1) (1 / β)`. -/
theorem exponentialShapelet_eq_sum_gammaPDFReal {β : ℝ} (hβ : 0 < β) (n : ℕ) (t : ℝ) :
    exponentialShapelet β n t = (-1 : ℝ) ^ n * Real.sqrt (2 * β) *
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (-2 : ℝ) ^ k * gammaPDFReal ((k + 1 : ℕ) : ℝ) (1 / β) t := by
  rcases lt_or_ge t 0 with ht | ht
  · rw [exponentialShapelet_of_neg n ht]
    have hzero : ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (-2 : ℝ) ^ k * gammaPDFReal ((k + 1 : ℕ) : ℝ) (1 / β) t = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by rw [gammaPDFReal_of_neg_aux ht, mul_zero]
    rw [hzero, mul_zero]
  · have hsqrt : Real.sqrt (2 * β) = Real.sqrt (2 / β) * β := by
      have hsq : 2 * β = 2 / β * β ^ 2 := by field_simp [hβ.ne']
      rw [hsq, Real.sqrt_mul (by positivity), Real.sqrt_sq hβ.le]
    rw [exponentialShapelet_of_nonneg n ht, hsqrt, genLaguerre_def, eval_finsetSum,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [eval_mul, eval_C, eval_pow, eval_X, zero_add, Ring.choose_natCast, Nat.choose_symm hkn,
      TauCeti.Probability.gammaPDFReal_nat_eq (show 1 ≤ k + 1 by omega) ht, Nat.add_sub_cancel,
      show -(1 / β * t) = -t / β by ring, pow_succ]
    have hfac : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hβ_ne : β ≠ 0 := hβ.ne'
    have hpow : (-1 : ℝ) ^ k * (2 * t / β) ^ k = (-2 : ℝ) ^ k * t ^ k * (1 / β) ^ k := by
      rw [← mul_pow, ← mul_pow, ← mul_pow]; congr 1; ring
    calc (-1 : ℝ) ^ n * Real.sqrt (2 / β) * Real.exp (-t / β) *
            ((-1 : ℝ) ^ k * (n.choose k : ℝ) / (k ! : ℝ) * (2 * t / β) ^ k)
        = (-1 : ℝ) ^ n * Real.sqrt (2 / β) * Real.exp (-t / β) * (n.choose k : ℝ) / (k ! : ℝ) *
            ((-1 : ℝ) ^ k * (2 * t / β) ^ k) := by ring
      _ = (-1 : ℝ) ^ n * Real.sqrt (2 / β) * Real.exp (-t / β) * (n.choose k : ℝ) / (k ! : ℝ) *
            ((-2 : ℝ) ^ k * t ^ k * (1 / β) ^ k) := by rw [hpow]
      _ = (-1 : ℝ) ^ n * (Real.sqrt (2 / β) * β) * ((n.choose k : ℝ) * (-2 : ℝ) ^ k *
            ((1 / β) ^ k * (1 / β) / (k ! : ℝ) * t ^ k * Real.exp (-t / β))) := by
        field_simp [hβ_ne, hfac]

/-- **Finite Erlang-kernel superposition**: for `0 < β` and any integer order `1 ≤ M`
(horizon `T = M * β`, so `M / T = 1 / β`), `exponentialShapelet β n` decomposes pointwise on `ℝ`
as a finite binomial linear combination of the Erlang kernels `erlangKernel M (M * β) (k + 1)`. -/
theorem exponentialShapelet_eq_sum_erlangKernel {β : ℝ} (hβ : 0 < β) {M : ℕ} (hM : 1 ≤ M)
    (n : ℕ) (t : ℝ) :
    exponentialShapelet β n t = (-1 : ℝ) ^ n * Real.sqrt (2 * β) *
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (-2 : ℝ) ^ k * erlangKernel M ((M : ℝ) * β) (k + 1) t := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hT : 0 < (M : ℝ) * β := mul_pos hM_pos hβ
  have hr : (M : ℝ) / ((M : ℝ) * β) = 1 / β := by field_simp [hM_pos.ne', hβ.ne']
  rw [exponentialShapelet_eq_sum_gammaPDFReal hβ n t]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [erlangKernel_eq_gammaPDFReal hM (Nat.succ_pos k) hT t, hr]

/-- Finite Erlang-memory decomposition of an exponential-shapelet distributed memory on any real
normed space `E`: for `0 < β`, `1 ≤ M`, and continuous past-bounded `x : ℝ → E`,
`distributedMemory (exponentialShapelet β n) x t` is a finite linear combination of the Erlang
memory stages `distributedMemory (erlangKernel M (M * β) (k + 1)) x t`. -/
theorem distributedMemory_exponentialShapelet_eq_sum {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {β : ℝ} (hβ : 0 < β) {M : ℕ} (hM : 1 ≤ M)
    {x : ℝ → E} (hx_cont : Continuous x) (hx_bdd : IsBoundedOnPast x) (n : ℕ) (t : ℝ) :
    distributedMemory (exponentialShapelet β n) x t =
      ((-1 : ℝ) ^ n * Real.sqrt (2 * β)) • ∑ k ∈ Finset.range (n + 1),
        ((n.choose k : ℝ) * (-2 : ℝ) ^ k) •
          distributedMemory (erlangKernel M ((M : ℝ) * β) (k + 1)) x t := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hT : 0 < (M : ℝ) * β := mul_pos hM_pos hβ
  rw [distributedMemory_def]
  have hcongr : ∫ τ in Set.Ioi (0 : ℝ), exponentialShapelet β n τ • x (t - τ) =
      ∫ τ in Set.Ioi (0 : ℝ), ((-1 : ℝ) ^ n * Real.sqrt (2 * β)) •
        ∑ k ∈ Finset.range (n + 1), ((n.choose k : ℝ) * (-2 : ℝ) ^ k) •
          (erlangKernel M ((M : ℝ) * β) (k + 1) τ • x (t - τ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ ?_
    rw [exponentialShapelet_eq_sum_erlangKernel hβ hM n τ, mul_smul, Finset.sum_smul]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_smul]
  have hsum_int :
      (∫ τ in Set.Ioi (0 : ℝ), ∑ k ∈ Finset.range (n + 1),
        ((n.choose k : ℝ) * (-2 : ℝ) ^ k) •
          (erlangKernel M ((M : ℝ) * β) (k + 1) τ • x (t - τ))) =
      ∑ k ∈ Finset.range (n + 1), ∫ τ in Set.Ioi (0 : ℝ),
        ((n.choose k : ℝ) * (-2 : ℝ) ^ k) •
          (erlangKernel M ((M : ℝ) * β) (k + 1) τ • x (t - τ)) :=
    integral_finsetSum (Finset.range (n + 1)) fun k _ ↦
      (integrableOn_erlangKernel_smul_sub hM (Nat.succ_pos k) hT hx_cont hx_bdd t).smul _
  rw [hcongr, integral_smul, hsum_int]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_smul, distributedMemory_def]

/-- Every exponential shapelet is Lebesgue integrable on `ℝ` for `0 < β`. -/
theorem integrable_exponentialShapelet {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    Integrable (exponentialShapelet β n) := by
  rw [funext (exponentialShapelet_eq_sum_gammaPDFReal hβ n)]
  refine (integrable_finsetSum (Finset.range (n + 1)) fun k _ ↦ ?_).const_mul _
  exact (TauCeti.Probability.integrable_gammaPDFReal (Nat.cast_pos.mpr (Nat.succ_pos k))
    (one_div_pos.mpr hβ)).const_mul _

/-- Every exponential shapelet is Lebesgue integrable on `(0, ∞)` for `0 < β`. -/
theorem integrableOn_exponentialShapelet_Ioi {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    IntegrableOn (exponentialShapelet β n) (Set.Ioi (0 : ℝ)) :=
  (integrable_exponentialShapelet hβ n).integrableOn

private lemma integral_Ioi_gammaPDFReal_eq_one {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∫ t in Set.Ioi (0 : ℝ), gammaPDFReal a r t = 1 := by
  have hprob : IsProbabilityMeasure (gammaMeasure a r) := isProbabilityMeasure_gammaMeasure ha hr
  have h1 : ∫ _ : ℝ, (1 : ℝ) ∂gammaMeasure a r = 1 := by simp
  rw [TauCeti.Probability.integral_gammaMeasure_eq ha hr] at h1
  simp only [smul_eq_mul, mul_one] at h1
  have hcompl : ∀ t ∉ Set.Ici (0 : ℝ), gammaPDFReal a r t = 0 := fun t ht ↦
    gammaPDFReal_of_neg_aux (not_le.mp ht)
  rwa [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl, integral_Ici_eq_integral_Ioi] at h1

/-- **Mode-independent positive total integral**: for `0 < β` and every `n : ℕ`,
$\int_0^\infty \psi_n(t; \beta)\,\mathrm{d}t = \sqrt{2\beta}$. -/
theorem integral_Ioi_exponentialShapelet {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    ∫ t in Set.Ioi (0 : ℝ), exponentialShapelet β n t = Real.sqrt (2 * β) := by
  have hcongr : ∫ t in Set.Ioi (0 : ℝ), exponentialShapelet β n t =
      ∫ t in Set.Ioi (0 : ℝ), (-1 : ℝ) ^ n * Real.sqrt (2 * β) * ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (-2 : ℝ) ^ k * gammaPDFReal ((k + 1 : ℕ) : ℝ) (1 / β) t :=
    setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ exponentialShapelet_eq_sum_gammaPDFReal hβ n t
  rw [hcongr, integral_const_mul, integral_finsetSum (Finset.range (n + 1)) fun k _ ↦
    ((TauCeti.Probability.integrable_gammaPDFReal (Nat.cast_pos.mpr (Nat.succ_pos k))
      (one_div_pos.mpr hβ)).const_mul _).integrableOn]
  have hsum : (∑ k ∈ Finset.range (n + 1), ∫ t in Set.Ioi (0 : ℝ),
        (n.choose k : ℝ) * (-2 : ℝ) ^ k * gammaPDFReal ((k + 1 : ℕ) : ℝ) (1 / β) t) =
      (-1 : ℝ) ^ n := by
    have hterms : ∀ k ∈ Finset.range (n + 1), (∫ t in Set.Ioi (0 : ℝ),
          (n.choose k : ℝ) * (-2 : ℝ) ^ k * gammaPDFReal ((k + 1 : ℕ) : ℝ) (1 / β) t) =
        (-2 : ℝ) ^ k * (1 : ℝ) ^ (n - k) * (n.choose k : ℝ) := fun k _ ↦ by
      rw [integral_const_mul, integral_Ioi_gammaPDFReal_eq_one
        (Nat.cast_pos.mpr (Nat.succ_pos k)) (one_div_pos.mpr hβ)]; ring
    rw [Finset.sum_congr rfl hterms, ← add_pow (-2 : ℝ) 1 n]; norm_num
  have h1 : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
  rw [hsum]; linear_combination Real.sqrt (2 * β) * h1

/-- Full-line Lebesgue integral of `exponentialShapelet β n` for `0 < β`. -/
theorem integral_exponentialShapelet {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    ∫ t : ℝ, exponentialShapelet β n t = Real.sqrt (2 * β) := by
  have hcompl : ∀ t ∉ Set.Ici (0 : ℝ), exponentialShapelet β n t = 0 := fun t ht ↦
    exponentialShapelet_of_neg n (not_le.mp ht)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl, integral_Ici_eq_integral_Ioi,
    integral_Ioi_exponentialShapelet hβ n]

private lemma gammaPDFReal_one_eq_mul_exponentialShapelet_zero {T : ℝ} (hT : 0 < T)
    {t : ℝ} (ht : 0 ≤ t) :
    gammaPDFReal 1 (1 / T) t = 1 / Real.sqrt (2 * T) * exponentialShapelet T 0 t := by
  rw [TauCeti.Probability.gammaPDFReal_of_nonneg ht, exponentialShapelet_zero_index ht,
    Real.rpow_one, Real.Gamma_one, div_one, sub_self, Real.rpow_zero, mul_one,
    show -(1 / T * t) = -t / T by ring]
  have hratio : 1 / Real.sqrt (2 * T) * Real.sqrt (2 / T) = 1 / T := by
    rw [one_div_mul_eq_div, ← Real.sqrt_div (by positivity : 0 ≤ 2 / T),
      show (2 / T) / (2 * T) = (1 / T) ^ 2 by field_simp [hT.ne'], Real.sqrt_sq (by positivity)]
  rw [← mul_assoc, hratio]

/-- **Scale-matching sparsity formula**: for `0 < T`, the exponential delay kernel
`gammaPDFReal 1 (1 / T)` has shapelet coefficients `(if n = 0 then 1 / √(2 * T) else 0)` at the
matched scale `β = T`. -/
theorem exponentialShapeletCoeff_gammaPDFReal_one {T : ℝ} (hT : 0 < T) (n : ℕ) :
    exponentialShapeletCoeff T (gammaPDFReal 1 (1 / T)) n =
      if n = 0 then 1 / Real.sqrt (2 * T) else 0 := by
  rw [exponentialShapeletCoeff_def]
  have hcongr : ∫ t in Set.Ioi (0 : ℝ), exponentialShapelet T n t * gammaPDFReal 1 (1 / T) t =
      ∫ t in Set.Ioi (0 : ℝ),
        1 / Real.sqrt (2 * T) * (exponentialShapelet T n t * exponentialShapelet T 0 t) :=
    setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
      rw [gammaPDFReal_one_eq_mul_exponentialShapelet_zero hT ht.le]; ring
  rw [hcongr, integral_const_mul, integral_Ioi_exponentialShapelet_mul hT n 0]; split_ifs <;> ring

/-- **Scale-matching sparsity (`n = 0` mode)**:
$c_0(\gamma_{1, 1/T}; T) = 1 / \sqrt{2T}$. -/
theorem exponentialShapeletCoeff_gammaPDFReal_one_zero {T : ℝ} (hT : 0 < T) :
    exponentialShapeletCoeff T (gammaPDFReal 1 (1 / T)) 0 = 1 / Real.sqrt (2 * T) := by
  rw [exponentialShapeletCoeff_gammaPDFReal_one hT 0, ite_eq_left rfl]

/-- **Scale-matching sparsity (higher modes vanish)**:
$c_{n + 1}(\gamma_{1, 1/T}; T) = 0$ for every `n : ℕ`. -/
@[grind =]
theorem exponentialShapeletCoeff_gammaPDFReal_one_succ {T : ℝ} (hT : 0 < T) (n : ℕ) :
    exponentialShapeletCoeff T (gammaPDFReal 1 (1 / T)) (n + 1) = 0 := by
  rw [exponentialShapeletCoeff_gammaPDFReal_one hT (n + 1), ite_eq_right (Nat.succ_ne_zero n)]

/-- Square-integrability of the exponential delay density `gammaPDFReal 1 (1 / T)` on `(0, ∞)`. -/
theorem memLp_gammaPDFReal_one_Ioi {T : ℝ} (hT : 0 < T) :
    MemLp (gammaPDFReal 1 (1 / T)) 2 (volume.restrict (Set.Ioi (0 : ℝ))) :=
  ((memLp_exponentialShapelet_Ioi hT 0).const_mul (1 / Real.sqrt (2 * T))).ae_eq
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ ht ↦
      (gammaPDFReal_one_eq_mul_exponentialShapelet_zero hT ht.le).symm)

/-- Exact `L²((0, ∞))` squared norm `∫_{0}^{∞} γ_{1, 1/T}(t)² dt = 1 / (2 * T)` via Parseval and
single-mode sparsity. -/
theorem integral_Ioi_sq_gammaPDFReal_one {T : ℝ} (hT : 0 < T) :
    ∫ t in Set.Ioi (0 : ℝ), gammaPDFReal 1 (1 / T) t ^ 2 = 1 / (2 * T) := by
  rw [← tsum_sq_exponentialShapeletCoeff hT (memLp_gammaPDFReal_one_Ioi hT),
    tsum_eq_single 0 fun n hn ↦ by
      cases n with
      | zero => exact absurd rfl hn
      | succ m => rw [exponentialShapeletCoeff_gammaPDFReal_one_succ hT m, sq, zero_mul],
    exponentialShapeletCoeff_gammaPDFReal_one_zero hT, div_pow, one_pow,
    Real.sq_sqrt (by positivity)]

private lemma integrableOn_Ioi_mul_of_memLp_two {f g : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioi (0 : ℝ))))
    (hg : MemLp g 2 (volume.restrict (Set.Ioi (0 : ℝ)))) :
    IntegrableOn (fun τ ↦ f τ * g τ) (Set.Ioi (0 : ℝ)) := by
  refine (L2.integrable_inner (𝕜 := ℝ) (hf.toLp f) (hg.toLp g)).congr ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with τ h₁ h₂
  rw [h₁, h₂, RCLike.inner_apply, conj_trivial, mul_comm]

/-- **Quantitative `L²` Cauchy–Schwarz error bound** for replacing a square-integrable memory
kernel `κ` by its `N`-th exponential shapelet partial sum against a past trajectory segment
`τ ↦ x (t - τ) ∈ L²((0, ∞))`. -/
theorem abs_integral_Ioi_sub_exponentialShapeletPartialSum_le {β : ℝ} (hβ : 0 < β)
    {κ x : ℝ → ℝ} {t : ℝ}
    (hκ : MemLp κ 2 (volume.restrict (Set.Ioi (0 : ℝ))))
    (hx : MemLp (fun τ ↦ x (t - τ)) 2 (volume.restrict (Set.Ioi (0 : ℝ)))) (N : ℕ) :
    |(∫ τ in Set.Ioi (0 : ℝ), κ τ * x (t - τ)) -
        ∫ τ in Set.Ioi (0 : ℝ), exponentialShapeletPartialSum β κ N τ * x (t - τ)| ≤
      (eLpNorm (fun τ ↦ κ τ - exponentialShapeletPartialSum β κ N τ) 2
          (volume.restrict (Set.Ioi (0 : ℝ)))).toReal *
        (eLpNorm (fun τ ↦ x (t - τ)) 2 (volume.restrict (Set.Ioi (0 : ℝ)))).toReal := by
  have hκN := memLp_exponentialShapeletPartialSum_Ioi hβ κ N
  have hsub : MemLp (fun τ ↦ κ τ - exponentialShapeletPartialSum β κ N τ) 2
      (volume.restrict (Set.Ioi (0 : ℝ))) := hκ.sub hκN
  have hdiff : (∫ τ in Set.Ioi (0 : ℝ), κ τ * x (t - τ)) -
        (∫ τ in Set.Ioi (0 : ℝ), exponentialShapeletPartialSum β κ N τ * x (t - τ)) =
      ⟪hsub.toLp (fun τ ↦ κ τ - exponentialShapeletPartialSum β κ N τ),
        hx.toLp (fun τ ↦ x (t - τ))⟫_ℝ := by
    rw [← integral_sub (integrableOn_Ioi_mul_of_memLp_two hκ hx)
      (integrableOn_Ioi_mul_of_memLp_two hκN hx), L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hsub.coeFn_toLp, hx.coeFn_toLp] with τ h₁ h₂
    rw [h₁, h₂, RCLike.inner_apply, conj_trivial]; ring
  rw [hdiff, ← Lp.norm_toLp _ hsub, ← Lp.norm_toLp _ hx]
  exact abs_real_inner_le_norm _ _

/-- **Convergence of truncated shapelet distributed-memory integrals**: for `0 < β`,
`κ ∈ L²((0, ∞))`, and `τ ↦ x (t - τ) ∈ L²((0, ∞))`, the truncated memory integrals converge to the
exact distributed-memory integral as `N → ∞`. -/
theorem tendsto_integral_Ioi_exponentialShapeletPartialSum_mul {β : ℝ} (hβ : 0 < β)
    {κ x : ℝ → ℝ} {t : ℝ}
    (hκ : MemLp κ 2 (volume.restrict (Set.Ioi (0 : ℝ))))
    (hx : MemLp (fun τ ↦ x (t - τ)) 2 (volume.restrict (Set.Ioi (0 : ℝ)))) :
    Tendsto
      (fun N : ℕ ↦ ∫ τ in Set.Ioi (0 : ℝ), exponentialShapeletPartialSum β κ N τ * x (t - τ))
      atTop (𝓝 (∫ τ in Set.Ioi (0 : ℝ), κ τ * x (t - τ))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnorm_tendsto : Tendsto (fun N : ℕ ↦
      (eLpNorm (fun τ ↦ κ τ - exponentialShapeletPartialSum β κ N τ) 2
          (volume.restrict (Set.Ioi (0 : ℝ)))).toReal *
        (eLpNorm (fun τ ↦ x (t - τ)) 2 (volume.restrict (Set.Ioi (0 : ℝ)))).toReal)
      atTop (𝓝 0) := by
    simp_rw [toReal_eLpNorm_sub_partialSum_eq_norm hβ hκ]
    simpa only [zero_mul] using (tendsto_norm_toLp_sub_partialSum hβ hκ).mul_const _
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) hnorm_tendsto
  rw [Real.norm_eq_abs, abs_sub_comm]
  exact abs_integral_Ioi_sub_exponentialShapeletPartialSum_le hβ hκ hx N

end GammaSuperpositionAndMemory

end Dynamics
