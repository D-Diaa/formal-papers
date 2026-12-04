module

public import PaperLib.LinearAlgebra.TensorProduct.Rank
public import PaperLib.NumericalAnalysis.Quadrature.SincQuadrature
public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Basic

/-!
# Canonical Tensor Approximation of the Newton Kernel via Sinc–Gaussian Quadrature

This module develops the Gaussian–Laplace integral representation of the radial Newton kernel
$1 / r$ and the three-dimensional Euclidean Newtonian kernel $1 / (4 \pi \|x\|)$, establishes
uniform bi-exponential analytic strip decay and exponential sinc-quadrature convergence on
$[r_0, \infty)$ ($r_0 > 0$), and proves canonical polyadic (CP) separability, CP-rank bounds, and
disjoint-index range splitting for the resulting sinc–Gaussian tensor on arbitrary $d$-dimensional
product grids.

1. **Gaussian–Laplace integral representation**: starting from the half-line Gaussian integral
   $$
     \frac{1}{r} = \frac{2}{\sqrt{\pi}} \int_0^\infty e^{-t^2 r^2}\,\mathrm{d}t \qquad (r > 0),
   $$
   we deduce the normed-space identity for $\|x\|^{-1}$ ($x \ne 0$), bridge directly to
   `TauCeti.newtonianKernel 3`, and perform the change of variables $t = e^s$ to obtain the
   whole-line integral
   $$
     \frac{1}{r} = \frac{2}{\sqrt{\pi}} \int_{-\infty}^{\infty}
       e^s \exp\!\left(-e^{2 s} r^2\right)\,\mathrm{d}s \qquad (r > 0).
   $$
2. **Complex analytic strip decay and sinc quadrature**: the entire extension
   $g_r(z) = e^z \exp(-r^2 e^{2 z})$ satisfies `Quadrature.HasBiExpStripDecay` on every closed
   horizontal strip $\overline{\mathcal{D}_d}$ ($0 \le d < \pi / 4$) with left decay exponent
   $\alpha_- = 1$, arbitrary right decay exponent $\alpha_+ > 0$, and an explicit $r$-independent
   constant uniformly over $r \ge r_0 > 0$. Applying
   `Quadrature.abs_integral_re_sub_sincQuadTrunc_le` yields explicit exponential convergence of the
   truncated sinc–Gaussian approximation `sincNewtonApprox`.
3. **Canonical tensor separability and range splitting**: on any $d$-dimensional product grid, each
   Gaussian mode $\exp(-t^2 \sum_q (x_{q, i_q} - c_q)^2)$ factors as a rank-one `Matrix.outerProd`
   of one-dimensional factors `gaussianModeFactor`. Summing over an arbitrary finite index set
   $K \subset \mathbb{Z}$ yields `newtonSincTensor` with CP rank at most $|K|$, exact agreement with
   `sincNewtonApprox` on $K = [-M, N] \cap \mathbb{Z}$, uniform entrywise error bounds away from the
   pole, and additive short-range/long-range splitting over disjoint index sets $K_s \sqcup K_l$.
4. **Non-vacuity and pole-failure witnesses**: concrete `[Nontrivial]` rank-one witness on a
   $2 \times 2 \times 2$ grid, positive integral and strip-decay witnesses at $r = 1$, and negative
   pole-failure witnesses at $r = 0$ demonstrating both non-integrability and failure of strip
   decay.

## Main declarations

* `NumericalAnalysis.one_div_eq_integral_gaussian`,
  `NumericalAnalysis.inv_norm_eq_integral_gaussian`,
  `NumericalAnalysis.newtonianKernel_three_eq_integral_gaussian`,
  `NumericalAnalysis.one_div_eq_integral_exp_subst`,
  `NumericalAnalysis.inv_norm_eq_integral_exp_subst`: Gaussian–Laplace and exponentially substituted
  integral representations of $1 / r$, $\|x\|^{-1}$, and `TauCeti.newtonianKernel 3`.
* `NumericalAnalysis.newtonStripIntegrand`, `NumericalAnalysis.newtonStripDecayConst`,
  `NumericalAnalysis.hasBiExpStripDecay_newtonStripIntegrand`,
  `NumericalAnalysis.sincNewtonApprox`,
  `NumericalAnalysis.abs_one_div_sub_sincNewtonApprox_le_stripBoundaryL1`,
  `NumericalAnalysis.abs_one_div_sub_sincNewtonApprox_le`: complex strip extension, uniform
  $r$-independent bi-exponential decay on $\overline{\mathcal{D}_d}$ ($d < \pi / 4$), and
  exponential sinc-quadrature error bounds.
* `NumericalAnalysis.gaussianModeFactor`, `NumericalAnalysis.exp_neg_mul_sq_dist_eq_outerProd`,
  `NumericalAnalysis.cpRank_gaussianOuterProd_eq_one`, `NumericalAnalysis.newtonSincTensor`,
  `NumericalAnalysis.newtonSincTensor_eq_sincNewtonApprox`,
  `NumericalAnalysis.isCPDecomp_newtonSincTensor`, `NumericalAnalysis.cpRank_newtonSincTensor_le`,
  `NumericalAnalysis.cpRank_newtonSincTensor_Icc_le`, `NumericalAnalysis.newtonSincTensor_split`,
  `NumericalAnalysis.abs_inv_dist_sub_newtonSincTensor_le`: rank-one Gaussian mode separability,
  CP decomposition and rank bounds, range splitting, and end-to-end tensor approximation error.
* `NumericalAnalysis.cpRank_gaussianModeFactor_witness`,
  `NumericalAnalysis.one_div_one_eq_integral_gaussian_witness`,
  `NumericalAnalysis.hasBiExpStripDecay_newtonStripIntegrand_one_witness`,
  `NumericalAnalysis.not_integrableOn_gaussian_zero_witness`,
  `NumericalAnalysis.not_hasBiExpStripDecay_newtonStripIntegrand_zero`: positive and pole-failure
  sharpness witnesses.
-/

@[expose] public section

noncomputable section

namespace NumericalAnalysis

open MeasureTheory Set

/-! ### 1. Gaussian–Laplace Integral Representation of `1 / r` and the 3D Newtonian Kernel -/

section GaussianIntegralRep

/-- **Gaussian–Laplace integral representation of `1 / r`**: for every `r > 0`,
`1 / r = (2 / √π) * ∫ t in Ioi 0, exp (-(t ^ 2 * r ^ 2))`. -/
theorem one_div_eq_integral_gaussian {r : ℝ} (hr : 0 < r) :
    1 / r = (2 / Real.sqrt Real.pi) * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(t ^ 2 * r ^ 2)) := by
  have hfun : (fun t : ℝ ↦ Real.exp (-(t ^ 2 * r ^ 2))) = fun t ↦ Real.exp (-(r ^ 2) * t ^ 2) := by
    ext t
    ring_nf
  rw [hfun, integral_gaussian_Ioi (r ^ 2), Real.sqrt_div Real.pi_pos.le, Real.sqrt_sq hr.le]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hr0 : r ≠ 0 := hr.ne'
  field_simp

/-- **Gaussian–Laplace integral representation of `‖x‖⁻¹`** on an arbitrary normed additive
commutative group `E` away from the origin (`x ≠ 0`). -/
theorem inv_norm_eq_integral_gaussian {E : Type*} [NormedAddCommGroup E] {x : E} (hx : x ≠ 0) :
    ‖x‖⁻¹ = (2 / Real.sqrt Real.pi) * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(t ^ 2 * ‖x‖ ^ 2)) := by
  simpa only [one_div] using one_div_eq_integral_gaussian (norm_pos_iff.mpr hx)

/-- **Gaussian–Laplace integral representation of the 3D Euclidean Newtonian kernel**: for every
nonzero `x : EuclideanSpace ℝ (Fin 3)`,
`TauCeti.newtonianKernel 3 x = (1 / (2 * π * √π)) * ∫ t in Ioi 0, exp (-(t ^ 2 * ‖x‖ ^ 2))`. -/
theorem newtonianKernel_three_eq_integral_gaussian {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    TauCeti.newtonianKernel 3 x =
      (1 / (2 * Real.pi * Real.sqrt Real.pi)) *
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(t ^ 2 * ‖x‖ ^ 2)) := by
  rw [TauCeti.newtonianKernel_three, mul_inv, inv_norm_eq_integral_gaussian hx, ← mul_assoc]
  congr 1
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hsqrt : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp
  ring

/-- **Exponential-substitution integral representation of `1 / r`**: substituting `t = exp s` into
the half-line Gaussian integral gives, for every `r > 0`,
`1 / r = (2 / √π) * ∫ s : ℝ, exp s * exp (-(exp (2 * s) * r ^ 2))`. -/
theorem one_div_eq_integral_exp_subst {r : ℝ} (hr : 0 < r) :
    1 / r = (2 / Real.sqrt Real.pi) *
      ∫ s : ℝ, Real.exp s * Real.exp (-(Real.exp (2 * s) * r ^ 2)) := by
  rw [one_div_eq_integral_gaussian hr]
  congr 1
  have hderiv : ∀ s ∈ (Set.univ : Set ℝ), HasDerivWithinAt Real.exp (Real.exp s) Set.univ s :=
    fun s _ ↦ (Real.hasDerivAt_exp s).hasDerivWithinAt
  have hcov := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hderiv
    Real.exp_injective.injOn (fun t : ℝ ↦ Real.exp (-(t ^ 2 * r ^ 2)))
  rw [Set.image_univ, Real.range_exp, setIntegral_univ] at hcov
  rw [hcov]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
  dsimp only
  rw [smul_eq_mul, abs_of_pos (Real.exp_pos s), ← Real.exp_nat_mul]
  norm_num

/-- **Exponential-substitution integral representation of `‖x‖⁻¹`** on an arbitrary normed
additive commutative group `E` away from the origin (`x ≠ 0`). -/
theorem inv_norm_eq_integral_exp_subst {E : Type*} [NormedAddCommGroup E] {x : E} (hx : x ≠ 0) :
    ‖x‖⁻¹ = (2 / Real.sqrt Real.pi) *
      ∫ s : ℝ, Real.exp s * Real.exp (-(Real.exp (2 * s) * ‖x‖ ^ 2)) := by
  simpa only [one_div] using one_div_eq_integral_exp_subst (norm_pos_iff.mpr hx)

end GaussianIntegralRep

/-! ### 2. Complex Analytic Strip Decay and Sinc-Quadrature Exponential Convergence -/

section StripDecayAndSinc

/-- Complex-analytic entire extension of the exponential-substituted Gaussian integrand for
`1 / r`: $g_r(z) = e^z \exp(-r^2 e^{2 z})$. -/
def newtonStripIntegrand (r : ℝ) (z : ℂ) : ℂ :=
  Complex.exp z * Complex.exp (-(((r ^ 2 : ℝ) : ℂ) * Complex.exp (2 * z)))

/-- Definitional expansion of `newtonStripIntegrand`. -/
theorem newtonStripIntegrand_def (r : ℝ) (z : ℂ) :
    newtonStripIntegrand r z =
      Complex.exp z * Complex.exp (-(((r ^ 2 : ℝ) : ℂ) * Complex.exp (2 * z))) := rfl

/-- On the real axis $z = s \in \mathbb{R}$, `newtonStripIntegrand r s` has real part
$e^s \exp(-e^{2 s} r^2)$. -/
@[simp, grind =]
theorem re_newtonStripIntegrand_ofReal (r s : ℝ) :
    (newtonStripIntegrand r (s : ℂ)).re = Real.exp s * Real.exp (-(Real.exp (2 * s) * r ^ 2)) := by
  have hcast : newtonStripIntegrand r (s : ℂ) =
      ((Real.exp s * Real.exp (-(Real.exp (2 * s) * r ^ 2)) : ℝ) : ℂ) := by
    rw [newtonStripIntegrand_def]
    have hmul : (r ^ 2 : ℝ) * Real.exp (2 * s) = Real.exp (2 * s) * r ^ 2 := mul_comm _ _
    rw [← hmul]
    push_cast
    rfl
  rw [hcast, Complex.ofReal_re]

/-- Exact modulus formula for `newtonStripIntegrand r` at any complex argument `z : ℂ`. -/
theorem norm_newtonStripIntegrand (r : ℝ) (z : ℂ) :
    ‖newtonStripIntegrand r z‖ =
      Real.exp z.re * Real.exp (-(r ^ 2 * Real.exp (2 * z.re) * Real.cos (2 * z.im))) := by
  rw [newtonStripIntegrand_def, norm_mul, Complex.norm_exp, Complex.norm_exp]
  congr 2
  rw [Complex.neg_re, Complex.re_ofReal_mul, Complex.exp_re]
  have hre : ((2 : ℂ) * z).re = 2 * z.re := by simp
  have him : ((2 : ℂ) * z).im = 2 * z.im := by simp
  rw [hre, him, mul_assoc]

/-- Explicit $r$-independent bi-exponential strip-decay constant for `newtonStripIntegrand` on
$\overline{\mathcal{D}_d}$ ($0 \le d < \pi / 4$) with decay exponents $\alpha_- = 1$ and
$\alpha_+ > 0$ uniformly over $r \ge r_0 > 0$. -/
def newtonStripDecayConst (d r₀ α_pos : ℝ) : ℝ :=
  max 1 (((1 + α_pos) / (2 * r₀ ^ 2 * Real.cos (2 * d))) ^ ((1 + α_pos) / 2) *
    Real.exp (-((1 + α_pos) / 2)))

/-- Definitional expansion of `newtonStripDecayConst`. -/
theorem newtonStripDecayConst_def (d r₀ α_pos : ℝ) :
    newtonStripDecayConst d r₀ α_pos =
      max 1 (((1 + α_pos) / (2 * r₀ ^ 2 * Real.cos (2 * d))) ^ ((1 + α_pos) / 2) *
        Real.exp (-((1 + α_pos) / 2))) := rfl

/-- `newtonStripDecayConst` is always at least `1`. -/
theorem one_le_newtonStripDecayConst (d r₀ α_pos : ℝ) :
    1 ≤ newtonStripDecayConst d r₀ α_pos :=
  le_max_left _ _

/-- `newtonStripDecayConst` is strictly positive. -/
theorem newtonStripDecayConst_pos (d r₀ α_pos : ℝ) :
    0 < newtonStripDecayConst d r₀ α_pos :=
  lt_of_lt_of_le one_pos (one_le_newtonStripDecayConst d r₀ α_pos)

/-- Elementary super-exponential decay bound: for all `β > 0`, `p > 0`, and `x : ℝ`,
`exp (2 * p * x) * exp (-(β * exp (2 * x))) ≤ (p / β) ^ p * exp (-p)`. -/
private lemma exp_mul_exp_neg_mul_exp_le {β p : ℝ} (hβ : 0 < β) (hp : 0 < p) (x : ℝ) :
    Real.exp (2 * p * x) * Real.exp (-(β * Real.exp (2 * x))) ≤
      (p / β) ^ p * Real.exp (-p) := by
  set u : ℝ := Real.exp (2 * x)
  have hu : 0 < u := Real.exp_pos (2 * x)
  set t : ℝ := β * u / p
  have ht : 0 < t := by positivity
  have ht_le : t ≤ Real.exp (t - 1) := by linarith [Real.add_one_le_exp (t - 1)]
  have hpow : t ^ p ≤ Real.exp (t - 1) ^ p := Real.rpow_le_rpow ht.le ht_le hp.le
  have hrhs : Real.exp (t - 1) ^ p = Real.exp (β * u) * Real.exp (-p) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, ← Real.exp_add]
    congr 1
    dsimp [t]
    field_simp [hp.ne']
    ring
  have hlhs : t ^ p = (β / p) ^ p * Real.exp (2 * p * x) := by
    have ht_eq : t = (β / p) * u := by dsimp [t]; ring
    rw [ht_eq, Real.mul_rpow (div_pos hβ hp).le hu.le]
    congr 1
    rw [Real.rpow_def_of_pos hu, Real.log_exp]
    congr 1
    ring
  rw [hlhs, hrhs] at hpow
  have hinv_pos : 0 < (p / β) ^ p := Real.rpow_pos_of_pos (div_pos hp hβ) p
  have hexp_pos : 0 < Real.exp (-(β * u)) := Real.exp_pos _
  have hmul_inv : (p / β) ^ p * (β / p) ^ p = 1 := by
    rw [← Real.mul_rpow (div_pos hp hβ).le (div_pos hβ hp).le]
    have h1 : (p / β) * (β / p) = 1 := by field_simp [hp.ne', hβ.ne']
    rw [h1, Real.one_rpow]
  have hmul_exp : Real.exp (-(β * u)) * Real.exp (β * u) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hstep := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hpow hexp_pos.le) hinv_pos.le
  calc
    Real.exp (2 * p * x) * Real.exp (-(β * u))
      = (p / β) ^ p * (Real.exp (-(β * u)) * ((β / p) ^ p * Real.exp (2 * p * x))) := by
        calc
          Real.exp (2 * p * x) * Real.exp (-(β * u))
            = 1 * (Real.exp (2 * p * x) * Real.exp (-(β * u))) := (one_mul _).symm
          _ = ((p / β) ^ p * (β / p) ^ p) * (Real.exp (2 * p * x) * Real.exp (-(β * u))) := by
            rw [hmul_inv]
          _ = (p / β) ^ p * (Real.exp (-(β * u)) * ((β / p) ^ p * Real.exp (2 * p * x))) := by
            ring
    _ ≤ (p / β) ^ p * (Real.exp (-(β * u)) * (Real.exp (β * u) * Real.exp (-p))) := hstep
    _ = (p / β) ^ p * ((Real.exp (-(β * u)) * Real.exp (β * u)) * Real.exp (-p)) := by ring
    _ = (p / β) ^ p * Real.exp (-p) := by rw [hmul_exp, one_mul]

/-- **Uniform bi-exponential strip decay of `newtonStripIntegrand`**: for any strip half-width
`0 ≤ d < π / 4`, lower radius cutoff `0 < r₀ ≤ r`, and arbitrary right decay rate `0 < α_pos`,
`newtonStripIntegrand r` satisfies `Quadrature.HasBiExpStripDecay` on $\overline{\mathcal{D}_d}$
with left decay rate `1`, right decay rate `α_pos`, and the $r$-independent constant
`newtonStripDecayConst d r₀ α_pos`. -/
theorem hasBiExpStripDecay_newtonStripIntegrand {r r₀ d α_pos : ℝ}
    (hd0 : 0 ≤ d) (hd : d < Real.pi / 4) (hr₀ : 0 < r₀) (hr : r₀ ≤ r) (hα : 0 < α_pos) :
    Quadrature.HasBiExpStripDecay (newtonStripIntegrand r) d 1 α_pos
      (newtonStripDecayConst d r₀ α_pos) := by
  have hdiff : Differentiable ℂ (newtonStripIntegrand r) := by
    rw [funext (newtonStripIntegrand_def r)]
    fun_prop
  have hcos_pos : 0 < Real.cos (2 * d) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hβ_pos : 0 < r₀ ^ 2 * Real.cos (2 * d) := mul_pos (sq_pos_of_pos hr₀) hcos_pos
  have hnorm_le : ∀ z ∈ Quadrature.closedStrip d,
      ‖newtonStripIntegrand r z‖ ≤
        Real.exp z.re * Real.exp (-(r₀ ^ 2 * Real.cos (2 * d) * Real.exp (2 * z.re))) := by
    intro z hz
    rw [norm_newtonStripIntegrand]
    have him : |z.im| ≤ d := Quadrature.mem_closedStrip_iff.mp hz
    have hcos_ge : Real.cos (2 * d) ≤ Real.cos (2 * z.im) := by
      have h2im : |2 * z.im| ≤ 2 * d := by
        rw [abs_mul, abs_of_pos two_pos]
        linarith
      rw [← Real.cos_abs (2 * z.im)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) h2im
    have hr_sq : r₀ ^ 2 ≤ r ^ 2 := by nlinarith
    have hexp_ge : r₀ ^ 2 * Real.cos (2 * d) * Real.exp (2 * z.re) ≤
        r ^ 2 * Real.exp (2 * z.re) * Real.cos (2 * z.im) := by
      have h1 : r₀ ^ 2 * Real.cos (2 * d) ≤ r ^ 2 * Real.cos (2 * z.im) :=
        mul_le_mul hr_sq hcos_ge hcos_pos.le (sq_nonneg r)
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (2 * z.re)).le
      linarith
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hexp_ge))
      (Real.exp_pos z.re).le
  refine Quadrature.hasBiExpStripDecay_iff.mpr
    ⟨hdiff.differentiableOn, hdiff.continuous.continuousOn, ?_, ?_⟩
  · intro z hz _
    have h1 := hnorm_le z hz
    have h2 : Real.exp (-(r₀ ^ 2 * Real.cos (2 * d) * Real.exp (2 * z.re))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hβ_pos.le (Real.exp_pos _).le))
    have h3 : Real.exp z.re * Real.exp (-(r₀ ^ 2 * Real.cos (2 * d) * Real.exp (2 * z.re))) ≤
        Real.exp z.re := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left h2 (Real.exp_pos z.re).le
    have hC : 1 ≤ newtonStripDecayConst d r₀ α_pos := one_le_newtonStripDecayConst d r₀ α_pos
    calc
      ‖newtonStripIntegrand r z‖ ≤ Real.exp z.re := h1.trans h3
      _ = 1 * Real.exp (1 * z.re) := by simp
      _ ≤ newtonStripDecayConst d r₀ α_pos * Real.exp (1 * z.re) :=
        mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le
  · intro z hz _
    have hp : 0 < (1 + α_pos) / 2 := by linarith
    have hbound := exp_mul_exp_neg_mul_exp_le hβ_pos hp z.re
    have hC_ge : ((1 + α_pos) / 2 / (r₀ ^ 2 * Real.cos (2 * d))) ^ ((1 + α_pos) / 2) *
        Real.exp (-((1 + α_pos) / 2)) ≤ newtonStripDecayConst d r₀ α_pos := by
      have hdiv : (1 + α_pos) / 2 / (r₀ ^ 2 * Real.cos (2 * d)) =
          (1 + α_pos) / (2 * r₀ ^ 2 * Real.cos (2 * d)) := by ring
      rw [hdiv, newtonStripDecayConst_def]
      exact le_max_right _ _
    have hexp_split : Real.exp (2 * ((1 + α_pos) / 2) * z.re) =
        Real.exp z.re * Real.exp (α_pos * z.re) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hprod : Real.exp z.re * Real.exp (-(r₀ ^ 2 * Real.cos (2 * d) * Real.exp (2 * z.re))) ≤
        newtonStripDecayConst d r₀ α_pos * Real.exp (-α_pos * z.re) := by
      have hstep1 : Real.exp z.re * Real.exp (α_pos * z.re) *
          Real.exp (-(r₀ ^ 2 * Real.cos (2 * d) * Real.exp (2 * z.re))) ≤
            newtonStripDecayConst d r₀ α_pos := by
        rw [← hexp_split]
        exact hbound.trans hC_ge
      have hstep2 := mul_le_mul_of_nonneg_right hstep1 (Real.exp_pos (-α_pos * z.re)).le
      have hcancel : Real.exp (α_pos * z.re) * Real.exp (-α_pos * z.re) = 1 := by
        rw [← Real.exp_add]
        have hzero : α_pos * z.re + -α_pos * z.re = 0 := by ring
        rw [hzero, Real.exp_zero]
      calc
        Real.exp z.re * Real.exp (-(r₀ ^ 2 * Real.cos (2 * d) * Real.exp (2 * z.re)))
          = Real.exp z.re * (Real.exp (α_pos * z.re) * Real.exp (-α_pos * z.re)) *
              Real.exp (-(r₀ ^ 2 * Real.cos (2 * d) * Real.exp (2 * z.re))) := by
            rw [hcancel, mul_one]
        _ = (Real.exp z.re * Real.exp (α_pos * z.re) *
              Real.exp (-(r₀ ^ 2 * Real.cos (2 * d) * Real.exp (2 * z.re)))) *
              Real.exp (-α_pos * z.re) := by ring
        _ ≤ newtonStripDecayConst d r₀ α_pos * Real.exp (-α_pos * z.re) := hstep2
    exact (hnorm_le z hz).trans hprod

/-- Truncated $(M, N)$-term sinc–Gaussian quadrature approximation to `1 / r`:
$$
  S_{k, M, N}(r) \coloneqq \frac{2}{\sqrt{\pi}} k \sum_{l = -M}^{N}
    e^{l k} \exp\!\left(-e^{2 l k} r^2\right).
$$ -/
def sincNewtonApprox (r k : ℝ) (M N : ℕ) : ℝ :=
  (2 / Real.sqrt Real.pi) *
    Quadrature.sincQuadTrunc (fun s ↦ Real.exp s * Real.exp (-(Real.exp (2 * s) * r ^ 2))) k M N

/-- Definitional expansion of `sincNewtonApprox`. -/
theorem sincNewtonApprox_def (r k : ℝ) (M N : ℕ) :
    sincNewtonApprox r k M N =
      (2 / Real.sqrt Real.pi) *
        Quadrature.sincQuadTrunc
          (fun s ↦ Real.exp s * Real.exp (-(Real.exp (2 * s) * r ^ 2))) k M N := rfl

/-- Zero step size makes `sincNewtonApprox` vanish identically. -/
@[simp, grind =]
theorem sincNewtonApprox_zero_step (r : ℝ) (M N : ℕ) :
    sincNewtonApprox r 0 M N = 0 := by
  simp [sincNewtonApprox_def]

/-- For every nonnegative step size `k ≥ 0`, `sincNewtonApprox r k M N` is nonnegative. -/
theorem sincNewtonApprox_nonneg {r k : ℝ} (hk : 0 ≤ k) (M N : ℕ) :
    0 ≤ sincNewtonApprox r k M N := by
  rw [sincNewtonApprox_def, Quadrature.sincQuadTrunc_def]
  exact mul_nonneg (by positivity)
    (mul_nonneg hk (Finset.sum_nonneg fun _ _ ↦ by positivity))

/-- **Boundary-$L^1$ exponential convergence of `sincNewtonApprox`**: for any strip half-width
`0 < d < π / 4`, radius `0 < r₀ ≤ r`, right decay rate `0 < α_pos`, step size `0 < k`, and
truncation indices `M, N : ℕ`, the error `|1 / r - sincNewtonApprox r k M N|` satisfies the
Lund–Bowers bound with `Quadrature.stripBoundaryL1 (newtonStripIntegrand r) d`. -/
theorem abs_one_div_sub_sincNewtonApprox_le_stripBoundaryL1 {r r₀ d α_pos k : ℝ}
    (hd0 : 0 < d) (hd : d < Real.pi / 4) (hr₀ : 0 < r₀) (hr : r₀ ≤ r)
    (hα : 0 < α_pos) (hk : 0 < k) (M N : ℕ) :
    |1 / r - sincNewtonApprox r k M N| ≤
      (2 / Real.sqrt Real.pi) *
        ((Real.exp (-Real.pi * d / k) / (2 * Real.sinh (Real.pi * d / k))) *
          Quadrature.stripBoundaryL1 (newtonStripIntegrand r) d +
          (newtonStripDecayConst d r₀ α_pos / α_pos) * Real.exp (-α_pos * N * k) +
          newtonStripDecayConst d r₀ α_pos * Real.exp (-(M : ℝ) * k)) := by
  have hr_pos : 0 < r := hr₀.trans_le hr
  have hg := hasBiExpStripDecay_newtonStripIntegrand hd0.le hd hr₀ hr hα
  have hC : 0 ≤ newtonStripDecayConst d r₀ α_pos := (newtonStripDecayConst_pos d r₀ α_pos).le
  have hbound := Quadrature.abs_integral_re_sub_sincQuadTrunc_le hg hd0 one_pos hα hC hk M N
  have hre : (fun s : ℝ ↦ (newtonStripIntegrand r (s : ℂ)).re) =
      fun s ↦ Real.exp s * Real.exp (-(Real.exp (2 * s) * r ^ 2)) := by
    ext s
    exact re_newtonStripIntegrand_ofReal r s
  rw [hre] at hbound
  rw [one_div_eq_integral_exp_subst hr_pos, sincNewtonApprox_def, ← mul_sub, abs_mul,
    abs_of_pos (div_pos two_pos (Real.sqrt_pos.mpr Real.pi_pos))]
  have hstep := mul_le_mul_of_nonneg_left hbound
    (div_nonneg two_pos.le (Real.sqrt_nonneg Real.pi))
  simpa only [div_one, neg_mul, one_mul] using hstep

/-- **Uniform exponential convergence of `sincNewtonApprox` on `[r₀, ∞)`**: for any strip half-width
`0 < d < π / 4`, radius `0 < r₀ ≤ r`, right decay rate `0 < α_pos`, step size `0 < k`, and
truncation indices `M, N : ℕ`, the approximation error `|1 / r - sincNewtonApprox r k M N|` is
bounded uniformly in `r ≥ r₀` by an explicit sum of exponential aliasing and truncation terms. -/
theorem abs_one_div_sub_sincNewtonApprox_le {r r₀ d α_pos k : ℝ}
    (hd0 : 0 < d) (hd : d < Real.pi / 4) (hr₀ : 0 < r₀) (hr : r₀ ≤ r)
    (hα : 0 < α_pos) (hk : 0 < k) (M N : ℕ) :
    |1 / r - sincNewtonApprox r k M N| ≤
      (2 / Real.sqrt Real.pi) *
        ((Real.exp (-Real.pi * d / k) / (2 * Real.sinh (Real.pi * d / k))) *
          (2 * newtonStripDecayConst d r₀ α_pos * (1 + α_pos⁻¹)) +
          (newtonStripDecayConst d r₀ α_pos / α_pos) * Real.exp (-α_pos * N * k) +
          newtonStripDecayConst d r₀ α_pos * Real.exp (-(M : ℝ) * k)) := by
  have hg := hasBiExpStripDecay_newtonStripIntegrand hd0.le hd hr₀ hr hα
  have hL1 := hg.stripBoundaryL1_le hd0.le one_pos hα
  simp only [inv_one] at hL1
  have hbase := abs_one_div_sub_sincNewtonApprox_le_stripBoundaryL1 hd0 hd hr₀ hr hα hk M N
  have hsinh : 0 < Real.sinh (Real.pi * d / k) := by
    rw [Real.sinh_eq]
    have hpos : 0 < Real.pi * d / k := div_pos (mul_pos Real.pi_pos hd0) hk
    linarith [Real.exp_lt_exp.mpr (show -(Real.pi * d / k) < Real.pi * d / k by linarith)]
  have hpref : 0 ≤ Real.exp (-Real.pi * d / k) / (2 * Real.sinh (Real.pi * d / k)) :=
    div_nonneg (Real.exp_pos _).le (mul_pos two_pos hsinh).le
  have hscale : 0 ≤ 2 / Real.sqrt Real.pi := div_nonneg two_pos.le (Real.sqrt_nonneg Real.pi)
  refine hbase.trans ?_
  gcongr

end StripDecayAndSinc

/-! ### 3. Canonical Tensor Rank-`R` Separability on Product Grids and Range Splitting -/

section CanonicalTensorSeparability

/-- One-dimensional Gaussian mode factor $i \mapsto \exp(-t^2 (x_i - c)^2)$ on a coordinate grid
`grid : Fin n → ℝ` centered at `c : ℝ` with Gaussian frequency parameter `t : ℝ`. -/
def gaussianModeFactor {n : ℕ} (t c : ℝ) (grid : Fin n → ℝ) (i : Fin n) : ℝ :=
  Real.exp (-(t ^ 2 * (grid i - c) ^ 2))

/-- Definitional expansion of `gaussianModeFactor`. -/
theorem gaussianModeFactor_def {n : ℕ} (t c : ℝ) (grid : Fin n → ℝ) :
    gaussianModeFactor t c grid = fun i ↦ Real.exp (-(t ^ 2 * (grid i - c) ^ 2)) := rfl

/-- Coordinate evaluation of `gaussianModeFactor`. -/
@[simp, grind =]
theorem gaussianModeFactor_apply {n : ℕ} (t c : ℝ) (grid : Fin n → ℝ) (i : Fin n) :
    gaussianModeFactor t c grid i = Real.exp (-(t ^ 2 * (grid i - c) ^ 2)) := rfl

/-- Every entry of `gaussianModeFactor` is strictly positive. -/
theorem gaussianModeFactor_pos {n : ℕ} (t c : ℝ) (grid : Fin n → ℝ) (i : Fin n) :
    0 < gaussianModeFactor t c grid i :=
  Real.exp_pos _

/-- Every entry of `gaussianModeFactor` is at most `1`. -/
theorem gaussianModeFactor_le_one {n : ℕ} (t c : ℝ) (grid : Fin n → ℝ) (i : Fin n) :
    gaussianModeFactor t c grid i ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))

/-- **Rank-one separability of multidimensional Gaussians on product grids**: the radial Gaussian
$\exp(-t^2 \sum_{q=1}^d (x_{q, i_q} - c_q)^2)$ equals the rank-one outer product of the
one-dimensional `gaussianModeFactor` vectors across all `d` coordinate modes. -/
theorem exp_neg_mul_sq_dist_eq_outerProd {d : ℕ} {n : Fin d → ℕ}
    (grid : (q : Fin d) → Fin (n q) → ℝ) (c : Fin d → ℝ) (t : ℝ) :
    (fun i : (q : Fin d) → Fin (n q) ↦
        Real.exp (-(t ^ 2 * ∑ q : Fin d, (grid q (i q) - c q) ^ 2))) =
      Matrix.outerProd (fun q ↦ gaussianModeFactor t (c q) (grid q)) := by
  ext i
  simp only [Matrix.outerProd_apply, gaussianModeFactor_apply, ← Real.exp_sum,
    Finset.mul_sum, ← Finset.sum_neg_distrib]

/-- Whenever every mode dimension is positive (`∀ q, 0 < n q`), the Gaussian outer product has
canonical polyadic rank exactly `1`. -/
theorem cpRank_gaussianOuterProd_eq_one {d : ℕ} {n : Fin d → ℕ} (hn : ∀ q : Fin d, 0 < n q)
    (grid : (q : Fin d) → Fin (n q) → ℝ) (c : Fin d → ℝ) (t : ℝ) :
    Matrix.cpRank (Matrix.outerProd (fun q ↦ gaussianModeFactor t (c q) (grid q))) = 1 := by
  refine Matrix.cpRank_outerProd_eq_one ?_
  intro hzero
  let i₀ : (q : Fin d) → Fin (n q) := fun q ↦ ⟨0, hn q⟩
  have hval := congrFun hzero i₀
  have hpos : 0 < Matrix.outerProd (fun q ↦ gaussianModeFactor t (c q) (grid q)) i₀ := by
    rw [Matrix.outerProd_apply]
    exact Finset.prod_pos fun q _ ↦ gaussianModeFactor_pos t (c q) (grid q) (i₀ q)
  simp only [Pi.zero_apply] at hval
  linarith

/-- Canonical polyadic sinc–Gaussian Newton tensor on a `d`-dimensional product grid `grid`
centered at `c`, with quadrature step `k` and active integer frequency index set `K : Finset ℤ`:
$$
  \mathcal{T}_{k, K}(i) = \sum_{l \in K} \left(\frac{2 k}{\sqrt{\pi}} e^{l k}\right)
    \bigotimes_{q = 1}^{d} \mathrm{gaussianModeFactor}(e^{l k}, c_q, \mathrm{grid}_q).
$$ -/
def newtonSincTensor (d : ℕ) (n : Fin d → ℕ) (grid : (q : Fin d) → Fin (n q) → ℝ)
    (c : Fin d → ℝ) (k : ℝ) (K : Finset ℤ) : ((q : Fin d) → Fin (n q)) → ℝ :=
  ∑ l ∈ K, ((2 / Real.sqrt Real.pi) * k * Real.exp ((l : ℝ) * k)) •
    Matrix.outerProd (fun q ↦ gaussianModeFactor (Real.exp ((l : ℝ) * k)) (c q) (grid q))

/-- Definitional expansion of `newtonSincTensor`. -/
theorem newtonSincTensor_def (d : ℕ) (n : Fin d → ℕ) (grid : (q : Fin d) → Fin (n q) → ℝ)
    (c : Fin d → ℝ) (k : ℝ) (K : Finset ℤ) :
    newtonSincTensor d n grid c k K =
      ∑ l ∈ K, ((2 / Real.sqrt Real.pi) * k * Real.exp ((l : ℝ) * k)) •
        Matrix.outerProd (fun q ↦ gaussianModeFactor (Real.exp ((l : ℝ) * k)) (c q) (grid q)) :=
  rfl

/-- Entrywise evaluation of `newtonSincTensor` in collapsed radial exponential form. -/
@[simp, grind =]
theorem newtonSincTensor_apply (d : ℕ) (n : Fin d → ℕ) (grid : (q : Fin d) → Fin (n q) → ℝ)
    (c : Fin d → ℝ) (k : ℝ) (K : Finset ℤ) (i : (q : Fin d) → Fin (n q)) :
    newtonSincTensor d n grid c k K i =
      (2 / Real.sqrt Real.pi) * k *
        ∑ l ∈ K, Real.exp ((l : ℝ) * k) *
          Real.exp (-(Real.exp (2 * ((l : ℝ) * k)) *
            ∑ q : Fin d, (grid q (i q) - c q) ^ 2)) := by
  rw [newtonSincTensor_def, Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Pi.smul_apply, smul_eq_mul,
    ← congrFun (exp_neg_mul_sq_dist_eq_outerProd grid c (Real.exp ((l : ℝ) * k))) i,
    ← Real.exp_nat_mul]
  norm_num [mul_assoc]

/-- The empty frequency index set produces the zero tensor. -/
@[simp, grind =]
theorem newtonSincTensor_empty (d : ℕ) (n : Fin d → ℕ) (grid : (q : Fin d) → Fin (n q) → ℝ)
    (c : Fin d → ℝ) (k : ℝ) :
    newtonSincTensor d n grid c k ∅ = 0 := by
  simp [newtonSincTensor_def]

/-- Zero quadrature step produces the zero tensor. -/
@[simp, grind =]
theorem newtonSincTensor_zero_step (d : ℕ) (n : Fin d → ℕ) (grid : (q : Fin d) → Fin (n q) → ℝ)
    (c : Fin d → ℝ) (K : Finset ℤ) :
    newtonSincTensor d n grid c 0 K = 0 := by
  ext i
  simp

/-- **Grid-entry agreement with `sincNewtonApprox`**: on the truncation window
`Finset.Icc (-(M : ℤ)) (N : ℤ)`, the entry of `newtonSincTensor` at any grid multi-index `i` equals
`sincNewtonApprox r k M N` for any radius `r` satisfying
`r ^ 2 = ∑ q : Fin d, (grid q (i q) - c q) ^ 2`. -/
theorem newtonSincTensor_eq_sincNewtonApprox {d : ℕ} {n : Fin d → ℕ}
    (grid : (q : Fin d) → Fin (n q) → ℝ) (c : Fin d → ℝ) (k : ℝ) (M N : ℕ)
    (i : (q : Fin d) → Fin (n q)) {r : ℝ}
    (hr : r ^ 2 = ∑ q : Fin d, (grid q (i q) - c q) ^ 2) :
    newtonSincTensor d n grid c k (Finset.Icc (-(M : ℤ)) (N : ℤ)) i =
      sincNewtonApprox r k M N := by
  rw [newtonSincTensor_apply, sincNewtonApprox_def, Quadrature.sincQuadTrunc_def, ← hr, mul_assoc]

/-- **Explicit canonical polyadic decomposition**: `newtonSincTensor` admits a CP decomposition of
length `K.card`. -/
theorem isCPDecomp_newtonSincTensor (d : ℕ) (n : Fin d → ℕ)
    (grid : (q : Fin d) → Fin (n q) → ℝ) (c : Fin d → ℝ) (k : ℝ) (K : Finset ℤ) :
    Matrix.IsCPDecomp (newtonSincTensor d n grid c k K) K.card := by
  let e : Fin K.card ≃ K := (Finset.equivFin K).symm
  refine ⟨fun j ↦ (2 / Real.sqrt Real.pi) * k * Real.exp (((e j : ℤ) : ℝ) * k),
    fun j q ↦ gaussianModeFactor (Real.exp (((e j : ℤ) : ℝ) * k)) (c q) (grid q), ?_⟩
  rw [newtonSincTensor_def, ← Finset.sum_coe_sort K]
  exact (Fintype.sum_equiv e
    (fun j : Fin K.card ↦
      ((2 / Real.sqrt Real.pi) * k * Real.exp (((e j : ℤ) : ℝ) * k)) •
        Matrix.outerProd
          (fun q ↦ gaussianModeFactor (Real.exp (((e j : ℤ) : ℝ) * k)) (c q) (grid q)))
    (fun l : K ↦
      ((2 / Real.sqrt Real.pi) * k * Real.exp (((l : ℤ) : ℝ) * k)) •
        Matrix.outerProd
          (fun q ↦ gaussianModeFactor (Real.exp (((l : ℤ) : ℝ) * k)) (c q) (grid q)))
    (fun _ ↦ rfl)).symm

/-- **CP-rank upper bound**: the canonical polyadic rank of `newtonSincTensor` over any finite
frequency set `K` is at most `K.card`. -/
theorem cpRank_newtonSincTensor_le (d : ℕ) (n : Fin d → ℕ)
    (grid : (q : Fin d) → Fin (n q) → ℝ) (c : Fin d → ℝ) (k : ℝ) (K : Finset ℤ) :
    Matrix.cpRank (newtonSincTensor d n grid c k K) ≤ K.card :=
  Matrix.cpRank_le_of_isCPDecomp (isCPDecomp_newtonSincTensor d n grid c k K)

/-- **Window CP-rank bound**: on the truncation window `Finset.Icc (-(M : ℤ)) (N : ℤ)`, the CP rank
of `newtonSincTensor` is at most `M + N + 1`. -/
theorem cpRank_newtonSincTensor_Icc_le (d : ℕ) (n : Fin d → ℕ)
    (grid : (q : Fin d) → Fin (n q) → ℝ) (c : Fin d → ℝ) (k : ℝ) (M N : ℕ) :
    Matrix.cpRank (newtonSincTensor d n grid c k (Finset.Icc (-(M : ℤ)) (N : ℤ))) ≤
      M + N + 1 := by
  refine (cpRank_newtonSincTensor_le d n grid c k _).trans_eq ?_
  rw [Int.card_Icc]
  omega

/-- **Additive range splitting**: partitioning the active frequency set into disjoint short-range
and long-range subsets `K_s` and `K_l` splits `newtonSincTensor` additively into two CP tensors. -/
theorem newtonSincTensor_split (d : ℕ) (n : Fin d → ℕ)
    (grid : (q : Fin d) → Fin (n q) → ℝ) (c : Fin d → ℝ) (k : ℝ)
    {K_s K_l : Finset ℤ} (hdisj : Disjoint K_s K_l) :
    newtonSincTensor d n grid c k (K_s ∪ K_l) =
      newtonSincTensor d n grid c k K_s + newtonSincTensor d n grid c k K_l := by
  rw [newtonSincTensor_def, newtonSincTensor_def, newtonSincTensor_def, Finset.sum_union hdisj]

/-- **End-to-end entrywise tensor approximation error**: for every product-grid point `i` at
Euclidean distance `r ≥ r₀ > 0` from the center `c`, the truncation-window tensor
`newtonSincTensor d n grid c k (Finset.Icc (-(M : ℤ)) (N : ℤ))` approximates `1 / r` with the
uniform exponential Lund–Bowers bound. -/
theorem abs_inv_dist_sub_newtonSincTensor_le {d : ℕ} {n : Fin d → ℕ}
    (grid : (q : Fin d) → Fin (n q) → ℝ) (c : Fin d → ℝ)
    {r r₀ d_strip α_pos k : ℝ} (hd0 : 0 < d_strip) (hd : d_strip < Real.pi / 4)
    (hr₀ : 0 < r₀) (hr : r₀ ≤ r) (hα : 0 < α_pos) (hk : 0 < k) (M N : ℕ)
    (i : (q : Fin d) → Fin (n q)) (hdist : r ^ 2 = ∑ q : Fin d, (grid q (i q) - c q) ^ 2) :
    |1 / r - newtonSincTensor d n grid c k (Finset.Icc (-(M : ℤ)) (N : ℤ)) i| ≤
      (2 / Real.sqrt Real.pi) *
        ((Real.exp (-Real.pi * d_strip / k) / (2 * Real.sinh (Real.pi * d_strip / k))) *
          (2 * newtonStripDecayConst d_strip r₀ α_pos * (1 + α_pos⁻¹)) +
          (newtonStripDecayConst d_strip r₀ α_pos / α_pos) * Real.exp (-α_pos * N * k) +
          newtonStripDecayConst d_strip r₀ α_pos * Real.exp (-(M : ℝ) * k)) := by
  rw [newtonSincTensor_eq_sincNewtonApprox grid c k M N i hdist]
  exact abs_one_div_sub_sincNewtonApprox_le hd0 hd hr₀ hr hα hk M N

end CanonicalTensorSeparability

/-! ### 4. Concrete `[Nontrivial]` Witnesses and Pole-Failure Sharpness -/

section Witnesses

/-- **Concrete `[Nontrivial]` rank-one witness**: on the 3D `2 × 2 × 2` grid `Fin 3 → Fin 2` with
coordinates `0, 1`, center `0`, and frequency `t = 1`, the Gaussian outer product has exact
canonical polyadic rank `1`. -/
theorem cpRank_gaussianModeFactor_witness :
    Matrix.cpRank (Matrix.outerProd
      (fun _ : Fin 3 ↦ gaussianModeFactor 1 0 (fun i : Fin 2 ↦ (i : ℝ)))) = 1 :=
  cpRank_gaussianOuterProd_eq_one (d := 3) (n := fun _ ↦ 2) (fun _ ↦ by norm_num)
    (fun _ i ↦ (i : ℝ)) 0 1

/-- **Positive integral identity witness at `r = 1`**: the Gaussian–Laplace half-line representation
reproduces `1 / 1 = 1`. -/
theorem one_div_one_eq_integral_gaussian_witness :
    (2 / Real.sqrt Real.pi) * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(t ^ 2 * (1 : ℝ) ^ 2)) = 1 := by
  simpa only [div_one] using (one_div_eq_integral_gaussian one_pos).symm

/-- **Positive strip-decay witness at `r = 1`**: `newtonStripIntegrand 1` satisfies
`Quadrature.HasBiExpStripDecay` on $\overline{\mathcal{D}_{\pi / 8}}$ with $\alpha_- = \alpha_+ = 1$
and explicit constant `newtonStripDecayConst (Real.pi / 8) 1 1`. -/
theorem hasBiExpStripDecay_newtonStripIntegrand_one_witness :
    Quadrature.HasBiExpStripDecay (newtonStripIntegrand 1) (Real.pi / 8) 1 1
      (newtonStripDecayConst (Real.pi / 8) 1 1) :=
  hasBiExpStripDecay_newtonStripIntegrand (by positivity) (by linarith [Real.pi_pos])
    one_pos le_rfl one_pos

/-- **Negative pole-failure witness at `r = 0` (non-integrability)**: at the pole `r = 0`, the
Gaussian integrand `t ↦ exp (-(t ^ 2 * 0 ^ 2))` reduces to the constant `1`, which fails to be
integrable on `(0, ∞)`. -/
theorem not_integrableOn_gaussian_zero_witness :
    ¬ IntegrableOn (fun t : ℝ ↦ Real.exp (-(t ^ 2 * (0 : ℝ) ^ 2))) (Set.Ioi 0) := by
  have hconst : (fun t : ℝ ↦ Real.exp (-(t ^ 2 * (0 : ℝ) ^ 2))) = fun _ ↦ (1 : ℝ) := by
    ext t
    simp
  rw [hconst, integrableOn_const_iff]
  push Not
  exact ⟨by simp, by simp [Real.volume_Ioi]⟩

/-- **Negative pole-failure witness at `r = 0` (strip-decay failure)**: at the pole `r = 0`,
`newtonStripIntegrand 0` reduces to `Complex.exp`, which grows as `exp x` along the positive real
axis and therefore fails `Quadrature.HasBiExpStripDecay` for every strip width `d ≥ 0`, left rate
`α_neg`, positive right rate `α_pos > 0`, and constant `C`. -/
theorem not_hasBiExpStripDecay_newtonStripIntegrand_zero {d α_neg α_pos C : ℝ}
    (hd : 0 ≤ d) (hα : 0 < α_pos) :
    ¬ Quadrature.HasBiExpStripDecay (newtonStripIntegrand 0) d α_neg α_pos C := by
  intro hdecay
  have hbound : ∀ x : ℝ, 0 ≤ x → Real.exp x ≤ C * Real.exp (-α_pos * x) := by
    intro x hx
    have hmem : (x : ℂ) ∈ Quadrature.closedStrip d := by
      rw [Quadrature.mem_closedStrip_iff]
      simpa using hd
    have hpt := hdecay.2.2.2 (x : ℂ) hmem (by simpa using hx)
    rw [norm_newtonStripIntegrand] at hpt
    simpa using hpt
  have hC_pos : 0 < max C 1 := lt_of_lt_of_le one_pos (le_max_right C 1)
  let x : ℝ := max 0 (Real.log (max C 1) + 1)
  have hx0 : 0 ≤ x := le_max_left _ _
  have hle := hbound x hx0
  have hexp_le_one : Real.exp (-α_pos * x) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα.le) hx0)
  have hC_le : C * Real.exp (-α_pos * x) ≤ max C 1 := by
    calc
      C * Real.exp (-α_pos * x) ≤ max C 1 * Real.exp (-α_pos * x) :=
        mul_le_mul_of_nonneg_right (le_max_left C 1) (Real.exp_pos _).le
      _ ≤ max C 1 * 1 := mul_le_mul_of_nonneg_left hexp_le_one hC_pos.le
      _ = max C 1 := mul_one _
  have hlt : max C 1 < Real.exp x := by
    calc
      max C 1 = Real.exp (Real.log (max C 1)) := (Real.exp_log hC_pos).symm
      _ < Real.exp (Real.log (max C 1) + 1) := Real.exp_lt_exp.mpr (by linarith)
      _ ≤ Real.exp x := Real.exp_le_exp.mpr (le_max_right _ _)
  linarith

end Witnesses

end NumericalAnalysis
