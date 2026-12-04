module

public import PaperLib.Probability.Distributions.StdNormal.Basic
public import PaperLib.Probability.Malliavin.DerivativeSkorokhod.HermiteSobolev
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.RingTheory.Polynomial.Hermite.Gaussian
import TauCeti.Analysis.SpecialFunctions.Hermite.Orthogonality
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.RingTheory.Polynomial.Hermite.Derivative

/-!
# Gaussian Hermite Orthonormal Functions and Sobolev Spaces $H^1(\gamma_d)$

Orthonormal probabilists' Hermite functions $h_k(t) = \mathrm{He}_k(t) / \sqrt{k!}$,
one-dimensional Gaussian Hermite coefficients and the Sobolev space $H^1(\gamma_1)$, and the
multivariate Gaussian Sobolev space $H^1(\gamma_d)$ on `EuclideanSpace ℝ (Fin d)` bridging
`ProbabilityTheory.stdGaussian` with `ProbabilityTheory.InMalliavinSobolev`.

All results are proved under standard Lean axioms.

## Main declarations

- **Orthonormal probabilists' Hermite functions**: `ProbabilityTheory.probHermiteNorm`,
  `ProbabilityTheory.probHermiteNorm_def`, `ProbabilityTheory.probHermiteNorm_apply`,
  `ProbabilityTheory.probHermiteNorm_zero`, `ProbabilityTheory.probHermiteNorm_one`,
  `ProbabilityTheory.probHermiteNorm_two`, `ProbabilityTheory.probHermiteNorm_three`,
  `ProbabilityTheory.continuous_probHermiteNorm`, `ProbabilityTheory.measurable_probHermiteNorm`,
  `ProbabilityTheory.probHermiteNorm_eq_deriv_stdNormalPDF`,
  `ProbabilityTheory.hasDerivAt_probHermiteNorm_succ`,
  `ProbabilityTheory.deriv_probHermiteNorm_succ`,
  `ProbabilityTheory.integral_probHermiteNorm_mul_gaussianReal`,
  `ProbabilityTheory.memLp_probHermiteNorm`,
  `ProbabilityTheory.coeFn_gaussianHermiteHilbertBasis_eq_probHermiteNorm`.
- **One-dimensional Gaussian Hermite coefficients and $H^1(\gamma_1)$**:
  `ProbabilityTheory.probHermiteCoeff`, `ProbabilityTheory.probHermiteCoeff_def`,
  `ProbabilityTheory.probHermiteCoeff_apply`, `ProbabilityTheory.probHermiteCoeff_eq_repr`,
  `ProbabilityTheory.summable_sq_probHermiteCoeff`, `ProbabilityTheory.tsum_sq_probHermiteCoeff`,
  `ProbabilityTheory.probHermiteCoeff_probHermiteNorm`, `ProbabilityTheory.InGaussianH1One`,
  `ProbabilityTheory.inGaussianH1One_iff`, `ProbabilityTheory.gaussianH1NormSqOne`,
  `ProbabilityTheory.gaussianH1NormSqOne_def`, `ProbabilityTheory.gaussianH1NormSqOne_nonneg`,
  `ProbabilityTheory.inGaussianH1One_iff_summable_mul_sq`,
  `ProbabilityTheory.gaussianH1NormSqOne_eq_l2_add_tsum`,
  `ProbabilityTheory.l2_le_gaussianH1NormSqOne`,
  `ProbabilityTheory.inGaussianH1One_probHermiteNorm`,
  `ProbabilityTheory.gaussianH1NormSqOne_probHermiteNorm`.
- **Multivariate Gaussian Sobolev space $H^1(\gamma_d)$**:
  `ProbabilityTheory.measurePreserving_toLp_stdGaussian`,
  `ProbabilityTheory.measurePreserving_ofLp_stdGaussian`,
  `ProbabilityTheory.InGaussianH1`, `ProbabilityTheory.inGaussianH1_iff`,
  `ProbabilityTheory.gaussianH1NormSq`,
  `ProbabilityTheory.gaussianH1NormSq_eq_of_inGaussianH1`,
  `ProbabilityTheory.gaussianH1NormSq_of_not_inGaussianH1`,
  `ProbabilityTheory.inGaussianH1_memLp`, `ProbabilityTheory.gaussianH1NormSq_nonneg`,
  `ProbabilityTheory.gaussianH1NormSq_eq_tsum_one_add_deg`,
  `ProbabilityTheory.integral_sq_le_gaussianH1NormSq`,
  `ProbabilityTheory.inGaussianH1_zero`, `ProbabilityTheory.gaussianH1NormSq_zero`,
  `ProbabilityTheory.inGaussianH1_add`, `ProbabilityTheory.inGaussianH1_smul`,
  `ProbabilityTheory.inGaussianH1_comp_coord_of_inGaussianH1One`,
  `ProbabilityTheory.gaussianH1NormSq_comp_coord_of_inGaussianH1One`,
  `ProbabilityTheory.inGaussianH1_one_iff`, `ProbabilityTheory.gaussianH1NormSq_one_eq`.
-/

public section

noncomputable section

open MeasureTheory Filter Polynomial
open scoped NNReal

namespace ProbabilityTheory

/-! ### 1. Orthonormal Probabilists' Hermite Functions -/

section ProbHermiteNorm

/-- The `k`-th orthonormal probabilists' Hermite function
$h_k(t) = \mathrm{He}_k(t) / \sqrt{k!}$. -/
def probHermiteNorm (k : ℕ) (t : ℝ) : ℝ :=
  Polynomial.aeval t (Polynomial.hermite k) / Real.sqrt (k.factorial : ℝ)

/-- Unapplied defining identity for `probHermiteNorm`. -/
theorem probHermiteNorm_def (k : ℕ) :
    probHermiteNorm k =
      fun t ↦ Polynomial.aeval t (Polynomial.hermite k) / Real.sqrt (k.factorial : ℝ) := by
  rfl

/-- Pointwise defining identity for `probHermiteNorm`. -/
@[grind =]
theorem probHermiteNorm_apply (k : ℕ) (t : ℝ) :
    probHermiteNorm k t =
      Polynomial.aeval t (Polynomial.hermite k) / Real.sqrt (k.factorial : ℝ) := by
  rfl

/-- Zeroth orthonormal probabilists' Hermite function: $h_0(t) = 1$. -/
@[simp]
theorem probHermiteNorm_zero (t : ℝ) : probHermiteNorm 0 t = 1 := by
  simp [probHermiteNorm_apply]

/-- First orthonormal probabilists' Hermite function: $h_1(t) = t$. -/
@[simp]
theorem probHermiteNorm_one (t : ℝ) : probHermiteNorm 1 t = t := by
  simp [probHermiteNorm_apply]

/-- Second orthonormal probabilists' Hermite function:
$h_2(t) = (t^2 - 1) / \sqrt{2}$. -/
theorem probHermiteNorm_two (t : ℝ) :
    probHermiteNorm 2 t = (t ^ 2 - 1) / Real.sqrt 2 := by
  rw [probHermiteNorm_apply, show (2 : ℕ) = 1 + 1 from rfl, Polynomial.hermite_succ]
  simp [Nat.factorial_two, sq]

/-- Third orthonormal probabilists' Hermite function:
$h_3(t) = (t^3 - 3t) / \sqrt{6}$. -/
theorem probHermiteNorm_three (t : ℝ) :
    probHermiteNorm 3 t = (t ^ 3 - 3 * t) / Real.sqrt 6 := by
  have h2 : Polynomial.hermite 2 = Polynomial.X ^ 2 - 1 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, Polynomial.hermite_succ, Polynomial.hermite_one,
      Polynomial.derivative_X, sq]
  rw [probHermiteNorm_apply, show (3 : ℕ) = 2 + 1 from rfl, Polynomial.hermite_succ, h2]
  simp only [map_sub, map_mul, map_pow, map_one, map_ofNat, Polynomial.aeval_X,
    Polynomial.derivative_pow, Polynomial.derivative_X, Polynomial.derivative_one,
    Nat.cast_ofNat, mul_one, sub_zero, Nat.factorial]
  congr 1
  ring

/-- Every orthonormal probabilists' Hermite function is continuous. -/
theorem continuous_probHermiteNorm (k : ℕ) : Continuous (probHermiteNorm k) := by
  rw [probHermiteNorm_def]
  refine Continuous.div_const ?_ _
  have h : (fun t : ℝ ↦ Polynomial.aeval t (Polynomial.hermite k)) =
      fun t : ℝ ↦ ((Polynomial.hermite k).map (algebraMap ℤ ℝ)).eval t := by
    funext t; rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  rw [h]
  exact ((Polynomial.hermite k).map (algebraMap ℤ ℝ)).continuous

/-- Every orthonormal probabilists' Hermite function is measurable. -/
theorem measurable_probHermiteNorm (k : ℕ) : Measurable (probHermiteNorm k) :=
  (continuous_probHermiteNorm k).measurable

private lemma iterate_deriv_const_mul (c : ℝ) (f : ℝ → ℝ) (k : ℕ) :
    deriv^[k] (fun y ↦ c * f y) = fun y ↦ c * deriv^[k] f y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    funext y
    exact deriv_const_mul_field c

/-- Rodrigues formula for `probHermiteNorm` in terms of the standard normal density:
$h_k(t) = (-1)^k \phi^{(k)}(t) / (\sqrt{k!}\,\phi(t))$. -/
theorem probHermiteNorm_eq_deriv_stdNormalPDF (k : ℕ) (t : ℝ) :
    probHermiteNorm k t =
      (-1 : ℝ) ^ k * deriv^[k] stdNormalPDF t /
        (Real.sqrt (k.factorial : ℝ) * stdNormalPDF t) := by
  let c : ℝ := (Real.sqrt (2 * Real.pi))⁻¹
  have hc : c ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.mpr (by positivity))
  have hpdf : stdNormalPDF = fun y : ℝ ↦ c * Real.exp (-(y ^ 2 / 2)) := by
    funext y
    rw [stdNormalPDF_eq]
    congr 2
    ring
  have hderiv : deriv^[k] stdNormalPDF t =
      c * deriv^[k] (fun y : ℝ ↦ Real.exp (-(y ^ 2 / 2))) t := by
    rw [hpdf, iterate_deriv_const_mul]
  rw [probHermiteNorm_apply, Polynomial.hermite_eq_deriv_gaussian, hderiv, hpdf]
  have hexp : Real.exp (-(t ^ 2 / 2)) ≠ 0 := Real.exp_ne_zero _
  have hfact : Real.sqrt (k.factorial : ℝ) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.factorial_pos k))
  field_simp [hc, hexp, hfact]

/-- Derivative of the normalized Hermite function:
$h_{k+1}'(t) = \sqrt{k + 1}\,h_k(t)$. -/
theorem hasDerivAt_probHermiteNorm_succ (k : ℕ) (t : ℝ) :
    HasDerivAt (probHermiteNorm (k + 1)) (Real.sqrt (k + 1 : ℕ) * probHermiteNorm k t) t := by
  let p : Polynomial ℝ := (Polynomial.hermite (k + 1)).map (algebraMap ℤ ℝ)
  have hfun : probHermiteNorm (k + 1) =
      fun x : ℝ ↦ p.eval x / Real.sqrt ((k + 1).factorial : ℝ) := by
    funext x
    rw [probHermiteNorm_apply, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  have hp_deriv : p.derivative.eval t =
      ((k + 1 : ℕ) : ℝ) * Polynomial.aeval t (Polynomial.hermite k) := by
    dsimp only [p]
    rw [Polynomial.derivative_map, Polynomial.derivative_hermite_succ, nsmul_eq_mul,
      Polynomial.map_mul, Polynomial.map_natCast, Polynomial.eval_mul, Polynomial.eval_natCast,
      Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  have hhd : HasDerivAt (fun x : ℝ ↦ p.eval x / Real.sqrt ((k + 1).factorial : ℝ))
      (p.derivative.eval t / Real.sqrt ((k + 1).factorial : ℝ)) t :=
    (p.hasDerivAt t).div_const _
  rw [hfun]
  convert hhd using 1
  rw [hp_deriv, probHermiteNorm_apply, Nat.factorial_succ, Nat.cast_mul,
    Real.sqrt_mul (Nat.cast_nonneg (k + 1))]
  have hk1 : Real.sqrt ((k + 1 : ℕ) : ℝ) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.succ_pos k))
  have hk_sq : Real.sqrt ((k + 1 : ℕ) : ℝ) ^ 2 = ((k + 1 : ℕ) : ℝ) :=
    Real.sq_sqrt (Nat.cast_nonneg (k + 1))
  have hfact : Real.sqrt (k.factorial : ℝ) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.factorial_pos k))
  field_simp [hk1, hfact]
  rw [hk_sq]
  ring

/-- Pointwise derivative formula $h_{k+1}'(t) = \sqrt{k + 1}\,h_k(t)$. -/
theorem deriv_probHermiteNorm_succ (k : ℕ) (t : ℝ) :
    deriv (probHermiteNorm (k + 1)) t = Real.sqrt (k + 1 : ℕ) * probHermiteNorm k t :=
  (hasDerivAt_probHermiteNorm_succ k t).deriv

/-- Orthonormality of `probHermiteNorm` under the standard one-dimensional Gaussian measure
$\gamma_1 = \mathcal{N}(0, 1)$. -/
theorem integral_probHermiteNorm_mul_gaussianReal (m n : ℕ) :
    (∫ t : ℝ, probHermiteNorm m t * probHermiteNorm n t ∂(gaussianReal 0 1)) =
      if m = n then 1 else 0 := by
  have hfun : (fun t : ℝ ↦ probHermiteNorm m t * probHermiteNorm n t) =
      fun t : ℝ ↦ (Real.sqrt (m.factorial : ℝ) * Real.sqrt (n.factorial : ℝ))⁻¹ *
        (Polynomial.aeval t (Polynomial.hermite m) *
          Polynomial.aeval t (Polynomial.hermite n)) := by
    funext t
    rw [probHermiteNorm_apply, probHermiteNorm_apply]
    ring
  rw [hfun, integral_const_mul, TauCeti.integral_hermite_mul_hermite_gaussianReal]
  split_ifs with hmn
  · subst hmn
    have hm : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    rw [Real.mul_self_sqrt (Nat.cast_nonneg _), inv_mul_cancel₀ hm]
  · simp

/-- Almost-everywhere identification of `TauCeti.gaussianHermiteHilbertBasis ℝ k` with
`probHermiteNorm k`. -/
theorem coeFn_gaussianHermiteHilbertBasis_eq_probHermiteNorm (k : ℕ) :
    ⇑(TauCeti.gaussianHermiteHilbertBasis ℝ k) =ᵐ[gaussianReal 0 1] probHermiteNorm k := by
  filter_upwards [TauCeti.coeFn_gaussianHermiteHilbertBasis (𝕜 := ℝ) k] with t ht
  simpa [probHermiteNorm_apply] using ht

/-- Every orthonormal probabilists' Hermite function lies in $L^2(\gamma_1)$. -/
theorem memLp_probHermiteNorm (k : ℕ) :
    MeasureTheory.MemLp (probHermiteNorm k) 2 (gaussianReal 0 1) :=
  (Lp.memLp (TauCeti.gaussianHermiteHilbertBasis ℝ k)).ae_eq
    (coeFn_gaussianHermiteHilbertBasis_eq_probHermiteNorm k)

end ProbHermiteNorm

/-! ### 2. One-Dimensional Gaussian Hermite Coefficients and Sobolev Space $H^1(\gamma_1)$ -/

section GaussianH1One

/-- The `k`-th orthonormal probabilists' Hermite coefficient
$\hat{g}(k) = \int_{\mathbb{R}} g(t)\,h_k(t)\,d\gamma_1(t)$. -/
def probHermiteCoeff (g : ℝ → ℝ) (k : ℕ) : ℝ :=
  ∫ t : ℝ, g t * probHermiteNorm k t ∂(gaussianReal 0 1)

/-- Unapplied defining identity for `probHermiteCoeff`. -/
theorem probHermiteCoeff_def (g : ℝ → ℝ) :
    probHermiteCoeff g =
      fun k ↦ ∫ t : ℝ, g t * probHermiteNorm k t ∂(gaussianReal 0 1) := by
  rfl

/-- Pointwise defining identity for `probHermiteCoeff`. -/
@[grind =]
theorem probHermiteCoeff_apply (g : ℝ → ℝ) (k : ℕ) :
    probHermiteCoeff g k =
      ∫ t : ℝ, g t * probHermiteNorm k t ∂(gaussianReal 0 1) := by
  rfl

/-- Identification of `probHermiteCoeff g k` with the coordinate of `g` in
`TauCeti.gaussianHermiteHilbertBasis ℝ`. -/
theorem probHermiteCoeff_eq_repr {g : ℝ → ℝ}
    (hg : MeasureTheory.MemLp g 2 (gaussianReal 0 1)) (k : ℕ) :
    probHermiteCoeff g k = (TauCeti.gaussianHermiteHilbertBasis ℝ).repr (hg.toLp g) k := by
  rw [probHermiteCoeff_apply, TauCeti.gaussianHermiteHilbertBasis_repr_apply (𝕜 := ℝ)]
  refine integral_congr_ae ?_
  filter_upwards [hg.coeFn_toLp] with t ht
  rw [ht, probHermiteNorm_apply]
  simp [mul_comm]

/-- Summability of squared orthonormal Hermite coefficients for $g \in L^2(\gamma_1)$. -/
theorem summable_sq_probHermiteCoeff {g : ℝ → ℝ}
    (hg : MeasureTheory.MemLp g 2 (gaussianReal 0 1)) :
    Summable (fun k : ℕ ↦ (probHermiteCoeff g k) ^ 2) := by
  have h := TauCeti.summable_norm_sq_integral_hermite_mul_gaussianReal (𝕜 := ℝ) (hg.toLp g)
  refine h.congr fun k ↦ ?_
  rw [← TauCeti.gaussianHermiteHilbertBasis_repr_apply (𝕜 := ℝ),
    ← probHermiteCoeff_eq_repr hg k, Real.norm_eq_abs, sq_abs]

/-- Parseval's identity in $L^2(\gamma_1)$:
$\sum_{k=0}^\infty \hat{g}(k)^2 = \int_{\mathbb{R}} g(t)^2\,d\gamma_1(t)$. -/
theorem tsum_sq_probHermiteCoeff {g : ℝ → ℝ}
    (hg : MeasureTheory.MemLp g 2 (gaussianReal 0 1)) :
    ∑' k : ℕ, (probHermiteCoeff g k) ^ 2 = ∫ t : ℝ, (g t) ^ 2 ∂(gaussianReal 0 1) := by
  have h := TauCeti.tsum_norm_sq_integral_hermite_mul_gaussianReal (𝕜 := ℝ) (hg.toLp g)
  have hlhs : (∑' k : ℕ, (probHermiteCoeff g k) ^ 2) = ‖hg.toLp g‖ ^ 2 := by
    rw [← h]
    refine tsum_congr fun k ↦ ?_
    rw [← TauCeti.gaussianHermiteHilbertBasis_repr_apply (𝕜 := ℝ),
      ← probHermiteCoeff_eq_repr hg k, Real.norm_eq_abs, sq_abs]
  rw [hlhs, hg.norm_toLp_sq]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  dsimp only
  rw [Real.norm_eq_abs, sq_abs]

/-- Orthonormality in coefficient form: $\widehat{h_m}(k) = \delta_{m, k}$. -/
@[simp]
theorem probHermiteCoeff_probHermiteNorm (m k : ℕ) :
    probHermiteCoeff (probHermiteNorm m) k = if m = k then 1 else 0 := by
  rw [probHermiteCoeff_apply, integral_probHermiteNorm_mul_gaussianReal]

/-- Membership in the one-dimensional Gaussian Sobolev space $H^1(\gamma_1)$:
$g \in L^2(\gamma_1)$ and $\sum_{k=0}^\infty (1 + k)\,\hat{g}(k)^2 < \infty$. -/
def InGaussianH1One (g : ℝ → ℝ) : Prop :=
  MeasureTheory.MemLp g 2 (gaussianReal 0 1) ∧
    Summable (fun k : ℕ ↦ (1 + (k : ℝ)) * (probHermiteCoeff g k) ^ 2)

/-- Defining equivalence for `InGaussianH1One`. -/
theorem inGaussianH1One_iff (g : ℝ → ℝ) :
    InGaussianH1One g ↔
      MeasureTheory.MemLp g 2 (gaussianReal 0 1) ∧
        Summable (fun k : ℕ ↦ (1 + (k : ℝ)) * (probHermiteCoeff g k) ^ 2) := by
  rfl

/-- Squared Gaussian $H^1(\gamma_1)$ norm
$\|g\|_{H^1(\gamma_1)}^2 = \sum_{k=0}^\infty (1 + k)\,\hat{g}(k)^2$, defined directly as the
`tsum` of weighted squared Hermite coefficients (evaluating to `0` when the series diverges). -/
def gaussianH1NormSqOne (g : ℝ → ℝ) : ℝ :=
  ∑' k : ℕ, (1 + (k : ℝ)) * (probHermiteCoeff g k) ^ 2

/-- Defining identity for `gaussianH1NormSqOne`. -/
theorem gaussianH1NormSqOne_def (g : ℝ → ℝ) :
    gaussianH1NormSqOne g = ∑' k : ℕ, (1 + (k : ℝ)) * (probHermiteCoeff g k) ^ 2 := by
  rfl

/-- The squared $H^1(\gamma_1)$ norm is nonnegative. -/
theorem gaussianH1NormSqOne_nonneg (g : ℝ → ℝ) : 0 ≤ gaussianH1NormSqOne g := by
  rw [gaussianH1NormSqOne_def]
  exact tsum_nonneg fun k ↦ by positivity

/-- For $g \in L^2(\gamma_1)$, membership in $H^1(\gamma_1)$ is equivalent to summability of
$k\,\hat{g}(k)^2$. -/
theorem inGaussianH1One_iff_summable_mul_sq {g : ℝ → ℝ}
    (hg : MeasureTheory.MemLp g 2 (gaussianReal 0 1)) :
    InGaussianH1One g ↔ Summable (fun k : ℕ ↦ (k : ℝ) * (probHermiteCoeff g k) ^ 2) := by
  rw [inGaussianH1One_iff]
  refine ⟨fun ⟨_, hsum⟩ ↦ ?_, fun hsum ↦ ⟨hg, ?_⟩⟩
  · refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) hsum
    have h0 : 0 ≤ (probHermiteCoeff g k) ^ 2 := sq_nonneg _
    nlinarith
  · have h := (summable_sq_probHermiteCoeff hg).add hsum
    exact h.congr fun k ↦ by ring

/-- Decomposition of the squared $H^1(\gamma_1)$ norm into $L^2(\gamma_1)$ energy plus
spectral Dirichlet energy. -/
theorem gaussianH1NormSqOne_eq_l2_add_tsum {g : ℝ → ℝ} (hg : InGaussianH1One g) :
    gaussianH1NormSqOne g =
      (∫ t : ℝ, (g t) ^ 2 ∂(gaussianReal 0 1)) +
        ∑' k : ℕ, (k : ℝ) * (probHermiteCoeff g k) ^ 2 := by
  have h1 : Summable (fun k : ℕ ↦ (probHermiteCoeff g k) ^ 2) :=
    summable_sq_probHermiteCoeff hg.1
  have h2 : Summable (fun k : ℕ ↦ (k : ℝ) * (probHermiteCoeff g k) ^ 2) :=
    (inGaussianH1One_iff_summable_mul_sq hg.1).mp hg
  rw [gaussianH1NormSqOne_def, ← tsum_sq_probHermiteCoeff hg.1, ← h1.tsum_add h2]
  exact tsum_congr fun k ↦ by ring

/-- The squared $L^2(\gamma_1)$ norm is bounded above by the squared $H^1(\gamma_1)$ norm. -/
theorem l2_le_gaussianH1NormSqOne {g : ℝ → ℝ} (hg : InGaussianH1One g) :
    ∫ t : ℝ, (g t) ^ 2 ∂(gaussianReal 0 1) ≤ gaussianH1NormSqOne g := by
  rw [gaussianH1NormSqOne_eq_l2_add_tsum hg]
  have hnn : 0 ≤ ∑' k : ℕ, (k : ℝ) * (probHermiteCoeff g k) ^ 2 :=
    tsum_nonneg fun k ↦ by positivity
  linarith

/-- Every orthonormal probabilists' Hermite function belongs to $H^1(\gamma_1)$. -/
theorem inGaussianH1One_probHermiteNorm (k : ℕ) : InGaussianH1One (probHermiteNorm k) := by
  rw [inGaussianH1One_iff]
  refine ⟨memLp_probHermiteNorm k, summable_of_ne_finset_zero (s := {k}) fun n hn ↦ ?_⟩
  have hne : k ≠ n := Ne.symm (by simpa using hn)
  simp [probHermiteCoeff_probHermiteNorm, hne]

/-- Exact squared $H^1(\gamma_1)$ norm of the `k`-th Hermite function:
$\|h_k\|_{H^1(\gamma_1)}^2 = 1 + k$. -/
theorem gaussianH1NormSqOne_probHermiteNorm (k : ℕ) :
    gaussianH1NormSqOne (probHermiteNorm k) = 1 + (k : ℝ) := by
  rw [gaussianH1NormSqOne_def, tsum_eq_single k]
  · simp [probHermiteCoeff_probHermiteNorm]
  · intro n hn
    have hne : k ≠ n := Ne.symm hn
    simp [probHermiteCoeff_probHermiteNorm, hne]

end GaussianH1One

/-! ### 3. Multivariate Gaussian Sobolev Space $H^1(\gamma_d)$ on `EuclideanSpace ℝ (Fin d)` -/

section MultivariateGaussianH1

local notation "γ_pi[" d "]" =>
  (Measure.pi fun _ : Fin d ↦ (gaussianReal (0 : ℝ) (1 : ℝ≥0)))

/-- The canonical identification `WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)`
pushes the product Gaussian measure $\gamma_1^{\otimes d}$ forward to
`stdGaussian (EuclideanSpace ℝ (Fin d))`. -/
theorem measurePreserving_toLp_stdGaussian (d : ℕ) :
    MeasureTheory.MeasurePreserving
      (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d))
      γ_pi[d] (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
  ⟨(MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable, map_pi_eq_stdGaussian⟩

/-- The inverse identification `WithLp.ofLp : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ)`
pushes `stdGaussian (EuclideanSpace ℝ (Fin d))` forward to the product Gaussian measure
$\gamma_1^{\otimes d}$. -/
theorem measurePreserving_ofLp_stdGaussian (d : ℕ) :
    MeasureTheory.MeasurePreserving
      (WithLp.ofLp : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ))
      (stdGaussian (EuclideanSpace ℝ (Fin d))) γ_pi[d] := by
  have hmeas_of : Measurable (WithLp.ofLp : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ)) :=
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurable
  have hmeas_to : Measurable (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) :=
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable
  refine ⟨hmeas_of, ?_⟩
  rw [← map_pi_eq_stdGaussian, Measure.map_map hmeas_of hmeas_to]
  have hid : (WithLp.ofLp : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ)) ∘ WithLp.toLp 2 = id := by
    funext x; rfl
  rw [hid, Measure.map_id]

/-- Membership of $g : \mathbb{R}^d \to \mathbb{R}$ in the multivariate Gaussian Sobolev space
$H^1(\gamma_d)$, defined via the Malliavin–Sobolev space $\mathbb{D}^{1,2}(\gamma_1^{\otimes d})$
under the canonical coordinate identification. -/
@[expose]
def InGaussianH1 (d : ℕ) (g : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∃ hg : MeasureTheory.MemLp (fun x : Fin d → ℝ ↦ g (WithLp.toLp 2 x)) 2 γ_pi[d],
    InMalliavinSobolev (hg.toLp (fun x ↦ g (WithLp.toLp 2 x)))

/-- Defining equivalence for `InGaussianH1`. -/
theorem inGaussianH1_iff (d : ℕ) (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    InGaussianH1 d g ↔
      ∃ hg : MeasureTheory.MemLp (fun x : Fin d → ℝ ↦ g (WithLp.toLp 2 x)) 2 γ_pi[d],
        InMalliavinSobolev (hg.toLp (fun x ↦ g (WithLp.toLp 2 x))) := by
  rfl

/-- Squared Gaussian Sobolev norm
$\|g\|_{H^1(\gamma_d)}^2 = \|g\|_{L^2(\gamma_d)}^2 + \sum_{i=1}^d \|D_i g\|_{L^2(\gamma_d)}^2$
for $g \in H^1(\gamma_d)$, and $0$ otherwise. -/
def gaussianH1NormSq (d : ℕ) (g : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ := by
  classical
  exact if h : InGaussianH1 d g then
    ‖h.choose.toLp (fun x ↦ g (WithLp.toLp 2 x))‖ ^ 2 +
      ∑ i : Fin d, ‖malliavinDeriv (h.choose.toLp (fun x ↦ g (WithLp.toLp 2 x))) i‖ ^ 2
  else 0

/-- Evaluation of `gaussianH1NormSq` on any member of `InGaussianH1`. -/
theorem gaussianH1NormSq_eq_of_inGaussianH1 {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : MeasureTheory.MemLp (fun x : Fin d → ℝ ↦ g (WithLp.toLp 2 x)) 2 γ_pi[d])
    (hS : InMalliavinSobolev (hg.toLp (fun x ↦ g (WithLp.toLp 2 x)))) :
    gaussianH1NormSq d g =
      ‖hg.toLp (fun x ↦ g (WithLp.toLp 2 x))‖ ^ 2 +
        ∑ i : Fin d, ‖malliavinDeriv (hg.toLp (fun x ↦ g (WithLp.toLp 2 x))) i‖ ^ 2 := by
  classical
  have h : InGaussianH1 d g := ⟨hg, hS⟩
  simp [gaussianH1NormSq, h]

/-- `gaussianH1NormSq` vanishes outside `InGaussianH1`. -/
theorem gaussianH1NormSq_of_not_inGaussianH1 {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : ¬ InGaussianH1 d g) : gaussianH1NormSq d g = 0 := by
  classical
  simp [gaussianH1NormSq, h]

/-- Every function in $H^1(\gamma_d)$ is square-integrable with respect to
`stdGaussian (EuclideanSpace ℝ (Fin d))`. -/
theorem inGaussianH1_memLp {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : InGaussianH1 d g) :
    MeasureTheory.MemLp g 2 (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  rcases hg with ⟨hmem, _⟩
  have hcomp := hmem.comp_measurePreserving (measurePreserving_ofLp_stdGaussian d)
  simpa only [Function.comp_def, WithLp.toLp_ofLp] using hcomp

/-- The squared multivariate Gaussian Sobolev norm is nonnegative. -/
theorem gaussianH1NormSq_nonneg (d : ℕ) (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ gaussianH1NormSq d g := by
  by_cases h : InGaussianH1 d g
  · rw [gaussianH1NormSq_eq_of_inGaussianH1 h.choose h.choose_spec]
    exact add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  · rw [gaussianH1NormSq_of_not_inGaussianH1 h]

/-- Spectral formula for the squared $H^1(\gamma_d)$ norm in the multivariate Hermite basis:
$\|g\|_{H^1(\gamma_d)}^2 = \sum_{a \in \mathbb{N}^d} (1 + |a|)\,|\hat{g}(a)|^2$. -/
theorem gaussianH1NormSq_eq_tsum_one_add_deg {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : InGaussianH1 d g) :
    gaussianH1NormSq d g =
      ∑' a : Fin d → ℕ, (1 + ∑ i : Fin d, (a i : ℝ)) *
        ‖(TauCeti.gaussianHermitePiBasis ℝ (Fin d)).repr
          (hg.choose.toLp (fun x ↦ g (WithLp.toLp 2 x))) a‖ ^ 2 := by
  let F := hg.choose.toLp (fun x ↦ g (WithLp.toLp 2 x))
  let B := TauCeti.gaussianHermitePiBasis ℝ (Fin d)
  have hD : HasMalliavinDerivative F (malliavinDeriv F) :=
    hg.choose_spec.hasMalliavinDerivative
  have hL2 : HasSum (fun a : Fin d → ℕ ↦ ‖B.repr F a‖ ^ 2) (‖F‖ ^ 2) := by
    refine (B.hasSum_norm_sq_inner F).congr_fun fun a ↦ ?_
    rw [B.repr_apply_apply]
  have hdeg_sum : Summable (fun a : Fin d → ℕ ↦
      (∑ i : Fin d, (a i : ℝ)) * ‖B.repr F a‖ ^ 2) :=
    hD.summable_degree_mul_norm_sq
  rw [gaussianH1NormSq_eq_of_inGaussianH1 hg.choose hg.choose_spec]
  change ‖F‖ ^ 2 + ∑ i : Fin d, ‖malliavinDeriv F i‖ ^ 2 = _
  rw [← hL2.tsum_eq, hD.sum_norm_sq_eq_tsum, ← hL2.summable.tsum_add hdeg_sum]
  exact tsum_congr fun a ↦ by dsimp only [B, F]; ring

/-- The squared $L^2(\gamma_d)$ norm is bounded above by the squared $H^1(\gamma_d)$ norm. -/
theorem integral_sq_le_gaussianH1NormSq {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : InGaussianH1 d g) :
    ∫ x, (g x) ^ 2 ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) ≤ gaussianH1NormSq d g := by
  have hmp : MeasureTheory.MeasurePreserving (MeasurableEquiv.toLp 2 (Fin d → ℝ))
      γ_pi[d] (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    measurePreserving_toLp_stdGaussian d
  have hint : ∫ x, (g x) ^ 2 ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) =
      ∫ x : Fin d → ℝ, (g (WithLp.toLp 2 x)) ^ 2 ∂γ_pi[d] :=
    (hmp.integral_comp' (fun x : EuclideanSpace ℝ (Fin d) ↦ (g x) ^ 2)).symm
  have hnorm : ‖hg.choose.toLp (fun x ↦ g (WithLp.toLp 2 x))‖ ^ 2 =
      ∫ x : Fin d → ℝ, (g (WithLp.toLp 2 x)) ^ 2 ∂γ_pi[d] := by
    rw [hg.choose.norm_toLp_sq]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [Real.norm_eq_abs, sq_abs]
  rw [hint, ← hnorm, gaussianH1NormSq_eq_of_inGaussianH1 hg.choose hg.choose_spec]
  have hnn : 0 ≤ ∑ i : Fin d,
      ‖malliavinDeriv (hg.choose.toLp (fun x ↦ g (WithLp.toLp 2 x))) i‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

/-- The zero function belongs to $H^1(\gamma_d)$. -/
theorem inGaussianH1_zero (d : ℕ) : InGaussianH1 d 0 := by
  refine ⟨MemLp.zero, ?_⟩
  change InMalliavinSobolev ((MemLp.zero (p := 2) (μ := γ_pi[d])).toLp (0 : (Fin d → ℝ) → ℝ))
  rw [MemLp.toLp_zero]
  exact ⟨0, HasMalliavinDerivative.zero⟩

/-- The squared $H^1(\gamma_d)$ norm of the zero function is $0$. -/
@[simp]
theorem gaussianH1NormSq_zero (d : ℕ) : gaussianH1NormSq d 0 = 0 := by
  have hmem : MeasureTheory.MemLp
      (fun x : Fin d → ℝ ↦ (0 : EuclideanSpace ℝ (Fin d) → ℝ) (WithLp.toLp 2 x)) 2 γ_pi[d] :=
    MemLp.zero
  have hzero : hmem.toLp
      (fun x : Fin d → ℝ ↦ (0 : EuclideanSpace ℝ (Fin d) → ℝ) (WithLp.toLp 2 x)) = 0 :=
    MemLp.toLp_zero hmem
  have hS : InMalliavinSobolev (hmem.toLp
      (fun x : Fin d → ℝ ↦ (0 : EuclideanSpace ℝ (Fin d) → ℝ) (WithLp.toLp 2 x))) := by
    rw [hzero]
    exact ⟨0, HasMalliavinDerivative.zero⟩
  rw [gaussianH1NormSq_eq_of_inGaussianH1 hmem hS, hzero,
    (HasMalliavinDerivative.zero (ι := Fin d)).malliavinDeriv_eq]
  simp

/-- $H^1(\gamma_d)$ is closed under pointwise addition. -/
theorem inGaussianH1_add {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : InGaussianH1 d f) (hg : InGaussianH1 d g) : InGaussianH1 d (f + g) := by
  rcases hf with ⟨hf_mem, Gf, hGf⟩
  rcases hg with ⟨hg_mem, Gg, hGg⟩
  refine ⟨hf_mem.add hg_mem, Gf + Gg, ?_⟩
  have htoLp : (hf_mem.add hg_mem).toLp (fun x ↦ (f + g) (WithLp.toLp 2 x)) =
      hf_mem.toLp (fun x ↦ f (WithLp.toLp 2 x)) + hg_mem.toLp (fun x ↦ g (WithLp.toLp 2 x)) :=
    MemLp.toLp_add hf_mem hg_mem
  rw [htoLp]
  exact hGf.add hGg

/-- $H^1(\gamma_d)$ is closed under scalar multiplication. -/
theorem inGaussianH1_smul {d : ℕ} (c : ℝ) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : InGaussianH1 d g) : InGaussianH1 d (c • g) := by
  rcases hg with ⟨hg_mem, G, hG⟩
  refine ⟨hg_mem.const_smul c, c • G, ?_⟩
  have htoLp : (hg_mem.const_smul c).toLp (fun x ↦ (c • g) (WithLp.toLp 2 x)) =
      c • hg_mem.toLp (fun x ↦ g (WithLp.toLp 2 x)) :=
    MemLp.toLp_const_smul c hg_mem
  rw [htoLp]
  exact hG.smul c

private lemma repr_comp_coord {d : ℕ} {g : ℝ → ℝ} (i : Fin d)
    (hG : MeasureTheory.MemLp (fun x : Fin d → ℝ ↦ g (x i)) 2 γ_pi[d]) (a : Fin d → ℕ) :
    (TauCeti.gaussianHermitePiBasis ℝ (Fin d)).repr
        (hG.toLp (fun x : Fin d → ℝ ↦ g (x i))) a =
      if ∀ j : Fin d, j ≠ i → a j = 0 then probHermiteCoeff g (a i) else 0 := by
  let f : Fin d → ℝ → ℝ := fun j t ↦
    if j = i then probHermiteNorm (a j) t * g t else probHermiteNorm (a j) t
  rw [gaussianHermitePiBasis_repr_eq_integral_hermitePiFun]
  have hcongr : ∫ x : Fin d → ℝ, hermitePiFun a x * (hG.toLp (fun x ↦ g (x i))) x ∂γ_pi[d] =
      ∫ x : Fin d → ℝ, ∏ j : Fin d, f j (x j) ∂γ_pi[d] := by
    refine integral_congr_ae ?_
    filter_upwards [hG.coeFn_toLp] with x hx
    rw [hx, hermitePiFun_apply]
    have hprod : (∏ j : Fin d, probHermiteNorm (a j) (x j)) * g (x i) =
        ∏ j : Fin d, f j (x j) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      dsimp only [f]
      simp only [↓reduceIte]
      rw [mul_right_comm]
      congr 1
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      simp [hji]
    simpa [probHermiteNorm_apply] using hprod
  rw [hcongr, integral_fintype_prod_eq_prod]
  split_ifs with ha
  · rw [Finset.prod_eq_single i]
    · dsimp only [f]
      simp only [↓reduceIte]
      rw [probHermiteCoeff_apply]
      refine integral_congr_ae (ae_of_all _ fun t ↦ mul_comm _ _)
    · intro j _ hji
      dsimp only [f]
      simp only [hji, ↓reduceIte, ha j hji, probHermiteNorm_zero]
      simp
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))
  · push Not at ha
    rcases ha with ⟨j, hji, haj⟩
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    dsimp only [f]
    simp only [hji, ↓reduceIte]
    have h0 := integral_probHermiteNorm_mul_gaussianReal 0 (a j)
    simp only [probHermiteNorm_zero, one_mul] at h0
    rw [h0]
    simp [Ne.symm haj]

/-- Lifting a one-dimensional Gaussian Sobolev function along coordinate `i : Fin d` yields an
element of $H^1(\gamma_d)$. -/
theorem inGaussianH1_comp_coord_of_inGaussianH1One {d : ℕ} {g : ℝ → ℝ}
    (hg : InGaussianH1One g) (i : Fin d) :
    InGaussianH1 d (fun x : EuclideanSpace ℝ (Fin d) ↦ g (x i)) := by
  have hG : MeasureTheory.MemLp (fun x : Fin d → ℝ ↦ g (x i)) 2 γ_pi[d] :=
    hg.1.comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin d ↦ (gaussianReal (0 : ℝ) (1 : ℝ≥0))) i)
  refine ⟨hG, ?_⟩
  rw [inMalliavinSobolev_iff_summable]
  let emb : ℕ → Fin d → ℕ := fun k ↦ Pi.single i k
  have hemb : Function.Injective emb := Pi.single_injective (M := fun _ : Fin d ↦ ℕ) i
  have hzero_out : ∀ a : Fin d → ℕ, a ∉ Set.range emb →
      (∑ j : Fin d, (a j : ℝ)) *
        ‖(TauCeti.gaussianHermitePiBasis ℝ (Fin d)).repr
          (hG.toLp (fun x ↦ g (x i))) a‖ ^ 2 = 0 := by
    intro a hnot
    have hnot_all : ¬ (∀ j : Fin d, j ≠ i → a j = 0) := by
      intro hall
      refine hnot ⟨a i, ?_⟩
      ext j
      by_cases hji : j = i
      · subst hji; simp [emb]
      · simp [emb, Pi.single_eq_of_ne hji, hall j hji]
    rw [repr_comp_coord i hG a]
    simp [hnot_all]
  change Summable (fun a : Fin d → ℕ ↦ (∑ j : Fin d, (a j : ℝ)) *
    ‖(TauCeti.gaussianHermitePiBasis ℝ (Fin d)).repr (hG.toLp (fun x ↦ g (x i))) a‖ ^ 2)
  rw [← hemb.summable_iff hzero_out]
  refine ((inGaussianH1One_iff_summable_mul_sq hg.1).mp hg).congr fun k ↦ ?_
  have hall : ∀ j : Fin d, j ≠ i → emb k j = 0 := fun j hji ↦ by
    simp [emb, Pi.single_eq_of_ne hji]
  have hsum_deg : (∑ j : Fin d, (emb k j : ℝ)) = (k : ℝ) := by
    rw [Finset.sum_eq_single i]
    · simp [emb]
    · intro j _ hji; simp [emb, Pi.single_eq_of_ne hji]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  dsimp only [Function.comp_apply]
  rw [hsum_deg, repr_comp_coord i hG (emb k),
    ite_eq_left_iff.mpr (fun h ↦ False.elim (h hall))]
  simp only [emb, Pi.single_eq_same, Real.norm_eq_abs, sq_abs]

/-- Lifting along coordinate `i : Fin d` preserves the squared Gaussian $H^1$ norm. -/
theorem gaussianH1NormSq_comp_coord_of_inGaussianH1One {d : ℕ} {g : ℝ → ℝ}
    (hg : InGaussianH1One g) (i : Fin d) :
    gaussianH1NormSq d (fun x : EuclideanSpace ℝ (Fin d) ↦ g (x i)) =
      gaussianH1NormSqOne g := by
  have hLift : InGaussianH1 d (fun x : EuclideanSpace ℝ (Fin d) ↦ g (x i)) :=
    inGaussianH1_comp_coord_of_inGaussianH1One hg i
  rw [gaussianH1NormSq_eq_tsum_one_add_deg hLift, gaussianH1NormSqOne_def]
  let emb : ℕ → Fin d → ℕ := fun k ↦ Pi.single i k
  have hemb : Function.Injective emb := Pi.single_injective (M := fun _ : Fin d ↦ ℕ) i
  have hsupp : Function.support
      (fun a : Fin d → ℕ ↦ (1 + ∑ j : Fin d, (a j : ℝ)) *
        ‖(TauCeti.gaussianHermitePiBasis ℝ (Fin d)).repr
          (hLift.choose.toLp (fun x ↦ g (x i))) a‖ ^ 2) ⊆
      Set.range emb := by
    intro a ha
    by_contra hnot
    refine Function.mem_support.mp ha ?_
    have hnot_all : ¬ (∀ j : Fin d, j ≠ i → a j = 0) := by
      intro hall
      refine hnot ⟨a i, ?_⟩
      ext j
      by_cases hji : j = i
      · subst hji; simp [emb]
      · simp [emb, Pi.single_eq_of_ne hji, hall j hji]
    rw [repr_comp_coord i hLift.choose a]
    simp [hnot_all]
  rw [← hemb.tsum_eq hsupp]
  refine tsum_congr fun k ↦ ?_
  have hall : ∀ j : Fin d, j ≠ i → emb k j = 0 := fun j hji ↦ by
    simp [emb, Pi.single_eq_of_ne hji]
  have hsum_deg : (∑ j : Fin d, (emb k j : ℝ)) = (k : ℝ) := by
    rw [Finset.sum_eq_single i]
    · simp [emb]
    · intro j _ hji; simp [emb, Pi.single_eq_of_ne hji]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  rw [hsum_deg, repr_comp_coord i hLift.choose (emb k),
    ite_eq_left_iff.mpr (fun h ↦ False.elim (h hall))]
  simp only [emb, Pi.single_eq_same, Real.norm_eq_abs, sq_abs]

/-- In dimension $d = 1$, membership in `InGaussianH1 1` is equivalent to `InGaussianH1One`
under the canonical coordinate identification. -/
theorem inGaussianH1_one_iff (g : EuclideanSpace ℝ (Fin 1) → ℝ) :
    InGaussianH1 1 g ↔ InGaussianH1One (fun t : ℝ ↦ g (WithLp.toLp 2 (fun _ : Fin 1 ↦ t))) := by
  let g₁ : ℝ → ℝ := fun t ↦ g (WithLp.toLp 2 (fun _ : Fin 1 ↦ t))
  have hgx : ∀ x : EuclideanSpace ℝ (Fin 1), g x = g₁ (x 0) := fun x ↦ by
    dsimp only [g₁]
    congr 1
    ext i
    rw [Fin.eq_zero i]
  constructor
  · intro hg
    rcases hg with ⟨hmem, hS⟩
    have hmp_const : MeasureTheory.MeasurePreserving
        (fun t : ℝ ↦ (fun _ : Fin 1 ↦ t)) (gaussianReal 0 1) γ_pi[1] := by
      have hinv : (fun t : ℝ ↦ (fun _ : Fin 1 ↦ t)) =
          (MeasurableEquiv.funUnique (Fin 1) ℝ).symm := by
        funext t; ext i; rw [Fin.eq_zero i]; rfl
      rw [hinv]
      have hmp0 := measurePreserving_eval
        (fun _ : Fin 1 ↦ (gaussianReal (0 : ℝ) (1 : ℝ≥0))) (0 : Fin 1)
      have heq : Function.eval (0 : Fin 1) =
          (MeasurableEquiv.funUnique (Fin 1) ℝ : (Fin 1 → ℝ) → ℝ) := by
        funext x; rfl
      rw [heq] at hmp0
      exact hmp0.symm
    have hg₁_mem : MeasureTheory.MemLp g₁ 2 (gaussianReal 0 1) := by
      simpa only [g₁, Function.comp_def] using hmem.comp_measurePreserving hmp_const
    rw [inGaussianH1One_iff_summable_mul_sq hg₁_mem]
    have hsum := (inMalliavinSobolev_iff_summable _).mp hS
    have hfun : (fun x : Fin 1 → ℝ ↦ g (WithLp.toLp 2 x)) = fun x : Fin 1 → ℝ ↦ g₁ (x 0) := by
      funext x; exact hgx (WithLp.toLp 2 x)
    have hcomp_sum := hsum.comp_injective (Pi.single_injective (M := fun _ : Fin 1 ↦ ℕ) (0 : Fin 1))
    refine hcomp_sum.congr fun k ↦ ?_
    have hG : MeasureTheory.MemLp (fun x : Fin 1 → ℝ ↦ g₁ (x 0)) 2 γ_pi[1] := by
      rwa [← hfun]
    have htoLp_eq : hmem.toLp (fun x : Fin 1 → ℝ ↦ g (WithLp.toLp 2 x)) =
        hG.toLp (fun x : Fin 1 → ℝ ↦ g₁ (x 0)) := by
      simp [hfun]
    change (∑ j : Fin 1, ((Pi.single (0 : Fin 1) k : Fin 1 → ℕ) j : ℝ)) *
        ‖(TauCeti.gaussianHermitePiBasis ℝ (Fin 1)).repr
          (hmem.toLp (fun x : Fin 1 → ℝ ↦ g (WithLp.toLp 2 x)))
          (Pi.single (0 : Fin 1) k)‖ ^ 2 = (k : ℝ) * (probHermiteCoeff g₁ k) ^ 2
    rw [htoLp_eq, repr_comp_coord 0 hG (Pi.single 0 k)]
    have hcond : ∀ j : Fin 1, j ≠ 0 → (Pi.single (0 : Fin 1) k : Fin 1 → ℕ) j = 0 := fun j hj ↦
      False.elim (hj (Fin.eq_zero j))
    rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hcond)), Pi.single_eq_same,
      Real.norm_eq_abs, sq_abs]
    simp
  · intro hg₁
    have heq : g = fun x : EuclideanSpace ℝ (Fin 1) ↦ g₁ (x 0) := funext hgx
    rw [heq]
    exact inGaussianH1_comp_coord_of_inGaussianH1One hg₁ 0

/-- In dimension $d = 1$, the multivariate squared $H^1(\gamma_1)$ norm agrees with
`gaussianH1NormSqOne` on `InGaussianH1 1`. -/
theorem gaussianH1NormSq_one_eq {g : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hg : InGaussianH1 1 g) :
    gaussianH1NormSq 1 g =
      gaussianH1NormSqOne (fun t : ℝ ↦ g (WithLp.toLp 2 (fun _ : Fin 1 ↦ t))) := by
  let g₁ : ℝ → ℝ := fun t ↦ g (WithLp.toLp 2 (fun _ : Fin 1 ↦ t))
  have hgx : g = fun x : EuclideanSpace ℝ (Fin 1) ↦ g₁ (x 0) := funext fun x ↦ by
    dsimp only [g₁]
    congr 1
    ext i
    rw [Fin.eq_zero i]
  have hg₁ : InGaussianH1One g₁ := (inGaussianH1_one_iff g).mp hg
  conv_lhs => rw [hgx]
  exact gaussianH1NormSq_comp_coord_of_inGaussianH1One hg₁ 0

end MultivariateGaussianH1

end ProbabilityTheory
