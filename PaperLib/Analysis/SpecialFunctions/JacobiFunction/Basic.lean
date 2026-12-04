/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexConnection
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexTransform
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Contiguous
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Jacobi Functions via Pfaff Analytic Continuation

Global real-analytic construction and calculus of the Jacobi function
$\phi_\lambda^{(\alpha, \beta)}(t)$ via Pfaff's hypergeometric continuation in
$\tanh^2 t \in [0, 1)$, all established under standard Lean axioms:

1. **Definition and symmetries**: origin value, radial evenness, spectral parity via Euler's
   transformation, and local ${}_2F_1(-\sinh^2 t)$ representation via Pfaff's transformation.
2. **Reality and strict positivity**: conjugation equivariance, reality on the real and imaginary
   spectral axes, and strict positivity for $\lambda = i\eta$ when $\alpha, \beta > -1/2$ and
   $\beta \le \alpha$.
3. **Smoothness, derivative shift, and Jacobi ODE**: global smoothness of every order
   `n : WithTop ℕ∞`, parameter-shift differentiation, and the second-order Jacobi differential
   equation.
4. **Peyerimhoff–Samiou kernel derivative and integral**: kernel derivative identity, exact
   half-argument definite integral, closed-form evaluations, and sharpness witnesses.

## Main definitions

* `PaperLib.SpecialFunctions.jacobiFunction`, `PaperLib.SpecialFunctions.jacobiFunction_def`:
  global definition of $\phi_\lambda^{(\alpha, \beta)}(t)$ via Gauss's ${}_2F_1$ at $\tanh^2 t$
  and its unfolding identity.

## Main results

* `PaperLib.SpecialFunctions.jacobiFunction_zero`,
  `PaperLib.SpecialFunctions.jacobiFunction_neg_right`,
  `PaperLib.SpecialFunctions.jacobiFunction_neg_param`,
  `PaperLib.SpecialFunctions.jacobiFunction_eq_ordinaryHypergeometric`:
  origin normalization, radial evenness, spectral parity, and local ${}_2F_1(-\sinh^2 t)$
  representation.
* `PaperLib.SpecialFunctions.jacobiFunction_conj_neg`,
  `PaperLib.SpecialFunctions.jacobiFunction_conj`,
  `PaperLib.SpecialFunctions.im_jacobiFunction_eq_zero_of_im_eq_zero`,
  `PaperLib.SpecialFunctions.im_jacobiFunction_eq_zero_of_re_eq_zero`,
  `PaperLib.SpecialFunctions.jacobiFunction_pos_of_re_eq_zero`:
  conjugation symmetries, reality on both spectral axes, and imaginary-axis positivity.
* `PaperLib.SpecialFunctions.contDiff_jacobiFunction`,
  `PaperLib.SpecialFunctions.hasDerivAt_jacobiFunction`,
  `PaperLib.SpecialFunctions.jacobiFunction_ode`,
  `PaperLib.SpecialFunctions.jacobiFunction_ode_of_ne_zero`:
  global `ContDiff ℝ n` regularity, parameter-shift derivative, and second-order Jacobi ODE.
* `PaperLib.SpecialFunctions.hasDerivAt_jacobiIntegralKernel`,
  `PaperLib.SpecialFunctions.intervalIntegral_sinh_cosh_jacobiFunction`:
  Peyerimhoff–Samiou kernel derivative and half-argument definite integral.
* `PaperLib.SpecialFunctions.jacobiFunction_neg_I_mul`,
  `PaperLib.SpecialFunctions.jacobiFunction_zero_zero_three_I`,
  `PaperLib.SpecialFunctions.jacobiFunction_re_neg_counterexample`:
  explicit evaluations and sharpness counterexamples.

## References

* M. Flensted-Jensen, *Paley-Wiener type theorems for a differential operator connected with
  symmetric spaces*, Ark. Mat. **10** (1972), 143–162, doi:10.1007/BF02384806.
* T. H. Koornwinder, *A new proof of a Paley-Wiener type theorem for the Jacobi transform*,
  Ark. Mat. **13** (1975), 145–159, doi:10.1007/BF02386203.
* T. H. Koornwinder, *Jacobi functions and analysis on noncompact semisimple Lie groups*,
  in *Special Functions: Group Theoretical Aspects and Applications*, D. Reidel, Dordrecht (1984),
  1–85.
* G. E. Andrews, R. Askey, and R. Roy, *Special Functions*, Encyclopedia of Mathematics and Its
  Applications **71**, Cambridge University Press (1999), doi:10.1017/CBO9781107325937.
* S. Helgason, *Groups and Geometric Analysis*, Mathematical Surveys and Monographs **83**,
  American Mathematical Society (2000), doi:10.1090/surv/083.

## Tags

Jacobi function, Pfaff transformation, special functions, harmonic analysis
-/

public section

noncomputable section

open Filter Finset MeasureTheory Polynomial Set
open scoped ContDiff Nat Topology

namespace PaperLib.SpecialFunctions

/-! ### 1. Power-Series and Complex Power Helpers -/

private lemma eval_ascPochhammer_succ_left_complex (n : ℕ) (a : ℂ) :
    (ascPochhammer ℂ (n + 1)).eval a = a * (ascPochhammer ℂ n).eval (a + 1) := by
  have h1 : (X + 1 : ℂ[X]) = (X + 1 : ℕ[X]).map (algebraMap ℕ ℂ) := by simp
  rw [ascPochhammer_succ_left, eval_mul, eval_X, h1, ascPochhammer_eval_comp]; simp

private lemma ofReal_rpow_cpow {u : ℝ} (hu : 0 < u) (p : ℝ) (s : ℂ) :
    ((u ^ p : ℝ) : ℂ) ^ s = (u : ℂ) ^ ((p : ℂ) * s) := by
  have hup : 0 < u ^ p := Real.rpow_pos_of_pos hu p
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hup.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hu.ne'),
    ← Complex.ofReal_log hup.le, ← Complex.ofReal_log hu.le, Real.log_rpow hu]
  congr 1
  push_cast; ring

private lemma ofReal_cpow_mul {u : ℝ} (hu : 0 < u) (s₁ s₂ : ℂ) :
    (u : ℂ) ^ s₁ * (u : ℂ) ^ s₂ = (u : ℂ) ^ (s₁ + s₂) :=
  (Complex.cpow_add s₁ s₂ (Complex.ofReal_ne_zero.mpr hu.ne')).symm

private lemma conj_ofReal_cpow {u : ℝ} (hu : 0 < u) (s : ℂ) :
    starRingEnd ℂ ((u : ℂ) ^ s) = (u : ℂ) ^ (starRingEnd ℂ s) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hu.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hu.ne'),
    ← Complex.ofReal_log hu.le, ← Complex.exp_conj, map_mul, Complex.conj_ofReal]

private lemma conj_ascPochhammer_eval (n : ℕ) (z : ℂ) :
    starRingEnd ℂ ((ascPochhammer ℂ n).eval z) = (ascPochhammer ℂ n).eval (starRingEnd ℂ z) := by
  induction n with
  | zero => simp
  | succ n ih => simp [ascPochhammer_succ_eval, ih]

private lemma conj_ordinaryHypergeometric_ofReal (a b c : ℂ) {x : ℝ} (hx : |x| < 1) :
    starRingEnd ℂ (ordinaryHypergeometric a b c (x : ℂ)) =
      ordinaryHypergeometric (starRingEnd ℂ a) (starRingEnd ℂ b) (starRingEnd ℂ c) (x : ℂ) := by
  have hnorm : ‖(x : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_eq_abs]
  have hs1 := hasSum_ordinaryHypergeometric a b c hnorm
  have hs2 := hasSum_ordinaryHypergeometric (starRingEnd ℂ a) (starRingEnd ℂ b)
    (starRingEnd ℂ c) hnorm
  have hconj : HasSum
      (fun n : ℕ ↦ starRingEnd ℂ (ordinaryHypergeometricCoefficient a b c n * (x : ℂ) ^ n))
      (starRingEnd ℂ (ordinaryHypergeometric a b c (x : ℂ))) :=
    (RCLike.conjCLE (K := ℂ)).toContinuousLinearMap.hasSum hs1
  refine hconj.unique (hs2.congr_fun fun n ↦ ?_)
  simp only [ordinaryHypergeometricCoefficient, map_mul, map_inv₀, map_pow, map_natCast,
    conj_ascPochhammer_eval, Complex.conj_ofReal]

private lemma tanh_sq_lt_one (t : ℝ) : Real.tanh t ^ 2 < 1 := by
  nlinarith [Real.tanh_lt_one t, Real.neg_one_lt_tanh t]

private lemma norm_tanh_sq_lt_one (t : ℝ) : ‖((Real.tanh t ^ 2 : ℝ) : ℂ)‖ < 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact tanh_sq_lt_one t

/-! ### 2. Definition and Basic Symmetries -/

/-- The **Jacobi function** $\phi_\lambda^{(\alpha, \beta)}(t)$ (`Basic.tex`, Definition
`\ref{def:jf-jacobi-function}`):
$\phi_\lambda^{(\alpha, \beta)}(t) = (\cosh t)^{-(\alpha + \beta + 1 - i\lambda)}
{}_2F_1(\frac{\alpha + \beta + 1 - i\lambda}{2}, \frac{\alpha - \beta + 1 - i\lambda}{2};
\alpha + 1; \tanh^2 t)$. -/
@[expose]
def jacobiFunction (α β : ℝ) (lam : ℂ) (t : ℝ) : ℂ :=
  (Real.cosh t : ℂ) ^ (-((α + β + 1 : ℂ) - Complex.I * lam)) *
    ordinaryHypergeometric (((α + β + 1 : ℂ) - Complex.I * lam) / 2)
      (((α - β + 1 : ℂ) - Complex.I * lam) / 2) (α + 1 : ℂ) ((Real.tanh t ^ 2 : ℝ) : ℂ)

theorem jacobiFunction_def (α β : ℝ) (lam : ℂ) (t : ℝ) :
    jacobiFunction α β lam t =
      (Real.cosh t : ℂ) ^ (-((α + β + 1 : ℂ) - Complex.I * lam)) *
        ordinaryHypergeometric (((α + β + 1 : ℂ) - Complex.I * lam) / 2)
          (((α - β + 1 : ℂ) - Complex.I * lam) / 2) (α + 1 : ℂ) ((Real.tanh t ^ 2 : ℝ) : ℂ) := rfl

@[simp]
theorem jacobiFunction_zero (α β : ℝ) (lam : ℂ) :
    jacobiFunction α β lam 0 = 1 := by
  rw [jacobiFunction_def, Real.cosh_zero, Real.tanh_zero]
  simp

@[simp]
theorem jacobiFunction_neg_right (α β : ℝ) (lam : ℂ) (t : ℝ) :
    jacobiFunction α β lam (-t) = jacobiFunction α β lam t := by
  rw [jacobiFunction_def, jacobiFunction_def, Real.cosh_neg, Real.tanh_neg, neg_sq]

/-- **Spectral parity**: $\phi_{-\lambda}^{(\alpha, \beta)}(t) = \phi_\lambda^{(\alpha, \beta)}(t)$
when $\alpha + 1 \notin -\mathbb{N}$ (`Basic.tex`, Proposition
`\ref{prop:jf-basic-identities}`(ii)). -/
theorem jacobiFunction_neg_param {α : ℝ} (hα : ∀ n : ℕ, (α + 1 : ℝ) + n ≠ 0)
    (β : ℝ) (lam : ℂ) (t : ℝ) :
    jacobiFunction α β (-lam) t = jacobiFunction α β lam t := by
  have hc : ∀ n : ℕ, (α + 1 : ℂ) + n ≠ 0 := fun n ↦ by exact_mod_cast hα n
  set a : ℂ := ((α + β + 1 : ℂ) - Complex.I * lam) / 2
  set b : ℂ := ((α - β + 1 : ℂ) - Complex.I * lam) / 2
  set c : ℂ := (α + 1 : ℂ)
  set z : ℂ := ((Real.tanh t ^ 2 : ℝ) : ℂ)
  have heuler := Complex.ordinaryHypergeometric_euler_transform a b hc (norm_tanh_sq_lt_one t)
  have hcab : c - a - b = Complex.I * lam := by dsimp [a, b, c]; ring
  have hca : c - a = ((α - β + 1 : ℂ) + Complex.I * lam) / 2 := by dsimp [a, c]; ring
  have hcb : c - b = ((α + β + 1 : ℂ) + Complex.I * lam) / 2 := by dsimp [b, c]; ring
  have h1z : 1 - z = (((Real.cosh t) ^ (-2 : ℝ) : ℝ) : ℂ) := by
    dsimp [z]
    have h1 := Real.one_sub_tanh_sq t
    have h2 : (1 : ℝ) / Real.cosh t ^ 2 = (Real.cosh t) ^ (-2 : ℝ) := by
      rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg (Real.cosh_pos t).le]; norm_num
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, h1, h2]
  rw [jacobiFunction_def, jacobiFunction_def, heuler, hcab, hca, hcb, h1z,
    ofReal_rpow_cpow (Real.cosh_pos t) (-2) (Complex.I * lam),
    ordinaryHypergeometric_symm (((α - β + 1 : ℂ) + Complex.I * lam) / 2)]
  rw [← mul_assoc, ofReal_cpow_mul (Real.cosh_pos t)]
  congr 2
  · push_cast; ring
  · ring
  · ring

/-- **Local ${}_2F_1(-\sinh^2 t)$ representation** for $\sinh^2 t < 1$ via Pfaff's transformation
(`Basic.tex`, Proposition `\ref{prop:jf-basic-identities}`(iii)). -/
theorem jacobiFunction_eq_ordinaryHypergeometric {α : ℝ}
    (hα : ∀ n : ℕ, (α + 1 : ℝ) + n ≠ 0) (β : ℝ) (lam : ℂ) {t : ℝ}
    (ht : Real.sinh t ^ 2 < 1) :
    jacobiFunction α β lam t =
      ordinaryHypergeometric (((α + β + 1 : ℂ) - Complex.I * lam) / 2)
        (((α + β + 1 : ℂ) + Complex.I * lam) / 2) (α + 1 : ℂ) ((-(Real.sinh t ^ 2) : ℝ) : ℂ) := by
  have hc : ∀ n : ℕ, (α + 1 : ℂ) + n ≠ 0 := fun n ↦ by exact_mod_cast hα n
  set a : ℂ := ((α + β + 1 : ℂ) - Complex.I * lam) / 2
  set b : ℂ := ((α + β + 1 : ℂ) + Complex.I * lam) / 2
  set c : ℂ := (α + 1 : ℂ)
  set z : ℂ := ((-(Real.sinh t ^ 2) : ℝ) : ℂ)
  have hz : ‖z‖ < 1 := by
    dsimp [z]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (sq_nonneg _)]
    exact ht
  have hz_ne1 : z ≠ 1 := fun h ↦ by rw [h, norm_one] at hz; exact lt_irrefl 1 hz
  have hz' : ‖z / (z - 1)‖ < 1 := by
    rw [Complex.norm_div_sub_one_lt_one_iff hz_ne1]
    dsimp [z]
    linarith [sq_nonneg (Real.sinh t)]
  have hpfaff := Complex.ordinaryHypergeometric_pfaff_transform a b hc hz hz'
  have h1z : 1 - z = ((Real.cosh t ^ (2 : ℝ) : ℝ) : ℂ) := by
    dsimp [z]
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, sub_neg_eq_add, Real.rpow_two]
    congr 1
    linarith [Real.cosh_sq_sub_sinh_sq t]
  have hfrac : z / (z - 1) = ((Real.tanh t ^ 2 : ℝ) : ℂ) := by
    dsimp [z]
    have hden : -(Real.sinh t ^ 2) - 1 = -(Real.cosh t ^ 2) := by
      linarith [Real.cosh_sq_sub_sinh_sq t]
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_div, hden,
      Real.tanh_eq_sinh_div_cosh, div_pow, neg_div_neg_eq]
  have hcb : c - b = ((α - β + 1 : ℂ) - Complex.I * lam) / 2 := by dsimp [b, c]; ring
  rw [hpfaff, h1z, hfrac, hcb, ofReal_rpow_cpow (Real.cosh_pos t) 2 (-a), jacobiFunction_def]
  congr 2
  dsimp [a]; ring

/-! ### 3. Reality and Strict Positivity -/

/-- Unconditional conjugation identity
$\overline{\phi_\lambda^{(\alpha, \beta)}(t)} = \phi_{-\overline{\lambda}}^{(\alpha, \beta)}(t)$
(`Basic.tex`, Proposition `\ref{prop:jf-reality-positivity}`(i)). -/
theorem jacobiFunction_conj_neg (α β : ℝ) (lam : ℂ) (t : ℝ) :
    starRingEnd ℂ (jacobiFunction α β lam t) =
      jacobiFunction α β (-starRingEnd ℂ lam) t := by
  have htanh : |Real.tanh t ^ 2| < 1 := by
    rw [abs_of_nonneg (sq_nonneg _)]; exact tanh_sq_lt_one t
  rw [jacobiFunction_def, jacobiFunction_def, map_mul, conj_ofReal_cpow (Real.cosh_pos t),
    conj_ordinaryHypergeometric_ofReal _ _ _ htanh]
  have hI : starRingEnd ℂ Complex.I = -Complex.I := Complex.conj_I
  congr 1
  · congr 1
    simp only [map_neg, map_sub, map_add, map_mul, Complex.conj_ofReal, map_one, hI]
    ring
  · congr 1
    · simp only [map_div₀, map_sub, map_add, map_mul, Complex.conj_ofReal, map_one, map_ofNat, hI]
      ring
    · simp only [map_div₀, map_sub, map_add, map_mul, Complex.conj_ofReal, map_one, map_ofNat, hI]
      ring
    · simp only [map_add, Complex.conj_ofReal, map_one]

/-- Conjugation symmetry $\overline{\phi_\lambda^{(\alpha, \beta)}(t)} =
\phi_{\overline{\lambda}}^{(\alpha, \beta)}(t)$ when $\alpha + 1 \notin -\mathbb{N}$. -/
theorem jacobiFunction_conj {α : ℝ} (hα : ∀ n : ℕ, (α + 1 : ℝ) + n ≠ 0)
    (β : ℝ) (lam : ℂ) (t : ℝ) :
    starRingEnd ℂ (jacobiFunction α β lam t) =
      jacobiFunction α β (starRingEnd ℂ lam) t := by
  rw [jacobiFunction_conj_neg, jacobiFunction_neg_param hα]

/-- Reality on the real spectral axis $\mathrm{Im}\,\lambda = 0$ when
$\alpha + 1 \notin -\mathbb{N}$ (`Basic.tex`, Proposition `\ref{prop:jf-reality-positivity}`(ii)).
-/
theorem im_jacobiFunction_eq_zero_of_im_eq_zero {α : ℝ}
    (hα : ∀ n : ℕ, (α + 1 : ℝ) + n ≠ 0) (β : ℝ) {lam : ℂ} (hlam : lam.im = 0) (t : ℝ) :
    (jacobiFunction α β lam t).im = 0 := by
  have hcl : starRingEnd ℂ lam = lam := Complex.conj_eq_iff_im.mpr hlam
  have hc := jacobiFunction_conj hα β lam t
  rw [hcl] at hc
  exact Complex.conj_eq_iff_im.mp hc

/-- Unconditional reality on the imaginary spectral axis $\mathrm{Re}\,\lambda = 0$
(`Basic.tex`, Proposition `\ref{prop:jf-reality-positivity}`(iii)). -/
theorem im_jacobiFunction_eq_zero_of_re_eq_zero (α β : ℝ) {lam : ℂ} (hlam : lam.re = 0)
    (t : ℝ) : (jacobiFunction α β lam t).im = 0 := by
  have hcl : -starRingEnd ℂ lam = lam := by
    apply Complex.ext <;> simp [hlam]
  have hc := jacobiFunction_conj_neg α β lam t
  rw [hcl] at hc
  exact Complex.conj_eq_iff_im.mp hc

private lemma one_le_ordinaryHypergeometric_real_nonneg {a b c x : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    1 ≤ ordinaryHypergeometric a b c x := by
  have hnorm : ‖x‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hx0]
  have hs := hasSum_ordinaryHypergeometric a b c hnorm
  rw [← hs.tsum_eq, hs.summable.tsum_eq_zero_add]
  have h0 : ordinaryHypergeometricCoefficient a b c 0 * x ^ 0 = 1 := by
    simp [ordinaryHypergeometricCoefficient]
  have hpc_pos : ∀ k : ℕ, 0 < (ascPochhammer ℝ k).eval c := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [ascPochhammer_succ_eval]; exact mul_pos ih (by positivity)
  have hpa_nn : ∀ {u : ℝ}, 0 ≤ u → ∀ k : ℕ, 0 ≤ (ascPochhammer ℝ k).eval u := fun hu k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [ascPochhammer_succ_eval]; exact mul_nonneg ih (by positivity)
  have htail : 0 ≤ ∑' n : ℕ, ordinaryHypergeometricCoefficient a b c (n + 1) * x ^ (n + 1) := by
    refine tsum_nonneg fun n ↦ ?_
    simp only [ordinaryHypergeometricCoefficient]
    have h1 := hpa_nn ha (n + 1)
    have h2 := hpa_nn hb (n + 1)
    have h3 := hpc_pos (n + 1)
    positivity
  linarith

/-- **Strict positivity on the imaginary spectral axis**: for $\alpha > -1/2$, $\beta > -1/2$, and
$\beta \le \alpha$, $\mathrm{Re}\,\phi_{i\eta}^{(\alpha, \beta)}(t) > 0$ for all $\eta, t \in
\mathbb{R}$ (`Basic.tex`, Proposition `\ref{prop:jf-reality-positivity}`(iv)). -/
theorem jacobiFunction_pos_of_re_eq_zero {α β : ℝ} (hα : -1 / 2 < α) (hβ : -1 / 2 < β)
    (hβα : β ≤ α) (η t : ℝ) :
    0 < (jacobiFunction α β (Complex.I * (η : ℂ)) t).re := by
  have hα_ne : ∀ n : ℕ, (α + 1 : ℝ) + n ≠ 0 := fun n ↦ by
    linarith
  suffices hnn : ∀ μ : ℝ, 0 ≤ μ → 0 < (jacobiFunction α β (Complex.I * (μ : ℂ)) t).re by
    rcases le_total 0 η with hη | hη
    · exact hnn η hη
    · rw [show Complex.I * (η : ℂ) = -(Complex.I * ((-η : ℝ) : ℂ)) by push_cast; ring,
        jacobiFunction_neg_param hα_ne]
      exact hnn (-η) (neg_nonneg.mpr hη)
  intro μ hμ
  rw [jacobiFunction_def]
  set a : ℝ := (α + β + 1 + μ) / 2
  set b : ℝ := (α - β + 1 + μ) / 2
  set c : ℝ := α + 1
  have ha_nn : 0 ≤ a := by dsimp [a]; linarith
  have hb_nn : 0 ≤ b := by dsimp [b]; linarith
  have hc_pos : 0 < c := by dsimp [c]; linarith
  have hII : Complex.I * (Complex.I * (μ : ℂ)) = -(μ : ℂ) := by
    calc Complex.I * (Complex.I * (μ : ℂ)) = (Complex.I * Complex.I) * (μ : ℂ) := by ring
      _ = -(μ : ℂ) := by rw [Complex.I_mul_I]; ring
  have hexp : -((α + β + 1 : ℂ) - Complex.I * (Complex.I * (μ : ℂ))) = ((-(2 * a) : ℝ) : ℂ) := by
    rw [hII]; dsimp [a]; push_cast; ring
  have ha' : (((α + β + 1 : ℂ) - Complex.I * (Complex.I * (μ : ℂ))) / 2) = (a : ℂ) := by
    rw [hII]; dsimp [a]; push_cast; ring
  have hb' : (((α - β + 1 : ℂ) - Complex.I * (Complex.I * (μ : ℂ))) / 2) = (b : ℂ) := by
    rw [hII]; dsimp [b]; push_cast; ring
  have hc' : (α + 1 : ℂ) = (c : ℂ) := by dsimp [c]; push_cast; rfl
  rw [hexp, ha', hb', hc', ← Complex.ofReal_cpow (Real.cosh_pos t).le,
    Complex.ordinaryHypergeometric_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_pos (Real.rpow_pos_of_pos (Real.cosh_pos t) _)
    (lt_of_lt_of_le zero_lt_one
      (one_le_ordinaryHypergeometric_real_nonneg ha_nn hb_nn hc_pos (sq_nonneg _)
        (tanh_sq_lt_one t)))

/-! ### 4. Global Smoothness, Contiguous Identities, Derivative Shift, and Jacobi ODE -/

/-- **Global smoothness** (`ContDiff ℝ n` for all `n : ℕ∞ω`, including real-analytic `ω` and
smooth `∞`) of $t \mapsto \phi_\lambda^{(\alpha, \beta)}(t)$ (`Basic.tex`, Theorem
`\ref{thm:jf-smooth-ode}`(i)). -/
theorem contDiff_jacobiFunction (α β : ℝ) (lam : ℂ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (jacobiFunction α β lam) := by
  set w : ℂ := -((α + β + 1 : ℂ) - Complex.I * lam)
  set a : ℂ := ((α + β + 1 : ℂ) - Complex.I * lam) / 2
  set b : ℂ := ((α - β + 1 : ℂ) - Complex.I * lam) / 2
  set c : ℂ := (α + 1 : ℂ)
  have hlog_cosh : ContDiff ℝ n (fun t : ℝ ↦ Real.log (Real.cosh t)) :=
    contDiff_iff_contDiffAt.mpr fun t ↦
      (Real.contDiffAt_log.mpr (Real.cosh_pos t).ne').comp t Real.contDiff_cosh.contDiffAt
  have hpow_cd : ContDiff ℝ n (fun t : ℝ ↦ (Real.cosh t : ℂ) ^ w) := by
    have heq : (fun t : ℝ ↦ (Real.cosh t : ℂ) ^ w) =
        fun t : ℝ ↦ Complex.exp (((Real.log (Real.cosh t) : ℝ) : ℂ) * w) := by
      funext t
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.cosh_pos t).ne'),
        ← Complex.ofReal_log (Real.cosh_pos t).le]
    rw [heq]
    exact Complex.contDiff_exp.comp
      ((Complex.ofRealCLM.contDiff.comp hlog_cosh).mul contDiff_const)
  have htanh_sq_cd : ContDiff ℝ n (fun t : ℝ ↦ ((Real.tanh t ^ 2 : ℝ) : ℂ)) := by
    have heq : (fun t : ℝ ↦ ((Real.tanh t ^ 2 : ℝ) : ℂ)) =
        fun t : ℝ ↦ Complex.ofRealCLM (1 - (Real.cosh t ^ 2)⁻¹) := by
      funext t
      have h1 := Real.one_sub_tanh_sq t
      rw [one_div] at h1
      dsimp only [Complex.ofRealCLM_apply]
      congr 1; linarith
    rw [heq]
    have hinv : ContDiff ℝ n (fun t : ℝ ↦ (Real.cosh t ^ 2)⁻¹) :=
      (Real.contDiff_cosh.pow 2).inv fun t ↦ pow_ne_zero 2 (Real.cosh_pos t).ne'
    exact Complex.ofRealCLM.contDiff.comp (contDiff_const.sub hinv)
  have hhg_cd : ContDiff ℝ n
      (fun t : ℝ ↦ ordinaryHypergeometric a b c ((Real.tanh t ^ 2 : ℝ) : ℂ)) := by
    refine contDiff_iff_contDiffAt.mpr fun t ↦ ?_
    have ha_hg : AnalyticAt ℂ (ordinaryHypergeometric a b c) ((Real.tanh t ^ 2 : ℝ) : ℂ) :=
      TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ a b c _
        (by simpa [Metric.mem_ball, dist_zero_right] using norm_tanh_sq_lt_one t)
    exact (ha_hg.restrictScalars (𝕜 := ℝ)).contDiffAt.comp t htanh_sq_cd.contDiffAt
  exact hpow_cd.mul hhg_cd

private lemma contiguous_deriv_shift (a b : ℂ) {c : ℂ} (hc : ∀ n : ℕ, c + n ≠ 0)
    {w : ℂ} (hw : ‖w‖ < 1) :
    a * ordinaryHypergeometric a b c w -
      (1 - w) * (a * b / c * ordinaryHypergeometric (a + 1) (b + 1) (c + 1) w) =
      a * (c - b) / c * ordinaryHypergeometric (a + 1) b (c + 1) w := by
  have hc0 : c ≠ 0 := by simpa using hc 0
  have hs0 := (hasSum_ordinaryHypergeometric a b c hw).mul_left a
  have hs1 := (hasSum_ordinaryHypergeometric (a + 1) (b + 1) (c + 1) hw).mul_left (a * b / c)
  have hs_rhs := (hasSum_ordinaryHypergeometric (a + 1) b (c + 1) hw).mul_left (a * (c - b) / c)
  let g_shift : ℕ → ℂ := fun n ↦ match n with
    | 0 => 0
    | m + 1 => (a * b / c *
        ordinaryHypergeometricCoefficient (a + 1) (b + 1) (c + 1) m * w ^ m) * w
  have hs_shift : HasSum g_shift
      (w * (a * b / c * ordinaryHypergeometric (a + 1) (b + 1) (c + 1) w)) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [range_one, sum_singleton, g_shift, sub_zero]
    exact (hs1.mul_left w).congr_fun fun m ↦ by ring
  have hs_lhs : HasSum
      (fun n : ℕ ↦ a * (ordinaryHypergeometricCoefficient a b c n * w ^ n) -
        (a * b / c * (ordinaryHypergeometricCoefficient (a + 1) (b + 1) (c + 1) n * w ^ n) -
          g_shift n))
      (a * ordinaryHypergeometric a b c w -
        (1 - w) * (a * b / c * ordinaryHypergeometric (a + 1) (b + 1) (c + 1) w)) := by
    have h := hs0.sub (hs1.sub hs_shift)
    simpa [sub_mul, one_mul] using h
  refine hs_lhs.unique (hs_rhs.congr_fun fun n ↦ ?_)
  cases n with
  | zero =>
    simp only [g_shift, ordinaryHypergeometricCoefficient, ascPochhammer_zero, eval_one,
      Nat.factorial_zero, Nat.cast_one, inv_one, mul_one, pow_zero, sub_zero]
    field_simp [hc0]
  | succ m =>
    have hcm1_ne : (ascPochhammer ℂ m).eval (c + 1) ≠ 0 := by
      rw [Ne, ascPochhammer_eval_eq_zero_iff]
      rintro ⟨k, _, hk⟩
      exact hc (k + 1) (by push_cast; linear_combination hk)
    have hcm_top : c + 1 + (m : ℂ) ≠ 0 := by
      simpa [add_assoc, add_comm (1 : ℂ)] using hc (m + 1)
    have hm1_ne : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    have hmfac_ne : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    dsimp only [g_shift, ordinaryHypergeometricCoefficient]
    rw [eval_ascPochhammer_succ_left_complex m a,
      eval_ascPochhammer_succ_left_complex m b,
      eval_ascPochhammer_succ_left_complex m c,
      ascPochhammer_succ_eval m (a + 1),
      ascPochhammer_succ_eval m (b + 1),
      ascPochhammer_succ_eval m (c + 1),
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
    field_simp [hc0, hcm1_ne, hcm_top, hm1_ne, hmfac_ne]
    ring

private lemma contiguous_kernel_shift (a b : ℂ) {c : ℂ} (hc : ∀ n : ℕ, c + n ≠ 0)
    {w : ℂ} (hw : ‖w‖ < 1) :
    (c - b * w) * ordinaryHypergeometric (a + 1) b (c + 1) w +
      w * (1 - w) *
        ((a + 1) * b / (c + 1) * ordinaryHypergeometric (a + 2) (b + 1) (c + 2) w) =
      c * ordinaryHypergeometric a b c w := by
  have hc0 : c ≠ 0 := by simpa using hc 0
  have hc1 : ∀ n : ℕ, (c + 1) + n ≠ 0 := fun n ↦ by
    simpa [add_assoc, add_comm (1 : ℂ)] using hc (n + 1)
  have hc1_0 : c + 1 ≠ 0 := by simpa using hc1 0
  let e : ℕ → ℂ := ordinaryHypergeometricCoefficient (a + 1) b (c + 1)
  have hs_e : HasSum (fun n ↦ e n * w ^ n) (ordinaryHypergeometric (a + 1) b (c + 1) w) :=
    hasSum_ordinaryHypergeometric (a + 1) b (c + 1) hw
  have hs_de : HasSum (fun n : ℕ ↦ ((n : ℂ) + 1) * e (n + 1) * w ^ n)
      ((a + 1) * b / (c + 1) * ordinaryHypergeometric (a + 2) (b + 1) (c + 2) w) := by
    refine ((hasSum_ordinaryHypergeometric (a + 2) (b + 1) (c + 2) hw).mul_left
      ((a + 1) * b / (c + 1))).congr_fun fun n ↦ ?_
    dsimp only [e, ordinaryHypergeometricCoefficient]
    rw [eval_ascPochhammer_succ_left_complex n (a + 1),
      eval_ascPochhammer_succ_left_complex n b,
      eval_ascPochhammer_succ_left_complex n (c + 1),
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hnfac : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hpc : (ascPochhammer ℂ n).eval (c + 1 + 1) ≠ 0 := by
      rw [Ne, ascPochhammer_eval_eq_zero_iff]
      rintro ⟨k, _, hk⟩
      exact hc (k + 2) (by push_cast; linear_combination hk)
    rw [show a + 1 + 1 = a + 2 by ring, show c + 1 + 1 = c + 2 by ring] at *
    field_simp [hc1_0, hn1, hnfac, hpc]
  let g1 : ℕ → ℂ := fun n ↦ match n with
    | 0 => 0
    | m + 1 => ((m : ℂ) + 1) * e (m + 1) * w ^ (m + 1)
  have hs_wde : HasSum g1
      (w * ((a + 1) * b / (c + 1) * ordinaryHypergeometric (a + 2) (b + 1) (c + 2) w)) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [range_one, sum_singleton, g1, sub_zero]
    exact (hs_de.mul_left w).congr_fun fun m ↦ by rw [pow_succ]; ring
  let g2 : ℕ → ℂ := fun n ↦ match n with
    | 0 => 0
    | m + 1 => (b + m) * e m * w ^ (m + 1)
  have hs_bw : HasSum g2
      (b * w * ordinaryHypergeometric (a + 1) b (c + 1) w +
        w ^ 2 * ((a + 1) * b / (c + 1) *
          ordinaryHypergeometric (a + 2) (b + 1) (c + 2) w)) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [range_one, sum_singleton, g2, sub_zero]
    have hb_part : HasSum (fun m : ℕ ↦ b * e m * w ^ (m + 1))
        (b * w * ordinaryHypergeometric (a + 1) b (c + 1) w) :=
      (hs_e.mul_left (b * w)).congr_fun fun m ↦ by rw [pow_succ]; ring
    have hw_part : HasSum (fun m : ℕ ↦ (m : ℂ) * e m * w ^ (m + 1))
        (w ^ 2 * ((a + 1) * b / (c + 1) *
          ordinaryHypergeometric (a + 2) (b + 1) (c + 2) w)) := by
      have hw1 : HasSum (fun n ↦ w * g1 n)
          (w ^ 2 * ((a + 1) * b / (c + 1) *
            ordinaryHypergeometric (a + 2) (b + 1) (c + 2) w)) := by
        rw [sq, mul_assoc]
        exact hs_wde.mul_left w
      refine hw1.congr_fun fun m ↦ ?_
      cases m with
      | zero => simp [g1]
      | succ k => dsimp only [g1]; push_cast; rw [pow_succ]; ring
    exact (hb_part.add hw_part).congr_fun fun m ↦ by ring
  have hs_lhs : HasSum (fun n : ℕ ↦ c * (e n * w ^ n) + g1 n - g2 n)
      ((c - b * w) * ordinaryHypergeometric (a + 1) b (c + 1) w +
        w * (1 - w) *
          ((a + 1) * b / (c + 1) * ordinaryHypergeometric (a + 2) (b + 1) (c + 2) w)) := by
    have h := ((hs_e.mul_left c).add hs_wde).sub hs_bw
    have hsum_eq :
        c * ordinaryHypergeometric (a + 1) b (c + 1) w +
          w * ((a + 1) * b / (c + 1) * ordinaryHypergeometric (a + 2) (b + 1) (c + 2) w) -
          (b * w * ordinaryHypergeometric (a + 1) b (c + 1) w +
            w ^ 2 * ((a + 1) * b / (c + 1) *
              ordinaryHypergeometric (a + 2) (b + 1) (c + 2) w)) =
        (c - b * w) * ordinaryHypergeometric (a + 1) b (c + 1) w +
          w * (1 - w) *
            ((a + 1) * b / (c + 1) * ordinaryHypergeometric (a + 2) (b + 1) (c + 2) w) := by ring
    rwa [hsum_eq] at h
  have hs_rhs := (hasSum_ordinaryHypergeometric a b c hw).mul_left c
  refine hs_lhs.unique (hs_rhs.congr_fun fun n ↦ ?_)
  cases n with
  | zero =>
    simp [e, g1, g2, ordinaryHypergeometricCoefficient]
  | succ m =>
    have hm1_ne : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    have hmfac_ne : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have hcm1_ne : (ascPochhammer ℂ m).eval (c + 1) ≠ 0 := by
      rw [Ne, ascPochhammer_eval_eq_zero_iff]
      rintro ⟨k, _, hk⟩
      exact hc (k + 1) (by push_cast; linear_combination hk)
    have hcm_top : c + 1 + (m : ℂ) ≠ 0 := by
      simpa [add_assoc, add_comm (1 : ℂ)] using hc (m + 1)
    dsimp only [e, g1, g2, ordinaryHypergeometricCoefficient]
    rw [ascPochhammer_succ_eval m (a + 1),
      ascPochhammer_succ_eval m b,
      ascPochhammer_succ_eval m (c + 1),
      eval_ascPochhammer_succ_left_complex m a,
      eval_ascPochhammer_succ_left_complex m c,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp [hc0, hm1_ne, hmfac_ne, hcm1_ne, hcm_top]
    ring

private lemma hasDerivAt_ofReal_cosh_cpow (s : ℂ) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (Real.cosh u : ℂ) ^ s)
      (s * (Real.tanh t : ℂ) * (Real.cosh t : ℂ) ^ s) t := by
  have heq : (fun u : ℝ ↦ (Real.cosh u : ℂ) ^ s) =
      fun u : ℝ ↦ Complex.exp (((Real.log (Real.cosh u) : ℝ) : ℂ) * s) := by
    funext u
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.cosh_pos u).ne'),
      ← Complex.ofReal_log (Real.cosh_pos u).le]
  rw [heq]
  have hd_log : HasDerivAt (fun u : ℝ ↦ Real.log (Real.cosh u)) (Real.tanh t) t := by
    have h := (Real.hasDerivAt_cosh t).log (Real.cosh_pos t).ne'
    exact h.congr_deriv (by rw [Real.tanh_eq_sinh_div_cosh])
  have hd_inner : HasDerivAt (fun u : ℝ ↦ ((Real.log (Real.cosh u) : ℝ) : ℂ) * s)
      ((Real.tanh t : ℂ) * s) t := by
    have hc : HasDerivAt (fun u : ℝ ↦ ((Real.log (Real.cosh u) : ℝ) : ℂ)) (Real.tanh t : ℂ) t :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hd_log).congr_deriv (by simp)
    exact (hc.mul_const s)
  have hexp := (Complex.hasDerivAt_exp (((Real.log (Real.cosh t) : ℝ) : ℂ) * s)).comp t hd_inner
  refine hexp.congr_deriv ?_
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.cosh_pos t).ne'),
    ← Complex.ofReal_log (Real.cosh_pos t).le]
  ring

private lemma hasDerivAt_ofReal_tanh_sq (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ ((Real.tanh u ^ 2 : ℝ) : ℂ))
      ((2 * Real.tanh t / Real.cosh t ^ 2 : ℝ) : ℂ) t := by
  have hd_tanh : HasDerivAt Real.tanh (1 / Real.cosh t ^ 2) t := by
    have heq : Real.tanh = fun u : ℝ ↦ Real.sinh u / Real.cosh u :=
      funext Real.tanh_eq_sinh_div_cosh
    rw [heq]
    have h := (Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) (Real.cosh_pos t).ne'
    exact h.congr_deriv (by rw [← sq, ← sq, Real.cosh_sq_sub_sinh_sq])
  have hd_sq : HasDerivAt (fun u : ℝ ↦ Real.tanh u ^ 2)
      (2 * Real.tanh t / Real.cosh t ^ 2) t :=
    (hd_tanh.pow 2).congr_deriv (by ring)
  exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hd_sq).congr_deriv (by simp)

/-- **First-derivative parameter shift** (`Basic.tex`, Theorem `\ref{thm:jf-smooth-ode}`(ii)):
$(\phi_\lambda^{(\alpha, \beta)})'(t) =
-\frac{(\alpha + \beta + 1)^2 + \lambda^2}{2(\alpha + 1)} \sinh t \cosh t\,
\phi_\lambda^{(\alpha + 1, \beta + 1)}(t)$. -/
theorem hasDerivAt_jacobiFunction {α : ℝ} (hα : ∀ n : ℕ, (α + 1 : ℝ) + n ≠ 0)
    (β : ℝ) (lam : ℂ) (t : ℝ) :
    HasDerivAt (jacobiFunction α β lam)
      (-(((α + β + 1 : ℂ) ^ 2 + lam ^ 2) / (2 * (α + 1 : ℂ))) *
        ((Real.sinh t * Real.cosh t : ℝ) : ℂ) *
        jacobiFunction (α + 1) (β + 1) lam t) t := by
  have hc : ∀ n : ℕ, (α + 1 : ℂ) + n ≠ 0 := fun n ↦ by exact_mod_cast hα n
  have hc0 : (α + 1 : ℂ) ≠ 0 := by simpa using hc 0
  set a : ℂ := ((α + β + 1 : ℂ) - Complex.I * lam) / 2
  set b : ℂ := ((α - β + 1 : ℂ) - Complex.I * lam) / 2
  set c : ℂ := (α + 1 : ℂ)
  set w : ℂ := ((Real.tanh t ^ 2 : ℝ) : ℂ)
  have hpow : HasDerivAt (fun u : ℝ ↦ (Real.cosh u : ℂ) ^ (-((α + β + 1 : ℂ) - Complex.I * lam)))
      ((-2 * a) * (Real.tanh t : ℂ) *
        (Real.cosh t : ℂ) ^ (-((α + β + 1 : ℂ) - Complex.I * lam))) t := by
    have h2a : -((α + β + 1 : ℂ) - Complex.I * lam) = -2 * a := by dsimp [a]; ring
    rw [h2a]
    exact hasDerivAt_ofReal_cosh_cpow (-2 * a) t
  have hhg_at := hasDerivAt_ordinaryHypergeometric a b hc (norm_tanh_sq_lt_one t)
  have hhg_comp : HasDerivAt
      (fun u : ℝ ↦ ordinaryHypergeometric a b c ((Real.tanh u ^ 2 : ℝ) : ℂ))
      ((a * b / c * ordinaryHypergeometric (a + 1) (b + 1) (c + 1) w) *
        ((2 * Real.tanh t / Real.cosh t ^ 2 : ℝ) : ℂ)) t :=
    hhg_at.comp t (hasDerivAt_ofReal_tanh_sq t)
  have hprod := hpow.mul hhg_comp
  refine hprod.congr_deriv ?_
  have hch_ne : (Real.cosh t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.cosh_pos t).ne'
  have h1w : 1 - w = ((Real.cosh t : ℂ) ^ (2 : ℕ))⁻¹ := by
    dsimp [w]
    have h1 := Real.one_sub_tanh_sq t
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, h1, one_div, Complex.ofReal_inv,
      Complex.ofReal_pow]
  have hcpow_shift :
      (Real.cosh t : ℂ) ^ (-((((α + 1 : ℝ) : ℂ) + ((β + 1 : ℝ) : ℂ) + 1) - Complex.I * lam)) =
        (Real.cosh t : ℂ) ^ (-((α + β + 1 : ℂ) - Complex.I * lam)) *
          ((Real.cosh t : ℂ) ^ (2 : ℕ))⁻¹ := by
    have hinv : ((Real.cosh t : ℂ) ^ (2 : ℕ))⁻¹ = (Real.cosh t : ℂ) ^ (-2 : ℂ) := by
      rw [← Complex.cpow_natCast, ← Complex.cpow_neg]; norm_num
    rw [hinv, ofReal_cpow_mul (Real.cosh_pos t)]
    congr 1; push_cast; ring
  have htanh_eq : (Real.tanh t : ℂ) =
      ((Real.sinh t * Real.cosh t : ℝ) : ℂ) * ((Real.cosh t : ℂ) ^ (2 : ℕ))⁻¹ := by
    rw [Real.tanh_eq_sinh_div_cosh, Complex.ofReal_div, Complex.ofReal_mul]
    field_simp [hch_ne]
  have hw_deriv : ((2 * Real.tanh t / Real.cosh t ^ 2 : ℝ) : ℂ) =
      2 * ((Real.sinh t * Real.cosh t : ℝ) : ℂ) *
        ((Real.cosh t : ℂ) ^ (2 : ℕ))⁻¹ * (1 - w) := by
    rw [h1w, Real.tanh_eq_sinh_div_cosh, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_ofNat, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_mul]
    field_simp [hch_ne]
  have hcontig := contiguous_deriv_shift a b hc (norm_tanh_sq_lt_one t)
  have ha1 : (((((α + 1 : ℝ) : ℂ) + ((β + 1 : ℝ) : ℂ) + 1) - Complex.I * lam) / 2) = a + 1 := by
    dsimp [a]; push_cast; ring
  have hb1 : (((((α + 1 : ℝ) : ℂ) - ((β + 1 : ℝ) : ℂ) + 1) - Complex.I * lam) / 2) = b := by
    dsimp [b]; push_cast; ring
  have hc1 : (((α + 1 : ℝ) : ℂ) + 1) = c + 1 := by dsimp [c]; push_cast; ring
  have hacb : a * (c - b) = ((α + β + 1 : ℂ) ^ 2 + lam ^ 2) / 4 := by
    dsimp [a, b, c]
    calc (((α + β + 1 : ℂ) - Complex.I * lam) / 2) *
          ((α + 1 : ℂ) - ((α - β + 1 : ℂ) - Complex.I * lam) / 2)
        = ((α + β + 1 : ℂ) ^ 2 - (Complex.I * Complex.I) * lam ^ 2) / 4 := by ring
      _ = ((α + β + 1 : ℂ) ^ 2 + lam ^ 2) / 4 := by rw [Complex.I_mul_I]; ring
  rw [jacobiFunction_def (α + 1) (β + 1) lam t, ha1, hb1, hc1, hcpow_shift, htanh_eq, hw_deriv]
  set P := (Real.cosh t : ℂ) ^ (-((α + β + 1 : ℂ) - Complex.I * lam))
  set Q := ((Real.cosh t : ℂ) ^ (2 : ℕ))⁻¹
  set S := ((Real.sinh t * Real.cosh t : ℝ) : ℂ)
  calc -2 * a * (S * Q) * P * ordinaryHypergeometric a b c w +
        P * (a * b / c * ordinaryHypergeometric (a + 1) (b + 1) (c + 1) w *
          (2 * S * Q * (1 - w)))
      = -2 * S * P * Q *
          (a * ordinaryHypergeometric a b c w -
            (1 - w) * (a * b / c * ordinaryHypergeometric (a + 1) (b + 1) (c + 1) w)) := by ring
    _ = -2 * S * P * Q * (a * (c - b) / c * ordinaryHypergeometric (a + 1) b (c + 1) w) := by
        rw [hcontig]
    _ = -(((α + β + 1 : ℂ) ^ 2 + lam ^ 2) / (2 * c)) * S *
          (P * Q * ordinaryHypergeometric (a + 1) b (c + 1) w) := by
        rw [hacb]; field_simp [hc0]; ring

private lemma jacobi_shifted_step {α : ℝ} (hα : ∀ n : ℕ, (α + 1 : ℝ) + n ≠ 0)
    (β : ℝ) (lam : ℂ) (t : ℝ) :
    ((Real.sinh t * Real.cosh t : ℝ) : ℂ) * deriv (jacobiFunction (α + 1) (β + 1) lam) t +
      (((2 * α + 2 : ℝ) * Real.cosh t ^ 2 + (2 * β + 2 : ℝ) * Real.sinh t ^ 2 : ℝ) : ℂ) *
        jacobiFunction (α + 1) (β + 1) lam t =
      (2 * (α + 1 : ℂ)) * jacobiFunction α β lam t := by
  have hc : ∀ n : ℕ, (α + 1 : ℂ) + n ≠ 0 := fun n ↦ by exact_mod_cast hα n
  have hc1 : ∀ n : ℕ, (α + 1 + 1 : ℂ) + n ≠ 0 := fun n ↦ by
    simpa [add_assoc, add_comm (1 : ℂ)] using hc (n + 1)
  set a : ℂ := ((α + β + 1 : ℂ) - Complex.I * lam) / 2
  set b : ℂ := ((α - β + 1 : ℂ) - Complex.I * lam) / 2
  set c : ℂ := (α + 1 : ℂ)
  set w : ℂ := ((Real.tanh t ^ 2 : ℝ) : ℂ)
  have hd_shift : HasDerivAt (jacobiFunction (α + 1) (β + 1) lam)
      ((-2 * (a + 1)) * (Real.tanh t : ℂ) *
        (Real.cosh t : ℂ) ^ (-2 * (a + 1)) *
        ordinaryHypergeometric (a + 1) b (c + 1) w +
        (Real.cosh t : ℂ) ^ (-2 * (a + 1)) *
          (((a + 1) * b / (c + 1) * ordinaryHypergeometric (a + 2) (b + 1) (c + 2) w) *
            ((2 * Real.tanh t / Real.cosh t ^ 2 : ℝ) : ℂ))) t := by
    have hfun : jacobiFunction (α + 1) (β + 1) lam =
        fun u : ℝ ↦ (Real.cosh u : ℂ) ^ (-2 * (a + 1)) *
          ordinaryHypergeometric (a + 1) b (c + 1) ((Real.tanh u ^ 2 : ℝ) : ℂ) := by
      funext u
      rw [jacobiFunction_def]
      congr 2
      · dsimp [a]; push_cast; ring
      · dsimp [a]; push_cast; ring
      · dsimp [b]; push_cast; ring
      · dsimp [c]; push_cast; ring
    rw [hfun]
    have hp := hasDerivAt_ofReal_cosh_cpow (-2 * (a + 1)) t
    have hhg : HasDerivAt
        (fun u : ℝ ↦ ordinaryHypergeometric (a + 1) b (c + 1) ((Real.tanh u ^ 2 : ℝ) : ℂ))
        (((a + 1) * b / (c + 1) * ordinaryHypergeometric (a + 2) (b + 1) (c + 2) w) *
          ((2 * Real.tanh t / Real.cosh t ^ 2 : ℝ) : ℂ)) t := by
      have h1 := (hasDerivAt_ordinaryHypergeometric (a + 1) b (by simpa [c] using hc1)
        (norm_tanh_sq_lt_one t)).comp t (hasDerivAt_ofReal_tanh_sq t)
      dsimp only [c, w]
      simpa only [Function.comp_def, show a + 1 + 1 = a + 2 by ring,
        show (α : ℂ) + 1 + 1 + 1 = (α : ℂ) + 1 + 2 by ring] using h1
    exact hp.mul hhg
  rw [hd_shift.deriv, jacobiFunction_def (α + 1) (β + 1) lam t, jacobiFunction_def α β lam t]
  have ha1 : (((((α + 1 : ℝ) : ℂ) + ((β + 1 : ℝ) : ℂ) + 1) - Complex.I * lam) / 2) = a + 1 := by
    dsimp [a]; push_cast; ring
  have hb1 : (((((α + 1 : ℝ) : ℂ) - ((β + 1 : ℝ) : ℂ) + 1) - Complex.I * lam) / 2) = b := by
    dsimp [b]; push_cast; ring
  have hc1' : (((α + 1 : ℝ) : ℂ) + 1) = c + 1 := by dsimp [c]; push_cast; ring
  have hexp1 : -((((α + 1 : ℝ) : ℂ) + ((β + 1 : ℝ) : ℂ) + 1) - Complex.I * lam) =
      -2 * (a + 1) := by
    dsimp [a]; push_cast; ring
  have hexp0 : -((α + β + 1 : ℂ) - Complex.I * lam) = -2 * a := by dsimp [a]; ring
  rw [ha1, hb1, hc1', hexp1, hexp0]
  have hcpow_split :
      (Real.cosh t : ℂ) ^ (-2 * (a + 1)) =
        (Real.cosh t : ℂ) ^ (-2 * a) * ((Real.cosh t : ℂ) ^ (2 : ℕ))⁻¹ := by
    have hinv : ((Real.cosh t : ℂ) ^ (2 : ℕ))⁻¹ = (Real.cosh t : ℂ) ^ (-2 : ℂ) := by
      rw [← Complex.cpow_natCast, ← Complex.cpow_neg]; norm_num
    rw [hinv, ofReal_cpow_mul (Real.cosh_pos t)]
    congr 1; ring
  have hch_ne : (Real.cosh t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.cosh_pos t).ne'
  have hsh_tanh : ((Real.sinh t * Real.cosh t : ℝ) : ℂ) * (Real.tanh t : ℂ) =
      ((Real.sinh t ^ 2 : ℝ) : ℂ) := by
    rw [Real.tanh_eq_sinh_div_cosh, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow]
    field_simp [hch_ne]
  have hsh_w' : ((Real.sinh t * Real.cosh t : ℝ) : ℂ) *
      ((2 * Real.tanh t / Real.cosh t ^ 2 : ℝ) : ℂ) * ((Real.cosh t : ℂ) ^ (2 : ℕ))⁻¹ =
      2 * w * (1 - w) := by
    dsimp [w]
    have h1 := Real.one_sub_tanh_sq t
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, h1, Real.tanh_eq_sinh_div_cosh]
    push_cast
    field_simp [hch_ne]
  have hcoeff_comb :
      ((-2 * (a + 1)) * ((Real.sinh t ^ 2 : ℝ) : ℂ) +
          (((2 * α + 2 : ℝ) * Real.cosh t ^ 2 + (2 * β + 2 : ℝ) * Real.sinh t ^ 2 : ℝ) : ℂ)) *
        ((Real.cosh t : ℂ) ^ (2 : ℕ))⁻¹ =
      2 * (c - b * w) := by
    dsimp [a, b, c, w]
    rw [Real.tanh_eq_sinh_div_cosh]
    have hcs : Complex.cosh (t : ℂ) ^ 2 - Complex.sinh (t : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cosh_sq_sub_sinh_sq t
    have hch_c : Complex.cosh (t : ℂ) ≠ 0 := by simpa using hch_ne
    push_cast
    field_simp [hch_c]
    rw [show Complex.cosh (t : ℂ) ^ 2 = 1 + Complex.sinh (t : ℂ) ^ 2 by linear_combination hcs]
    ring
  have hcontig := contiguous_kernel_shift a b hc (norm_tanh_sq_lt_one t)
  rw [hcpow_split]
  set P := (Real.cosh t : ℂ) ^ (-2 * a)
  set Q := ((Real.cosh t : ℂ) ^ (2 : ℕ))⁻¹
  set F1 := ordinaryHypergeometric (a + 1) b (c + 1) w
  set F2 := (a + 1) * b / (c + 1) * ordinaryHypergeometric (a + 2) (b + 1) (c + 2) w
  calc ((Real.sinh t * Real.cosh t : ℝ) : ℂ) *
          (-2 * (a + 1) * (Real.tanh t : ℂ) * (P * Q) * F1 +
            P * Q * (F2 * ((2 * Real.tanh t / Real.cosh t ^ 2 : ℝ) : ℂ))) +
        (((2 * α + 2 : ℝ) * Real.cosh t ^ 2 + (2 * β + 2 : ℝ) * Real.sinh t ^ 2 : ℝ) : ℂ) *
          (P * Q * F1)
      = P * (((-2 * (a + 1)) * (((Real.sinh t * Real.cosh t : ℝ) : ℂ) * (Real.tanh t : ℂ)) +
            (((2 * α + 2 : ℝ) * Real.cosh t ^ 2 + (2 * β + 2 : ℝ) * Real.sinh t ^ 2 : ℝ) : ℂ)) *
          Q * F1 +
          (((Real.sinh t * Real.cosh t : ℝ) : ℂ) *
            ((2 * Real.tanh t / Real.cosh t ^ 2 : ℝ) : ℂ) * Q) * F2) := by ring
    _ = P * (2 * (c - b * w) * F1 + 2 * w * (1 - w) * F2) := by
        rw [hsh_tanh, hcoeff_comb, hsh_w']
    _ = 2 * P * ((c - b * w) * F1 + w * (1 - w) * F2) := by ring
    _ = 2 * c * (P * ordinaryHypergeometric a b c w) := by rw [hcontig]; ring

/-- **Second-order Jacobi differential equation** (`Basic.tex`, Theorem `\ref{thm:jf-smooth-ode}`
(iii)):
$\sinh t \cosh t (\phi_\lambda^{(\alpha, \beta)})''(t) +
((2\alpha + 1)\cosh^2 t + (2\beta + 1)\sinh^2 t)(\phi_\lambda^{(\alpha, \beta)})'(t) +
((\alpha + \beta + 1)^2 + \lambda^2)\sinh t \cosh t\,\phi_\lambda^{(\alpha, \beta)}(t) = 0$. -/
theorem jacobiFunction_ode {α : ℝ} (hα : ∀ n : ℕ, (α + 1 : ℝ) + n ≠ 0)
    (β : ℝ) (lam : ℂ) (t : ℝ) :
    ((Real.sinh t * Real.cosh t : ℝ) : ℂ) * deriv (deriv (jacobiFunction α β lam)) t +
      (((2 * α + 1 : ℂ) * ((Real.cosh t ^ 2 : ℝ) : ℂ) +
          (2 * β + 1 : ℂ) * ((Real.sinh t ^ 2 : ℝ) : ℂ)) *
        deriv (jacobiFunction α β lam) t) +
      ((α + β + 1 : ℂ) ^ 2 + lam ^ 2) * ((Real.sinh t * Real.cosh t : ℝ) : ℂ) *
        jacobiFunction α β lam t = 0 := by
  have hc0 : (α + 1 : ℂ) ≠ 0 := by exact_mod_cast (by simpa using hα 0 : α + 1 ≠ 0)
  set κ : ℂ := -(((α + β + 1 : ℂ) ^ 2 + lam ^ 2) / (2 * (α + 1 : ℂ)))
  have hd_fn : deriv (jacobiFunction α β lam) =
      fun u : ℝ ↦ κ * ((Real.sinh u * Real.cosh u : ℝ) : ℂ) *
        jacobiFunction (α + 1) (β + 1) lam u :=
    funext fun u ↦ (hasDerivAt_jacobiFunction hα β lam u).deriv
  have hd_sc : HasDerivAt (fun u : ℝ ↦ ((Real.sinh u * Real.cosh u : ℝ) : ℂ))
      ((Real.cosh t ^ 2 + Real.sinh t ^ 2 : ℝ) : ℂ) t := by
    have h := (Real.hasDerivAt_sinh t).mul (Real.hasDerivAt_cosh t)
    have h' : HasDerivAt (fun u : ℝ ↦ Real.sinh u * Real.cosh u)
        (Real.cosh t ^ 2 + Real.sinh t ^ 2) t := h.congr_deriv (by ring)
    exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t h').congr_deriv (by simp)
  have hd_j1 : HasDerivAt (jacobiFunction (α + 1) (β + 1) lam)
      (deriv (jacobiFunction (α + 1) (β + 1) lam) t) t :=
    ((contDiff_jacobiFunction (α + 1) (β + 1) lam (n := 1)).differentiable
      one_ne_zero t).hasDerivAt
  have hd2 : deriv (deriv (jacobiFunction α β lam)) t =
      κ * (((Real.cosh t ^ 2 + Real.sinh t ^ 2 : ℝ) : ℂ) *
        jacobiFunction (α + 1) (β + 1) lam t +
        ((Real.sinh t * Real.cosh t : ℝ) : ℂ) *
          deriv (jacobiFunction (α + 1) (β + 1) lam) t) := by
    rw [hd_fn]
    have hp := (hd_sc.mul hd_j1).const_mul κ
    exact (hp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by dsimp; ring)).deriv
  have hd1_t : deriv (jacobiFunction α β lam) t =
      κ * ((Real.sinh t * Real.cosh t : ℝ) : ℂ) * jacobiFunction (α + 1) (β + 1) lam t :=
    congrFun hd_fn t
  have hstep := jacobi_shifted_step hα β lam t
  rw [hd2, hd1_t]
  have hcomb :
      ((Real.sinh t * Real.cosh t : ℝ) : ℂ) *
        (κ * (((Real.cosh t ^ 2 + Real.sinh t ^ 2 : ℝ) : ℂ) *
          jacobiFunction (α + 1) (β + 1) lam t +
          ((Real.sinh t * Real.cosh t : ℝ) : ℂ) *
            deriv (jacobiFunction (α + 1) (β + 1) lam) t)) +
        (((2 * α + 1 : ℂ) * ((Real.cosh t ^ 2 : ℝ) : ℂ) +
            (2 * β + 1 : ℂ) * ((Real.sinh t ^ 2 : ℝ) : ℂ)) *
          (κ * ((Real.sinh t * Real.cosh t : ℝ) : ℂ) *
            jacobiFunction (α + 1) (β + 1) lam t)) =
      κ * ((Real.sinh t * Real.cosh t : ℝ) : ℂ) *
        (((Real.sinh t * Real.cosh t : ℝ) : ℂ) * deriv (jacobiFunction (α + 1) (β + 1) lam) t +
          (((2 * α + 2 : ℝ) * Real.cosh t ^ 2 + (2 * β + 2 : ℝ) * Real.sinh t ^ 2 : ℝ) : ℂ) *
            jacobiFunction (α + 1) (β + 1) lam t) := by
    push_cast; ring
  rw [hcomb, hstep]
  dsimp [κ]
  field_simp [hc0]
  ring

/-- Divided $\coth / \tanh$ form of the Jacobi differential equation for $t \ne 0$
(`Basic.tex`, Theorem `\ref{thm:jf-smooth-ode}`(iii)). -/
theorem jacobiFunction_ode_of_ne_zero {α : ℝ} (hα : ∀ n : ℕ, (α + 1 : ℝ) + n ≠ 0)
    (β : ℝ) (lam : ℂ) {t : ℝ} (ht : t ≠ 0) :
    deriv (deriv (jacobiFunction α β lam)) t +
      (((2 * α + 1 : ℂ) * ((Real.cosh t / Real.sinh t : ℝ) : ℂ) +
          (2 * β + 1 : ℂ) * (Real.tanh t : ℂ)) *
        deriv (jacobiFunction α β lam) t) +
      ((α + β + 1 : ℂ) ^ 2 + lam ^ 2) * jacobiFunction α β lam t = 0 := by
  have hsh_ne : (Real.sinh t : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sinh_ne_zero.mpr ht)
  have hch_ne : (Real.cosh t : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.cosh_pos t).ne'
  have hode := jacobiFunction_ode hα β lam t
  rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_pow] at hode
  rw [Real.tanh_eq_sinh_div_cosh, Complex.ofReal_div, Complex.ofReal_div]
  have hmul :
      ((Real.sinh t : ℂ) * (Real.cosh t : ℂ)) *
        (deriv (deriv (jacobiFunction α β lam)) t +
          (((2 * α + 1 : ℂ) * ((Real.cosh t : ℂ) / (Real.sinh t : ℂ)) +
              (2 * β + 1 : ℂ) * ((Real.sinh t : ℂ) / (Real.cosh t : ℂ))) *
            deriv (jacobiFunction α β lam) t) +
          ((α + β + 1 : ℂ) ^ 2 + lam ^ 2) * jacobiFunction α β lam t) = 0 := by
    have heq :
        ((Real.sinh t : ℂ) * (Real.cosh t : ℂ)) *
          (deriv (deriv (jacobiFunction α β lam)) t +
            (((2 * α + 1 : ℂ) * ((Real.cosh t : ℂ) / (Real.sinh t : ℂ)) +
                (2 * β + 1 : ℂ) * ((Real.sinh t : ℂ) / (Real.cosh t : ℂ))) *
              deriv (jacobiFunction α β lam) t) +
            ((α + β + 1 : ℂ) ^ 2 + lam ^ 2) * jacobiFunction α β lam t) =
        ((Real.sinh t : ℂ) * (Real.cosh t : ℂ)) * deriv (deriv (jacobiFunction α β lam)) t +
          (((2 * α + 1 : ℂ) * (Real.cosh t : ℂ) ^ 2 +
              (2 * β + 1 : ℂ) * (Real.sinh t : ℂ) ^ 2) *
            deriv (jacobiFunction α β lam) t) +
          ((α + β + 1 : ℂ) ^ 2 + lam ^ 2) * ((Real.sinh t : ℂ) * (Real.cosh t : ℂ)) *
            jacobiFunction α β lam t := by
      field_simp [hsh_ne, hch_ne]
    rw [heq]; exact hode
  exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hsh_ne hch_ne)

/-! ### 5. Peyerimhoff–Samiou Kernel Derivative and Definite Integral -/

/-- **Peyerimhoff–Samiou kernel derivative** (`Basic.tex`, Theorem `\ref{thm:jf-peyerimhoff-samiou}`
(i)): for $\alpha > -1$ and $t > 0$,
$\frac{\mathrm{d}}{\mathrm{d}t}\bigl[(\sinh t)^{2\alpha + 2}(\cosh t)^{2\beta + 2}
\phi_\lambda^{(\alpha + 1, \beta + 1)}(t)\bigr] =
2(\alpha + 1)(\sinh t)^{2\alpha + 1}(\cosh t)^{2\beta + 1}\phi_\lambda^{(\alpha, \beta)}(t)$. -/
theorem hasDerivAt_jacobiIntegralKernel {α : ℝ} (hα : -1 < α) (β : ℝ) (lam : ℂ)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt
      (fun u : ℝ ↦
        ((Real.sinh u ^ (2 * α + 2) * Real.cosh u ^ (2 * β + 2) : ℝ) : ℂ) *
          jacobiFunction (α + 1) (β + 1) lam u)
      ((2 * (α + 1 : ℂ)) *
        ((Real.sinh t ^ (2 * α + 1) * Real.cosh t ^ (2 * β + 1) : ℝ) : ℂ) *
        jacobiFunction α β lam t) t := by
  have hα_ne : ∀ n : ℕ, (α + 1 : ℝ) + n ≠ 0 := fun n ↦ by
    linarith
  have hsh_pos : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht
  have hch_pos : 0 < Real.cosh t := Real.cosh_pos t
  have hd_sh : HasDerivAt (fun u : ℝ ↦ Real.sinh u ^ (2 * α + 2))
      ((2 * α + 2) * Real.sinh t ^ (2 * α + 1) * Real.cosh t) t := by
    have h := ((Real.hasDerivAt_rpow_const (p := 2 * α + 2) (Or.inl hsh_pos.ne')).comp t
      (Real.hasDerivAt_sinh t))
    exact h.congr_deriv (by rw [show 2 * α + 2 - 1 = 2 * α + 1 by ring])
  have hd_ch : HasDerivAt (fun u : ℝ ↦ Real.cosh u ^ (2 * β + 2))
      ((2 * β + 2) * Real.cosh t ^ (2 * β + 1) * Real.sinh t) t := by
    have h := ((Real.hasDerivAt_rpow_const (p := 2 * β + 2) (Or.inl hch_pos.ne')).comp t
      (Real.hasDerivAt_cosh t))
    exact h.congr_deriv (by rw [show 2 * β + 2 - 1 = 2 * β + 1 by ring])
  have hd_w : HasDerivAt
      (fun u : ℝ ↦ ((Real.sinh u ^ (2 * α + 2) * Real.cosh u ^ (2 * β + 2) : ℝ) : ℂ))
      ((((2 * α + 2) * Real.sinh t ^ (2 * α + 1) * Real.cosh t * Real.cosh t ^ (2 * β + 2) +
        Real.sinh t ^ (2 * α + 2) * ((2 * β + 2) * Real.cosh t ^ (2 * β + 1) * Real.sinh t) :
          ℝ) : ℂ)) t :=
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hd_sh.mul hd_ch)).congr_deriv (by simp)
  have hd_j : HasDerivAt (jacobiFunction (α + 1) (β + 1) lam)
      (deriv (jacobiFunction (α + 1) (β + 1) lam) t) t :=
    ((contDiff_jacobiFunction (α + 1) (β + 1) lam (n := 1)).differentiable
      one_ne_zero t).hasDerivAt
  refine (hd_w.mul hd_j).congr_deriv ?_
  have hsh_split : Real.sinh t ^ (2 * α + 2) = Real.sinh t ^ (2 * α + 1) * Real.sinh t := by
    rw [show 2 * α + 2 = (2 * α + 1) + 1 by ring, Real.rpow_add hsh_pos, Real.rpow_one]
  have hch_split : Real.cosh t ^ (2 * β + 2) = Real.cosh t ^ (2 * β + 1) * Real.cosh t := by
    rw [show 2 * β + 2 = (2 * β + 1) + 1 by ring, Real.rpow_add hch_pos, Real.rpow_one]
  have hstep := jacobi_shifted_step hα_ne β lam t
  rw [hsh_split, hch_split]
  set W : ℂ := ((Real.sinh t ^ (2 * α + 1) * Real.cosh t ^ (2 * β + 1) : ℝ) : ℂ)
  calc ((((2 * α + 2) * Real.sinh t ^ (2 * α + 1) * Real.cosh t *
            (Real.cosh t ^ (2 * β + 1) * Real.cosh t) +
          Real.sinh t ^ (2 * α + 1) * Real.sinh t *
            ((2 * β + 2) * Real.cosh t ^ (2 * β + 1) * Real.sinh t) : ℝ) : ℂ) *
        jacobiFunction (α + 1) (β + 1) lam t +
        ((Real.sinh t ^ (2 * α + 1) * Real.sinh t *
            (Real.cosh t ^ (2 * β + 1) * Real.cosh t) : ℝ) : ℂ) *
          deriv (jacobiFunction (α + 1) (β + 1) lam) t)
      = W * (((Real.sinh t * Real.cosh t : ℝ) : ℂ) *
          deriv (jacobiFunction (α + 1) (β + 1) lam) t +
          (((2 * α + 2 : ℝ) * Real.cosh t ^ 2 + (2 * β + 2 : ℝ) * Real.sinh t ^ 2 : ℝ) : ℂ) *
            jacobiFunction (α + 1) (β + 1) lam t) := by
        dsimp [W]; push_cast; ring
    _ = W * ((2 * (α + 1 : ℂ)) * jacobiFunction α β lam t) := by rw [hstep]
    _ = (2 * (α + 1 : ℂ)) * W * jacobiFunction α β lam t := by ring

/-- **Exact half-argument definite integral** (`Basic.tex`,
Theorem `\ref{thm:jf-peyerimhoff-samiou}`(ii)):
$\int_0^r \sinh(t/2)^{m + k}\cosh(t/2)^k \phi_{2\lambda}^{((m + k - 1)/2, (k - 1)/2)}(t/2)\,dt =
\frac{2}{m + k + 1}\sinh(r/2)^{m + k + 1}\cosh(r/2)^{k + 1}
\phi_{2\lambda}^{((m + k + 1)/2, (k + 1)/2)}(r/2)$. -/
theorem intervalIntegral_sinh_cosh_jacobiFunction (m k : ℕ) (lam : ℂ) (r : ℝ) :
    ∫ t in (0 : ℝ)..r,
      ((Real.sinh (t / 2) ^ (m + k) * Real.cosh (t / 2) ^ k : ℝ) : ℂ) *
        jacobiFunction (((m : ℝ) + k - 1) / 2) (((k : ℝ) - 1) / 2) (2 * lam) (t / 2) =
      2 / ((m : ℂ) + k + 1) *
        ((Real.sinh (r / 2) ^ (m + k + 1) * Real.cosh (r / 2) ^ (k + 1) : ℝ) : ℂ) *
        jacobiFunction (((m : ℝ) + k + 1) / 2) (((k : ℝ) + 1) / 2) (2 * lam) (r / 2) := by
  let α : ℝ := ((m : ℝ) + k - 1) / 2
  let β : ℝ := ((k : ℝ) - 1) / 2
  have hα_ne : ∀ n : ℕ, (α + 1 : ℝ) + n ≠ 0 := fun n ↦ by
    dsimp [α]
    linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) n]
  have hmk_ne : ((m : ℂ) + k + 1) ≠ 0 := by exact_mod_cast (by omega : m + k + 1 ≠ 0)
  let F : ℝ → ℂ := fun t ↦
    2 / ((m : ℂ) + k + 1) *
      ((Real.sinh (t / 2) ^ (m + k + 1) * Real.cosh (t / 2) ^ (k + 1) : ℝ) : ℂ) *
      jacobiFunction (α + 1) (β + 1) (2 * lam) (t / 2)
  let f : ℝ → ℂ := fun t ↦
    ((Real.sinh (t / 2) ^ (m + k) * Real.cosh (t / 2) ^ k : ℝ) : ℂ) *
      jacobiFunction α β (2 * lam) (t / 2)
  have hF_deriv : ∀ t : ℝ, HasDerivAt F (f t) t := fun t ↦ by
    set u := t / 2
    have hd_half : HasDerivAt (fun s : ℝ ↦ s / 2) (1 / 2 : ℝ) t := (hasDerivAt_id t).div_const 2
    have hd_sh : HasDerivAt (fun s : ℝ ↦ Real.sinh (s / 2) ^ (m + k + 1))
        (((m + k + 1 : ℕ) : ℝ) * Real.sinh u ^ (m + k) * Real.cosh u * (1 / 2)) t := by
      have h := ((Real.hasDerivAt_sinh u).comp t hd_half).pow (m + k + 1)
      exact h.congr_deriv (by rw [Nat.add_sub_cancel]; dsimp [u]; ring)
    have hd_ch : HasDerivAt (fun s : ℝ ↦ Real.cosh (s / 2) ^ (k + 1))
        (((k + 1 : ℕ) : ℝ) * Real.cosh u ^ k * Real.sinh u * (1 / 2)) t := by
      have h := ((Real.hasDerivAt_cosh u).comp t hd_half).pow (k + 1)
      exact h.congr_deriv (by rw [Nat.add_sub_cancel]; dsimp [u]; ring)
    have hd_w : HasDerivAt
        (fun s : ℝ ↦ ((Real.sinh (s / 2) ^ (m + k + 1) * Real.cosh (s / 2) ^ (k + 1) : ℝ) : ℂ))
        (((((m + k + 1 : ℕ) : ℝ) * Real.sinh u ^ (m + k) * Real.cosh u * (1 / 2) *
          Real.cosh u ^ (k + 1) +
          Real.sinh u ^ (m + k + 1) *
            (((k + 1 : ℕ) : ℝ) * Real.cosh u ^ k * Real.sinh u * (1 / 2)) : ℝ) : ℂ)) t :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hd_sh.mul hd_ch)).congr_deriv rfl
    have hd_j_u : DifferentiableAt ℝ (jacobiFunction (α + 1) (β + 1) (2 * lam)) u :=
      (contDiff_jacobiFunction (α + 1) (β + 1) (2 * lam) (n := 1)).differentiable one_ne_zero u
    have hd_j0 := HasDerivAt.scomp t hd_j_u.hasDerivAt hd_half
    have hd_j : HasDerivAt
        (fun s : ℝ ↦ jacobiFunction (α + 1) (β + 1) (2 * lam) (s / 2))
        ((1 / 2 : ℂ) * deriv (jacobiFunction (α + 1) (β + 1) (2 * lam)) u) t :=
      hd_j0.congr_deriv (by rw [Complex.real_smul]; push_cast; ring)
    have hF_eq : F = fun s : ℝ ↦ (2 / ((m : ℂ) + k + 1)) *
        (((Real.sinh (s / 2) ^ (m + k + 1) * Real.cosh (s / 2) ^ (k + 1) : ℝ) : ℂ) *
          jacobiFunction (α + 1) (β + 1) (2 * lam) (s / 2)) :=
      funext fun _ ↦ by dsimp [F]; ring
    rw [hF_eq]
    refine ((hd_w.mul hd_j).const_mul (2 / ((m : ℂ) + k + 1))).congr_deriv ?_
    have hstep := jacobi_shifted_step hα_ne β (2 * lam) u
    have h2a2 : (2 * α + 2 : ℝ) = ((m + k + 1 : ℕ) : ℝ) := by dsimp [α]; push_cast; ring
    have h2b2 : (2 * β + 2 : ℝ) = ((k + 1 : ℕ) : ℝ) := by dsimp [β]; push_cast; ring
    have h2a1 : (2 * (α + 1 : ℂ)) = ((m : ℂ) + k + 1) := by dsimp [α]; push_cast; ring
    rw [h2a2, h2b2, h2a1] at hstep
    dsimp [f, u] at hstep ⊢
    have halg :
        (((((m + k + 1 : ℕ) : ℝ) * Real.sinh (t / 2) ^ (m + k) * Real.cosh (t / 2) * (1 / 2) *
            Real.cosh (t / 2) ^ (k + 1) +
            Real.sinh (t / 2) ^ (m + k + 1) *
              (((k + 1 : ℕ) : ℝ) * Real.cosh (t / 2) ^ k * Real.sinh (t / 2) * (1 / 2)) : ℝ) : ℂ) *
          jacobiFunction (α + 1) (β + 1) (2 * lam) (t / 2) +
          ((Real.sinh (t / 2) ^ (m + k + 1) * Real.cosh (t / 2) ^ (k + 1) : ℝ) : ℂ) *
            ((1 / 2 : ℂ) * deriv (jacobiFunction (α + 1) (β + 1) (2 * lam)) (t / 2))) =
        (1 / 2 : ℂ) * ((Real.sinh (t / 2) ^ (m + k) * Real.cosh (t / 2) ^ k : ℝ) : ℂ) *
          (((Real.sinh (t / 2) * Real.cosh (t / 2) : ℝ) : ℂ) *
            deriv (jacobiFunction (α + 1) (β + 1) (2 * lam)) (t / 2) +
            ((((m + k + 1 : ℕ) : ℝ) * Real.cosh (t / 2) ^ 2 +
              ((k + 1 : ℕ) : ℝ) * Real.sinh (t / 2) ^ 2 : ℝ) : ℂ) *
              jacobiFunction (α + 1) (β + 1) (2 * lam) (t / 2)) := by
      simp only [pow_succ]
      push_cast; ring
    rw [halg, hstep]
    field_simp [hmk_ne]
  have hf_cont : Continuous f := by
    have h1 : Continuous (fun t : ℝ ↦
        ((Real.sinh (t / 2) ^ (m + k) * Real.cosh (t / 2) ^ k : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp
        (((Real.continuous_sinh.comp (continuous_id.div_const 2)).pow (m + k)).mul
          ((Real.continuous_cosh.comp (continuous_id.div_const 2)).pow k))
    have h2 : Continuous (fun t : ℝ ↦ jacobiFunction α β (2 * lam) (t / 2)) :=
      (contDiff_jacobiFunction α β (2 * lam) (n := 0)).continuous.comp
        (continuous_id.div_const 2)
    exact h1.mul h2
  have hF0 : F 0 = 0 := by
    simp [F, zero_pow (Nat.succ_ne_zero (m + k))]
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hF_deriv x)
    (hf_cont.intervalIntegrable 0 r)
  rw [hF0, sub_zero] at hint
  have ha1_eq : α + 1 = ((m : ℝ) + k + 1) / 2 := by dsimp [α]; ring
  have hb1_eq : β + 1 = ((k : ℝ) + 1) / 2 := by dsimp [β]; ring
  simpa only [F, f, ha1_eq, hb1_eq] using hint

/-! ### 6. Concrete Evaluations and Sharpness Boundaries -/

/-- Constant unit evaluation $\phi_{-i(\alpha + \beta + 1)}^{(\alpha, \beta)}(t) = 1$
(`Basic.tex`, Remark `\ref{rem:jf-witnesses}`(i)). -/
theorem jacobiFunction_neg_I_mul (α β : ℝ) (t : ℝ) :
    jacobiFunction α β (-Complex.I * ((α + β + 1 : ℝ) : ℂ)) t = 1 := by
  rw [jacobiFunction_def]
  have hI : Complex.I * (-Complex.I * ((α + β + 1 : ℝ) : ℂ)) = (α + β + 1 : ℂ) := by
    calc Complex.I * (-Complex.I * ((α + β + 1 : ℝ) : ℂ))
        = -(Complex.I * Complex.I) * (α + β + 1 : ℂ) := by push_cast; ring
      _ = (α + β + 1 : ℂ) := by rw [Complex.I_mul_I]; ring
  have hexp : -((α + β + 1 : ℂ) - Complex.I * (-Complex.I * ((α + β + 1 : ℝ) : ℂ))) = 0 := by
    rw [hI, sub_self, neg_zero]
  have ha : (((α + β + 1 : ℂ) - Complex.I * (-Complex.I * ((α + β + 1 : ℝ) : ℂ))) / 2) = 0 := by
    rw [hI, sub_self, zero_div]
  rw [hexp, ha, Complex.cpow_zero, one_mul]
  have hhg0 : ∀ (b c z : ℂ), ‖z‖ < 1 → ordinaryHypergeometric 0 b c z = 1 := fun b c z hz ↦ by
    have hs := hasSum_ordinaryHypergeometric 0 b c hz
    rw [← hs.tsum_eq, hs.summable.tsum_eq_zero_add]
    have h0 : ordinaryHypergeometricCoefficient (0 : ℂ) b c 0 * z ^ 0 = 1 := by
      simp [ordinaryHypergeometricCoefficient]
    have htail : ∑' n : ℕ, ordinaryHypergeometricCoefficient (0 : ℂ) b c (n + 1) * z ^ (n + 1) =
        0 := by
      simp [ordinaryHypergeometricCoefficient, eval_ascPochhammer_succ_left_complex]
    rw [h0, htail, add_zero]
  exact hhg0 _ _ _ (norm_tanh_sq_lt_one t)

/-- Closed-form non-constant evaluation $\phi_{3i}^{(0, 0)}(t) = \cosh(2t)$
(`Basic.tex`, Remark `\ref{rem:jf-witnesses}`(ii)). -/
theorem jacobiFunction_zero_zero_three_I (t : ℝ) :
    jacobiFunction 0 0 (3 * Complex.I) t = (Real.cosh (2 * t) : ℂ) := by
  have hα : ∀ n : ℕ, ((0 : ℝ) + 1) + n ≠ 0 := fun n ↦ by positivity
  rw [show (3 * Complex.I : ℂ) = -(-(3 * Complex.I)) by ring, jacobiFunction_neg_param hα,
    jacobiFunction_def]
  have hI : Complex.I * -(3 * Complex.I) = 3 := by
    calc Complex.I * -(3 * Complex.I) = -3 * (Complex.I * Complex.I) := by ring
      _ = 3 := by rw [Complex.I_mul_I]; ring
  have hexp : -(((0 : ℝ) + (0 : ℝ) + 1 : ℂ) - Complex.I * -(3 * Complex.I)) = (2 : ℕ) := by
    rw [hI]; norm_num
  have ha : ((((0 : ℝ) + (0 : ℝ) + 1 : ℂ) - Complex.I * -(3 * Complex.I)) / 2) = -(1 : ℕ) := by
    rw [hI]; norm_num
  have hb : ((((0 : ℝ) - (0 : ℝ) + 1 : ℂ) - Complex.I * -(3 * Complex.I)) / 2) = -1 := by
    rw [hI]; norm_num
  have hc : ((0 : ℝ) + 1 : ℂ) = 1 := by norm_num
  rw [hexp, ha, hb, hc, Complex.cpow_natCast,
    Hypergeometric.ordinaryHypergeometric_neg_natCast_eq_sum 1 (-1 : ℂ) (1 : ℂ)]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    ordinaryHypergeometricCoefficient, ascPochhammer_zero, eval_one, Nat.factorial_zero,
    Nat.cast_one, inv_one, mul_one, pow_zero, ascPochhammer_one, eval_X, Nat.factorial_one,
    pow_one]
  rw [Real.tanh_eq_sinh_div_cosh]
  have hch_ne : (Real.cosh t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.cosh_pos t).ne'
  have h2t : Real.cosh (2 * t) = Real.cosh t ^ 2 + Real.sinh t ^ 2 := by
    rw [two_mul, Real.cosh_add]; ring
  rw [h2t, Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_pow,
    Complex.ofReal_div, div_pow, Complex.ofReal_pow]
  field_simp [hch_ne]

/-- **Sharpness of $\beta \le \alpha$ for imaginary-axis positivity** (`Basic.tex`, Remark
`\ref{rem:jf-witnesses}`(iv)): at $(\alpha, \beta, \eta, t) = (0, 3, 0, 2)$, both $\alpha > -1/2$
and $\beta > -1/2$ hold while $\beta \le \alpha$ fails, and $\mathrm{Re}\,\phi_0^{(0, 3)}(2) < 0$.
-/
theorem jacobiFunction_re_neg_counterexample :
    (-1 / 2 : ℝ) < 0 ∧ (-1 / 2 : ℝ) < 3 ∧
      (jacobiFunction 0 3 0 2).re < 0 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [jacobiFunction_def]
  have hexp : -(((0 : ℝ) + (3 : ℝ) + 1 : ℂ) - Complex.I * 0) = (-4 : ℤ) := by norm_num
  have ha : ((((0 : ℝ) + (3 : ℝ) + 1 : ℂ) - Complex.I * 0) / 2) = 2 := by norm_num
  have hb : ((((0 : ℝ) - (3 : ℝ) + 1 : ℂ) - Complex.I * 0) / 2) = -(1 : ℕ) := by norm_num
  have hc : ((0 : ℝ) + 1 : ℂ) = 1 := by norm_num
  rw [hexp, Complex.cpow_intCast, ha, hb, hc, ordinaryHypergeometric_symm (2 : ℂ),
    Hypergeometric.ordinaryHypergeometric_neg_natCast_eq_sum 1 (2 : ℂ) (1 : ℂ)]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    ordinaryHypergeometricCoefficient, ascPochhammer_zero, eval_one, Nat.factorial_zero,
    Nat.cast_one, inv_one, mul_one, pow_zero, ascPochhammer_one, eval_X, Nat.factorial_one,
    pow_one]
  have hre :
      ((Real.cosh 2 : ℂ) ^ (-4 : ℤ) *
        (1 + 1 * -1 * 2 * ((Real.tanh 2 ^ 2 : ℝ) : ℂ))).re =
      (Real.cosh 2) ^ (-4 : ℤ) * (1 - 2 * Real.tanh 2 ^ 2) := by
    have heq :
        (Real.cosh 2 : ℂ) ^ (-4 : ℤ) *
          (1 + 1 * -1 * 2 * ((Real.tanh 2 ^ 2 : ℝ) : ℂ)) =
        (((Real.cosh 2) ^ (-4 : ℤ) * (1 - 2 * Real.tanh 2 ^ 2) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_zpow]
      exact_mod_cast (by ring :
        (Real.cosh 2) ^ (-4 : ℤ) * (1 + 1 * -1 * 2 * (Real.tanh 2 ^ 2)) =
          (Real.cosh 2) ^ (-4 : ℤ) * (1 - 2 * Real.tanh 2 ^ 2))
    rw [heq, Complex.ofReal_re]
  rw [hre]
  have hpos : 0 < (Real.cosh 2) ^ (-4 : ℤ) := zpow_pos (Real.cosh_pos 2) (-4)
  have he2 : (7 : ℝ) < Real.exp 2 := by
    have h5 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 6
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h5
    linarith
  have htanh : (4 / 5 : ℝ) < Real.tanh 2 := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq,
      lt_div_iff₀ (by positivity)]
    have he_neg : Real.exp (-2 : ℝ) = (Real.exp 2)⁻¹ := Real.exp_neg 2
    rw [he_neg]
    have hexp_pos : 0 < Real.exp 2 := Real.exp_pos 2
    have h9 : 9 * (Real.exp 2)⁻¹ < Real.exp 2 := by
      have hinv : (Real.exp 2)⁻¹ * Real.exp 2 = 1 := inv_mul_cancel₀ hexp_pos.ne'
      nlinarith
    linarith
  have hneg : 1 - 2 * Real.tanh 2 ^ 2 < 0 := by nlinarith
  exact mul_neg_of_pos_of_neg hpos hneg

end PaperLib.SpecialFunctions

end
