/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import PaperLib.Analysis.SpecialFunctions.JacobiFunction.Basic

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexConnection
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Contiguous
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.RingTheory.Polynomial.Pochhammer
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Asymptotics of Jacobi Functions

Large-$t$ exponential and oscillatory asymptotics of the Jacobi function
$\phi_\lambda^{(\alpha, \beta)}(t)$, governed by the Harish-Chandra $c$-function
$$\mathbf{c}_{\alpha, \beta}(\lambda)
  := \frac{2^{\alpha + \beta + 1 - i\lambda}\,\Gamma(\alpha + 1)\,\Gamma(i\lambda)}
    {\Gamma\!\left(\frac{\alpha + \beta + 1 + i\lambda}{2}\right)\,
     \Gamma\!\left(\frac{\alpha - \beta + 1 + i\lambda}{2}\right)},$$
all established under standard Lean axioms.

## Main definitions

* `PaperLib.SpecialFunctions.harishChandraC`,
  `PaperLib.SpecialFunctions.harishChandraC_def`:
  definition of the Harish-Chandra $c$-function $\mathbf{c}_{\alpha, \beta}(\lambda)$ and its
  unfolding identity.

## Main results

* `PaperLib.SpecialFunctions.harishChandraC_conj`,
  `PaperLib.SpecialFunctions.analyticOnNhd_harishChandraC`,
  `PaperLib.SpecialFunctions.harishChandraC_ne_zero`,
  `PaperLib.SpecialFunctions.harishChandraC_ne_zero_of_im_eq_zero`:
  conjugation symmetry, lower half-plane holomorphy, and sharp nonvanishing regions of
  $\mathbf{c}_{\alpha, \beta}(\lambda)$.
* `PaperLib.SpecialFunctions.jacobiFunction_eq_connection`:
  two-branch connection expansion of $\phi_\lambda^{(\alpha, \beta)}(t)$ for $t > 0$ away from
  $i\lambda \in \mathbb{Z}$.
* `PaperLib.SpecialFunctions.tendsto_exp_mul_jacobiFunction`:
  Koornwinder lower half-plane limit $\lim_{t \to \infty} e^{-(i\lambda - \alpha - \beta - 1)t}
  \phi_\lambda^{(\alpha, \beta)}(t) = \mathbf{c}_{\alpha, \beta}(\lambda)$ for all
  $\mathrm{Im}\,\lambda < 0$ (including integer connection poles $i\lambda \in \mathbb{Z}$ via
  Cauchy / Maximum Modulus interpolation).
* `PaperLib.SpecialFunctions.exists_norm_jacobiFunction_asymp_of_im_neg`,
  `PaperLib.SpecialFunctions.exists_norm_jacobiFunction_asymp_of_im_ne_zero`:
  two-sided exponential bounds $|\phi_\lambda^{(\alpha, \beta)}(t)| \asymp
  e^{(|\mathrm{Im}\,\lambda| - \alpha - \beta - 1)t}$ when $\alpha, \beta > -1/2$,
  $\beta - \alpha \le 1$, and $\mathrm{Im}\,\lambda \ne 0$.
* `PaperLib.SpecialFunctions.exists_wongWang_asymptotic_jacobiFunction`,
  `PaperLib.SpecialFunctions.exists_wongWang_asymptotic_jacobiFunction_eq`:
  Wong–Wang oscillatory representation on $\lambda \in \mathbb{R} \setminus \{0\}$ with
  $O(e^{-2t})$ error for all $t > 0$.
* `PaperLib.SpecialFunctions.harishChandraC_zero_four_neg_three_I`:
  concrete counterexample showing sharpness of $\beta - \alpha \le 1$ in the two-sided
  asymptotic bound.

## References

* M. Flensted-Jensen, *Paley-Wiener type theorems for a differential operator connected with
  symmetric spaces*, Ark. Mat. **10** (1972), 143–162, doi:10.1007/BF02384806.
* T. H. Koornwinder, *A new proof of a Paley-Wiener type theorem for the Jacobi transform*,
  Ark. Mat. **13** (1975), 145–159, doi:10.1007/BF02386203.
* R. J. Stanton and P. A. Tomas, *Expansions for spherical functions on noncompact symmetric
  spaces*, Acta Math. (1978), doi:10.1007/BF02392309.
* R. Wong and Q.-Q. Wang, *On the Asymptotics of the Jacobi Function and Its Zeros*,
  SIAM J. Math. Anal. (1992), doi:10.1137/0523090.
* G. Szegő, *Orthogonal Polynomials*, Colloquium Publications **23**,
  American Mathematical Society (1939), doi:10.1090/coll/023.
* S. Helgason, *Groups and Geometric Analysis*, Mathematical Surveys and Monographs **83**,
  American Mathematical Society (2000), doi:10.1090/surv/083.

## Tags

Jacobi function, Harish-Chandra c-function, asymptotics, special functions
-/

public section

noncomputable section

open Complex Filter Finset Hypergeometric Metric Polynomial Real Set
open scoped ContDiff Nat Topology

namespace PaperLib.SpecialFunctions

/-! ### 1. Harish-Chandra $c$-Function: Symmetry, Holomorphy, and Nonvanishing -/

/-- The **Harish-Chandra $c$-function** (`Asymptotics.tex`, Definition
`\ref{def:jf-harish-chandra-c}`):
$\mathbf{c}_{\alpha, \beta}(\lambda) =
\frac{2^{\alpha + \beta + 1 - i\lambda} \Gamma(\alpha + 1) \Gamma(i\lambda)}
{\Gamma((\alpha + \beta + 1 + i\lambda)/2) \Gamma((\alpha - \beta + 1 + i\lambda)/2)}$. -/
@[expose]
def harishChandraC (α β : ℝ) (lam : ℂ) : ℂ :=
  (2 : ℂ) ^ ((α + β + 1 : ℂ) - Complex.I * lam) *
    Complex.Gamma (α + 1 : ℂ) * Complex.Gamma (Complex.I * lam) /
    (Complex.Gamma (((α + β + 1 : ℂ) + Complex.I * lam) / 2) *
      Complex.Gamma (((α - β + 1 : ℂ) + Complex.I * lam) / 2))

theorem harishChandraC_def (α β : ℝ) (lam : ℂ) :
    harishChandraC α β lam = (2 : ℂ) ^ ((α + β + 1 : ℂ) - Complex.I * lam) *
        Complex.Gamma (α + 1 : ℂ) * Complex.Gamma (Complex.I * lam) /
        (Complex.Gamma (((α + β + 1 : ℂ) + Complex.I * lam) / 2) *
          Complex.Gamma (((α - β + 1 : ℂ) + Complex.I * lam) / 2)) := rfl

private lemma conj_two_cpow (w : ℂ) :
    (2 : ℂ) ^ (starRingEnd ℂ w) = starRingEnd ℂ ((2 : ℂ) ^ w) := by
  have h2 : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
  rw [h2, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr two_ne_zero),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr two_ne_zero),
    ← Complex.ofReal_log two_pos.le, ← Complex.exp_conj, map_mul, Complex.conj_ofReal]

private lemma ofReal_mul_cpow {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (s : ℂ) :
    ((x * y : ℝ) : ℂ) ^ s = (x : ℂ) ^ s * (y : ℂ) ^ s := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (mul_pos hx hy).ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne'),
    ← Complex.ofReal_log (mul_pos hx hy).le, ← Complex.ofReal_log hx.le,
    ← Complex.ofReal_log hy.le, Real.log_mul hx.ne' hy.ne', Complex.ofReal_add,
    add_mul, Complex.exp_add]

private lemma ofReal_cpow_add {x : ℝ} (hx : 0 < x) (s₁ s₂ : ℂ) :
    (x : ℂ) ^ (s₁ + s₂) = (x : ℂ) ^ s₁ * (x : ℂ) ^ s₂ := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'), mul_add, Complex.exp_add]

private lemma ofReal_inv_sq_cpow {x : ℝ} (hx : 0 < x) (s : ℂ) :
    ((x ^ (-2 : ℤ) : ℝ) : ℂ) ^ s = (x : ℂ) ^ (-2 * s) := by
  have hpos : 0 < x ^ (-2 : ℤ) := zpow_pos hx (-2)
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
    ← Complex.ofReal_log hpos.le, ← Complex.ofReal_log hx.le, Real.log_zpow]
  congr 1; push_cast; ring

private lemma harishChandraC_eq_inv_Gamma (α β : ℝ) :
    harishChandraC α β = fun lam : ℂ ↦
      Complex.exp (Complex.log 2 * ((α + β + 1 : ℂ) - Complex.I * lam)) *
        Complex.Gamma (α + 1 : ℂ) * Complex.Gamma (Complex.I * lam) *
        ((Complex.Gamma (((α + β + 1 : ℂ) + Complex.I * lam) / 2))⁻¹ *
          (Complex.Gamma (((α - β + 1 : ℂ) + Complex.I * lam) / 2))⁻¹) := by
  funext lam
  rw [harishChandraC_def, Complex.cpow_def_of_ne_zero two_ne_zero]
  simp only [div_eq_mul_inv, mul_inv]

/-- Unconditional conjugation symmetry
$\mathbf{c}_{\alpha, \beta}(-\overline{\lambda}) = \overline{\mathbf{c}_{\alpha, \beta}(\lambda)}$
(`Asymptotics.tex`, Proposition `\ref{prop:jf-harish-chandra-c}`(i)). -/
theorem harishChandraC_conj (α β : ℝ) (lam : ℂ) :
    harishChandraC α β (-starRingEnd ℂ lam) = starRingEnd ℂ (harishChandraC α β lam) := by
  rw [harishChandraC_def, harishChandraC_def, map_div₀, map_mul, map_mul, map_mul,
    ← conj_two_cpow, ← Complex.Gamma_conj, ← Complex.Gamma_conj, ← Complex.Gamma_conj,
    ← Complex.Gamma_conj]
  have hI : starRingEnd ℂ Complex.I = -Complex.I := Complex.conj_I
  congr 2
  · congr 1
    · congr 1; simp only [map_sub, map_add, map_mul, Complex.conj_ofReal, map_one, hI]; ring
    · congr 1; simp only [map_add, Complex.conj_ofReal, map_one]
  · congr 1; simp only [map_mul, hI]; ring
  · congr 1
    simp only [map_div₀, map_add, map_mul, Complex.conj_ofReal, map_one, map_ofNat, hI]; ring
  · congr 1
    simp only [map_div₀, map_sub, map_add, map_mul, Complex.conj_ofReal, map_one, map_ofNat, hI]
    ring

/-- **Lower half-plane holomorphy** of $\lambda \mapsto \mathbf{c}_{\alpha, \beta}(\lambda)$ on
$\{\lambda \in \mathbb{C} : \mathrm{Im}\,\lambda < 0\}$ (`Asymptotics.tex`, Proposition
`\ref{prop:jf-harish-chandra-c}`(ii)). -/
theorem analyticOnNhd_harishChandraC (α β : ℝ) :
    AnalyticOnNhd ℂ (harishChandraC α β) {lam : ℂ | lam.im < 0} := by
  set U : Set ℂ := {lam : ℂ | lam.im < 0}
  refine DifferentiableOn.analyticOnNhd ?_ (isOpen_lt Complex.continuous_im continuous_const)
  rw [harishChandraC_eq_inv_Gamma α β]
  have hd_pow : DifferentiableOn ℂ
      (fun lam : ℂ ↦ Complex.exp (Complex.log 2 * ((α + β + 1 : ℂ) - Complex.I * lam))) U :=
    (Complex.differentiable_exp.comp ((differentiable_const (Complex.log 2)).mul
      ((differentiable_const (α + β + 1 : ℂ)).sub
        (differentiable_id.const_mul Complex.I)))).differentiableOn
  have hd_gam : DifferentiableOn ℂ (fun lam : ℂ ↦ Complex.Gamma (Complex.I * lam)) U := by
    intro lam hlam
    have hno_pole : ∀ m : ℕ, Complex.I * lam ≠ -(m : ℂ) := fun m hm ↦ by
      have hre := congrArg Complex.re hm
      simp only [mul_re, I_re, zero_mul, I_im, one_mul, zero_sub, neg_re, natCast_re] at hre
      linarith [show lam.im < 0 from hlam, Nat.cast_nonneg (α := ℝ) m]
    exact ((Complex.differentiableAt_Gamma (Complex.I * lam) hno_pole).comp lam
      (differentiableAt_id.const_mul Complex.I)).differentiableWithinAt
  have hd_inv1 : DifferentiableOn ℂ
      (fun lam : ℂ ↦ (Complex.Gamma (((α + β + 1 : ℂ) + Complex.I * lam) / 2))⁻¹) U :=
    (Complex.differentiable_one_div_Gamma.comp
      (((differentiable_const (α + β + 1 : ℂ)).add
        (differentiable_id.const_mul Complex.I)).div_const 2)).differentiableOn
  have hd_inv2 : DifferentiableOn ℂ
      (fun lam : ℂ ↦ (Complex.Gamma (((α - β + 1 : ℂ) + Complex.I * lam) / 2))⁻¹) U :=
    (Complex.differentiable_one_div_Gamma.comp
      (((differentiable_const (α - β + 1 : ℂ)).add
        (differentiable_id.const_mul Complex.I)).div_const 2)).differentiableOn
  exact (((hd_pow.mul (differentiableOn_const _)).mul hd_gam).mul (hd_inv1.mul hd_inv2))

/-- **Lower half-plane nonvanishing** of $\mathbf{c}_{\alpha, \beta}(\lambda)$ when
$\alpha > -1/2$, $\beta > -1/2$, $\beta - \alpha \le 1$, and $\mathrm{Im}\,\lambda < 0$
(`Asymptotics.tex`, Proposition `\ref{prop:jf-harish-chandra-c}`(iii)). -/
theorem harishChandraC_ne_zero {α β : ℝ} (hα : -1 / 2 < α) (hβ : -1 / 2 < β)
    (hβα : β - α ≤ 1) {lam : ℂ} (hlam : lam.im < 0) :
    harishChandraC α β lam ≠ 0 := by
  rw [harishChandraC_def]
  have h2 : (2 : ℂ) ^ ((α + β + 1 : ℂ) - Complex.I * lam) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero two_ne_zero]; exact Complex.exp_ne_zero _
  have hg_a : Complex.Gamma (α + 1 : ℂ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hg_l : Complex.Gamma (Complex.I * lam) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hg_d1 : Complex.Gamma (((α + β + 1 : ℂ) + Complex.I * lam) / 2) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hg_d2 : Complex.Gamma (((α - β + 1 : ℂ) + Complex.I * lam) / 2) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  exact div_ne_zero (mul_ne_zero (mul_ne_zero h2 hg_a) hg_l) (mul_ne_zero hg_d1 hg_d2)

/-- **Punctured real-axis nonvanishing** of $\mathbf{c}_{\alpha, \beta}(\lambda)$ when
$\alpha > -1/2$, $\beta > -1/2$, $\mathrm{Im}\,\lambda = 0$, and $\lambda \ne 0$
(`Asymptotics.tex`, Proposition `\ref{prop:jf-harish-chandra-c}`(iv)). -/
theorem harishChandraC_ne_zero_of_im_eq_zero {α β : ℝ} (hα : -1 / 2 < α)
    (hβ : -1 / 2 < β) {lam : ℂ} (hlam_im : lam.im = 0) (hlam_ne : lam ≠ 0) :
    harishChandraC α β lam ≠ 0 := by
  have hlam_re : lam.re ≠ 0 := fun h ↦ hlam_ne (Complex.ext h hlam_im)
  rw [harishChandraC_def]
  have h2 : (2 : ℂ) ^ ((α + β + 1 : ℂ) - Complex.I * lam) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero two_ne_zero]; exact Complex.exp_ne_zero _
  have hg_a : Complex.Gamma (α + 1 : ℂ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hg_l : Complex.Gamma (Complex.I * lam) ≠ 0 :=
    Complex.Gamma_ne_zero fun m hm ↦ hlam_re (by simpa [hlam_im] using congrArg Complex.im hm)
  have hg_d1 : Complex.Gamma (((α + β + 1 : ℂ) + Complex.I * lam) / 2) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp [hlam_im]; linarith)
  have hg_d2 : Complex.Gamma (((α - β + 1 : ℂ) + Complex.I * lam) / 2) ≠ 0 :=
    Complex.Gamma_ne_zero fun m hm ↦ hlam_re (by simpa [hlam_im] using congrArg Complex.im hm)
  exact div_ne_zero (mul_ne_zero (mul_ne_zero h2 hg_a) hg_l) (mul_ne_zero hg_d1 hg_d2)

/-! ### 2. Two-Branch Connection Expansion of $\phi_\lambda^{(\alpha, \beta)}$ -/

/-- **Two-branch Gauss connection expansion** of $\phi_\lambda^{(\alpha, \beta)}(t)$ for $t > 0$
away from integer connection poles $i\lambda \in \mathbb{Z}$ (`Asymptotics.tex`, Theorem
`\ref{thm:jf-connection}`). -/
theorem jacobiFunction_eq_connection {α : ℝ} (hα : -1 / 2 < α) (β : ℝ)
    {lam : ℂ} (hlam : ∀ k : ℤ, Complex.I * lam ≠ k) {t : ℝ} (ht : 0 < t) :
    jacobiFunction α β lam t = harishChandraC α β lam *
        ((2 * Real.cosh t : ℝ) : ℂ) ^ (-((α + β + 1 : ℂ) - Complex.I * lam)) *
        ordinaryHypergeometric (((α + β + 1 : ℂ) - Complex.I * lam) / 2)
          (((α - β + 1 : ℂ) - Complex.I * lam) / 2) (1 - Complex.I * lam)
          (((Real.cosh t) ^ (-2 : ℤ) : ℝ) : ℂ) +
      harishChandraC α β (-lam) *
        ((2 * Real.cosh t : ℝ) : ℂ) ^ (-((α + β + 1 : ℂ) + Complex.I * lam)) *
        ordinaryHypergeometric (((α + β + 1 : ℂ) + Complex.I * lam) / 2)
          (((α - β + 1 : ℂ) + Complex.I * lam) / 2) (1 + Complex.I * lam)
          (((Real.cosh t) ^ (-2 : ℤ) : ℝ) : ℂ) := by
  set a : ℂ := ((α + β + 1 : ℂ) - Complex.I * lam) / 2
  set b : ℂ := ((α - β + 1 : ℂ) - Complex.I * lam) / 2
  set c : ℂ := (α + 1 : ℂ)
  set x : ℝ := Real.tanh t ^ 2
  have hc_ne : ∀ n : ℕ, c + n ≠ 0 := fun n hn ↦ by
    have hre := congrArg Complex.re hn
    simp only [c, add_re, ofReal_re, one_re, natCast_re, zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hcab_eq : c - a - b = Complex.I * lam := by dsimp [a, b, c]; ring
  have hcab_ne : ∀ k : ℤ, c - a - b ≠ k := by rw [hcab_eq]; exact hlam
  have hx_mem : x ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨?_, ?_⟩
    · dsimp [x]; rw [Real.tanh_eq_sinh_div_cosh]
      exact sq_pos_of_pos (div_pos (Real.sinh_pos_iff.mpr ht) (Real.cosh_pos t))
    · dsimp [x]; linarith [Real.one_sub_tanh_sq t, show 0 < 1 / Real.cosh t ^ 2 by positivity]
  have h1x_real : 1 - x = (Real.cosh t) ^ (-2 : ℤ) := by
    dsimp [x]; rw [Real.one_sub_tanh_sq, one_div, zpow_neg, zpow_two, sq]
  have h1x_c : 1 - (x : ℂ) = (((Real.cosh t) ^ (-2 : ℤ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, h1x_real]
  have hconn := Complex.ordinaryHypergeometric_connection_one_sub hc_ne hcab_ne hx_mem
  rw [jacobiFunction_def]
  change (Real.cosh t : ℂ) ^ (-((α + β + 1 : ℂ) - Complex.I * lam)) *
    ordinaryHypergeometric a b c (x : ℂ) = _
  rw [hconn, h1x_c, hcab_eq]
  have h1x_cast : (((1 - x : ℝ) : ℂ) ^ (Complex.I * lam)) =
      (Real.cosh t : ℂ) ^ (-2 * (Complex.I * lam)) := by
    rw [h1x_real, ofReal_inv_sq_cpow (Real.cosh_pos t)]
  rw [h1x_cast]
  have hca : c - a = ((α - β + 1 : ℂ) + Complex.I * lam) / 2 := by dsimp [a, c]; ring
  have hcb : c - b = ((α + β + 1 : ℂ) + Complex.I * lam) / 2 := by dsimp [b, c]; ring
  have habc1 : a + b - c + 1 = 1 - Complex.I * lam := by dsimp [a, b, c]; ring
  have habc : a + b - c = Complex.I * (-lam) := by dsimp [a, b, c]; ring
  rw [habc1, add_comm (Complex.I * lam) 1, habc, hca, hcb,
    ordinaryHypergeometric_symm (((α - β + 1 : ℂ) + Complex.I * lam) / 2)
      (((α + β + 1 : ℂ) + Complex.I * lam) / 2)]
  have h2_cancel : ∀ w : ℂ,
      (2 : ℂ) ^ w * ((2 * Real.cosh t : ℝ) : ℂ) ^ (-w) = (Real.cosh t : ℂ) ^ (-w) := fun w ↦ by
    have hsplit := ofReal_mul_cpow two_pos (Real.cosh_pos t) (-w)
    have h2cast : ((2 : ℝ) : ℂ) = (2 : ℂ) := by norm_num
    rw [h2cast] at hsplit; rw [hsplit, ← mul_assoc]
    have h2_one : (2 : ℂ) ^ w * (2 : ℂ) ^ (-w) = 1 := by
      have h := (ofReal_cpow_add two_pos w (-w)).symm
      rw [h2cast, add_neg_cancel, Complex.cpow_zero] at h; exact h
    rw [h2_one, one_mul]
  have hch_combine : (Real.cosh t : ℂ) ^ (-((α + β + 1 : ℂ) - Complex.I * lam)) *
        (Real.cosh t : ℂ) ^ (-2 * (Complex.I * lam)) =
      (Real.cosh t : ℂ) ^ (-((α + β + 1 : ℂ) + Complex.I * lam)) := by
    rw [← ofReal_cpow_add (Real.cosh_pos t)]; congr 1; ring
  rw [harishChandraC_def α β lam, harishChandraC_def α β (-lam)]
  have hneg1 : (α + β + 1 : ℂ) - Complex.I * (-lam) = (α + β + 1 : ℂ) + Complex.I * lam := by ring
  have hneg2 : (((α + β + 1 : ℂ) + Complex.I * (-lam)) / 2) = a := by dsimp [a]; ring
  have hneg3 : (((α - β + 1 : ℂ) + Complex.I * (-lam)) / 2) = b := by dsimp [b]; ring
  rw [hneg1, hneg2, hneg3]
  set H₁ := ordinaryHypergeometric a b (1 - Complex.I * lam) (((Real.cosh t) ^ (-2 : ℤ) : ℝ) : ℂ)
  set H₂ := ordinaryHypergeometric (((α + β + 1 : ℂ) + Complex.I * lam) / 2)
    (((α - β + 1 : ℂ) + Complex.I * lam) / 2) (1 + Complex.I * lam)
    (((Real.cosh t) ^ (-2 : ℤ) : ℝ) : ℂ)
  set Gc := Complex.Gamma c; set Gl := Complex.Gamma (Complex.I * lam)
  set Gnl := Complex.Gamma (Complex.I * (-lam))
  set Gp := Complex.Gamma (((α + β + 1 : ℂ) + Complex.I * lam) / 2)
  set Gm := Complex.Gamma (((α - β + 1 : ℂ) + Complex.I * lam) / 2)
  set Ga := Complex.Gamma a; set Gb := Complex.Gamma b
  set w₁ := (α + β + 1 : ℂ) - Complex.I * lam; set w₂ := (α + β + 1 : ℂ) + Complex.I * lam
  calc (Real.cosh t : ℂ) ^ (-w₁) * ((Gc * Gl / (Gm * Gp)) * H₁ +
          (Real.cosh t : ℂ) ^ (-2 * (Complex.I * lam)) * (Gc * Gnl / (Ga * Gb)) * H₂)
      = (Gc * Gl / (Gp * Gm)) * (Real.cosh t : ℂ) ^ (-w₁) * H₁ + (Gc * Gnl / (Ga * Gb)) *
          ((Real.cosh t : ℂ) ^ (-w₁) * (Real.cosh t : ℂ) ^ (-2 * (Complex.I * lam))) * H₂ := by
        rw [show Gm * Gp = Gp * Gm from mul_comm _ _]; ring
    _ = (Gc * Gl / (Gp * Gm)) * ((2 : ℂ) ^ w₁ * ((2 * Real.cosh t : ℝ) : ℂ) ^ (-w₁)) * H₁ +
          (Gc * Gnl / (Ga * Gb)) * ((2 : ℂ) ^ w₂ * ((2 * Real.cosh t : ℝ) : ℂ) ^ (-w₂)) * H₂ := by
        rw [hch_combine, ← h2_cancel w₁, ← h2_cancel w₂]
    _ = ((2 : ℂ) ^ w₁ * Gc * Gl / (Gp * Gm)) * ((2 * Real.cosh t : ℝ) : ℂ) ^ (-w₁) * H₁ +
          ((2 : ℂ) ^ w₂ * Gc * Gnl / (Ga * Gb)) * ((2 * Real.cosh t : ℝ) : ℂ) ^ (-w₂) * H₂ := by
        ring

/-! ### 3. Uniform Remainder Estimates Near $1$ -/

private lemma abs_log_one_add_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.log (1 + u)| ≤ 2 * |u| := by
  have hu_bounds := abs_le.mp hu
  have h1u_pos : 0 < 1 + u := by linarith
  rcases le_total 0 u with hu_nn | hu_neg
  · rw [abs_of_nonneg (Real.log_nonneg (by linarith)), abs_of_nonneg hu_nn]
    have hle : Real.log (1 + u) ≤ u := by
      calc Real.log (1 + u) ≤ Real.log (Real.exp u) :=
            Real.log_le_log h1u_pos (by linarith [Real.add_one_le_exp u])
        _ = u := Real.log_exp u
    linarith
  · rw [abs_of_nonpos (Real.log_nonpos h1u_pos.le (by linarith)), abs_of_nonpos hu_neg,
      ← Real.log_inv]
    have hinv_eq : (1 + u)⁻¹ = 1 + (-u) / (1 + u) := by field_simp [h1u_pos.ne']; ring
    rw [hinv_eq]
    have hle1 : Real.log (1 + (-u) / (1 + u)) ≤ (-u) / (1 + u) := by
      calc Real.log (1 + (-u) / (1 + u)) ≤ Real.log (Real.exp ((-u) / (1 + u))) :=
            Real.log_le_log (by rw [← hinv_eq]; positivity)
              (by linarith [Real.add_one_le_exp ((-u) / (1 + u))])
        _ = (-u) / (1 + u) := Real.log_exp _
    exact hle1.trans ((div_le_iff₀ h1u_pos).mpr (by nlinarith))

private lemma norm_one_add_cpow_sub_one_le {u : ℝ} (hu : |u| ≤ 1 / 2) (s : ℂ) :
    ‖((1 + u : ℝ) : ℂ) ^ s - 1‖ ≤ 2 * ‖s‖ * Real.exp ‖s‖ * |u| := by
  have h1u_pos : 0 < 1 + u := by linarith [(abs_le.mp hu).1]
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr h1u_pos.ne'),
    ← Complex.ofReal_log h1u_pos.le]
  set z : ℂ := ((Real.log (1 + u) : ℝ) : ℂ) * s
  have hsum1 := Complex.norm_exp_sub_sum_le_norm_mul_exp z 1
  simp only [range_one, sum_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
    pow_one] at hsum1
  have hz_norm : ‖z‖ ≤ 2 * ‖s‖ * |u| := by
    dsimp [z]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    nlinarith [abs_log_one_add_le hu, norm_nonneg s]
  have hz_le_s : ‖z‖ ≤ ‖s‖ := by nlinarith [norm_nonneg s]
  calc ‖Complex.exp z - 1‖ ≤ ‖z‖ * Real.exp ‖z‖ := hsum1
    _ ≤ (2 * ‖s‖ * |u|) * Real.exp ‖s‖ :=
        mul_le_mul hz_norm (Real.exp_le_exp.mpr hz_le_s) (Real.exp_pos _).le (by positivity)
    _ = 2 * ‖s‖ * Real.exp ‖s‖ * |u| := by ring

private lemma norm_ascPochhammer_le_of_norm_le' {N : ℕ} (hN : (1 : ℝ) < N) {y : ℂ}
    (hy : ‖y‖ ≤ N) {M n : ℕ} (hn : n ≤ M) :
    ‖(ascPochhammer ℂ n).eval y‖ ≤ (ascPochhammer ℝ M).eval (N : ℝ) := by
  have hpos_poch : ∀ k : ℕ, 0 < (ascPochhammer ℝ k).eval (N : ℝ) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [ascPochhammer_succ_eval]
      exact mul_pos ih (add_pos_of_pos_of_nonneg (lt_trans zero_lt_one hN) (Nat.cast_nonneg k))
  have h1 : ∀ m : ℕ, ‖(ascPochhammer ℂ m).eval y‖ ≤ (ascPochhammer ℝ m).eval (N : ℝ) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, norm_mul]
      refine mul_le_mul ih ?_ (norm_nonneg _) (hpos_poch m).le
      calc ‖y + (m : ℂ)‖ ≤ ‖y‖ + ‖(m : ℂ)‖ := norm_add_le y (m : ℂ)
        _ = ‖y‖ + (m : ℝ) := by rw [Complex.norm_natCast]
        _ ≤ (N : ℝ) + m := by linarith
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  refine (h1 n).trans ?_
  induction d with
  | zero => simp
  | succ d ihd =>
    rw [← add_assoc, ascPochhammer_succ_eval]
    calc (ascPochhammer ℝ n).eval (N : ℝ)
        ≤ (ascPochhammer ℝ (n + d)).eval (N : ℝ) * 1 := by
          rw [mul_one]; exact ihd (Nat.le_add_right n d)
      _ ≤ (ascPochhammer ℝ (n + d)).eval (N : ℝ) * ((N : ℝ) + ↑(n + d)) :=
          mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α := ℝ) (n + d)])
            (hpos_poch (n + d)).le

private lemma norm_hgCoeff_bound_two {a b c : ℂ} (hc : ∀ n : ℕ, c + n ≠ 0) :
    ∃ η C : ℝ, 0 < η ∧ 0 < C ∧ ∀ {u₀ v₀ w₀ : ℂ}, ‖u₀ - a‖ < η → ‖v₀ - b‖ < η → ‖w₀ - c‖ < η →
        ∀ n : ℕ, ‖ordinaryHypergeometricCoefficient u₀ v₀ w₀ n‖ ≤ C * (2 : ℝ) ^ n := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max (‖a‖ + 1) (max (‖b‖ + 1) (‖c‖ + 1)))
  have hNa : ‖a‖ + 1 < N := lt_of_le_of_lt (le_max_left _ _) hN
  have hNb : ‖b‖ + 1 < N := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hN
  have hNc : ‖c‖ + 1 < N := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hN
  have hN1 : (1 : ℝ) < N := lt_of_le_of_lt (by linarith [norm_nonneg a]) hNa
  have hN2 : (N : ℝ) ≤ (N : ℝ) ^ 2 := by
    simpa [sq] using mul_le_mul_of_nonneg_right hN1.le (by positivity : (0 : ℝ) ≤ N)
  obtain ⟨M, hM⟩ := exists_nat_gt (8 * ((N : ℝ) ^ 2))
  have hM_pos : 0 < M := by exact_mod_cast (by linarith : (0 : ℝ) < M)
  obtain ⟨δ, hδ_pos, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ j < M, δ ≤ ‖c + j‖ := by
    obtain ⟨j, _, hmin⟩ := exists_min_image (range M) (fun n ↦ ‖c + n‖)
      (nonempty_range_iff.mpr hM_pos.ne')
    exact ⟨‖c + j‖, norm_pos_iff.mpr (hc j), fun n hn ↦ hmin n (mem_range.mpr hn)⟩
  set η : ℝ := min (1 / 2) (δ / 2)
  have hmin_pos : 0 < min (δ / 2) 1 := lt_min (half_pos hδ_pos) one_pos
  have hpoch_pos : 0 < (ascPochhammer ℝ M).eval (N : ℝ) := by
    have hp : ∀ k : ℕ, 0 < (ascPochhammer ℝ k).eval (N : ℝ) := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih => rw [ascPochhammer_succ_eval]; exact mul_pos ih (by positivity)
    exact hp M
  set C : ℝ := ((ascPochhammer ℝ M).eval (N : ℝ) ^ 2) / ((min (δ / 2) 1) ^ M)
  refine ⟨η, C, lt_min (by norm_num) (half_pos hδ_pos), by positivity, ?_⟩
  intro u₀ v₀ w₀ hu₀ hv₀ hw₀
  have hη1 : η ≤ 1 / 2 := min_le_left _ _; have hη2 : η ≤ δ / 2 := min_le_right _ _
  have hu_le : ‖u₀‖ ≤ N := by
    have htri := norm_add_le (u₀ - a) a; rw [sub_add_cancel] at htri; linarith
  have hv_le : ‖v₀‖ ≤ N := by
    have htri := norm_add_le (v₀ - b) b; rw [sub_add_cancel] at htri; linarith
  have hw_le : ‖w₀‖ ≤ N := by
    have htri := norm_add_le (w₀ - c) c; rw [sub_add_cancel] at htri; linarith
  have hlow_j : ∀ j < M, min (δ / 2) 1 ≤ ‖w₀ + j‖ := fun j hj ↦ by
    have htri := norm_add_le (w₀ + (j : ℂ)) (c - w₀)
    rw [show w₀ + (j : ℂ) + (c - w₀) = c + (j : ℂ) by ring, norm_sub_rev] at htri
    exact (min_le_left _ _).trans (by linarith [hδ j hj])
  have hhigh_j : ∀ j : ℕ, M ≤ j → (j : ℝ) - N ≤ ‖w₀ + j‖ := fun j _ ↦ by
    have htri := norm_add_le (w₀ + (j : ℂ)) (-w₀)
    rw [add_neg_cancel_comm, Complex.norm_natCast, norm_neg] at htri; linarith
  have hle_M : ∀ n ≤ M, ‖ordinaryHypergeometricCoefficient u₀ v₀ w₀ n‖ ≤ C * (2 : ℝ) ^ n := by
    intro n hn
    have hden_c : (min (δ / 2) 1) ^ M ≤ ‖(ascPochhammer ℂ n).eval w₀‖ := by
      have h1 : ∀ m ≤ M, (min (δ / 2) 1) ^ m ≤ ‖(ascPochhammer ℂ m).eval w₀‖ := fun m hm ↦ by
        induction m with
        | zero => simp
        | succ m ih =>
          rw [pow_succ, ascPochhammer_succ_eval, norm_mul]
          exact mul_le_mul (ih (by omega)) (hlow_j m (by omega)) hmin_pos.le (norm_nonneg _)
      exact (pow_le_pow_of_le_one hmin_pos.le (min_le_right _ _) hn).trans (h1 n hn)
    have hbase : ‖ordinaryHypergeometricCoefficient u₀ v₀ w₀ n‖ ≤ C := by
      simp only [ordinaryHypergeometricCoefficient, norm_mul, norm_inv]
      have h1 : ‖(n ! : ℂ)‖⁻¹ ≤ 1 := by
        rw [Complex.norm_natCast]
        exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos n)
      have h3 := mul_le_mul h1 (norm_ascPochhammer_le_of_norm_le' hN1 hu_le hn)
        (norm_nonneg _) zero_le_one
      have h4 := mul_le_mul h3 (norm_ascPochhammer_le_of_norm_le' hN1 hv_le hn)
        (norm_nonneg _) (by positivity)
      exact (mul_le_mul h4 (inv_anti₀ (pow_pos hmin_pos M) hden_c)
        (inv_nonneg.mpr (norm_nonneg _)) (by positivity)).trans_eq (by dsimp only [C]; ring)
    exact hbase.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))
  intro n
  by_cases hn : n ≤ M
  · exact hle_M n hn
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (by omega : M ≤ n)
    clear hn; induction d with
    | zero => simpa using hle_M M le_rfl
    | succ d ih =>
      have hmn : M ≤ M + d := by omega
      have hmnR : (M : ℝ) ≤ (M + d : ℕ) := by exact_mod_cast hmn
      have hw_pos : (0 : ℝ) < ((M + d : ℕ) : ℝ) - N := by linarith
      have hwn_ne : w₀ + ((M + d : ℕ) : ℂ) ≠ 0 :=
        norm_pos_iff.mp (hw_pos.trans_le (hhigh_j (M + d) hmn))
      have hrec : ‖ordinaryHypergeometricCoefficient u₀ v₀ w₀ (M + (d + 1))‖ =
          ‖ordinaryHypergeometricCoefficient u₀ v₀ w₀ (M + d)‖ *
            (‖u₀ + ((M + d : ℕ) : ℂ)‖ * ‖v₀ + ((M + d : ℕ) : ℂ)‖ /
              ((((M + d : ℕ) : ℝ) + 1) * ‖w₀ + ((M + d : ℕ) : ℂ)‖)) := by
        rw [show M + (d + 1) = (M + d) + 1 by omega]
        simp only [ordinaryHypergeometricCoefficient, Nat.factorial_succ, ascPochhammer_succ_eval,
          Nat.cast_mul, Nat.cast_add, Nat.cast_one, norm_mul, norm_inv]
        have hmd1 : ‖(M : ℂ) + d + 1‖ = (M : ℝ) + d + 1 := by
          rw [← Nat.cast_add, ← Nat.cast_one (R := ℂ), ← Nat.cast_add, Complex.norm_natCast]
          push_cast; ring
        rw [hmd1]
        have hwn' : w₀ + ((M : ℂ) + d) ≠ 0 := by push_cast at hwn_ne; exact hwn_ne
        field_simp [Nat.cast_ne_zero.mpr (M + d).factorial_ne_zero, norm_ne_zero_iff.mpr hwn']
      have hratio : ‖u₀ + ((M + d : ℕ) : ℂ)‖ * ‖v₀ + ((M + d : ℕ) : ℂ)‖ /
          ((((M + d : ℕ) : ℝ) + 1) * ‖w₀ + ((M + d : ℕ) : ℂ)‖) ≤ 2 := by
        set nR : ℝ := ((M + d : ℕ) : ℝ)
        have hn_norm : ‖((M + d : ℕ) : ℂ)‖ = nR := Complex.norm_natCast _
        have ha_bd : ‖u₀ + ((M + d : ℕ) : ℂ)‖ ≤ nR + N := by
          linarith [norm_add_le u₀ ((M + d : ℕ) : ℂ)]
        have hb_bd : ‖v₀ + ((M + d : ℕ) : ℂ)‖ ≤ nR + N := by
          linarith [norm_add_le v₀ ((M + d : ℕ) : ℂ)]
        have hnum := mul_le_mul ha_bd hb_bd (norm_nonneg _) (by positivity)
        have hden := mul_le_mul_of_nonneg_left (hhigh_j (M + d) hmn)
          (by positivity : (0 : ℝ) ≤ nR + 1)
        rw [div_le_iff₀ (mul_pos (by positivity) (hw_pos.trans_le (hhigh_j (M + d) hmn)))]
        have hquad : (nR + N) * (nR + N) ≤ 2 * ((nR + 1) * (nR - N)) := by
          have hq1 : (nR + N) * (nR + N) ≤ (7 / 6 * nR) * (7 / 6 * nR) :=
            mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
          have hq2 : (7 / 6 * nR) * (7 / 6 * nR) ≤ 2 * (nR * (5 / 6 * nR)) := by
            have hsq_nn : 0 ≤ nR * nR := by positivity
            linarith [show (7 / 6 * nR) * (7 / 6 * nR) = (49 / 36) * (nR * nR) by ring,
              show 2 * (nR * (5 / 6 * nR)) = (60 / 36) * (nR * nR) by ring]
          have hq3 : 2 * (nR * (5 / 6 * nR)) ≤ 2 * ((nR + 1) * (nR - N)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)) zero_le_two
          exact hq1.trans (hq2.trans hq3)
        exact hnum.trans (hquad.trans (mul_le_mul_of_nonneg_left hden zero_le_two))
      rw [hrec, show M + (d + 1) = (M + d) + 1 by omega, pow_succ, ← mul_assoc]
      exact mul_le_mul ih hratio (by positivity) (by positivity)

private lemma compact_hg_sub_one_bound {K : Set ℂ} (hK : IsCompact K)
    {a b c : ℂ → ℂ} (ha : Continuous a) (hb : Continuous b) (hc : Continuous c)
    (hc_ne : ∀ w ∈ K, ∀ n : ℕ, c w + n ≠ 0) :
    ∃ C > 0, ∀ w ∈ K, ∀ z : ℂ, ‖z‖ ≤ 1 / 4 →
      ‖ordinaryHypergeometric (a w) (b w) (c w) z - 1‖ ≤ C * ‖z‖ := by
  have hex : ∀ p : K, ∃ η C : ℝ, 0 < η ∧ 0 < C ∧ ∀ w : ℂ,
      ‖a w - a p.1‖ < η → ‖b w - b p.1‖ < η → ‖c w - c p.1‖ < η →
        ∀ n : ℕ, ‖ordinaryHypergeometricCoefficient (a w) (b w) (c w) n‖ ≤ C * (2 : ℝ) ^ n :=
    fun p ↦ by
      obtain ⟨η, C, hη, hC, hbd⟩ :=
        norm_hgCoeff_bound_two (a := a p.1) (b := b p.1) (c := c p.1) (hc_ne p.1 p.2)
      exact ⟨η, C, hη, hC, fun w h1 h2 h3 n ↦ hbd h1 h2 h3 n⟩
  choose ηf Cf hηf hCf hCf_bd using hex
  let U : K → Set ℂ := fun p ↦
    {w : ℂ | ‖a w - a p.1‖ < ηf p ∧ ‖b w - b p.1‖ < ηf p ∧ ‖c w - c p.1‖ < ηf p}
  have hU_open : ∀ p : K, IsOpen (U p) := fun p ↦
    (isOpen_lt (Continuous.norm (ha.sub (continuous_const : Continuous fun _ ↦ a p.1)))
      continuous_const).inter
      ((isOpen_lt (Continuous.norm (hb.sub (continuous_const : Continuous fun _ ↦ b p.1)))
        continuous_const).inter
        (isOpen_lt (Continuous.norm (hc.sub (continuous_const : Continuous fun _ ↦ c p.1)))
          continuous_const))
  have hcov : K ⊆ ⋃ p : K, U p := fun w hw ↦ Set.mem_iUnion.mpr ⟨⟨w, hw⟩, by simp [U, hηf ⟨w, hw⟩]⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U hU_open hcov
  set C_tot : ℝ := 1 + ∑ p ∈ t, 4 * Cf p
  have hC_pos : 0 < C_tot := by
    have hsum_nn : 0 ≤ ∑ p ∈ t, 4 * Cf p :=
      Finset.sum_nonneg fun p _ ↦ mul_nonneg (by norm_num) (hCf p).le
    dsimp [C_tot]; linarith
  refine ⟨C_tot, hC_pos, fun w hw z hz ↦ ?_⟩
  have hw_cov := ht hw; simp only [Set.mem_iUnion] at hw_cov
  obtain ⟨p, hpt, hwp⟩ := hw_cov
  have hs := hasSum_ordinaryHypergeometric (a w) (b w) (c w) (by linarith : ‖z‖ < 1)
  have h0 : ordinaryHypergeometricCoefficient (a w) (b w) (c w) 0 * z ^ 0 = 1 := by
    simp [ordinaryHypergeometricCoefficient]
  have hsub_eq : ordinaryHypergeometric (a w) (b w) (c w) z - 1 =
      ∑' m : ℕ, ordinaryHypergeometricCoefficient (a w) (b w) (c w) (m + 1) * z ^ (m + 1) := by
    rw [← hs.tsum_eq, hs.summable.tsum_eq_zero_add, h0, add_sub_cancel_left]
  rw [hsub_eq]
  have hterm_bd : ∀ m : ℕ,
      ‖ordinaryHypergeometricCoefficient (a w) (b w) (c w) (m + 1) * z ^ (m + 1)‖ ≤
        (2 * Cf p * ‖z‖) * (1 / 2 : ℝ) ^ m := fun m ↦ by
    rw [norm_mul, norm_pow]
    have hc_m := hCf_bd p w hwp.1 hwp.2.1 hwp.2.2 (m + 1)
    have hpow_z : (2 : ℝ) ^ (m + 1) * ‖z‖ ^ (m + 1) ≤ 2 * ‖z‖ * (1 / 2 : ℝ) ^ m := by
      calc (2 : ℝ) ^ (m + 1) * ‖z‖ ^ (m + 1) = (2 * ‖z‖) ^ m * (2 * ‖z‖) := by
            rw [← mul_pow, pow_succ]
        _ ≤ (1 / 2 : ℝ) ^ m * (2 * ‖z‖) := mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (by positivity) (by linarith : 2 * ‖z‖ ≤ 1 / 2) m) (by positivity)
        _ = 2 * ‖z‖ * (1 / 2 : ℝ) ^ m := mul_comm _ _
    calc ‖ordinaryHypergeometricCoefficient (a w) (b w) (c w) (m + 1)‖ * ‖z‖ ^ (m + 1)
        ≤ (Cf p * (2 : ℝ) ^ (m + 1)) * ‖z‖ ^ (m + 1) :=
          mul_le_mul_of_nonneg_right hc_m (pow_nonneg (norm_nonneg z) _)
      _ = Cf p * ((2 : ℝ) ^ (m + 1) * ‖z‖ ^ (m + 1)) := by ring
      _ ≤ Cf p * (2 * ‖z‖ * (1 / 2 : ℝ) ^ m) := mul_le_mul_of_nonneg_left hpow_z (hCf p).le
      _ = (2 * Cf p * ‖z‖) * (1 / 2 : ℝ) ^ m := by ring
  have hgeom : Summable (fun m : ℕ ↦ (2 * Cf p * ‖z‖) * (1 / 2 : ℝ) ^ m) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have htail_sum : Summable (fun m : ℕ ↦
      ‖ordinaryHypergeometricCoefficient (a w) (b w) (c w) (m + 1) * z ^ (m + 1)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_bd hgeom
  have h4Cp_le : 4 * Cf p ≤ C_tot := by
    have hle_sum : 4 * Cf p ≤ ∑ q ∈ t, 4 * Cf q :=
      Finset.single_le_sum (fun q _ ↦ mul_nonneg (by norm_num) (hCf q).le) hpt
    dsimp [C_tot]; linarith
  calc ‖∑' m : ℕ, ordinaryHypergeometricCoefficient (a w) (b w) (c w) (m + 1) * z ^ (m + 1)‖
      ≤ ∑' m : ℕ, ‖ordinaryHypergeometricCoefficient (a w) (b w) (c w) (m + 1) * z ^ (m + 1)‖ :=
        norm_tsum_le_tsum_norm htail_sum
    _ ≤ ∑' m : ℕ, (2 * Cf p * ‖z‖) * (1 / 2 : ℝ) ^ m := htail_sum.tsum_le_tsum hterm_bd hgeom
    _ = (2 * Cf p * ‖z‖) * ∑' m : ℕ, (1 / 2 : ℝ) ^ m := tsum_mul_left
    _ = (2 * Cf p * ‖z‖) * (1 - 1 / 2 : ℝ)⁻¹ := by
        rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    _ = (4 * Cf p) * ‖z‖ := by norm_num; ring
    _ ≤ C_tot * ‖z‖ := mul_le_mul_of_nonneg_right h4Cp_le (norm_nonneg z)

private lemma norm_mul_sub_one_le {z₁ z₂ : ℂ} {B₁ B₂ u : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (h₁ : ‖z₁ - 1‖ ≤ B₁ * u) (h₂ : ‖z₂ - 1‖ ≤ B₂ * u) :
    ‖z₁ * z₂ - 1‖ ≤ (B₁ + B₂ + B₁ * B₂) * u := by
  rw [show z₁ * z₂ - 1 = (z₁ - 1) + (z₂ - 1) + (z₁ - 1) * (z₂ - 1) by ring]
  have hprod : ‖(z₁ - 1) * (z₂ - 1)‖ ≤ B₁ * B₂ * u := by
    rw [norm_mul]
    calc ‖z₁ - 1‖ * ‖z₂ - 1‖ ≤ (B₁ * u) * (B₂ * u) :=
          mul_le_mul h₁ h₂ (norm_nonneg _) (by positivity)
      _ = B₁ * B₂ * (u * u) := by ring
      _ ≤ B₁ * B₂ * (u * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu1 hu0) (by positivity)
      _ = B₁ * B₂ * u := by ring
  calc ‖(z₁ - 1) + (z₂ - 1) + (z₁ - 1) * (z₂ - 1)‖
      ≤ ‖(z₁ - 1) + (z₂ - 1)‖ + ‖(z₁ - 1) * (z₂ - 1)‖ := norm_add_le _ _
    _ ≤ ‖z₁ - 1‖ + ‖z₂ - 1‖ + ‖(z₁ - 1) * (z₂ - 1)‖ := by gcongr; exact norm_add_le _ _
    _ ≤ B₁ * u + B₂ * u + B₁ * B₂ * u := by linarith
    _ = (B₁ + B₂ + B₁ * B₂) * u := by ring

private lemma cosh_inv_sq_le_four_exp_neg_two (t : ℝ) :
    (Real.cosh t) ^ (-2 : ℤ) ≤ 4 * Real.exp (-2 * t) := by
  have hch_ge : Real.exp t / 2 ≤ Real.cosh t := by rw [Real.cosh_eq]; linarith [Real.exp_pos (-t)]
  have hsq : Real.exp (2 * t) / 4 ≤ Real.cosh t ^ 2 := by
    calc Real.exp (2 * t) / 4 = (Real.exp t / 2) ^ 2 := by
          rw [div_pow, ← Real.exp_nat_mul]; norm_num
      _ ≤ Real.cosh t ^ 2 := pow_le_pow_left₀ (by positivity) hch_ge 2
  rw [zpow_neg, zpow_two, ← sq, show -2 * t = -(2 * t) by ring, Real.exp_neg]
  calc (Real.cosh t ^ 2)⁻¹ ≤ (Real.exp (2 * t) / 4)⁻¹ := inv_anti₀ (by positivity) hsq
    _ = 4 * (Real.exp (2 * t))⁻¹ := by rw [inv_div, div_eq_mul_inv]

private lemma exp_neg_four_le_inv_16 : Real.exp (-4 : ℝ) ≤ 1 / 16 := by
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  have h4 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 4) 5
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h4
  linarith

/-! ### 4. Koornwinder Lower Half-Plane Limit and Two-Sided Bounds -/

private lemma exists_good_circle_radius (lam : ℂ) {r₀ : ℝ} (hr₀_pos : 0 < r₀)
    (hr₀_le : r₀ ≤ 1 / 4) :
    ∃ r : ℝ, 0 < r ∧ r ≤ r₀ ∧ ∀ w ∈ Metric.sphere lam r, ∀ k : ℤ, Complex.I * w ≠ (k : ℂ) := by
  by_cases h1 : ∀ w ∈ Metric.sphere lam r₀, ∀ k : ℤ, Complex.I * w ≠ (k : ℂ)
  · exact ⟨r₀, hr₀_pos, le_rfl, h1⟩
  · push Not at h1
    obtain ⟨w₁, hw₁, k₁, hk₁⟩ := h1
    refine ⟨r₀ / 2, half_pos hr₀_pos, by linarith, fun w₂ hw₂ k₂ hk₂ ↦ ?_⟩
    rw [Metric.mem_sphere, Complex.dist_eq] at hw₁ hw₂
    have hn1 : ‖(k₁ : ℂ) - Complex.I * lam‖ = r₀ := by
      rw [← hk₁, ← mul_sub, norm_mul, norm_I, one_mul, hw₁]
    have hn2 : ‖(k₂ : ℂ) - Complex.I * lam‖ = r₀ / 2 := by
      rw [← hk₂, ← mul_sub, norm_mul, norm_I, one_mul, hw₂]
    have hkne : k₁ ≠ k₂ := fun h ↦ by subst h; linarith
    have hdist_ge1 : (1 : ℝ) ≤ ‖(k₁ : ℂ) - (k₂ : ℂ)‖ := by
      rw [← Complex.ofReal_intCast, ← Complex.ofReal_intCast, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs, ← Int.cast_sub, ← Int.cast_abs]
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hkne)
    have htri : ‖(k₁ : ℂ) - (k₂ : ℂ)‖ ≤ r₀ + r₀ / 2 := by
      calc ‖(k₁ : ℂ) - (k₂ : ℂ)‖
          = ‖((k₁ : ℂ) - Complex.I * lam) - ((k₂ : ℂ) - Complex.I * lam)‖ := by ring_nf
        _ ≤ ‖(k₁ : ℂ) - Complex.I * lam‖ + ‖(k₂ : ℂ) - Complex.I * lam‖ := norm_sub_le _ _
        _ = r₀ + r₀ / 2 := by rw [hn1, hn2]
    linarith

private lemma continuousOn_harishChandraC_of_avoid_poles (α β : ℝ) {K : Set ℂ}
    (hK : ∀ w ∈ K, ∀ k : ℤ, Complex.I * w ≠ k) :
    ContinuousOn (harishChandraC α β) K ∧
      ContinuousOn (fun w : ℂ ↦ harishChandraC α β (-w)) K := by
  have hc_at : ∀ z : ℂ, (∀ k : ℤ, Complex.I * z ≠ k) → ContinuousAt (harishChandraC α β) z :=
    fun z hz ↦ by
      rw [harishChandraC_eq_inv_Gamma α β]
      have hg_cont : ContinuousAt (fun lam : ℂ ↦ Complex.Gamma (Complex.I * lam)) z := by
        have hno : ∀ m : ℕ, Complex.I * z ≠ -(m : ℂ) := fun m hm ↦
          hz (-(m : ℤ)) (by simpa using hm)
        exact ((Complex.differentiableAt_Gamma _ hno).continuousAt).comp
          ((continuous_const : Continuous fun _ ↦ Complex.I).mul continuous_id).continuousAt
      have h1_cont : Continuous (fun lam : ℂ ↦
          Complex.exp (Complex.log 2 * ((α + β + 1 : ℂ) - Complex.I * lam)) *
            Complex.Gamma (α + 1 : ℂ)) :=
        (Complex.continuous_exp.comp ((continuous_const : Continuous fun _ ↦ Complex.log 2).mul
          ((continuous_const : Continuous fun _ ↦ (α + β + 1 : ℂ)).sub
            ((continuous_const : Continuous fun _ ↦ Complex.I).mul continuous_id)))).mul
          continuous_const
      have hinv1 : Continuous (fun lam : ℂ ↦
          (Complex.Gamma (((α + β + 1 : ℂ) + Complex.I * lam) / 2))⁻¹) :=
        Complex.differentiable_one_div_Gamma.continuous.comp
          (((continuous_const : Continuous fun _ ↦ (α + β + 1 : ℂ)).add
            ((continuous_const : Continuous fun _ ↦ Complex.I).mul continuous_id)).div_const 2)
      have hinv2 : Continuous (fun lam : ℂ ↦
          (Complex.Gamma (((α - β + 1 : ℂ) + Complex.I * lam) / 2))⁻¹) :=
        Complex.differentiable_one_div_Gamma.continuous.comp
          (((continuous_const : Continuous fun _ ↦ (α - β + 1 : ℂ)).add
            ((continuous_const : Continuous fun _ ↦ Complex.I).mul continuous_id)).div_const 2)
      exact ((h1_cont.continuousAt.mul hg_cont).mul (hinv1.mul hinv2).continuousAt)
  refine ⟨fun w hw ↦ (hc_at w (hK w hw)).continuousWithinAt, fun w hw ↦ ?_⟩
  have hneg : ∀ k : ℤ, Complex.I * (-w) ≠ k := fun k hk ↦
    hK w hw (-k) (by push_cast; linear_combination -hk)
  exact ((hc_at (-w) hneg).comp continuous_neg.continuousAt).continuousWithinAt

/-- **Koornwinder lower half-plane limit** (`Asymptotics.tex`, Theorem
`\ref{thm:jf-koornwinder}`(i)), valid for ALL $\mathrm{Im}\,\lambda < 0$ including integer
connection poles $i\lambda \in \mathbb{Z}$:
$\lim_{t \to \infty} e^{-(i\lambda - \alpha - \beta - 1)t}\phi_\lambda^{(\alpha, \beta)}(t) =
\mathbf{c}_{\alpha, \beta}(\lambda)$. -/
theorem tendsto_exp_mul_jacobiFunction {α : ℝ} (hα : -1 / 2 < α) (β : ℝ) {lam : ℂ}
    (hlam : lam.im < 0) :
    Tendsto (fun t : ℝ ↦ Complex.exp (-((Complex.I * lam - ((α + β + 1 : ℝ) : ℂ)) * (t : ℂ))) *
        jacobiFunction α β lam t)
      atTop (𝓝 (harishChandraC α β lam)) := by
  set r₀ : ℝ := min (-lam.im / 2) (1 / 4)
  have hr₀_pos : 0 < r₀ := lt_min (by linarith) (by norm_num)
  have hr₀_le : r₀ ≤ 1 / 4 := min_le_right _ _
  obtain ⟨r, hr_pos, hr_le, hr_avoid⟩ := exists_good_circle_radius lam hr₀_pos hr₀_le
  set K : Set ℂ := Metric.sphere lam r
  have hK_compact : IsCompact K := isCompact_sphere lam r
  set η : ℝ := -lam.im / 2
  have hη_pos : 0 < η := by dsimp [η]; linarith
  have him_ball : ∀ w ∈ Metric.closedBall lam r, w.im ≤ -η := fun w hw ↦ by
    rw [Metric.mem_closedBall, Complex.dist_eq] at hw
    have him_le : |w.im - lam.im| ≤ ‖w - lam‖ := by
      simpa [sub_im] using Complex.abs_im_le_norm (w - lam)
    have hr_eta : r ≤ -lam.im / 2 := hr_le.trans (min_le_left _ _)
    dsimp [η]; linarith [(abs_le.mp (him_le.trans hw)).2]
  have hsub_U : Metric.closedBall lam r ⊆ {w : ℂ | w.im < 0} := fun w hw ↦
    lt_of_le_of_lt (him_ball w hw) (by linarith)
  let F : ℝ → ℂ → ℂ := fun t w ↦
    Complex.exp (-((Complex.I * w - ((α + β + 1 : ℝ) : ℂ)) * (t : ℂ))) *
      jacobiFunction α β w t - harishChandraC α β w
  have hF_diff : ∀ t : ℝ, DifferentiableOn ℂ (F t) {w : ℂ | w.im < 0} := fun t ↦ by
    set V : Set ℂ := {w : ℂ | w.im < 0}
    have hV_open : IsOpen V := isOpen_lt Complex.continuous_im continuous_const
    have hd_exp : DifferentiableOn ℂ
        (fun w : ℂ ↦ Complex.exp (-((Complex.I * w - ((α + β + 1 : ℝ) : ℂ)) * (t : ℂ)))) V :=
      (Complex.differentiable_exp.comp
        ((((differentiable_id.const_mul Complex.I).sub
          (differentiable_const ((α + β + 1 : ℝ) : ℂ))).mul_const (t : ℂ)).neg)).differentiableOn
    have hd_pow : DifferentiableOn ℂ
        (fun w : ℂ ↦ (Real.cosh t : ℂ) ^ (-((α + β + 1 : ℂ) - Complex.I * w))) V := by
      have heq : (fun w : ℂ ↦ (Real.cosh t : ℂ) ^ (-((α + β + 1 : ℂ) - Complex.I * w))) =
          fun w : ℂ ↦ Complex.exp (Complex.log (Real.cosh t : ℂ) *
            (-((α + β + 1 : ℂ) - Complex.I * w))) :=
        funext fun _ ↦ Complex.cpow_def_of_ne_zero
          (Complex.ofReal_ne_zero.mpr (Real.cosh_pos t).ne') _
      rw [heq]
      exact (Complex.differentiable_exp.comp
        ((differentiable_const (Complex.log (Real.cosh t : ℂ))).mul
          (((differentiable_const (α + β + 1 : ℂ)).sub
            (differentiable_id.const_mul Complex.I)).neg))).differentiableOn
    have hx_norm : ‖((Real.tanh t ^ 2 : ℝ) : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      linarith [Real.one_sub_tanh_sq t, show 0 < 1 / Real.cosh t ^ 2 by positivity]
    have hd_hg : DifferentiableOn ℂ (fun w : ℂ ↦
        ordinaryHypergeometric (((α + β + 1 : ℂ) - Complex.I * w) / 2)
          (((α - β + 1 : ℂ) - Complex.I * w) / 2) (α + 1 : ℂ)
          ((Real.tanh t ^ 2 : ℝ) : ℂ)) V := by
      refine (Complex.analyticOnNhd_ordinaryHypergeometric_param hV_open
        (((differentiableOn_const (α + β + 1 : ℂ)).sub
          (differentiableOn_id.const_mul Complex.I)).div_const 2)
        (((differentiableOn_const (α - β + 1 : ℂ)).sub
          (differentiableOn_id.const_mul Complex.I)).div_const 2)
        (differentiableOn_const (α + 1 : ℂ)) (fun _ _ n hn ↦ ?_) hx_norm).differentiableOn
      have hre := congrArg Complex.re hn
      simp only [add_re, ofReal_re, one_re, natCast_re, zero_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) n]
    exact (hd_exp.mul (hd_pow.mul hd_hg)).sub (analyticOnNhd_harishChandraC α β).differentiableOn
  obtain ⟨hc_cont1, hc_cont2⟩ := continuousOn_harishChandraC_of_avoid_poles α β hr_avoid
  obtain ⟨M₁, hM₁⟩ := hK_compact.exists_bound_of_continuousOn hc_cont1
  obtain ⟨M₂, hM₂⟩ := hK_compact.exists_bound_of_continuousOn hc_cont2
  obtain ⟨C_hg1, hC_hg1_pos, hC_hg1⟩ := compact_hg_sub_one_bound hK_compact
    (a := fun w : ℂ ↦ ((α + β + 1 : ℂ) - Complex.I * w) / 2)
    (b := fun w : ℂ ↦ ((α - β + 1 : ℂ) - Complex.I * w) / 2)
    (c := fun w : ℂ ↦ 1 - Complex.I * w)
    (((continuous_const.sub (continuous_const.mul continuous_id)).div_const 2))
    (((continuous_const.sub (continuous_const.mul continuous_id)).div_const 2))
    (continuous_const.sub (continuous_const.mul continuous_id))
    (fun w hw n hn ↦ hr_avoid w hw ((n : ℤ) + 1) (by push_cast; linear_combination -hn))
  obtain ⟨C_hg2, hC_hg2_pos, hC_hg2⟩ := compact_hg_sub_one_bound hK_compact
    (a := fun w : ℂ ↦ ((α + β + 1 : ℂ) + Complex.I * w) / 2)
    (b := fun w : ℂ ↦ ((α - β + 1 : ℂ) + Complex.I * w) / 2)
    (c := fun w : ℂ ↦ 1 + Complex.I * w)
    (((continuous_const.add (continuous_const.mul continuous_id)).div_const 2))
    (((continuous_const.add (continuous_const.mul continuous_id)).div_const 2))
    (continuous_const.add (continuous_const.mul continuous_id))
    (fun w hw n hn ↦ hr_avoid w hw (-((n : ℤ) + 1)) (by push_cast; linear_combination hn))
  set S_max : ℝ := ‖(α + β + 1 : ℂ)‖ + (‖lam‖ + r)
  have hS_bd : ∀ w ∈ K, ‖-((α + β + 1 : ℂ) - Complex.I * w)‖ ≤ S_max ∧
      ‖-((α + β + 1 : ℂ) + Complex.I * w)‖ ≤ S_max := fun w hw ↦ by
    have hw_dist : ‖w - lam‖ = r := by simpa [K, Metric.mem_sphere, Complex.dist_eq] using hw
    have hw_norm : ‖w‖ ≤ ‖lam‖ + r := by
      have htri := norm_add_le (w - lam) lam; rw [sub_add_cancel, hw_dist] at htri; linarith
    have hIw : ‖Complex.I * w‖ = ‖w‖ := by rw [norm_mul, norm_I, one_mul]
    refine ⟨?_, ?_⟩
    · rw [norm_neg]
      calc ‖(α + β + 1 : ℂ) - Complex.I * w‖
          ≤ ‖(α + β + 1 : ℂ)‖ + ‖Complex.I * w‖ := norm_sub_le _ _
        _ ≤ S_max := by rw [hIw]; dsimp [S_max]; linarith
    · rw [norm_neg]
      calc ‖(α + β + 1 : ℂ) + Complex.I * w‖
          ≤ ‖(α + β + 1 : ℂ)‖ + ‖Complex.I * w‖ := norm_add_le _ _
        _ ≤ S_max := by rw [hIw]; dsimp [S_max]; linarith
  set B_p : ℝ := 2 * S_max * Real.exp S_max
  have hB_p_nn : 0 ≤ B_p := by dsimp [B_p, S_max]; positivity
  set K_br1 : ℝ := (max M₁ 0) * (B_p + 4 * C_hg1 + B_p * (4 * C_hg1))
  set K_br2 : ℝ := (max M₂ 0) * (1 + B_p + 4 * C_hg2 + B_p * (4 * C_hg2))
  have hF_sphere_bd : ∀ t ≥ 2, ∀ w ∈ K,
      ‖F t w‖ ≤ K_br1 * Real.exp (-2 * t) + K_br2 * Real.exp (-2 * η * t) := by
    intro t ht2 w hw
    have ht_pos : 0 < t := by linarith
    dsimp only [F]
    rw [jacobiFunction_eq_connection hα β (hr_avoid w hw) ht_pos]
    set u : ℝ := Real.exp (-2 * t)
    have hu_pos : 0 < u := Real.exp_pos _
    have hu_le_16 : u ≤ 1 / 16 :=
      (Real.exp_le_exp.mpr (by linarith)).trans exp_neg_four_le_inv_16
    have hu_abs_half : |u| ≤ 1 / 2 := by rw [abs_of_pos hu_pos]; linarith
    have h2cosh : (2 * Real.cosh t : ℝ) = Real.exp t * (1 + u) := by
      dsimp [u]; rw [Real.cosh_eq]
      have hexp_split : Real.exp t * Real.exp (-2 * t) = Real.exp (-t) := by
        rw [← Real.exp_add]; congr 1; ring
      linarith
    have hpow_split : ∀ s : ℂ, ((2 * Real.cosh t : ℝ) : ℂ) ^ s =
          Complex.exp ((t : ℂ) * s) * ((1 + u : ℝ) : ℂ) ^ s := fun s ↦ by
      rw [h2cosh, ofReal_mul_cpow (Real.exp_pos t) (by linarith) s]
      congr 1
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos t).ne'),
        ← Complex.ofReal_log (Real.exp_pos t).le, Real.log_exp]
    set s₁ : ℂ := -((α + β + 1 : ℂ) - Complex.I * w)
    set s₂ : ℂ := -((α + β + 1 : ℂ) + Complex.I * w)
    set z_ch : ℂ := (((Real.cosh t) ^ (-2 : ℤ) : ℝ) : ℂ)
    have hz_ch_norm : ‖z_ch‖ ≤ 4 * u := by
      dsimp [z_ch, u]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (zpow_pos (Real.cosh_pos t) (-2))]
      exact cosh_inv_sq_le_four_exp_neg_two t
    have hz_ch_quarter : ‖z_ch‖ ≤ 1 / 4 := by linarith
    set P₁ : ℂ := ((1 + u : ℝ) : ℂ) ^ s₁; set P₂ : ℂ := ((1 + u : ℝ) : ℂ) ^ s₂
    set H₁ : ℂ := ordinaryHypergeometric (((α + β + 1 : ℂ) - Complex.I * w) / 2)
      (((α - β + 1 : ℂ) - Complex.I * w) / 2) (1 - Complex.I * w) z_ch
    set H₂ : ℂ := ordinaryHypergeometric (((α + β + 1 : ℂ) + Complex.I * w) / 2)
      (((α - β + 1 : ℂ) + Complex.I * w) / 2) (1 + Complex.I * w) z_ch
    have hexp1 : Complex.exp (-((Complex.I * w - ((α + β + 1 : ℝ) : ℂ)) * (t : ℂ))) *
        Complex.exp ((t : ℂ) * s₁) = 1 := by
      rw [← Complex.exp_add, show -((Complex.I * w - ((α + β + 1 : ℝ) : ℂ)) * (t : ℂ)) +
        (t : ℂ) * s₁ = 0 by dsimp [s₁]; push_cast; ring, Complex.exp_zero]
    have hexp2 : Complex.exp (-((Complex.I * w - ((α + β + 1 : ℝ) : ℂ)) * (t : ℂ))) *
        Complex.exp ((t : ℂ) * s₂) = Complex.exp (-2 * Complex.I * w * (t : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; dsimp [s₂]; push_cast; ring
    have halg_F : Complex.exp (-((Complex.I * w - ((α + β + 1 : ℝ) : ℂ)) * (t : ℂ))) *
          (harishChandraC α β w * ((2 * Real.cosh t : ℝ) : ℂ) ^ s₁ * H₁ +
            harishChandraC α β (-w) * ((2 * Real.cosh t : ℝ) : ℂ) ^ s₂ * H₂) -
          harishChandraC α β w =
        harishChandraC α β w * (P₁ * H₁ - 1) +
          harishChandraC α β (-w) * Complex.exp (-2 * Complex.I * w * (t : ℂ)) * (P₂ * H₂) := by
      rw [hpow_split s₁, hpow_split s₂]
      calc Complex.exp (-((Complex.I * w - ((α + β + 1 : ℝ) : ℂ)) * (t : ℂ))) *
            (harishChandraC α β w * (Complex.exp ((t : ℂ) * s₁) * P₁) * H₁ +
              harishChandraC α β (-w) * (Complex.exp ((t : ℂ) * s₂) * P₂) * H₂) -
            harishChandraC α β w
          = harishChandraC α β w *
              ((Complex.exp (-((Complex.I * w - ((α + β + 1 : ℝ) : ℂ)) * (t : ℂ))) *
                  Complex.exp ((t : ℂ) * s₁)) * P₁ * H₁ - 1) +
            harishChandraC α β (-w) *
              (Complex.exp (-((Complex.I * w - ((α + β + 1 : ℝ) : ℂ)) * (t : ℂ))) *
                Complex.exp ((t : ℂ) * s₂)) * (P₂ * H₂) := by ring
        _ = harishChandraC α β w * (P₁ * H₁ - 1) +
              harishChandraC α β (-w) * Complex.exp (-2 * Complex.I * w * (t : ℂ)) *
                (P₂ * H₂) := by rw [hexp1, hexp2, one_mul]
    rw [halg_F]
    have hP1 : ‖P₁ - 1‖ ≤ B_p * u := by
      have h1 := norm_one_add_cpow_sub_one_le hu_abs_half s₁; rw [abs_of_pos hu_pos] at h1
      have hs1_le := (hS_bd w hw).1
      exact h1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul (by linarith) (Real.exp_le_exp.mpr hs1_le)
          (Real.exp_pos _).le (by dsimp [S_max]; positivity)) hu_pos.le)
    have hP2 : ‖P₂ - 1‖ ≤ B_p * u := by
      have h1 := norm_one_add_cpow_sub_one_le hu_abs_half s₂; rw [abs_of_pos hu_pos] at h1
      have hs2_le := (hS_bd w hw).2
      exact h1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul (by linarith) (Real.exp_le_exp.mpr hs2_le)
          (Real.exp_pos _).le (by dsimp [S_max]; positivity)) hu_pos.le)
    have hH1 : ‖H₁ - 1‖ ≤ (4 * C_hg1) * u := (hC_hg1 w hw z_ch hz_ch_quarter).trans
        (by calc C_hg1 * ‖z_ch‖ ≤ C_hg1 * (4 * u) :=
                  mul_le_mul_of_nonneg_left hz_ch_norm hC_hg1_pos.le
              _ = (4 * C_hg1) * u := by ring)
    have hH2 : ‖H₂ - 1‖ ≤ (4 * C_hg2) * u := (hC_hg2 w hw z_ch hz_ch_quarter).trans
        (by calc C_hg2 * ‖z_ch‖ ≤ C_hg2 * (4 * u) :=
                  mul_le_mul_of_nonneg_left hz_ch_norm hC_hg2_pos.le
              _ = (4 * C_hg2) * u := by ring)
    have hPH1 : ‖P₁ * H₁ - 1‖ ≤ (B_p + 4 * C_hg1 + B_p * (4 * C_hg1)) * u :=
      norm_mul_sub_one_le hu_pos.le (by linarith) hB_p_nn (by positivity) hP1 hH1
    have hPH2_sub : ‖P₂ * H₂ - 1‖ ≤ (B_p + 4 * C_hg2 + B_p * (4 * C_hg2)) * u :=
      norm_mul_sub_one_le hu_pos.le (by linarith) hB_p_nn (by positivity) hP2 hH2
    have hPH2 : ‖P₂ * H₂‖ ≤ 1 + B_p + 4 * C_hg2 + B_p * (4 * C_hg2) := by
      have htri := norm_add_le (P₂ * H₂ - 1) 1; rw [sub_add_cancel, norm_one] at htri
      have hle1 : (B_p + 4 * C_hg2 + B_p * (4 * C_hg2)) * u ≤
          B_p + 4 * C_hg2 + B_p * (4 * C_hg2) :=
        mul_le_of_le_one_right (by positivity) (by linarith : u ≤ 1)
      linarith
    have hexp_eta : ‖Complex.exp (-2 * Complex.I * w * (t : ℂ))‖ ≤ Real.exp (-2 * η * t) := by
      rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ?_
      have hre : (-2 * Complex.I * w * (t : ℂ)).re = 2 * w.im * t := by simp [mul_re, mul_im]
      rw [hre]; nlinarith [him_ball w (sphere_subset_closedBall hw)]
    have hc1_le : ‖harishChandraC α β w‖ ≤ max M₁ 0 := (hM₁ w hw).trans (le_max_left _ _)
    have hc2_le : ‖harishChandraC α β (-w)‖ ≤ max M₂ 0 := (hM₂ w hw).trans (le_max_left _ _)
    have hterm1 : ‖harishChandraC α β w * (P₁ * H₁ - 1)‖ ≤ K_br1 * u := by
      rw [norm_mul, show K_br1 * u = (max M₁ 0) * ((B_p + 4 * C_hg1 + B_p * (4 * C_hg1)) * u)
        by dsimp [K_br1]; ring]
      exact mul_le_mul hc1_le hPH1 (norm_nonneg _) (by positivity)
    have hterm2 : ‖harishChandraC α β (-w) * Complex.exp (-2 * Complex.I * w * (t : ℂ)) *
        (P₂ * H₂)‖ ≤ K_br2 * Real.exp (-2 * η * t) := by
      rw [norm_mul, norm_mul]
      calc ‖harishChandraC α β (-w)‖ * ‖Complex.exp (-2 * Complex.I * w * (t : ℂ))‖ * ‖P₂ * H₂‖
          ≤ ((max M₂ 0) * Real.exp (-2 * η * t)) * (1 + B_p + 4 * C_hg2 + B_p * (4 * C_hg2)) :=
            mul_le_mul (mul_le_mul hc2_le hexp_eta (norm_nonneg _) (by positivity)) hPH2
              (norm_nonneg _) (by positivity)
        _ = K_br2 * Real.exp (-2 * η * t) := by dsimp [K_br2]; ring
    exact (norm_add_le _ _).trans (add_le_add hterm1 hterm2)
  have hlim_rhs : Tendsto
      (fun t : ℝ ↦ K_br1 * Real.exp (-2 * t) + K_br2 * Real.exp (-2 * η * t))
      atTop (𝓝 0) := by
    have ht1 : Tendsto (fun t : ℝ ↦ K_br1 * Real.exp (-2 * t)) atTop (𝓝 (K_br1 * 0)) :=
      tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0)))
    have ht2 : Tendsto (fun t : ℝ ↦ K_br2 * Real.exp (-2 * η * t)) atTop (𝓝 (K_br2 * 0)) :=
      tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (by linarith : -2 * η < 0)))
    simpa using ht1.add ht2
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [(Metric.tendsto_nhds.mp hlim_rhs (ε / 2) (half_pos hε)).and
    (eventually_ge_atTop 2)] with t ⟨ht_eps, ht2⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by dsimp [K_br1, K_br2]; positivity)] at ht_eps
  have hF_dc : DiffContOnCl ℂ (F t) (Metric.ball lam r) :=
    ⟨(hF_diff t).mono (ball_subset_closedBall.trans hsub_U),
      (hF_diff t).continuousOn.mono (closure_ball_subset_closedBall.trans hsub_U)⟩
  have hfront : ∀ z ∈ frontier (Metric.ball lam r),
      ‖F t z‖ ≤ K_br1 * Real.exp (-2 * t) + K_br2 * Real.exp (-2 * η * t) := fun z hz ↦ by
    have hcl : z ∈ Metric.closedBall lam r := closure_ball_subset_closedBall hz.1
    have hnball : z ∉ Metric.ball lam r := by
      have hz2 := hz.2; rwa [Metric.isOpen_ball.interior_eq] at hz2
    exact hF_sphere_bd t ht2 z (Metric.mem_sphere.mpr
      (le_antisymm (Metric.mem_closedBall.mp hcl) (not_lt.mp (mt Metric.mem_ball.mpr hnball))))
  have hmmp := Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hF_dc hfront
    (subset_closure (Metric.mem_ball_self hr_pos))
  rw [Complex.dist_eq]; exact lt_of_le_of_lt hmmp (by linarith)

/-- **Two-sided Koornwinder exponential bounds on the lower half-plane** (`Asymptotics.tex`,
Theorem `\ref{thm:jf-koornwinder}`(ii)): when $\alpha, \beta > -1/2$, $\beta - \alpha \le 1$, and
$\mathrm{Im}\,\lambda < 0$, $|\phi_\lambda^{(\alpha, \beta)}(t)| \asymp
e^{(|\mathrm{Im}\,\lambda| - \alpha - \beta - 1)t}$ for large $t$. -/
theorem exists_norm_jacobiFunction_asymp_of_im_neg {α β : ℝ} (hα : -1 / 2 < α)
    (hβ : -1 / 2 < β) (hβα : β - α ≤ 1) {lam : ℂ} (hlam : lam.im < 0) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∃ T : ℝ, ∀ t > T,
      C₁ * Real.exp ((|lam.im| - α - β - 1) * t) ≤ ‖jacobiFunction α β lam t‖ ∧
      ‖jacobiFunction α β lam t‖ ≤ C₂ * Real.exp ((|lam.im| - α - β - 1) * t) := by
  have hc_ne := harishChandraC_ne_zero hα hβ hβα hlam
  set c : ℝ := ‖harishChandraC α β lam‖
  have hc_pos : 0 < c := norm_pos_iff.mpr hc_ne
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp (tendsto_exp_mul_jacobiFunction hα β hlam)
    (c / 2) (half_pos hc_pos)
  refine ⟨c / 2, half_pos hc_pos, 3 * c / 2, by positivity, T, fun t ht ↦ ?_⟩
  have hdist := hT t ht.le; rw [Complex.dist_eq] at hdist
  set g : ℂ := Complex.exp (-((Complex.I * lam - ((α + β + 1 : ℝ) : ℂ)) * (t : ℂ))) *
    jacobiFunction α β lam t
  have hg_lo : c / 2 ≤ ‖g‖ := by
    have htri := norm_sub_norm_le (harishChandraC α β lam) g
    rw [norm_sub_rev] at htri; dsimp [c] at hdist ⊢; linarith
  have hg_hi : ‖g‖ ≤ 3 * c / 2 := by
    have htri := norm_sub_norm_le g (harishChandraC α β lam); dsimp [c] at hdist ⊢; linarith
  have hexp_norm : ‖Complex.exp (-((Complex.I * lam - ((α + β + 1 : ℝ) : ℂ)) * (t : ℂ)))‖ =
      (Real.exp ((|lam.im| - α - β - 1) * t))⁻¹ := by
    rw [Complex.norm_exp, ← Real.exp_neg]; congr 1; rw [abs_of_neg hlam]
    simp only [neg_re, mul_re, sub_re, I_re, I_im, ofReal_re, ofReal_im]
    ring
  have hg_eq : ‖g‖ = (Real.exp ((|lam.im| - α - β - 1) * t))⁻¹ * ‖jacobiFunction α β lam t‖ := by
    dsimp [g]; rw [norm_mul, hexp_norm]
  rw [hg_eq] at hg_lo hg_hi
  have hexp_pos : 0 < Real.exp ((|lam.im| - α - β - 1) * t) := Real.exp_pos _
  refine ⟨?_, ?_⟩
  · calc c / 2 * Real.exp ((|lam.im| - α - β - 1) * t)
        ≤ ((Real.exp ((|lam.im| - α - β - 1) * t))⁻¹ * ‖jacobiFunction α β lam t‖) *
            Real.exp ((|lam.im| - α - β - 1) * t) :=
          mul_le_mul_of_nonneg_right hg_lo hexp_pos.le
      _ = ‖jacobiFunction α β lam t‖ := by field_simp [hexp_pos.ne']
  · calc ‖jacobiFunction α β lam t‖
        = ((Real.exp ((|lam.im| - α - β - 1) * t))⁻¹ * ‖jacobiFunction α β lam t‖) *
            Real.exp ((|lam.im| - α - β - 1) * t) := by field_simp [hexp_pos.ne']
      _ ≤ (3 * c / 2) * Real.exp ((|lam.im| - α - β - 1) * t) :=
          mul_le_mul_of_nonneg_right hg_hi hexp_pos.le

/-- **Two-sided Koornwinder exponential bounds for all $\mathrm{Im}\,\lambda \ne 0$**
(`Asymptotics.tex`, Theorem `\ref{thm:jf-koornwinder}`(ii)). -/
theorem exists_norm_jacobiFunction_asymp_of_im_ne_zero {α β : ℝ} (hα : -1 / 2 < α)
    (hβ : -1 / 2 < β) (hβα : β - α ≤ 1) {lam : ℂ} (hlam : lam.im ≠ 0) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∃ T : ℝ, ∀ t > T,
      C₁ * Real.exp ((|lam.im| - α - β - 1) * t) ≤ ‖jacobiFunction α β lam t‖ ∧
      ‖jacobiFunction α β lam t‖ ≤ C₂ * Real.exp ((|lam.im| - α - β - 1) * t) := by
  rcases lt_or_gt_of_ne hlam with hneg | hpos
  · exact exists_norm_jacobiFunction_asymp_of_im_neg hα hβ hβα hneg
  · obtain ⟨C₁, hC₁, C₂, hC₂, T, hbd⟩ :=
      exists_norm_jacobiFunction_asymp_of_im_neg hα hβ hβα (by simp; linarith : (-lam).im < 0)
    have hα_ne : ∀ n : ℕ, (α + 1 : ℝ) + n ≠ 0 := fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]
    refine ⟨C₁, hC₁, C₂, hC₂, T, fun t ht ↦ ?_⟩
    have h := hbd t ht
    rw [jacobiFunction_neg_param hα_ne, neg_im, abs_neg] at h; exact h

/-! ### 5. Wong–Wang Oscillatory Asymptotic on $\mathbb{R} \setminus \{0\}$ -/

/-- **Wong–Wang real-axis oscillatory asymptotic** (`Asymptotics.tex`, Theorem
`\ref{thm:jf-wong-wang}`): for $\alpha > -1/2$, $\beta > -1/2$, and $\lambda \in \mathbb{R}
\setminus \{0\}$, $(\sinh t)^{\alpha + 1/2}(\cosh t)^{\beta + 1/2}
\mathrm{Re}\,\phi_\lambda^{(\alpha, \beta)}(t) = A(\cos(\lambda t + \theta) + \varepsilon(t))$
with $|\varepsilon(t)| \le C e^{-2t}$ for all $t > 0$. -/
theorem exists_wongWang_asymptotic_jacobiFunction {α β : ℝ} (hα : -1 / 2 < α)
    (hβ : -1 / 2 < β) {lam : ℝ} (hlam : lam ≠ 0) :
    ∃ A > 0, ∃ C > 0, ∃ θ : ℝ, ∃ ε : ℝ → ℝ, (∀ t > 0, |ε t| ≤ C * Real.exp (-2 * t)) ∧
      ∀ t > 0, Real.sinh t ^ (α + 1 / 2) * Real.cosh t ^ (β + 1 / 2) *
          (jacobiFunction α β (lam : ℂ) t).re =
          A * (Real.cos (lam * t + θ) + ε t) := by
  have hc_ne : harishChandraC α β (lam : ℂ) ≠ 0 :=
    harishChandraC_ne_zero_of_im_eq_zero hα hβ (Complex.ofReal_im lam)
      (Complex.ofReal_ne_zero.mpr hlam)
  set c₀ : ℂ := (((2 : ℝ) ^ (-(α + β + 1) + 1) : ℝ) : ℂ) * harishChandraC α β (lam : ℂ)
  have hc₀_ne : c₀ ≠ 0 := mul_ne_zero
    (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos two_pos _).ne') hc_ne
  set A : ℝ := ‖c₀‖; have hA_pos : 0 < A := norm_pos_iff.mpr hc₀_ne
  set θ : ℝ := Complex.arg c₀
  have hc₀_polar : c₀ = (A : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I c₀).symm
  let ε : ℝ → ℝ := fun t ↦ (|Real.sinh t| ^ (α + 1 / 2) * Real.cosh t ^ (β + 1 / 2) *
      (jacobiFunction α β (lam : ℂ) t).re) / A - Real.cos (lam * t + θ)
  have hε_id : ∀ t > 0, Real.sinh t ^ (α + 1 / 2) * Real.cosh t ^ (β + 1 / 2) *
        (jacobiFunction α β (lam : ℂ) t).re =
      A * (Real.cos (lam * t + θ) + ε t) := fun t ht ↦ by
    dsimp [ε]; rw [abs_of_pos (Real.sinh_pos_iff.mpr ht)]; field_simp [hA_pos.ne']; ring
  have hε_cont : Continuous ε := by
    have hsh_cont : Continuous (fun t : ℝ ↦ |Real.sinh t| ^ (α + 1 / 2)) :=
      (continuous_abs.comp Real.continuous_sinh).rpow_const fun _ ↦ Or.inr (by linarith)
    have hch_cont : Continuous (fun t : ℝ ↦ Real.cosh t ^ (β + 1 / 2)) :=
      Real.continuous_cosh.rpow_const fun t ↦ Or.inl (Real.cosh_pos t).ne'
    have hj_cont : Continuous (fun t : ℝ ↦ (jacobiFunction α β (lam : ℂ) t).re) :=
      Complex.continuous_re.comp (contDiff_jacobiFunction α β (lam : ℂ) (n := 0)).continuous
    have hcos_cont : Continuous (fun t : ℝ ↦ Real.cos (lam * t + θ)) :=
      Real.continuous_cos.comp ((continuous_const.mul continuous_id).add continuous_const)
    exact (((hsh_cont.mul hch_cont).mul hj_cont).div_const A).sub hcos_cont
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hε_cont.continuousOn : ContinuousOn ε (Set.Icc 0 2))
  obtain ⟨C_hg, hC_hg_pos, hC_hg⟩ := compact_hg_sub_one_bound
    (isCompact_singleton : IsCompact {(lam : ℂ)})
    (a := fun w : ℂ ↦ ((α + β + 1 : ℂ) - Complex.I * w) / 2)
    (b := fun w : ℂ ↦ ((α - β + 1 : ℂ) - Complex.I * w) / 2)
    (c := fun w : ℂ ↦ 1 - Complex.I * w)
    (((continuous_const.sub (continuous_const.mul continuous_id)).div_const 2))
    (((continuous_const.sub (continuous_const.mul continuous_id)).div_const 2))
    (continuous_const.sub (continuous_const.mul continuous_id))
    (fun w hw n hn ↦ by
      rw [Set.mem_singleton_iff] at hw; subst hw
      exact hlam (by simpa using congrArg Complex.im hn))
  set s₁ : ℂ := ((α + 1 / 2 : ℝ) : ℂ); set s₂ : ℂ := ((β + 1 / 2 : ℝ) : ℂ)
  set s₃ : ℂ := -((α + β + 1 : ℂ) - Complex.I * (lam : ℂ))
  set B₁ : ℝ := 2 * ‖s₁‖ * Real.exp ‖s₁‖; set B₂ : ℝ := 2 * ‖s₂‖ * Real.exp ‖s₂‖
  set B₃ : ℝ := 2 * ‖s₃‖ * Real.exp ‖s₃‖
  set B₁₂ : ℝ := B₁ + B₂ + B₁ * B₂; set B₁₂₃ : ℝ := B₁₂ + B₃ + B₁₂ * B₃
  set C_hi : ℝ := B₁₂₃ + 4 * C_hg + B₁₂₃ * (4 * C_hg)
  set C : ℝ := max (max C_hi (max M₀ 0 * Real.exp 4)) 1
  have hC_pos : 0 < C := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨A, hA_pos, C, hC_pos, θ, ε, fun t ht ↦ ?_, hε_id⟩
  rcases le_or_gt t 2 with ht2 | ht2
  · have hbd0 : |ε t| ≤ max M₀ 0 :=
      (Real.norm_eq_abs (ε t) ▸ hM₀ t ⟨ht.le, ht2⟩).trans (le_max_left M₀ 0)
    calc |ε t| ≤ max M₀ 0 := hbd0
      _ = (max M₀ 0 * Real.exp 4) * Real.exp (-4 : ℝ) := by
          rw [mul_assoc, ← Real.exp_add]; norm_num
      _ ≤ (max M₀ 0 * Real.exp 4) * Real.exp (-2 * t) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
      _ ≤ C * Real.exp (-2 * t) := mul_le_mul_of_nonneg_right
            ((le_max_right _ _).trans (le_max_left _ _)) (Real.exp_pos _).le
  · have hno_int : ∀ k : ℤ, Complex.I * (lam : ℂ) ≠ (k : ℂ) := fun k hk ↦
      hlam (by simpa using congrArg Complex.im hk)
    set u : ℝ := Real.exp (-2 * t); have hu_pos : 0 < u := Real.exp_pos _
    have hu_le_16 : u ≤ 1 / 16 :=
      (Real.exp_le_exp.mpr (by linarith)).trans exp_neg_four_le_inv_16
    have hu_abs_half : |u| ≤ 1 / 2 := by rw [abs_of_pos hu_pos]; linarith
    have hnu_abs_half : |-u| ≤ 1 / 2 := by rw [abs_neg]; exact hu_abs_half
    set z_ch : ℂ := (((Real.cosh t) ^ (-2 : ℤ) : ℝ) : ℂ)
    have hz_ch_norm : ‖z_ch‖ ≤ 4 * u := by
      dsimp [z_ch, u]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (zpow_pos (Real.cosh_pos t) (-2))]
      exact cosh_inv_sq_le_four_exp_neg_two t
    have hz_ch_lt1 : |(Real.cosh t) ^ (-2 : ℤ)| < 1 := by
      rw [abs_of_pos (zpow_pos (Real.cosh_pos t) (-2))]
      linarith [cosh_inv_sq_le_four_exp_neg_two t]
    set Br₁ : ℂ := harishChandraC α β (lam : ℂ) * ((2 * Real.cosh t : ℝ) : ℂ) ^ s₃ *
      ordinaryHypergeometric (((α + β + 1 : ℂ) - Complex.I * (lam : ℂ)) / 2)
        (((α - β + 1 : ℂ) - Complex.I * (lam : ℂ)) / 2) (1 - Complex.I * (lam : ℂ)) z_ch
    have hconj_Br : harishChandraC α β (-(lam : ℂ)) *
          ((2 * Real.cosh t : ℝ) : ℂ) ^ (-((α + β + 1 : ℂ) + Complex.I * (lam : ℂ))) *
          ordinaryHypergeometric (((α + β + 1 : ℂ) + Complex.I * (lam : ℂ)) / 2)
            (((α - β + 1 : ℂ) + Complex.I * (lam : ℂ)) / 2) (1 + Complex.I * (lam : ℂ)) z_ch =
        starRingEnd ℂ Br₁ := by
      dsimp [Br₁, z_ch, s₃]
      have hcl : -(lam : ℂ) = -starRingEnd ℂ (lam : ℂ) := by simp
      rw [hcl, harishChandraC_conj, map_mul, map_mul]
      congr 1
      · congr 1
        have hpos2c : 0 < 2 * Real.cosh t := by positivity
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpos2c.ne'),
          Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpos2c.ne'),
          ← Complex.ofReal_log hpos2c.le, ← Complex.exp_conj, map_mul, Complex.conj_ofReal]
        congr 2; simp [Complex.conj_I]; ring
      · have hconj_hg : ∀ (p q r : ℂ) {y : ℝ}, |y| < 1 →
            starRingEnd ℂ (ordinaryHypergeometric p q r (y : ℂ)) =
              ordinaryHypergeometric (starRingEnd ℂ p) (starRingEnd ℂ q)
                (starRingEnd ℂ r) (y : ℂ) := fun p q r {y} hy ↦ by
          have hy_n : ‖(y : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_eq_abs]
          have hs_p := hasSum_ordinaryHypergeometric p q r hy_n
          have hs_c := hasSum_ordinaryHypergeometric (starRingEnd ℂ p) (starRingEnd ℂ q)
            (starRingEnd ℂ r) hy_n
          have hp_eval : ∀ (m : ℕ) (v : ℂ), starRingEnd ℂ ((ascPochhammer ℂ m).eval v) =
                (ascPochhammer ℂ m).eval (starRingEnd ℂ v) := fun m v ↦ by
            induction m with
            | zero => simp
            | succ m ih => simp [ascPochhammer_succ_eval, ih]
          refine tendsto_nhds_unique ((Complex.continuous_conj.tendsto _).comp hs_p)
            (hs_c.congr fun s ↦ ?_)
          dsimp only [Function.comp_apply]; rw [map_sum]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          simp only [ordinaryHypergeometricCoefficient, map_mul, map_inv₀, map_natCast, map_pow,
            Complex.conj_ofReal, hp_eval]
        have hp1 : (((α + β + 1 : ℂ) + Complex.I * (lam : ℂ)) / 2) =
            starRingEnd ℂ (((α + β + 1 : ℂ) - Complex.I * (lam : ℂ)) / 2) := by
          simp only [map_div₀, map_sub, map_add, map_mul, Complex.conj_ofReal, map_one,
            map_ofNat, Complex.conj_I]; ring
        have hq1 : (((α - β + 1 : ℂ) + Complex.I * (lam : ℂ)) / 2) =
            starRingEnd ℂ (((α - β + 1 : ℂ) - Complex.I * (lam : ℂ)) / 2) := by
          simp only [map_div₀, map_sub, map_add, map_mul, Complex.conj_ofReal, map_one,
            map_ofNat, Complex.conj_I]; ring
        have hr1 : (1 + Complex.I * (lam : ℂ)) =
            starRingEnd ℂ (1 - Complex.I * (lam : ℂ)) := by
          simp only [map_sub, map_mul, Complex.conj_ofReal, map_one, Complex.conj_I]; ring
        rw [hconj_hg _ _ _ hz_ch_lt1, hp1, hq1, hr1]
    have hj_re : (jacobiFunction α β (lam : ℂ) t).re = 2 * Br₁.re := by
      rw [jacobiFunction_eq_connection hα β hno_int ht]
      change (Br₁ + _).re = 2 * Br₁.re; rw [hconj_Br, Complex.add_re, Complex.conj_re]; ring
    set G₁ : ℂ := ((1 + (-u) : ℝ) : ℂ) ^ s₁; set G₂ : ℂ := ((1 + u : ℝ) : ℂ) ^ s₂
    set G₃ : ℂ := ((1 + u : ℝ) : ℂ) ^ s₃
    set G₄ : ℂ := ordinaryHypergeometric (((α + β + 1 : ℂ) - Complex.I * (lam : ℂ)) / 2)
      (((α - β + 1 : ℂ) - Complex.I * (lam : ℂ)) / 2) (1 - Complex.I * (lam : ℂ)) z_ch
    have hexp_split : Real.exp t * Real.exp (-2 * t) = Real.exp (-t) := by
      rw [← Real.exp_add]; congr 1; ring
    have hsh_split : Real.sinh t = (Real.exp t / 2) * (1 + (-u)) := by
      dsimp [u]; rw [Real.sinh_eq]; linarith
    have hch_split : Real.cosh t = (Real.exp t / 2) * (1 + u) := by
      dsimp [u]; rw [Real.cosh_eq]; linarith
    have h2ch_split : 2 * Real.cosh t = Real.exp t * (1 + u) := by linarith
    have hw_prod : ((Real.sinh t ^ (α + 1 / 2) * Real.cosh t ^ (β + 1 / 2) * 2 : ℝ) : ℂ) * Br₁ =
        (A : ℂ) * Complex.exp (((lam * t + θ : ℝ) : ℂ) * Complex.I) * (G₁ * G₂ * G₃ * G₄) := by
      have h1mu_pos : 0 < 1 + (-u) := by linarith
      have h1pu_pos : 0 < 1 + u := by linarith
      have he2_pos : 0 < Real.exp t / 2 := by positivity
      have hsh_rpow : Real.sinh t ^ (α + 1 / 2) =
          (Real.exp t / 2) ^ (α + 1 / 2) * (1 + (-u)) ^ (α + 1 / 2) := by
        rw [hsh_split, Real.mul_rpow he2_pos.le h1mu_pos.le]
      have hch_rpow : Real.cosh t ^ (β + 1 / 2) =
          (Real.exp t / 2) ^ (β + 1 / 2) * (1 + u) ^ (β + 1 / 2) := by
        rw [hch_split, Real.mul_rpow he2_pos.le h1pu_pos.le]
      have he2_comb : (Real.exp t / 2) ^ (α + 1 / 2) * (Real.exp t / 2) ^ (β + 1 / 2) * 2 =
          (2 : ℝ) ^ (-(α + β + 1) + 1) * Real.exp ((α + β + 1) * t) := by
        rw [← Real.rpow_add he2_pos, show (α + 1 / 2) + (β + 1 / 2) = α + β + 1 by ring,
          Real.div_rpow (Real.exp_pos t).le two_pos.le, ← Real.exp_mul, mul_comm t,
          div_eq_mul_inv, ← Real.rpow_neg two_pos.le]
        calc Real.exp ((α + β + 1) * t) * (2 : ℝ) ^ (-(α + β + 1)) * 2
            = ((2 : ℝ) ^ (-(α + β + 1)) * 2) * Real.exp ((α + β + 1) * t) := by ring
          _ = (2 : ℝ) ^ (-(α + β + 1) + 1) * Real.exp ((α + β + 1) * t) := by
              rw [← Real.rpow_add_one two_ne_zero]
      have hG1_cast : (((1 + (-u)) ^ (α + 1 / 2) : ℝ) : ℂ) = G₁ := by
        dsimp [G₁, s₁]; exact Complex.ofReal_cpow h1mu_pos.le (α + 1 / 2)
      have hG2_cast : (((1 + u) ^ (β + 1 / 2) : ℝ) : ℂ) = G₂ := by
        dsimp [G₂, s₂]; exact Complex.ofReal_cpow h1pu_pos.le (β + 1 / 2)
      have h2ch_cpow : ((2 * Real.cosh t : ℝ) : ℂ) ^ s₃ =
          Complex.exp (-(((α + β + 1) * t : ℝ) : ℂ)) *
            Complex.exp (((lam * t : ℝ) : ℂ) * Complex.I) * G₃ := by
        rw [h2ch_split, ofReal_mul_cpow (Real.exp_pos t) h1pu_pos s₃]; congr 1
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos t).ne'),
          ← Complex.ofReal_log (Real.exp_pos t).le, Real.log_exp, ← Complex.exp_add]
        congr 1; dsimp [s₃]; push_cast; ring
      have hexp_cancel : (((Real.exp ((α + β + 1) * t) : ℝ) : ℂ) *
          Complex.exp (-(((α + β + 1) * t : ℝ) : ℂ))) = 1 := by
        rw [Complex.ofReal_exp, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
      have hpref_real : Real.sinh t ^ (α + 1 / 2) * Real.cosh t ^ (β + 1 / 2) * 2 =
          ((2 : ℝ) ^ (-(α + β + 1) + 1) * Real.exp ((α + β + 1) * t)) *
            (1 + (-u)) ^ (α + 1 / 2) * (1 + u) ^ (β + 1 / 2) := by
        rw [hsh_rpow, hch_rpow, ← he2_comb]; ring
      dsimp [Br₁]
      rw [hpref_real, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul,
        hG1_cast, hG2_cast, h2ch_cpow]
      calc ((((2 : ℝ) ^ (-(α + β + 1) + 1) : ℝ) : ℂ) * ((Real.exp ((α + β + 1) * t) : ℝ) : ℂ) *
              G₁ * G₂) *
            (harishChandraC α β (lam : ℂ) *
              (Complex.exp (-(((α + β + 1) * t : ℝ) : ℂ)) *
                Complex.exp (((lam * t : ℝ) : ℂ) * Complex.I) * G₃) * G₄)
          = c₀ * (((Real.exp ((α + β + 1) * t) : ℝ) : ℂ) *
              Complex.exp (-(((α + β + 1) * t : ℝ) : ℂ))) *
              Complex.exp (((lam * t : ℝ) : ℂ) * Complex.I) * (G₁ * G₂ * G₃ * G₄) := by
            dsimp [c₀]; ring
        _ = (A : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) *
              Complex.exp (((lam * t : ℝ) : ℂ) * Complex.I)) * (G₁ * G₂ * G₃ * G₄) := by
            rw [hexp_cancel, mul_one, hc₀_polar]; ring
        _ = (A : ℂ) * Complex.exp (((lam * t + θ : ℝ) : ℂ) * Complex.I) *
              (G₁ * G₂ * G₃ * G₄) := by
            rw [← Complex.exp_add]; congr 2; congr 1; push_cast; ring
    have hε_expr : ε t = (Complex.exp (((lam * t + θ : ℝ) : ℂ) * Complex.I) *
          (G₁ * G₂ * G₃ * G₄ - 1)).re := by
      dsimp [ε]; rw [abs_of_pos (Real.sinh_pos_iff.mpr ht), hj_re]
      have hre_lhs := congrArg Complex.re hw_prod
      have hre_lhs_simp :
          (((Real.sinh t ^ (α + 1 / 2) * Real.cosh t ^ (β + 1 / 2) * 2 : ℝ) : ℂ) * Br₁).re =
            Real.sinh t ^ (α + 1 / 2) * Real.cosh t ^ (β + 1 / 2) * (2 * Br₁.re) := by
        rw [Complex.re_ofReal_mul]; ring
      rw [hre_lhs_simp, show ((A : ℂ) * Complex.exp (((lam * t + θ : ℝ) : ℂ) * Complex.I) *
          (G₁ * G₂ * G₃ * G₄)) = (A : ℂ) * (Complex.exp (((lam * t + θ : ℝ) : ℂ) * Complex.I) *
            (G₁ * G₂ * G₃ * G₄)) by ring, Complex.re_ofReal_mul] at hre_lhs
      rw [hre_lhs, mul_div_cancel_left₀ _ hA_pos.ne', mul_sub, mul_one, Complex.sub_re,
        Complex.exp_ofReal_mul_I_re (lam * t + θ)]
    rw [hε_expr]
    have hG1_bd : ‖G₁ - 1‖ ≤ B₁ * u := by
      have h := norm_one_add_cpow_sub_one_le hnu_abs_half s₁
      rw [abs_neg, abs_of_pos hu_pos] at h; exact h
    have hG2_bd : ‖G₂ - 1‖ ≤ B₂ * u := by
      have h := norm_one_add_cpow_sub_one_le hu_abs_half s₂
      rw [abs_of_pos hu_pos] at h; exact h
    have hG3_bd : ‖G₃ - 1‖ ≤ B₃ * u := by
      have h := norm_one_add_cpow_sub_one_le hu_abs_half s₃
      rw [abs_of_pos hu_pos] at h; exact h
    have hG4_bd : ‖G₄ - 1‖ ≤ (4 * C_hg) * u := (hC_hg (lam : ℂ) rfl z_ch (by linarith)).trans
        (by calc C_hg * ‖z_ch‖ ≤ C_hg * (4 * u) :=
                  mul_le_mul_of_nonneg_left hz_ch_norm hC_hg_pos.le
              _ = (4 * C_hg) * u := by ring)
    have h12 : ‖G₁ * G₂ - 1‖ ≤ B₁₂ * u :=
      norm_mul_sub_one_le hu_pos.le (by linarith) (by dsimp [B₁]; positivity)
        (by dsimp [B₂]; positivity) hG1_bd hG2_bd
    have h123 : ‖G₁ * G₂ * G₃ - 1‖ ≤ B₁₂₃ * u :=
      norm_mul_sub_one_le hu_pos.le (by linarith) (by dsimp [B₁₂, B₁, B₂]; positivity)
        (by dsimp [B₃]; positivity) h12 hG3_bd
    have h1234 : ‖G₁ * G₂ * G₃ * G₄ - 1‖ ≤ C_hi * u :=
      norm_mul_sub_one_le hu_pos.le (by linarith) (by dsimp [B₁₂₃, B₁₂, B₁, B₂, B₃]; positivity)
        (by positivity) h123 hG4_bd
    calc |(Complex.exp (((lam * t + θ : ℝ) : ℂ) * Complex.I) * (G₁ * G₂ * G₃ * G₄ - 1)).re|
        ≤ ‖Complex.exp (((lam * t + θ : ℝ) : ℂ) * Complex.I) * (G₁ * G₂ * G₃ * G₄ - 1)‖ :=
          Complex.abs_re_le_norm _
      _ = ‖G₁ * G₂ * G₃ * G₄ - 1‖ := by
          rw [norm_mul, Complex.norm_exp_ofReal_mul_I (lam * t + θ), one_mul]
      _ ≤ C_hi * u := h1234
      _ ≤ C * u := mul_le_mul_of_nonneg_right
            ((le_max_left _ _).trans (le_max_left _ _)) hu_pos.le

/-- **Divided complex form of the Wong–Wang oscillatory asymptotic** (`Asymptotics.tex`, Theorem
`\ref{thm:jf-wong-wang}`): for $\alpha > -1/2$, $\beta > -1/2$, and $\lambda \in \mathbb{R}
\setminus \{0\}$,
$\phi_\lambda^{(\alpha, \beta)}(t) = \frac{A(\cos(\lambda t + \theta) + \varepsilon(t))}
{(\sinh t)^{\alpha + 1/2}(\cosh t)^{\beta + 1/2}}$ for all $t > 0$. -/
theorem exists_wongWang_asymptotic_jacobiFunction_eq {α β : ℝ} (hα : -1 / 2 < α)
    (hβ : -1 / 2 < β) {lam : ℝ} (hlam : lam ≠ 0) :
    ∃ A > 0, ∃ C > 0, ∃ θ : ℝ, ∃ ε : ℝ → ℝ, (∀ t > 0, |ε t| ≤ C * Real.exp (-2 * t)) ∧
      ∀ t > 0, jacobiFunction α β (lam : ℂ) t = (((A * (Real.cos (lam * t + θ) + ε t) /
          (Real.sinh t ^ (α + 1 / 2) * Real.cosh t ^ (β + 1 / 2))) : ℝ) : ℂ) := by
  obtain ⟨A, hA, C, hC, θ, ε, hε_bd, hε_eq⟩ := exists_wongWang_asymptotic_jacobiFunction hα hβ hlam
  have hα_ne : ∀ n : ℕ, (α + 1 : ℝ) + n ≠ 0 := fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]
  refine ⟨A, hA, C, hC, θ, ε, hε_bd, fun t ht ↦ ?_⟩
  have him := im_jacobiFunction_eq_zero_of_im_eq_zero hα_ne β (Complex.ofReal_im lam) t
  have hden_ne : Real.sinh t ^ (α + 1 / 2) * Real.cosh t ^ (β + 1 / 2) ≠ 0 :=
    (mul_pos (Real.rpow_pos_of_pos (Real.sinh_pos_iff.mpr ht) _)
      (Real.rpow_pos_of_pos (Real.cosh_pos t) _)).ne'
  have hre_div : (jacobiFunction α β (lam : ℂ) t).re = A * (Real.cos (lam * t + θ) + ε t) /
        (Real.sinh t ^ (α + 1 / 2) * Real.cosh t ^ (β + 1 / 2)) := by
    rw [eq_div_iff hden_ne, mul_comm, hε_eq t ht]
  exact Complex.ext (by rw [hre_div, Complex.ofReal_re]) (by rw [him, Complex.ofReal_im])

/-! ### 6. Concrete Asymptotic Witnesses and Sharpness of $\beta - \alpha \le 1$ -/

/- **Integer-pole Koornwinder witness** at $(\alpha, \beta, \lambda) = (1, 0, -i)$ where
$i\lambda = 1 \in \mathbb{Z}$ (`Asymptotics.tex`, Remark `\ref{rem:jf-asymp-witnesses}`(i)):
$\mathbf{c}_{1, 0}(-i) = 8 / \pi \ne 0$ and
$\lim_{t \to \infty} e^t \phi_{-i}^{(1, 0)}(t) = 8 / \pi$. -/
example :
    (-1 / 2 : ℝ) < 1 ∧ (-Complex.I).im < 0 ∧ (∃ k : ℤ, Complex.I * (-Complex.I) = (k : ℂ)) ∧
      harishChandraC 1 0 (-Complex.I) = ((8 / Real.pi : ℝ) : ℂ) ∧
      Tendsto (fun t : ℝ ↦ Complex.exp (t : ℂ) * jacobiFunction 1 0 (-Complex.I) t)
        atTop (𝓝 ((8 / Real.pi : ℝ) : ℂ)) := by
  have hI : Complex.I * (-Complex.I) = 1 := by
    calc Complex.I * (-Complex.I) = -(Complex.I * Complex.I) := by ring
      _ = 1 := by rw [Complex.I_mul_I]; ring
  have hc_eval : harishChandraC 1 0 (-Complex.I) = ((8 / Real.pi : ℝ) : ℂ) := by
    rw [harishChandraC_def, hI]
    have hexp : (((1 : ℝ) + (0 : ℝ) + 1 : ℂ) - 1) = (1 : ℂ) := by norm_num
    have hg2 : Complex.Gamma ((1 : ℝ) + 1 : ℂ) = 1 := by
      rw [show ((1 : ℝ) + 1 : ℂ) = (1 : ℂ) + 1 by norm_num,
        Complex.Gamma_add_one 1 one_ne_zero, Complex.Gamma_one, mul_one]
    have hg32 : Complex.Gamma (3 / 2 : ℂ) = (((1 / 2 : ℝ) * Real.sqrt Real.pi : ℝ) : ℂ) := by
      have hr : Real.Gamma (3 / 2 : ℝ) = (1 / 2 : ℝ) * Real.sqrt Real.pi := by
        rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
          Real.Gamma_one_half_eq]
      rw [show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by norm_num, Complex.Gamma_ofReal, hr]
    rw [hexp, Complex.cpow_one, hg2, Complex.Gamma_one,
      show ((((1 : ℝ) + (0 : ℝ) + 1 : ℂ) + 1) / 2) = (3 / 2 : ℂ) by norm_num,
      show ((((1 : ℝ) - (0 : ℝ) + 1 : ℂ) + 1) / 2) = (3 / 2 : ℂ) by norm_num, hg32,
      show (2 : ℂ) * 1 * 1 = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_mul, ← Complex.ofReal_div]
    congr 1
    have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
    calc (2 : ℝ) / ((1 / 2 * Real.sqrt Real.pi) * (1 / 2 * Real.sqrt Real.pi))
        = 2 / ((1 / 4) * (Real.sqrt Real.pi * Real.sqrt Real.pi)) := by ring
      _ = 8 / Real.pi := by rw [hsq]; field_simp [Real.pi_pos.ne']; ring
  refine ⟨by norm_num, by simp, ⟨1, by simp [hI]⟩, hc_eval, ?_⟩
  have hlim := tendsto_exp_mul_jacobiFunction (α := 1) (by norm_num) 0
    (lam := -Complex.I) (by simp)
  rw [hc_eval] at hlim
  refine hlim.congr fun t ↦ ?_
  congr 2; rw [hI]; push_cast; ring

/-- **Sharpness of $\beta - \alpha \le 1$**: at $(\alpha, \beta, \lambda) = (0, 4, -3i)$,
$\alpha, \beta > -1/2$ and $\mathrm{Im}\,\lambda < 0$ hold while $\beta - \alpha = 4 > 1$; here
$\mathbf{c}_{0, 4}(-3i) = 0$ and $\phi_{-3i}^{(0, 4)}(t) = (\cosh t)^{-8} = o(e^{-2t})$
(`Asymptotics.tex`, Remark `\ref{rem:jf-asymp-witnesses}`(ii)). -/
theorem harishChandraC_zero_four_neg_three_I :
    (-1 / 2 : ℝ) < 0 ∧ (-1 / 2 : ℝ) < 4 ∧ (-3 * Complex.I).im < 0 ∧
      harishChandraC 0 4 (-3 * Complex.I) = 0 ∧
      (∀ t : ℝ, jacobiFunction 0 4 (-3 * Complex.I) t = ((Real.cosh t ^ (-8 : ℤ) : ℝ) : ℂ)) ∧
      ¬ (∃ C₁ > 0, ∃ T : ℝ, ∀ t > T, C₁ * Real.exp ((|(-3 * Complex.I).im| - 0 - 4 - 1) * t) ≤
          ‖jacobiFunction 0 4 (-3 * Complex.I) t‖) := by
  have hI : Complex.I * (-3 * Complex.I) = 3 := by
    calc Complex.I * (-3 * Complex.I) = -3 * (Complex.I * Complex.I) := by ring
      _ = 3 := by rw [Complex.I_mul_I]; ring
  have hc0 : harishChandraC 0 4 (-3 * Complex.I) = 0 := by
    rw [harishChandraC_def, hI, show ((((0 : ℝ) - (4 : ℝ) + 1 : ℂ) + 3) / 2) = 0 by norm_num,
      Complex.Gamma_zero, mul_zero, div_zero]
  have hj_eval : ∀ t : ℝ,
      jacobiFunction 0 4 (-3 * Complex.I) t = ((Real.cosh t ^ (-8 : ℤ) : ℝ) : ℂ) := fun t ↦ by
    rw [jacobiFunction_def, hI,
      show -(((0 : ℝ) + (4 : ℝ) + 1 : ℂ) - 3) = (-2 : ℤ) by norm_num, Complex.cpow_intCast,
      ← Complex.ofReal_zpow,
      show ((((0 : ℝ) + (4 : ℝ) + 1 : ℂ) - 3) / 2) = 1 by norm_num,
      show ((((0 : ℝ) - (4 : ℝ) + 1 : ℂ) - 3) / 2) = -(3 : ℕ) by norm_num,
      show ((0 : ℝ) + 1 : ℂ) = 1 by norm_num, ordinaryHypergeometric_symm (1 : ℂ),
      Hypergeometric.ordinaryHypergeometric_neg_natCast_eq_sum 3 (1 : ℂ) (1 : ℂ)]
    set w : ℂ := ((Real.tanh t ^ 2 : ℝ) : ℂ)
    set c : ℂ := (((Real.cosh t) ^ (-2 : ℤ) : ℝ) : ℂ)
    set d : ℂ := ((Real.cosh t ^ (-8 : ℤ) : ℝ) : ℂ)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      ordinaryHypergeometricCoefficient, ascPochhammer_zero, eval_one,
      ascPochhammer_succ_eval, Nat.factorial]
    norm_num
    have h1w : 1 - w = c := by
      dsimp [w, c]
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Real.one_sub_tanh_sq, one_div,
        zpow_neg, zpow_two, sq]
    have hzpow : (Real.cosh t) ^ (-2 : ℤ) * ((Real.cosh t) ^ (-2 : ℤ)) ^ 3 =
        (Real.cosh t) ^ (-8 : ℤ) := by
      rw [← zpow_natCast ((Real.cosh t) ^ (-2 : ℤ)) 3, ← zpow_mul,
        ← zpow_add₀ (Real.cosh_pos t).ne']
      norm_num
    have hlhs : c * (1 - w) ^ 3 = d := by
      rw [h1w]; dsimp [c, d]; rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, hzpow]
    rw [← hlhs]; congr 1; ring
  refine ⟨by norm_num, by norm_num, by simp, hc0, hj_eval, ?_⟩
  rintro ⟨C₁, hC₁, T, hbd⟩
  set t₀ : ℝ := max (T + 1) (max 1 (Real.log (256 / C₁ + 1)))
  have ht₀_gt_T : T < t₀ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have ht₀_ge1 : 1 ≤ t₀ := (le_max_left _ _).trans (le_max_right _ _)
  have ht₀_log : Real.log (256 / C₁ + 1) ≤ t₀ := (le_max_right _ _).trans (le_max_right _ _)
  have hlo := hbd t₀ ht₀_gt_T
  have him3 : (-3 * Complex.I).im = -3 := by simp
  rw [hj_eval t₀, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (zpow_pos (Real.cosh_pos t₀) (-8)), him3,
    show (|(-3 : ℝ)| - 0 - 4 - 1) * t₀ = -2 * t₀ by norm_num] at hlo
  have hch8 : (Real.cosh t₀) ^ (-8 : ℤ) ≤ 256 * Real.exp (-8 * t₀) := by
    have hpow : ((Real.cosh t₀) ^ (-2 : ℤ)) ^ (4 : ℕ) ≤ (4 * Real.exp (-2 * t₀)) ^ (4 : ℕ) :=
      pow_le_pow_left₀ (zpow_pos (Real.cosh_pos t₀) (-2)).le
        (cosh_inv_sq_le_four_exp_neg_two t₀) 4
    have hl : ((Real.cosh t₀) ^ (-2 : ℤ)) ^ (4 : ℕ) = (Real.cosh t₀) ^ (-8 : ℤ) := by
      rw [← zpow_natCast, ← zpow_mul]; norm_num
    have hr : (4 * Real.exp (-2 * t₀)) ^ (4 : ℕ) = 256 * Real.exp (-8 * t₀) := by
      rw [mul_pow, ← Real.exp_nat_mul]; norm_num; ring_nf
    linarith
  have hmul6 : C₁ * Real.exp (6 * t₀) ≤ 256 := by
    have h1 := mul_le_mul_of_nonneg_right (hlo.trans hch8) (Real.exp_pos (8 * t₀)).le
    have he1 : Real.exp (-2 * t₀) * Real.exp (8 * t₀) = Real.exp (6 * t₀) := by
      rw [← Real.exp_add]; congr 1; ring
    have he2 : Real.exp (-8 * t₀) * Real.exp (8 * t₀) = 1 := by
      rw [← Real.exp_add, show -8 * t₀ + 8 * t₀ = 0 by ring, Real.exp_zero]
    rw [mul_assoc, he1, mul_assoc, he2, mul_one] at h1; exact h1
  have hexp6_gt : 256 / C₁ + 1 ≤ Real.exp (6 * t₀) := by
    calc 256 / C₁ + 1 = Real.exp (Real.log (256 / C₁ + 1)) := (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp t₀ := Real.exp_le_exp.mpr ht₀_log
      _ ≤ Real.exp (6 * t₀) := Real.exp_le_exp.mpr (by linarith)
  have hgt : 256 < C₁ * Real.exp (6 * t₀) := by
    have h := mul_lt_mul_of_pos_left
      (lt_of_lt_of_le (by linarith : 256 / C₁ < 256 / C₁ + 1) hexp6_gt) hC₁
    rwa [mul_div_cancel₀ _ hC₁.ne'] at h
  linarith

/- **Exact Wong–Wang witness** at $(\alpha, \beta, \lambda) = (1/2, 1/2, 1)$
(`Asymptotics.tex`, Remark `\ref{rem:jf-asymp-witnesses}`(iii)):
$\sinh t \cosh t\,\phi_1^{(1/2, 1/2)}(t) = \sin t = \cos(t - \pi/2)$ for all $t \in \mathbb{R}$,
realizing Theorem `\ref{thm:jf-wong-wang}` with $A = 1$, $\theta = -\pi/2$, and $\varepsilon = 0$.
-/
example :
    (∀ t : ℝ, ((Real.sinh t * Real.cosh t : ℝ) : ℂ) * jacobiFunction (1 / 2) (1 / 2) 1 t =
        (Real.sin t : ℂ)) ∧
    (∀ t > 0, Real.sinh t ^ ((1 / 2 : ℝ) + 1 / 2) * Real.cosh t ^ ((1 / 2 : ℝ) + 1 / 2) *
        (jacobiFunction (1 / 2) (1 / 2) 1 t).re =
        Real.cos (1 * t + (-Real.pi / 2))) := by
  have hα : ∀ n : ℕ, ((1 / 2 : ℝ) + 1) + n ≠ 0 := fun n ↦ by positivity
  let f : ℝ → ℝ := fun t ↦ (jacobiFunction (1 / 2) (1 / 2) 1 t).re
  have hj_eq : jacobiFunction (1 / 2) (1 / 2) 1 = fun t ↦ ((f t : ℝ) : ℂ) := by
    funext t; refine Complex.ext (by simp [f]) ?_
    simpa using im_jacobiFunction_eq_zero_of_im_eq_zero hα (1 / 2) Complex.one_im t
  have hf_cd : ContDiff ℝ ∞ f :=
    Complex.reCLM.contDiff.comp (contDiff_jacobiFunction (1 / 2) (1 / 2) 1)
  have hf_d1 : ∀ t : ℝ, HasDerivAt f (deriv f t) t := fun t ↦
    (hf_cd.differentiable (by decide) t).hasDerivAt
  have hf_d2 : ∀ t : ℝ, HasDerivAt (deriv f) (deriv (deriv f) t) t := fun t ↦
    ((contDiff_infty_iff_deriv.mp hf_cd).2.differentiable (by decide) t).hasDerivAt
  have hcj_d1 : deriv (jacobiFunction (1 / 2) (1 / 2) 1) = fun t ↦ ((deriv f t : ℝ) : ℂ) := by
    rw [hj_eq]; funext t
    exact ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hf_d1 t)).congr_deriv (by simp)).deriv
  have hcj_d2 : deriv (deriv (jacobiFunction (1 / 2) (1 / 2) 1)) =
      fun t ↦ ((deriv (deriv f) t : ℝ) : ℂ) := by
    rw [hcj_d1]; funext t
    exact ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hf_d2 t)).congr_deriv (by simp)).deriv
  have hf_ode : ∀ t : ℝ, (Real.sinh t * Real.cosh t) * deriv (deriv f) t +
        2 * (Real.cosh t ^ 2 + Real.sinh t ^ 2) * deriv f t +
        5 * (Real.sinh t * Real.cosh t) * f t = 0 := fun t ↦ by
    have hode := congrArg Complex.re (jacobiFunction_ode hα (1 / 2) 1 t)
    rw [hcj_d2, hcj_d1, hj_eq] at hode
    have hcoef1 : ((2 * ((1 / 2 : ℝ) : ℂ) + 1) * ((Real.cosh t ^ 2 : ℝ) : ℂ) +
        (2 * ((1 / 2 : ℝ) : ℂ) + 1) * ((Real.sinh t ^ 2 : ℝ) : ℂ)) =
        ((2 * (Real.cosh t ^ 2 + Real.sinh t ^ 2) : ℝ) : ℂ) := by push_cast; ring
    have hcoef2 : ((((1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) + 1) ^ 2 + (1 : ℂ) ^ 2) =
        ((5 : ℝ) : ℂ) := by norm_num
    rw [hcoef1, hcoef2, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_add, Complex.ofReal_re,
      Complex.zero_re] at hode
    linarith
  let s : ℝ → ℝ := fun t ↦ Real.sinh t * Real.cosh t
  let s' : ℝ → ℝ := fun t ↦ Real.cosh t ^ 2 + Real.sinh t ^ 2
  have hs_d1 : ∀ t : ℝ, HasDerivAt s (s' t) t := fun t ↦
    ((Real.hasDerivAt_sinh t).mul (Real.hasDerivAt_cosh t)).congr_deriv (by dsimp [s']; ring)
  have hs_d2 : ∀ t : ℝ, HasDerivAt s' (4 * s t) t := fun t ↦
    (((Real.hasDerivAt_cosh t).pow 2).add ((Real.hasDerivAt_sinh t).pow 2)).congr_deriv
      (by dsimp [s]; ring)
  let v : ℝ → ℝ := fun t ↦ s t * f t
  let v' : ℝ → ℝ := fun t ↦ s' t * f t + s t * deriv f t
  have hv_d1 : ∀ t : ℝ, HasDerivAt v (v' t) t := fun t ↦ (hs_d1 t).mul (hf_d1 t)
  have hv_d2 : ∀ t : ℝ, HasDerivAt v' (-v t) t := fun t ↦ by
    refine (((hs_d2 t).mul (hf_d1 t)).add ((hs_d1 t).mul (hf_d2 t))).congr_deriv ?_
    have hode := hf_ode t; dsimp [v, s, s'] at hode ⊢; linarith
  let w : ℝ → ℝ := fun t ↦ v t - Real.sin t
  let w' : ℝ → ℝ := fun t ↦ v' t - Real.cos t
  have hw_d1 : ∀ t : ℝ, HasDerivAt w (w' t) t := fun t ↦ (hv_d1 t).sub (Real.hasDerivAt_sin t)
  have hw_d2 : ∀ t : ℝ, HasDerivAt w' (-w t) t := fun t ↦
    ((hv_d2 t).sub (Real.hasDerivAt_cos t)).congr_deriv (by dsimp [w]; ring)
  let E : ℝ → ℝ := fun t ↦ w t ^ 2 + w' t ^ 2
  have hE_d : ∀ t : ℝ, HasDerivAt E 0 t := fun t ↦
    (((hw_d1 t).pow 2).add ((hw_d2 t).pow 2)).congr_deriv (by ring)
  have hE_zero : ∀ t : ℝ, E t = E 0 := fun t ↦
    is_const_of_deriv_eq_zero (fun x ↦ (hE_d x).differentiableAt) (fun x ↦ (hE_d x).deriv) t 0
  have hf0 : f 0 = 1 := by dsimp [f]; rw [jacobiFunction_zero]; simp
  have hE0 : E 0 = 0 := by
    dsimp [E, w, w', v, v', s, s']
    rw [Real.sinh_zero, Real.cosh_zero, Real.sin_zero, Real.cos_zero, hf0]; ring
  have hv_eq_sin : ∀ t : ℝ, v t = Real.sin t := fun t ↦ by
    have hEt : w t ^ 2 + w' t ^ 2 = 0 := by
      rw [← show E t = w t ^ 2 + w' t ^ 2 from rfl, hE_zero t, hE0]
    have hw0 : w t = 0 := by nlinarith [sq_nonneg (w t), sq_nonneg (w' t)]
    dsimp [w] at hw0; linarith
  refine ⟨fun t ↦ ?_, fun t _ ↦ ?_⟩
  · rw [hj_eq, ← Complex.ofReal_mul]; exact congrArg Complex.ofReal (hv_eq_sin t)
  · rw [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one, Real.rpow_one,
      show 1 * t + (-Real.pi / 2) = t - Real.pi / 2 by ring, Real.cos_sub_pi_div_two]
    exact hv_eq_sin t

end PaperLib.SpecialFunctions

end
