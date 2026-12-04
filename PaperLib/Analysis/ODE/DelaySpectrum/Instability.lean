module

public import PaperLib.Analysis.ODE.DelaySpectrum.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Delay-Induced Instability, Real-Root Dominance, and Large-Delay Scaling

This module develops real-root dominance, delay-independent stability, delay monotonicity,
large-delay asymptotic scaling, and Hopf crossing theory for the second-order delay
characteristic quasipolynomial
$$
  D_{p, q, r, s, \tau}(\lambda)
  = \lambda^2 + p \lambda + q + (r \lambda + s)\mathrm{e}^{-\tau \lambda}
$$
in the parameter regime $p > 0$, $q > 0$, $r \le 0$, $s \le 0$, under standard Lean axioms:

1. **Real-axis evaluation and unique positive real root**: `PaperLib.ODE.quadDelayRealFun`, its
   regularity and derivative, strict monotonicity on $[0, \infty)$ under $p + r \ge 0$,
   unique positive real root when $q + s < 0$, and strict monotonicity in the delay $\tau$.
2. **Modulus comparison, delay-independent stability, and real-root dominance**:
   `PaperLib.ODE.quadDelaySpectralAbscissa_neg_of_coeff_bounds` when $p + r > 0$, $q + s > 0$, and
   $p^2 - 2q - r^2 \ge 0$; `PaperLib.ODE.quadDelaySpectralAbscissa_eq_of_pos_real_root` showing
   that any positive real root equals the spectral abscissa when $p^2 - 2q - r^2 \ge 0$; half-line
   sign equivalences; and strict antitonicity of $\tau \mapsto \alpha(p, q, r, s, \tau)$ on
   $[0, \infty)$.
3. **Large-delay asymptotic linear scaling**: as $\tau \to +\infty$ under $q + s < 0$,
   $\alpha(\tau) \to 0$, $\tau\,\alpha(\tau) \to \ln(-s / q)$,
   $\alpha(\tau)^{-1} / \tau \to (\ln(-s / q))^{-1}$, and
   $\alpha(\tau)^{-1} - \tau / \ln(-s / q) \to (p / q - r / s) / \ln(-s / q)$.
4. **Purely imaginary root (Hopf crossing) characterization**: trigonometric system for
   $D_{p, q, r, s, \tau}(\mathrm{i}\omega) = 0$, the Hopf frequency quartic, and explicit
   critical frequency `PaperLib.ODE.hopfCriticalFreq` and critical delay
   `PaperLib.ODE.hopfCriticalDelay` for $s = 0$ with $p + r < 0$.
5. **Concrete examples**: illustrative examples for delay-independent stability, exact
   real-root spectral abscissa, and exact Hopf crossing.

## Main definitions

* `PaperLib.ODE.quadDelayRealFun`: restriction of `PaperLib.ODE.quadDelayCharFun` to the real
  axis, `x ^ 2 + p * x + q + (r * x + s) * Real.exp (-τ * x)`.
* `PaperLib.ODE.hopfCriticalFreq`: critical Hopf frequency in the pure derivative-delay case
  (`s = 0`, `p + r < 0`).
* `PaperLib.ODE.hopfCriticalDelay`: critical Hopf delay in the pure derivative-delay case
  (`s = 0`, `p + r < 0`).

## Main results

* `PaperLib.ODE.quadDelayRealFun_def`, `PaperLib.ODE.quadDelayRealFun_apply`,
  `PaperLib.ODE.continuous_quadDelayRealFun`, `PaperLib.ODE.hasDerivAt_quadDelayRealFun`,
  `PaperLib.ODE.quadDelayCharFun_ofReal_eq`, `PaperLib.ODE.strictMonoOn_quadDelayRealFun_Ici`,
  `PaperLib.ODE.existsUnique_pos_quadDelayRealFun_eq_zero`,
  `PaperLib.ODE.quadDelayRealFun_lt_of_lt_tau`.
* `PaperLib.ODE.quadDelaySpectralAbscissa_neg_of_coeff_bounds`,
  `PaperLib.ODE.quadDelaySpectralAbscissa_eq_of_pos_real_root`,
  `PaperLib.ODE.quadDelaySpectralAbscissa_pos_of_q_add_s_neg`,
  `PaperLib.ODE.quadDelayRealFun_quadDelaySpectralAbscissa_eq_zero`,
  `PaperLib.ODE.quadDelaySpectralAbscissa_le_iff_realFun_nonneg`,
  `PaperLib.ODE.quadDelaySpectralAbscissa_lt_iff_realFun_pos`,
  `PaperLib.ODE.lt_quadDelaySpectralAbscissa_iff_realFun_neg`,
  `PaperLib.ODE.strictAntiOn_quadDelaySpectralAbscissa_tau`.
* `PaperLib.ODE.tendsto_quadDelaySpectralAbscissa_atTop_zero`,
  `PaperLib.ODE.tendsto_mul_quadDelaySpectralAbscissa_atTop`,
  `PaperLib.ODE.tendsto_inv_quadDelaySpectralAbscissa_div_tau`,
  `PaperLib.ODE.tendsto_inv_quadDelaySpectralAbscissa_sub_linear`.
* `PaperLib.ODE.quadDelayCharFun_I_mul_eq_zero_iff`,
  `PaperLib.ODE.hopf_freq_quartic_of_I_mul_eq_zero`,
  `PaperLib.ODE.hopfCriticalFreq_def`, `PaperLib.ODE.hopfCriticalDelay_def`,
  `PaperLib.ODE.hopfCriticalFreq_pos`, `PaperLib.ODE.hopfCriticalDelay_pos`,
  `PaperLib.ODE.quadDelayCharFun_I_mul_hopfCriticalFreq_eq_zero`.

## References

* J. K. Hale and S. M. Verduyn Lunel, *Introduction to Functional Differential Equations*, Springer,
  1993, `doi:10.1007/978-1-4612-4342-7`.
* K. Gu, V. L. Kharitonov, and J. Chen, *Stability of Time-Delay Systems*, Birkhäuser, 2003,
  `doi:10.1007/978-1-4612-0039-0`.
* E. Beretta and Y. Kuang, *Geometric Stability Switch Criteria in Delay Differential Systems with
  Delay Dependent Parameters*, SIAM J. Math. Anal. **33** (2002), 1144–1165,
  `doi:10.1137/s0036141000376086`.
* S. Ruan and J. Wei, *On the zeros of transcendental functions with applications to stability of
  delay differential equations with two delays*, Dyn. Contin. Discrete Impuls. Syst. Ser. A Math.
  Anal. (2003).
* H. W. Hethcote, *Error Bounds for Asymptotic Approximations of Zeros of Transcendental
  Functions*, SIAM J. Math. Anal. **1** (1970), `doi:10.1137/0501015`.
-/

public section

open Filter Set
open scoped Topology

namespace PaperLib.ODE

/-! ### 1. Real-Axis Evaluation and Unique Positive Real Root -/

section RealAxis

/-- Restriction of `PaperLib.ODE.quadDelayCharFun` to the real axis:
`x ^ 2 + p * x + q + (r * x + s) * Real.exp (-τ * x)`. -/
noncomputable def quadDelayRealFun (p q r s τ x : ℝ) : ℝ :=
  x ^ 2 + p * x + q + (r * x + s) * Real.exp (-τ * x)

/-- Explicit defining formula for `PaperLib.ODE.quadDelayRealFun`. -/
theorem quadDelayRealFun_def (p q r s τ : ℝ) :
    quadDelayRealFun p q r s τ = fun x : ℝ ↦
      x ^ 2 + p * x + q + (r * x + s) * Real.exp (-τ * x) := by rfl

/-- Pointwise evaluation formula for `PaperLib.ODE.quadDelayRealFun`. -/
@[grind =]
theorem quadDelayRealFun_apply (p q r s τ x : ℝ) :
    quadDelayRealFun p q r s τ x =
      x ^ 2 + p * x + q + (r * x + s) * Real.exp (-τ * x) := by rfl

/-- Continuity of `PaperLib.ODE.quadDelayRealFun p q r s τ` on `ℝ`. -/
@[fun_prop]
theorem continuous_quadDelayRealFun (p q r s τ : ℝ) :
    Continuous (quadDelayRealFun p q r s τ) :=
  (((continuous_id.pow 2).add (continuous_const.mul continuous_id)).add continuous_const).add
    (((continuous_const.mul continuous_id).add continuous_const).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)))

/-- Derivative of `PaperLib.ODE.quadDelayRealFun p q r s τ` at `x : ℝ`. -/
theorem hasDerivAt_quadDelayRealFun (p q r s τ x : ℝ) :
    HasDerivAt (quadDelayRealFun p q r s τ)
      (2 * x + p + (r - τ * (r * x + s)) * Real.exp (-τ * x)) x := by
  have hpoly : HasDerivAt (fun t : ℝ ↦ t ^ 2 + p * t + q) (2 * x + p) x := by
    simpa using (((hasDerivAt_id x).fun_pow 2).fun_add
      ((hasDerivAt_id x).const_mul p)).fun_add (hasDerivAt_const x q)
  have hlin : HasDerivAt (fun t : ℝ ↦ r * t + s) r x := by
    simpa using ((hasDerivAt_id x).const_mul r).fun_add (hasDerivAt_const x s)
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-τ * t)) (Real.exp (-τ * x) * (-τ)) x := by
    have harg : HasDerivAt (fun t : ℝ ↦ -τ * t) (-τ) x := by
      simpa using (hasDerivAt_id x).const_mul (-τ)
    simpa using harg.exp
  refine (hpoly.fun_add (hlin.fun_mul hexp)).congr_deriv ?_
  ring

/-- Casting agreement between `PaperLib.ODE.quadDelayCharFun` on real inputs and
`PaperLib.ODE.quadDelayRealFun`. -/
theorem quadDelayCharFun_ofReal_eq (p q r s τ x : ℝ) :
    quadDelayCharFun p q r s τ (x : ℂ) = (quadDelayRealFun p q r s τ x : ℂ) := by
  rw [quadDelayCharFun_apply, quadDelayRealFun_apply]
  push_cast
  ring

/-- **Real-axis monotonicity**: for `r ≤ 0`, `s ≤ 0`, `0 ≤ τ`, and `0 ≤ p + r` (which implies
`0 ≤ p`), `PaperLib.ODE.quadDelayRealFun p q r s τ` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_quadDelayRealFun_Ici {p q r s τ : ℝ}
    (hr : r ≤ 0) (hs : s ≤ 0) (hτ : 0 ≤ τ) (hpr : 0 ≤ p + r) :
    StrictMonoOn (quadDelayRealFun p q r s τ) (Set.Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici (0 : ℝ))
    (continuous_quadDelayRealFun p q r s τ).continuousOn fun x hx ↦ ?_
  rw [interior_Ici] at hx
  have hx_pos : 0 < x := hx
  rw [(hasDerivAt_quadDelayRealFun p q r s τ x).deriv]
  have hexp_le : Real.exp (-τ * x) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hτ) hx_pos.le)
  have hr_exp : r ≤ r * Real.exp (-τ * x) := by
    nlinarith [Real.exp_pos (-τ * x)]
  have hrx_s : r * x + s ≤ 0 := add_nonpos (mul_nonpos_of_nonpos_of_nonneg hr hx_pos.le) hs
  have htau_term : 0 ≤ -τ * (r * x + s) * Real.exp (-τ * x) :=
    mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hτ) hrx_s) (Real.exp_pos _).le
  linarith

/-- **Unique positive real root**: when `r ≤ 0`, `s ≤ 0`, `0 ≤ τ`, `0 ≤ p + r`, and `q + s < 0`,
`PaperLib.ODE.quadDelayRealFun p q r s τ` has a unique strictly positive root. -/
theorem existsUnique_pos_quadDelayRealFun_eq_zero {p q r s τ : ℝ}
    (hr : r ≤ 0) (hs : s ≤ 0) (hτ : 0 ≤ τ) (hpr : 0 ≤ p + r) (hqs : q + s < 0) :
    ∃! x : ℝ, 0 < x ∧ quadDelayRealFun p q r s τ x = 0 := by
  let f : ℝ → ℝ := quadDelayRealFun p q r s τ
  have hf_cont : Continuous f := continuous_quadDelayRealFun p q r s τ
  have hf0 : f 0 < 0 := by dsimp [f]; simp [quadDelayRealFun_apply]; linarith
  let R : ℝ := max 1 (-(q + s) + 1)
  have hR1 : 1 ≤ R := le_max_left 1 _
  have hRq : -(q + s) + 1 ≤ R := le_max_right 1 _
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have hR_sq : R ≤ R ^ 2 := by nlinarith
  have hexp_le : Real.exp (-τ * R) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hτ) hR_pos.le)
  have hRs_le : r * R + s ≤ (r * R + s) * Real.exp (-τ * R) := by
    have hneg : r * R + s ≤ 0 := add_nonpos (mul_nonpos_of_nonpos_of_nonneg hr hR_pos.le) hs
    nlinarith
  have hfR : 0 < f R := by
    dsimp only [f]
    rw [quadDelayRealFun_apply]
    have hpr_R : 0 ≤ (p + r) * R := mul_nonneg hpr hR_pos.le
    linarith
  obtain ⟨x, hx_mem, hfx⟩ := intermediate_value_Icc hR_pos.le hf_cont.continuousOn
    ⟨hf0.le, hfR.le⟩
  have hx_pos : 0 < x := lt_of_le_of_ne hx_mem.1 fun h0 ↦ by
    rw [← h0] at hfx; linarith
  refine ⟨x, ⟨hx_pos, hfx⟩, fun y ⟨hy_pos, hfy⟩ ↦ ?_⟩
  exact (strictMonoOn_quadDelayRealFun_Ici hr hs hτ hpr).injOn
    (Set.mem_Ici.mpr hy_pos.le) (Set.mem_Ici.mpr hx_pos.le) (hfy.trans hfx.symm)

/-- **Strict delay monotonicity of the real characteristic function**: for `0 < x`, `r ≤ 0`,
`s ≤ 0` with `r < 0 ∨ s < 0`, and `τ₁ < τ₂`,
`PaperLib.ODE.quadDelayRealFun p q r s τ₁ x < PaperLib.ODE.quadDelayRealFun p q r s τ₂ x`. -/
theorem quadDelayRealFun_lt_of_lt_tau {p q r s τ₁ τ₂ x : ℝ}
    (hx : 0 < x) (hr : r ≤ 0) (hs : s ≤ 0) (hrs : r < 0 ∨ s < 0) (hτ : τ₁ < τ₂) :
    quadDelayRealFun p q r s τ₁ x < quadDelayRealFun p q r s τ₂ x := by
  have hlin_neg : r * x + s < 0 := by
    rcases hrs with hr_neg | hs_neg
    · linarith [mul_neg_of_neg_of_pos hr_neg hx]
    · linarith [mul_nonpos_of_nonpos_of_nonneg hr hx.le]
  have hexp_lt : Real.exp (-τ₂ * x) < Real.exp (-τ₁ * x) :=
    Real.exp_lt_exp.mpr (by nlinarith)
  have hmul_lt : (r * x + s) * Real.exp (-τ₁ * x) < (r * x + s) * Real.exp (-τ₂ * x) :=
    mul_lt_mul_of_neg_left hexp_lt hlin_neg
  simp only [quadDelayRealFun_apply]
  linarith

end RealAxis

/-! ### 2. Modulus Comparison, Delay-Independent Stability, and Real-Root Dominance -/

section RealRootDominance

private lemma normSq_quad_sub_mul_linear (p q r s c : ℝ) (lam : ℂ) :
    Complex.normSq (lam ^ 2 + (p : ℂ) * lam + (q : ℂ)) -
        c * Complex.normSq ((r : ℂ) * lam + (s : ℂ)) =
      lam.im ^ 4 +
        (2 * lam.re ^ 2 + 2 * p * lam.re + p ^ 2 - 2 * q - c * r ^ 2) * lam.im ^ 2 +
        ((lam.re ^ 2 + p * lam.re + q) ^ 2 - c * (r * lam.re + s) ^ 2) := by
  simp only [Complex.normSq_apply, sq, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma normSq_quad_eq_exp_mul_normSq_linear {p q r s τ : ℝ} {lam : ℂ}
    (hroot : quadDelayCharFun p q r s τ lam = 0) :
    Complex.normSq (lam ^ 2 + (p : ℂ) * lam + (q : ℂ)) =
      Real.exp (-2 * τ * lam.re) * Complex.normSq ((r : ℂ) * lam + (s : ℂ)) := by
  have hsplit : lam ^ 2 + (p : ℂ) * lam + (q : ℂ) =
      -(((r : ℂ) * lam + (s : ℂ)) * Complex.exp (-(τ : ℂ) * lam)) := by
    rw [quadDelayCharFun_apply] at hroot
    linear_combination hroot
  have hexp_normSq :
      Complex.normSq (Complex.exp (-(τ : ℂ) * lam)) = Real.exp (-2 * τ * lam.re) := by
    rw [Complex.normSq_eq_norm_sq, Complex.norm_exp,
      show (-(τ : ℂ) * lam).re = -τ * lam.re by simp, sq, ← Real.exp_add]
    congr 1; ring
  rw [hsplit, Complex.normSq_neg, Complex.normSq_mul, hexp_normSq, mul_comm]

/-- **Delay-independent asymptotic stability**: for every delay `0 ≤ τ`, if `0 < p`, `0 < q`,
`r ≤ 0`, `s ≤ 0`, `0 < p + r`, `0 < q + s`, and `0 ≤ p ^ 2 - 2 * q - r ^ 2`, then
`PaperLib.ODE.quadDelaySpectralAbscissa p q r s τ < 0`. -/
theorem quadDelaySpectralAbscissa_neg_of_coeff_bounds {p q r s τ : ℝ}
    (hτ : 0 ≤ τ) (hp : 0 < p) (hq : 0 < q) (hr : r ≤ 0) (hs : s ≤ 0)
    (hpr : 0 < p + r) (hqs : 0 < q + s) (hdisc : 0 ≤ p ^ 2 - 2 * q - r ^ 2) :
    quadDelaySpectralAbscissa p q r s τ < 0 := by
  rw [quadDelaySpectralAbscissa_lt_iff p q r s τ 0 hτ]
  intro lam hlam
  by_contra! hre
  have hmod := normSq_quad_eq_exp_mul_normSq_linear hlam
  have hexp_le : Real.exp (-2 * τ * lam.re) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  have hcmp : Complex.normSq (lam ^ 2 + (p : ℂ) * lam + (q : ℂ)) ≤
      Complex.normSq ((r : ℂ) * lam + (s : ℂ)) := by
    rw [hmod]
    exact mul_le_of_le_one_left (Complex.normSq_nonneg _) hexp_le
  have hid := normSq_quad_sub_mul_linear p q r s 1 lam
  rw [one_mul, one_mul] at hid
  have hw4 : 0 ≤ lam.im ^ 4 := by positivity
  have hcoeff : 0 ≤ 2 * lam.re ^ 2 + 2 * p * lam.re + p ^ 2 - 2 * q - r ^ 2 := by
    nlinarith [sq_nonneg lam.re]
  have hw2 : 0 ≤ (2 * lam.re ^ 2 + 2 * p * lam.re + p ^ 2 - 2 * q - r ^ 2) * lam.im ^ 2 :=
    mul_nonneg hcoeff (sq_nonneg _)
  have hfac1 : 0 < lam.re ^ 2 + (p + r) * lam.re + (q + s) := by
    nlinarith [sq_nonneg lam.re]
  have hfac2 : 0 < lam.re ^ 2 + (p - r) * lam.re + (q - s) := by
    have hpr_sub : 0 < p - r := by linarith
    have hqs_sub : 0 < q - s := by linarith
    nlinarith [sq_nonneg lam.re, hpr_sub, hqs_sub]
  have hconst : 0 < (lam.re ^ 2 + p * lam.re + q) ^ 2 - (r * lam.re + s) ^ 2 := by
    have hfac_eq : (lam.re ^ 2 + p * lam.re + q) ^ 2 - (r * lam.re + s) ^ 2 =
        (lam.re ^ 2 + (p + r) * lam.re + (q + s)) *
          (lam.re ^ 2 + (p - r) * lam.re + (q - s)) := by ring
    rw [hfac_eq]
    exact mul_pos hfac1 hfac2
  linarith

/-- **Real-root dominance theorem**: when `0 ≤ τ`, `0 < p`, `0 < q`, `r ≤ 0`, `s ≤ 0`,
`0 ≤ p + r`, and `0 ≤ p ^ 2 - 2 * q - r ^ 2`, any positive real root `xStar > 0` of
`PaperLib.ODE.quadDelayRealFun p q r s τ` equals
`PaperLib.ODE.quadDelaySpectralAbscissa p q r s τ`. -/
theorem quadDelaySpectralAbscissa_eq_of_pos_real_root {p q r s τ xStar : ℝ}
    (hτ : 0 ≤ τ) (hp : 0 < p) (hq : 0 < q) (hr : r ≤ 0) (hs : s ≤ 0)
    (hpr : 0 ≤ p + r) (hdisc : 0 ≤ p ^ 2 - 2 * q - r ^ 2)
    (hx : 0 < xStar) (hroot : quadDelayRealFun p q r s τ xStar = 0) :
    quadDelaySpectralAbscissa p q r s τ = xStar := by
  have hchar_real : quadDelayCharFun p q r s τ (xStar : ℂ) = 0 := by
    rw [quadDelayCharFun_ofReal_eq, hroot, Complex.ofReal_zero]
  have hle : xStar ≤ quadDelaySpectralAbscissa p q r s τ := by
    simpa only [Complex.ofReal_re] using re_le_quadDelaySpectralAbscissa hτ hchar_real
  refine le_antisymm ?_ hle
  obtain ⟨lam, hlam, hre_eq⟩ :=
    exists_quadDelayCharFun_eq_zero_re_eq_spectralAbscissa p q r s τ hτ
  rw [← hre_eq]
  by_contra! hgt
  have hσ_pos : 0 < lam.re := hx.trans hgt
  have hmono := strictMonoOn_quadDelayRealFun_Ici (q := q) hr hs hτ hpr
  have hreal_gt : 0 < quadDelayRealFun p q r s τ lam.re := by
    rw [← hroot]
    exact hmono (Set.mem_Ici.mpr hx.le) (Set.mem_Ici.mpr hσ_pos.le) hgt
  rw [quadDelayRealFun_apply] at hreal_gt
  have hr_lin_nonpos : r * lam.re + s ≤ 0 :=
    add_nonpos (mul_nonpos_of_nonpos_of_nonneg hr hσ_pos.le) hs
  have hneg_exp_nonneg : 0 ≤ -(r * lam.re + s) * Real.exp (-τ * lam.re) :=
    mul_nonneg (neg_nonneg.mpr hr_lin_nonpos) (Real.exp_pos _).le
  have hquad_pos : 0 < lam.re ^ 2 + p * lam.re + q := by positivity
  have hlt_abs : -(r * lam.re + s) * Real.exp (-τ * lam.re) <
      lam.re ^ 2 + p * lam.re + q := by linarith
  have hsq_lt : (-(r * lam.re + s) * Real.exp (-τ * lam.re)) ^ 2 <
      (lam.re ^ 2 + p * lam.re + q) ^ 2 :=
    sq_lt_sq' (by linarith [hquad_pos]) hlt_abs
  have hexp_sq : (-(r * lam.re + s) * Real.exp (-τ * lam.re)) ^ 2 =
      Real.exp (-2 * τ * lam.re) * (r * lam.re + s) ^ 2 := by
    rw [mul_pow, neg_sq, mul_comm ((r * lam.re + s) ^ 2), sq (Real.exp (-τ * lam.re)),
      ← Real.exp_add]
    congr 2; ring
  have hconst_pos : 0 < (lam.re ^ 2 + p * lam.re + q) ^ 2 -
      Real.exp (-2 * τ * lam.re) * (r * lam.re + s) ^ 2 := by linarith
  have hexp_le : Real.exp (-2 * τ * lam.re) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hcr2 : Real.exp (-2 * τ * lam.re) * r ^ 2 ≤ r ^ 2 :=
    mul_le_of_le_one_left (sq_nonneg r) hexp_le
  have hcoeff : 0 ≤ 2 * lam.re ^ 2 + 2 * p * lam.re + p ^ 2 - 2 * q -
      Real.exp (-2 * τ * lam.re) * r ^ 2 := by
    nlinarith [sq_nonneg lam.re]
  have hid := normSq_quad_sub_mul_linear p q r s (Real.exp (-2 * τ * lam.re)) lam
  have hmod := normSq_quad_eq_exp_mul_normSq_linear hlam
  have hw4 : 0 ≤ lam.im ^ 4 := by positivity
  have hw2 : 0 ≤ (2 * lam.re ^ 2 + 2 * p * lam.re + p ^ 2 - 2 * q -
      Real.exp (-2 * τ * lam.re) * r ^ 2) * lam.im ^ 2 :=
    mul_nonneg hcoeff (sq_nonneg _)
  linarith [hconst_pos]

/-- **Instability under `q + s < 0`**: when `0 ≤ τ`, `r ≤ 0`, `s ≤ 0`, `0 ≤ p + r`,
and `q + s < 0`, `0 < PaperLib.ODE.quadDelaySpectralAbscissa p q r s τ`. -/
theorem quadDelaySpectralAbscissa_pos_of_q_add_s_neg {p q r s τ : ℝ}
    (hτ : 0 ≤ τ) (hr : r ≤ 0) (hs : s ≤ 0) (hpr : 0 ≤ p + r) (hqs : q + s < 0) :
    0 < quadDelaySpectralAbscissa p q r s τ := by
  obtain ⟨x, ⟨hx_pos, hx_root⟩, _⟩ :=
    existsUnique_pos_quadDelayRealFun_eq_zero hr hs hτ hpr hqs
  refine (quadDelaySpectralAbscissa_pos_iff p q r s τ hτ).mpr ⟨(x : ℂ), ?_, by simpa using hx_pos⟩
  rw [quadDelayCharFun_ofReal_eq, hx_root, Complex.ofReal_zero]

/-- **Spectral abscissa as the unique positive real root**: when `0 ≤ τ`, `0 < p`, `0 < q`,
`r ≤ 0`, `s ≤ 0`, `0 ≤ p + r`, `q + s < 0`, and `0 ≤ p ^ 2 - 2 * q - r ^ 2`,
`PaperLib.ODE.quadDelaySpectralAbscissa p q r s τ` is strictly positive and solves
`PaperLib.ODE.quadDelayRealFun p q r s τ`. -/
theorem quadDelayRealFun_quadDelaySpectralAbscissa_eq_zero {p q r s τ : ℝ}
    (hτ : 0 ≤ τ) (hp : 0 < p) (hq : 0 < q) (hr : r ≤ 0) (hs : s ≤ 0)
    (hpr : 0 ≤ p + r) (hqs : q + s < 0) (hdisc : 0 ≤ p ^ 2 - 2 * q - r ^ 2) :
    0 < quadDelaySpectralAbscissa p q r s τ ∧
      quadDelayRealFun p q r s τ (quadDelaySpectralAbscissa p q r s τ) = 0 := by
  obtain ⟨x, ⟨hx_pos, hx_root⟩, _⟩ :=
    existsUnique_pos_quadDelayRealFun_eq_zero hr hs hτ hpr hqs
  have hα : quadDelaySpectralAbscissa p q r s τ = x :=
    quadDelaySpectralAbscissa_eq_of_pos_real_root hτ hp hq hr hs hpr hdisc hx_pos hx_root
  rw [hα]
  exact ⟨hx_pos, hx_root⟩

/-- Under the real-root dominance hypotheses with `q + s < 0`, `α ≤ x` holds for `0 < x`
iff `0 ≤ PaperLib.ODE.quadDelayRealFun p q r s τ x`. -/
theorem quadDelaySpectralAbscissa_le_iff_realFun_nonneg {p q r s τ x : ℝ}
    (hτ : 0 ≤ τ) (hp : 0 < p) (hq : 0 < q) (hr : r ≤ 0) (hs : s ≤ 0)
    (hpr : 0 ≤ p + r) (hqs : q + s < 0) (hdisc : 0 ≤ p ^ 2 - 2 * q - r ^ 2)
    (hx : 0 < x) :
    quadDelaySpectralAbscissa p q r s τ ≤ x ↔ 0 ≤ quadDelayRealFun p q r s τ x := by
  obtain ⟨hα_pos, hα_root⟩ :=
    quadDelayRealFun_quadDelaySpectralAbscissa_eq_zero hτ hp hq hr hs hpr hqs hdisc
  have hmono := strictMonoOn_quadDelayRealFun_Ici (q := q) hr hs hτ hpr
  simpa only [hα_root] using
    (hmono.le_iff_le (Set.mem_Ici.mpr hα_pos.le) (Set.mem_Ici.mpr hx.le)).symm

/-- Under the real-root dominance hypotheses with `q + s < 0`, `α < x` holds for `0 < x`
iff `0 < PaperLib.ODE.quadDelayRealFun p q r s τ x`. -/
theorem quadDelaySpectralAbscissa_lt_iff_realFun_pos {p q r s τ x : ℝ}
    (hτ : 0 ≤ τ) (hp : 0 < p) (hq : 0 < q) (hr : r ≤ 0) (hs : s ≤ 0)
    (hpr : 0 ≤ p + r) (hqs : q + s < 0) (hdisc : 0 ≤ p ^ 2 - 2 * q - r ^ 2)
    (hx : 0 < x) :
    quadDelaySpectralAbscissa p q r s τ < x ↔ 0 < quadDelayRealFun p q r s τ x := by
  obtain ⟨hα_pos, hα_root⟩ :=
    quadDelayRealFun_quadDelaySpectralAbscissa_eq_zero hτ hp hq hr hs hpr hqs hdisc
  have hmono := strictMonoOn_quadDelayRealFun_Ici (q := q) hr hs hτ hpr
  simpa only [hα_root] using
    (hmono.lt_iff_lt (Set.mem_Ici.mpr hα_pos.le) (Set.mem_Ici.mpr hx.le)).symm

/-- Under the real-root dominance hypotheses with `q + s < 0`, `x < α` holds for `0 < x`
iff `PaperLib.ODE.quadDelayRealFun p q r s τ x < 0`. -/
theorem lt_quadDelaySpectralAbscissa_iff_realFun_neg {p q r s τ x : ℝ}
    (hτ : 0 ≤ τ) (hp : 0 < p) (hq : 0 < q) (hr : r ≤ 0) (hs : s ≤ 0)
    (hpr : 0 ≤ p + r) (hqs : q + s < 0) (hdisc : 0 ≤ p ^ 2 - 2 * q - r ^ 2)
    (hx : 0 < x) :
    x < quadDelaySpectralAbscissa p q r s τ ↔ quadDelayRealFun p q r s τ x < 0 := by
  obtain ⟨hα_pos, hα_root⟩ :=
    quadDelayRealFun_quadDelaySpectralAbscissa_eq_zero hτ hp hq hr hs hpr hqs hdisc
  have hmono := strictMonoOn_quadDelayRealFun_Ici (q := q) hr hs hτ hpr
  simpa only [hα_root] using
    (hmono.lt_iff_lt (Set.mem_Ici.mpr hx.le) (Set.mem_Ici.mpr hα_pos.le)).symm

/-- **Strict delay antitonicity of the spectral abscissa**: under the real-root dominance
hypotheses with `q + s < 0`, `τ ↦ PaperLib.ODE.quadDelaySpectralAbscissa p q r s τ` is strictly
decreasing on `[0, ∞)`. -/
theorem strictAntiOn_quadDelaySpectralAbscissa_tau {p q r s : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hr : r ≤ 0) (hs : s ≤ 0)
    (hpr : 0 ≤ p + r) (hqs : q + s < 0) (hdisc : 0 ≤ p ^ 2 - 2 * q - r ^ 2) :
    StrictAntiOn (fun τ ↦ quadDelaySpectralAbscissa p q r s τ) (Set.Ici 0) := by
  intro τ₁ hτ₁ τ₂ hτ₂ hτ_lt
  obtain ⟨hα₂_pos, hα₂_root⟩ :=
    quadDelayRealFun_quadDelaySpectralAbscissa_eq_zero hτ₂ hp hq hr hs hpr hqs hdisc
  have hs_neg : s < 0 := by linarith
  have hreal_neg : quadDelayRealFun p q r s τ₁ (quadDelaySpectralAbscissa p q r s τ₂) < 0 := by
    rw [← hα₂_root]
    exact quadDelayRealFun_lt_of_lt_tau hα₂_pos hr hs (Or.inr hs_neg) hτ_lt
  exact (lt_quadDelaySpectralAbscissa_iff_realFun_neg hτ₁ hp hq hr hs hpr hqs hdisc hα₂_pos).mpr
    hreal_neg

end RealRootDominance

/-! ### 3. Large-Delay Asymptotic Linear Scaling of the Inverse Spectral Abscissa -/

section LargeDelayAsymptotics

private lemma mul_spectralAbscissa_eq_log {p q r s τ : ℝ} (hτ : 0 ≤ τ)
    (hp : 0 < p) (hq : 0 < q) (hr : r ≤ 0) (hs : s ≤ 0)
    (hpr : 0 ≤ p + r) (hqs : q + s < 0) (hdisc : 0 ≤ p ^ 2 - 2 * q - r ^ 2) :
    let a := quadDelaySpectralAbscissa p q r s τ
    τ * a = Real.log (-s / q) + Real.log (1 + (r / s) * a) -
      Real.log (1 + (p / q) * a + q⁻¹ * a ^ 2) := by
  intro a
  obtain ⟨ha_pos, ha_root⟩ :=
    quadDelayRealFun_quadDelaySpectralAbscissa_eq_zero hτ hp hq hr hs hpr hqs hdisc
  have hs_neg : s < 0 := by linarith
  have hs_ne : s ≠ 0 := hs_neg.ne
  have hq_ne : q ≠ 0 := hq.ne'
  have hden_pos : 0 < 1 + (p / q) * a + q⁻¹ * a ^ 2 := by positivity
  have hrs_nonneg : 0 ≤ r / s := div_nonneg_of_nonpos hr hs_neg.le
  have hnum_pos : 0 < 1 + (r / s) * a := by linarith [mul_nonneg hrs_nonneg ha_pos.le]
  have hsq_pos : 0 < -s / q := div_pos (neg_pos.mpr hs_neg) hq
  have hquad_pos : 0 < a ^ 2 + p * a + q := by positivity
  have ha_eq : a ^ 2 + p * a + q = -(r * a + s) * Real.exp (-τ * a) := by
    rw [quadDelayRealFun_apply] at ha_root
    linarith
  have hexp_eq : Real.exp (τ * a) =
      (-s / q) * ((1 + (r / s) * a) / (1 + (p / q) * a + q⁻¹ * a ^ 2)) := by
    have hinv : Real.exp (τ * a) * Real.exp (-τ * a) = 1 := by
      rw [← Real.exp_add, show τ * a + -τ * a = 0 by ring, Real.exp_zero]
    have hmul_lhs : Real.exp (τ * a) * (a ^ 2 + p * a + q) = -(r * a + s) := by
      rw [ha_eq]
      calc Real.exp (τ * a) * (-(r * a + s) * Real.exp (-τ * a))
          = -(r * a + s) * (Real.exp (τ * a) * Real.exp (-τ * a)) := by ring
        _ = -(r * a + s) := by rw [hinv, mul_one]
    have hquad_fac : a ^ 2 + p * a + q = q * (1 + (p / q) * a + q⁻¹ * a ^ 2) := by
      field_simp [hq_ne]; ring
    have hlin_fac : -(r * a + s) = (-s) * (1 + (r / s) * a) := by
      field_simp [hs_ne]; ring
    have hmul_rhs : (-s / q) * ((1 + (r / s) * a) / (1 + (p / q) * a + q⁻¹ * a ^ 2)) *
        (a ^ 2 + p * a + q) = -(r * a + s) := by
      rw [hquad_fac, hlin_fac]
      calc (-s / q) * ((1 + (r / s) * a) / (1 + (p / q) * a + q⁻¹ * a ^ 2)) *
            (q * (1 + (p / q) * a + q⁻¹ * a ^ 2))
          = (-s) * (1 + (r / s) * a) * (q / q) *
              ((1 + (p / q) * a + q⁻¹ * a ^ 2) / (1 + (p / q) * a + q⁻¹ * a ^ 2)) := by ring
        _ = (-s) * (1 + (r / s) * a) := by
            rw [div_self hq_ne, div_self hden_pos.ne', mul_one, mul_one]
    exact mul_right_cancel₀ hquad_pos.ne' (hmul_lhs.trans hmul_rhs.symm)
  calc
    τ * a = Real.log (Real.exp (τ * a)) := (Real.log_exp (τ * a)).symm
    _ = Real.log ((-s / q) * ((1 + (r / s) * a) / (1 + (p / q) * a + q⁻¹ * a ^ 2))) := by
          rw [hexp_eq]
    _ = Real.log (-s / q) +
          Real.log ((1 + (r / s) * a) / (1 + (p / q) * a + q⁻¹ * a ^ 2)) :=
          Real.log_mul hsq_pos.ne' (div_pos hnum_pos hden_pos).ne'
    _ = Real.log (-s / q) + Real.log (1 + (r / s) * a) -
          Real.log (1 + (p / q) * a + q⁻¹ * a ^ 2) := by
          rw [Real.log_div hnum_pos.ne' hden_pos.ne']; ring

/-- **Zero-limit of the spectral abscissa as `τ → ∞`**: under the real-root dominance
hypotheses with `q + s < 0`, `PaperLib.ODE.quadDelaySpectralAbscissa p q r s τ → 0` as
`τ → ∞`. -/
theorem tendsto_quadDelaySpectralAbscissa_atTop_zero {p q r s : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hr : r ≤ 0) (hs : s ≤ 0)
    (hpr : 0 ≤ p + r) (hqs : q + s < 0) (hdisc : 0 ≤ p ^ 2 - 2 * q - r ^ 2) :
    Tendsto (fun τ ↦ quadDelaySpectralAbscissa p q r s τ) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hexp_lim : Tendsto (fun τ : ℝ ↦ ε ^ 2 + p * ε + q + (r * ε + s) * Real.exp (-τ * ε))
      atTop (𝓝 (ε ^ 2 + p * ε + q)) := by
    have hexp0 : Tendsto (fun τ : ℝ ↦ Real.exp (-τ * ε)) atTop (𝓝 0) := by
      have harg : Tendsto (fun τ : ℝ ↦ -τ * ε) atTop atBot := by
        simpa only [neg_mul, Function.comp_def, id_eq] using
          tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const hε)
      exact Real.tendsto_exp_atBot.comp harg
    have h0 : Tendsto (fun τ : ℝ ↦ (r * ε + s) * Real.exp (-τ * ε)) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul hexp0
    simpa only [add_zero] using tendsto_const_nhds.add h0
  have hpos_lim : 0 < ε ^ 2 + p * ε + q := by positivity
  have hev_pos : ∀ᶠ τ in atTop,
      0 < ε ^ 2 + p * ε + q + (r * ε + s) * Real.exp (-τ * ε) :=
    hexp_lim.eventually (lt_mem_nhds hpos_lim)
  obtain ⟨T, hT⟩ := eventually_atTop.mp ((eventually_ge_atTop (0 : ℝ)).and hev_pos)
  refine ⟨T, fun τ hτ ↦ ?_⟩
  obtain ⟨hτ_nonneg, hreal_pos⟩ := hT τ hτ
  have hα_pos : 0 < quadDelaySpectralAbscissa p q r s τ :=
    (quadDelayRealFun_quadDelaySpectralAbscissa_eq_zero hτ_nonneg hp hq hr hs hpr hqs hdisc).1
  have hα_lt : quadDelaySpectralAbscissa p q r s τ < ε :=
    (quadDelaySpectralAbscissa_lt_iff_realFun_pos hτ_nonneg hp hq hr hs hpr hqs hdisc hε).mpr
      (by simpa only [quadDelayRealFun_apply] using hreal_pos)
  rw [Real.dist_eq, sub_zero, abs_of_pos hα_pos]
  exact hα_lt

/-- **Logarithmic delay-abscissa product limit**: under the real-root dominance hypotheses
with `q + s < 0`, `τ * PaperLib.ODE.quadDelaySpectralAbscissa p q r s τ → Real.log (-s / q)` as
`τ → ∞`. -/
theorem tendsto_mul_quadDelaySpectralAbscissa_atTop {p q r s : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hr : r ≤ 0) (hs : s ≤ 0)
    (hpr : 0 ≤ p + r) (hqs : q + s < 0) (hdisc : 0 ≤ p ^ 2 - 2 * q - r ^ 2) :
    Tendsto (fun τ ↦ τ * quadDelaySpectralAbscissa p q r s τ) atTop (𝓝 (Real.log (-s / q))) := by
  have hα_zero := tendsto_quadDelaySpectralAbscissa_atTop_zero hp hq hr hs hpr hqs hdisc
  have hlog_num : Tendsto (fun τ ↦ Real.log (1 + (r / s) * quadDelaySpectralAbscissa p q r s τ))
      atTop (𝓝 0) := by
    have harg : Tendsto (fun τ ↦ 1 + (r / s) * quadDelaySpectralAbscissa p q r s τ)
        atTop (𝓝 1) := by
      simpa only [mul_zero, add_zero] using
        tendsto_const_nhds.add (tendsto_const_nhds.mul hα_zero)
    have hcomp := (Real.continuousAt_log one_ne_zero).tendsto.comp harg
    simpa only [Real.log_one, Function.comp_def] using hcomp
  have hlog_den : Tendsto
      (fun τ ↦ Real.log (1 + (p / q) * quadDelaySpectralAbscissa p q r s τ +
        q⁻¹ * (quadDelaySpectralAbscissa p q r s τ) ^ 2))
      atTop (𝓝 0) := by
    have harg : Tendsto
        (fun τ ↦ 1 + (p / q) * quadDelaySpectralAbscissa p q r s τ +
          q⁻¹ * (quadDelaySpectralAbscissa p q r s τ) ^ 2)
        atTop (𝓝 1) := by
      simpa only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow] using
        (tendsto_const_nhds.add (tendsto_const_nhds.mul hα_zero)).add
          (tendsto_const_nhds.mul (hα_zero.pow 2))
    have hcomp := (Real.continuousAt_log one_ne_zero).tendsto.comp harg
    simpa only [Real.log_one, Function.comp_def] using hcomp
  have hlim : Tendsto
      (fun τ ↦ Real.log (-s / q) +
        Real.log (1 + (r / s) * quadDelaySpectralAbscissa p q r s τ) -
        Real.log (1 + (p / q) * quadDelaySpectralAbscissa p q r s τ +
          q⁻¹ * (quadDelaySpectralAbscissa p q r s τ) ^ 2))
      atTop (𝓝 (Real.log (-s / q))) := by
    simpa only [add_zero, sub_zero] using (tendsto_const_nhds.add hlog_num).sub hlog_den
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with τ hτ
  exact (mul_spectralAbscissa_eq_log hτ hp hq hr hs hpr hqs hdisc).symm

/-- **Leading linear slope of the inverse spectral abscissa**: under the real-root dominance
hypotheses with `q + s < 0`, `(PaperLib.ODE.quadDelaySpectralAbscissa p q r s τ)⁻¹ / τ`
converges to `(Real.log (-s / q))⁻¹` as `τ → ∞`. -/
theorem tendsto_inv_quadDelaySpectralAbscissa_div_tau {p q r s : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hr : r ≤ 0) (hs : s ≤ 0)
    (hpr : 0 ≤ p + r) (hqs : q + s < 0) (hdisc : 0 ≤ p ^ 2 - 2 * q - r ^ 2) :
    Tendsto (fun τ ↦ (quadDelaySpectralAbscissa p q r s τ)⁻¹ / τ) atTop
      (𝓝 (Real.log (-s / q))⁻¹) := by
  have hlog_pos : 0 < Real.log (-s / q) :=
    Real.log_pos ((one_lt_div hq).mpr (by linarith))
  have hinv := (tendsto_mul_quadDelaySpectralAbscissa_atTop hp hq hr hs hpr hqs hdisc).inv₀
    hlog_pos.ne'
  refine hinv.congr fun τ ↦ ?_
  rw [div_eq_mul_inv, mul_inv_rev]

/-- **Second-order linear asymptote of the inverse spectral abscissa**: under the real-root
dominance hypotheses with `q + s < 0`,
`(PaperLib.ODE.quadDelaySpectralAbscissa p q r s τ)⁻¹ - τ / Real.log (-s / q)` converges to
`(p / q - r / s) / Real.log (-s / q)` as `τ → ∞`. -/
theorem tendsto_inv_quadDelaySpectralAbscissa_sub_linear {p q r s : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hr : r ≤ 0) (hs : s ≤ 0)
    (hpr : 0 ≤ p + r) (hqs : q + s < 0) (hdisc : 0 ≤ p ^ 2 - 2 * q - r ^ 2) :
    Tendsto (fun τ ↦ (quadDelaySpectralAbscissa p q r s τ)⁻¹ - τ / Real.log (-s / q)) atTop
      (𝓝 ((p / q - r / s) / Real.log (-s / q))) := by
  let L : ℝ := Real.log (-s / q)
  have hL_pos : 0 < L := Real.log_pos ((one_lt_div hq).mpr (by linarith))
  have hL_ne : L ≠ 0 := hL_pos.ne'
  let g₁ : ℝ → ℝ := fun x ↦ Real.log (1 + (p / q) * x + q⁻¹ * x ^ 2)
  let g₂ : ℝ → ℝ := fun x ↦ Real.log (1 + (r / s) * x)
  have hg₁ : HasDerivAt g₁ (p / q) 0 := by
    have hpoly : HasDerivAt (fun x : ℝ ↦ 1 + (p / q) * x + q⁻¹ * x ^ 2) (p / q) 0 := by
      have h1 : HasDerivAt (fun x : ℝ ↦ 1 + (p / q) * x) (p / q) 0 := by
        simpa using
          (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add ((hasDerivAt_id (0 : ℝ)).const_mul (p / q))
      have h2 : HasDerivAt (fun x : ℝ ↦ q⁻¹ * x ^ 2) 0 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).fun_pow 2).const_mul q⁻¹
      simpa using h1.fun_add h2
    simpa [g₁] using hpoly.log (by norm_num)
  have hg₂ : HasDerivAt g₂ (r / s) 0 := by
    have hlin : HasDerivAt (fun x : ℝ ↦ 1 + (r / s) * x) (r / s) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add
        ((hasDerivAt_id (0 : ℝ)).const_mul (r / s))
    simpa [g₂] using hlin.log (by norm_num)
  have hg₁_slope : Tendsto (fun x : ℝ ↦ x⁻¹ * g₁ x) (𝓝[>] 0) (𝓝 (p / q)) := by
    simpa [g₁, smul_eq_mul] using hg₁.tendsto_slope_zero_right
  have hg₂_slope : Tendsto (fun x : ℝ ↦ x⁻¹ * g₂ x) (𝓝[>] 0) (𝓝 (r / s)) := by
    simpa [g₂, smul_eq_mul] using hg₂.tendsto_slope_zero_right
  have hdiff : Tendsto (fun x : ℝ ↦ (x⁻¹ * g₁ x - x⁻¹ * g₂ x) / L) (𝓝[>] 0)
      (𝓝 ((p / q - r / s) / L)) :=
    (hg₁_slope.sub hg₂_slope).div_const L
  have hα_zero := tendsto_quadDelaySpectralAbscissa_atTop_zero hp hq hr hs hpr hqs hdisc
  have hα_gt : Tendsto (fun τ ↦ quadDelaySpectralAbscissa p q r s τ) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hα_zero, (eventually_ge_atTop (0 : ℝ)).mono fun τ hτ ↦
      (quadDelayRealFun_quadDelaySpectralAbscissa_eq_zero hτ hp hq hr hs hpr hqs hdisc).1⟩
  refine (hdiff.comp hα_gt).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with τ hτ
  set a : ℝ := quadDelaySpectralAbscissa p q r s τ
  have ha_pos : 0 < a :=
    (quadDelayRealFun_quadDelaySpectralAbscissa_eq_zero hτ hp hq hr hs hpr hqs hdisc).1
  have hmul_eq := mul_spectralAbscissa_eq_log hτ hp hq hr hs hpr hqs hdisc
  dsimp only at hmul_eq
  have hg_sub : g₁ a - g₂ a = L - τ * a := by dsimp [g₁, g₂, L]; linarith
  calc
    (a⁻¹ * g₁ a - a⁻¹ * g₂ a) / L = a⁻¹ * (g₁ a - g₂ a) / L := by ring
    _ = a⁻¹ * (L - τ * a) / L := by rw [hg_sub]
    _ = a⁻¹ - τ / L := by field_simp [ha_pos.ne', hL_ne]

end LargeDelayAsymptotics

/-! ### 4. Purely Imaginary Roots and Hopf Crossing Characterization -/

section HopfCrossing

/-- **Purely imaginary root trigonometric system**: `Complex.I * ω` is a root of
`PaperLib.ODE.quadDelayCharFun p q r s τ` if and only if the real and imaginary components
vanish: `q - ω ^ 2 + s * Real.cos (τ * ω) + r * ω * Real.sin (τ * ω) = 0` and
`p * ω + r * ω * Real.cos (τ * ω) - s * Real.sin (τ * ω) = 0`. -/
theorem quadDelayCharFun_I_mul_eq_zero_iff (p q r s τ ω : ℝ) :
    quadDelayCharFun p q r s τ (Complex.I * (ω : ℂ)) = 0 ↔
      (q - ω ^ 2 + s * Real.cos (τ * ω) + r * ω * Real.sin (τ * ω) = 0) ∧
        (p * ω + r * ω * Real.cos (τ * ω) - s * Real.sin (τ * ω) = 0) := by
  have hexp : Complex.exp (-(τ : ℂ) * (Complex.I * (ω : ℂ))) =
      ((Real.cos (τ * ω) : ℂ) - (Real.sin (τ * ω) : ℂ) * Complex.I) := by
    rw [show -(τ : ℂ) * (Complex.I * (ω : ℂ)) = ((-((τ * ω : ℝ)) : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  rw [quadDelayCharFun_apply, hexp, Complex.ext_iff]
  simp only [Complex.zero_re, Complex.zero_im, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    sq]
  constructor <;> intro ⟨hre, him⟩ <;> exact ⟨by linarith, by linarith⟩

/-- **Hopf frequency quartic**: every purely imaginary root `Complex.I * ω` of
`PaperLib.ODE.quadDelayCharFun p q r s τ` satisfies
`ω ^ 4 + (p ^ 2 - 2 * q - r ^ 2) * ω ^ 2 + (q ^ 2 - s ^ 2) = 0`. -/
theorem hopf_freq_quartic_of_I_mul_eq_zero {p q r s τ ω : ℝ}
    (h : quadDelayCharFun p q r s τ (Complex.I * (ω : ℂ)) = 0) :
    ω ^ 4 + (p ^ 2 - 2 * q - r ^ 2) * ω ^ 2 + (q ^ 2 - s ^ 2) = 0 := by
  obtain ⟨h1, h2⟩ := (quadDelayCharFun_I_mul_eq_zero_iff p q r s τ ω).mp h
  have htrig := Real.cos_sq_add_sin_sq (τ * ω)
  linear_combination (ω ^ 2 - q + s * Real.cos (τ * ω) + r * ω * Real.sin (τ * ω)) * (-h1) +
    (p * ω - r * ω * Real.cos (τ * ω) + s * Real.sin (τ * ω)) * h2 +
    (s ^ 2 + r ^ 2 * ω ^ 2) * htrig

/-- **Critical Hopf frequency** in the pure derivative-delay case (`s = 0`, `p + r < 0`). -/
noncomputable def hopfCriticalFreq (p q r : ℝ) : ℝ :=
  Real.sqrt (((r ^ 2 - p ^ 2 + 2 * q) - Real.sqrt ((r ^ 2 - p ^ 2) * (r ^ 2 - p ^ 2 + 4 * q))) / 2)

/-- Explicit defining formula for `PaperLib.ODE.hopfCriticalFreq`. -/
theorem hopfCriticalFreq_def (p q r : ℝ) :
    hopfCriticalFreq p q r =
      Real.sqrt (((r ^ 2 - p ^ 2 + 2 * q) -
        Real.sqrt ((r ^ 2 - p ^ 2) * (r ^ 2 - p ^ 2 + 4 * q))) / 2) := by rfl

/-- **Critical Hopf delay** in the pure derivative-delay case (`s = 0`, `p + r < 0`). -/
noncomputable def hopfCriticalDelay (p q r : ℝ) : ℝ :=
  Real.arccos (-p / r) / hopfCriticalFreq p q r

/-- Explicit defining formula for `PaperLib.ODE.hopfCriticalDelay`. -/
theorem hopfCriticalDelay_def (p q r : ℝ) :
    hopfCriticalDelay p q r = Real.arccos (-p / r) / hopfCriticalFreq p q r := by rfl

private lemma hopfCriticalFreq_sq_pos {p q r : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hr : r < 0) (hpr : p + r < 0) :
    0 < ((r ^ 2 - p ^ 2 + 2 * q) - Real.sqrt ((r ^ 2 - p ^ 2) * (r ^ 2 - p ^ 2 + 4 * q))) / 2 := by
  have hr2_gt : p ^ 2 < r ^ 2 := by nlinarith
  have hA_pos : 0 < r ^ 2 - p ^ 2 := sub_pos.mpr hr2_gt
  have hB_pos : 0 < r ^ 2 - p ^ 2 + 2 * q := by linarith
  have hdisc_lt : (r ^ 2 - p ^ 2) * (r ^ 2 - p ^ 2 + 4 * q) < (r ^ 2 - p ^ 2 + 2 * q) ^ 2 := by
    nlinarith [hA_pos]
  have hsqrt_lt : Real.sqrt ((r ^ 2 - p ^ 2) * (r ^ 2 - p ^ 2 + 4 * q)) < r ^ 2 - p ^ 2 + 2 * q :=
    (Real.sqrt_lt' hB_pos).mpr hdisc_lt
  linarith

/-- Positivity of `PaperLib.ODE.hopfCriticalFreq p q r` when
`0 < p`, `0 < q`, `r < 0`, `p + r < 0`. -/
theorem hopfCriticalFreq_pos {p q r : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hr : r < 0) (hpr : p + r < 0) :
    0 < hopfCriticalFreq p q r := by
  rw [hopfCriticalFreq_def]
  exact Real.sqrt_pos.mpr (hopfCriticalFreq_sq_pos hp hq hr hpr)

/-- Positivity of `PaperLib.ODE.hopfCriticalDelay p q r` when
`0 < p`, `0 < q`, `r < 0`, `p + r < 0`. -/
theorem hopfCriticalDelay_pos {p q r : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hr : r < 0) (hpr : p + r < 0) :
    0 < hopfCriticalDelay p q r := by
  rw [hopfCriticalDelay_def]
  have hdiv_lt : -p / r < 1 := (div_lt_one_of_neg hr).mpr (by linarith)
  have harccos_pos : 0 < Real.arccos (-p / r) := Real.arccos_pos.mpr hdiv_lt
  exact div_pos harccos_pos (hopfCriticalFreq_pos hp hq hr hpr)

/-- **Exact Hopf crossing**: when `0 < p`, `0 < q`, `r < 0`, and `p + r < 0`,
`Complex.I * hopfCriticalFreq p q r` is a purely imaginary root of
`PaperLib.ODE.quadDelayCharFun p q r 0 (hopfCriticalDelay p q r)`. -/
theorem quadDelayCharFun_I_mul_hopfCriticalFreq_eq_zero {p q r : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hr : r < 0) (hpr : p + r < 0) :
    quadDelayCharFun p q r 0 (hopfCriticalDelay p q r) (Complex.I * (hopfCriticalFreq p q r : ℂ)) =
      0 := by
  rw [quadDelayCharFun_I_mul_eq_zero_iff]
  set ω : ℝ := hopfCriticalFreq p q r
  set τ : ℝ := hopfCriticalDelay p q r
  have hω_pos : 0 < ω := hopfCriticalFreq_pos hp hq hr hpr
  have hτ_mul : τ * ω = Real.arccos (-p / r) := by
    dsimp only [τ]
    rw [hopfCriticalDelay_def]
    change Real.arccos (-p / r) / ω * ω = Real.arccos (-p / r)
    field_simp [hω_pos.ne']
  have hdiv_ge : -1 ≤ -p / r := (le_div_iff_of_neg hr).mpr (by linarith)
  have hdiv_le : -p / r ≤ 1 := (div_le_iff_of_neg hr).mpr (by linarith)
  have hcos : Real.cos (τ * ω) = -p / r := by
    rw [hτ_mul, Real.cos_arccos hdiv_ge hdiv_le]
  have hr2_gt : p ^ 2 < r ^ 2 := by nlinarith
  have hA_pos : 0 < r ^ 2 - p ^ 2 := sub_pos.mpr hr2_gt
  have hsin : Real.sin (τ * ω) = Real.sqrt (r ^ 2 - p ^ 2) / (-r) := by
    have hsq_r : Real.sqrt ((-r) ^ 2) = -r := Real.sqrt_sq (by linarith)
    rw [hτ_mul, Real.sin_arccos, show 1 - (-p / r) ^ 2 = (r ^ 2 - p ^ 2) / (-r) ^ 2 by
      field_simp [hr.ne], Real.sqrt_div hA_pos.le, hsq_r]
  have hω_sq : ω ^ 2 =
      ((r ^ 2 - p ^ 2 + 2 * q) - Real.sqrt ((r ^ 2 - p ^ 2) * (r ^ 2 - p ^ 2 + 4 * q))) / 2 := by
    dsimp only [ω]
    rw [hopfCriticalFreq_def]
    exact Real.sq_sqrt (hopfCriticalFreq_sq_pos hp hq hr hpr).le
  have hdisc_nn : 0 ≤ (r ^ 2 - p ^ 2) * (r ^ 2 - p ^ 2 + 4 * q) := by positivity
  have hquartic_ω : ω ^ 4 - (r ^ 2 - p ^ 2 + 2 * q) * ω ^ 2 + q ^ 2 = 0 := by
    have hsq_disc : Real.sqrt ((r ^ 2 - p ^ 2) * (r ^ 2 - p ^ 2 + 4 * q)) ^ 2 =
        (r ^ 2 - p ^ 2) * (r ^ 2 - p ^ 2 + 4 * q) := Real.sq_sqrt hdisc_nn
    rw [show ω ^ 4 = (ω ^ 2) ^ 2 by ring, hω_sq]
    linear_combination (1 / 4 : ℝ) * hsq_disc
  have hA_lt_disc : (r ^ 2 - p ^ 2) ^ 2 < (r ^ 2 - p ^ 2) * (r ^ 2 - p ^ 2 + 4 * q) := by
    nlinarith
  have hA_lt_sqrt : r ^ 2 - p ^ 2 < Real.sqrt ((r ^ 2 - p ^ 2) * (r ^ 2 - p ^ 2 + 4 * q)) :=
    Real.lt_sqrt_of_sq_lt hA_lt_disc
  have hω_sq_lt_q : ω ^ 2 < q := by linarith
  have hq_sub_eq : q - ω ^ 2 = ω * Real.sqrt (r ^ 2 - p ^ 2) := by
    have hsq_eq : (q - ω ^ 2) ^ 2 = (ω * Real.sqrt (r ^ 2 - p ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hA_pos.le]
      linear_combination hquartic_ω
    have hpos_lhs : 0 < q - ω ^ 2 := sub_pos.mpr hω_sq_lt_q
    have hpos_rhs : 0 < ω * Real.sqrt (r ^ 2 - p ^ 2) :=
      mul_pos hω_pos (Real.sqrt_pos.mpr hA_pos)
    nlinarith [hpos_lhs]
  refine ⟨?_, ?_⟩
  · rw [zero_mul, add_zero, hsin]
    have hmul : r * ω * (Real.sqrt (r ^ 2 - p ^ 2) / (-r)) = -(ω * Real.sqrt (r ^ 2 - p ^ 2)) := by
      field_simp [hr.ne]
    rw [hmul, ← hq_sub_eq]
    ring
  · rw [hcos, zero_mul, sub_zero]
    field_simp [hr.ne]
    ring

end HopfCrossing

/-! ### 5. Concrete Examples -/

section Examples

-- **Delay-independent stability example**: `quadDelaySpectralAbscissa 3 2 (-2) (-1) 1 < 0`
-- via `PaperLib.ODE.quadDelaySpectralAbscissa_neg_of_coeff_bounds`.
example : quadDelaySpectralAbscissa 3 2 (-2) (-1) 1 < 0 :=
  quadDelaySpectralAbscissa_neg_of_coeff_bounds zero_le_one (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

-- **Exact positive real-root dominance example**:
-- `quadDelaySpectralAbscissa 3 1 (-2) (-8) (Real.log 2) = 1` via
-- `PaperLib.ODE.quadDelaySpectralAbscissa_eq_of_pos_real_root`.
example : quadDelaySpectralAbscissa 3 1 (-2) (-8) (Real.log 2) = 1 := by
  have hlog : 0 ≤ Real.log 2 := (Real.log_pos one_lt_two).le
  refine quadDelaySpectralAbscissa_eq_of_pos_real_root hlog (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) one_pos ?_
  simp only [quadDelayRealFun_apply, mul_one, one_pow, Real.exp_neg,
    Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  norm_num

-- **Exact Hopf crossing example**: for `(p, q, r) = (1, 6, -2)`, the critical Hopf
-- frequency is `Real.sqrt 3`, the critical Hopf delay is `Real.pi / (3 * Real.sqrt 3)`, and
-- `Complex.I * Real.sqrt 3` is a root of `PaperLib.ODE.quadDelayCharFun` at `s = 0`.
example :
    hopfCriticalFreq 1 6 (-2) = Real.sqrt 3 ∧
      hopfCriticalDelay 1 6 (-2) = Real.pi / (3 * Real.sqrt 3) ∧
      quadDelayCharFun 1 6 (-2) 0 (hopfCriticalDelay 1 6 (-2))
        (Complex.I * (hopfCriticalFreq 1 6 (-2) : ℂ)) = 0 := by
  have hfreq : hopfCriticalFreq 1 6 (-2) = Real.sqrt 3 := by
    rw [hopfCriticalFreq_def]
    have h81 : Real.sqrt ((((-2 : ℝ) ^ 2 - 1 ^ 2) * ((-2) ^ 2 - 1 ^ 2 + 4 * 6))) = 9 := by
      rw [show ((-2 : ℝ) ^ 2 - 1 ^ 2) * ((-2) ^ 2 - 1 ^ 2 + 4 * 6) = (9 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [h81]
    norm_num
  have harccos_half : Real.arccos (1 / 2 : ℝ) = Real.pi / 3 :=
    Real.arccos_eq_of_eq_cos (by positivity) (by linarith [Real.pi_pos])
      Real.cos_pi_div_three.symm
  have hdelay : hopfCriticalDelay 1 6 (-2) = Real.pi / (3 * Real.sqrt 3) := by
    rw [hopfCriticalDelay_def, hfreq, show -((1 : ℝ)) / (-2) = 1 / 2 by norm_num, harccos_half]
    ring
  exact ⟨hfreq, hdelay, quadDelayCharFun_I_mul_hopfCriticalFreq_eq_zero (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)⟩

end Examples

end PaperLib.ODE

end
