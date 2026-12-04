module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Single-Delay Caputo Fractional Characteristic Quasipolynomials and Hopf Crossings

Definitions, analyticity, critical crossing parameters, imaginary-axis root characterization, and
Hopf transversality for the scalar Caputo fractional delay characteristic quasipolynomial
$$P_{\alpha, a, b, \tau}(z) = z^\alpha - a - b e^{-z \tau}$$
for fractional order $\alpha \in (0, 1]$, real coefficients $a, b \in \mathbb{R}$, and
nonnegative delay $\tau \ge 0$.

## Main declarations

* `FractionalDelayDifferential.singleDelayCharPoly`,
  `FractionalDelayDifferential.singleDelayCharPoly_def`,
  `FractionalDelayDifferential.singleDelayCharPoly_apply`: characteristic quasipolynomial
  $z^\alpha - a - b e^{-z \tau}$.
* `FractionalDelayDifferential.singleDelayCrossOmegaPow`,
  `FractionalDelayDifferential.singleDelayCrossOmegaPow_def`,
  `FractionalDelayDifferential.singleDelayCrossFreq`,
  `FractionalDelayDifferential.singleDelayCrossFreq_def`,
  `FractionalDelayDifferential.singleDelayCritCos`,
  `FractionalDelayDifferential.singleDelayCritCos_def`,
  `FractionalDelayDifferential.singleDelayCritTau`,
  `FractionalDelayDifferential.singleDelayCritTau_def`,
  `FractionalDelayDifferential.singleDelayHopfTauSeq`,
  `FractionalDelayDifferential.singleDelayHopfTauSeq_def`,
  `FractionalDelayDifferential.singleDelayHopfTauSeq_apply`,
  `FractionalDelayDifferential.singleDelayHopfTauSeq_zero`: critical crossing power
  $\omega_*^\alpha$, crossing frequency $\omega_* > 0$, critical cosine, critical Hopf delay
  $\tau_* > 0$, and Hopf crossing delay sequence $(\tau_k)_{k \ge 0}$ for $b < -|a|$.
* `FractionalDelayDifferential.singleDelayCharPoly_zero`,
  `FractionalDelayDifferential.singleDelayCharPoly_zero_delay`,
  `FractionalDelayDifferential.singleDelayCharPoly_conj`,
  `FractionalDelayDifferential.analyticOnNhd_singleDelayCharPoly`,
  `FractionalDelayDifferential.analyticOnNhd_singleDelayCharPoly_im_pos`,
  `FractionalDelayDifferential.continuousOn_singleDelayCharPoly`,
  `FractionalDelayDifferential.hasDerivAt_singleDelayCharPoly_of_slitPlane`,
  `FractionalDelayDifferential.hasDerivAt_singleDelayCharPoly`: algebraic evaluations, conjugate
  symmetry, analyticity on $\mathrm{Re}(z) > 0$ and $\mathrm{Im}(z) > 0$, continuity on
  $\mathrm{Re}(z) \ge 0$, and complex derivatives on the slit plane and open right half-plane.
* `FractionalDelayDifferential.singleDelayCrossOmegaPow_pos`,
  `FractionalDelayDifferential.singleDelayCrossFreq_pos`,
  `FractionalDelayDifferential.singleDelayCritCos_mem_Ioo`,
  `FractionalDelayDifferential.singleDelayCritTau_pos`,
  `FractionalDelayDifferential.singleDelayCritTau_lt_pi_div`: positivity and range bounds
  $0 < \tau_* < \pi / \omega_*$ for the critical crossing parameters.
* `FractionalDelayDifferential.singleDelayCharPoly_purelyImag_hopfTauSeq`,
  `FractionalDelayDifferential.singleDelayCharPoly_purelyImag_critTau_eq_zero`,
  `FractionalDelayDifferential.singleDelayCharPoly_neg_purelyImag_critTau_eq_zero`,
  `FractionalDelayDifferential.singleDelayCharPoly_purelyImag_eq_zero_iff`,
  `FractionalDelayDifferential.singleDelayCharPoly_purelyImag_ne_zero_of_lt`,
  `FractionalDelayDifferential.hopf_transversality_singleDelay_hopfTauSeq`,
  `FractionalDelayDifferential.hopf_transversality_singleDelay`: complete classification of
  imaginary-axis crossing roots across $(\tau_k)_{k \ge 0}$, absence of imaginary-axis roots
  for $0 \le \tau < \tau_*$, and strict Hopf transversality $\mathrm{Re}(-P_\tau / P_z) > 0$.
-/

public section

namespace FractionalDelayDifferential

open Complex Filter Metric Real Set
open scoped Topology

/-! ### 1. Definitions and Basic Properties -/

section Definitions

/-- Characteristic quasipolynomial $P_{\alpha, a, b, \tau}(z) = z^\alpha - a - b e^{-z \tau}$
for a scalar Caputo fractional delay differential equation of order $\alpha$ with delay $\tau$. -/
noncomputable def singleDelayCharPoly (α a b τ : ℝ) (z : ℂ) : ℂ :=
  z ^ (α : ℂ) - (a : ℂ) - (b : ℂ) * Complex.exp (-z * (τ : ℂ))

/-- Definitional unfolding of `singleDelayCharPoly` as a function of `z`. -/
theorem singleDelayCharPoly_def (α a b τ : ℝ) :
    singleDelayCharPoly α a b τ =
      fun z : ℂ ↦ z ^ (α : ℂ) - (a : ℂ) - (b : ℂ) * Complex.exp (-z * (τ : ℂ)) := by
  rfl

/-- Pointwise evaluation of `singleDelayCharPoly`. -/
@[simp, grind =]
theorem singleDelayCharPoly_apply (α a b τ : ℝ) (z : ℂ) :
    singleDelayCharPoly α a b τ z =
      z ^ (α : ℂ) - (a : ℂ) - (b : ℂ) * Complex.exp (-z * (τ : ℂ)) := by
  rfl

/-- Critical crossing power $\omega_*^\alpha = a \cos(\alpha \pi / 2) +
\sqrt{b^2 - a^2 \sin^2(\alpha \pi / 2)}$ on the imaginary axis when $b < -|a|$. -/
noncomputable def singleDelayCrossOmegaPow (α a b : ℝ) : ℝ :=
  a * Real.cos (α * Real.pi / 2) +
    Real.sqrt (b ^ 2 - a ^ 2 * Real.sin (α * Real.pi / 2) ^ 2)

/-- Definitional unfolding of `singleDelayCrossOmegaPow`. -/
theorem singleDelayCrossOmegaPow_def (α a b : ℝ) :
    singleDelayCrossOmegaPow α a b =
      a * Real.cos (α * Real.pi / 2) +
        Real.sqrt (b ^ 2 - a ^ 2 * Real.sin (α * Real.pi / 2) ^ 2) := by
  rfl

/-- Critical imaginary-axis crossing frequency $\omega_* = (\omega_*^\alpha)^{1 / \alpha}$. -/
noncomputable def singleDelayCrossFreq (α a b : ℝ) : ℝ :=
  (singleDelayCrossOmegaPow α a b) ^ (1 / α)

/-- Definitional unfolding of `singleDelayCrossFreq`. -/
theorem singleDelayCrossFreq_def (α a b : ℝ) :
    singleDelayCrossFreq α a b = (singleDelayCrossOmegaPow α a b) ^ (1 / α) := by
  rfl

/-- Critical phase cosine $\cos(\omega_* \tau_*) =
(\omega_*^\alpha \cos(\alpha \pi / 2) - a) / b$ at the first Hopf crossing. -/
noncomputable def singleDelayCritCos (α a b : ℝ) : ℝ :=
  (singleDelayCrossOmegaPow α a b * Real.cos (α * Real.pi / 2) - a) / b

/-- Definitional unfolding of `singleDelayCritCos`. -/
theorem singleDelayCritCos_def (α a b : ℝ) :
    singleDelayCritCos α a b =
      (singleDelayCrossOmegaPow α a b * Real.cos (α * Real.pi / 2) - a) / b := by
  rfl

/-- Critical delay $\tau_* = \arccos(\mathrm{singleDelayCritCos}(\alpha, a, b)) / \omega_*$
marking the first imaginary-axis root crossing in the delay-dependent regime $b < -|a|$. -/
noncomputable def singleDelayCritTau (α a b : ℝ) : ℝ :=
  Real.arccos (singleDelayCritCos α a b) / singleDelayCrossFreq α a b

/-- Definitional unfolding of `singleDelayCritTau`. -/
theorem singleDelayCritTau_def (α a b : ℝ) :
    singleDelayCritTau α a b =
      Real.arccos (singleDelayCritCos α a b) / singleDelayCrossFreq α a b := by
  rfl

/-- Sequence of Hopf crossing delays
$\tau_k = (\arccos(\mathrm{singleDelayCritCos}(\alpha, a, b)) + 2\pi k) / \omega_*$
for $k \in \mathbb{N}_0$ in the delay-dependent regime $b < -|a|$. -/
noncomputable def singleDelayHopfTauSeq (α a b : ℝ) (k : ℕ) : ℝ :=
  (Real.arccos (singleDelayCritCos α a b) + 2 * (k : ℝ) * Real.pi) /
    singleDelayCrossFreq α a b

/-- Definitional unfolding of `singleDelayHopfTauSeq` as a function of `k`. -/
theorem singleDelayHopfTauSeq_def (α a b : ℝ) :
    singleDelayHopfTauSeq α a b = fun k : ℕ ↦
      (Real.arccos (singleDelayCritCos α a b) + 2 * (k : ℝ) * Real.pi) /
        singleDelayCrossFreq α a b := by
  rfl

/-- Pointwise evaluation of `singleDelayHopfTauSeq`. -/
@[simp, grind =]
theorem singleDelayHopfTauSeq_apply (α a b : ℝ) (k : ℕ) :
    singleDelayHopfTauSeq α a b k =
      (Real.arccos (singleDelayCritCos α a b) + 2 * (k : ℝ) * Real.pi) /
        singleDelayCrossFreq α a b := by
  rfl

/-- At $k = 0$, the Hopf crossing delay sequence recovers `singleDelayCritTau α a b`. -/
theorem singleDelayHopfTauSeq_zero (α a b : ℝ) :
    singleDelayHopfTauSeq α a b 0 = singleDelayCritTau α a b := by
  simp [singleDelayHopfTauSeq_apply, singleDelayCritTau_def]

end Definitions

section BasicProperties

/-- Evaluation of `singleDelayCharPoly` at the origin $z = 0$ for $\alpha > 0$. -/
theorem singleDelayCharPoly_zero {α a b τ : ℝ} (hα : 0 < α) :
    singleDelayCharPoly α a b τ 0 = -((a + b : ℝ) : ℂ) := by
  have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  simp [singleDelayCharPoly_apply, Complex.zero_cpow hαc]
  ring

/-- Evaluation of `singleDelayCharPoly` at zero delay $\tau = 0$. -/
theorem singleDelayCharPoly_zero_delay (α a b : ℝ) (z : ℂ) :
    singleDelayCharPoly α a b 0 z = z ^ (α : ℂ) - ((a + b : ℝ) : ℂ) := by
  simp [singleDelayCharPoly_apply]
  ring

/-- Conjugate symmetry $P_{\alpha, a, b, \tau}(\bar{z}) = \overline{P_{\alpha, a, b, \tau}(z)}$
on the closed right half-plane $\mathrm{Re}(z) \ge 0$ for $\alpha > 0$. -/
theorem singleDelayCharPoly_conj {α a b τ : ℝ} (hα : 0 < α) {z : ℂ} (hz : 0 ≤ z.re) :
    singleDelayCharPoly α a b τ (star z) = star (singleDelayCharPoly α a b τ z) := by
  rw [singleDelayCharPoly_apply, singleDelayCharPoly_apply]
  have hpow : (star z) ^ (α : ℂ) = star (z ^ (α : ℂ)) := by
    rcases eq_or_ne z 0 with rfl | _
    · have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
      simp [Complex.zero_cpow hαc]
    · have harg : z.arg ≠ Real.pi := (Complex.arg_lt_pi_iff.mpr (Or.inl hz)).ne
      simpa using Complex.conj_cpow z (α : ℂ) harg
  rw [Complex.star_def, map_sub, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
    ← Complex.exp_conj, map_mul, map_neg, Complex.conj_ofReal, ← Complex.star_def, hpow]

/-- `singleDelayCharPoly α a b τ` is complex-analytic on the open right half-plane
$\{z \in \mathbb{C} \mid \mathrm{Re}(z) > 0\}$. -/
theorem analyticOnNhd_singleDelayCharPoly (α a b τ : ℝ) :
    AnalyticOnNhd ℂ (singleDelayCharPoly α a b τ) {z : ℂ | 0 < z.re} := by
  intro z hz
  have hslit : z ∈ Complex.slitPlane := Or.inl hz
  exact ((analyticAt_id.cpow analyticAt_const hslit).sub analyticAt_const).sub
    (analyticAt_const.mul (analyticAt_id.neg.mul analyticAt_const).cexp)

/-- `singleDelayCharPoly α a b τ` is complex-analytic on the open upper half-plane
$\{z \in \mathbb{C} \mid \mathrm{Im}(z) > 0\}$. -/
theorem analyticOnNhd_singleDelayCharPoly_im_pos (α a b τ : ℝ) :
    AnalyticOnNhd ℂ (singleDelayCharPoly α a b τ) {z : ℂ | 0 < z.im} := by
  intro z hz
  have hslit : z ∈ Complex.slitPlane := Or.inr hz.ne'
  exact ((analyticAt_id.cpow analyticAt_const hslit).sub analyticAt_const).sub
    (analyticAt_const.mul (analyticAt_id.neg.mul analyticAt_const).cexp)

/-- `singleDelayCharPoly α a b τ` is continuous on the closed right half-plane
$\{z \in \mathbb{C} \mid \mathrm{Re}(z) \ge 0\}$ for $\alpha > 0$. -/
theorem continuousOn_singleDelayCharPoly {α a b τ : ℝ} (hα : 0 < α) :
    ContinuousOn (singleDelayCharPoly α a b τ) {z : ℂ | 0 ≤ z.re} := by
  intro z hz
  have hpow : ContinuousAt (fun w : ℂ ↦ w ^ (α : ℂ)) z :=
    Complex.continuousAt_cpow_const_of_re_pos (Or.inl hz) (by simpa using hα)
  have hexp : ContinuousAt (fun w : ℂ ↦ (b : ℂ) * Complex.exp (-w * (τ : ℂ))) z := by
    fun_prop
  exact ((hpow.sub continuousAt_const).sub hexp).continuousWithinAt

/-- Complex derivative of `singleDelayCharPoly α a b τ` at any point $z$ in the slit plane
$\mathbb{C} \setminus (-\infty, 0]$. -/
theorem hasDerivAt_singleDelayCharPoly_of_slitPlane {α a b τ : ℝ} {z : ℂ}
    (hz : z ∈ Complex.slitPlane) :
    HasDerivAt (singleDelayCharPoly α a b τ)
      ((α : ℂ) * z ^ ((α - 1 : ℝ) : ℂ) +
        (b * τ : ℂ) * Complex.exp (-z * (τ : ℂ))) z := by
  have hpow : HasDerivAt (fun w : ℂ ↦ w ^ (α : ℂ))
      ((α : ℂ) * z ^ ((α - 1 : ℝ) : ℂ)) z := by
    simpa [Complex.ofReal_sub] using
      (Complex.hasStrictDerivAt_cpow_const (c := (α : ℂ)) hz).hasDerivAt
  have hexp : HasDerivAt (fun w : ℂ ↦ (b : ℂ) * Complex.exp (-w * (τ : ℂ)))
      (-(b * τ : ℂ) * Complex.exp (-z * (τ : ℂ))) z := by
    have h1 : HasDerivAt (fun w : ℂ ↦ -w * (τ : ℂ)) (-(τ : ℂ)) z := by
      simpa using ((hasDerivAt_id z).neg).mul_const (τ : ℂ)
    convert (h1.cexp).const_mul (b : ℂ) using 1
    ring
  convert (hpow.fun_sub (hasDerivAt_const z (a : ℂ))).fun_sub hexp using 1
  · ext w
    simp [singleDelayCharPoly_apply, neg_mul]
  · ring

/-- Complex derivative of `singleDelayCharPoly α a b τ` at any point $z$ with
$\mathrm{Re}(z) > 0$ and $\alpha > 0$. -/
theorem hasDerivAt_singleDelayCharPoly {α a b τ : ℝ} (hα : 0 < α) {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt (singleDelayCharPoly α a b τ)
      ((α : ℂ) * z ^ ((α - 1 : ℝ) : ℂ) +
        (b * τ : ℂ) * Complex.exp (-z * (τ : ℂ))) z := by
  have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  have hd := hasDerivAt_singleDelayCharPoly_of_slitPlane (a := a) (b := b) (τ := τ)
    (α := α) (Or.inl hz)
  rwa [show (α : ℂ) * z ^ ((α - 1 : ℝ) : ℂ) =
      ((α : ℂ) * z ^ ((α - 1 : ℝ) : ℂ) * (α : ℂ)) / (α : ℂ) from
    (mul_div_cancel_right₀ _ hαc).symm, mul_div_cancel_right₀ _ hαc]

end BasicProperties

/-! ### 2. Critical Crossing Parameters -/

section CriticalParameters

private lemma sq_sub_sq_pos_of_lt_neg_abs {a b : ℝ} (hb : b < -|a|) :
    0 < b ^ 2 - a ^ 2 := by
  have h1 : 0 < -b - a := by linarith [le_abs_self a]
  have h2 : 0 < -b + a := by linarith [neg_abs_le a]
  nlinarith

private lemma radicand_pos_of_lt_neg_abs {α a b : ℝ} (hb : b < -|a|) :
    0 < b ^ 2 - a ^ 2 * Real.sin (α * Real.pi / 2) ^ 2 := by
  have hdiff : 0 < b ^ 2 - a ^ 2 := sq_sub_sq_pos_of_lt_neg_abs hb
  have hsin : Real.sin (α * Real.pi / 2) ^ 2 ≤ 1 := Real.sin_sq_le_one _
  have ha2 : 0 ≤ a ^ 2 := sq_nonneg a
  nlinarith

private lemma abs_lt_sqrt_of_sq_lt {x R : ℝ} (hR : 0 ≤ R) (h : x ^ 2 < R) :
    |x| < Real.sqrt R := by
  have h' : x ^ 2 < (Real.sqrt R) ^ 2 := by rwa [Real.sq_sqrt hR]
  exact abs_lt.mpr (abs_lt_of_sq_lt_sq' h' (Real.sqrt_nonneg R))

/-- Strict positivity of the critical crossing power $\omega_*^\alpha$ whenever $b < -|a|$. -/
theorem singleDelayCrossOmegaPow_pos {α a b : ℝ} (hb : b < -|a|) :
    0 < singleDelayCrossOmegaPow α a b := by
  rw [singleDelayCrossOmegaPow_def]
  set θ : ℝ := α * Real.pi / 2
  set R : ℝ := b ^ 2 - a ^ 2 * Real.sin θ ^ 2
  have hdiff : 0 < b ^ 2 - a ^ 2 := sq_sub_sq_pos_of_lt_neg_abs hb
  have hR_gt : (a * Real.cos θ) ^ 2 < R := by
    have hcos2 : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 :=
      eq_sub_of_add_eq' (Real.sin_sq_add_cos_sq θ)
    calc (a * Real.cos θ) ^ 2
        = a ^ 2 * (1 - Real.sin θ ^ 2) := by rw [mul_pow, hcos2]
      _ = b ^ 2 - a ^ 2 * Real.sin θ ^ 2 - (b ^ 2 - a ^ 2) := by ring
      _ < R := by linarith
  have habs_lt : |a * Real.cos θ| < Real.sqrt R :=
    abs_lt_sqrt_of_sq_lt (radicand_pos_of_lt_neg_abs hb).le hR_gt
  linarith [neg_le_abs (a * Real.cos θ)]

/-- Strict positivity of the critical crossing frequency $\omega_*$ for $\alpha > 0$ and
$b < -|a|$. -/
theorem singleDelayCrossFreq_pos {α a b : ℝ} (hα : 0 < α) (hb : b < -|a|) :
    0 < singleDelayCrossFreq α a b := by
  have hW : 0 < singleDelayCrossOmegaPow α a b := singleDelayCrossOmegaPow_pos hb
  refine lt_of_le_of_ne (Real.rpow_nonneg hW.le _) (fun h0 ↦ ?_)
  have hpow : (singleDelayCrossFreq α a b) ^ α = singleDelayCrossOmegaPow α a b := by
    rw [singleDelayCrossFreq_def, one_div, Real.rpow_inv_rpow hW.le hα.ne']
  rw [← h0, Real.zero_rpow hα.ne'] at hpow
  linarith

private lemma critCos_sq_identity (α a b : ℝ) (hb : b < -|a|) :
    (singleDelayCrossOmegaPow α a b * Real.cos (α * Real.pi / 2) - a) ^ 2 =
      b ^ 2 - (singleDelayCrossOmegaPow α a b * Real.sin (α * Real.pi / 2)) ^ 2 := by
  set θ : ℝ := α * Real.pi / 2
  set W : ℝ := singleDelayCrossOmegaPow α a b
  have hW_def : W = a * Real.cos θ + Real.sqrt (b ^ 2 - a ^ 2 * Real.sin θ ^ 2) :=
    singleDelayCrossOmegaPow_def α a b
  have hR : 0 ≤ b ^ 2 - a ^ 2 * Real.sin θ ^ 2 := (radicand_pos_of_lt_neg_abs hb).le
  have hW_sub : W - a * Real.cos θ = Real.sqrt (b ^ 2 - a ^ 2 * Real.sin θ ^ 2) := by
    rw [hW_def]; ring
  have hsq : (W - a * Real.cos θ) ^ 2 = b ^ 2 - a ^ 2 * Real.sin θ ^ 2 := by
    rw [hW_sub, Real.sq_sqrt hR]
  have hcos2 : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 :=
    eq_sub_of_add_eq' (Real.sin_sq_add_cos_sq θ)
  calc (W * Real.cos θ - a) ^ 2
      = W ^ 2 * Real.cos θ ^ 2 - 2 * a * W * Real.cos θ + a ^ 2 := by ring
    _ = W ^ 2 * (1 - Real.sin θ ^ 2) - 2 * a * W * Real.cos θ + a ^ 2 := by rw [hcos2]
    _ = (b ^ 2 - (W * Real.sin θ) ^ 2) +
          ((W ^ 2 - 2 * a * W * Real.cos θ + a ^ 2 * (1 - Real.sin θ ^ 2)) -
            (b ^ 2 - a ^ 2 * Real.sin θ ^ 2)) := by ring
    _ = b ^ 2 - (W * Real.sin θ) ^ 2 := by rw [← hcos2]; linear_combination hsq

private lemma sin_half_pi_mul_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    0 < Real.sin (α * Real.pi / 2) := by
  apply Real.sin_pos_of_pos_of_lt_pi
  · positivity
  · nlinarith [Real.pi_pos]

/-- For $0 < \alpha \le 1$ and $b < -|a|$, the critical cosine lies strictly inside $(-1, 1)$. -/
theorem singleDelayCritCos_mem_Ioo {α a b : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hb : b < -|a|) :
    singleDelayCritCos α a b ∈ Ioo (-1) 1 := by
  have hb_neg : b < 0 := lt_of_lt_of_le hb (neg_nonpos.mpr (abs_nonneg a))
  have hW_pos : 0 < singleDelayCrossOmegaPow α a b := singleDelayCrossOmegaPow_pos hb
  have hsin_pos : 0 < Real.sin (α * Real.pi / 2) := sin_half_pi_mul_pos hα0 hα1
  have hWs_pos : 0 < (singleDelayCrossOmegaPow α a b * Real.sin (α * Real.pi / 2)) ^ 2 := by
    positivity
  have hsq_lt : (singleDelayCrossOmegaPow α a b * Real.cos (α * Real.pi / 2) - a) ^ 2 <
      (-b) ^ 2 := by
    rw [critCos_sq_identity α a b hb]; nlinarith
  obtain ⟨hlow, hhigh⟩ := abs_lt_of_sq_lt_sq' hsq_lt (neg_pos.mpr hb_neg).le
  rw [singleDelayCritCos_def, mem_Ioo]
  exact ⟨(lt_div_iff_of_neg hb_neg).mpr (by linarith),
    (div_lt_iff_of_neg hb_neg).mpr (by linarith)⟩

/-- Strict positivity of the critical delay $\tau_*$ for $0 < \alpha \le 1$ and $b < -|a|$. -/
theorem singleDelayCritTau_pos {α a b : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hb : b < -|a|) :
    0 < singleDelayCritTau α a b := by
  rw [singleDelayCritTau_def]
  exact div_pos (Real.arccos_pos.mpr (singleDelayCritCos_mem_Ioo hα0 hα1 hb).2)
    (singleDelayCrossFreq_pos hα0 hb)

/-- Strict upper bound $\tau_* < \pi / \omega_*$ on the critical delay for $0 < \alpha \le 1$
and $b < -|a|$. -/
theorem singleDelayCritTau_lt_pi_div {α a b : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hb : b < -|a|) :
    singleDelayCritTau α a b < Real.pi / singleDelayCrossFreq α a b := by
  rw [singleDelayCritTau_def]
  exact div_lt_div_of_pos_right
    (Real.arccos_lt_pi.mpr (singleDelayCritCos_mem_Ioo hα0 hα1 hb).1)
    (singleDelayCrossFreq_pos hα0 hb)

end CriticalParameters

/-! ### 3. Imaginary-Axis Crossings and Hopf Transversality -/

section ImaginaryAxisAndHopf

private lemma cpow_ofReal_mul_I {α v : ℝ} (hα : 0 < α) :
    ((v : ℂ) * Complex.I) ^ (α : ℂ) =
      ((|v| ^ α * Real.cos (α * Real.pi / 2) : ℝ) : ℂ) +
        (((if 0 ≤ v then (1 : ℝ) else -1) * |v| ^ α *
          Real.sin (α * Real.pi / 2) : ℝ) : ℂ) * Complex.I := by
  rcases lt_trichotomy v 0 with hv | rfl | hv
  · have hnorm : ‖(v : ℂ) * Complex.I‖ = -v := by simp [abs_of_neg hv]
    have harg : ((v : ℂ) * Complex.I).arg = -(Real.pi / 2) :=
      Complex.arg_eq_neg_pi_div_two_iff.mpr ⟨by simp, by simpa using hv⟩
    rw [Complex.cpow_ofReal, hnorm, harg, abs_of_neg hv,
      ite_eq_right_iff.mpr fun hp ↦ absurd hp hv.not_ge,
      show -(Real.pi / 2) * α = -(α * Real.pi / 2) by ring, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  · have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
    simp [Complex.zero_cpow hαc, Real.zero_rpow hα.ne']
  · have hnorm : ‖(v : ℂ) * Complex.I‖ = v := by simp [abs_of_pos hv]
    have harg : ((v : ℂ) * Complex.I).arg = Real.pi / 2 :=
      Complex.arg_eq_pi_div_two_iff.mpr ⟨by simp, by simpa using hv⟩
    rw [Complex.cpow_ofReal, hnorm, harg, abs_of_pos hv,
      ite_eq_left_iff.mpr fun hnp ↦ absurd hv.le hnp,
      show Real.pi / 2 * α = α * Real.pi / 2 by ring]
    push_cast; ring

private lemma exp_neg_mul_I_mul {v τ : ℝ} :
    Complex.exp (-((v : ℂ) * Complex.I) * (τ : ℂ)) =
      (Real.cos (v * τ) : ℂ) - (Real.sin (v * τ) : ℂ) * Complex.I := by
  have h1 : -((v : ℂ) * Complex.I) * (τ : ℂ) = ((-(v * τ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h1, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
    Real.sin_neg]
  push_cast; ring

private lemma singleDelayCharPoly_purelyImag_eq {α a b τ v : ℝ} (hα : 0 < α) :
    singleDelayCharPoly α a b τ ((v : ℂ) * Complex.I) =
      ((|v| ^ α * Real.cos (α * Real.pi / 2) - a - b * Real.cos (v * τ) : ℝ) : ℂ) +
        (((if 0 ≤ v then (1 : ℝ) else -1) * |v| ^ α * Real.sin (α * Real.pi / 2) +
          b * Real.sin (v * τ) : ℝ) : ℂ) * Complex.I := by
  rw [singleDelayCharPoly_apply, cpow_ofReal_mul_I hα, exp_neg_mul_I_mul]
  push_cast; ring

private lemma sin_arccos_critCos {α a b : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hb : b < -|a|) :
    Real.sin (Real.arccos (singleDelayCritCos α a b)) =
      -(singleDelayCrossOmegaPow α a b * Real.sin (α * Real.pi / 2)) / b := by
  have hb_neg : b < 0 := lt_of_lt_of_le hb (neg_nonpos.mpr (abs_nonneg a))
  have hW_pos : 0 < singleDelayCrossOmegaPow α a b := singleDelayCrossOmegaPow_pos hb
  have hsin_pos : 0 < Real.sin (α * Real.pi / 2) := sin_half_pi_mul_pos hα0 hα1
  rw [Real.sin_arccos, singleDelayCritCos_def]
  have h1 :
      1 - ((singleDelayCrossOmegaPow α a b * Real.cos (α * Real.pi / 2) - a) / b) ^ 2 =
        (-(singleDelayCrossOmegaPow α a b * Real.sin (α * Real.pi / 2)) / b) ^ 2 := by
    have hb0 : b ≠ 0 := hb_neg.ne
    have hsq := critCos_sq_identity α a b hb
    field_simp; linarith
  have hnn : 0 ≤ -(singleDelayCrossOmegaPow α a b * Real.sin (α * Real.pi / 2)) / b :=
    div_nonneg_of_nonpos (by nlinarith) hb_neg.le
  rw [h1, Real.sqrt_sq hnn]

/-- For $0 < \alpha \le 1$ and $b < -|a|$, $z_* = i \omega_*$ is a root of
`singleDelayCharPoly α a b (singleDelayHopfTauSeq α a b k)` for every $k \in \mathbb{N}_0$. -/
theorem singleDelayCharPoly_purelyImag_hopfTauSeq {α a b : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hb : b < -|a|) (k : ℕ) :
    singleDelayCharPoly α a b (singleDelayHopfTauSeq α a b k)
      ((singleDelayCrossFreq α a b : ℂ) * Complex.I) = 0 := by
  set v := singleDelayCrossFreq α a b
  set W := singleDelayCrossOmegaPow α a b
  have hv_def : v = singleDelayCrossFreq α a b := rfl
  have hC_def : singleDelayCritCos α a b = (W * Real.cos (α * Real.pi / 2) - a) / b :=
    singleDelayCritCos_def α a b
  have hv_pos : 0 < v := singleDelayCrossFreq_pos hα0 hb
  have hW_pos : 0 < W := singleDelayCrossOmegaPow_pos hb
  have hb_neg : b < 0 := lt_of_lt_of_le hb (neg_nonpos.mpr (abs_nonneg a))
  have hv_pow : |v| ^ α = W := by
    rw [abs_of_pos hv_pos, hv_def, singleDelayCrossFreq_def, one_div,
      Real.rpow_inv_rpow hW_pos.le hα0.ne']
  have hvt : v * singleDelayHopfTauSeq α a b k =
      Real.arccos (singleDelayCritCos α a b) + (k : ℕ) * (2 * Real.pi) := by
    rw [singleDelayHopfTauSeq_apply, ← hv_def]; field_simp [hv_pos.ne']
  have hcos_mem := singleDelayCritCos_mem_Ioo hα0 hα1 hb
  have hcos : Real.cos (v * singleDelayHopfTauSeq α a b k) = singleDelayCritCos α a b := by
    rw [hvt, Real.cos_add_nat_mul_two_pi, Real.cos_arccos hcos_mem.1.le hcos_mem.2.le]
  have hsin : Real.sin (v * singleDelayHopfTauSeq α a b k) =
      -(W * Real.sin (α * Real.pi / 2)) / b := by
    rw [hvt, Real.sin_add_nat_mul_two_pi, sin_arccos_critCos hα0 hα1 hb]
  rw [singleDelayCharPoly_purelyImag_eq hα0, hv_pow,
    ite_eq_left_iff.mpr fun hnp ↦ absurd hv_pos.le hnp, one_mul, hcos, hsin, hC_def]
  have hb0 : b ≠ 0 := hb_neg.ne
  have hre_zero : W * Real.cos (α * Real.pi / 2) - a -
      b * ((W * Real.cos (α * Real.pi / 2) - a) / b) = 0 := by field_simp; ring
  have him_zero : W * Real.sin (α * Real.pi / 2) +
      b * (-(W * Real.sin (α * Real.pi / 2)) / b) = 0 := by field_simp; ring
  rw [hre_zero, him_zero]; simp

/-- At the critical delay $\tau_*$, $z_* = i \omega_*$ is a root of `singleDelayCharPoly`. -/
theorem singleDelayCharPoly_purelyImag_critTau_eq_zero {α a b : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hb : b < -|a|) :
    singleDelayCharPoly α a b (singleDelayCritTau α a b)
      ((singleDelayCrossFreq α a b : ℂ) * Complex.I) = 0 := by
  rw [← singleDelayHopfTauSeq_zero]
  exact singleDelayCharPoly_purelyImag_hopfTauSeq hα0 hα1 hb 0

/-- At the critical delay $\tau_*$, the conjugate point $-i \omega_*$ is also a root of
`singleDelayCharPoly`. -/
theorem singleDelayCharPoly_neg_purelyImag_critTau_eq_zero {α a b : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hb : b < -|a|) :
    singleDelayCharPoly α a b (singleDelayCritTau α a b)
      (-((singleDelayCrossFreq α a b : ℂ) * Complex.I)) = 0 := by
  have hconj : -((singleDelayCrossFreq α a b : ℂ) * Complex.I) =
      star ((singleDelayCrossFreq α a b : ℂ) * Complex.I) := by simp
  rw [hconj, singleDelayCharPoly_conj hα0 (by simp),
    singleDelayCharPoly_purelyImag_critTau_eq_zero hα0 hα1 hb, star_zero]

/-- Complete characterization of imaginary-axis roots of `singleDelayCharPoly` for
$0 < \alpha \le 1$, $b < -|a|$, and $\tau \ge 0$: $P_{\alpha, a, b, \tau}(i v) = 0$ if and only
if $v = \pm \omega_*$ and $\tau = \tau_k$ for some $k \in \mathbb{N}_0$. -/
theorem singleDelayCharPoly_purelyImag_eq_zero_iff {α a b τ v : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hb : b < -|a|) (hτ : 0 ≤ τ) :
    singleDelayCharPoly α a b τ ((v : ℂ) * Complex.I) = 0 ↔
      (v = singleDelayCrossFreq α a b ∨ v = -singleDelayCrossFreq α a b) ∧
        ∃ k : ℕ, τ = singleDelayHopfTauSeq α a b k := by
  set v₀ := singleDelayCrossFreq α a b
  set W := singleDelayCrossOmegaPow α a b
  have hv₀_def : v₀ = singleDelayCrossFreq α a b := rfl
  have hW_def : W = a * Real.cos (α * Real.pi / 2) +
      Real.sqrt (b ^ 2 - a ^ 2 * Real.sin (α * Real.pi / 2) ^ 2) :=
    singleDelayCrossOmegaPow_def α a b
  have hv₀_pos : 0 < v₀ := singleDelayCrossFreq_pos hα0 hb
  have hW_pos : 0 < W := singleDelayCrossOmegaPow_pos hb
  have hb_neg : b < 0 := lt_of_lt_of_le hb (neg_nonpos.mpr (abs_nonneg a))
  have hsin_pos : 0 < Real.sin (α * Real.pi / 2) := sin_half_pi_mul_pos hα0 hα1
  constructor
  · intro hz
    have hv_ne : v ≠ 0 := by
      rintro rfl
      simp only [Complex.ofReal_zero, zero_mul] at hz
      rw [singleDelayCharPoly_zero hα0] at hz
      have hab_neg : a + b < 0 := by linarith [le_abs_self a]
      exact (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hab_neg.ne)) hz
    rw [singleDelayCharPoly_purelyImag_eq hα0, Complex.ext_iff] at hz
    obtain ⟨hre, him⟩ := hz
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.zero_re,
      Complex.add_im, Complex.mul_im, zero_add, Complex.zero_im] at hre him
    set w : ℝ := |v| ^ α
    set sgn : ℝ := if 0 ≤ v then 1 else -1
    have hw_pos : 0 < w := Real.rpow_pos_of_pos (abs_pos.mpr hv_ne) α
    have hsign_sq : sgn ^ 2 = 1 := by
      dsimp only [sgn]; split_ifs <;> norm_num
    set θ : ℝ := α * Real.pi / 2
    have htrig : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
    have hcos_eq : b * Real.cos (v * τ) = w * Real.cos θ - a := by linarith
    have hsin_eq : b * Real.sin (v * τ) = -(sgn * w * Real.sin θ) := by linarith
    have hsq_eq : (w - a * Real.cos θ) ^ 2 = b ^ 2 - a ^ 2 * Real.sin θ ^ 2 := by
      have hsc : (b * Real.cos (v * τ)) ^ 2 + (b * Real.sin (v * τ)) ^ 2 = b ^ 2 := by
        calc (b * Real.cos (v * τ)) ^ 2 + (b * Real.sin (v * τ)) ^ 2
            = b ^ 2 * (Real.cos (v * τ) ^ 2 + Real.sin (v * τ) ^ 2) := by ring
          _ = b ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
      rw [hcos_eq, hsin_eq, neg_sq] at hsc
      have hcos2 : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := eq_sub_of_add_eq' htrig
      calc (w - a * Real.cos θ) ^ 2
          = w ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) - 2 * a * w * Real.cos θ +
              a ^ 2 * (1 - Real.sin θ ^ 2) := by rw [htrig, mul_one, ← hcos2]; ring
        _ = ((w * Real.cos θ - a) ^ 2 + (sgn * w * Real.sin θ) ^ 2 - b ^ 2) +
              (b ^ 2 - a ^ 2 * Real.sin θ ^ 2) -
              (sgn ^ 2 - 1) * w ^ 2 * Real.sin θ ^ 2 := by ring
        _ = b ^ 2 - a ^ 2 * Real.sin θ ^ 2 := by rw [hsc, hsign_sq]; ring
    have hw_eq : w = W := by
      have hR : 0 ≤ b ^ 2 - a ^ 2 * Real.sin θ ^ 2 := (radicand_pos_of_lt_neg_abs hb).le
      have habs_w : |w - a * Real.cos θ| = Real.sqrt (b ^ 2 - a ^ 2 * Real.sin θ ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs, hsq_eq]
      rcases abs_cases (w - a * Real.cos θ) with ⟨hpos_sub, _⟩ | ⟨hneg_sub, _⟩
      · rw [hW_def]; linarith
      · have hdiff : 0 < b ^ 2 - a ^ 2 := sq_sub_sq_pos_of_lt_neg_abs hb
        have hcos2 : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := eq_sub_of_add_eq' htrig
        have hR_gt : (a * Real.cos θ) ^ 2 < b ^ 2 - a ^ 2 * Real.sin θ ^ 2 := by
          calc (a * Real.cos θ) ^ 2
              = a ^ 2 * (1 - Real.sin θ ^ 2) := by rw [mul_pow, hcos2]
            _ = b ^ 2 - a ^ 2 * Real.sin θ ^ 2 - (b ^ 2 - a ^ 2) := by ring
            _ < b ^ 2 - a ^ 2 * Real.sin θ ^ 2 := by linarith
        have habs_lt := abs_lt_sqrt_of_sq_lt hR hR_gt
        linarith [le_abs_self (a * Real.cos θ)]
    have habs_v : |v| = v₀ := by
      have h1 : |v| = (|v| ^ α) ^ (1 / α) := by
        rw [one_div, Real.rpow_rpow_inv (abs_nonneg v) hα0.ne']
      dsimp only [w] at hw_eq
      rw [h1, hw_eq, hv₀_def, singleDelayCrossFreq_def]
    have hv_cases : v = v₀ ∨ v = -v₀ := eq_or_eq_neg_of_abs_eq habs_v
    refine ⟨hv_cases, ?_⟩
    have hW_eq : singleDelayCrossOmegaPow α a b = W := rfl
    have hcos_vτ : Real.cos (v₀ * τ) = singleDelayCritCos α a b := by
      have hcos_abs : Real.cos (v * τ) = Real.cos (v₀ * τ) := by
        rcases hv_cases with rfl | rfl <;> simp [neg_mul, Real.cos_neg]
      dsimp only [θ] at hcos_eq
      rw [← hcos_abs, singleDelayCritCos_def, hW_eq, ← hw_eq]
      field_simp [hb_neg.ne]; linarith
    have hsin_vτ : Real.sin (v₀ * τ) = -(W * Real.sin θ) / b := by
      dsimp only [sgn, θ] at hsin_eq
      rcases hv_cases with rfl | rfl
      · rw [ite_eq_left_iff.mpr fun hnp ↦ absurd hv₀_pos.le hnp, one_mul, hw_eq] at hsin_eq
        field_simp [hb_neg.ne]; linarith
      · have hnot : ¬ (0 : ℝ) ≤ -v₀ := not_le.mpr (neg_neg_of_pos hv₀_pos)
        rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hnot, hw_eq] at hsin_eq
        rw [neg_mul, Real.sin_neg] at hsin_eq
        field_simp [hb_neg.ne]; linarith
    set φ : ℝ := Real.arccos (singleDelayCritCos α a b)
    have hcos_mem := singleDelayCritCos_mem_Ioo hα0 hα1 hb
    have hφ_pos : 0 < φ := Real.arccos_pos.mpr hcos_mem.2
    have hφ_lt_pi : φ < Real.pi := Real.arccos_lt_pi.mpr hcos_mem.1
    have hcos_φ : Real.cos φ = Real.cos (v₀ * τ) := by
      rw [hcos_vτ, Real.cos_arccos hcos_mem.1.le hcos_mem.2.le]
    have hsin_φ : Real.sin φ = Real.sin (v₀ * τ) := by
      rw [hsin_vτ, sin_arccos_critCos hα0 hα1 hb]
    obtain ⟨m, hm⟩ := Real.cos_eq_cos_iff.mp hcos_φ.symm
    rcases hm with hm_add | hm_sub
    · have hm_np : 0 ≤ -m := by
        by_contra! hm_gt
        have hm_pos : 0 < m := by linarith
        have h1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
        have h2pi : 2 * Real.pi ≤ 2 * (m : ℝ) * Real.pi := by nlinarith [Real.pi_pos]
        have hvt_nn : 0 ≤ v₀ * τ := mul_nonneg hv₀_pos.le hτ
        linarith [Real.pi_pos]
      lift -m to ℕ using hm_np with k hk
      refine ⟨k, ?_⟩
      have hm_eq : (m : ℝ) = -(k : ℝ) := by exact_mod_cast (neg_eq_iff_eq_neg.mp hk.symm)
      rw [hm_eq] at hm_add
      rw [singleDelayHopfTauSeq_apply, ← hv₀_def]
      field_simp [hv₀_pos.ne']; linarith
    · exfalso
      have hsin_neg_eq : Real.sin (v₀ * τ) = -Real.sin φ := by
        rw [hm_sub, show 2 * (m : ℝ) * Real.pi - v₀ * τ =
          -(v₀ * τ) + m * (2 * Real.pi) by ring, Real.sin_add_int_mul_two_pi, Real.sin_neg,
          neg_neg]
      have hsin_φ_pos : 0 < Real.sin φ := by
        rw [hsin_φ, hsin_vτ]; exact div_pos_of_neg_of_neg (by nlinarith) hb_neg
      linarith
  · rintro ⟨hv_cases, k, rfl⟩
    rcases hv_cases with rfl | rfl
    · exact singleDelayCharPoly_purelyImag_hopfTauSeq hα0 hα1 hb k
    · have hconj : -((v₀ : ℂ) * Complex.I) = star ((v₀ : ℂ) * Complex.I) := by simp
      have hneg_eq : ((-v₀ : ℝ) : ℂ) * Complex.I = -((v₀ : ℂ) * Complex.I) := by
        push_cast; ring
      rw [hneg_eq, hconj, singleDelayCharPoly_conj hα0 (by simp),
        singleDelayCharPoly_purelyImag_hopfTauSeq hα0 hα1 hb k, star_zero]

/-- For $b < -|a|$ and $0 \le \tau < \tau_*$, `singleDelayCharPoly` has no roots on the
imaginary axis $\{i v \mid v \in \mathbb{R}\}$. -/
theorem singleDelayCharPoly_purelyImag_ne_zero_of_lt {α a b τ : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hb : b < -|a|) (hτ0 : 0 ≤ τ)
    (hτ1 : τ < singleDelayCritTau α a b) (v : ℝ) :
    singleDelayCharPoly α a b τ ((v : ℂ) * Complex.I) ≠ 0 := by
  intro hz
  obtain ⟨_, k, rfl⟩ := (singleDelayCharPoly_purelyImag_eq_zero_iff hα0 hα1 hb hτ0).mp hz
  have hv₀_pos : 0 < singleDelayCrossFreq α a b := singleDelayCrossFreq_pos hα0 hb
  rw [singleDelayHopfTauSeq_apply, singleDelayCritTau_def,
    div_lt_div_iff_of_pos_right hv₀_pos] at hτ1
  have hk_nn : (0 : ℝ) ≤ 2 * (k : ℝ) * Real.pi := by positivity
  linarith

/-- **Hopf transversality** at every critical crossing $(i \omega_*, \tau_k)$
($k \in \mathbb{N}_0$): the complex derivative $P_z(i \omega_*, \tau_k)$ is nonzero and
$\mathrm{Re}(-P_\tau(i \omega_*, \tau_k) / P_z(i \omega_*, \tau_k)) > 0$. -/
theorem hopf_transversality_singleDelay_hopfTauSeq {α a b : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hb : b < -|a|) (k : ℕ) :
    let z₀ : ℂ := (singleDelayCrossFreq α a b : ℂ) * Complex.I
    let τ₀ : ℝ := singleDelayHopfTauSeq α a b k
    let dz : ℂ := (α : ℂ) * z₀ ^ ((α - 1 : ℝ) : ℂ) +
      (b * τ₀ : ℂ) * Complex.exp (-z₀ * (τ₀ : ℂ))
    let dτ : ℂ := (b : ℂ) * z₀ * Complex.exp (-z₀ * (τ₀ : ℂ))
    dz ≠ 0 ∧ 0 < (-dτ / dz).re := by
  intro z₀ τ₀ dz dτ
  set v₀ : ℝ := singleDelayCrossFreq α a b
  set W : ℝ := singleDelayCrossOmegaPow α a b
  have hv₀_def : v₀ = singleDelayCrossFreq α a b := rfl
  have hW_def : W = a * Real.cos (α * Real.pi / 2) +
      Real.sqrt (b ^ 2 - a ^ 2 * Real.sin (α * Real.pi / 2) ^ 2) :=
    singleDelayCrossOmegaPow_def α a b
  have hv₀_pos : 0 < v₀ := singleDelayCrossFreq_pos hα0 hb
  have hW_pos : 0 < W := singleDelayCrossOmegaPow_pos hb
  have hz₀_ne : z₀ ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hv₀_pos.ne') Complex.I_ne_zero
  have hchar : singleDelayCharPoly α a b τ₀ z₀ = 0 :=
    singleDelayCharPoly_purelyImag_hopfTauSeq hα0 hα1 hb k
  have hexp : (b : ℂ) * Complex.exp (-z₀ * (τ₀ : ℂ)) = z₀ ^ (α : ℂ) - (a : ℂ) := by
    rw [singleDelayCharPoly_apply] at hchar; linear_combination -hchar
  have hpow_sub : z₀ ^ ((α - 1 : ℝ) : ℂ) = z₀ ^ (α : ℂ) / z₀ := by
    rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.cpow_sub _ _ hz₀_ne, Complex.cpow_one]
  set w : ℂ := z₀ ^ (α : ℂ)
  have hdz_eq : dz = (α : ℂ) * (w / z₀) + (τ₀ : ℂ) * (w - (a : ℂ)) := by
    change (α : ℂ) * z₀ ^ ((α - 1 : ℝ) : ℂ) +
      (b * τ₀ : ℂ) * Complex.exp (-z₀ * (τ₀ : ℂ)) = _
    rw [hpow_sub, show (b * τ₀ : ℂ) * Complex.exp (-z₀ * (τ₀ : ℂ)) =
      (τ₀ : ℂ) * ((b : ℂ) * Complex.exp (-z₀ * (τ₀ : ℂ))) by ring, hexp]
  have hdτ_eq : dτ = z₀ * (w - (a : ℂ)) := by
    change (b : ℂ) * z₀ * Complex.exp (-z₀ * (τ₀ : ℂ)) = _
    rw [show (b : ℂ) * z₀ * Complex.exp (-z₀ * (τ₀ : ℂ)) =
      z₀ * ((b : ℂ) * Complex.exp (-z₀ * (τ₀ : ℂ))) by ring, hexp]
  have hstar_z₀ : star z₀ = -z₀ := by
    change star ((v₀ : ℂ) * Complex.I) = -((v₀ : ℂ) * Complex.I); simp
  have hstar_neg_dτ : star (-dτ) = (-z₀) * ((a : ℂ) - star w) := by
    rw [hdτ_eq]
    simp only [star_neg, star_mul', hstar_z₀, star_sub, Complex.star_def, Complex.conj_ofReal]
    ring
  have hprod : dz * star (-dτ) =
      (α : ℂ) * (w * star w - (a : ℂ) * w) +
        (τ₀ : ℂ) * z₀ * ((w - (a : ℂ)) * star (w - (a : ℂ))) := by
    rw [hdz_eq, hstar_neg_dτ, star_sub, Complex.star_def, Complex.conj_ofReal,
      ← Complex.star_def]
    field_simp [hz₀_ne]; ring
  have hw_val : w = ((W * Real.cos (α * Real.pi / 2) : ℝ) : ℂ) +
      ((W * Real.sin (α * Real.pi / 2) : ℝ) : ℂ) * Complex.I := by
    change z₀ ^ (α : ℂ) = _
    rw [show z₀ = (v₀ : ℂ) * Complex.I from rfl, cpow_ofReal_mul_I hα0,
      abs_of_pos hv₀_pos, ite_eq_left_iff.mpr fun hnp ↦ absurd hv₀_pos.le hnp, one_mul,
      show v₀ ^ α = W from by
        rw [hv₀_def, singleDelayCrossFreq_def, one_div, Real.rpow_inv_rpow hW_pos.le hα0.ne']]
  have hw_re : w.re = W * Real.cos (α * Real.pi / 2) := by
    rw [hw_val]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
  have hw_im : w.im = W * Real.sin (α * Real.pi / 2) := by
    rw [hw_val]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
      mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
  have hw_normSq : w * star w = ((W ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj]
    congr 1
    rw [Complex.normSq_apply, hw_re, hw_im]
    calc W * Real.cos (α * Real.pi / 2) * (W * Real.cos (α * Real.pi / 2)) +
          W * Real.sin (α * Real.pi / 2) * (W * Real.sin (α * Real.pi / 2))
        = W ^ 2 * (Real.sin (α * Real.pi / 2) ^ 2 + Real.cos (α * Real.pi / 2) ^ 2) := by ring
      _ = W ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]
  have hsecond_re : ((τ₀ : ℂ) * z₀ * ((w - (a : ℂ)) * star (w - (a : ℂ)))).re = 0 := by
    rw [Complex.star_def, Complex.mul_conj, show z₀ = (v₀ : ℂ) * Complex.I from rfl]
    have hmul :
        (τ₀ : ℂ) * ((v₀ : ℂ) * Complex.I) * ((Complex.normSq (w - (a : ℂ)) : ℝ) : ℂ) =
          ((τ₀ * v₀ * Complex.normSq (w - (a : ℂ)) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hmul]; simp
  have hprod_re : (dz * star (-dτ)).re =
      α * W * Real.sqrt (b ^ 2 - a ^ 2 * Real.sin (α * Real.pi / 2) ^ 2) := by
    rw [hprod, Complex.add_re, hsecond_re, add_zero, hw_normSq]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.sub_re, hw_re]
    have hW_sub : W - a * Real.cos (α * Real.pi / 2) =
        Real.sqrt (b ^ 2 - a ^ 2 * Real.sin (α * Real.pi / 2) ^ 2) := by rw [hW_def]; ring
    calc α * (W ^ 2 - a * (W * Real.cos (α * Real.pi / 2)))
        = α * W * (W - a * Real.cos (α * Real.pi / 2)) := by ring
      _ = α * W * Real.sqrt (b ^ 2 - a ^ 2 * Real.sin (α * Real.pi / 2) ^ 2) := by rw [hW_sub]
  have hrad_pos : 0 < Real.sqrt (b ^ 2 - a ^ 2 * Real.sin (α * Real.pi / 2) ^ 2) :=
    Real.sqrt_pos.mpr (radicand_pos_of_lt_neg_abs hb)
  have hre_pos : 0 < (dz * star (-dτ)).re := by rw [hprod_re]; positivity
  have hdz_ne : dz ≠ 0 := by
    intro h0; rw [h0, zero_mul, Complex.zero_re] at hre_pos; exact lt_irrefl 0 hre_pos
  refine ⟨hdz_ne, ?_⟩
  rw [Complex.div_re, ← add_div]
  have hnum_eq : (-dτ).re * dz.re + (-dτ).im * dz.im = (dz * star (-dτ)).re := by
    rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  rw [hnum_eq]
  exact div_pos hre_pos (Complex.normSq_pos.mpr hdz_ne)

/-- **Hopf transversality** at the critical crossing $(i \omega_*, \tau_*)$: the complex
derivative $P_z(i \omega_*, \tau_*)$ is nonzero and
$\mathrm{Re}(-P_\tau(i \omega_*, \tau_*) / P_z(i \omega_*, \tau_*)) > 0$, so eigenvalues cross
the imaginary axis from left to right as $\tau$ increases past $\tau_*$. -/
theorem hopf_transversality_singleDelay {α a b : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hb : b < -|a|) :
    let z₀ : ℂ := (singleDelayCrossFreq α a b : ℂ) * Complex.I
    let τ₀ : ℝ := singleDelayCritTau α a b
    let dz : ℂ := (α : ℂ) * z₀ ^ ((α - 1 : ℝ) : ℂ) +
      (b * τ₀ : ℂ) * Complex.exp (-z₀ * (τ₀ : ℂ))
    let dτ : ℂ := (b : ℂ) * z₀ * Complex.exp (-z₀ * (τ₀ : ℂ))
    dz ≠ 0 ∧ 0 < (-dτ / dz).re := by
  have h := hopf_transversality_singleDelay_hopfTauSeq hα0 hα1 hb 0
  rwa [singleDelayHopfTauSeq_zero] at h

end ImaginaryAxisAndHopf

end FractionalDelayDifferential
