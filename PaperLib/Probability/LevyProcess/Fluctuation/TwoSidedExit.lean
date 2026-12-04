/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.LevyProcess.Fluctuation.PotentialMeasure

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Two-Sided Exit Functionals and Esscher Scale-Function Conjugation

This module develops the two-sided and one-sided exit Laplace functionals of spectrally negative
Lévy processes in terms of $q$-scale functions $W^{(q)}$ and second $q$-scale functions $Z^{(q)}$,
their $a \to \infty$ asymptotics, and the Esscher exponential tilting law with its scale-function
conjugation theorem, under standard Lean axioms.

## Main definitions

* `PaperLib.ProbabilityTheory.LevyFluctuation.twoSidedUpperExit`: the upper two-sided exit
  functional $W(x) / W(a)$ on $[0, a]$.
* `PaperLib.ProbabilityTheory.LevyFluctuation.twoSidedLowerExit`: the lower two-sided exit
  functional $Z^{(q)}(x) - (Z^{(q)}(a) / W(a)) W(x)$ on $[0, a]$.
* `PaperLib.ProbabilityTheory.LevyFluctuation.oneSidedDownwardExit`: the one-sided downward exit
  functional $Z^{(q)}(x) - (q / \Phi) W(x)$ on $[0, \infty)$.
* `PaperLib.ProbabilityTheory.LevyFluctuation.esscherLaplaceExponent`: the Esscher-tilted Laplace
  exponent $\psi_c(\lambda) = \psi(\lambda + c) - \psi(c)$.
* `PaperLib.ProbabilityTheory.LevyFluctuation.esscherScaleFunction`: the exponentially conjugated
  scale function $W_c(x) = e^{-cx} W(x)$.
* `PaperLib.ProbabilityTheory.LevyFluctuation.esscherTiltMeasure`: the Esscher exponentially tilted
  probability measure $\mathbb{P}_t^{(c)}(\mathrm{d}\omega) = e^{c L_t(\omega) - t \psi(c)}
  \mathbb{P}(\mathrm{d}\omega)$.

## Main results

* **Suprun–Bertoin–Kyprianou exit identities**: probabilistic identification of
  `twoSidedUpperExit`, `twoSidedLowerExit`, and `oneSidedDownwardExit` for any $q$-scale function
  $W$ of a spectrally negative Lévy process with $\psi(w) \to \infty$, together with positivity,
  monotonicity, and total exit mass bounds.
* **Asymptotics as $a \to \infty$**: convergence `twoSidedUpperExit W a x → 0`,
  `secondScaleFunction q W a / W a → q / Φ(q)` (via dominated convergence), and
  `twoSidedLowerExit q W a x → oneSidedDownwardExit q (Φ(q)) W x`.
* **Esscher tilting and scale-function conjugation**: semigroup properties, convexity, continuity,
  divergence, right-inverse shift $\Phi_c(q) = \Phi(q + \psi(c)) - c$, the conjugation theorem
  `IsScaleFunction ψ (q + ψ c) W → IsScaleFunction (esscherLaplaceExponent ψ c) q (e^{-c ·} W)`,
  uniqueness, upper-exit transformation, and the tilted exponential moment identity under
  `esscherTiltMeasure`.
* **Explicit examples**: Brownian motion with drift obtained directly by Esscher conjugation and
  non-invariance of the Brownian Laplace exponent under tilting.

## References

* A. E. Kyprianou, *Fluctuations of Lévy Processes with Applications*, 2nd ed., Springer, 2014,
  doi:10.1007/978-3-642-37632-0.
* F. Avram, A. E. Kyprianou, and M. R. Pistorius, *Exit problems for spectrally negative Lévy
  processes and applications to (Canadized) Russian options*, Ann. Appl. Probab. 14 (2004),
  215–238, doi:10.1214/aoap/1075828052.
* A. Kuznetsov, A. E. Kyprianou, and V. Rivero, *The Theory of Scale Functions for Spectrally
  Negative Lévy Processes*, in *Lévy Matters II*, Springer, 2012,
  doi:10.1007/978-3-642-31407-0_2.
* A. E. Kyprianou and V. Rivero, *Special, conjugate and complete scale functions for spectrally
  negative Lévy processes*, Electron. J. Probab. 13 (2008), 1672–1701,
  doi:10.1214/ejp.v13-567.
* N. H. Bingham, *Fluctuation theory in continuous time*, Adv. in Appl. Probab. 7 (1975),
  705–766, doi:10.1017/s0001867800040982.

## Tags

Lévy process, spectrally negative, scale function, two-sided exit, Esscher transform
-/

public section
noncomputable section

open Filter MeasureTheory Set ProbabilityTheory ProbabilityTheory.LevyFluctuation
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory.LevyFluctuation

/-! ### Section 1: Two-Sided Exit Laplace Functionals -/

section TwoSidedExitFunctionals

/-- The **two-sided upper exit functional** $W(x) / W(a)$ associated with a scale function
$W : \mathbb{R} \to \mathbb{R}$ and upper barrier $a \in \mathbb{R}$. -/
def twoSidedUpperExit (W : ℝ → ℝ) (a x : ℝ) : ℝ :=
  W x / W a

/-- Unfolding identity for `twoSidedUpperExit`. -/
theorem twoSidedUpperExit_def (W : ℝ → ℝ) (a x : ℝ) :
    twoSidedUpperExit W a x = W x / W a := by
  rfl

/-- At the upper boundary $x = a$, `twoSidedUpperExit W a a = 1` whenever $W(a) \ne 0$. -/
@[simp, grind =]
theorem twoSidedUpperExit_self {W : ℝ → ℝ} {a : ℝ} (hWa : W a ≠ 0) :
    twoSidedUpperExit W a a = 1 := by
  rw [twoSidedUpperExit_def, div_self hWa]

/-- For $x < 0$, if $W$ vanishes on $(-\infty, 0)$ and $W(a) \ne 0$, then
`twoSidedUpperExit W a x = 0`. -/
theorem twoSidedUpperExit_of_neg {W : ℝ → ℝ} (hW_neg : ∀ z < 0, W z = 0) {a : ℝ}
    (hWa : W a ≠ 0) {x : ℝ} (hx : x < 0) :
    twoSidedUpperExit W a x = 0 := by
  rw [twoSidedUpperExit_def]
  exact (div_eq_iff hWa).mpr (by rw [zero_mul, hW_neg x hx])

/-- `twoSidedUpperExit W a x` is nonnegative whenever $W(x) \ge 0$ and $W(a) > 0$. -/
theorem twoSidedUpperExit_nonneg {W : ℝ → ℝ} {a x : ℝ} (hWx : 0 ≤ W x) (hWa : 0 < W a) :
    0 ≤ twoSidedUpperExit W a x := by
  rw [twoSidedUpperExit_def]
  exact div_nonneg hWx hWa.le

/-- For $W$ non-decreasing on $[0, \infty)$ with $W(a) > 0$, `twoSidedUpperExit W a x ≤ 1` for
$0 \le x \le a$. -/
theorem twoSidedUpperExit_le_one {W : ℝ → ℝ} (hW_mono : MonotoneOn W (Ici 0)) {a x : ℝ}
    (hWa : 0 < W a) (hx : 0 ≤ x) (hxa : x ≤ a) :
    twoSidedUpperExit W a x ≤ 1 := by
  rw [twoSidedUpperExit_def, div_le_one hWa]
  exact hW_mono hx (hx.trans hxa) hxa

/-- For $W$ non-decreasing on $[0, \infty)$ with $W(a) > 0$, `x ↦ twoSidedUpperExit W a x` is
non-decreasing on $[0, \infty)$. -/
theorem monotoneOn_twoSidedUpperExit {W : ℝ → ℝ} (hW_mono : MonotoneOn W (Ici 0)) {a : ℝ}
    (hWa : 0 < W a) :
    MonotoneOn (twoSidedUpperExit W a) (Ici 0) := by
  intro x hx y hy hxy
  rw [twoSidedUpperExit_def, twoSidedUpperExit_def]
  exact div_le_div_of_nonneg_right (hW_mono hx hy hxy) hWa.le

/-- **Suprun–Bertoin–Kyprianou two-sided upper exit identity**: for any $q$-scale function $W$
($q > 0$) of a spectrally negative Lévy process with $\lim_{w \to \infty} \psi(w) = \infty$, and
$0 \le x \le a$ with $a > 0$,
$$\mathbb{E}_x\bigl[e^{-q \tau_a^+} \mathbf{1}_{\{\tau_a^+ < \tau_0^-\}}\bigr]
  = \frac{W(x)}{W(a)}.$$ -/
theorem integral_expNeg_upperExit_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : ℝ → Ω → ℝ} {ψ : ℝ → ℝ} (h : HasLaplaceExponent P L ψ) (htop : Tendsto ψ atTop atTop)
    {q a x : ℝ} (hq : 0 < q) (hx : 0 ≤ x) (hxa : x ≤ a) (ha : 0 < a) {W : ℝ → ℝ}
    (hW : IsScaleFunction ψ q W) :
    ∫ ω, (if firstUpCrossing (fun t ↦ x + L t ω) a < firstDownCrossing (fun t ↦ x + L t ω) 0 then
        ((ENNReal.expNeg (ENNReal.ofReal q *
          firstUpCrossing (fun t ↦ x + L t ω) a) : ℝ≥0) : ℝ)
      else 0) ∂P = twoSidedUpperExit W a x := by
  have hEq : W = canonicalScaleFunction P L ψ q :=
    eq_canonicalScaleFunction_of_isScaleFunction h htop hq hW
  subst hEq
  rw [twoSidedUpperExit_def]
  exact upper_exit_canonicalScaleFunction h htop hq hx hxa ha

/-- The **two-sided lower exit functional**
$Z^{(q)}(x) - (Z^{(q)}(a) / W(a)) W(x)$ associated with discount rate $q \in \mathbb{R}$, scale
function $W : \mathbb{R} \to \mathbb{R}$, and upper barrier $a \in \mathbb{R}$. -/
def twoSidedLowerExit (q : ℝ) (W : ℝ → ℝ) (a x : ℝ) : ℝ :=
  secondScaleFunction q W x - secondScaleFunction q W a / W a * W x

/-- Unfolding identity for `twoSidedLowerExit`. -/
theorem twoSidedLowerExit_def (q : ℝ) (W : ℝ → ℝ) (a x : ℝ) :
    twoSidedLowerExit q W a x =
      secondScaleFunction q W x - secondScaleFunction q W a / W a * W x := by
  rfl

/-- At the upper boundary $x = a$, `twoSidedLowerExit q W a a = 0` whenever $W(a) \ne 0$. -/
@[simp, grind =]
theorem twoSidedLowerExit_self (q : ℝ) {W : ℝ → ℝ} {a : ℝ} (hWa : W a ≠ 0) :
    twoSidedLowerExit q W a a = 0 := by
  rw [twoSidedLowerExit_def, div_mul_cancel₀ _ hWa, sub_self]

/-- For $x < 0$, if $W$ vanishes on $(-\infty, 0)$ and $W(a) \ne 0$, then
`twoSidedLowerExit q W a x = 1`. -/
theorem twoSidedLowerExit_of_neg (q : ℝ) {W : ℝ → ℝ} (hW_neg : ∀ z < 0, W z = 0) {a : ℝ}
    (hWa : W a ≠ 0) {x : ℝ} (hx : x < 0) :
    twoSidedLowerExit q W a x = 1 := by
  have hmul : secondScaleFunction q W a / W a * W x = 0 := by
    rw [div_mul_eq_mul_div, hW_neg x hx, mul_zero]
    exact (div_eq_iff hWa).mpr (by rw [zero_mul])
  rw [twoSidedLowerExit_def, secondScaleFunction_of_neg q W hx, hmul, sub_zero]

/-- For $x \ge 0$ and $a \ge 0$, `twoSidedLowerExit q W a x` agrees with the expression in terms
of `scaleFunctionK`. -/
theorem twoSidedLowerExit_eq_scaleFunctionK (q : ℝ) (W : ℝ → ℝ) {a x : ℝ} (ha : 0 ≤ a)
    (hx : 0 ≤ x) :
    twoSidedLowerExit q W a x =
      scaleFunctionK q W x - scaleFunctionK q W a / W a * W x := by
  rw [twoSidedLowerExit_def, secondScaleFunction_of_nonneg q W hx,
    secondScaleFunction_of_nonneg q W ha]

/-- **Suprun–Bertoin–Kyprianou two-sided lower exit identity**: for any $q$-scale function $W$
($q > 0$) of a spectrally negative Lévy process with $\lim_{w \to \infty} \psi(w) = \infty$, and
$0 \le x \le a$ with $a > 0$,
$$\mathbb{E}_x\bigl[e^{-q \tau_0^-} \mathbf{1}_{\{\tau_0^- < \tau_a^+\}}\bigr]
  = Z^{(q)}(x) - \frac{Z^{(q)}(a)}{W(a)} W(x).$$ -/
theorem integral_expNeg_lowerExit_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : ℝ → Ω → ℝ} {ψ : ℝ → ℝ} (h : HasLaplaceExponent P L ψ) (htop : Tendsto ψ atTop atTop)
    {q a x : ℝ} (hq : 0 < q) (hx : 0 ≤ x) (hxa : x ≤ a) (ha : 0 < a) {W : ℝ → ℝ}
    (hW : IsScaleFunction ψ q W) :
    ∫ ω, (if firstDownCrossing (fun t ↦ x + L t ω) 0 < firstUpCrossing (fun t ↦ x + L t ω) a then
        ((ENNReal.expNeg (ENNReal.ofReal q *
          firstDownCrossing (fun t ↦ x + L t ω) 0) : ℝ≥0) : ℝ)
      else 0) ∂P = twoSidedLowerExit q W a x := by
  have hEq : W = canonicalScaleFunction P L ψ q :=
    eq_canonicalScaleFunction_of_isScaleFunction h htop hq hW
  subst hEq
  rw [twoSidedLowerExit_eq_scaleFunctionK q _ ha.le hx]
  exact lower_exit_canonicalScaleFunction h htop hq hx hxa ha

/-- For any $q$-scale function $W$ ($q > 0$) of a spectrally negative Lévy process with
$\lim_{w \to \infty} \psi(w) = \infty$, `twoSidedLowerExit q W a x ≥ 0` on $[0, a]$ ($a > 0$). -/
theorem twoSidedLowerExit_nonneg_of_hasLaplaceExponent {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {L : ℝ → Ω → ℝ} {ψ : ℝ → ℝ} (h : HasLaplaceExponent P L ψ)
    (htop : Tendsto ψ atTop atTop) {q a x : ℝ} (hq : 0 < q) (hx : 0 ≤ x) (hxa : x ≤ a)
    (ha : 0 < a) {W : ℝ → ℝ} (hW : IsScaleFunction ψ q W) :
    0 ≤ twoSidedLowerExit q W a x := by
  rw [← integral_expNeg_lowerExit_eq h htop hq hx hxa ha hW]
  refine integral_nonneg fun ω ↦ ?_
  split_ifs
  · exact NNReal.coe_nonneg _
  · exact le_rfl

/-- For any $q$-scale function $W$ ($q > 0$) of a spectrally negative Lévy process with
$\lim_{w \to \infty} \psi(w) = \infty$, the sum of the upper and lower two-sided exit functionals
on $[0, a]$ ($a > 0$) is at most $1$. -/
theorem twoSidedUpperExit_add_twoSidedLowerExit_le_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {L : ℝ → Ω → ℝ} {ψ : ℝ → ℝ} (h : HasLaplaceExponent P L ψ)
    (htop : Tendsto ψ atTop atTop) {q a x : ℝ} (hq : 0 < q) (hx : 0 ≤ x) (hxa : x ≤ a)
    (ha : 0 < a) {W : ℝ → ℝ} (hW : IsScaleFunction ψ q W) :
    twoSidedUpperExit W a x + twoSidedLowerExit q W a x ≤ 1 := by
  have hEq : W = canonicalScaleFunction P L ψ q :=
    eq_canonicalScaleFunction_of_isScaleFunction h htop hq hW
  subst hEq
  have hWa : canonicalScaleFunction P L ψ q a ≠ 0 :=
    (canonicalScaleFunction_pos_of_pos h htop hq ha).ne'
  have hmass := mul_integral_intervalPotentialDensity hW.continuousOn
    (fun _ hz ↦ hW.eq_zero_of_neg hz) q ha hWa hx hxa
  have hint_nn : 0 ≤ ∫ y in (0 : ℝ)..a,
      intervalPotentialDensity (canonicalScaleFunction P L ψ q) a x y := by
    refine intervalIntegral.integral_nonneg ha.le fun y hy ↦ ?_
    exact intervalPotentialDensity_canonicalScaleFunction_nonneg h htop hq ha hx hxa hy.1 hy.2
  have hq_nn : 0 ≤ q * ∫ y in (0 : ℝ)..a,
      intervalPotentialDensity (canonicalScaleFunction P L ψ q) a x y :=
    mul_nonneg hq.le hint_nn
  rw [hmass] at hq_nn
  rw [twoSidedUpperExit_def, twoSidedLowerExit_def]
  linarith

end TwoSidedExitFunctionals

/-! ### Section 2: One-Sided Downward Exit Functional and `a → ∞` Asymptotics -/

section OneSidedDownwardExitAndAsymptotics

/-- The **one-sided downward exit functional**
$Z^{(q)}(x) - (q / \Phi) W(x)$ associated with discount rate $q \in \mathbb{R}$, right-inverse
parameter $\Phi \in \mathbb{R}$, and scale function $W : \mathbb{R} \to \mathbb{R}$. -/
def oneSidedDownwardExit (q Φ : ℝ) (W : ℝ → ℝ) (x : ℝ) : ℝ :=
  secondScaleFunction q W x - (q / Φ) * W x

/-- Unfolding identity for `oneSidedDownwardExit`. -/
theorem oneSidedDownwardExit_def (q Φ : ℝ) (W : ℝ → ℝ) (x : ℝ) :
    oneSidedDownwardExit q Φ W x = secondScaleFunction q W x - (q / Φ) * W x := by
  rfl

/-- For $x < 0$, if $W$ vanishes on $(-\infty, 0)$ and $\Phi \ne 0$, then
`oneSidedDownwardExit q Φ W x = 1`. -/
theorem oneSidedDownwardExit_of_neg (q : ℝ) {Φ : ℝ} (hΦ : Φ ≠ 0) {W : ℝ → ℝ}
    (hW_neg : ∀ z < 0, W z = 0) {x : ℝ} (hx : x < 0) :
    oneSidedDownwardExit q Φ W x = 1 := by
  have hmul : q / Φ * W x = 0 := by
    rw [div_mul_eq_mul_div, hW_neg x hx, mul_zero]
    exact (div_eq_iff hΦ).mpr (by rw [zero_mul])
  rw [oneSidedDownwardExit_def, secondScaleFunction_of_neg q W hx, hmul, sub_zero]

/-- At discount rate $q = 0$ with $\Phi \ne 0$, `oneSidedDownwardExit 0 Φ W x = 1` for all $x$. -/
@[simp, grind =]
theorem oneSidedDownwardExit_zero_rate {Φ : ℝ} (hΦ : Φ ≠ 0) (W : ℝ → ℝ) (x : ℝ) :
    oneSidedDownwardExit 0 Φ W x = 1 := by
  have hdiv : (0 : ℝ) / Φ = 0 := (div_eq_iff hΦ).mpr (by ring)
  rw [oneSidedDownwardExit_def, secondScaleFunction_zero_rate, hdiv, zero_mul, sub_zero]

/-- **One-sided downward first-passage Laplace transform identity**: for any $q$-scale function
$W$ ($q > 0$) of a spectrally negative Lévy process with $\lim_{w \to \infty} \psi(w) = \infty$
and $x \ge 0$,
$$\mathbb{E}_x\bigl[e^{-q \tau_0^-}\bigr] = Z^{(q)}(x) - \frac{q}{\Phi(q)} W(x).$$ -/
theorem integral_expNeg_oneSidedDownwardExit_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : ℝ → Ω → ℝ} {ψ : ℝ → ℝ} (h : HasLaplaceExponent P L ψ) (htop : Tendsto ψ atTop atTop)
    {q x : ℝ} (hq : 0 < q) (hx : 0 ≤ x) {W : ℝ → ℝ} (hW : IsScaleFunction ψ q W) :
    ∫ ω, ((ENNReal.expNeg (ENNReal.ofReal q *
        firstDownCrossing (fun t ↦ x + L t ω) 0) : ℝ≥0) : ℝ) ∂P =
      oneSidedDownwardExit q (laplaceRightInverse ψ q) W x := by
  have hEq : W = canonicalScaleFunction P L ψ q :=
    eq_canonicalScaleFunction_of_isScaleFunction h htop hq hW
  subst hEq
  rw [oneSidedDownwardExit_def, secondScaleFunction_of_nonneg q _ hx]
  exact integral_expNeg_firstDownCrossing_eq h htop hq hx

/-- For any $q$-scale function $W$ ($q > 0$) of a spectrally negative Lévy process with
$\lim_{w \to \infty} \psi(w) = \infty$ and $x \ge 0$, `oneSidedDownwardExit q (Φ(q)) W x ≥ 0`. -/
theorem oneSidedDownwardExit_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : ℝ → Ω → ℝ} {ψ : ℝ → ℝ} (h : HasLaplaceExponent P L ψ) (htop : Tendsto ψ atTop atTop)
    {q x : ℝ} (hq : 0 < q) (hx : 0 ≤ x) {W : ℝ → ℝ} (hW : IsScaleFunction ψ q W) :
    0 ≤ oneSidedDownwardExit q (laplaceRightInverse ψ q) W x := by
  rw [← integral_expNeg_oneSidedDownwardExit_eq h htop hq hx hW]
  exact integral_nonneg fun ω ↦ NNReal.coe_nonneg _

/-- For any $q$-scale function $W$ ($q > 0$) of a spectrally negative Lévy process with
$\lim_{w \to \infty} \psi(w) = \infty$ and $x \ge 0$, `oneSidedDownwardExit q (Φ(q)) W x ≤ 1`. -/
theorem oneSidedDownwardExit_le_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : ℝ → Ω → ℝ} {ψ : ℝ → ℝ} (h : HasLaplaceExponent P L ψ) (htop : Tendsto ψ atTop atTop)
    {q x : ℝ} (hq : 0 < q) (hx : 0 ≤ x) {W : ℝ → ℝ} (hW : IsScaleFunction ψ q W) :
    oneSidedDownwardExit q (laplaceRightInverse ψ q) W x ≤ 1 := by
  have hEq : W = canonicalScaleFunction P L ψ q :=
    eq_canonicalScaleFunction_of_isScaleFunction h htop hq hW
  subst hEq
  have hΦ : 0 < laplaceRightInverse ψ q :=
    laplaceRightInverse_pos_of_pos h.continuousOn_psi h.psi_zero htop hq
  have hmass := mul_integral_killedHalfLinePotentialDensity_Ioi hW hΦ hx
  have hint_nn : 0 ≤ ∫ y in Ioi (0 : ℝ),
      killedHalfLinePotentialDensity (laplaceRightInverse ψ q)
        (canonicalScaleFunction P L ψ q) x y := by
    refine setIntegral_nonneg measurableSet_Ioi fun y hy ↦ ?_
    exact killedHalfLinePotentialDensity_canonicalScaleFunction_nonneg h htop hq hx hy.le
  have hq_nn : 0 ≤ q * ∫ y in Ioi (0 : ℝ),
      killedHalfLinePotentialDensity (laplaceRightInverse ψ q)
        (canonicalScaleFunction P L ψ q) x y :=
    mul_nonneg hq.le hint_nn
  rw [hmass] at hq_nn
  rw [oneSidedDownwardExit_def]
  linarith

private lemma tendsto_const_div_canonicalScaleFunction_atTop {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {L : ℝ → Ω → ℝ} {ψ : ℝ → ℝ} (h : HasLaplaceExponent P L ψ)
    (htop : Tendsto ψ atTop atTop) {q : ℝ} (hq : 0 < q) (r : ℝ) :
    Tendsto (fun a ↦ r / canonicalScaleFunction P L ψ q a) atTop (𝓝 0) := by
  set Φ := laplaceRightInverse ψ q
  set Wc := canonicalScaleFunction P L ψ q
  have hΦ : 0 < Φ := laplaceRightInverse_pos_of_pos h.continuousOn_psi h.psi_zero htop hq
  obtain ⟨c, hc_pos, hc_lim⟩ := tendsto_exp_neg_mul_canonicalScaleFunction_atTop h htop hq
  change Tendsto (fun z ↦ Real.exp (-Φ * z) * Wc z) atTop (𝓝 c) at hc_lim
  have hexp_zero : Tendsto (fun a : ℝ ↦ Real.exp (-Φ * a)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hΦ) tendsto_id)
  have hquot : Tendsto (fun a : ℝ ↦
      (r * Real.exp (-Φ * a)) / (Real.exp (-Φ * a) * Wc a)) atTop (𝓝 0) := by
    have h1 := (hexp_zero.const_mul r).div hc_lim hc_pos.ne'
    rw [mul_zero, zero_div] at h1
    exact h1
  refine hquot.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with a _ha
  have hexp_ne : Real.exp (-Φ * a) ≠ 0 := (Real.exp_pos _).ne'
  calc r * Real.exp (-Φ * a) / (Real.exp (-Φ * a) * Wc a)
      = (Real.exp (-Φ * a) * r) / (Real.exp (-Φ * a) * Wc a) := by ring
    _ = r / Wc a := mul_div_mul_left _ _ hexp_ne

/-- **Upper-exit vanishing as $a \to \infty$**: for any $q$-scale function $W$ ($q > 0$) of a
spectrally negative Lévy process with $\lim_{w \to \infty} \psi(w) = \infty$ and
$x \in \mathbb{R}$,
$$\lim_{a \to \infty} \frac{W(x)}{W(a)} = 0.$$ -/
theorem tendsto_twoSidedUpperExit_atTop {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : ℝ → Ω → ℝ} {ψ : ℝ → ℝ} (h : HasLaplaceExponent P L ψ) (htop : Tendsto ψ atTop atTop)
    {q : ℝ} (x : ℝ) (hq : 0 < q) {W : ℝ → ℝ} (hW : IsScaleFunction ψ q W) :
    Tendsto (fun a ↦ twoSidedUpperExit W a x) atTop (𝓝 0) := by
  have hEq : W = canonicalScaleFunction P L ψ q :=
    eq_canonicalScaleFunction_of_isScaleFunction h htop hq hW
  subst hEq
  exact (tendsto_const_div_canonicalScaleFunction_atTop h htop hq _).congr fun a ↦
    (twoSidedUpperExit_def _ a x).symm

/-- **Ratio asymptotic $Z^{(q)}(a) / W^{(q)}(a) \to q / \Phi(q)$ as $a \to \infty$**: proved via
dominated convergence after the substitution $u = a - y$, using the monotonicity of
$z \mapsto e^{-\Phi(q) z} W^{(q)}(z)$ and the exponential growth limit of $W^{(q)}$. -/
theorem tendsto_secondScaleFunction_div_atTop {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : ℝ → Ω → ℝ} {ψ : ℝ → ℝ} (h : HasLaplaceExponent P L ψ) (htop : Tendsto ψ atTop atTop)
    {q : ℝ} (hq : 0 < q) {W : ℝ → ℝ} (hW : IsScaleFunction ψ q W) :
    Tendsto (fun a ↦ secondScaleFunction q W a / W a) atTop
      (𝓝 (q / laplaceRightInverse ψ q)) := by
  have hEq : W = canonicalScaleFunction P L ψ q :=
    eq_canonicalScaleFunction_of_isScaleFunction h htop hq hW
  subst hEq
  set Φ := laplaceRightInverse ψ q
  set Wc := canonicalScaleFunction P L ψ q
  have hΦ : 0 < Φ := laplaceRightInverse_pos_of_pos h.continuousOn_psi h.psi_zero htop hq
  have hmono : MonotoneOn (fun z ↦ Real.exp (-Φ * z) * Wc z) (Ici 0) :=
    monotoneOn_exp_neg_mul_canonicalScaleFunction h htop hq
  -- Step 1: Show `1 / Wc a → 0` as `a → ∞`.
  have hinv_zero : Tendsto (fun a : ℝ ↦ 1 / Wc a) atTop (𝓝 0) :=
    tendsto_const_div_canonicalScaleFunction_atTop h htop hq 1
  -- Step 2: Apply dominated convergence to `∫ u in Ioi 0, Wc (a - u) / Wc a → 1 / Φ`.
  have hbound_int : Integrable (fun u : ℝ ↦ Real.exp (-Φ * u)) (volume.restrict (Ioi 0)) :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hΦ) 0
  have hF_meas : ∀ᶠ a : ℝ in atTop,
      AEStronglyMeasurable (fun u : ℝ ↦ Wc (a - u) / Wc a) (volume.restrict (Ioi 0)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with a _ha
    have hpiece : (fun u : ℝ ↦ Wc (a - u) / Wc a) =
        (Iic a).indicator (fun u ↦ Wc (a - u) / Wc a) := by
      ext u
      by_cases hu : u ≤ a
      · rw [Set.indicator_of_mem hu]
      · rw [Set.indicator_of_notMem hu, hW.eq_zero_of_neg (by linarith), zero_div]
    have hcont : ContinuousOn (fun u : ℝ ↦ Wc (a - u) / Wc a) (Iic a) :=
      (hW.continuousOn.comp (continuous_const.sub continuous_id).continuousOn
        fun u hu ↦ sub_nonneg.mpr hu).div_const (Wc a)
    rw [hpiece]
    exact ((aestronglyMeasurable_indicator_iff measurableSet_Iic).mpr
      (hcont.aestronglyMeasurable measurableSet_Iic)).mono_measure Measure.restrict_le_self
  have hF_bound : ∀ᶠ a : ℝ in atTop, ∀ᵐ u ∂(volume.restrict (Ioi 0)),
      ‖Wc (a - u) / Wc a‖ ≤ Real.exp (-Φ * u) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hWa_pos : 0 < Wc a := canonicalScaleFunction_pos_of_pos h htop hq ha
    have hnn : 0 ≤ Wc (a - u) / Wc a :=
      div_nonneg (canonicalScaleFunction_nonneg h htop hq _) hWa_pos.le
    rw [Real.norm_of_nonneg hnn]
    by_cases hua : u ≤ a
    · have hle := hmono (sub_nonneg.mpr hua) ha.le (sub_le_self a hu.out.le)
      have hmul : Wc (a - u) ≤ Real.exp (-Φ * u) * Wc a := by
        have h1 : Real.exp (Φ * (a - u)) * (Real.exp (-Φ * (a - u)) * Wc (a - u)) ≤
            Real.exp (Φ * (a - u)) * (Real.exp (-Φ * a) * Wc a) :=
          mul_le_mul_of_nonneg_left hle (Real.exp_nonneg _)
        have hl : Real.exp (Φ * (a - u)) * (Real.exp (-Φ * (a - u)) * Wc (a - u)) =
            Wc (a - u) := by
          rw [← mul_assoc, ← Real.exp_add]
          have : Φ * (a - u) + -Φ * (a - u) = 0 := by ring
          rw [this, Real.exp_zero, one_mul]
        have hr : Real.exp (Φ * (a - u)) * (Real.exp (-Φ * a) * Wc a) =
            Real.exp (-Φ * u) * Wc a := by
          rw [← mul_assoc, ← Real.exp_add]
          congr 2; ring
        linarith
      exact (div_le_iff₀ hWa_pos).mpr hmul
    · rw [hW.eq_zero_of_neg (by linarith), zero_div]
      exact Real.exp_nonneg _
  have hF_lim : ∀ᵐ u ∂(volume.restrict (Ioi 0)),
      Tendsto (fun a : ℝ ↦ Wc (a - u) / Wc a) atTop (𝓝 (Real.exp (-Φ * u))) :=
    Filter.Eventually.of_forall fun u ↦
      tendsto_canonicalScaleFunction_sub_div_atTop h htop hq u
  have hdct : Tendsto (fun a : ℝ ↦ ∫ u in Ioi (0 : ℝ), Wc (a - u) / Wc a) atTop
      (𝓝 (∫ u in Ioi (0 : ℝ), Real.exp (-Φ * u))) :=
    MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun u ↦ Real.exp (-Φ * u)) hF_meas hF_bound hbound_int hF_lim
  have hexp_int : ∫ u in Ioi (0 : ℝ), Real.exp (-Φ * u) = 1 / Φ := by
    rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hΦ) 0]
    simp only [mul_zero, Real.exp_zero, neg_div_neg_eq, one_div]
  rw [hexp_int] at hdct
  -- Step 3: Rewrite `Z^{(q)}(a) / Wc a` via `u = a - y` and combine limits.
  have hcomb : Tendsto (fun a : ℝ ↦ 1 / Wc a + q * ∫ u in Ioi (0 : ℝ), Wc (a - u) / Wc a)
      atTop (𝓝 (q / Φ)) := by
    have h1 := hinv_zero.add (hdct.const_mul q)
    rw [zero_add, mul_one_div] at h1
    exact h1
  refine hcomb.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
  rw [secondScaleFunction_of_nonneg q Wc ha.le, scaleFunctionK_def, scaleFunctionBar_def,
    add_div, mul_div_assoc]
  congr 1
  have hsub : ∫ y in (0 : ℝ)..a, Wc y = ∫ u in (0 : ℝ)..a, Wc (a - u) := by
    have h1 := intervalIntegral.integral_comp_sub_left (f := Wc) (a := (0 : ℝ)) (b := a) a
    simp only [sub_zero, sub_self] at h1
    exact h1.symm
  have hIoi : ∫ u in Ioi (0 : ℝ), Wc (a - u) / Wc a =
      ∫ u in Ioc (0 : ℝ) a, Wc (a - u) / Wc a := by
    have hsplit : Ioi (0 : ℝ) = Ioc (0 : ℝ) a ∪ Ioi a := (Ioc_union_Ioi_eq_Ioi ha.le).symm
    have hdisj : Disjoint (Ioc (0 : ℝ) a) (Ioi a) := Ioc_disjoint_Ioi_same
    have hint_Ioc : IntegrableOn (fun u : ℝ ↦ Wc (a - u) / Wc a) (Ioc (0 : ℝ) a) volume := by
      have hcont : ContinuousOn (fun u : ℝ ↦ Wc (a - u) / Wc a) (Icc (0 : ℝ) a) :=
        (hW.continuousOn.comp (continuous_const.sub continuous_id).continuousOn
          fun u (hu : u ∈ Icc (0 : ℝ) a) ↦ sub_nonneg.mpr hu.2).div_const _
      exact hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hint_Ioi : IntegrableOn (fun u : ℝ ↦ Wc (a - u) / Wc a) (Ioi a) volume := by
      refine (integrableOn_zero (μ := volume) (s := Ioi a)).congr_fun (fun u hu ↦ ?_)
        measurableSet_Ioi
      dsimp only
      rw [hW.eq_zero_of_neg (by linarith [hu.out]), zero_div]
    have hzero_Ioi : ∫ u in Ioi a, Wc (a - u) / Wc a = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ ?_
      rw [hW.eq_zero_of_neg (by linarith [hu.out]), zero_div]
    rw [hsplit, setIntegral_union hdisj measurableSet_Ioi hint_Ioc hint_Ioi, hzero_Ioi, add_zero]
  rw [hIoi, ← intervalIntegral.integral_of_le ha.le, intervalIntegral.integral_div, hsub]

/-- **Convergence of the two-sided lower exit functional to the one-sided downward exit
functional as $a \to \infty$**: for any $q$-scale function $W$ ($q > 0$) of a spectrally negative
Lévy process with $\lim_{w \to \infty} \psi(w) = \infty$ and any $x \in \mathbb{R}$,
$$\lim_{a \to \infty} \left(Z^{(q)}(x) - \frac{Z^{(q)}(a)}{W(a)} W(x)\right)
  = Z^{(q)}(x) - \frac{q}{\Phi(q)} W(x).$$ -/
theorem tendsto_twoSidedLowerExit_atTop {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : ℝ → Ω → ℝ} {ψ : ℝ → ℝ} (h : HasLaplaceExponent P L ψ) (htop : Tendsto ψ atTop atTop)
    {q x : ℝ} (hq : 0 < q) {W : ℝ → ℝ} (hW : IsScaleFunction ψ q W) :
    Tendsto (fun a ↦ twoSidedLowerExit q W a x) atTop
      (𝓝 (oneSidedDownwardExit q (laplaceRightInverse ψ q) W x)) := by
  have hlim := tendsto_const_nhds (x := secondScaleFunction q W x).sub
    ((tendsto_secondScaleFunction_div_atTop h htop hq hW).mul_const (W x))
  rw [← oneSidedDownwardExit_def] at hlim
  exact hlim.congr fun a ↦ (twoSidedLowerExit_def q W a x).symm

end OneSidedDownwardExitAndAsymptotics

/-! ### Section 3: Esscher Exponential Tilting and Scale-Function Conjugation -/

section EsscherTilting

/-- The **Esscher-tilted Laplace exponent** $\psi_c(\lambda) = \psi(\lambda + c) - \psi(c)$
associated with a Laplace exponent $\psi : \mathbb{R} \to \mathbb{R}$ and tilt parameter
$c \in \mathbb{R}$. -/
def esscherLaplaceExponent (ψ : ℝ → ℝ) (c lam : ℝ) : ℝ :=
  ψ (lam + c) - ψ c

/-- Unfolding identity for `esscherLaplaceExponent`. -/
theorem esscherLaplaceExponent_def (ψ : ℝ → ℝ) (c lam : ℝ) :
    esscherLaplaceExponent ψ c lam = ψ (lam + c) - ψ c := by
  rfl

/-- At $\lambda = 0$, the Esscher-tilted exponent vanishes: $\psi_c(0) = 0$. -/
@[simp, grind =]
theorem esscherLaplaceExponent_zero_right (ψ : ℝ → ℝ) (c : ℝ) :
    esscherLaplaceExponent ψ c 0 = 0 := by
  rw [esscherLaplaceExponent_def, zero_add, sub_self]

/-- At zero tilt $c = 0$, $\psi_0(\lambda) = \psi(\lambda)$ whenever $\psi(0) = 0$. -/
@[simp, grind =]
theorem esscherLaplaceExponent_zero_left {ψ : ℝ → ℝ} (h0 : ψ 0 = 0) (lam : ℝ) :
    esscherLaplaceExponent ψ 0 lam = ψ lam := by
  rw [esscherLaplaceExponent_def, add_zero, h0, sub_zero]

/-- **Additive group action** of Esscher tilting on Laplace exponents:
$(\psi_{c_1})_{c_2}(\lambda) = \psi_{c_1 + c_2}(\lambda)$. -/
theorem esscherLaplaceExponent_add (ψ : ℝ → ℝ) (c₁ c₂ lam : ℝ) :
    esscherLaplaceExponent (esscherLaplaceExponent ψ c₁) c₂ lam =
      esscherLaplaceExponent ψ (c₁ + c₂) lam := by
  rw [esscherLaplaceExponent_def, esscherLaplaceExponent_def, esscherLaplaceExponent_def,
    esscherLaplaceExponent_def]
  have h1 : lam + c₂ + c₁ = lam + (c₁ + c₂) := by ring
  have h2 : c₂ + c₁ = c₁ + c₂ := by ring
  rw [h1, h2]
  ring

/-- Esscher tilting by $c \ge 0$ preserves convexity on $[0, \infty)$. -/
theorem convexOn_esscherLaplaceExponent {ψ : ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hconv : ConvexOn ℝ (Ici 0) ψ) :
    ConvexOn ℝ (Ici 0) (esscherLaplaceExponent ψ c) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [esscherLaplaceExponent_def, smul_eq_mul]
  have hxc : 0 ≤ x + c := add_nonneg hx hc
  have hyc : 0 ≤ y + c := add_nonneg hy hc
  have hcomb : a * x + b * y + c = a * (x + c) + b * (y + c) := by
    calc a * x + b * y + c = a * x + b * y + (a + b) * c := by rw [hab, one_mul]
      _ = a * (x + c) + b * (y + c) := by ring
  have hineq := hconv.2 hxc hyc ha hb hab
  simp only [smul_eq_mul] at hineq
  rw [hcomb]
  calc ψ (a * (x + c) + b * (y + c)) - ψ c
      ≤ a * ψ (x + c) + b * ψ (y + c) - ψ c := sub_le_sub_right hineq _
    _ = a * (ψ (x + c) - ψ c) + b * (ψ (y + c) - ψ c) := by
        calc a * ψ (x + c) + b * ψ (y + c) - ψ c
            = a * ψ (x + c) + b * ψ (y + c) - (a + b) * ψ c := by rw [hab, one_mul]
          _ = a * (ψ (x + c) - ψ c) + b * (ψ (y + c) - ψ c) := by ring

/-- Esscher tilting by $c \ge 0$ preserves continuity on $[0, \infty)$. -/
theorem continuousOn_esscherLaplaceExponent {ψ : ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hcont : ContinuousOn ψ (Ici 0)) :
    ContinuousOn (esscherLaplaceExponent ψ c) (Ici 0) := by
  have hfun : esscherLaplaceExponent ψ c = fun lam ↦ ψ (lam + c) - ψ c := by
    ext lam; exact esscherLaplaceExponent_def ψ c lam
  rw [hfun]
  exact (hcont.comp (continuous_id.add continuous_const).continuousOn
    fun lam hlam ↦ add_nonneg hlam hc).sub continuousOn_const

/-- Esscher tilting preserves divergence to $+\infty$: if $\lim_{w \to \infty} \psi(w) = \infty$,
then $\lim_{\lambda \to \infty} \psi_c(\lambda) = \infty$ for every $c \in \mathbb{R}$. -/
theorem tendsto_esscherLaplaceExponent_atTop {ψ : ℝ → ℝ} (htop : Tendsto ψ atTop atTop) (c : ℝ) :
    Tendsto (esscherLaplaceExponent ψ c) atTop atTop := by
  have hfun : esscherLaplaceExponent ψ c = fun lam ↦ ψ (lam + c) + (-ψ c) := by
    ext lam; rw [esscherLaplaceExponent_def, sub_eq_add_neg]
  rw [hfun]
  exact tendsto_atTop_add_const_right atTop (-ψ c)
    (htop.comp (tendsto_atTop_add_const_right atTop c tendsto_id))

/-- **Right inverse shift under Esscher tilting**: for $\lim_{w \to \infty} \psi(w) = \infty$,
$c \ge 0$, and $q \ge 0$,
$$\Phi_c(q) = \Phi(q + \psi(c)) - c.$$ -/
theorem laplaceRightInverse_esscherLaplaceExponent {ψ : ℝ → ℝ} (htop : Tendsto ψ atTop atTop)
    {c q : ℝ} (hc : 0 ≤ c) (hq : 0 ≤ q) :
    laplaceRightInverse (esscherLaplaceExponent ψ c) q =
      laplaceRightInverse ψ (q + ψ c) - c := by
  rw [laplaceRightInverse_def, laplaceRightInverse_def]
  set A : Set ℝ := {u : ℝ | 0 ≤ u ∧ esscherLaplaceExponent ψ c u ≤ q}
  set B : Set ℝ := {w : ℝ | 0 ≤ w ∧ ψ w ≤ q + ψ c}
  have hA_ne : A.Nonempty := ⟨0, le_rfl, by rw [esscherLaplaceExponent_zero_right]; exact hq⟩
  have hB_ne : B.Nonempty := ⟨c, hc, by linarith⟩
  have hB_bdd : BddAbove B := by
    rw [tendsto_atTop_atTop] at htop
    obtain ⟨M, hM⟩ := htop (q + ψ c + 1)
    refine ⟨max M 0, fun w hw ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    linarith [hM w ((le_max_left M 0).trans hlt.le), hw.2]
  have hA_bdd : BddAbove A := by
    obtain ⟨M, hM⟩ := hB_bdd
    refine ⟨M - c, fun u hu ↦ ?_⟩
    have hmem : u + c ∈ B := ⟨add_nonneg hu.1 hc, by
      have := hu.2; rw [esscherLaplaceExponent_def] at this; linarith⟩
    linarith [hM hmem]
  have h0_le_sSupA : 0 ≤ sSup A := le_csSup hA_bdd ⟨le_rfl, by
    rw [esscherLaplaceExponent_zero_right]; exact hq⟩
  refine le_antisymm ?_ ?_
  · refine csSup_le hA_ne fun u hu ↦ ?_
    have hmem : u + c ∈ B := ⟨add_nonneg hu.1 hc, by
      have := hu.2; rw [esscherLaplaceExponent_def] at this; linarith⟩
    linarith [le_csSup hB_bdd hmem]
  · have hB_le : sSup B ≤ sSup A + c := by
      refine csSup_le hB_ne fun w hw ↦ ?_
      by_cases hwc : c ≤ w
      · have hmem : w - c ∈ A := ⟨sub_nonneg.mpr hwc, by
          rw [esscherLaplaceExponent_def, sub_add_cancel]; linarith [hw.2]⟩
        linarith [le_csSup hA_bdd hmem]
      · linarith
    linarith

/-- The **Esscher-conjugated scale function** $W_c(x) = e^{-cx} W(x)$ associated with tilt
parameter $c \in \mathbb{R}$ and scale function $W : \mathbb{R} \to \mathbb{R}$. -/
def esscherScaleFunction (c : ℝ) (W : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.exp (-c * x) * W x

/-- Unfolding identity for `esscherScaleFunction`. -/
theorem esscherScaleFunction_def (c : ℝ) (W : ℝ → ℝ) (x : ℝ) :
    esscherScaleFunction c W x = Real.exp (-c * x) * W x := by
  rfl

/-- At zero tilt $c = 0$, `esscherScaleFunction 0 W x = W x`. -/
@[simp, grind =]
theorem esscherScaleFunction_zero_tilt (W : ℝ → ℝ) (x : ℝ) :
    esscherScaleFunction 0 W x = W x := by
  rw [esscherScaleFunction_def, neg_zero, zero_mul, Real.exp_zero, one_mul]

/-- At $x = 0$, `esscherScaleFunction c W 0 = W 0`. -/
@[simp, grind =]
theorem esscherScaleFunction_zero (c : ℝ) (W : ℝ → ℝ) :
    esscherScaleFunction c W 0 = W 0 := by
  rw [esscherScaleFunction_def, mul_zero, Real.exp_zero, one_mul]

/-- **Multiplicative composition** of Esscher scale-function conjugations:
$(W_{c_1})_{c_2}(x) = W_{c_1 + c_2}(x)$. -/
theorem esscherScaleFunction_add (c₁ c₂ : ℝ) (W : ℝ → ℝ) (x : ℝ) :
    esscherScaleFunction c₂ (esscherScaleFunction c₁ W) x =
      esscherScaleFunction (c₁ + c₂) W x := by
  rw [esscherScaleFunction_def, esscherScaleFunction_def, esscherScaleFunction_def,
    ← mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- **Esscher scale-function conjugation theorem**: if $\lim_{w \to \infty} \psi(w) = \infty$,
$c \ge 0$, $q \ge 0$, and $W$ is a $(q + \psi(c))$-scale function for $\psi$, then
$W_c(x) = e^{-cx} W(x)$ is a $q$-scale function for the Esscher-tilted Laplace exponent
$\psi_c(\lambda) = \psi(\lambda + c) - \psi(c)$. -/
theorem isScaleFunction_esscherScaleFunction {ψ : ℝ → ℝ} {c q : ℝ} {W : ℝ → ℝ}
    (htop : Tendsto ψ atTop atTop) (hc : 0 ≤ c) (hq : 0 ≤ q)
    (hW : IsScaleFunction ψ (q + ψ c) W) :
    IsScaleFunction (esscherLaplaceExponent ψ c) q (esscherScaleFunction c W) := by
  rw [isScaleFunction_iff]
  refine ⟨hq, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [esscherScaleFunction_def, hW.eq_zero_of_neg hx, mul_zero]
  · intro x hx
    rw [esscherScaleFunction_def]
    exact mul_nonneg (Real.exp_nonneg _) (hW.nonneg_of_nonneg hx)
  · have hfun : esscherScaleFunction c W = fun x ↦ Real.exp (-c * x) * W x := by
      ext x; exact esscherScaleFunction_def c W x
    rw [hfun]
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      hW.continuousOn
  · intro w hw
    rw [laplaceRightInverse_esscherLaplaceExponent htop hc hq] at hw
    have hwc : laplaceRightInverse ψ (q + ψ c) < w + c := by linarith
    have hfun : (fun y ↦ Real.exp (-w * y) * esscherScaleFunction c W y) =
        fun y ↦ Real.exp (-(w + c) * y) * W y := by
      ext y
      rw [esscherScaleFunction_def, ← mul_assoc, ← Real.exp_add]
      congr 2; ring
    rw [hfun]
    refine ⟨hW.integrableOn_exp_mul hwc, ?_⟩
    rw [hW.integral_exp_mul hwc, esscherLaplaceExponent_def]
    congr 1
    ring

/-- **Uniqueness corollary of Esscher conjugation**: if $W$ is a $(q + \psi(c))$-scale function
for $\psi$ and $W_c$ is a $q$-scale function for $\psi_c$ (with $\psi(w) \to \infty$, $c \ge 0$,
$q \ge 0$), then $W_c(x) = e^{-cx} W(x)$ for all $x \in \mathbb{R}$. -/
theorem eq_esscherScaleFunction_of_isScaleFunction {ψ : ℝ → ℝ} {c q : ℝ} {W Wc : ℝ → ℝ}
    (htop : Tendsto ψ atTop atTop) (hc : 0 ≤ c) (hq : 0 ≤ q)
    (hW : IsScaleFunction ψ (q + ψ c) W)
    (hWc : IsScaleFunction (esscherLaplaceExponent ψ c) q Wc) :
    ∀ x, Wc x = Real.exp (-c * x) * W x := by
  intro x
  exact (hWc.eq_of_isScaleFunction
    (isScaleFunction_esscherScaleFunction htop hc hq hW) x).trans (esscherScaleFunction_def c W x)

/-- **Two-sided upper exit transformation under Esscher conjugation**:
$$\frac{W_c(x)}{W_c(a)} = e^{c(a - x)} \frac{W(x)}{W(a)}.$$ -/
theorem twoSidedUpperExit_esscherScaleFunction (c : ℝ) (W : ℝ → ℝ) (a x : ℝ) :
    twoSidedUpperExit (esscherScaleFunction c W) a x =
      Real.exp (c * (a - x)) * twoSidedUpperExit W a x := by
  rw [twoSidedUpperExit_def, twoSidedUpperExit_def, esscherScaleFunction_def,
    esscherScaleFunction_def, mul_div_mul_comm, ← Real.exp_sub]
  congr 2
  ring

/-- The **Esscher exponentially tilted measure** at horizon $t$ with tilt parameter $c$,
defined by $\mathbb{P}_t^{(c)}(\mathrm{d}\omega) = e^{c L_t(\omega) - t \psi(c)}
\mathbb{P}(\mathrm{d}\omega)$. -/
def esscherTiltMeasure {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (L : ℝ → Ω → ℝ)
    (ψ : ℝ → ℝ) (c t : ℝ) : Measure Ω :=
  P.withDensity (fun ω ↦ ENNReal.ofReal (Real.exp (c * L t ω - t * ψ c)))

/-- Unfolding identity for `esscherTiltMeasure`. -/
theorem esscherTiltMeasure_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (L : ℝ → Ω → ℝ)
    (ψ : ℝ → ℝ) (c t : ℝ) :
    esscherTiltMeasure P L ψ c t =
      P.withDensity (fun ω ↦ ENNReal.ofReal (Real.exp (c * L t ω - t * ψ c))) := by
  rfl

/-- For a spectrally negative Lévy process with Laplace exponent $\psi$, the Esscher tilted
measure `esscherTiltMeasure P L ψ c t` is a probability measure for every $c \ge 0$ and
$t \ge 0$. -/
theorem isProbabilityMeasure_esscherTiltMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : ℝ → Ω → ℝ} {ψ : ℝ → ℝ} (h : HasLaplaceExponent P L ψ) {c t : ℝ} (hc : 0 ≤ c)
    (ht : 0 ≤ t) :
    IsProbabilityMeasure (esscherTiltMeasure P L ψ c t) := by
  refine ⟨?_⟩
  rw [esscherTiltMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hsplit : (fun ω ↦ Real.exp (c * L t ω - t * ψ c)) =
      fun ω ↦ Real.exp (-(t * ψ c)) * Real.exp (c * L t ω) := by
    ext ω
    rw [← Real.exp_add, neg_add_eq_sub]
  have hint : Integrable (fun ω ↦ Real.exp (c * L t ω - t * ψ c)) P := by
    rw [hsplit]
    exact (h.integrable_exp ht hc).const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun ω ↦ Real.exp_nonneg _),
    hsplit, integral_const_mul, h.integral_exp_eq ht hc, ← Real.exp_add,
    neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one]

/-- **Exponential moment identity under the Esscher tilted measure**: for $c \ge 0$, $t \ge 0$,
and $\lambda \ge 0$,
$$\mathbb{E}_t^{(c)}\bigl[e^{\lambda L_t}\bigr] = e^{t \psi_c(\lambda)}.$$ -/
theorem integral_exp_esscherTiltMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : ℝ → Ω → ℝ} {ψ : ℝ → ℝ} (h : HasLaplaceExponent P L ψ) {c t lam : ℝ} (hc : 0 ≤ c)
    (ht : 0 ≤ t) (hlam : 0 ≤ lam) :
    ∫ ω, Real.exp (lam * L t ω) ∂(esscherTiltMeasure P L ψ c t) =
      Real.exp (t * esscherLaplaceExponent ψ c lam) := by
  rw [esscherTiltMeasure_def]
  have hmeas_dens : Measurable (fun ω ↦ ENNReal.ofReal (Real.exp (c * L t ω - t * ψ c))) :=
    ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.measurable.comp
        ((measurable_const.mul (h.isLevyProcess.measurable_eval ht)).sub measurable_const))
  rw [integral_withDensity_eq_integral_toReal_smul hmeas_dens
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hpt : (fun ω ↦ (ENNReal.ofReal (Real.exp (c * L t ω - t * ψ c))).toReal •
      Real.exp (lam * L t ω)) =
      fun ω ↦ Real.exp (-(t * ψ c)) * Real.exp ((lam + c) * L t ω) := by
    ext ω
    rw [ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [hpt, integral_const_mul, h.integral_exp_eq ht (add_nonneg hlam hc), ← Real.exp_add,
    esscherLaplaceExponent_def]
  congr 1
  ring

end EsscherTilting

/-! ### Section 4: Explicit Examples and Non-Vacuity Witnesses -/

section Examples

private theorem esscherLaplaceExponent_linearDrift_witness (d c lam : ℝ) :
    esscherLaplaceExponent (fun w ↦ d * w) c lam = d * lam := by
  rw [esscherLaplaceExponent_def]
  ring

private theorem exitFunctionals_linearDrift_witness {d q a x : ℝ} (hd : 0 < d) (hq : 0 < q)
    (ha : 0 ≤ a) (hx : 0 ≤ x) :
    let W : ℝ → ℝ := fun y ↦ if 0 ≤ y then (1 / d) * Real.exp ((q / d) * y) else 0
    twoSidedUpperExit W a x = Real.exp (-(q / d) * (a - x)) ∧
      twoSidedLowerExit q W a x = 0 ∧
      oneSidedDownwardExit q (q / d) W x = 0 := by
  intro W
  have hZ : ∀ z ≥ 0, secondScaleFunction q W z = Real.exp ((q / d) * z) := by
    intro z hz
    rw [secondScaleFunction_of_nonneg q W hz, scaleFunctionK_def, scaleFunctionBar_def]
    have hcongr : ∫ y in (0 : ℝ)..z, W y = ∫ y in (0 : ℝ)..z, (1 / d) * Real.exp ((q / d) * y) := by
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [Set.uIcc_of_le hz] at hy
      dsimp only [W]
      rw [ite_eq_left_iff.mpr fun hneg ↦ absurd hy.1 hneg]
    rw [hcongr]
    have hderiv : ∀ y ∈ Set.uIcc (0 : ℝ) z,
        HasDerivAt (fun t ↦ (1 / q) * Real.exp ((q / d) * t))
          ((1 / d) * Real.exp ((q / d) * y)) y := by
      intro y _
      have h1 : HasDerivAt (fun t ↦ (q / d) * t) (q / d) y := by
        simpa using (hasDerivAt_id y).const_mul (q / d)
      have h2 := (h1.exp).const_mul (1 / q)
      refine h2.congr_deriv ?_
      field_simp [hq.ne', hd.ne']
    have hint : IntervalIntegrable (fun y ↦ (1 / d) * Real.exp ((q / d) * y)) volume 0 z :=
      (continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 z
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, mul_zero, Real.exp_zero]
    field_simp [hq.ne']
    ring
  have hWa : W a = (1 / d) * Real.exp ((q / d) * a) := by
    dsimp only [W]; rw [ite_eq_left_iff.mpr fun hneg ↦ absurd ha hneg]
  have hWx : W x = (1 / d) * Real.exp ((q / d) * x) := by
    dsimp only [W]; rw [ite_eq_left_iff.mpr fun hneg ↦ absurd hx hneg]
  refine ⟨?_, ?_, ?_⟩
  · rw [twoSidedUpperExit_def, hWx, hWa]
    have h1d : (1 / d : ℝ) ≠ 0 := by positivity
    rw [mul_div_mul_left _ _ h1d, ← Real.exp_sub]
    congr 1
    ring
  · rw [twoSidedLowerExit_def, hZ x hx, hZ a ha, hWa, hWx]
    have hexp_ne : Real.exp ((q / d) * a) ≠ 0 := (Real.exp_pos _).ne'
    field_simp [hd.ne', hexp_ne]
    ring
  · rw [oneSidedDownwardExit_def, hZ x hx, hWx]
    field_simp [hq.ne', hd.ne']
    ring

/-- **Brownian motion with drift via Esscher conjugation**: for $c \ge 0$ and $q \ge 0$ with
$q + c^2 / 2 > 0$, applying `isScaleFunction_esscherScaleFunction` to standard Brownian motion
yields the exact $q$-scale function for $\psi_c(\lambda) = \lambda^2 / 2 + c \lambda$:
$$W_c^{(q)}(x) = \frac{2}{\sqrt{c^2 + 2q}}\, e^{-cx} \sinh\!\bigl(\sqrt{c^2 + 2q}\, x\bigr)
  \mathbf{1}_{[0, \infty)}(x).$$ -/
theorem isScaleFunction_brownian_with_drift {c q : ℝ} (hc : 0 ≤ c) (hq : 0 ≤ q)
    (hpos : 0 < q + c ^ 2 / 2) :
    IsScaleFunction (fun lam ↦ lam ^ 2 / 2 + c * lam) q
      (fun x ↦ if 0 ≤ x then
        (2 / Real.sqrt (c ^ 2 + 2 * q)) * Real.exp (-c * x) *
          Real.sinh (Real.sqrt (c ^ 2 + 2 * q) * x)
      else 0) := by
  have htop : Tendsto (fun w : ℝ ↦ w ^ 2 / 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const (by norm_num : (0 : ℝ) < 2)
  have hbm := isScaleFunction_brownian_pos hpos
  have hconj := isScaleFunction_esscherScaleFunction htop hc hq hbm
  have hψ_eq : esscherLaplaceExponent (fun w : ℝ ↦ w ^ 2 / 2) c =
      fun lam ↦ lam ^ 2 / 2 + c * lam := by
    ext lam
    rw [esscherLaplaceExponent_def]
    ring
  have hW_eq : esscherScaleFunction c
      (fun y ↦ if 0 ≤ y then
        (2 / Real.sqrt (2 * (q + c ^ 2 / 2))) * Real.sinh (Real.sqrt (2 * (q + c ^ 2 / 2)) * y)
      else 0) =
      fun x ↦ if 0 ≤ x then
        (2 / Real.sqrt (c ^ 2 + 2 * q)) * Real.exp (-c * x) *
          Real.sinh (Real.sqrt (c ^ 2 + 2 * q) * x)
      else 0 := by
    ext x
    rw [esscherScaleFunction_def]
    have harg : 2 * (q + c ^ 2 / 2) = c ^ 2 + 2 * q := by ring
    rw [harg]
    split_ifs <;> ring
  rwa [hψ_eq, hW_eq] at hconj

/-- Esscher tilting by $c > 0$ does not leave the Brownian Laplace exponent $\psi(w) = w^2 / 2$
invariant. -/
theorem esscherLaplaceExponent_brownian_ne {c : ℝ} (hc : 0 < c) :
    esscherLaplaceExponent (fun w ↦ w ^ 2 / 2) c 1 ≠ (fun w ↦ w ^ 2 / 2) 1 := by
  rw [esscherLaplaceExponent_def]
  linarith

end Examples

end PaperLib.ProbabilityTheory.LevyFluctuation
