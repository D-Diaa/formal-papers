/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Renormalized Zero Resolvents and Skewed Harmonic Profiles

Foundational analytic theory of renormalized zero resolvents
$h(x) = \lim_{q \downarrow 0} (r_q(0) - r_q(-x))$ and skewed harmonic profiles
$h^{(\gamma)}(x) = h(x) + \gamma \sigma_{\mathrm{inv}} x$ associated with a one-dimensional
resolvent density family $(r_q)_{q > 0}$, proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Definitions & basic identities**: `renormalizedResolventApprox` ($h_q$),
   `symmRenormalizedResolvent` ($h^B(x) = h(x) + h(-x)$), and `skewRenormalizedResolvent`
   ($h^{(\gamma)}(x) = h(x) + \gamma \sigma_{\mathrm{inv}} x$).
2. **Subadditivity, continuity, and asymptotic slopes**: `IsRenormalizedZeroResolvent` and its
   nonnegativity, subadditive Lipschitz bound $|h(x) - h(y)| \le h^B(x - y)$, directional
   asymptotic slopes of $h^{(\gamma)}$ and $h^B$ at $+\infty$ and $-\infty$, and $L^1(P)$
   convergence $h_q(Y) \to h(Y)$ as $q \downarrow 0$.
3. **Brownian resolvent witness**: explicit verification `isRenormalizedZeroResolvent_brownian`
   for $r_q(x) = (2q)^{-1/2} \exp(-\sqrt{2q}\,|x|)$, $h(x) = |x|$, and $\sigma_{\mathrm{inv}} = 1$.

## Main definitions

- `ProbabilityTheory.renormalizedResolventApprox`, `ProbabilityTheory.symmRenormalizedResolvent`,
  `ProbabilityTheory.skewRenormalizedResolvent`.
- `ProbabilityTheory.IsRenormalizedZeroResolvent`.
- `ProbabilityTheory.brownianResolventDensity`.

## Main results

- `ProbabilityTheory.isRenormalizedZeroResolvent_iff`,
  `ProbabilityTheory.IsRenormalizedZeroResolvent.nonneg`,
  `ProbabilityTheory.IsRenormalizedZeroResolvent.abs_sub_le`,
  `ProbabilityTheory.IsRenormalizedZeroResolvent.abs_sub_le_symm`,
  `ProbabilityTheory.IsRenormalizedZeroResolvent.tendsto_skew_div_atTop`,
  `ProbabilityTheory.IsRenormalizedZeroResolvent.tendsto_skew_div_abs_atBot`,
  `ProbabilityTheory.IsRenormalizedZeroResolvent.tendsto_symm_div_atTop`,
  `ProbabilityTheory.IsRenormalizedZeroResolvent.tendsto_symm_div_neg_atBot`,
  `ProbabilityTheory.IsRenormalizedZeroResolvent.tendsto_integral_abs_sub`.
- `ProbabilityTheory.isRenormalizedZeroResolvent_brownian`.

## References

- J. Bertoin, *Lévy Processes*, Cambridge Tracts in Mathematics **121**,
  Cambridge University Press, 1996.
- A. E. Kyprianou, *Fluctuations of Lévy Processes with Applications*, 2nd ed.,
  Universitext, Springer, 2014.
- K.-i. Sato, *Lévy Processes and Infinitely Divisible Distributions*,
  Cambridge Studies in Advanced Mathematics **68**, Cambridge University Press, 1999.
- H. Pantí, *On Lévy processes conditioned to avoid zero*,
  ALEA Lat. Am. J. Probab. Math. Stat. **14** (2017), 657–690.
-/

public section
noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology

namespace ProbabilityTheory

/-! ### Renormalized zero resolvent approximations and skewed profiles -/

section Definitions

/-- The $q$-resolvent difference $h_q(x) = r_q(0) - r_q(-x)$ approximating the renormalized zero
resolvent. -/
@[expose] def renormalizedResolventApprox (r : ℝ → ℝ → ℝ) (q x : ℝ) : ℝ :=
  r q 0 - r q (-x)

/-- Definitional unfolding of `ProbabilityTheory.renormalizedResolventApprox`. -/
theorem renormalizedResolventApprox_def (r : ℝ → ℝ → ℝ) (q x : ℝ) :
    renormalizedResolventApprox r q x = r q 0 - r q (-x) := rfl

/-- Vanishing of the $q$-resolvent approximation at $0$. -/
@[simp, grind =]
theorem renormalizedResolventApprox_zero (r : ℝ → ℝ → ℝ) (q : ℝ) :
    renormalizedResolventApprox r q 0 = 0 := by
  simp [renormalizedResolventApprox_def]

/-- The symmetrized renormalized zero resolvent $h^B(x) = h(x) + h(-x)$. -/
@[expose] def symmRenormalizedResolvent (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  h x + h (-x)

/-- Definitional unfolding of `ProbabilityTheory.symmRenormalizedResolvent`. -/
theorem symmRenormalizedResolvent_def (h : ℝ → ℝ) (x : ℝ) :
    symmRenormalizedResolvent h x = h x + h (-x) := rfl

/-- Evaluation of `symmRenormalizedResolvent` at $0$. -/
@[simp, grind =]
theorem symmRenormalizedResolvent_zero (h : ℝ → ℝ) :
    symmRenormalizedResolvent h 0 = 2 * h 0 := by
  simp [symmRenormalizedResolvent_def, two_mul]

/-- Even symmetry $h^B(-x) = h^B(x)$ of the symmetrized renormalized zero resolvent. -/
@[simp, grind =]
theorem symmRenormalizedResolvent_neg (h : ℝ → ℝ) (x : ℝ) :
    symmRenormalizedResolvent h (-x) = symmRenormalizedResolvent h x := by
  simp [symmRenormalizedResolvent_def, add_comm]

/-- Continuity of `symmRenormalizedResolvent h` when `h` is continuous. -/
@[fun_prop]
theorem continuous_symmRenormalizedResolvent {h : ℝ → ℝ} (hh : Continuous h) :
    Continuous (symmRenormalizedResolvent h) :=
  hh.add (hh.comp continuous_neg)

/-- The $\gamma$-skewed renormalized zero resolvent
$h^{(\gamma)}(x) = h(x) + \gamma \sigma_{\mathrm{inv}} x$ for $\gamma \in [-1, 1]$. -/
@[expose] def skewRenormalizedResolvent (h : ℝ → ℝ) (invVar γ x : ℝ) : ℝ :=
  h x + γ * invVar * x

/-- Definitional unfolding of `ProbabilityTheory.skewRenormalizedResolvent`. -/
theorem skewRenormalizedResolvent_def (h : ℝ → ℝ) (invVar γ x : ℝ) :
    skewRenormalizedResolvent h invVar γ x = h x + γ * invVar * x := rfl

/-- Evaluation of `skewRenormalizedResolvent` at $x = 0$. -/
@[simp, grind =]
theorem skewRenormalizedResolvent_zero (h : ℝ → ℝ) (invVar γ : ℝ) :
    skewRenormalizedResolvent h invVar γ 0 = h 0 := by
  simp [skewRenormalizedResolvent_def]

/-- Evaluation of `skewRenormalizedResolvent` at skew parameter $\gamma = 0$. -/
@[simp, grind =]
theorem skewRenormalizedResolvent_zero_param (h : ℝ → ℝ) (invVar x : ℝ) :
    skewRenormalizedResolvent h invVar 0 x = h x := by
  simp [skewRenormalizedResolvent_def]

/-- Evaluation of `skewRenormalizedResolvent` at skew parameter $\gamma = 1$. -/
@[simp]
theorem skewRenormalizedResolvent_one (h : ℝ → ℝ) (invVar x : ℝ) :
    skewRenormalizedResolvent h invVar 1 x = h x + invVar * x := by
  simp [skewRenormalizedResolvent_def]

/-- Evaluation of `skewRenormalizedResolvent` at skew parameter $\gamma = -1$. -/
@[simp]
theorem skewRenormalizedResolvent_neg_one (h : ℝ → ℝ) (invVar x : ℝ) :
    skewRenormalizedResolvent h invVar (-1) x = h x - invVar * x := by
  simp [skewRenormalizedResolvent_def, sub_eq_add_neg]

/-- Continuity of `skewRenormalizedResolvent h invVar γ` when `h` is continuous. -/
@[fun_prop]
theorem continuous_skewRenormalizedResolvent {h : ℝ → ℝ} (hh : Continuous h) (invVar γ : ℝ) :
    Continuous (skewRenormalizedResolvent h invVar γ) :=
  hh.add (continuous_const.mul continuous_id)

end Definitions

/-! ### Core axioms and consequences for renormalized zero resolvents -/

section CoreProperties

/-- A function $h : \mathbb{R} \to \mathbb{R}$ with asymptotic slope $\sigma_{\mathrm{inv}} \ge 0$
is the **renormalized zero resolvent** of a continuous resolvent density family $(r_q)_{q > 0}$ if
each $r_q$ is continuous, nonnegative, maximized at $0$, antitone in $q$ with $q r_q(0) \to 0$ as
$q \downarrow 0$, $h_q(x) = r_q(0) - r_q(-x) \to h(x)$ pointwise, $h$ is continuous and subadditive
with $h(0) = 0$ and $h_q \le h^B$, and $h(x)/|x| \to \sigma_{\mathrm{inv}}$ as $x \to \pm\infty$. -/
@[expose] def IsRenormalizedZeroResolvent (r : ℝ → ℝ → ℝ) (h : ℝ → ℝ) (invVar : ℝ) : Prop :=
  0 ≤ invVar ∧
  (∀ ⦃q : ℝ⦄, 0 < q → Continuous (r q) ∧ 0 < r q 0 ∧ ∀ x, 0 ≤ r q x ∧ r q x ≤ r q 0) ∧
  (∀ ⦃q₁ q₂ : ℝ⦄, 0 < q₁ → q₁ ≤ q₂ → ∀ x, r q₂ x ≤ r q₁ x) ∧
  Tendsto (fun q ↦ q * r q 0) (𝓝[>] 0) (𝓝 0) ∧
  (∀ x, Tendsto (fun q ↦ renormalizedResolventApprox r q x) (𝓝[>] 0) (𝓝 (h x))) ∧
  Continuous h ∧
  h 0 = 0 ∧
  (∀ x y, h (x + y) ≤ h x + h y) ∧
  (∀ ⦃q : ℝ⦄, 0 < q → ∀ x, renormalizedResolventApprox r q x ≤ symmRenormalizedResolvent h x) ∧
  Tendsto (fun x ↦ h x / |x|) atTop (𝓝 invVar) ∧
  Tendsto (fun x ↦ h x / |x|) atBot (𝓝 invVar)

/-- Characterization of `ProbabilityTheory.IsRenormalizedZeroResolvent`. -/
theorem isRenormalizedZeroResolvent_iff (r : ℝ → ℝ → ℝ) (h : ℝ → ℝ) (invVar : ℝ) :
    IsRenormalizedZeroResolvent r h invVar ↔
      0 ≤ invVar ∧
      (∀ ⦃q : ℝ⦄, 0 < q → Continuous (r q) ∧ 0 < r q 0 ∧ ∀ x, 0 ≤ r q x ∧ r q x ≤ r q 0) ∧
      (∀ ⦃q₁ q₂ : ℝ⦄, 0 < q₁ → q₁ ≤ q₂ → ∀ x, r q₂ x ≤ r q₁ x) ∧
      Tendsto (fun q ↦ q * r q 0) (𝓝[>] 0) (𝓝 0) ∧
      (∀ x, Tendsto (fun q ↦ renormalizedResolventApprox r q x) (𝓝[>] 0) (𝓝 (h x))) ∧
      Continuous h ∧
      h 0 = 0 ∧
      (∀ x y, h (x + y) ≤ h x + h y) ∧
      (∀ ⦃q : ℝ⦄, 0 < q → ∀ x, renormalizedResolventApprox r q x ≤ symmRenormalizedResolvent h x) ∧
      Tendsto (fun x ↦ h x / |x|) atTop (𝓝 invVar) ∧
      Tendsto (fun x ↦ h x / |x|) atBot (𝓝 invVar) := Iff.rfl

namespace IsRenormalizedZeroResolvent

variable {r : ℝ → ℝ → ℝ} {h : ℝ → ℝ} {invVar : ℝ}

/-- Nonnegativity of the asymptotic slope $\sigma_{\mathrm{inv}} \ge 0$. -/
theorem invVar_nonneg (hr : IsRenormalizedZeroResolvent r h invVar) : 0 ≤ invVar := hr.1

/-- Continuity of the $q$-resolvent density $r_q$ for $q > 0$. -/
theorem r_continuous (hr : IsRenormalizedZeroResolvent r h invVar) {q : ℝ} (hq : 0 < q) :
    Continuous (r q) := (hr.2.1 hq).1

/-- Strict positivity of $r_q(0)$ for $q > 0$. -/
theorem r_zero_pos (hr : IsRenormalizedZeroResolvent r h invVar) {q : ℝ} (hq : 0 < q) :
    0 < r q 0 := (hr.2.1 hq).2.1

/-- Nonnegativity of $r_q(x)$ for $q > 0$. -/
theorem r_nonneg (hr : IsRenormalizedZeroResolvent r h invVar) {q : ℝ} (hq : 0 < q) (x : ℝ) :
    0 ≤ r q x := ((hr.2.1 hq).2.2 x).1

/-- Global maximum bound $r_q(x) \le r_q(0)$ for $q > 0$. -/
theorem r_le_r_zero (hr : IsRenormalizedZeroResolvent r h invVar) {q : ℝ} (hq : 0 < q) (x : ℝ) :
    r q x ≤ r q 0 := ((hr.2.1 hq).2.2 x).2

/-- Monotonicity $r_{q_2}(x) \le r_{q_1}(x)$ for $0 < q_1 \le q_2$. -/
theorem r_anti (hr : IsRenormalizedZeroResolvent r h invVar) {q₁ q₂ : ℝ} (hq₁ : 0 < q₁)
    (hq : q₁ ≤ q₂) (x : ℝ) : r q₂ x ≤ r q₁ x :=
  hr.2.2.1 hq₁ hq x

/-- Asymptotic vanishing $\lim_{q \downarrow 0} q r_q(0) = 0$. -/
theorem tendsto_mul_r_zero (hr : IsRenormalizedZeroResolvent r h invVar) :
    Tendsto (fun q ↦ q * r q 0) (𝓝[>] 0) (𝓝 0) := hr.2.2.2.1

/-- Pointwise convergence $h_q(x) \to h(x)$ as $q \downarrow 0$. -/
theorem tendsto_approx (hr : IsRenormalizedZeroResolvent r h invVar) (x : ℝ) :
    Tendsto (fun q ↦ renormalizedResolventApprox r q x) (𝓝[>] 0) (𝓝 (h x)) := hr.2.2.2.2.1 x

/-- Continuity of the renormalized zero resolvent $h$. -/
theorem continuous (hr : IsRenormalizedZeroResolvent r h invVar) : Continuous h := hr.2.2.2.2.2.1

/-- Vanishing of the renormalized zero resolvent at $0$. -/
theorem map_zero (hr : IsRenormalizedZeroResolvent r h invVar) : h 0 = 0 := hr.2.2.2.2.2.2.1

/-- Subadditivity $h(x + y) \le h(x) + h(y)$ of the renormalized zero resolvent. -/
theorem subadditive (hr : IsRenormalizedZeroResolvent r h invVar) (x y : ℝ) :
    h (x + y) ≤ h x + h y := hr.2.2.2.2.2.2.2.1 x y

/-- Uniform upper bound $h_q(x) \le h^B(x)$ for $q > 0$. -/
theorem approx_le_symm (hr : IsRenormalizedZeroResolvent r h invVar) {q : ℝ} (hq : 0 < q) (x : ℝ) :
    renormalizedResolventApprox r q x ≤ symmRenormalizedResolvent h x := hr.2.2.2.2.2.2.2.2.1 hq x

/-- Right-tail asymptotic slope $\lim_{x \to +\infty} h(x)/|x| = \sigma_{\mathrm{inv}}$. -/
theorem tendsto_div_abs_atTop (hr : IsRenormalizedZeroResolvent r h invVar) :
    Tendsto (fun x ↦ h x / |x|) atTop (𝓝 invVar) :=
  hr.2.2.2.2.2.2.2.2.2.1

/-- Left-tail asymptotic slope $\lim_{x \to -\infty} h(x)/|x| = \sigma_{\mathrm{inv}}$. -/
theorem tendsto_div_abs_atBot (hr : IsRenormalizedZeroResolvent r h invVar) :
    Tendsto (fun x ↦ h x / |x|) atBot (𝓝 invVar) :=
  hr.2.2.2.2.2.2.2.2.2.2

/-- Nonnegativity of the resolvent approximation $h_q(x) = r_q(0) - r_q(-x)$ for $q > 0$. -/
theorem approx_nonneg (hr : IsRenormalizedZeroResolvent r h invVar) {q : ℝ} (hq : 0 < q) (x : ℝ) :
    0 ≤ renormalizedResolventApprox r q x :=
  sub_nonneg.mpr (hr.r_le_r_zero hq (-x))

/-- Nonnegativity of the renormalized zero resolvent $h(x) \ge 0$. -/
theorem nonneg (hr : IsRenormalizedZeroResolvent r h invVar) (x : ℝ) : 0 ≤ h x :=
  ge_of_tendsto (hr.tendsto_approx x) <| by
    filter_upwards [self_mem_nhdsWithin] with q (hq : 0 < q)
    exact hr.approx_nonneg hq x

/-- Nonnegativity of the symmetrized renormalized zero resolvent $h^B(x) \ge 0$. -/
theorem symm_nonneg (hr : IsRenormalizedZeroResolvent r h invVar) (x : ℝ) :
    0 ≤ symmRenormalizedResolvent h x :=
  add_nonneg (hr.nonneg x) (hr.nonneg (-x))

/-- Subadditivity difference bound $h(x) - h(y) \le h(x - y)$. -/
theorem sub_le (hr : IsRenormalizedZeroResolvent r h invVar) (x y : ℝ) : h x - h y ≤ h (x - y) := by
  have h1 := hr.subadditive y (x - y)
  rw [add_sub_cancel] at h1
  linarith

/-- Symmetric difference bound $|h(x) - h(y)| \le \max(h(x - y), h(y - x))$. -/
theorem abs_sub_le (hr : IsRenormalizedZeroResolvent r h invVar) (x y : ℝ) :
    |h x - h y| ≤ max (h (x - y)) (h (y - x)) :=
  abs_sub_le_iff.mpr ⟨(hr.sub_le x y).trans (le_max_left _ _),
    (hr.sub_le y x).trans (le_max_right _ _)⟩

/-- Difference bound $|h(x) - h(y)| \le h^B(x - y)$. -/
theorem abs_sub_le_symm (hr : IsRenormalizedZeroResolvent r h invVar) (x y : ℝ) :
    |h x - h y| ≤ symmRenormalizedResolvent h (x - y) := by
  refine (hr.abs_sub_le x y).trans (max_le ?_ ?_)
  · rw [symmRenormalizedResolvent_def]; linarith [hr.nonneg (-(x - y))]
  · rw [symmRenormalizedResolvent_def, neg_sub]; linarith [hr.nonneg (x - y)]

/-- Asymptotic slope of $h^{(\gamma)}(x)/x$ as $x \to +\infty$ equals
$(1 + \gamma)\sigma_{\mathrm{inv}}$. -/
theorem tendsto_skew_div_atTop (hr : IsRenormalizedZeroResolvent r h invVar) (γ : ℝ) :
    Tendsto (fun x ↦ skewRenormalizedResolvent h invVar γ x / x) atTop
      (𝓝 ((1 + γ) * invVar)) := by
  have h1 : Tendsto (fun x : ℝ ↦ h x / |x| + γ * invVar) atTop (𝓝 (invVar + γ * invVar)) :=
    hr.tendsto_div_abs_atTop.add tendsto_const_nhds
  rw [show (1 + γ) * invVar = invVar + γ * invVar by ring]
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [skewRenormalizedResolvent_def, abs_of_pos hx, add_div, mul_div_cancel_right₀ _ hx.ne']

/-- Asymptotic slope of $h^{(\gamma)}(x)/|x|$ as $x \to -\infty$ equals
$(1 - \gamma)\sigma_{\mathrm{inv}}$. -/
theorem tendsto_skew_div_abs_atBot (hr : IsRenormalizedZeroResolvent r h invVar) (γ : ℝ) :
    Tendsto (fun x ↦ skewRenormalizedResolvent h invVar γ x / |x|) atBot
      (𝓝 ((1 - γ) * invVar)) := by
  have h1 : Tendsto (fun x : ℝ ↦ h x / |x| - γ * invVar) atBot (𝓝 (invVar - γ * invVar)) :=
    hr.tendsto_div_abs_atBot.sub tendsto_const_nhds
  rw [show (1 - γ) * invVar = invVar - γ * invVar by ring]
  refine h1.congr' ?_
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
  rw [skewRenormalizedResolvent_def, abs_of_neg hx, add_div]
  have hterm : γ * invVar * x / (-x) = -(γ * invVar) := by
    have hx0 : x ≠ 0 := hx.ne
    field_simp [hx0]
  rw [hterm, sub_eq_add_neg]

/-- Asymptotic slope of $h^B(x)/x$ as $x \to +\infty$ equals $2\sigma_{\mathrm{inv}}$. -/
theorem tendsto_symm_div_atTop (hr : IsRenormalizedZeroResolvent r h invVar) :
    Tendsto (fun x ↦ symmRenormalizedResolvent h x / x) atTop (𝓝 (2 * invVar)) := by
  have hneg : Tendsto (fun x : ℝ ↦ h (-x) / |-x|) atTop (𝓝 invVar) :=
    hr.tendsto_div_abs_atBot.comp tendsto_neg_atTop_atBot
  have hsum : Tendsto (fun x : ℝ ↦ h x / |x| + h (-x) / |-x|) atTop (𝓝 (invVar + invVar)) :=
    hr.tendsto_div_abs_atTop.add hneg
  rw [two_mul]
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [symmRenormalizedResolvent_def, abs_neg, abs_of_pos hx, add_div]

/-- Asymptotic slope of $h^B(x)/(-x)$ as $x \to -\infty$ equals $2\sigma_{\mathrm{inv}}$. -/
theorem tendsto_symm_div_neg_atBot (hr : IsRenormalizedZeroResolvent r h invVar) :
    Tendsto (fun x ↦ symmRenormalizedResolvent h x / (-x)) atBot (𝓝 (2 * invVar)) := by
  have hpos : Tendsto (fun x : ℝ ↦ h (-x) / |-x|) atBot (𝓝 invVar) :=
    hr.tendsto_div_abs_atTop.comp tendsto_neg_atBot_atTop
  have hsum : Tendsto (fun x : ℝ ↦ h x / |x| + h (-x) / |-x|) atBot (𝓝 (invVar + invVar)) :=
    hr.tendsto_div_abs_atBot.add hpos
  rw [two_mul]
  refine hsum.congr' ?_
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
  rw [symmRenormalizedResolvent_def, abs_neg, abs_of_neg hx, add_div]

/-- $L^1(P)$ convergence $\lim_{q \downarrow 0} \int |h(Y) - h_q(Y)|\,dP = 0$ for any measurable
real random variable $Y$ with $h^B(Y) \in L^1(P)$. -/
theorem tendsto_integral_abs_sub (hr : IsRenormalizedZeroResolvent r h invVar)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} (hY : Measurable Y)
    (hint : Integrable (fun ω ↦ symmRenormalizedResolvent h (Y ω)) P) :
    Tendsto (fun q ↦ ∫ ω, |h (Y ω) - renormalizedResolventApprox r q (Y ω)| ∂P)
      (𝓝[>] 0) (𝓝 0) := by
  have hmain : Tendsto (fun q ↦ ∫ ω, |h (Y ω) - renormalizedResolventApprox r q (Y ω)| ∂P)
      (𝓝[>] 0) (𝓝 (∫ _ω : Ω, (0 : ℝ) ∂P)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun ω ↦ symmRenormalizedResolvent h (Y ω)) ?_ ?_ hint ?_
    · filter_upwards [self_mem_nhdsWithin] with q (hq : 0 < q)
      have hmeas_q : Measurable (fun ω ↦ renormalizedResolventApprox r q (Y ω)) :=
        measurable_const.sub ((hr.r_continuous hq).measurable.comp (measurable_neg.comp hY))
      exact ((hr.continuous.measurable.comp hY).sub hmeas_q).norm.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with q (hq : 0 < q)
      refine ae_of_all _ fun ω ↦ ?_
      rw [Real.norm_eq_abs, abs_abs, abs_le]
      have h0 : 0 ≤ renormalizedResolventApprox r q (Y ω) := hr.approx_nonneg hq (Y ω)
      have hle : renormalizedResolventApprox r q (Y ω) ≤ symmRenormalizedResolvent h (Y ω) :=
        hr.approx_le_symm hq (Y ω)
      have hh_le : h (Y ω) ≤ symmRenormalizedResolvent h (Y ω) := by
        rw [symmRenormalizedResolvent_def]; linarith [hr.nonneg (-Y ω)]
      constructor <;> linarith [hr.nonneg (Y ω)]
    · refine ae_of_all _ fun ω ↦ ?_
      have ht := ((tendsto_const_nhds (x := h (Y ω))).sub (hr.tendsto_approx (Y ω))).abs
      simpa [sub_self] using ht
  simpa using hmain

end IsRenormalizedZeroResolvent

end CoreProperties

/-! ### Standard Brownian motion resolvent witness -/

section BrownianWitness

/-- The $q$-resolvent density $r_q(x) = \frac{1}{\sqrt{2q}} e^{-\sqrt{2q}\,|x|}$ of standard
one-dimensional Brownian motion for $q > 0$. -/
@[expose] def brownianResolventDensity (q x : ℝ) : ℝ :=
  (1 / Real.sqrt (2 * q)) * Real.exp (-Real.sqrt (2 * q) * |x|)

/-- Definitional unfolding of `ProbabilityTheory.brownianResolventDensity`. -/
theorem brownianResolventDensity_def (q x : ℝ) :
    brownianResolventDensity q x =
      (1 / Real.sqrt (2 * q)) * Real.exp (-Real.sqrt (2 * q) * |x|) := rfl

private lemma one_sub_exp_neg_le {u : ℝ} : 1 - Real.exp (-u) ≤ u := by
  linarith [Real.add_one_le_exp (-u)]

private lemma brownian_approx_bound {q x : ℝ} (hq : 0 < q) :
    0 ≤ renormalizedResolventApprox brownianResolventDensity q x ∧
      renormalizedResolventApprox brownianResolventDensity q x ≤ |x| := by
  have h2q : 0 < Real.sqrt (2 * q) := Real.sqrt_pos.mpr (by positivity)
  have heq : renormalizedResolventApprox brownianResolventDensity q x =
      (1 - Real.exp (-Real.sqrt (2 * q) * |x|)) / Real.sqrt (2 * q) := by
    simp only [renormalizedResolventApprox_def, brownianResolventDensity_def, abs_zero, mul_zero,
      Real.exp_zero, mul_one, abs_neg]
    ring
  rw [heq]
  refine ⟨div_nonneg (sub_nonneg.mpr
      (Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg x]))) h2q.le, ?_⟩
  rw [div_le_iff₀ h2q]
  have h1 : 1 - Real.exp (-(Real.sqrt (2 * q) * |x|)) ≤ Real.sqrt (2 * q) * |x| :=
    one_sub_exp_neg_le
  rw [← neg_mul] at h1
  linarith [mul_comm (Real.sqrt (2 * q)) |x|]

private lemma tendsto_brownian_approx (x : ℝ) :
    Tendsto (fun q ↦ renormalizedResolventApprox brownianResolventDensity q x)
      (𝓝[>] 0) (𝓝 |x|) := by
  have hsq_tendsto : Tendsto (fun q : ℝ ↦ Real.sqrt (2 * q)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous fun q : ℝ ↦ Real.sqrt (2 * q) := by fun_prop
      exact tendsto_nhdsWithin_of_tendsto_nhds (by simpa using hc.tendsto 0)
    · filter_upwards [self_mem_nhdsWithin] with q (hq : 0 < q)
      exact Real.sqrt_pos.mpr (by positivity)
  have h1 : HasDerivAt (fun u : ℝ ↦ -u * |x|) (-|x|) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).neg.mul_const |x|)
  have h2 : HasDerivAt (fun u : ℝ ↦ Real.exp (-u * |x|)) (-|x|) 0 := by
    simpa using h1.exp
  have hderiv : HasDerivAt (fun u : ℝ ↦ -Real.exp (-u * |x|)) |x| 0 := by
    simpa [Pi.neg_def] using h2.neg
  have hslope : Tendsto (fun u : ℝ ↦ (1 - Real.exp (-u * |x|)) / u) (𝓝[>] 0) (𝓝 |x|) := by
    refine (hderiv.tendsto_slope_zero.mono_left
      (nhdsWithin_mono (0 : ℝ) fun _ hu ↦ ne_of_gt hu)).congr' ?_
    filter_upwards with u
    simp only [smul_eq_mul, zero_add, zero_mul, neg_zero, Real.exp_zero, sub_neg_eq_add]
    ring
  refine (hslope.comp hsq_tendsto).congr' ?_
  filter_upwards with q
  simp only [Function.comp_apply, renormalizedResolventApprox_def, brownianResolventDensity_def,
    abs_zero, mul_zero, Real.exp_zero, mul_one, abs_neg]
  ring

private lemma brownianResolventDensity_anti {q₁ q₂ : ℝ} (hq₁ : 0 < q₁) (hq : q₁ ≤ q₂) (x : ℝ) :
    brownianResolventDensity q₂ x ≤ brownianResolventDensity q₁ x := by
  have hs1 : 0 < Real.sqrt (2 * q₁) := Real.sqrt_pos.mpr (by positivity)
  have hsle : Real.sqrt (2 * q₁) ≤ Real.sqrt (2 * q₂) := Real.sqrt_le_sqrt (by linarith)
  rw [brownianResolventDensity_def, brownianResolventDensity_def]
  refine mul_le_mul (one_div_le_one_div_of_le hs1 hsle) ?_ (Real.exp_nonneg _) (by positivity)
  exact Real.exp_le_exp.mpr (by nlinarith [abs_nonneg x])

/-- Standard one-dimensional Brownian motion satisfies `IsRenormalizedZeroResolvent` with
resolvent density $r_q(x) = (2q)^{-1/2} \exp(-\sqrt{2q}\,|x|)$, renormalized zero resolvent
$h(x) = |x|$, and inverse variance $\sigma_{\mathrm{inv}} = 1$. -/
theorem isRenormalizedZeroResolvent_brownian :
    IsRenormalizedZeroResolvent brownianResolventDensity abs 1 := by
  refine ⟨zero_le_one, ?_, ?_, ?_, tendsto_brownian_approx, continuous_abs, abs_zero,
    abs_add_le, ?_, ?_, ?_⟩
  · intro q hq
    refine ⟨by unfold brownianResolventDensity; fun_prop, ?_, fun x ↦ ⟨?_, ?_⟩⟩
    · simp only [brownianResolventDensity_def, abs_zero, mul_zero, Real.exp_zero, mul_one]
      positivity
    · simp only [brownianResolventDensity_def]; positivity
    · simp only [brownianResolventDensity_def, abs_zero, mul_zero, Real.exp_zero, mul_one]
      exact mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg x, Real.sqrt_nonneg (2 * q)]))
  · intro q₁ q₂ hq₁ hq x
    exact brownianResolventDensity_anti hq₁ hq x
  · have hc : Continuous fun q : ℝ ↦ Real.sqrt (q / 2) := by fun_prop
    have ht : Tendsto (fun q : ℝ ↦ Real.sqrt (q / 2)) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds (by simpa using hc.tendsto 0)
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q (hq : 0 < q)
    simp only [brownianResolventDensity_def, abs_zero, mul_zero, Real.exp_zero, mul_one]
    have hs : Real.sqrt (2 * q) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hsq : Real.sqrt (2 * q) * Real.sqrt (q / 2) = q := by
      rw [← Real.sqrt_mul (by positivity), show 2 * q * (q / 2) = q ^ 2 by ring,
        Real.sqrt_sq hq.le]
    calc Real.sqrt (q / 2)
        = (Real.sqrt (2 * q) * Real.sqrt (q / 2)) * (1 / Real.sqrt (2 * q)) := by
          field_simp [hs]
      _ = q * (1 / Real.sqrt (2 * q)) := by rw [hsq]
  · intro q hq x
    have hb := (brownian_approx_bound hq (x := x)).2
    rw [symmRenormalizedResolvent_def, abs_neg]
    linarith [abs_nonneg x]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [abs_of_pos hx, div_self hx.ne']
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
    rw [abs_of_neg hx, div_self (neg_ne_zero.mpr hx.ne)]

end BrownianWitness

end ProbabilityTheory
