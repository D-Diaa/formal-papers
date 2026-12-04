/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Resolvent Spectral Multipliers and Heat-Kernel Finite-Part Prescriptions

This module provides foundational spectral multiplier functions in resolvent coordinates,
bounded continuous-functional-calculus operators associated with a self-adjoint resolvent
$R = L^{-1}$ on a complex Hilbert space, and minimal-subtraction heat-kernel finite-part
prescriptions:

## Main declarations

* `CStarAlgebra.shiftedInvRpow`, `CStarAlgebra.heatKernelFn`, `CStarAlgebra.rpowInvFn`:
  real spectral multiplier functions on $[0, \infty)$ representing $(\lambda + c)^{-s}$,
  $e^{-t\lambda}$, and $\lambda^{-p}$ in terms of the resolvent spectral coordinate
  $x = \lambda^{-1}$.
* `CStarAlgebra.shiftedResolventPower`, `CStarAlgebra.heatSemigroup`, `CStarAlgebra.invPower`,
  `CStarAlgebra.invPower_one_eq`: bounded functional-calculus operators $(L + c)^{-s}$,
  $e^{-tL}$, and $L^{-p}$ constructed via continuous functional calculus on a self-adjoint
  resolvent $R \in \mathcal{B}(H)$.
* `CStarAlgebra.FinitePartPrescription`, `CStarAlgebra.FinitePartPrescription.singularPart`,
  `CStarAlgebra.FinitePartPrescription.singularPart_eqOn`,
  `CStarAlgebra.minimalFinitePart`, `CStarAlgebra.finitePart`,
  `CStarAlgebra.finitePart_eq_of_tendsto`, `CStarAlgebra.finitePart_sub_of_same_singular`,
  `CStarAlgebra.FinitePartPrescription.trivial`, `CStarAlgebra.finitePart_trivial_of_tendsto`,
  `CStarAlgebra.exists_nontrivial_finitePartPrescription`: asymptotic finite-part subtraction
  schemes for small-$\tau$ heat-kernel expansions, scheme-shift invariance modulo local
  counterterms, and non-degenerate witnesses.
-/

public section

open Filter Set Topology
open scoped NNReal

namespace CStarAlgebra

/-! ### 1. Spectral Multiplier Functions in Resolvent Coordinates -/

/-- Spectral multiplier function $x \mapsto x^s (1 + c x)^{-s}$ on $[0, \infty)$ representing
$(\lambda + c)^{-s}$ in the resolvent coordinate $x = \lambda^{-1}$. -/
noncomputable def shiftedInvRpow (c s x : ℝ) : ℝ :=
  x ^ s * (1 + c * x) ^ (-s)

theorem shiftedInvRpow_def (c s x : ℝ) :
    shiftedInvRpow c s x = x ^ s * (1 + c * x) ^ (-s) := by
  unfold shiftedInvRpow
  rfl

@[simp]
theorem shiftedInvRpow_zero_left (s x : ℝ) :
    shiftedInvRpow 0 s x = x ^ s := by
  simp [shiftedInvRpow_def]

@[simp]
theorem shiftedInvRpow_zero_right (c s : ℝ) (hs : s ≠ 0) :
    shiftedInvRpow c s 0 = 0 := by
  simp [shiftedInvRpow_def, Real.zero_rpow hs]

/-- Resolvent inversion identity $\phi_{c,s}(\lambda^{-1}) = (\lambda + c)^{-s}$ for
$\lambda > 0$ and $c \ge 0$. -/
theorem shiftedInvRpow_inv_eq {lam c s : ℝ} (hlam : 0 < lam) (hc : 0 ≤ c) :
    shiftedInvRpow c s lam⁻¹ = (lam + c) ^ (-s) := by
  rw [shiftedInvRpow_def]
  have h1 : 1 + c * lam⁻¹ = (lam + c) * lam⁻¹ := by
    field_simp
  have hpos : 0 < lam + c := by linarith
  have hinv_s : lam⁻¹ ^ (-s) = lam ^ s := by
    rw [Real.inv_rpow hlam.le, Real.rpow_neg hlam.le, inv_inv]
  rw [h1, Real.mul_rpow hpos.le (inv_nonneg.mpr hlam.le), Real.inv_rpow hlam.le, hinv_s]
  have hne : lam ^ s ≠ 0 := (Real.rpow_pos_of_pos hlam s).ne'
  field_simp

/-- Nonnegativity $\phi_{c,s}(x) \ge 0$ for $c \ge 0$ and $x \ge 0$. -/
theorem shiftedInvRpow_nonneg {c s x : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x) :
    0 ≤ shiftedInvRpow c s x := by
  rw [shiftedInvRpow_def]
  exact mul_nonneg (Real.rpow_nonneg hx s) (Real.rpow_nonneg (by positivity) (-s))

/-- Monotonicity bound $\phi_{c,s}(x) \le x^s$ for $c \ge 0$, $s \ge 0$, and $x \ge 0$. -/
theorem shiftedInvRpow_le_rpow {c s x : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s) (hx : 0 ≤ x) :
    shiftedInvRpow c s x ≤ x ^ s := by
  rw [shiftedInvRpow_def]
  have hge : 1 ≤ 1 + c * x := by nlinarith
  have hle : (1 + c * x) ^ (-s) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hge (by linarith)
  exact mul_le_of_le_one_right (Real.rpow_nonneg hx s) hle

/-- Spectral-gap upper bound $\phi_{c,s}(x) \le (\lambda_0 + c)^{-s}$ for $\lambda_0 > 0$,
$c \ge 0$, $s > 0$, and $0 \le x \le \lambda_0^{-1}$. -/
theorem shiftedInvRpow_le_gap {lam₀ c s x : ℝ}
    (hlam₀ : 0 < lam₀) (hc : 0 ≤ c) (hs : 0 < s) (hx0 : 0 ≤ x) (hx : x ≤ lam₀⁻¹) :
    shiftedInvRpow c s x ≤ (lam₀ + c) ^ (-s) := by
  rcases eq_or_lt_of_le hx0 with rfl | hxpos
  · rw [shiftedInvRpow_zero_right c s hs.ne']
    exact Real.rpow_nonneg (by linarith) (-s)
  · have hinv_ge : lam₀ ≤ x⁻¹ := (le_inv_comm₀ hlam₀ hxpos).mpr hx
    have h1 : x = (x⁻¹)⁻¹ := (inv_inv x).symm
    rw [h1, shiftedInvRpow_inv_eq (inv_pos.mpr hxpos) hc]
    exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)

/-- Continuity of $x \mapsto \phi_{c,s}(x)$ on $[0, \infty)$ for $c \ge 0$ and $s \ge 0$. -/
theorem continuousOn_shiftedInvRpow {c s : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s) :
    ContinuousOn (shiftedInvRpow c s) (Ici 0) := by
  unfold shiftedInvRpow
  refine (continuous_id.rpow_const fun _ ↦ Or.inr hs).continuousOn.mul ?_
  refine ContinuousOn.rpow_const ?_ fun x hx ↦ Or.inl ?_
  · fun_prop
  · have hx0 : 0 ≤ x := hx
    have hmul : 0 ≤ c * x := mul_nonneg hc hx0
    linarith

/-- Spectral heat-kernel function $x \mapsto e^{-t/x}$ (extended by $0$ at $x = 0$) representing
$e^{-t\lambda}$ in the resolvent coordinate $x = \lambda^{-1}$. -/
noncomputable def heatKernelFn (t x : ℝ) : ℝ :=
  if x = 0 then 0 else Real.exp (-t / x)

theorem heatKernelFn_def (t x : ℝ) :
    heatKernelFn t x = if x = 0 then 0 else Real.exp (-t / x) := by
  unfold heatKernelFn
  rfl

@[simp]
theorem heatKernelFn_zero (t : ℝ) : heatKernelFn t 0 = 0 := by
  simp [heatKernelFn_def]

/-- Characterization $\kappa_t(x) = e^{-t/x}$ away from $x = 0$. -/
theorem heatKernelFn_of_ne_zero (t : ℝ) {x : ℝ} (hx : x ≠ 0) :
    heatKernelFn t x = Real.exp (-t / x) := by
  simp [heatKernelFn_def, hx]

/-- Resolvent inversion identity $\kappa_t(\lambda^{-1}) = e^{-t\lambda}$ for
$\lambda \ne 0$. -/
theorem heatKernelFn_inv_eq (t : ℝ) {lam : ℝ} (hlam : lam ≠ 0) :
    heatKernelFn t lam⁻¹ = Real.exp (-t * lam) := by
  rw [heatKernelFn_of_ne_zero t (inv_ne_zero hlam), div_inv_eq_mul]

/-- Nonnegativity $\kappa_t(x) \ge 0$ for all $t, x \in \mathbb{R}$. -/
theorem heatKernelFn_nonneg (t x : ℝ) : 0 ≤ heatKernelFn t x := by
  rw [heatKernelFn_def]
  split_ifs
  · exact le_rfl
  · exact Real.exp_nonneg _

/-- Spectral-gap bound $\kappa_t(x) \le e^{-t\lambda_0}$ for $\lambda_0 > 0$, $t \ge 0$,
and $0 \le x \le \lambda_0^{-1}$. -/
theorem heatKernelFn_le_exp_gap {lam₀ t x : ℝ}
    (hlam₀ : 0 < lam₀) (ht : 0 ≤ t) (hx0 : 0 ≤ x) (hx : x ≤ lam₀⁻¹) :
    heatKernelFn t x ≤ Real.exp (-t * lam₀) := by
  rcases eq_or_lt_of_le hx0 with rfl | hxpos
  · rw [heatKernelFn_zero]
    exact Real.exp_nonneg _
  · rw [heatKernelFn_of_ne_zero t hxpos.ne']
    have hinv_ge : lam₀ ≤ x⁻¹ := (le_inv_comm₀ hlam₀ hxpos).mpr hx
    refine Real.exp_le_exp.mpr ?_
    rw [div_eq_mul_inv]
    nlinarith

/-- Continuity of $x \mapsto \kappa_t(x)$ on $[0, \infty)$ for $t > 0$. -/
theorem continuousOn_heatKernelFn {t : ℝ} (ht : 0 < t) :
    ContinuousOn (heatKernelFn t) (Ici 0) := by
  intro x hx
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · have hlim_inv : Tendsto (fun y : ℝ ↦ y⁻¹) (𝓝[>] (0 : ℝ)) atTop :=
      tendsto_inv_nhdsGT_zero
    have hlim_mul : Tendsto (fun y : ℝ ↦ -t * y⁻¹) (𝓝[>] (0 : ℝ)) atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr ht) hlim_inv
    have hlim_exp : Tendsto (fun y : ℝ ↦ Real.exp (-t * y⁻¹)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hlim_mul
    have hlim_Ioi : ContinuousWithinAt (heatKernelFn t) (Ioi (0 : ℝ)) 0 := by
      rw [ContinuousWithinAt, heatKernelFn_zero]
      refine hlim_exp.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
      rw [heatKernelFn_of_ne_zero t hy.ne', div_eq_mul_inv]
    exact continuousWithinAt_Ioi_iff_Ici.mp hlim_Ioi
  · have hcont : ContinuousAt (fun y : ℝ ↦ Real.exp (-t / y)) x := by
      refine Real.continuous_exp.continuousAt.comp ?_
      exact continuousAt_const.div continuousAt_id hxpos.ne'
    have heq : (fun y : ℝ ↦ Real.exp (-t / y)) =ᶠ[𝓝 x] heatKernelFn t := by
      filter_upwards [Ioi_mem_nhds hxpos] with y (hy : 0 < y)
      exact (heatKernelFn_of_ne_zero t hy.ne').symm
    exact (hcont.congr_of_eventuallyEq heq.symm).continuousWithinAt

/-- Spectral power function $x \mapsto x^p$ representing $\lambda^{-p}$ in the resolvent
coordinate $x = \lambda^{-1}$. -/
noncomputable def rpowInvFn (p x : ℝ) : ℝ :=
  x ^ p

theorem rpowInvFn_def (p x : ℝ) : rpowInvFn p x = x ^ p := by
  unfold rpowInvFn
  rfl

@[simp]
theorem rpowInvFn_zero (p : ℝ) (hp : p ≠ 0) : rpowInvFn p 0 = 0 := by
  simp [rpowInvFn_def, Real.zero_rpow hp]

/-- Resolvent inversion identity $\psi_p(\lambda^{-1}) = \lambda^{-p}$ for $\lambda > 0$. -/
theorem rpowInvFn_inv_eq (p : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    rpowInvFn p lam⁻¹ = lam ^ (-p) := by
  rw [rpowInvFn_def, Real.inv_rpow hlam.le, Real.rpow_neg hlam.le]

/-- Continuity of $x \mapsto \psi_p(x)$ on $[0, \infty)$ for $p \ge 0$. -/
theorem continuousOn_rpowInvFn {p : ℝ} (hp : 0 ≤ p) :
    ContinuousOn (rpowInvFn p) (Ici 0) := by
  unfold rpowInvFn
  exact (continuous_id.rpow_const fun _ ↦ Or.inr hp).continuousOn

/-! ### 2. Bounded Functional-Calculus Resolvent Operators -/

section Operators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Shifted resolvent power $(L + c)^{-s}$ defined via continuous functional calculus on
the resolvent $R = L^{-1}$. -/
noncomputable def shiftedResolventPower (R : H →L[ℂ] H) (c s : ℝ) : H →L[ℂ] H :=
  cfc (p := IsSelfAdjoint) (shiftedInvRpow c s) R

theorem shiftedResolventPower_def (R : H →L[ℂ] H) (c s : ℝ) :
    shiftedResolventPower R c s = cfc (p := IsSelfAdjoint) (shiftedInvRpow c s) R := by
  unfold shiftedResolventPower
  rfl

/-- Heat semigroup $e^{-t L}$ defined via continuous functional calculus on $R = L^{-1}$. -/
noncomputable def heatSemigroup (R : H →L[ℂ] H) (t : ℝ) : H →L[ℂ] H :=
  cfc (p := IsSelfAdjoint) (heatKernelFn t) R

theorem heatSemigroup_def (R : H →L[ℂ] H) (t : ℝ) :
    heatSemigroup R t = cfc (p := IsSelfAdjoint) (heatKernelFn t) R := by
  unfold heatSemigroup
  rfl

/-- Negative fractional power $L^{-p}$ defined via continuous functional calculus on
$R = L^{-1}$. -/
noncomputable def invPower (R : H →L[ℂ] H) (p : ℝ) : H →L[ℂ] H :=
  cfc (p := IsSelfAdjoint) (rpowInvFn p) R

theorem invPower_def (R : H →L[ℂ] H) (p : ℝ) :
    invPower R p = cfc (p := IsSelfAdjoint) (rpowInvFn p) R := by
  unfold invPower
  rfl

/-- At unit exponent $p = 1$, $L^{-1} = R$ for every self-adjoint operator $R$. -/
theorem invPower_one_eq {R : H →L[ℂ] H} (hR : IsSelfAdjoint R) :
    invPower R 1 = R := by
  rw [invPower_def]
  have heq : EqOn (rpowInvFn 1) id (spectrum ℝ R) := by
    intro x _
    rw [rpowInvFn_def, Real.rpow_one, id_eq]
  rw [cfc_congr heq, cfc_id ℝ R]

end Operators

/-! ### 3. Heat-Kernel Finite-Part Prescriptions -/

/-- A heat-kernel finite-part prescription $\mathcal{R}$ specified by finitely supported power-law
counterterm coefficients $a_\beta$ indexed by positive divergent exponents $\beta \in (0, \infty)$,
a logarithmic counterterm coefficient $a_{\log}$ at reference scale $\mu > 0$, and a finite local
counterterm $C_{\mathcal{R}}^{\mathrm{loc}}$. -/
@[ext]
structure FinitePartPrescription where
  /-- Finitely supported power-law counterterm coefficients $a_\beta$ on $(0, \infty)$. -/
  powerCoeffs : Set.Ioi (0 : ℝ) →₀ ℝ
  /-- Logarithmic counterterm coefficient $a_{\log}$. -/
  logCoeff : ℝ
  /-- Positive reference scale $\mu > 0$ inside $\log(\mu^2 \tau)$. -/
  refScale : ℝ
  /-- Positivity of the reference scale $\mu$. -/
  refScale_pos : 0 < refScale
  /-- Finite local counterterm $C_{\mathcal{R}}^{\mathrm{loc}}$. -/
  localCounterterm : ℝ

/-- Singular counterterm subtraction function
$S_{\mathcal{R}}(\tau) = \sum_{\beta \in \mathrm{supp}(a)} a_\beta \tau^{-\beta}
+ a_{\log} \log(\mu^2 \tau)$ for $\tau > 0$. -/
noncomputable def FinitePartPrescription.singularPart (R : FinitePartPrescription) (τ : ℝ) : ℝ :=
  R.powerCoeffs.sum (fun β a ↦ a * τ ^ (-(β : ℝ))) + R.logCoeff * Real.log (R.refScale ^ 2 * τ)

theorem FinitePartPrescription.singularPart_def (R : FinitePartPrescription) (τ : ℝ) :
    R.singularPart τ =
      R.powerCoeffs.sum (fun β a ↦ a * τ ^ (-(β : ℝ))) +
        R.logCoeff * Real.log (R.refScale ^ 2 * τ) := by
  unfold singularPart
  rfl

/-- Two finite-part prescriptions with matching power-law counterterms, matching logarithmic
coefficient, and matching reference scales whenever $a_{\log} \ne 0$ have identical singular
subtraction functions on $(0, \infty)$. -/
theorem FinitePartPrescription.singularPart_eqOn {R₁ R₂ : FinitePartPrescription}
    (hpow : R₁.powerCoeffs = R₂.powerCoeffs) (hlog : R₁.logCoeff = R₂.logCoeff)
    (href : R₁.logCoeff ≠ 0 → R₁.refScale = R₂.refScale) :
    EqOn R₁.singularPart R₂.singularPart (Ioi 0) := by
  intro τ _
  rw [singularPart_def, singularPart_def, hpow, hlog]
  by_cases h0 : R₂.logCoeff = 0
  · simp [h0]
  · have h1 : R₁.logCoeff ≠ 0 := hlog ▸ h0
    rw [href h1]

/-- Minimal heat-kernel finite part
$\mathrm{FP}_{\min, \tau \to 0^+} f(\tau) = \lim_{\tau \to 0^+}
\bigl[f(\tau) - S_{\mathcal{R}}(\tau)\bigr]$. -/
noncomputable def minimalFinitePart (R : FinitePartPrescription) (f : ℝ → ℝ) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) fun τ ↦ f τ - R.singularPart τ

theorem minimalFinitePart_def (R : FinitePartPrescription) (f : ℝ → ℝ) :
    minimalFinitePart R f = limUnder (𝓝[>] (0 : ℝ)) fun τ ↦ f τ - R.singularPart τ := by
  unfold minimalFinitePart
  rfl

/-- Renormalized finite part $\mathrm{FP}_{\mathcal{R}, \tau \to 0^+} f(\tau)
= \mathrm{FP}_{\min, \tau \to 0^+} f(\tau) + C_{\mathcal{R}}^{\mathrm{loc}}$. -/
noncomputable def finitePart (R : FinitePartPrescription) (f : ℝ → ℝ) : ℝ :=
  minimalFinitePart R f + R.localCounterterm

theorem finitePart_def (R : FinitePartPrescription) (f : ℝ → ℝ) :
    finitePart R f = minimalFinitePart R f + R.localCounterterm := by
  unfold finitePart
  rfl

/-- When the subtracted family $f(\tau) - S_{\mathcal{R}}(\tau)$ converges to $L$ as
$\tau \to 0^+$, the renormalized finite part equals $L + C_{\mathcal{R}}^{\mathrm{loc}}$. -/
theorem finitePart_eq_of_tendsto {R : FinitePartPrescription} {f : ℝ → ℝ} {L : ℝ}
    (hL : Tendsto (fun τ ↦ f τ - R.singularPart τ) (𝓝[>] (0 : ℝ)) (𝓝 L)) :
    finitePart R f = L + R.localCounterterm := by
  rw [finitePart_def, minimalFinitePart_def, hL.limUnder_eq]

/-- Scheme-shift invariance: if two finite-part prescriptions $\mathcal{R}_1, \mathcal{R}_2$
have identical singular subtraction functions on $(0, \infty)$ and
$\lim_{\tau \to 0^+} (f(\tau) - S_{\mathcal{R}_1}(\tau))$ exists in $\mathbb{R}$, then
$\mathrm{FP}_{\mathcal{R}_2}(f) - \mathrm{FP}_{\mathcal{R}_1}(f)
= C_{\mathcal{R}_2}^{\mathrm{loc}} - C_{\mathcal{R}_1}^{\mathrm{loc}}$. -/
theorem finitePart_sub_of_same_singular {R₁ R₂ : FinitePartPrescription}
    (hsing : EqOn R₁.singularPart R₂.singularPart (Ioi 0)) {f : ℝ → ℝ}
    (hconv : ∃ L : ℝ, Tendsto (fun τ ↦ f τ - R₁.singularPart τ) (𝓝[>] (0 : ℝ)) (𝓝 L)) :
    finitePart R₂ f - finitePart R₁ f = R₂.localCounterterm - R₁.localCounterterm := by
  rcases hconv with ⟨L, hL₁⟩
  have hL₂ : Tendsto (fun τ ↦ f τ - R₂.singularPart τ) (𝓝[>] (0 : ℝ)) (𝓝 L) := by
    refine hL₁.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    rw [hsing hτ]
  rw [finitePart_eq_of_tendsto hL₂, finitePart_eq_of_tendsto hL₁]
  ring

/-- The trivial finite-part prescription with zero power-law counterterms, zero logarithmic
counterterm, unit reference scale, and zero local counterterm. -/
def FinitePartPrescription.trivial : FinitePartPrescription where
  powerCoeffs := 0
  logCoeff := 0
  refScale := 1
  refScale_pos := zero_lt_one
  localCounterterm := 0

@[simp]
theorem FinitePartPrescription.trivial_powerCoeffs :
    FinitePartPrescription.trivial.powerCoeffs = 0 := by
  unfold FinitePartPrescription.trivial
  rfl

@[simp]
theorem FinitePartPrescription.trivial_logCoeff :
    FinitePartPrescription.trivial.logCoeff = 0 := by
  unfold FinitePartPrescription.trivial
  rfl

@[simp]
theorem FinitePartPrescription.trivial_refScale :
    FinitePartPrescription.trivial.refScale = 1 := by
  unfold FinitePartPrescription.trivial
  rfl

@[simp]
theorem FinitePartPrescription.trivial_localCounterterm :
    FinitePartPrescription.trivial.localCounterterm = 0 := by
  unfold FinitePartPrescription.trivial
  rfl

@[simp]
theorem FinitePartPrescription.singularPart_trivial (τ : ℝ) :
    FinitePartPrescription.trivial.singularPart τ = 0 := by
  rw [singularPart_def, trivial_powerCoeffs, trivial_logCoeff, Finsupp.sum_zero_index, zero_mul,
    add_zero]

/-- Under the trivial prescription, a function with limit $L$ as $\tau \to 0^+$ has finite
part $L$. -/
theorem finitePart_trivial_of_tendsto {f : ℝ → ℝ} {L : ℝ}
    (hL : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 L)) :
    finitePart FinitePartPrescription.trivial f = L := by
  have hsub : Tendsto (fun τ ↦ f τ - FinitePartPrescription.trivial.singularPart τ)
      (𝓝[>] (0 : ℝ)) (𝓝 L) := by
    simpa only [FinitePartPrescription.singularPart_trivial, sub_zero] using hL
  rw [finitePart_eq_of_tendsto hsub, FinitePartPrescription.trivial_localCounterterm, add_zero]

/-- Non-degeneracy witness: there exists a finite-part prescription with nonempty power-law
counterterm support, nonzero logarithmic counterterm, and nonzero local counterterm. -/
theorem exists_nontrivial_finitePartPrescription :
    ∃ R : FinitePartPrescription,
      R.powerCoeffs.support.Nonempty ∧ R.logCoeff ≠ 0 ∧ R.localCounterterm ≠ 0 := by
  refine ⟨{
    powerCoeffs :=
      Finsupp.single ⟨1 / 2, by norm_num⟩ (1 / 2) + Finsupp.single ⟨1, zero_lt_one⟩ 1
    logCoeff := 1
    refScale := 2
    refScale_pos := by norm_num
    localCounterterm := 1
  }, ⟨⟨1, zero_lt_one⟩, ?_⟩, one_ne_zero, one_ne_zero⟩
  have hne : (⟨1 / 2, by norm_num⟩ : Set.Ioi (0 : ℝ)) ≠ ⟨1, zero_lt_one⟩ := by
    intro h
    have hval := congrArg Subtype.val h
    norm_num at hval
  rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_of_ne (Ne.symm hne),
    Finsupp.single_eq_same, zero_add]
  exact one_ne_zero

end CStarAlgebra
