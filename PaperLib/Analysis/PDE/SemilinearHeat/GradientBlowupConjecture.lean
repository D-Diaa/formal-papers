/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Scale-Critical Gradient Semilinear Heat Equations and Blow-Up Profile Conjecture

This module formalizes classical Dirichlet initial-boundary value solutions, finite-time
$W^{1,\infty}$ blow-up, scale-critical parabolic dilation invariance ($q = \frac{2p}{p + 1}$), the
exact logarithmically corrected blow-up profile ODE, and Van Tien Nguyen's open blow-up profile
conjecture (*Physica D* 339, 2016, pp. 49–62) for the one-dimensional gradient-perturbed semilinear
heat equation
$$\partial_t u(x, t) = \partial_{xx} u(x, t) + |u(x, t)|^{p - 1} u(x, t) +
  \beta\,|\partial_x u(x, t)|^q$$
on bounded open intervals $(L_-, L_+) \subset \mathbb{R}$.

## Main definitions

* `SemilinearHeat.criticalGradientExponent`: the scale-critical gradient exponent
  $q_{\mathrm{crit}}(p) = \frac{2p}{p + 1} \in (1, 2)$ for $p > 1$.
* `SemilinearHeat.IsClassicalGradientHeatSolution`: classical Dirichlet solution predicate on
  $[L_-, L_+] \times [0, T)$.
* `SemilinearHeat.HasFiniteTimeW1InftyBlowup`: finite-time $W^{1,\infty}(L_-, L_+)$ blow-up
  predicate at horizon $T > 0$.
* `SemilinearHeat.gradientHeatParabolicRescale`: parabolic dilation
  $u_\lambda(\xi, \tau) = \lambda^{2 / (p - 1)} u(\lambda \xi, \lambda^2 \tau)$.
* `SemilinearHeat.gradientHeatProfile`: the logarithmically corrected blow-up profile
  $\bar{f}_{p, b}(z) = (p - 1 + b z^2)^{-1 / (p - 1)}$.
* `SemilinearHeat.HasLogCorrectedBlowupProfile`,
  `SemilinearHeat.GradientSemilinearHeatProfileConjectureAt`,
  `SemilinearHeat.GradientSemilinearHeatProfileConjecture`: canonical open blow-up profile
  conjecture `Prop` predicates.

## Main results

* `SemilinearHeat.criticalGradientExponent_mem_Ioo`,
  `SemilinearHeat.isClassicalGradientHeatSolution_zero`,
  `SemilinearHeat.IsClassicalGradientHeatSolution.parabolicRescale`: exponent bounds, zero
  solution, and parabolic dilation invariance at $q = \frac{2p}{p + 1}$.
* `SemilinearHeat.hasDerivAt_gradientHeatProfile`, `SemilinearHeat.gradientHeatProfile_ode`,
  `SemilinearHeat.eq_gradientHeatProfile_of_ode`: exact profile derivative, profile ODE identity
  $-\frac{1}{2} z \bar{f}'(z) - \frac{1}{p - 1} \bar{f}(z) + \bar{f}(z)^p = 0$, and converse ODE
  uniqueness on $(0, \infty)$.
* `SemilinearHeat.HasLogCorrectedBlowupProfile.tendsto_origin_rate`,
  `SemilinearHeat.HasLogCorrectedBlowupProfile.tendsto_origin_atTop`,
  `SemilinearHeat.not_hasLogCorrectedBlowupProfile_zero`: unconditional origin blow-up rate and
  exclusion of the zero solution.

## References

* Van Tien Nguyen, *Numerical analysis of the rescaling method for parabolic problems with blow-up
  in finite time*, Physica D 339 (2016), 49–62, Conjecture 6.

## Tags

semilinear heat equation, gradient term, blow-up profile, parabolic scaling, open conjecture
-/

public section

noncomputable section

namespace SemilinearHeat

open Filter Real Set Topology
open scoped ContDiff

/-! ### Section 1: Scale-Critical Exponent, Classical Solutions, and Parabolic Dilation -/

section ClassicalSolutions

/-- The scale-critical gradient exponent $q_{\mathrm{crit}}(p) = \frac{2p}{p + 1}$ making
$\partial_t u = \partial_{xx} u + |u|^{p - 1} u + \beta |\partial_x u|^q$ invariant under the
parabolic scaling $u_\lambda(\xi, \tau) = \lambda^{2 / (p - 1)} u(\lambda \xi, \lambda^2 \tau)$. -/
@[expose]
def criticalGradientExponent (p : ℝ) : ℝ :=
  2 * p / (p + 1)

theorem criticalGradientExponent_def (p : ℝ) :
    criticalGradientExponent p = 2 * p / (p + 1) := rfl

@[simp, grind =]
theorem criticalGradientExponent_apply (p : ℝ) :
    criticalGradientExponent p = 2 * p / (p + 1) := rfl

/-- For $p > 1$, the critical gradient exponent lies strictly in $(1, 2)$. -/
theorem criticalGradientExponent_mem_Ioo {p : ℝ} (hp : 1 < p) :
    criticalGradientExponent p ∈ Ioo 1 2 := by
  have hp1 : 0 < p + 1 := by linarith
  rw [criticalGradientExponent_apply, mem_Ioo, one_lt_div hp1, div_lt_iff₀ hp1]
  exact ⟨by linarith, by linarith⟩

/-- Classical Dirichlet initial-boundary value solution of the gradient-perturbed semilinear heat
equation $\partial_t u = \partial_{xx} u + |u|^{p - 1} u + \beta |\partial_x u|^q$ on
$[L_-, L_+] \times [0, T)$ (jointly continuous on $[L_-, L_+] \times [0, T)$ with slicewise time
differentiability and spatial $C^2$ regularity on $(L_-, L_+) \times (0, T)$). -/
@[expose]
def IsClassicalGradientHeatSolution (L_min L_max T p q β : ℝ)
    (u₀ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  L_min < L_max ∧ 0 < T ∧
    ContinuousOn (Function.uncurry u) (Icc L_min L_max ×ˢ Ico 0 T) ∧
    (∀ x ∈ Icc L_min L_max, u x 0 = u₀ x) ∧
    (∀ t ∈ Ico 0 T, u L_min t = 0 ∧ u L_max t = 0) ∧
    ∀ x ∈ Ioo L_min L_max, ∀ t ∈ Ioo 0 T,
      DifferentiableAt ℝ (fun s ↦ u x s) t ∧
      ContDiffAt ℝ 2 (fun y ↦ u y t) x ∧
      deriv (fun s ↦ u x s) t =
        deriv (deriv (fun y ↦ u y t)) x + |u x t| ^ (p - 1) * u x t +
          β * |deriv (fun y ↦ u y t) x| ^ q

theorem isClassicalGradientHeatSolution_def (L_min L_max T p q β : ℝ)
    (u₀ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    IsClassicalGradientHeatSolution L_min L_max T p q β u₀ u =
      (L_min < L_max ∧ 0 < T ∧
        ContinuousOn (Function.uncurry u) (Icc L_min L_max ×ˢ Ico 0 T) ∧
        (∀ x ∈ Icc L_min L_max, u x 0 = u₀ x) ∧
        (∀ t ∈ Ico 0 T, u L_min t = 0 ∧ u L_max t = 0) ∧
        ∀ x ∈ Ioo L_min L_max, ∀ t ∈ Ioo 0 T,
          DifferentiableAt ℝ (fun s ↦ u x s) t ∧
          ContDiffAt ℝ 2 (fun y ↦ u y t) x ∧
          deriv (fun s ↦ u x s) t =
            deriv (deriv (fun y ↦ u y t)) x + |u x t| ^ (p - 1) * u x t +
              β * |deriv (fun y ↦ u y t) x| ^ q) := rfl

theorem isClassicalGradientHeatSolution_iff {L_min L_max T p q β : ℝ}
    {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} :
    IsClassicalGradientHeatSolution L_min L_max T p q β u₀ u ↔
      L_min < L_max ∧ 0 < T ∧
        ContinuousOn (Function.uncurry u) (Icc L_min L_max ×ˢ Ico 0 T) ∧
        (∀ x ∈ Icc L_min L_max, u x 0 = u₀ x) ∧
        (∀ t ∈ Ico 0 T, u L_min t = 0 ∧ u L_max t = 0) ∧
        ∀ x ∈ Ioo L_min L_max, ∀ t ∈ Ioo 0 T,
          DifferentiableAt ℝ (fun s ↦ u x s) t ∧
          ContDiffAt ℝ 2 (fun y ↦ u y t) x ∧
          deriv (fun s ↦ u x s) t =
            deriv (deriv (fun y ↦ u y t)) x + |u x t| ^ (p - 1) * u x t +
              β * |deriv (fun y ↦ u y t) x| ^ q := Iff.rfl

/-- The identically-zero function is a classical Dirichlet solution on $[L_-, L_+] \times [0, T)$
whenever $L_- < L_+$, $T > 0$, and $q > 0$. -/
theorem isClassicalGradientHeatSolution_zero {L_min L_max T p q β : ℝ}
    (hL : L_min < L_max) (hT : 0 < T) (hq : 0 < q) :
    IsClassicalGradientHeatSolution L_min L_max T p q β (fun _ ↦ 0) (fun _ _ ↦ 0) := by
  refine ⟨hL, hT, continuous_const.continuousOn, fun _ _ ↦ rfl, fun _ _ ↦ ⟨rfl, rfl⟩,
    fun x _ t _ ↦ ⟨differentiableAt_const 0, contDiffAt_const, ?_⟩⟩
  simp [Real.zero_rpow hq.ne']

/-- Finite-time $W^{1,\infty}(L_-, L_+)$ blow-up at time $T$:
$\lim_{t \to T^-} \sup_{x \in (L_-, L_+)} (|u(x, t)| + |\partial_x u(x, t)|) = +\infty$,
formulated without unguarded suprema via arbitrary threshold exceedance near $T^-$. -/
@[expose]
def HasFiniteTimeW1InftyBlowup (L_min L_max T : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ M : ℝ, ∃ δ > 0, ∀ t ∈ Ioo (T - δ) T, ∃ x ∈ Ioo L_min L_max,
    M ≤ |u x t| + |deriv (fun y ↦ u y t) x|

theorem hasFiniteTimeW1InftyBlowup_def (L_min L_max T : ℝ) (u : ℝ → ℝ → ℝ) :
    HasFiniteTimeW1InftyBlowup L_min L_max T u =
      (∀ M : ℝ, ∃ δ > 0, ∀ t ∈ Ioo (T - δ) T, ∃ x ∈ Ioo L_min L_max,
        M ≤ |u x t| + |deriv (fun y ↦ u y t) x|) := rfl

theorem hasFiniteTimeW1InftyBlowup_iff {L_min L_max T : ℝ} {u : ℝ → ℝ → ℝ} :
    HasFiniteTimeW1InftyBlowup L_min L_max T u ↔
      ∀ M : ℝ, ∃ δ > 0, ∀ t ∈ Ioo (T - δ) T, ∃ x ∈ Ioo L_min L_max,
        M ≤ |u x t| + |deriv (fun y ↦ u y t) x| := Iff.rfl

/-- Parabolic scaling transformation
$u_\lambda(\xi, \tau) = \lambda^{2 / (p - 1)} u(\lambda \xi, \lambda^2 \tau)$. -/
@[expose]
def gradientHeatParabolicRescale (p lam : ℝ) (u : ℝ → ℝ → ℝ) (ξ τ : ℝ) : ℝ :=
  lam ^ (2 / (p - 1)) * u (lam * ξ) (lam ^ 2 * τ)

theorem gradientHeatParabolicRescale_def (p lam : ℝ) (u : ℝ → ℝ → ℝ) :
    gradientHeatParabolicRescale p lam u =
      fun ξ τ ↦ lam ^ (2 / (p - 1)) * u (lam * ξ) (lam ^ 2 * τ) := rfl

@[simp, grind =]
theorem gradientHeatParabolicRescale_apply (p lam : ℝ) (u : ℝ → ℝ → ℝ) (ξ τ : ℝ) :
    gradientHeatParabolicRescale p lam u ξ τ =
      lam ^ (2 / (p - 1)) * u (lam * ξ) (lam ^ 2 * τ) := rfl

/-- Scale invariance of classical Dirichlet solutions of the critical gradient semilinear heat
equation ($q = \frac{2p}{p + 1}$) under parabolic dilation by $\lambda > 0$. -/
theorem IsClassicalGradientHeatSolution.parabolicRescale
    {L_min L_max T p β lam : ℝ} {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsClassicalGradientHeatSolution L_min L_max T p (criticalGradientExponent p) β u₀ u)
    (hp : 1 < p) (hlam : 0 < lam) :
    IsClassicalGradientHeatSolution (lam⁻¹ * L_min) (lam⁻¹ * L_max) (lam⁻¹ ^ 2 * T) p
      (criticalGradientExponent p) β
      (fun ξ ↦ lam ^ (2 / (p - 1)) * u₀ (lam * ξ))
      (gradientHeatParabolicRescale p lam u) := by
  obtain ⟨hL, hT, hcont, hinit, hbc, hpde⟩ := hu
  have hlam_inv : 0 < lam⁻¹ := inv_pos.mpr hlam
  have hlam2 : 0 < lam ^ 2 := sq_pos_of_pos hlam
  have hp1_ne : p - 1 ≠ 0 := sub_ne_zero.mpr hp.ne'
  have hp_add_pos : 0 < p + 1 := by linarith
  -- Step 1: Map the rescaled spacetime domain into the original domain.
  have hmap : MapsTo (fun z : ℝ × ℝ ↦ (lam * z.1, lam ^ 2 * z.2))
      (Icc (lam⁻¹ * L_min) (lam⁻¹ * L_max) ×ˢ Ico 0 (lam⁻¹ ^ 2 * T))
      (Icc L_min L_max ×ˢ Ico 0 T) := by
    rintro ⟨ξ, τ⟩ ⟨⟨hξ1, hξ2⟩, ⟨hτ1, hτ2⟩⟩
    refine ⟨⟨?_, ?_⟩, ⟨mul_nonneg hlam2.le hτ1, ?_⟩⟩
    · have := mul_le_mul_of_nonneg_left hξ1 hlam.le
      rwa [← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul] at this
    · have := mul_le_mul_of_nonneg_left hξ2 hlam.le
      rwa [← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul] at this
    · have := mul_lt_mul_of_pos_left hτ2 hlam2
      rwa [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hlam.ne', one_pow, one_mul] at this
  -- Step 2: Verify continuity, initial trace, and Dirichlet boundary conditions.
  refine ⟨mul_lt_mul_of_pos_left hL hlam_inv, mul_pos (sq_pos_of_pos hlam_inv) hT, ?_, ?_, ?_, ?_⟩
  · have hcomp : ContinuousOn (fun z : ℝ × ℝ ↦ u (lam * z.1) (lam ^ 2 * z.2))
        (Icc (lam⁻¹ * L_min) (lam⁻¹ * L_max) ×ˢ Ico 0 (lam⁻¹ ^ 2 * T)) :=
      hcont.comp ((continuous_const.mul continuous_fst).prodMk
        (continuous_const.mul continuous_snd)).continuousOn hmap
    exact continuousOn_const.mul hcomp
  · intro ξ hξ
    have hξ' : lam * ξ ∈ Icc L_min L_max :=
      (hmap (x := (ξ, 0)) ⟨hξ, ⟨le_rfl, mul_pos (sq_pos_of_pos hlam_inv) hT⟩⟩).1
    simp [gradientHeatParabolicRescale_apply, hinit (lam * ξ) hξ']
  · intro τ hτ
    have hτ' : lam ^ 2 * τ ∈ Ico 0 T :=
      (hmap (x := (lam⁻¹ * L_min, τ)) ⟨⟨le_rfl, (mul_lt_mul_of_pos_left hL hlam_inv).le⟩, hτ⟩).2
    simp only [gradientHeatParabolicRescale_apply, ← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul,
      (hbc _ hτ').1, (hbc _ hτ').2, mul_zero, and_self]
  -- Step 3: Compute time and first/second spatial derivatives at interior points.
  · intro ξ hξ τ hτ
    have hξ' : lam * ξ ∈ Ioo L_min L_max := by
      refine ⟨?_, ?_⟩
      · have := mul_lt_mul_of_pos_left hξ.1 hlam
        rwa [← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul] at this
      · have := mul_lt_mul_of_pos_left hξ.2 hlam
        rwa [← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul] at this
    have hτ' : lam ^ 2 * τ ∈ Ioo 0 T := by
      refine ⟨mul_pos hlam2 hτ.1, ?_⟩
      have := mul_lt_mul_of_pos_left hτ.2 hlam2
      rwa [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hlam.ne', one_pow, one_mul] at this
    obtain ⟨hdt, hdx2, heq⟩ := hpde (lam * ξ) hξ' (lam ^ 2 * τ) hτ'
    set c : ℝ := lam ^ (2 / (p - 1))
    have hc_pos : 0 < c := Real.rpow_pos_of_pos hlam _
    have hdt_res : HasDerivAt (fun s ↦ gradientHeatParabolicRescale p lam u ξ s)
        (c * (deriv (fun s ↦ u (lam * ξ) s) (lam ^ 2 * τ) * lam ^ 2)) τ := by
      have h1 : HasDerivAt (fun s : ℝ ↦ lam ^ 2 * s) (lam ^ 2) τ := by
        simpa using (hasDerivAt_id τ).const_mul (lam ^ 2)
      exact (hdt.hasDerivAt.comp τ h1).const_mul c
    have hdx2_res :
        ContDiffAt ℝ 2 (fun y ↦ gradientHeatParabolicRescale p lam u y τ) ξ :=
      contDiffAt_const.mul (hdx2.comp ξ (contDiffAt_const.mul contDiffAt_id))
    have hd1_eq : ∀ z, DifferentiableAt ℝ (fun y ↦ u y (lam ^ 2 * τ)) (lam * z) →
        deriv (fun y ↦ gradientHeatParabolicRescale p lam u y τ) z =
          c * lam * deriv (fun y ↦ u y (lam ^ 2 * τ)) (lam * z) := by
      intro z hdz
      have h1 : HasDerivAt (fun y : ℝ ↦ lam * y) lam z := by
        simpa using (hasDerivAt_id z).const_mul lam
      have h2 : HasDerivAt (fun y ↦ gradientHeatParabolicRescale p lam u y τ)
          (c * (deriv (fun y ↦ u y (lam ^ 2 * τ)) (lam * z) * lam)) z :=
        (hdz.hasDerivAt.comp z h1).const_mul c
      rw [h2.deriv]; ring
    have hev_diff : ∀ᶠ z in 𝓝 ξ, DifferentiableAt ℝ (fun y ↦ u y (lam ^ 2 * τ)) (lam * z) := by
      have hnhds : ∀ᶠ w in 𝓝 (lam * ξ), DifferentiableAt ℝ (fun y ↦ u y (lam ^ 2 * τ)) w :=
        (hdx2.eventually (by decide)).mono fun w hw ↦ hw.differentiableAt (by decide)
      exact ((continuous_const.mul continuous_id).continuousAt).eventually hnhds
    have hd1_ξ : deriv (fun y ↦ gradientHeatParabolicRescale p lam u y τ) ξ =
        c * lam * deriv (fun y ↦ u y (lam ^ 2 * τ)) (lam * ξ) :=
      hd1_eq ξ (hdx2.differentiableAt (by decide))
    have hd2_ξ : deriv (deriv (fun y ↦ gradientHeatParabolicRescale p lam u y τ)) ξ =
        c * lam ^ 2 * deriv (deriv (fun y ↦ u y (lam ^ 2 * τ))) (lam * ξ) := by
      have hcongr : deriv (fun y ↦ gradientHeatParabolicRescale p lam u y τ) =ᶠ[𝓝 ξ]
          fun z ↦ c * lam * deriv (fun y ↦ u y (lam ^ 2 * τ)) (lam * z) :=
        hev_diff.mono hd1_eq
      rw [hcongr.deriv_eq]
      have hd_inner : DifferentiableAt ℝ (deriv (fun y ↦ u y (lam ^ 2 * τ))) (lam * ξ) :=
        (hdx2.derivWithin (m := 1) (by decide)).differentiableAt one_ne_zero
      have h1 : HasDerivAt (fun z : ℝ ↦ lam * z) lam ξ := by
        simpa using (hasDerivAt_id ξ).const_mul lam
      have h2 : HasDerivAt (fun z ↦ c * lam * deriv (fun y ↦ u y (lam ^ 2 * τ)) (lam * z))
          (c * lam * (deriv (deriv (fun y ↦ u y (lam ^ 2 * τ))) (lam * ξ) * lam)) ξ :=
        (hd_inner.hasDerivAt.comp ξ h1).const_mul (c * lam)
      rw [h2.deriv]
      ring
    -- Step 4: Verify PDE scale invariance at the critical gradient exponent.
    refine ⟨hdt_res.differentiableAt, hdx2_res, ?_⟩
    rw [hdt_res.deriv, hd2_ξ, hd1_ξ]
    have hpow_c : c * lam ^ 2 = lam ^ (2 * p / (p - 1)) := by
      dsimp [c]
      rw [← Real.rpow_natCast lam 2, ← Real.rpow_add hlam]
      congr 1; push_cast; field_simp [hp1_ne]; ring
    have hpow_u : |gradientHeatParabolicRescale p lam u ξ τ| ^ (p - 1) *
          gradientHeatParabolicRescale p lam u ξ τ =
        lam ^ (2 * p / (p - 1)) *
          (|u (lam * ξ) (lam ^ 2 * τ)| ^ (p - 1) * u (lam * ξ) (lam ^ 2 * τ)) := by
      simp only [gradientHeatParabolicRescale_apply]
      rw [abs_mul, abs_of_pos hc_pos, Real.mul_rpow hc_pos.le (abs_nonneg _)]
      have hc_p1 : c ^ (p - 1) * c = lam ^ (2 * p / (p - 1)) := by
        dsimp [c]
        rw [← Real.rpow_mul hlam.le, ← Real.rpow_add hlam]
        congr 1; field_simp [hp1_ne]; ring
      calc
        c ^ (p - 1) * |u (lam * ξ) (lam ^ 2 * τ)| ^ (p - 1) * (c * u (lam * ξ) (lam ^ 2 * τ))
            = (c ^ (p - 1) * c) *
                (|u (lam * ξ) (lam ^ 2 * τ)| ^ (p - 1) * u (lam * ξ) (lam ^ 2 * τ)) := by ring
        _ = lam ^ (2 * p / (p - 1)) *
              (|u (lam * ξ) (lam ^ 2 * τ)| ^ (p - 1) * u (lam * ξ) (lam ^ 2 * τ)) := by
              rw [hc_p1]
    have hpow_ux : |c * lam * deriv (fun y ↦ u y (lam ^ 2 * τ)) (lam * ξ)| ^
          criticalGradientExponent p =
        lam ^ (2 * p / (p - 1)) *
          |deriv (fun y ↦ u y (lam ^ 2 * τ)) (lam * ξ)| ^ criticalGradientExponent p := by
      rw [abs_mul, abs_mul, abs_of_pos hc_pos, abs_of_pos hlam,
        Real.mul_rpow (mul_pos hc_pos hlam).le (abs_nonneg _)]
      congr 1
      dsimp [c, criticalGradientExponent]
      rw [← Real.rpow_add_one hlam.ne', ← Real.rpow_mul hlam.le]
      congr 1; field_simp [hp1_ne, hp_add_pos.ne']; ring
    rw [hpow_u, hpow_ux]
    calc
      c * (deriv (fun s ↦ u (lam * ξ) s) (lam ^ 2 * τ) * lam ^ 2)
          = (c * lam ^ 2) * deriv (fun s ↦ u (lam * ξ) s) (lam ^ 2 * τ) := by ring
      _ = lam ^ (2 * p / (p - 1)) *
            (deriv (deriv (fun y ↦ u y (lam ^ 2 * τ))) (lam * ξ) +
              |u (lam * ξ) (lam ^ 2 * τ)| ^ (p - 1) * u (lam * ξ) (lam ^ 2 * τ) +
              β * |deriv (fun y ↦ u y (lam ^ 2 * τ)) (lam * ξ)| ^
                criticalGradientExponent p) := by rw [hpow_c, heq]
      _ = c * lam ^ 2 * deriv (deriv (fun y ↦ u y (lam ^ 2 * τ))) (lam * ξ) +
            lam ^ (2 * p / (p - 1)) *
              (|u (lam * ξ) (lam ^ 2 * τ)| ^ (p - 1) * u (lam * ξ) (lam ^ 2 * τ)) +
            β * (lam ^ (2 * p / (p - 1)) *
              |deriv (fun y ↦ u y (lam ^ 2 * τ)) (lam * ξ)| ^ criticalGradientExponent p) := by
            rw [hpow_c]; ring

end ClassicalSolutions

/-! ### Section 2: Logarithmically Corrected Blow-Up Profile and Profile ODE -/

section ProfileODE

/-- The logarithmically corrected blow-up profile
$\bar{f}_{p, b}(z) = (p - 1 + b z^2)^{-1 / (p - 1)}$. -/
@[expose]
def gradientHeatProfile (p b z : ℝ) : ℝ :=
  (p - 1 + b * z ^ 2) ^ (-(1 / (p - 1)))

theorem gradientHeatProfile_def (p b z : ℝ) :
    gradientHeatProfile p b z = (p - 1 + b * z ^ 2) ^ (-(1 / (p - 1))) := rfl

@[simp, grind =]
theorem gradientHeatProfile_apply (p b z : ℝ) :
    gradientHeatProfile p b z = (p - 1 + b * z ^ 2) ^ (-(1 / (p - 1))) := rfl

/-- Even symmetry $\bar{f}_{p, b}(-z) = \bar{f}_{p, b}(z)$. -/
theorem gradientHeatProfile_neg (p b z : ℝ) :
    gradientHeatProfile p b (-z) = gradientHeatProfile p b z := by
  simp [gradientHeatProfile_apply]

/-- Value at the origin $\bar{f}_{p, b}(0) = (p - 1)^{-1 / (p - 1)}$. -/
theorem gradientHeatProfile_zero (p b : ℝ) :
    gradientHeatProfile p b 0 = (p - 1) ^ (-(1 / (p - 1))) := by
  simp [gradientHeatProfile_apply]

/-- Strict positivity of the profile $\bar{f}_{p, b}(z) > 0$ for $p > 1$ and $b \ge 0$. -/
theorem gradientHeatProfile_pos {p b : ℝ} (hp : 1 < p) (hb : 0 ≤ b) (z : ℝ) :
    0 < gradientHeatProfile p b z := by
  apply Real.rpow_pos_of_pos
  have : 0 ≤ b * z ^ 2 := mul_nonneg hb (sq_nonneg z)
  linarith

/-- Exact Fréchet/scalar derivative of $\bar{f}_{p, b}$ on $\mathbb{R}$. -/
theorem hasDerivAt_gradientHeatProfile {p b : ℝ} (hp : 1 < p) (hb : 0 ≤ b) (z : ℝ) :
    HasDerivAt (gradientHeatProfile p b)
      (-(2 * b * z / (p - 1)) * (p - 1 + b * z ^ 2) ^ (-p / (p - 1))) z := by
  have hg_pos : 0 < p - 1 + b * z ^ 2 := by
    have : 0 ≤ b * z ^ 2 := mul_nonneg hb (sq_nonneg z)
    linarith
  have hp1_ne : p - 1 ≠ 0 := sub_ne_zero.mpr hp.ne'
  have hg_deriv : HasDerivAt (fun w : ℝ ↦ p - 1 + b * w ^ 2) (b * (2 * z)) z := by
    simpa using ((hasDerivAt_pow 2 z).const_mul b).const_add (p - 1)
  have hrpow := hg_deriv.rpow_const (p := -(1 / (p - 1))) (Or.inl hg_pos.ne')
  refine hrpow.congr_deriv ?_
  have hexp : -(1 / (p - 1)) - 1 = -p / (p - 1) := by field_simp [hp1_ne]; ring
  rw [hexp]
  ring

/-- Smoothness ($C^\infty$) of $\bar{f}_{p, b}$ on $\mathbb{R}$ for $p > 1$ and $b \ge 0$. -/
theorem contDiff_gradientHeatProfile {p b : ℝ} (hp : 1 < p) (hb : 0 ≤ b) :
    ContDiff ℝ ∞ (gradientHeatProfile p b) := by
  have hg : ContDiff ℝ ∞ (fun z : ℝ ↦ p - 1 + b * z ^ 2) :=
    contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2))
  refine hg.rpow contDiff_const fun z ↦ ?_
  have : 0 ≤ b * z ^ 2 := mul_nonneg hb (sq_nonneg z)
  linarith

/-- The profile $\bar{f}_{p, b}$ satisfies the asymptotic profile differential equation
$-\frac{1}{2} z \bar{f}_{p, b}'(z) - \frac{1}{p - 1} \bar{f}_{p, b}(z) +
  \bar{f}_{p, b}(z)^p = 0$ for all $z \in \mathbb{R}$. -/
theorem gradientHeatProfile_ode {p b : ℝ} (hp : 1 < p) (hb : 0 ≤ b) (z : ℝ) :
    -(1 / 2 : ℝ) * z * deriv (gradientHeatProfile p b) z -
        1 / (p - 1) * gradientHeatProfile p b z +
        gradientHeatProfile p b z ^ p = 0 := by
  have hg_pos : 0 < p - 1 + b * z ^ 2 := by
    have : 0 ≤ b * z ^ 2 := mul_nonneg hb (sq_nonneg z)
    linarith
  have hp1_ne : p - 1 ≠ 0 := sub_ne_zero.mpr hp.ne'
  rw [(hasDerivAt_gradientHeatProfile hp hb z).deriv, gradientHeatProfile_apply]
  have hfp : ((p - 1 + b * z ^ 2) ^ (-(1 / (p - 1)))) ^ p =
      (p - 1 + b * z ^ 2) ^ (-p / (p - 1)) := by
    rw [← Real.rpow_mul hg_pos.le]
    congr 1; ring
  have hf1 : (p - 1 + b * z ^ 2) ^ (-(1 / (p - 1))) =
      (p - 1 + b * z ^ 2) * (p - 1 + b * z ^ 2) ^ (-p / (p - 1)) := by
    rw [← Real.rpow_one_add' hg_pos.le]
    · congr 1; field_simp [hp1_ne]; ring
    · have : 1 + -p / (p - 1) = -(1 / (p - 1)) := by field_simp [hp1_ne]; ring
      rw [this]
      exact neg_ne_zero.mpr (one_div_ne_zero hp1_ne)
  rw [hfp, hf1]
  field_simp [hp1_ne]
  ring

/-- Converse uniqueness of the profile ODE on $(0, \infty)$: every positive differentiable
solution $v : \mathbb{R} \to \mathbb{R}$ of $-\frac{1}{2} z v'(z) - \frac{1}{p - 1} v(z) +
v(z)^p = 0$ satisfies $v(0) = (p - 1)^{-1 / (p - 1)}$ and $v(z) = (p - 1 + c z^2)^{-1 / (p - 1)}$
for all $z > 0$ (where $c = v(1)^{1 - p} - (p - 1)$), hence $v(z) = \bar{f}_{p, b}(z)$ whenever
$c = b$. -/
theorem eq_gradientHeatProfile_of_ode {p : ℝ} (hp : 1 < p) {v : ℝ → ℝ}
    (hv_pos : ∀ z, 0 < v z) (hv_diff : Differentiable ℝ v)
    (hode : ∀ z, -(1 / 2 : ℝ) * z * deriv v z - 1 / (p - 1) * v z + v z ^ p = 0) :
    v 0 = (p - 1) ^ (-(1 / (p - 1))) ∧
      ∃ c : ℝ, ∀ z > 0, v z ^ (1 - p) = p - 1 + c * z ^ 2 := by
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp
  have hp1_ne : p - 1 ≠ 0 := hp1_pos.ne'
  refine ⟨?_, ?_⟩
  · have h0 := hode 0
    simp only [mul_zero, zero_mul, zero_sub] at h0
    have hv0_pos : 0 < v 0 := hv_pos 0
    have hvp : v 0 ^ p = v 0 ^ (p - 1) * v 0 := by
      rw [← Real.rpow_add_one hv0_pos.ne', sub_add_cancel]
    have heq : v 0 ^ (p - 1) = (p - 1)⁻¹ := by
      have : (v 0 ^ (p - 1) - (p - 1)⁻¹) * v 0 = 0 := by
        rw [sub_mul, ← hvp, inv_eq_one_div]; linarith
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · exact absurd h hv0_pos.ne'
    calc
      v 0 = (v 0 ^ (p - 1)) ^ (1 / (p - 1)) := by
        rw [← Real.rpow_mul hv0_pos.le, mul_one_div_cancel hp1_ne, Real.rpow_one]
      _ = ((p - 1)⁻¹) ^ (1 / (p - 1)) := by rw [heq]
      _ = (p - 1) ^ (-(1 / (p - 1))) := by
        rw [Real.inv_rpow hp1_pos.le, Real.rpow_neg hp1_pos.le]
  · let w : ℝ → ℝ := fun z ↦ (v z ^ (1 - p) - (p - 1)) / z ^ 2
    have hw_deriv : ∀ z ∈ Ioi (0 : ℝ), HasDerivAt w 0 z := by
      intro z hz
      have hz_pos : 0 < z := hz
      have hvz_pos : 0 < v z := hv_pos z
      have hd_vpow : HasDerivAt (fun y ↦ v y ^ (1 - p))
          ((1 - p) * v z ^ (-p) * deriv v z) z := by
        have h1 := (hv_diff z).hasDerivAt.rpow_const (p := 1 - p) (Or.inl hvz_pos.ne')
        refine h1.congr_deriv ?_
        rw [show (1 - p - 1 : ℝ) = -p by ring]
        ring
      have hd_sq : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * z) z := by
        simpa using hasDerivAt_pow 2 z
      have hd_quot := (hd_vpow.sub_const (p - 1)).div hd_sq (pow_ne_zero 2 hz_pos.ne')
      refine hd_quot.congr_deriv ?_
      have hode_z := hode z
      have hv_rel : v z * v z ^ (-p) = v z ^ (1 - p) := by
        rw [mul_comm, ← Real.rpow_add_one hvz_pos.ne']
        congr 1; ring
      have hvp_rel : v z ^ p * v z ^ (-p) = 1 := by
        rw [← Real.rpow_add hvz_pos, add_neg_cancel, Real.rpow_zero]
      have hdv_eq : (1 - p) * v z ^ (-p) * deriv v z =
          2 * z⁻¹ * (v z ^ (1 - p) - (p - 1)) := by
        have hlin : z * deriv v z = 2 * v z ^ p - 2 * (1 / (p - 1) * v z) :=
          by linear_combination -2 * hode_z
        calc
          (1 - p) * v z ^ (-p) * deriv v z
              = z⁻¹ * ((1 - p) * v z ^ (-p) * (z * deriv v z)) := by
                field_simp [hz_pos.ne']
          _ = z⁻¹ * ((1 - p) * v z ^ (-p) * (2 * v z ^ p - 2 * (1 / (p - 1) * v z))) := by
                rw [hlin]
          _ = z⁻¹ * (2 * (1 - p) * (v z ^ p * v z ^ (-p)) -
                2 * ((1 - p) * (1 / (p - 1))) * (v z * v z ^ (-p))) := by ring
          _ = 2 * z⁻¹ * (v z ^ (1 - p) - (p - 1)) := by
                rw [hvp_rel, hv_rel]
                have hdiv : (1 - p) * (1 / (p - 1)) = -1 := by field_simp [hp1_ne]; ring
                rw [hdiv]; ring
      rw [hdv_eq]
      field_simp [hz_pos.ne']
      ring
    refine ⟨w 1, fun z hz ↦ ?_⟩
    have hw_const : w z = w 1 :=
      (convex_Ioi (0 : ℝ)).is_const_of_fderivWithin_eq_zero
        (fun y hy ↦ (hw_deriv y hy).differentiableAt.differentiableWithinAt)
        (fun y hy ↦ by
          rw [fderivWithin_eq_fderiv (uniqueDiffOn_Ioi 0 y hy)
            (hw_deriv y hy).differentiableAt]
          exact (hw_deriv y hy).hasFDerivAt.fderiv.trans (by ext; simp))
        hz (mem_Ioi.mpr one_pos)
    have hz_ne : z ≠ 0 := hz.ne'
    have h2 : v z ^ (1 - p) - (p - 1) = w 1 * z ^ 2 :=
      (div_eq_iff (pow_ne_zero 2 hz_ne)).mp hw_const
    linarith

end ProfileODE

/-! ### Section 3: Canonical Open Blow-Up Profile Conjecture and Consequences -/

section OpenConjecture

/-- Uniform convergence on compact similarity windows $|z| < K$ of the rescaled solution
$(T - t)^{1 / (p - 1)} u(z \sqrt{(T - t) |\log(T - t)|}, t)$ to $\bar{f}_{p, b}(z)$ as
$t \to T^-$. -/
@[expose]
def HasLogCorrectedBlowupProfile (p b T : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ K > 0, ∀ ε > 0, ∃ δ > 0, ∀ t ∈ Ioo (T - δ) T, ∀ z ∈ Ioo (-K) K,
    |(T - t) ^ (1 / (p - 1)) * u (z * √((T - t) * |Real.log (T - t)|)) t -
      gradientHeatProfile p b z| < ε

theorem hasLogCorrectedBlowupProfile_def (p b T : ℝ) (u : ℝ → ℝ → ℝ) :
    HasLogCorrectedBlowupProfile p b T u =
      (∀ K > 0, ∀ ε > 0, ∃ δ > 0, ∀ t ∈ Ioo (T - δ) T, ∀ z ∈ Ioo (-K) K,
        |(T - t) ^ (1 / (p - 1)) * u (z * √((T - t) * |Real.log (T - t)|)) t -
          gradientHeatProfile p b z| < ε) := rfl

theorem hasLogCorrectedBlowupProfile_iff {p b T : ℝ} {u : ℝ → ℝ → ℝ} :
    HasLogCorrectedBlowupProfile p b T u ↔
      ∀ K > 0, ∀ ε > 0, ∃ δ > 0, ∀ t ∈ Ioo (T - δ) T, ∀ z ∈ Ioo (-K) K,
        |(T - t) ^ (1 / (p - 1)) * u (z * √((T - t) * |Real.log (T - t)|)) t -
          gradientHeatProfile p b z| < ε := Iff.rfl

/-- Parameterized open blow-up profile conjecture at $(p, \beta)$ (Van Tien Nguyen, *Numerical
analysis of the rescaling method for parabolic problems with blow-up in finite time*, Physica D
339, 2016, pp. 49–62, Conjecture 6): the critical gradient semilinear heat equation on $(-1, 1)$
(to which any symmetric interval $(-L, L)$ reduces via parabolic scaling) with
$q = \frac{2p}{p + 1}$ admits a finite-time $W^{1,\infty}$-blowing-up classical Dirichlet
solution whose blow-up profile is $\bar{f}_{p, b}(z) = (p - 1 + b z^2)^{-1 / (p - 1)}$ for some
$b > 0$ (satisfying $b = \frac{(p - 1)^2}{4p}$ when $\beta = 0$). -/
@[expose]
def GradientSemilinearHeatProfileConjectureAt (p β : ℝ) : Prop :=
  ∃ b > 0, (β = 0 → b = (p - 1) ^ 2 / (4 * p)) ∧
    ∃ T > 0, ∃ u₀ : ℝ → ℝ, ∃ u : ℝ → ℝ → ℝ,
      IsClassicalGradientHeatSolution (-1) 1 T p (criticalGradientExponent p) β u₀ u ∧
      HasFiniteTimeW1InftyBlowup (-1) 1 T u ∧
      HasLogCorrectedBlowupProfile p b T u

theorem gradientSemilinearHeatProfileConjectureAt_def (p β : ℝ) :
    GradientSemilinearHeatProfileConjectureAt p β =
      (∃ b > 0, (β = 0 → b = (p - 1) ^ 2 / (4 * p)) ∧
        ∃ T > 0, ∃ u₀ : ℝ → ℝ, ∃ u : ℝ → ℝ → ℝ,
          IsClassicalGradientHeatSolution (-1) 1 T p (criticalGradientExponent p) β u₀ u ∧
          HasFiniteTimeW1InftyBlowup (-1) 1 T u ∧
          HasLogCorrectedBlowupProfile p b T u) := rfl

theorem gradientSemilinearHeatProfileConjectureAt_iff {p β : ℝ} :
    GradientSemilinearHeatProfileConjectureAt p β ↔
      ∃ b > 0, (β = 0 → b = (p - 1) ^ 2 / (4 * p)) ∧
        ∃ T > 0, ∃ u₀ : ℝ → ℝ, ∃ u : ℝ → ℝ → ℝ,
          IsClassicalGradientHeatSolution (-1) 1 T p (criticalGradientExponent p) β u₀ u ∧
          HasFiniteTimeW1InftyBlowup (-1) 1 T u ∧
          HasLogCorrectedBlowupProfile p b T u := Iff.rfl

/-- Global open blow-up profile conjecture for the scale-critical gradient semilinear heat
equation across all superlinear powers $p > 1$ and gradient couplings $\beta \in \mathbb{R}$
(Van Tien Nguyen, *Physica D* 339, 2016, Conjecture 6). -/
@[expose]
def GradientSemilinearHeatProfileConjecture : Prop :=
  ∀ ⦃p : ℝ⦄, 1 < p → ∀ β : ℝ, GradientSemilinearHeatProfileConjectureAt p β

theorem gradientSemilinearHeatProfileConjecture_def :
    GradientSemilinearHeatProfileConjecture =
      (∀ ⦃p : ℝ⦄, 1 < p → ∀ β : ℝ, GradientSemilinearHeatProfileConjectureAt p β) := rfl

theorem gradientSemilinearHeatProfileConjecture_iff :
    GradientSemilinearHeatProfileConjecture ↔
      ∀ ⦃p : ℝ⦄, 1 < p → ∀ β : ℝ, GradientSemilinearHeatProfileConjectureAt p β := Iff.rfl

/-- Any function satisfying `HasLogCorrectedBlowupProfile p b T u` obeys the exact self-similar
blow-up rate $\lim_{t \to T^-} (T - t)^{1 / (p - 1)} u(0, t) = (p - 1)^{-1 / (p - 1)}$ at $x = 0$.
-/
theorem HasLogCorrectedBlowupProfile.tendsto_origin_rate {p b T : ℝ} {u : ℝ → ℝ → ℝ}
    (h : HasLogCorrectedBlowupProfile p b T u) :
    Tendsto (fun t ↦ (T - t) ^ (1 / (p - 1)) * u 0 t) (𝓝[<] T)
      (𝓝 ((p - 1) ^ (-(1 / (p - 1))))) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hbound⟩ := h 1 one_pos ε hε
  refine ⟨δ, hδ, fun t ht_lt ht_dist ↦ ?_⟩
  have ht_mem : t ∈ Ioo (T - δ) T := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht_lt)] at ht_dist
    exact ⟨by linarith, ht_lt⟩
  have hz0 := hbound t ht_mem 0 (by norm_num)
  simpa [Real.dist_eq, gradientHeatProfile_zero] using hz0

/-- Under `HasLogCorrectedBlowupProfile p b T u` with $p > 1$, the value at the origin diverges to
$+\infty$ as $t \to T^-$. -/
theorem HasLogCorrectedBlowupProfile.tendsto_origin_atTop {p b T : ℝ} {u : ℝ → ℝ → ℝ}
    (hp : 1 < p) (h : HasLogCorrectedBlowupProfile p b T u) :
    Tendsto (fun t ↦ u 0 t) (𝓝[<] T) atTop := by
  set κ : ℝ := (p - 1) ^ (-(1 / (p - 1)))
  have hκ_pos : 0 < κ := Real.rpow_pos_of_pos (sub_pos.mpr hp) _
  obtain ⟨δ₀, hδ₀, hclose⟩ := h 1 one_pos (κ / 2) (half_pos hκ_pos)
  rw [Filter.tendsto_atTop]
  intro M
  by_cases hM : M ≤ 0
  · refine Filter.mem_of_superset (Ioo_mem_nhdsLT (sub_lt_self T hδ₀)) fun t ht ↦ ?_
    have hz0 := hclose t ht 0 (by norm_num)
    simp only [zero_mul, gradientHeatProfile_zero] at hz0
    have hprod_pos : κ / 2 < (T - t) ^ (1 / (p - 1)) * u 0 t := by
      linarith [(abs_lt.mp hz0).1]
    have hrpow_pos : 0 < (T - t) ^ (1 / (p - 1)) :=
      Real.rpow_pos_of_pos (sub_pos.mpr ht.2) _
    have hu_pos : 0 < u 0 t :=
      pos_of_mul_pos_right ((half_pos hκ_pos).trans hprod_pos) hrpow_pos.le
    change M ≤ u 0 t
    linarith
  · push Not at hM
    have hp1_pos : 0 < p - 1 := sub_pos.mpr hp
    set r : ℝ := (κ / (2 * M)) ^ (p - 1)
    have hr_pos : 0 < r := Real.rpow_pos_of_pos (div_pos hκ_pos (by positivity)) _
    let δ : ℝ := min δ₀ r
    have hδ_pos : 0 < δ := lt_min hδ₀ hr_pos
    refine Filter.mem_of_superset (Ioo_mem_nhdsLT (sub_lt_self T hδ_pos)) fun t ht ↦ ?_
    have ht_δ₀ : t ∈ Ioo (T - δ₀) T := ⟨by linarith [min_le_left δ₀ r, ht.1], ht.2⟩
    have hz0 := hclose t ht_δ₀ 0 (by norm_num)
    simp only [zero_mul, gradientHeatProfile_zero] at hz0
    have hprod : κ / 2 ≤ (T - t) ^ (1 / (p - 1)) * u 0 t := by
      linarith [(abs_lt.mp hz0).1]
    have hTt_pos : 0 < T - t := sub_pos.mpr ht.2
    have hTt_le : T - t ≤ r := by linarith [min_le_right δ₀ r, ht.1]
    have hrpow_pos : 0 < (T - t) ^ (1 / (p - 1)) := Real.rpow_pos_of_pos hTt_pos _
    have hrpow_le : (T - t) ^ (1 / (p - 1)) ≤ κ / (2 * M) := by
      calc
        (T - t) ^ (1 / (p - 1)) ≤ r ^ (1 / (p - 1)) :=
          Real.rpow_le_rpow hTt_pos.le hTt_le (one_div_nonneg.mpr hp1_pos.le)
        _ = κ / (2 * M) := by
          dsimp [r]
          rw [← Real.rpow_mul (div_pos hκ_pos (by positivity)).le,
            mul_one_div_cancel hp1_pos.ne', Real.rpow_one]
    have hM_mul : M * (T - t) ^ (1 / (p - 1)) ≤ κ / 2 := by
      have := mul_le_mul_of_nonneg_left hrpow_le hM.le
      calc
        M * (T - t) ^ (1 / (p - 1)) ≤ M * (κ / (2 * M)) := this
        _ = κ / 2 := by field_simp [hM.ne']
    change M ≤ u 0 t
    nlinarith

/-- The identically-zero classical solution never satisfies
`HasLogCorrectedBlowupProfile p b T` for $p > 1$. -/
theorem not_hasLogCorrectedBlowupProfile_zero {p b T : ℝ} (hp : 1 < p) :
    ¬ HasLogCorrectedBlowupProfile p b T (fun _ _ ↦ 0) := by
  intro h
  have hκ_pos : 0 < (p - 1) ^ (-(1 / (p - 1))) := Real.rpow_pos_of_pos (sub_pos.mpr hp) _
  obtain ⟨δ, hδ, hbound⟩ := h 1 one_pos ((p - 1) ^ (-(1 / (p - 1)))) hκ_pos
  have ht : T - δ / 2 ∈ Ioo (T - δ) T := ⟨by linarith, by linarith⟩
  have hz0 := hbound (T - δ / 2) ht 0 (by norm_num)
  simp only [mul_zero, gradientHeatProfile_zero, zero_sub, abs_neg,
    abs_of_pos hκ_pos, lt_self_iff_false] at hz0

end OpenConjecture

end SemilinearHeat
