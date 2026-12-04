/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.RadialNodalSchrodinger.Sobolev

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# Radial Nodal Power-Type Schrödinger Equations: Scaling, Defocusing, and Pohozaev Sharpness

This module defines classical radial solutions, strict sign-alternation nodal counts,
positive-origin `P`-nodal radial solutions, linearized radial equations, and radial non-degeneracy
on Euclidean balls `B_ρ ⊂ ℝ³` for the semilinear Schrödinger equation

`-Δ_rad u + λ u = μ |u|^{p - 1} u`,

and proves spatial-amplitude scaling invariance together with three unconditional base and
hypothesis-sharpness theorems under standard Lean axioms:
1. Defocusing and zero-nonlinearity vanishing (`p ≥ 1`, `λ ≥ 0`, `μ ≤ 0`) and radial
   non-degeneracy of `u ≡ 0` (`p > 1`, `λ ≥ 0`);
2. Critical and supercritical Pohozaev nonexistence (`p ≥ 5`, `λ > 0`, `μ ≥ 0`);
3. Explicit `sinc` Dirichlet eigenmode resonance at `p = 1`, refuting uniqueness and radial
   non-degeneracy when `p > 1` is relaxed to `p ≥ 1`.

## Main definitions

- `PaperLib.RadialNodalSchrodinger.signedPower`: signed power nonlinearity `|s|^{p - 1} s`.
- `PaperLib.RadialNodalSchrodinger.IsRadialPowerBallSol`: classical radial `C²` solution on `B_ρ`.
- `PaperLib.RadialNodalSchrodinger.IsRadialNodalChain`,
  `PaperLib.RadialNodalSchrodinger.HasRadialNodalAlternation`,
  `PaperLib.RadialNodalSchrodinger.HasAtMostRadialNodes`,
  `PaperLib.RadialNodalSchrodinger.HasExactRadialNodes`,
  `PaperLib.RadialNodalSchrodinger.IsRadialNodalPowerSol`: strict sign-alternation nodal chains,
  exact nodal counts, and positive-origin `P`-nodal classical radial solutions on `B_ρ`.
- `PaperLib.RadialNodalSchrodinger.IsRadialPowerLinearizedSol`,
  `PaperLib.RadialNodalSchrodinger.IsRadialPowerNonDegenerate`: linearized radial equation and
  radial non-degeneracy on `B_ρ`.
- `PaperLib.RadialNodalSchrodinger.radialPowerScaleFactor`,
  `PaperLib.RadialNodalSchrodinger.radialPowerRescale`,
  `PaperLib.RadialNodalSchrodinger.radialPowerUnscale`: spatial and amplitude rescaling operators
  between `(ρ, λ, μ)` and `(√λ ρ, 1, 1)`.
- `PaperLib.RadialNodalSchrodinger.radialSincEigenmode`: explicit radial Dirichlet eigenmode
  profile `c * sinc(π r / ρ)`.

## Main results

- `PaperLib.RadialNodalSchrodinger.isRadialPowerBallSol_rescale_iff`,
  `PaperLib.RadialNodalSchrodinger.isRadialNodalPowerSol_rescale_iff`,
  `PaperLib.RadialNodalSchrodinger.isRadialPowerNonDegenerate_rescale_iff`: scaling equivalences.
- `PaperLib.RadialNodalSchrodinger.eq_zero_on_Icc_of_isRadialPowerBallSol_of_nonpos`,
  `PaperLib.RadialNodalSchrodinger.not_isRadialNodalPowerSol_of_nonpos`,
  `PaperLib.RadialNodalSchrodinger.isRadialPowerNonDegenerate_zero`: defocusing vanishing and
  trivial-branch radial non-degeneracy.
- `PaperLib.RadialNodalSchrodinger.eq_zero_on_Icc_of_isRadialPowerBallSol_of_five_le`,
  `PaperLib.RadialNodalSchrodinger.not_isRadialNodalPowerSol_of_five_le`: critical and
  supercritical Pohozaev nonexistence (`p ≥ 5`).
- `PaperLib.RadialNodalSchrodinger.isRadialNodalPowerSol_radialSincEigenmode`,
  `PaperLib.RadialNodalSchrodinger.radialSincEigenmode_ne_of_ne`,
  `PaperLib.RadialNodalSchrodinger.not_isRadialPowerNonDegenerate_radialSincEigenmode`: linear
  eigenmode resonance counterexamples at `p = 1`.

## References

* [M. E. Taylor, *Partial differential equations I. Basic theory*][taylorPDE1] (2011), 2nd ed.,
  Springer, New York, Ch. 1 & Ch. 4, doi:10.1007/978-1-4419-7055-8, ISBN 978-1-4419-7054-1,
  MR2744150.
* [M. K. Kwong, *Uniqueness of positive solutions of Δu - u + u^p = 0 in R^n*][kwong-1989],
  Arch. Rational Mech. Anal. **105** (1989), no. 3, 243–266, doi:10.1007/BF00251502.
* [S. Tanaka, *Uniqueness of sign-changing radial solutions for Δu - u + |u|^{p-1}u = 0 in some
  ball and annulus*][tanaka-2016], J. Math. Anal. Appl. **439** (2016), no. 1, 154–170,
  doi:10.1016/j.jmaa.2016.02.036.

## Tags

radial Schrödinger equation, nodal solutions, radial non-degeneracy, Pohozaev identity, scaling
-/

public section

noncomputable section

open Filter Function Set
open scoped ContDiff Topology

namespace PaperLib.RadialNodalSchrodinger

/-! ### 1. Power Nonlinearities, Nodal Counts, and Radial Non-Degeneracy -/

section Definitions

/-- Signed power nonlinearity `f_p(s) = |s|^{p - 1} s` for `p, s : ℝ`. -/
def signedPower (p s : ℝ) : ℝ :=
  |s| ^ (p - 1) * s

theorem signedPower_def (p s : ℝ) : signedPower p s = |s| ^ (p - 1) * s := by
  unfold signedPower; rfl

@[simp] theorem signedPower_zero (p : ℝ) : signedPower p 0 = 0 := by simp [signedPower_def]

@[simp] theorem signedPower_one (s : ℝ) : signedPower 1 s = s := by simp [signedPower_def]

@[simp] theorem signedPower_three (s : ℝ) : signedPower 3 s = s ^ 3 := by
  rw [signedPower_def, show (3 : ℝ) - 1 = (2 : ℕ) by norm_num, Real.rpow_natCast, sq_abs]; ring

theorem signedPower_mul_pos {c : ℝ} (hc : 0 < c) (p s : ℝ) :
    signedPower p (c * s) = c ^ (p - 1) * c * signedPower p s := by
  rw [signedPower_def, signedPower_def, abs_mul, abs_of_pos hc, Real.mul_rpow hc.le (abs_nonneg s)]
  ring

theorem mul_signedPower_eq_abs_rpow {p : ℝ} (hp : 0 ≤ p) (s : ℝ) :
    s * signedPower p s = |s| ^ (p + 1) := by
  rcases eq_or_ne s 0 with rfl | hs
  · rw [zero_mul, abs_zero, Real.zero_rpow (by linarith)]
  · have habs : 0 < |s| := abs_pos.mpr hs
    calc s * signedPower p s
        = |s| ^ (p - 1) * s ^ 2 := by rw [signedPower_def]; ring
      _ = |s| ^ (p - 1) * |s| ^ (2 : ℝ) := by
          rw [← sq_abs, show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
      _ = |s| ^ (p + 1) := by
          rw [← Real.rpow_add habs]
          ring_nf

/-- Classical radial `C²` solution of `-(Δ_rad u)(r) + λ u(r) = μ |u(r)|^{p - 1} u(r)` on `B_ρ`. -/
structure IsRadialPowerBallSol (ρ p lam μ : ℝ) (u : ℝ → ℝ) : Prop where
  contDiff_two : ContDiff ℝ 2 u
  deriv_zero : deriv u 0 = 0
  eval_radius : u ρ = 0
  eq_on_Ioo : ∀ r ∈ Set.Ioo 0 ρ,
    -radialLaplacian3D u r + lam * u r = μ * signedPower p (u r)

/-- Strict sign-alternation nodal chain of length `k` for `u` on `I ⊆ ℝ`: strictly increasing
positive points `0 < x_0 < x_1 < ⋯ < x_k` in `I` with `u(x_j) u(x_{j + 1}) < 0`. -/
def IsRadialNodalChain (I : Set ℝ) (u : ℝ → ℝ) (k : ℕ) (x : Fin (k + 1) → ℝ) : Prop :=
  (∀ i, 0 < x i ∧ x i ∈ I) ∧ StrictMono x ∧ ∀ j : Fin k, u (x j.castSucc) * u (x j.succ) < 0

/-- `u` has a nodal alternation of length `k` on `I` if a nodal chain of length `k` exists. -/
def HasRadialNodalAlternation (I : Set ℝ) (u : ℝ → ℝ) (k : ℕ) : Prop :=
  ∃ x, IsRadialNodalChain I u k x

/-- `u` has at most `P` nodes on `I` if every nodal alternation on `I` has length `k ≤ P`. -/
def HasAtMostRadialNodes (I : Set ℝ) (u : ℝ → ℝ) (P : ℕ) : Prop :=
  ∀ k, HasRadialNodalAlternation I u k → k ≤ P

/-- `u` has exact nodal count `P` on `I` if it admits an alternation of length `P` and has at most
`P` nodes on `I`. -/
def HasExactRadialNodes (I : Set ℝ) (u : ℝ → ℝ) (P : ℕ) : Prop :=
  HasRadialNodalAlternation I u P ∧ HasAtMostRadialNodes I u P

theorem isRadialNodalChain_iff {I : Set ℝ} {u : ℝ → ℝ} {k : ℕ} {x : Fin (k + 1) → ℝ} :
    IsRadialNodalChain I u k x ↔
      (∀ i, 0 < x i ∧ x i ∈ I) ∧ StrictMono x ∧
        ∀ j : Fin k, u (x j.castSucc) * u (x j.succ) < 0 := by
  unfold IsRadialNodalChain; rfl

theorem hasRadialNodalAlternation_iff {I : Set ℝ} {u : ℝ → ℝ} {k : ℕ} :
    HasRadialNodalAlternation I u k ↔ ∃ x, IsRadialNodalChain I u k x := by
  unfold HasRadialNodalAlternation; rfl

theorem hasAtMostRadialNodes_iff {I : Set ℝ} {u : ℝ → ℝ} {P : ℕ} :
    HasAtMostRadialNodes I u P ↔ ∀ k, HasRadialNodalAlternation I u k → k ≤ P := by
  unfold HasAtMostRadialNodes; rfl

theorem hasExactRadialNodes_iff {I : Set ℝ} {u : ℝ → ℝ} {P : ℕ} :
    HasExactRadialNodes I u P ↔
      HasRadialNodalAlternation I u P ∧ HasAtMostRadialNodes I u P := by
  unfold HasExactRadialNodes; rfl

/-- Positive-origin `P`-nodal classical radial solution on `B_ρ`. -/
def IsRadialNodalPowerSol (ρ p lam μ : ℝ) (P : ℕ) (u : ℝ → ℝ) : Prop :=
  IsRadialPowerBallSol ρ p lam μ u ∧ HasExactRadialNodes (Set.Ioo 0 ρ) u P ∧ 0 < u 0

theorem isRadialNodalPowerSol_iff {ρ p lam μ : ℝ} {P : ℕ} {u : ℝ → ℝ} :
    IsRadialNodalPowerSol ρ p lam μ P u ↔
      IsRadialPowerBallSol ρ p lam μ u ∧ HasExactRadialNodes (Set.Ioo 0 ρ) u P ∧ 0 < u 0 := by
  unfold IsRadialNodalPowerSol; rfl

/-- Classical solution `v` of the linearized radial equation
`-(Δ_rad v)(r) + λ v(r) = p μ |u(r)|^{p - 1} v(r)` around `u` on `B_ρ`. -/
structure IsRadialPowerLinearizedSol (ρ p lam μ : ℝ) (u v : ℝ → ℝ) : Prop where
  contDiff_two : ContDiff ℝ 2 v
  deriv_zero : deriv v 0 = 0
  eval_radius : v ρ = 0
  eq_on_Ioo : ∀ r ∈ Set.Ioo 0 ρ,
    -radialLaplacian3D v r + lam * v r = p * μ * |u r| ^ (p - 1) * v r

/-- Radial non-degeneracy of `u` on `B_ρ`: every classical radial solution `v` of the linearized
problem around `u` vanishes on `[0, ρ]`. -/
def IsRadialPowerNonDegenerate (ρ p lam μ : ℝ) (u : ℝ → ℝ) : Prop :=
  ∀ v, IsRadialPowerLinearizedSol ρ p lam μ u v → ∀ r ∈ Set.Icc 0 ρ, v r = 0

theorem isRadialPowerNonDegenerate_def (ρ p lam μ : ℝ) (u : ℝ → ℝ) :
    IsRadialPowerNonDegenerate ρ p lam μ u ↔
      ∀ v, IsRadialPowerLinearizedSol ρ p lam μ u v → ∀ r ∈ Set.Icc 0 ρ, v r = 0 := by
  unfold IsRadialPowerNonDegenerate; rfl

end Definitions

/-! ### 2. Spatial and Amplitude Scaling Invariance -/

section Scaling

/-- Amplitude scale factor `α = (μ / λ)^{1 / (p - 1)}` for `p > 1`, `λ > 0`, `μ > 0`. -/
def radialPowerScaleFactor (p lam μ : ℝ) : ℝ :=
  (μ / lam) ^ (1 / (p - 1))

theorem radialPowerScaleFactor_pos {p lam μ : ℝ} (hlam : 0 < lam) (hμ : 0 < μ) :
    0 < radialPowerScaleFactor p lam μ :=
  Real.rpow_pos_of_pos (div_pos hμ hlam) _

theorem radialPowerScaleFactor_rpow {p lam μ : ℝ} (hp : 1 < p) (hlam : 0 < lam) (hμ : 0 < μ) :
    (radialPowerScaleFactor p lam μ) ^ (p - 1) = μ / lam := by
  have hp1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp.ne'
  rw [radialPowerScaleFactor, ← Real.rpow_mul (div_nonneg hμ.le hlam.le),
    one_div_mul_cancel hp1, Real.rpow_one]

/-- Forward spatial and amplitude rescaling `(𝒮_{λ,μ,p} u)(s) = α u(s / √λ)`. -/
def radialPowerRescale (p lam μ : ℝ) (u : ℝ → ℝ) (s : ℝ) : ℝ :=
  radialPowerScaleFactor p lam μ * u (s / √lam)

theorem radialPowerRescale_apply (p lam μ : ℝ) (u : ℝ → ℝ) (s : ℝ) :
    radialPowerRescale p lam μ u s = radialPowerScaleFactor p lam μ * u (s / √lam) := by
  unfold radialPowerRescale; rfl

/-- Inverse spatial and amplitude rescaling `(𝒮_{λ,μ,p}^{-1} w)(r) = α⁻¹ w(√λ r)`. -/
def radialPowerUnscale (p lam μ : ℝ) (w : ℝ → ℝ) (r : ℝ) : ℝ :=
  (radialPowerScaleFactor p lam μ)⁻¹ * w (√lam * r)

theorem radialPowerUnscale_apply (p lam μ : ℝ) (w : ℝ → ℝ) (r : ℝ) :
    radialPowerUnscale p lam μ w r = (radialPowerScaleFactor p lam μ)⁻¹ * w (√lam * r) := by
  unfold radialPowerUnscale; rfl

@[simp]
theorem radialPowerUnscale_rescale {p lam μ : ℝ} (hlam : 0 < lam) (hμ : 0 < μ) (u : ℝ → ℝ) :
    radialPowerUnscale p lam μ (radialPowerRescale p lam μ u) = u := by
  have hα : radialPowerScaleFactor p lam μ ≠ 0 := (radialPowerScaleFactor_pos hlam hμ).ne'
  have hsq : √lam ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
  ext r
  simp [radialPowerUnscale, radialPowerRescale, mul_div_cancel_left₀ r hsq, inv_mul_cancel_left₀ hα]

@[simp]
theorem radialPowerRescale_unscale {p lam μ : ℝ} (hlam : 0 < lam) (hμ : 0 < μ) (w : ℝ → ℝ) :
    radialPowerRescale p lam μ (radialPowerUnscale p lam μ w) = w := by
  have hα : radialPowerScaleFactor p lam μ ≠ 0 := (radialPowerScaleFactor_pos hlam hμ).ne'
  have hsq : √lam ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
  ext s
  simp [radialPowerRescale, radialPowerUnscale, mul_div_cancel₀ s hsq, mul_inv_cancel_left₀ hα]

private lemma contDiff_two_linearScale {c a : ℝ} {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 2 (fun s ↦ c * f (a * s)) :=
  contDiff_const.mul (hf.comp (contDiff_const.mul contDiff_id))

private lemma deriv_linearScale {c a : ℝ} {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (s : ℝ) :
    deriv (fun t ↦ c * f (a * t)) s = c * a * deriv f (a * s) := by
  have hf1 : DifferentiableAt ℝ f (a * s) :=
    ((show ContDiff ℝ (1 + 1) f from hf).of_le (by simp)).differentiable one_ne_zero (a * s)
  have h1 : HasDerivAt (fun t ↦ a * t) a s := by
    simpa using (hasDerivAt_id s).const_mul a
  have h2 : HasDerivAt (fun t ↦ c * f (a * t)) (c * (deriv f (a * s) * a)) s :=
    (hf1.hasDerivAt.comp s h1).const_mul c
  rw [h2.deriv]
  ring

private lemma deriv_deriv_linearScale {c a : ℝ} {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (s : ℝ) :
    deriv (deriv (fun t ↦ c * f (a * t))) s = c * a ^ 2 * deriv (deriv f) (a * s) := by
  have hf1 : ContDiff ℝ 1 (deriv f) := (show ContDiff ℝ (1 + 1) f from hf).deriv'
  have heq : deriv (fun t ↦ c * f (a * t)) = fun t ↦ (c * a) * deriv f (a * t) :=
    funext (deriv_linearScale hf)
  rw [heq]
  have hd : DifferentiableAt ℝ (deriv f) (a * s) := hf1.differentiable one_ne_zero (a * s)
  have h1 : HasDerivAt (fun t ↦ a * t) a s := by
    simpa using (hasDerivAt_id s).const_mul a
  have h2 : HasDerivAt (fun t ↦ (c * a) * deriv f (a * t))
      ((c * a) * (deriv (deriv f) (a * s) * a)) s :=
    (hd.hasDerivAt.comp s h1).const_mul (c * a)
  rw [h2.deriv]
  ring

private lemma radialLaplacian3D_linearScale {c a : ℝ} (ha : a ≠ 0) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (s : ℝ) :
    radialLaplacian3D (fun t ↦ c * f (a * t)) s = c * a ^ 2 * radialLaplacian3D f (a * s) := by
  rw [radialLaplacian3D_def, radialLaplacian3D_def, deriv_deriv_linearScale hf,
    deriv_linearScale hf]
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  · field_simp [ha, hs]

private lemma hasRadialNodalAlternation_linearScale {c a R : ℝ} (hc : 0 < c) (ha : 0 < a)
    {f : ℝ → ℝ} {k : ℕ} (hk : HasRadialNodalAlternation (Set.Ioo 0 (a * R)) f k) :
    HasRadialNodalAlternation (Set.Ioo 0 R) (fun s ↦ c * f (a * s)) k := by
  rcases hk with ⟨x, hmem, hmono, halt⟩
  refine ⟨fun i ↦ x i / a, fun i ↦ ?_, fun i j hij ↦ div_lt_div_of_pos_right (hmono hij) ha,
    fun j ↦ ?_⟩
  · refine ⟨div_pos (hmem i).1 ha, (div_pos (hmem i).2.1 ha),
      (div_lt_iff₀ ha).mpr (by simpa [mul_comm] using (hmem i).2.2)⟩
  · have hmul : (c * f (a * (x j.castSucc / a))) * (c * f (a * (x j.succ / a))) =
        c ^ 2 * (f (x j.castSucc) * f (x j.succ)) := by
      rw [mul_div_cancel₀ _ ha.ne', mul_div_cancel₀ _ ha.ne']
      ring
    rw [hmul]
    exact mul_neg_of_pos_of_neg (pow_pos hc 2) (halt j)

private lemma hasExactRadialNodes_linearScale_iff {c a R : ℝ} (hc : 0 < c) (ha : 0 < a)
    (f : ℝ → ℝ) (P : ℕ) :
    HasExactRadialNodes (Set.Ioo 0 R) (fun s ↦ c * f (a * s)) P ↔
      HasExactRadialNodes (Set.Ioo 0 (a * R)) f P := by
  let g : ℝ → ℝ := fun s ↦ c * f (a * s)
  have hf_eq : f = fun r ↦ c⁻¹ * g (a⁻¹ * r) := by
    ext r
    simp [g, mul_inv_cancel_left₀ ha.ne', inv_mul_cancel_left₀ hc.ne']
  have hR : a⁻¹ * (a * R) = R := inv_mul_cancel_left₀ ha.ne' R
  constructor
  · rintro ⟨haltP, hmaxP⟩
    refine ⟨?_, fun k hk ↦ hmaxP k (hasRadialNodalAlternation_linearScale hc ha hk)⟩
    rw [hf_eq]
    exact hasRadialNodalAlternation_linearScale (inv_pos.mpr hc) (inv_pos.mpr ha)
      (by simpa [hR] using haltP)
  · rintro ⟨haltP, hmaxP⟩
    refine ⟨hasRadialNodalAlternation_linearScale hc ha haltP, fun k hk ↦ hmaxP k ?_⟩
    rw [hf_eq]
    exact hasRadialNodalAlternation_linearScale (inv_pos.mpr hc) (inv_pos.mpr ha)
      (by simpa [hR] using hk)

/-- Equivalence of classical radial solutions under `radialPowerRescale`. -/
theorem isRadialPowerBallSol_rescale_iff {ρ p lam μ : ℝ} (hp : 1 < p) (hlam : 0 < lam)
    (hμ : 0 < μ) (u : ℝ → ℝ) :
    IsRadialPowerBallSol (√lam * ρ) p 1 1 (radialPowerRescale p lam μ u) ↔
      IsRadialPowerBallSol ρ p lam μ u := by
  have hα : 0 < radialPowerScaleFactor p lam μ := radialPowerScaleFactor_pos hlam hμ
  have hα_pow : (radialPowerScaleFactor p lam μ) ^ (p - 1) = μ / lam :=
    radialPowerScaleFactor_rpow hp hlam hμ
  have hsq : 0 < √lam := Real.sqrt_pos.mpr hlam
  have hsq_sq : (√lam) ^ 2 = lam := Real.sq_sqrt hlam.le
  have hresc_eq : radialPowerRescale p lam μ u =
      fun s ↦ radialPowerScaleFactor p lam μ * u ((√lam)⁻¹ * s) := by
    ext s
    simp [radialPowerRescale, div_eq_inv_mul]
  constructor
  · intro hw
    have hu_eq : u = fun r ↦ (radialPowerScaleFactor p lam μ)⁻¹ *
        radialPowerRescale p lam μ u (√lam * r) :=
      (radialPowerUnscale_rescale hlam hμ u).symm
    refine ⟨?_, ?_, ?_, fun r hr ↦ ?_⟩
    · rw [hu_eq]
      exact contDiff_two_linearScale hw.contDiff_two
    · rw [hu_eq, deriv_linearScale hw.contDiff_two 0, mul_zero, hw.deriv_zero, mul_zero]
    · rw [congrFun hu_eq ρ, hw.eval_radius, mul_zero]
    · have hs : √lam * r ∈ Set.Ioo 0 (√lam * ρ) :=
        ⟨mul_pos hsq hr.1, mul_lt_mul_of_pos_left hr.2 hsq⟩
      have heq := hw.eq_on_Ioo (√lam * r) hs
      have hlap_scale : radialLaplacian3D u r =
          (radialPowerScaleFactor p lam μ)⁻¹ * (√lam) ^ 2 *
            radialLaplacian3D (radialPowerRescale p lam μ u) (√lam * r) := by
        conv_lhs => rw [hu_eq]
        exact radialLaplacian3D_linearScale hsq.ne' hw.contDiff_two r
      rw [hlap_scale, hsq_sq]
      have hval : radialPowerRescale p lam μ u (√lam * r) =
          radialPowerScaleFactor p lam μ * u r := by
        simp [radialPowerRescale, mul_div_cancel_left₀ r hsq.ne']
      have hsp : signedPower p (radialPowerRescale p lam μ u (√lam * r)) =
          (μ / lam) * radialPowerScaleFactor p lam μ * signedPower p (u r) := by
        rw [hval, signedPower_mul_pos hα, hα_pow]
      rw [hsp, hval, one_mul, one_mul] at heq
      have hlap : radialLaplacian3D (radialPowerRescale p lam μ u) (√lam * r) =
          radialPowerScaleFactor p lam μ * u r -
            (μ / lam) * radialPowerScaleFactor p lam μ * signedPower p (u r) := by
        linarith
      rw [hlap]
      field_simp [hα.ne', hlam.ne']
      ring
  · intro hu
    refine ⟨?_, ?_, ?_, fun s hs ↦ ?_⟩
    · rw [hresc_eq]
      exact contDiff_two_linearScale hu.contDiff_two
    · rw [hresc_eq, deriv_linearScale hu.contDiff_two 0, mul_zero, hu.deriv_zero, mul_zero]
    · simp [radialPowerRescale, mul_div_cancel_left₀ ρ hsq.ne', hu.eval_radius]
    · have hr : (√lam)⁻¹ * s ∈ Set.Ioo 0 ρ :=
        ⟨mul_pos (inv_pos.mpr hsq) hs.1, by
          simpa [inv_mul_cancel_left₀ hsq.ne'] using mul_lt_mul_of_pos_left hs.2 (inv_pos.mpr hsq)⟩
      have heq := hu.eq_on_Ioo ((√lam)⁻¹ * s) hr
      have hlap_scale : radialLaplacian3D (radialPowerRescale p lam μ u) s =
          radialPowerScaleFactor p lam μ * ((√lam)⁻¹) ^ 2 *
            radialLaplacian3D u ((√lam)⁻¹ * s) := by
        rw [hresc_eq]
        exact radialLaplacian3D_linearScale (inv_ne_zero hsq.ne') hu.contDiff_two s
      have hval : radialPowerRescale p lam μ u s =
          radialPowerScaleFactor p lam μ * u ((√lam)⁻¹ * s) :=
        congrFun hresc_eq s
      rw [hlap_scale, hval, inv_pow, hsq_sq]
      have hsp : signedPower p (radialPowerScaleFactor p lam μ * u ((√lam)⁻¹ * s)) =
          (μ / lam) * radialPowerScaleFactor p lam μ * signedPower p (u ((√lam)⁻¹ * s)) := by
        rw [signedPower_mul_pos hα, hα_pow]
      rw [hsp]
      have hlap : radialLaplacian3D u ((√lam)⁻¹ * s) =
          lam * u ((√lam)⁻¹ * s) - μ * signedPower p (u ((√lam)⁻¹ * s)) := by
        linarith
      rw [hlap, div_eq_mul_inv]
      field_simp [hlam.ne']
      ring

/-- Equivalence of positive-origin `P`-nodal solutions under `radialPowerRescale`. -/
theorem isRadialNodalPowerSol_rescale_iff {ρ p lam μ : ℝ} (hp : 1 < p) (hlam : 0 < lam)
    (hμ : 0 < μ) (P : ℕ) (u : ℝ → ℝ) :
    IsRadialNodalPowerSol (√lam * ρ) p 1 1 P (radialPowerRescale p lam μ u) ↔
      IsRadialNodalPowerSol ρ p lam μ P u := by
  have hα : 0 < radialPowerScaleFactor p lam μ := radialPowerScaleFactor_pos hlam hμ
  have hsq : 0 < √lam := Real.sqrt_pos.mpr hlam
  have hresc_eq : radialPowerRescale p lam μ u =
      fun s ↦ radialPowerScaleFactor p lam μ * u ((√lam)⁻¹ * s) := by
    ext s
    simp [radialPowerRescale, div_eq_inv_mul]
  have hnodes : HasExactRadialNodes (Set.Ioo 0 (√lam * ρ)) (radialPowerRescale p lam μ u) P ↔
      HasExactRadialNodes (Set.Ioo 0 ρ) u P := by
    rw [hresc_eq, hasExactRadialNodes_linearScale_iff hα (inv_pos.mpr hsq),
      inv_mul_cancel_left₀ hsq.ne']
  have horig : 0 < radialPowerRescale p lam μ u 0 ↔ 0 < u 0 := by
    simp [radialPowerRescale, zero_div, mul_pos_iff_of_pos_left hα]
  rw [isRadialNodalPowerSol_iff, isRadialNodalPowerSol_iff,
    isRadialPowerBallSol_rescale_iff hp hlam hμ, hnodes, horig]

private lemma isRadialPowerLinearizedSol_rescale_iff {ρ p lam μ : ℝ} (hp : 1 < p)
    (hlam : 0 < lam) (hμ : 0 < μ) (u v : ℝ → ℝ) :
    IsRadialPowerLinearizedSol (√lam * ρ) p 1 1
        (radialPowerRescale p lam μ u) (radialPowerRescale p lam μ v) ↔
      IsRadialPowerLinearizedSol ρ p lam μ u v := by
  have hα : 0 < radialPowerScaleFactor p lam μ := radialPowerScaleFactor_pos hlam hμ
  have hα_pow : (radialPowerScaleFactor p lam μ) ^ (p - 1) = μ / lam :=
    radialPowerScaleFactor_rpow hp hlam hμ
  have hsq : 0 < √lam := Real.sqrt_pos.mpr hlam
  have hsq_sq : (√lam) ^ 2 = lam := Real.sq_sqrt hlam.le
  have hresc_v : radialPowerRescale p lam μ v =
      fun s ↦ radialPowerScaleFactor p lam μ * v ((√lam)⁻¹ * s) := by
    ext s
    simp [radialPowerRescale, div_eq_inv_mul]
  constructor
  · intro hw
    have hv_eq : v = fun r ↦ (radialPowerScaleFactor p lam μ)⁻¹ *
        radialPowerRescale p lam μ v (√lam * r) :=
      (radialPowerUnscale_rescale hlam hμ v).symm
    refine ⟨?_, ?_, ?_, fun r hr ↦ ?_⟩
    · rw [hv_eq]
      exact contDiff_two_linearScale hw.contDiff_two
    · rw [hv_eq, deriv_linearScale hw.contDiff_two 0, mul_zero, hw.deriv_zero, mul_zero]
    · rw [congrFun hv_eq ρ, hw.eval_radius, mul_zero]
    · have hs : √lam * r ∈ Set.Ioo 0 (√lam * ρ) :=
        ⟨mul_pos hsq hr.1, mul_lt_mul_of_pos_left hr.2 hsq⟩
      have heq := hw.eq_on_Ioo (√lam * r) hs
      have hlap_scale : radialLaplacian3D v r =
          (radialPowerScaleFactor p lam μ)⁻¹ * (√lam) ^ 2 *
            radialLaplacian3D (radialPowerRescale p lam μ v) (√lam * r) := by
        conv_lhs => rw [hv_eq]
        exact radialLaplacian3D_linearScale hsq.ne' hw.contDiff_two r
      rw [hlap_scale, hsq_sq]
      have hval_u : radialPowerRescale p lam μ u (√lam * r) =
          radialPowerScaleFactor p lam μ * u r := by
        simp [radialPowerRescale, mul_div_cancel_left₀ r hsq.ne']
      have hval_v : radialPowerRescale p lam μ v (√lam * r) =
          radialPowerScaleFactor p lam μ * v r := by
        simp [radialPowerRescale, mul_div_cancel_left₀ r hsq.ne']
      have habs_u : |radialPowerRescale p lam μ u (√lam * r)| ^ (p - 1) =
          (μ / lam) * |u r| ^ (p - 1) := by
        rw [hval_u, abs_mul, abs_of_pos hα, Real.mul_rpow hα.le (abs_nonneg _), hα_pow]
      rw [hval_v, habs_u] at heq
      have hlap : radialLaplacian3D (radialPowerRescale p lam μ v) (√lam * r) =
          radialPowerScaleFactor p lam μ * v r -
            p * (μ / lam) * |u r| ^ (p - 1) * (radialPowerScaleFactor p lam μ * v r) := by
        linarith
      rw [hlap]
      field_simp [hα.ne', hlam.ne']
      ring
  · intro hv
    refine ⟨?_, ?_, ?_, fun s hs ↦ ?_⟩
    · rw [hresc_v]
      exact contDiff_two_linearScale hv.contDiff_two
    · rw [hresc_v, deriv_linearScale hv.contDiff_two 0, mul_zero, hv.deriv_zero, mul_zero]
    · simp [radialPowerRescale, mul_div_cancel_left₀ ρ hsq.ne', hv.eval_radius]
    · have hr : (√lam)⁻¹ * s ∈ Set.Ioo 0 ρ :=
        ⟨mul_pos (inv_pos.mpr hsq) hs.1, by
          simpa [inv_mul_cancel_left₀ hsq.ne'] using mul_lt_mul_of_pos_left hs.2 (inv_pos.mpr hsq)⟩
      have heq := hv.eq_on_Ioo ((√lam)⁻¹ * s) hr
      have hlap_scale : radialLaplacian3D (radialPowerRescale p lam μ v) s =
          radialPowerScaleFactor p lam μ * ((√lam)⁻¹) ^ 2 *
            radialLaplacian3D v ((√lam)⁻¹ * s) := by
        rw [hresc_v]
        exact radialLaplacian3D_linearScale (inv_ne_zero hsq.ne') hv.contDiff_two s
      have hval_v : radialPowerRescale p lam μ v s =
          radialPowerScaleFactor p lam μ * v ((√lam)⁻¹ * s) :=
        congrFun hresc_v s
      rw [hlap_scale, hval_v, inv_pow, hsq_sq]
      have habs_u : |radialPowerRescale p lam μ u s| ^ (p - 1) =
          (μ / lam) * |u ((√lam)⁻¹ * s)| ^ (p - 1) := by
        rw [radialPowerRescale, div_eq_inv_mul, abs_mul, abs_of_pos hα,
          Real.mul_rpow hα.le (abs_nonneg _), hα_pow]
      rw [habs_u]
      have hlap : radialLaplacian3D v ((√lam)⁻¹ * s) =
          lam * v ((√lam)⁻¹ * s) - p * μ * |u ((√lam)⁻¹ * s)| ^ (p - 1) * v ((√lam)⁻¹ * s) := by
        linarith
      rw [hlap, div_eq_mul_inv]
      field_simp [hlam.ne']
      ring

/-- Equivalence of radial non-degeneracy under `radialPowerRescale`. -/
theorem isRadialPowerNonDegenerate_rescale_iff {ρ p lam μ : ℝ} (hp : 1 < p) (hlam : 0 < lam)
    (hμ : 0 < μ) (u : ℝ → ℝ) :
    IsRadialPowerNonDegenerate (√lam * ρ) p 1 1 (radialPowerRescale p lam μ u) ↔
      IsRadialPowerNonDegenerate ρ p lam μ u := by
  have hα : radialPowerScaleFactor p lam μ ≠ 0 := (radialPowerScaleFactor_pos hlam hμ).ne'
  have hsq : 0 < √lam := Real.sqrt_pos.mpr hlam
  constructor
  · intro hnd v hv r hr
    have hw : IsRadialPowerLinearizedSol (√lam * ρ) p 1 1
        (radialPowerRescale p lam μ u) (radialPowerRescale p lam μ v) :=
      (isRadialPowerLinearizedSol_rescale_iff hp hlam hμ u v).mpr hv
    have hs : √lam * r ∈ Set.Icc 0 (√lam * ρ) :=
      ⟨mul_nonneg hsq.le hr.1, mul_le_mul_of_nonneg_left hr.2 hsq.le⟩
    have h0 := hnd _ hw (√lam * r) hs
    simp only [radialPowerRescale, mul_div_cancel_left₀ r hsq.ne', mul_eq_zero] at h0
    exact h0.resolve_left hα
  · intro hnd w hw s hs
    have hv : IsRadialPowerLinearizedSol ρ p lam μ u (radialPowerUnscale p lam μ w) := by
      rw [← isRadialPowerLinearizedSol_rescale_iff hp hlam hμ u, radialPowerRescale_unscale hlam hμ]
      exact hw
    have hr : s / √lam ∈ Set.Icc 0 ρ :=
      ⟨div_nonneg hs.1 hsq.le, (div_le_iff₀ hsq).mpr (by simpa [mul_comm] using hs.2)⟩
    have h0 := hnd _ hv (s / √lam) hr
    simp only [radialPowerUnscale, mul_div_cancel₀ s hsq.ne', mul_eq_zero, inv_eq_zero] at h0
    exact h0.resolve_left hα

end Scaling

/-! ### 3. Base Regimes and Hypothesis-Sharpness Counterexamples (under standard Lean axioms)-/

section BaseAndSharpness

private lemma hasDerivAt_abs_rpow_add_one {p : ℝ} (hp : 1 ≤ p) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ |t| ^ (p + 1)) ((p + 1) * signedPower p s) s := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have hev : (fun t : ℝ ↦ |t| ^ (p + 1)) =ᶠ[𝓝 s] fun t : ℝ ↦ (-t) ^ (p + 1) := by
      filter_upwards [Iio_mem_nhds hs] with t ht
      rw [abs_of_neg ht]
    have hd : HasDerivAt (fun t : ℝ ↦ (-t) ^ (p + 1))
        ((-1) * (p + 1) * (-s) ^ (p + 1 - 1)) s :=
      (hasDerivAt_neg s).rpow_const (Or.inl (neg_pos.mpr hs).ne')
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    have hpos : 0 < -s := neg_pos.mpr hs
    have hpow : (-s) ^ (p + 1 - 1) = (-s) ^ (p - 1) * (-s) := by
      rw [← Real.rpow_add_one hpos.ne']
      ring_nf
    rw [signedPower_def, abs_of_neg hs, hpow]
    ring
  · rw [signedPower_zero, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have hlim : Tendsto (fun t : ℝ ↦ |t|) (𝓝[≠] 0) (𝓝 0) := by
      simpa only [abs_zero] using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.closedBall_mem_nhds (0 : ℝ) one_pos)] with t ht hball
    have ht0 : t ≠ 0 := ht
    have hle1 : |t| ≤ 1 := by simpa [Real.dist_eq] using hball
    have habs : 0 < |t| := abs_pos.mpr ht0
    have hdecomp : |t| ^ (p + 1) = |t| ^ (2 : ℝ) * |t| ^ (p - 1) := by
      rw [← Real.rpow_add habs]
      ring_nf
    have hsq : |t| ^ (2 : ℝ) = t ^ 2 := by
      rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast, sq_abs]
    have hrpow_le : |t| ^ (p - 1) ≤ 1 :=
      Real.rpow_le_one (abs_nonneg t) hle1 (sub_nonneg.mpr hp)
    have hp1_ne : p + 1 ≠ 0 := by linarith
    rw [zero_add, abs_zero, Real.zero_rpow hp1_ne, sub_zero, smul_eq_mul, hdecomp, hsq,
      Real.norm_eq_abs]
    calc |t⁻¹ * (t ^ 2 * |t| ^ (p - 1))|
        = |t * |t| ^ (p - 1)| := by congr 1; field_simp [ht0]
      _ = |t| * |t| ^ (p - 1) := by
          rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) _)]
      _ ≤ |t| * 1 := mul_le_mul_of_nonneg_left hrpow_le (abs_nonneg t)
      _ = |t| := mul_one _
  · have hev : (fun t : ℝ ↦ |t| ^ (p + 1)) =ᶠ[𝓝 s] fun t : ℝ ↦ t ^ (p + 1) := by
      filter_upwards [Ioi_mem_nhds hs] with t ht
      rw [abs_of_pos ht]
    have hd : HasDerivAt (fun t : ℝ ↦ t ^ (p + 1)) (1 * (p + 1) * s ^ (p + 1 - 1)) s :=
      (hasDerivAt_id s).rpow_const (Or.inl hs.ne')
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    have hpow : s ^ (p + 1 - 1) = s ^ (p - 1) * s := by
      rw [← Real.rpow_add_one hs.ne']
      ring_nf
    rw [signedPower_def, abs_of_pos hs, hpow]
    ring

private lemma eq_zero_of_const_deriv_zero_right {ρ : ℝ} (hρ : 0 < ρ) {u : ℝ → ℝ}
    (hu : ContinuousOn u (Set.Icc 0 ρ)) (hu_diff : DifferentiableOn ℝ u (Set.Ioo 0 ρ))
    (hderiv : ∀ r ∈ Set.Ioo 0 ρ, deriv u r = 0) (huρ : u ρ = 0) :
    ∀ r ∈ Set.Icc 0 ρ, u r = 0 := by
  intro r hr
  rcases eq_or_lt_of_le hr.2 with rfl | hlt
  · exact huρ
  · obtain ⟨c, hc, hc_eq⟩ := exists_deriv_eq_slope u hlt
      (hu.mono (Icc_subset_Icc hr.1 le_rfl))
      (hu_diff.mono (Ioo_subset_Ioo hr.1 le_rfl))
    have hc_mem : c ∈ Set.Ioo 0 ρ := ⟨lt_of_le_of_lt hr.1 hc.1, hc.2⟩
    rw [hderiv c hc_mem, eq_comm, div_eq_zero_iff] at hc_eq
    have hsub := hc_eq.resolve_right (sub_ne_zero.mpr hlt.ne')
    linarith

/-- **Defocusing and zero-nonlinearity vanishing**: for `ρ > 0`, `p ≥ 1`, `λ ≥ 0`, and `μ ≤ 0`,
every classical radial solution `u` on `B_ρ` vanishes identically on `[0, ρ]`. -/
theorem eq_zero_on_Icc_of_isRadialPowerBallSol_of_nonpos {ρ p lam μ : ℝ} (hρ : 0 < ρ)
    (hp : 1 ≤ p) (hlam : 0 ≤ lam) (hμ : μ ≤ 0) {u : ℝ → ℝ}
    (hu : IsRadialPowerBallSol ρ p lam μ u) :
    ∀ r ∈ Set.Icc 0 ρ, u r = 0 := by
  have hu1 : ContDiff ℝ 1 (deriv u) := (show ContDiff ℝ (1 + 1) u from hu.contDiff_two).deriv'
  have hu_diff : Differentiable ℝ u :=
    ((show ContDiff ℝ (1 + 1) u from hu.contDiff_two).of_le (by simp)).differentiable one_ne_zero
  let F : ℝ → ℝ := fun r ↦ r ^ 2 * u r * deriv u r
  have hF_cont : Continuous F :=
    ((continuous_id.pow 2).mul hu.contDiff_two.continuous).mul hu1.continuous
  have hF_deriv : ∀ r ∈ Set.Ioo 0 ρ,
      HasDerivAt F (r ^ 2 * (deriv u r) ^ 2 + lam * r ^ 2 * (u r) ^ 2 -
        μ * r ^ 2 * |u r| ^ (p + 1)) r := by
    intro r hr
    have hd1 : HasDerivAt (fun s ↦ s ^ 2 * u s) (2 * r * u r + r ^ 2 * deriv u r) r := by
      convert ((hasDerivAt_pow 2 r).mul (hu_diff r).hasDerivAt) using 1
      ring
    have hd2 : HasDerivAt F ((2 * r * u r + r ^ 2 * deriv u r) * deriv u r +
        (r ^ 2 * u r) * deriv (deriv u) r) r :=
      hd1.mul (hu1.differentiable one_ne_zero r).hasDerivAt
    refine hd2.congr_deriv ?_
    have heq := hu.eq_on_Ioo r hr
    rw [radialLaplacian3D_def] at heq
    have hu'' : deriv (deriv u) r =
        -(2 / r * deriv u r) + lam * u r - μ * signedPower p (u r) := by linarith
    have hsp : u r * signedPower p (u r) = |u r| ^ (p + 1) :=
      mul_signedPower_eq_abs_rpow (by linarith) (u r)
    rw [hu'']
    calc (2 * r * u r + r ^ 2 * deriv u r) * deriv u r +
          r ^ 2 * u r * (-(2 / r * deriv u r) + lam * u r - μ * signedPower p (u r))
        = r ^ 2 * (deriv u r) ^ 2 + lam * r ^ 2 * (u r) ^ 2 -
            μ * r ^ 2 * (u r * signedPower p (u r)) := by
          field_simp [hr.1.ne']
          ring
      _ = r ^ 2 * (deriv u r) ^ 2 + lam * r ^ 2 * (u r) ^ 2 - μ * r ^ 2 * |u r| ^ (p + 1) := by
          rw [hsp]
  have hF_mono : MonotoneOn F (Set.Icc 0 ρ) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 ρ) hF_cont.continuousOn
      (fun r hr ↦ ?_) (fun r hr ↦ ?_)
    · rw [interior_Icc] at hr
      exact (hF_deriv r hr).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hr
      rw [(hF_deriv r hr).deriv]
      have hnonneg1 : 0 ≤ r ^ 2 * (deriv u r) ^ 2 := by positivity
      have hnonneg2 : 0 ≤ lam * r ^ 2 * (u r) ^ 2 := by positivity
      have hnonpos3 : μ * r ^ 2 * |u r| ^ (p + 1) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg hμ (sq_nonneg r))
          (Real.rpow_nonneg (abs_nonneg _) _)
      linarith
  have hF0 : F 0 = 0 := by simp [F]
  have hFρ : F ρ = 0 := by simp [F, hu.eval_radius]
  have hF_eq0 : ∀ r ∈ Set.Icc 0 ρ, F r = 0 := fun r hr ↦
    le_antisymm (hFρ ▸ hF_mono hr (right_mem_Icc.mpr hρ.le) hr.2)
      (hF0 ▸ hF_mono (left_mem_Icc.mpr hρ.le) hr hr.1)
  have hu'_zero : ∀ r ∈ Set.Ioo 0 ρ, deriv u r = 0 := by
    intro r hr
    have hev : F =ᶠ[𝓝 r] 0 := by
      filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs
      exact hF_eq0 s (Ioo_subset_Icc_self hs)
    have hd0 : deriv F r = 0 := by rw [hev.deriv_eq]; simp
    have hd_val := (hF_deriv r hr).deriv
    rw [hd0] at hd_val
    have hnonneg2 : 0 ≤ lam * r ^ 2 * (u r) ^ 2 := by positivity
    have hnonpos3 : μ * r ^ 2 * |u r| ^ (p + 1) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg hμ (sq_nonneg r))
        (Real.rpow_nonneg (abs_nonneg _) _)
    have hsq_le : r ^ 2 * (deriv u r) ^ 2 ≤ 0 := by linarith
    have hsq_eq : r ^ 2 * (deriv u r) ^ 2 = 0 := le_antisymm hsq_le (by positivity)
    rcases mul_eq_zero.mp hsq_eq with hr2 | hdu2
    · exact absurd (sq_eq_zero_iff.mp hr2) hr.1.ne'
    · exact sq_eq_zero_iff.mp hdu2
  exact eq_zero_of_const_deriv_zero_right hρ hu.contDiff_two.continuous.continuousOn
    hu_diff.differentiableOn hu'_zero hu.eval_radius

/-- Nonexistence of positive-origin `P`-nodal radial solutions in the defocusing regime
(`μ ≤ 0`). -/
theorem not_isRadialNodalPowerSol_of_nonpos {ρ p lam μ : ℝ} (hρ : 0 < ρ) (hp : 1 ≤ p)
    (hlam : 0 ≤ lam) (hμ : μ ≤ 0) (P : ℕ) (u : ℝ → ℝ) :
    ¬ IsRadialNodalPowerSol ρ p lam μ P u := by
  rintro ⟨hu_sol, _, hu0_pos⟩
  have h0 := eq_zero_on_Icc_of_isRadialPowerBallSol_of_nonpos hρ hp hlam hμ hu_sol 0
    (left_mem_Icc.mpr hρ.le)
  linarith

/-- **Radial non-degeneracy of the zero solution**: for `ρ > 0`, `p > 1`, and `λ ≥ 0`, the trivial
profile `u ≡ 0` is radially non-degenerate on `B_ρ`. -/
theorem isRadialPowerNonDegenerate_zero {ρ p lam μ : ℝ} (hρ : 0 < ρ) (hp : 1 < p)
    (hlam : 0 ≤ lam) :
    IsRadialPowerNonDegenerate ρ p lam μ 0 := by
  intro v hv
  have hp1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp.ne'
  have hv_sol : IsRadialPowerBallSol ρ p lam 0 v :=
    ⟨hv.contDiff_two, hv.deriv_zero, hv.eval_radius, fun r hr ↦ by
      simpa only [Pi.zero_apply, abs_zero, Real.zero_rpow hp1, mul_zero, zero_mul] using
        hv.eq_on_Ioo r hr⟩
  exact eq_zero_on_Icc_of_isRadialPowerBallSol_of_nonpos hρ hp.le hlam le_rfl hv_sol

/-- **Critical and supercritical Pohozaev nonexistence**: for `ρ > 0`, `p ≥ 5`, `λ > 0`, and
`μ ≥ 0`, every classical radial solution `u` on `B_ρ` vanishes identically on `[0, ρ]`. -/
theorem eq_zero_on_Icc_of_isRadialPowerBallSol_of_five_le {ρ p lam μ : ℝ} (hρ : 0 < ρ)
    (hp : 5 ≤ p) (hlam : 0 < lam) (hμ : 0 ≤ μ) {u : ℝ → ℝ}
    (hu : IsRadialPowerBallSol ρ p lam μ u) :
    ∀ r ∈ Set.Icc 0 ρ, u r = 0 := by
  have hp1 : 1 ≤ p := by linarith
  have hp_pos : 0 < p + 1 := by linarith
  have hu1 : ContDiff ℝ 1 (deriv u) := (show ContDiff ℝ (1 + 1) u from hu.contDiff_two).deriv'
  have hu_diff : Differentiable ℝ u :=
    ((show ContDiff ℝ (1 + 1) u from hu.contDiff_two).of_le (by simp)).differentiable one_ne_zero
  let P : ℝ → ℝ := fun r ↦
    (1 / 2) * r ^ 3 * (deriv u r) ^ 2 + (1 / 2) * r ^ 2 * u r * deriv u r -
      (lam / 2) * r ^ 3 * (u r) ^ 2 + (μ / (p + 1)) * r ^ 3 * |u r| ^ (p + 1)
  have hP_cont : Continuous P := by
    have hc1 : Continuous (fun r ↦ (1 / 2) * r ^ 3 * (deriv u r) ^ 2) :=
      (continuous_const.mul (continuous_id.pow 3)).mul (hu1.continuous.pow 2)
    have hc2 : Continuous (fun r ↦ (1 / 2) * r ^ 2 * u r * deriv u r) :=
      (((continuous_const.mul (continuous_id.pow 2)).mul hu.contDiff_two.continuous)).mul
        hu1.continuous
    have hc3 : Continuous (fun r ↦ (lam / 2) * r ^ 3 * (u r) ^ 2) :=
      (continuous_const.mul (continuous_id.pow 3)).mul (hu.contDiff_two.continuous.pow 2)
    have hc4 : Continuous (fun r ↦ (μ / (p + 1)) * r ^ 3 * |u r| ^ (p + 1)) :=
      (continuous_const.mul (continuous_id.pow 3)).mul
        ((hu.contDiff_two.continuous.abs).rpow_const fun _ ↦ Or.inr hp_pos.le)
    exact ((hc1.add hc2).sub hc3).add hc4
  have hP_deriv : ∀ r ∈ Set.Ioo 0 ρ,
      HasDerivAt P (-lam * r ^ 2 * (u r) ^ 2 -
        (p - 5) / (2 * (p + 1)) * μ * r ^ 2 * |u r| ^ (p + 1)) r := by
    intro r hr
    have hdu := (hu_diff r).hasDerivAt
    have hddu := (hu1.differentiable one_ne_zero r).hasDerivAt
    have hd_r2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * r) r := by
      simpa using hasDerivAt_pow 2 r
    have hd_r3 : HasDerivAt (fun s : ℝ ↦ s ^ 3) (3 * r ^ 2) r := by
      simpa using hasDerivAt_pow 3 r
    have hd_u2 : HasDerivAt (fun s ↦ (u s) ^ 2) (2 * u r * deriv u r) r := by
      convert hdu.pow 2 using 1
      ring
    have hd_du2 : HasDerivAt (fun s ↦ (deriv u s) ^ 2) (2 * deriv u r * deriv (deriv u) r) r := by
      convert hddu.pow 2 using 1
      ring
    have hd_abs : HasDerivAt (fun s ↦ |u s| ^ (p + 1))
        ((p + 1) * signedPower p (u r) * deriv u r) r := by
      have hcomp := HasDerivAt.comp (h₂ := fun t : ℝ ↦ |t| ^ (p + 1)) r
        (hasDerivAt_abs_rpow_add_one hp1 (u r)) hdu
      exact hcomp.congr_deriv (by ring)
    have ht1 : HasDerivAt (fun s ↦ (1 / 2) * s ^ 3 * (deriv u s) ^ 2)
        (((1 / 2) * (3 * r ^ 2)) * (deriv u r) ^ 2 +
          ((1 / 2) * r ^ 3) * (2 * deriv u r * deriv (deriv u) r)) r :=
      (hd_r3.const_mul (1 / 2)).mul hd_du2
    have ht2 : HasDerivAt (fun s ↦ (1 / 2) * s ^ 2 * u s * deriv u s)
        ((((1 / 2) * (2 * r)) * u r + ((1 / 2) * r ^ 2) * deriv u r) * deriv u r +
          ((1 / 2) * r ^ 2 * u r) * deriv (deriv u) r) r :=
      ((hd_r2.const_mul (1 / 2)).mul hdu).mul hddu
    have ht3 : HasDerivAt (fun s ↦ (lam / 2) * s ^ 3 * (u s) ^ 2)
        (((lam / 2) * (3 * r ^ 2)) * (u r) ^ 2 +
          ((lam / 2) * r ^ 3) * (2 * u r * deriv u r)) r :=
      (hd_r3.const_mul (lam / 2)).mul hd_u2
    have ht4 : HasDerivAt (fun s ↦ (μ / (p + 1)) * s ^ 3 * |u s| ^ (p + 1))
        (((μ / (p + 1)) * (3 * r ^ 2)) * |u r| ^ (p + 1) +
          ((μ / (p + 1)) * r ^ 3) * ((p + 1) * signedPower p (u r) * deriv u r)) r :=
      (hd_r3.const_mul (μ / (p + 1))).mul hd_abs
    refine (((ht1.add ht2).sub ht3).add ht4).congr_deriv ?_
    have heq := hu.eq_on_Ioo r hr
    rw [radialLaplacian3D_def] at heq
    have hu'' : deriv (deriv u) r =
        -(2 / r * deriv u r) + lam * u r - μ * signedPower p (u r) := by linarith
    have hsp : u r * signedPower p (u r) = |u r| ^ (p + 1) :=
      mul_signedPower_eq_abs_rpow (by linarith) (u r)
    rw [hu'']
    calc ((1 / 2) * (3 * r ^ 2) * (deriv u r) ^ 2 +
            (1 / 2) * r ^ 3 * (2 * deriv u r *
              (-(2 / r * deriv u r) + lam * u r - μ * signedPower p (u r)))) +
          (((1 / 2) * (2 * r) * u r + (1 / 2) * r ^ 2 * deriv u r) * deriv u r +
            (1 / 2) * r ^ 2 * u r *
              (-(2 / r * deriv u r) + lam * u r - μ * signedPower p (u r))) -
          ((lam / 2) * (3 * r ^ 2) * (u r) ^ 2 + (lam / 2) * r ^ 3 * (2 * u r * deriv u r)) +
          ((μ / (p + 1)) * (3 * r ^ 2) * |u r| ^ (p + 1) +
            (μ / (p + 1)) * r ^ 3 * ((p + 1) * signedPower p (u r) * deriv u r))
        = -lam * r ^ 2 * (u r) ^ 2 +
            (3 * (μ / (p + 1)) * r ^ 2 * |u r| ^ (p + 1) -
              (1 / 2) * μ * r ^ 2 * (u r * signedPower p (u r))) := by
          field_simp [hr.1.ne', hp_pos.ne']
          ring
      _ = -lam * r ^ 2 * (u r) ^ 2 - (p - 5) / (2 * (p + 1)) * μ * r ^ 2 * |u r| ^ (p + 1) := by
          rw [hsp]
          field_simp [hp_pos.ne']
          ring
  have hP_anti : AntitoneOn P (Set.Icc 0 ρ) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 ρ) hP_cont.continuousOn
      (fun r hr ↦ ?_) (fun r hr ↦ ?_)
    · rw [interior_Icc] at hr
      exact (hP_deriv r hr).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hr
      rw [(hP_deriv r hr).deriv]
      have hterm1 : 0 ≤ lam * r ^ 2 * (u r) ^ 2 := by positivity
      have hcoef : 0 ≤ (p - 5) / (2 * (p + 1)) :=
        div_nonneg (by linarith) (by positivity)
      have hterm2 : 0 ≤ (p - 5) / (2 * (p + 1)) * μ * r ^ 2 * |u r| ^ (p + 1) :=
        mul_nonneg (mul_nonneg (mul_nonneg hcoef hμ) (sq_nonneg r))
          (Real.rpow_nonneg (abs_nonneg _) _)
      linarith
  have hP0 : P 0 = 0 := by simp [P]
  have hPρ_nonneg : 0 ≤ P ρ := by
    have hPρ : P ρ = (1 / 2) * ρ ^ 3 * (deriv u ρ) ^ 2 := by
      simp [P, hu.eval_radius, Real.zero_rpow hp_pos.ne']
    rw [hPρ]
    positivity
  have hP_eq0 : ∀ r ∈ Set.Icc 0 ρ, P r = 0 := fun r hr ↦
    le_antisymm (hP0 ▸ hP_anti (left_mem_Icc.mpr hρ.le) hr hr.1)
      (hPρ_nonneg.trans (hP_anti hr (right_mem_Icc.mpr hρ.le) hr.2))
  have hu_Ioo : ∀ r ∈ Set.Ioo 0 ρ, u r = 0 := by
    intro r hr
    have hev : P =ᶠ[𝓝 r] 0 := by
      filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs
      exact hP_eq0 s (Ioo_subset_Icc_self hs)
    have hd0 : deriv P r = 0 := by rw [hev.deriv_eq]; simp
    have hd_val := (hP_deriv r hr).deriv
    rw [hd0] at hd_val
    have hcoef : 0 ≤ (p - 5) / (2 * (p + 1)) := div_nonneg (by linarith) (by positivity)
    have hterm2 : 0 ≤ (p - 5) / (2 * (p + 1)) * μ * r ^ 2 * |u r| ^ (p + 1) :=
      mul_nonneg (mul_nonneg (mul_nonneg hcoef hμ) (sq_nonneg r))
        (Real.rpow_nonneg (abs_nonneg _) _)
    have hle0 : lam * r ^ 2 * (u r) ^ 2 ≤ 0 := by linarith
    have heq0 : lam * r ^ 2 * (u r) ^ 2 = 0 := le_antisymm hle0 (by positivity)
    rcases mul_eq_zero.mp heq0 with hlr2 | hu2
    · rcases mul_eq_zero.mp hlr2 with hlam0 | hr2
      · exact absurd hlam0 hlam.ne'
      · exact absurd (sq_eq_zero_iff.mp hr2) hr.1.ne'
    · exact sq_eq_zero_iff.mp hu2
  intro r hr
  rcases eq_or_lt_of_le hr.1 with rfl | hr0
  · have hlim : Tendsto u (𝓝[>] 0) (𝓝 (u 0)) :=
      (hu.contDiff_two.continuous.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
    have hev0 : u =ᶠ[𝓝[>] (0 : ℝ)] 0 := by
      filter_upwards [Ioo_mem_nhdsGT hρ] with s hs
      exact hu_Ioo s hs
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hev0.symm)
  · rcases eq_or_lt_of_le hr.2 with rfl | hrρ
    · exact hu.eval_radius
    · exact hu_Ioo r ⟨hr0, hrρ⟩

/-- Sharpness of `p < 5`: for `ρ > 0`, `p ≥ 5`, `λ > 0`, and `μ ≥ 0`, no positive-origin `P`-nodal
classical radial solution exists on `B_ρ`. -/
theorem not_isRadialNodalPowerSol_of_five_le {ρ p lam μ : ℝ} (hρ : 0 < ρ) (hp : 5 ≤ p)
    (hlam : 0 < lam) (hμ : 0 ≤ μ) (P : ℕ) (u : ℝ → ℝ) :
    ¬ IsRadialNodalPowerSol ρ p lam μ P u := by
  rintro ⟨hu_sol, _, hu0_pos⟩
  have h0 := eq_zero_on_Icc_of_isRadialPowerBallSol_of_five_le hρ hp hlam hμ hu_sol 0
    (left_mem_Icc.mpr hρ.le)
  linarith

/-- Radial Dirichlet fundamental eigenmode `φ_c(r) = c * sinc(π r / ρ)` on `B_ρ`. -/
def radialSincEigenmode (ρ c r : ℝ) : ℝ :=
  c * Real.sinc (Real.pi / ρ * r)

private lemma contDiff_sinc : ContDiff ℝ ∞ Real.sinc := by
  rw [Real.sinc_eq_dslope]
  exact ((Real.analyticOnNhd_sin).dslope 0).contDiff

private lemma deriv_sinc_zero : deriv Real.sinc 0 = 0 := by
  have hd : HasDerivAt Real.sinc (deriv Real.sinc 0) (-(0 : ℝ)) := by
    simpa only [neg_zero] using
      ((contDiff_sinc.of_le (by simp)).differentiable one_ne_zero (0 : ℝ)).hasDerivAt
  have hneg : HasDerivAt Real.sinc (-deriv Real.sinc 0) 0 := by
    simpa only [Function.comp_def, Real.sinc_neg, mul_neg, mul_one] using
      hd.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
  linarith [hneg.deriv]

private lemma mul_sinc_eq_sin (x : ℝ) : x * Real.sinc x = Real.sin x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [Real.sinc_of_ne_zero hx, mul_div_cancel₀ _ hx]

private lemma radialLaplacian3D_sinc {x : ℝ} (hx : x ≠ 0) :
    radialLaplacian3D Real.sinc x = -Real.sinc x := by
  have hs1 : ContDiff ℝ 1 (deriv Real.sinc) :=
    ((contDiff_sinc.of_le (show (2 : WithTop ℕ∞) ≤ ∞ by simp)) :
      ContDiff ℝ (1 + 1) Real.sinc).deriv'
  have hd_sinc : ∀ y, HasDerivAt Real.sinc (deriv Real.sinc y) y :=
    fun y ↦ ((contDiff_sinc.of_le (by simp)).differentiable one_ne_zero y).hasDerivAt
  have h1 : ∀ y, y * deriv Real.sinc y + Real.sinc y = Real.cos y := by
    intro y
    have hd_lhs : HasDerivAt (fun z ↦ z * Real.sinc z)
        (1 * Real.sinc y + y * deriv Real.sinc y) y :=
      (hasDerivAt_id y).mul (hd_sinc y)
    have hd_rhs : HasDerivAt (fun z ↦ z * Real.sinc z) (Real.cos y) y := by
      simpa [mul_sinc_eq_sin] using Real.hasDerivAt_sin y
    linarith [hd_lhs.unique hd_rhs]
  have hd_lhs2 : HasDerivAt (fun y ↦ y * deriv Real.sinc y + Real.sinc y)
      ((1 * deriv Real.sinc x + x * deriv (deriv Real.sinc) x) + deriv Real.sinc x) x :=
    ((hasDerivAt_id x).mul (hs1.differentiable one_ne_zero x).hasDerivAt).add (hd_sinc x)
  have hd_rhs2 : HasDerivAt (fun y ↦ y * deriv Real.sinc y + Real.sinc y) (-Real.sin x) x := by
    simpa [h1] using Real.hasDerivAt_cos x
  have h2 : x * deriv (deriv Real.sinc) x + 2 * deriv Real.sinc x = -x * Real.sinc x := by
    have hEq := hd_lhs2.unique hd_rhs2
    rw [← mul_sinc_eq_sin x] at hEq
    linarith
  rw [radialLaplacian3D_def]
  have hdiv : deriv (deriv Real.sinc) x + 2 / x * deriv Real.sinc x =
      (x * deriv (deriv Real.sinc) x + 2 * deriv Real.sinc x) / x := by
    field_simp [hx]
  rw [hdiv, h2]
  field_simp [hx]

/-- At the linear exponent `p = 1` and resonant parameter `μ = λ + (π / ρ)^2`, for every `c > 0`,
`radialSincEigenmode ρ c` is a positive-origin `0`-nodal classical radial solution on `B_ρ`. -/
theorem isRadialNodalPowerSol_radialSincEigenmode {ρ lam c : ℝ} (hρ : 0 < ρ) (hc : 0 < c) :
    IsRadialNodalPowerSol ρ 1 lam (lam + (Real.pi / ρ) ^ 2) 0 (radialSincEigenmode ρ c) := by
  have hω : 0 < Real.pi / ρ := div_pos Real.pi_pos hρ
  have hsinc2 : ContDiff ℝ 2 Real.sinc := contDiff_sinc.of_le (by simp)
  have hsol : IsRadialPowerBallSol ρ 1 lam (lam + (Real.pi / ρ) ^ 2)
      (radialSincEigenmode ρ c) := by
    refine ⟨contDiff_two_linearScale hsinc2, ?_, ?_, fun r hr ↦ ?_⟩
    · change deriv (fun s ↦ c * Real.sinc (Real.pi / ρ * s)) 0 = 0
      rw [deriv_linearScale hsinc2 0, mul_zero, deriv_sinc_zero, mul_zero]
    · simp [radialSincEigenmode, div_mul_cancel₀ Real.pi hρ.ne',
        Real.sinc_of_ne_zero Real.pi_ne_zero]
    · change -radialLaplacian3D (fun s ↦ c * Real.sinc (Real.pi / ρ * s)) r +
          lam * radialSincEigenmode ρ c r =
        (lam + (Real.pi / ρ) ^ 2) * signedPower 1 (radialSincEigenmode ρ c r)
      rw [radialLaplacian3D_linearScale hω.ne' hsinc2 r,
        radialLaplacian3D_sinc (mul_ne_zero hω.ne' hr.1.ne'), signedPower_one]
      simp only [radialSincEigenmode]
      ring
  have hpos_Ioo : ∀ r ∈ Set.Ioo 0 ρ, 0 < radialSincEigenmode ρ c r := by
    intro r hr
    have harg_pos : 0 < Real.pi / ρ * r := mul_pos hω hr.1
    have harg_lt : |Real.pi / ρ * r| < Real.pi := by
      rw [abs_of_pos harg_pos, div_mul_eq_mul_div, div_lt_iff₀ hρ]
      exact mul_lt_mul_of_pos_left hr.2 Real.pi_pos
    exact mul_pos hc (Real.sinc_pos harg_lt)
  have halt0 : HasRadialNodalAlternation (Set.Ioo 0 ρ) (radialSincEigenmode ρ c) 0 := by
    refine ⟨fun _ ↦ ρ / 2, fun _ ↦ ⟨by linarith, by linarith, by linarith⟩,
      fun i j hij ↦ absurd (Fin.ext (by omega)) hij.ne, fun j ↦ Fin.elim0 j⟩
  have hmax0 : HasAtMostRadialNodes (Set.Ioo 0 ρ) (radialSincEigenmode ρ c) 0 := by
    intro k ⟨x, hmem, _, halt⟩
    by_contra! hk
    have h0 : Fin k := ⟨0, hk⟩
    have hprod_pos : 0 < radialSincEigenmode ρ c (x h0.castSucc) *
        radialSincEigenmode ρ c (x h0.succ) :=
      mul_pos (hpos_Ioo _ (hmem h0.castSucc).2) (hpos_Ioo _ (hmem h0.succ).2)
    exact (lt_asymm hprod_pos (halt h0)).elim
  exact ⟨hsol, ⟨halt0, hmax0⟩, by simp [radialSincEigenmode, hc]⟩

/-- Distinct amplitudes `c₁ ≠ c₂` give distinct radial eigenmode profiles (`φ_{c₁}(0) ≠ φ_{c₂}(0)`),
refuting uniqueness at `p = 1`. -/
theorem radialSincEigenmode_ne_of_ne (ρ : ℝ) {c₁ c₂ : ℝ} (hc : c₁ ≠ c₂) :
    radialSincEigenmode ρ c₁ ≠ radialSincEigenmode ρ c₂ := by
  intro hEq
  have h0 := congrFun hEq 0
  simp only [radialSincEigenmode, mul_zero, Real.sinc_zero, mul_one] at h0
  exact hc h0

/-- Sharpness of `p > 1` for radial non-degeneracy: at `p = 1` and `μ = λ + (π / ρ)^2`, every
`radialSincEigenmode ρ c` fails to be radially non-degenerate on `B_ρ`. -/
theorem not_isRadialPowerNonDegenerate_radialSincEigenmode {ρ lam : ℝ} (hρ : 0 < ρ) (c : ℝ) :
    ¬ IsRadialPowerNonDegenerate ρ 1 lam (lam + (Real.pi / ρ) ^ 2) (radialSincEigenmode ρ c) := by
  intro hnd
  have hv_nodal := isRadialNodalPowerSol_radialSincEigenmode (lam := lam) hρ zero_lt_one
  have hv_lin : IsRadialPowerLinearizedSol ρ 1 lam (lam + (Real.pi / ρ) ^ 2)
      (radialSincEigenmode ρ c) (radialSincEigenmode ρ 1) := by
    refine ⟨hv_nodal.1.contDiff_two, hv_nodal.1.deriv_zero, hv_nodal.1.eval_radius, fun r hr ↦ ?_⟩
    have heq := hv_nodal.1.eq_on_Ioo r hr
    rw [signedPower_one] at heq
    simpa [sub_self, Real.rpow_zero, one_mul] using heq
  have h0 := hnd (radialSincEigenmode ρ 1) hv_lin 0 (left_mem_Icc.mpr hρ.le)
  simp only [radialSincEigenmode, mul_zero, Real.sinc_zero, mul_one, one_ne_zero] at h0

end BaseAndSharpness

end PaperLib.RadialNodalSchrodinger
