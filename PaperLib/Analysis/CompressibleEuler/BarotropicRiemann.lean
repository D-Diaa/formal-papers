/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CompressibleEuler.Isentropic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Order.IntermediateValue

/-!
# Barotropic Compressible Euler Equations, Riemann Invariants, and Acoustical Metric

This module develops the general barotropic (isentropic with arbitrary positive-sound-speed
equation of state) compressible Euler theory in $d$ spatial dimensions, its radial reduction,
Riemann-invariant diagonalization, genuine nonlinearity versus the Chaplygin gas, and the
acoustical Lorentzian metric:

1. **General barotropic equation of state and Riemann density integral**: for $p : \mathbb{R} \to
   \mathbb{R}$ with positive pressure derivative on $(0, \infty)$, the sound speed
   $c(\rho) = \sqrt{p'(\rho)}$, the Riemann density integral
   $F(\rho) = \int_{\rho_0}^{\rho} \frac{c(s)}{s}\,\mathrm{d}s$, strict monotonicity and openness
   of the range $F((0, \infty))$, the inverse density function $I = F^{-1}$ with
   $I'(z) = I(z) / c(I(z))$, and the Riemann invariants
   $\mathcal{R}_\pm = \frac{1}{2}(F(\rho) \pm v)$.
2. **Genuine nonlinearity and the Chaplygin gas**: the null-condition failure factor
   $1 + c'(\rho)\frac{\rho}{c(\rho)}$, exact vanishing for the Chaplygin gas
   $p(\rho) = C_1 - C_2 / \rho$ ($C_2 > 0$), and strict positivity $\frac{\gamma + 1}{2} > 0$ for
   polytropic gases $p(\rho) = C \rho^\gamma$ ($C > 0$, $\gamma > 0$).
3. **Multi-dimensional and radial barotropic Euler systems**: Cartesian transport residuals, exact
   reduction on radial scalar and vector fields on `EuclideanSpace ℝ (Fin d)` with geometric
   factor $d - 1$, characteristic directional derivatives $L$ and $\underline{L}$, equivalence
   with the diagonal Riemann-invariant system, and discrete time-reversal symmetry.
4. **Acoustical Lorentzian bilinear form**: the solution-dependent acoustical metric on
   $\mathbb{R} \times \mathbb{R}^d$, unit timelike character and constant-time orthogonality of
   the material vector $(1, \mathbf{v})$, positive definiteness on constant-time tangent spaces,
   and radial null-cone identities.

## Main declarations

* `CompressibleEuler.barotropicSoundSpeed`, `CompressibleEuler.IsPositiveSoundEOS`
* `CompressibleEuler.riemannDensityIntegral`, `CompressibleEuler.invRiemannDensity`
* `CompressibleEuler.riemannInvariantPlus`, `CompressibleEuler.riemannInvariantMinus`
* `CompressibleEuler.genuineNonlinearityFactor`, `CompressibleEuler.chaplyginPressure`,
  `CompressibleEuler.genuineNonlinearityFactor_chaplyginPressure`,
  `CompressibleEuler.genuineNonlinearityFactor_isenPressure`
* `CompressibleEuler.barotropicVelResidual`, `CompressibleEuler.barotropicDensityResidual`,
  `CompressibleEuler.radialBarotropicVelResidual`,
  `CompressibleEuler.radialBarotropicDensityResidual`,
  `CompressibleEuler.IsRadialBarotropicEulerJet`,
  `CompressibleEuler.isRadialBarotropicEulerJet_iff_riemannTransport`
* `CompressibleEuler.acousticalBilin`, `CompressibleEuler.acousticalBilin_material_right`,
  `CompressibleEuler.acousticalBilin_spatial_pos`, `CompressibleEuler.acousticalBilin_radialNull`
-/

public section

noncomputable section

namespace CompressibleEuler

open Filter Interval MeasureTheory Set Topology

/-! ### 1. Barotropic Sound Speed and Riemann Density Integral -/

section BarotropicThermodynamics

/-- Local barotropic speed of sound $c(\rho) = \sqrt{p'(\rho)}$ associated to a pressure law
$p : \mathbb{R} \to \mathbb{R}$. -/
def barotropicSoundSpeed (p : ℝ → ℝ) (ρ : ℝ) : ℝ :=
  Real.sqrt (deriv p ρ)

/-- Unfolding lemma for `CompressibleEuler.barotropicSoundSpeed`. -/
theorem barotropicSoundSpeed_def (p : ℝ → ℝ) (ρ : ℝ) :
    barotropicSoundSpeed p ρ = Real.sqrt (deriv p ρ) := by
  rfl

@[simp]
theorem barotropicSoundSpeed_nonneg (p : ℝ → ℝ) (ρ : ℝ) :
    0 ≤ barotropicSoundSpeed p ρ :=
  Real.sqrt_nonneg _

/-- Predicate asserting that $p : \mathbb{R} \to \mathbb{R}$ is a $C^k$ barotropic equation of
state on $(0, \infty)$ with strictly positive pressure derivative $p'(\rho) > 0$. -/
def IsPositiveSoundEOS (k : WithTop ℕ∞) (p : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ k p (Ioi 0) ∧ ∀ ρ > 0, 0 < deriv p ρ

/-- Unfolding lemma for `CompressibleEuler.IsPositiveSoundEOS`. -/
theorem isPositiveSoundEOS_def (k : WithTop ℕ∞) (p : ℝ → ℝ) :
    IsPositiveSoundEOS k p ↔ ContDiffOn ℝ k p (Ioi 0) ∧ ∀ ρ > 0, 0 < deriv p ρ := by
  rfl

@[simp, grind =]
theorem isPositiveSoundEOS_iff (k : WithTop ℕ∞) (p : ℝ → ℝ) :
    IsPositiveSoundEOS k p ↔ ContDiffOn ℝ k p (Ioi 0) ∧ ∀ ρ > 0, 0 < deriv p ρ := by
  rfl

/-- Strict positivity of `barotropicSoundSpeed` on $(0, \infty)$ under `IsPositiveSoundEOS`. -/
theorem barotropicSoundSpeed_pos {k : WithTop ℕ∞} {p : ℝ → ℝ}
    (hp : IsPositiveSoundEOS k p) {ρ : ℝ} (hρ : 0 < ρ) :
    0 < barotropicSoundSpeed p ρ :=
  Real.sqrt_pos.mpr (hp.2 ρ hρ)

/-- Squared sound speed recovers $p'(\rho)$ whenever $p'(\rho) \ge 0$. -/
theorem barotropicSoundSpeed_sq {p : ℝ → ℝ} {ρ : ℝ} (h : 0 ≤ deriv p ρ) :
    barotropicSoundSpeed p ρ ^ 2 = deriv p ρ := by
  rw [barotropicSoundSpeed_def]
  exact Real.sq_sqrt h

/-- Continuity of `barotropicSoundSpeed p` on $(0, \infty)$ when $p$ is $C^1$ on $(0, \infty)$. -/
theorem continuousOn_barotropicSoundSpeed {k : WithTop ℕ∞} {p : ℝ → ℝ}
    (hk : 1 ≤ k) (hp : ContDiffOn ℝ k p (Ioi 0)) :
    ContinuousOn (barotropicSoundSpeed p) (Ioi 0) :=
  Real.continuous_sqrt.comp_continuousOn (hp.continuousOn_deriv_of_isOpen isOpen_Ioi hk)

/-- Barotropic Riemann density integral
$F(\rho) = \int_{\rho_0}^{\rho} \frac{c(s)}{s}\,\mathrm{d}s$. -/
def riemannDensityIntegral (p : ℝ → ℝ) (ρ₀ ρ : ℝ) : ℝ :=
  ∫ s in ρ₀..ρ, barotropicSoundSpeed p s / s

/-- Unfolding lemma for `CompressibleEuler.riemannDensityIntegral`. -/
theorem riemannDensityIntegral_def (p : ℝ → ℝ) (ρ₀ ρ : ℝ) :
    riemannDensityIntegral p ρ₀ ρ = ∫ s in ρ₀..ρ, barotropicSoundSpeed p s / s := by
  rfl

@[simp, grind =]
theorem riemannDensityIntegral_self (p : ℝ → ℝ) (ρ₀ : ℝ) :
    riemannDensityIntegral p ρ₀ ρ₀ = 0 := by
  rw [riemannDensityIntegral_def]
  exact intervalIntegral.integral_same

private lemma continuousOn_soundSpeed_div_id {k : WithTop ℕ∞} {p : ℝ → ℝ}
    (hk : 1 ≤ k) (hp : IsPositiveSoundEOS k p) :
    ContinuousOn (fun s ↦ barotropicSoundSpeed p s / s) (Ioi 0) :=
  (continuousOn_barotropicSoundSpeed hk hp.1).div continuousOn_id fun _ hs ↦ ne_of_gt hs

/-- Fundamental theorem of calculus for `riemannDensityIntegral`:
$F'(\rho) = c(\rho) / \rho$ for $\rho_0 > 0$ and $\rho > 0$. -/
theorem hasDerivAt_riemannDensityIntegral {k : WithTop ℕ∞} {p : ℝ → ℝ}
    (hk : 1 ≤ k) (hp : IsPositiveSoundEOS k p) {ρ₀ ρ : ℝ} (hρ₀ : 0 < ρ₀) (hρ : 0 < ρ) :
    HasDerivAt (riemannDensityIntegral p ρ₀) (barotropicSoundSpeed p ρ / ρ) ρ := by
  have hcont := continuousOn_soundSpeed_div_id hk hp
  have huIcc : uIcc ρ₀ ρ ⊆ Ioi 0 := fun s hs ↦ lt_of_lt_of_le (lt_min hρ₀ hρ) hs.1
  have hint : IntervalIntegrable (fun s ↦ barotropicSoundSpeed p s / s) volume ρ₀ ρ :=
    (hcont.mono huIcc).intervalIntegrable
  have hmeas : StronglyMeasurableAtFilter (fun s ↦ barotropicSoundSpeed p s / s) (𝓝 ρ) volume :=
    ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi hcont ρ hρ
  have hcontAt : ContinuousAt (fun s ↦ barotropicSoundSpeed p s / s) ρ :=
    hcont.continuousAt (isOpen_Ioi.mem_nhds hρ)
  exact intervalIntegral.integral_hasDerivAt_right hint hmeas hcontAt

/-- Strict monotonicity of `riemannDensityIntegral p ρ₀` on $(0, \infty)$. -/
theorem strictMonoOn_riemannDensityIntegral {k : WithTop ℕ∞} {p : ℝ → ℝ}
    (hk : 1 ≤ k) (hp : IsPositiveSoundEOS k p) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) :
    StrictMonoOn (riemannDensityIntegral p ρ₀) (Ioi 0) := by
  have hdiff : DifferentiableOn ℝ (riemannDensityIntegral p ρ₀) (Ioi 0) := fun x hx ↦
    (hasDerivAt_riemannDensityIntegral hk hp hρ₀ hx).differentiableAt.differentiableWithinAt
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) hdiff.continuousOn ?_
  intro x hx
  rw [interior_Ioi] at hx
  rw [(hasDerivAt_riemannDensityIntegral hk hp hρ₀ hx).deriv]
  exact div_pos (barotropicSoundSpeed_pos hp hx) hx

/-- Injectivity of `riemannDensityIntegral p ρ₀` on $(0, \infty)$. -/
theorem injOn_riemannDensityIntegral {k : WithTop ℕ∞} {p : ℝ → ℝ}
    (hk : 1 ≤ k) (hp : IsPositiveSoundEOS k p) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) :
    InjOn (riemannDensityIntegral p ρ₀) (Ioi 0) :=
  (strictMonoOn_riemannDensityIntegral hk hp hρ₀).injOn

/-- Inverse Riemann density function $I = (F|_{(0, \infty)})^{-1}$. -/
def invRiemannDensity (p : ℝ → ℝ) (ρ₀ z : ℝ) : ℝ :=
  Function.invFunOn (riemannDensityIntegral p ρ₀) (Ioi 0) z

/-- Unfolding lemma for `CompressibleEuler.invRiemannDensity`. -/
theorem invRiemannDensity_def (p : ℝ → ℝ) (ρ₀ z : ℝ) :
    invRiemannDensity p ρ₀ z = Function.invFunOn (riemannDensityIntegral p ρ₀) (Ioi 0) z := by
  rfl

/-- Left-inverse identity $I(F(\rho)) = \rho$ for $\rho > 0$. -/
theorem invRiemannDensity_riemannDensityIntegral {k : WithTop ℕ∞} {p : ℝ → ℝ}
    (hk : 1 ≤ k) (hp : IsPositiveSoundEOS k p) {ρ₀ ρ : ℝ} (hρ₀ : 0 < ρ₀) (hρ : 0 < ρ) :
    invRiemannDensity p ρ₀ (riemannDensityIntegral p ρ₀ ρ) = ρ := by
  rw [invRiemannDensity_def]
  have hinj := injOn_riemannDensityIntegral hk hp hρ₀
  have hmem : Function.invFunOn (riemannDensityIntegral p ρ₀) (Ioi 0)
      (riemannDensityIntegral p ρ₀ ρ) ∈ Ioi (0 : ℝ) :=
    Function.invFunOn_mem ⟨ρ, hρ, rfl⟩
  have heq : riemannDensityIntegral p ρ₀
      (Function.invFunOn (riemannDensityIntegral p ρ₀) (Ioi 0)
        (riemannDensityIntegral p ρ₀ ρ)) =
      riemannDensityIntegral p ρ₀ ρ :=
    Function.invFunOn_eq ⟨ρ, hρ, rfl⟩
  exact hinj hmem hρ heq

/-- Value at zero: $I(0) = \rho_0$ whenever $\rho_0 > 0$. -/
theorem invRiemannDensity_zero {k : WithTop ℕ∞} {p : ℝ → ℝ}
    (hk : 1 ≤ k) (hp : IsPositiveSoundEOS k p) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) :
    invRiemannDensity p ρ₀ 0 = ρ₀ := by
  simpa using invRiemannDensity_riemannDensityIntegral hk hp hρ₀ hρ₀

/-- Right-inverse identity $F(I(z)) = z$ on the image $F((0, \infty))$. -/
theorem riemannDensityIntegral_invRiemannDensity {p : ℝ → ℝ} {ρ₀ z : ℝ}
    (hz : z ∈ riemannDensityIntegral p ρ₀ '' Ioi 0) :
    riemannDensityIntegral p ρ₀ (invRiemannDensity p ρ₀ z) = z := by
  rw [invRiemannDensity_def]
  rcases hz with ⟨ρ, hρ, rfl⟩
  exact Function.invFunOn_eq ⟨ρ, hρ, rfl⟩

/-- Strict positivity $I(z) > 0$ on the image $F((0, \infty))$. -/
theorem invRiemannDensity_pos {p : ℝ → ℝ} {ρ₀ z : ℝ}
    (hz : z ∈ riemannDensityIntegral p ρ₀ '' Ioi 0) :
    0 < invRiemannDensity p ρ₀ z := by
  rw [invRiemannDensity_def]
  rcases hz with ⟨ρ, hρ, rfl⟩
  exact Function.invFunOn_mem ⟨ρ, hρ, rfl⟩

private lemma nhds_invFunOn_riemannDensityIntegral {k : WithTop ℕ∞} {p : ℝ → ℝ}
    (hk : 1 ≤ k) (hp : IsPositiveSoundEOS k p) {ρ₀ ρ : ℝ} (hρ₀ : 0 < ρ₀) (hρ : 0 < ρ) :
    IsOpen (riemannDensityIntegral p ρ₀ '' Ioi 0) ∧
      ContinuousAt (invRiemannDensity p ρ₀) (riemannDensityIntegral p ρ₀ ρ) ∧
      ∀ᶠ y in 𝓝 (riemannDensityIntegral p ρ₀ ρ),
        riemannDensityIntegral p ρ₀ (invRiemannDensity p ρ₀ y) = y := by
  set F := riemannDensityIntegral p ρ₀
  have hmono := strictMonoOn_riemannDensityIntegral hk hp hρ₀
  have hcont : ContinuousOn F (Ioi 0) := fun x hx ↦
    (hasDerivAt_riemannDensityIntegral hk hp hρ₀ hx).continuousAt.continuousWithinAt
  have hlocal : ∀ x > 0, ∀ ε > 0, ∃ u v, u < F x ∧ F x < v ∧
      ∀ y ∈ Ioo u v, y ∈ F '' Ioi 0 ∧ |invRiemannDensity p ρ₀ y - x| < ε := by
    intro x hx ε hε
    set δ := min (x / 2) (ε / 2)
    have hδ : 0 < δ := lt_min (half_pos hx) (half_pos hε)
    set a := x - δ
    set b := x + δ
    have ha : 0 < a := by
      have : δ ≤ x / 2 := min_le_left _ _
      linarith
    have hb : 0 < b := by linarith
    have hax : a < x := sub_lt_self x hδ
    have hxb : x < b := lt_add_of_pos_right x hδ
    have hab : a ≤ b := le_of_lt (hax.trans hxb)
    refine ⟨F a, F b, hmono ha hx hax, hmono hx hb hxb, ?_⟩
    intro y hy
    have hsub : Icc a b ⊆ Ioi 0 := fun s hs ↦ lt_of_lt_of_le ha hs.1
    have hivy : y ∈ F '' Icc a b :=
      intermediate_value_Icc hab (hcont.mono hsub) ⟨le_of_lt hy.1, le_of_lt hy.2⟩
    rcases hivy with ⟨s, hs, rfl⟩
    have hspos : 0 < s := hsub hs
    refine ⟨⟨s, hspos, rfl⟩, ?_⟩
    rw [invRiemannDensity_riemannDensityIntegral hk hp hρ₀ hspos]
    have hδ_lt : δ < ε := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε)
    rw [abs_lt]
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  refine ⟨isOpen_iff_mem_nhds.mpr ?_, Metric.continuousAt_iff.mpr ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨u, v, hu, hv, huv⟩ := hlocal x hx 1 one_pos
    exact Filter.mem_of_superset (Ioo_mem_nhds hu hv) fun y hy ↦ (huv y hy).1
  · intro ε hε
    obtain ⟨u, v, hu, hv, huv⟩ := hlocal ρ hρ ε hε
    rw [invRiemannDensity_riemannDensityIntegral hk hp hρ₀ hρ]
    obtain ⟨r, hrpos, hrsub⟩ := Metric.mem_nhds_iff.mp (Ioo_mem_nhds hu hv)
    exact ⟨r, hrpos, fun {y} hy ↦ (huv y (hrsub hy)).2⟩
  · obtain ⟨u, v, hu, hv, huv⟩ := hlocal ρ hρ 1 one_pos
    exact Filter.mem_of_superset (Ioo_mem_nhds hu hv) fun y hy ↦
      riemannDensityIntegral_invRiemannDensity (huv y hy).1

/-- Openness of the Riemann-density range $F((0, \infty))$. -/
theorem isOpen_image_riemannDensityIntegral {k : WithTop ℕ∞} {p : ℝ → ℝ}
    (hk : 1 ≤ k) (hp : IsPositiveSoundEOS k p) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) :
    IsOpen (riemannDensityIntegral p ρ₀ '' Ioi 0) :=
  (nhds_invFunOn_riemannDensityIntegral hk hp hρ₀ hρ₀).1

/-- Derivative of the inverse Riemann density function:
$I'(z) = I(z) / c(I(z))$ for $z \in F((0, \infty))$. -/
theorem hasDerivAt_invRiemannDensity {k : WithTop ℕ∞} {p : ℝ → ℝ}
    (hk : 1 ≤ k) (hp : IsPositiveSoundEOS k p) {ρ₀ z : ℝ} (hρ₀ : 0 < ρ₀)
    (hz : z ∈ riemannDensityIntegral p ρ₀ '' Ioi 0) :
    HasDerivAt (invRiemannDensity p ρ₀)
      (invRiemannDensity p ρ₀ z / barotropicSoundSpeed p (invRiemannDensity p ρ₀ z)) z := by
  have hIpos : 0 < invRiemannDensity p ρ₀ z := invRiemannDensity_pos hz
  have hFz : riemannDensityIntegral p ρ₀ (invRiemannDensity p ρ₀ z) = z :=
    riemannDensityIntegral_invRiemannDensity hz
  obtain ⟨_, hcontAt, hev⟩ := nhds_invFunOn_riemannDensityIntegral hk hp hρ₀ hIpos
  rw [hFz] at hcontAt hev
  have hf := hasDerivAt_riemannDensityIntegral hk hp hρ₀ hIpos
  have hcpos : 0 < barotropicSoundSpeed p (invRiemannDensity p ρ₀ z) :=
    barotropicSoundSpeed_pos hp hIpos
  have hf_ne : barotropicSoundSpeed p (invRiemannDensity p ρ₀ z) / invRiemannDensity p ρ₀ z ≠ 0 :=
    ne_of_gt (div_pos hcpos hIpos)
  have hinv := HasDerivAt.of_local_left_inverse hcontAt hf hf_ne hev
  exact hinv.congr_deriv (inv_div _ _)

/-- Outgoing spherical Riemann invariant
$\mathcal{R}_{(+)} = \frac{1}{2}(F(\rho) + v)$. -/
def riemannInvariantPlus (p : ℝ → ℝ) (ρ₀ ρ v : ℝ) : ℝ :=
  (riemannDensityIntegral p ρ₀ ρ + v) / 2

/-- Unfolding lemma for `CompressibleEuler.riemannInvariantPlus`. -/
theorem riemannInvariantPlus_def (p : ℝ → ℝ) (ρ₀ ρ v : ℝ) :
    riemannInvariantPlus p ρ₀ ρ v = (riemannDensityIntegral p ρ₀ ρ + v) / 2 := by
  rfl

/-- Ingoing spherical Riemann invariant
$\mathcal{R}_{(-)} = \frac{1}{2}(F(\rho) - v)$. -/
def riemannInvariantMinus (p : ℝ → ℝ) (ρ₀ ρ v : ℝ) : ℝ :=
  (riemannDensityIntegral p ρ₀ ρ - v) / 2

/-- Unfolding lemma for `CompressibleEuler.riemannInvariantMinus`. -/
theorem riemannInvariantMinus_def (p : ℝ → ℝ) (ρ₀ ρ v : ℝ) :
    riemannInvariantMinus p ρ₀ ρ v = (riemannDensityIntegral p ρ₀ ρ - v) / 2 := by
  rfl

@[simp, grind =]
theorem riemannInvariantPlus_background (p : ℝ → ℝ) (ρ₀ : ℝ) :
    riemannInvariantPlus p ρ₀ ρ₀ 0 = 0 := by
  simp [riemannInvariantPlus_def]

@[simp, grind =]
theorem riemannInvariantMinus_background (p : ℝ → ℝ) (ρ₀ : ℝ) :
    riemannInvariantMinus p ρ₀ ρ₀ 0 = 0 := by
  simp [riemannInvariantMinus_def]

@[simp, grind =]
theorem riemannInvariantPlus_sub_riemannInvariantMinus (p : ℝ → ℝ) (ρ₀ ρ v : ℝ) :
    riemannInvariantPlus p ρ₀ ρ v - riemannInvariantMinus p ρ₀ ρ v = v := by
  rw [riemannInvariantPlus_def, riemannInvariantMinus_def]; ring

@[simp, grind =]
theorem riemannInvariantPlus_add_riemannInvariantMinus (p : ℝ → ℝ) (ρ₀ ρ v : ℝ) :
    riemannInvariantPlus p ρ₀ ρ v + riemannInvariantMinus p ρ₀ ρ v =
      riemannDensityIntegral p ρ₀ ρ := by
  rw [riemannInvariantPlus_def, riemannInvariantMinus_def]; ring

/-- Recovering the fluid density $\rho = I(\mathcal{R}_{(+)} + \mathcal{R}_{(-)})$. -/
theorem invRiemannDensity_add_riemannInvariants {k : WithTop ℕ∞} {p : ℝ → ℝ}
    (hk : 1 ≤ k) (hp : IsPositiveSoundEOS k p) {ρ₀ ρ : ℝ} (hρ₀ : 0 < ρ₀) (hρ : 0 < ρ)
    (v : ℝ) :
    invRiemannDensity p ρ₀
      (riemannInvariantPlus p ρ₀ ρ v + riemannInvariantMinus p ρ₀ ρ v) = ρ := by
  rw [riemannInvariantPlus_add_riemannInvariantMinus]
  exact invRiemannDensity_riemannDensityIntegral hk hp hρ₀ hρ

/-- Sound-speed perturbation error $f(\mathcal{R}_{(+)}, \mathcal{R}_{(-)}) =
c(I(\mathcal{R}_{(+)} + \mathcal{R}_{(-)})) - c(\rho_0)$. -/
def soundSpeedPerturbation (p : ℝ → ℝ) (ρ₀ rPlus rMinus : ℝ) : ℝ :=
  barotropicSoundSpeed p (invRiemannDensity p ρ₀ (rPlus + rMinus)) - barotropicSoundSpeed p ρ₀

/-- Unfolding lemma for `CompressibleEuler.soundSpeedPerturbation`. -/
theorem soundSpeedPerturbation_def (p : ℝ → ℝ) (ρ₀ rPlus rMinus : ℝ) :
    soundSpeedPerturbation p ρ₀ rPlus rMinus =
      barotropicSoundSpeed p (invRiemannDensity p ρ₀ (rPlus + rMinus)) -
        barotropicSoundSpeed p ρ₀ := by
  rfl

/-- At $(\mathcal{R}_{(+)}, \mathcal{R}_{(-)}) = (0, 0)$, the sound-speed perturbation vanishes. -/
theorem soundSpeedPerturbation_zero {k : WithTop ℕ∞} {p : ℝ → ℝ}
    (hk : 1 ≤ k) (hp : IsPositiveSoundEOS k p) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) :
    soundSpeedPerturbation p ρ₀ 0 0 = 0 := by
  simp [soundSpeedPerturbation_def, invRiemannDensity_zero hk hp hρ₀]

end BarotropicThermodynamics

/-! ### 2. Genuine Nonlinearity Factor vs. Chaplygin and Polytropic Gases -/

section GenuineNonlinearity

/-- Barotropic genuine nonlinearity (null-condition failure) factor
$\sigma(\rho) = 1 + c'(\rho)\frac{\rho}{c(\rho)}$. -/
def genuineNonlinearityFactor (p : ℝ → ℝ) (ρ : ℝ) : ℝ :=
  1 + deriv (barotropicSoundSpeed p) ρ * (ρ / barotropicSoundSpeed p ρ)

/-- Unfolding lemma for `CompressibleEuler.genuineNonlinearityFactor`. -/
theorem genuineNonlinearityFactor_def (p : ℝ → ℝ) (ρ : ℝ) :
    genuineNonlinearityFactor p ρ =
      1 + deriv (barotropicSoundSpeed p) ρ * (ρ / barotropicSoundSpeed p ρ) := by
  rfl

/-- Chaplygin gas pressure law $p(\rho) = C_1 - C_2 / \rho$. -/
def chaplyginPressure (C₁ C₂ ρ : ℝ) : ℝ :=
  C₁ - C₂ / ρ

/-- Unfolding lemma for `CompressibleEuler.chaplyginPressure`. -/
theorem chaplyginPressure_def (C₁ C₂ ρ : ℝ) :
    chaplyginPressure C₁ C₂ ρ = C₁ - C₂ / ρ := by
  rfl

/-- Derivative of `chaplyginPressure C₁ C₂` at $\rho \ne 0$ equals $C_2 / \rho^2$. -/
theorem hasDerivAt_chaplyginPressure (C₁ C₂ : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    HasDerivAt (chaplyginPressure C₁ C₂) (C₂ / ρ ^ 2) ρ := by
  have h := (hasDerivAt_const ρ C₁).sub ((hasDerivAt_inv hρ).const_mul C₂)
  have hfun : ((fun _ : ℝ ↦ C₁) - fun y : ℝ ↦ C₂ * y⁻¹) = chaplyginPressure C₁ C₂ := by
    ext x; simp [chaplyginPressure_def, div_eq_mul_inv]
  rw [hfun] at h
  exact h.congr_deriv (by ring)

/-- Smooth positive-sound-speed equation of state property of the Chaplygin gas for $C_2 > 0$. -/
theorem isPositiveSoundEOS_chaplyginPressure (k : WithTop ℕ∞) (C₁ : ℝ) {C₂ : ℝ} (hC₂ : 0 < C₂) :
    IsPositiveSoundEOS k (chaplyginPressure C₁ C₂) := by
  refine ⟨?_, fun ρ hρ ↦ ?_⟩
  · have hdiv : ContDiffOn ℝ k (fun ρ : ℝ ↦ C₁ - C₂ / ρ) (Ioi 0) :=
      ContDiffOn.sub contDiffOn_const
        (ContDiffOn.div contDiffOn_const contDiffOn_id fun _ hx ↦ ne_of_gt hx)
    exact hdiv
  · rw [(hasDerivAt_chaplyginPressure C₁ C₂ hρ.ne').deriv]
    exact div_pos hC₂ (sq_pos_of_pos hρ)

/-- Sound speed of the Chaplygin gas for $C_2 \ge 0$ and $\rho > 0$:
$c(\rho) = \sqrt{C_2} / \rho$. -/
theorem barotropicSoundSpeed_chaplyginPressure (C₁ : ℝ) {C₂ ρ : ℝ} (hC₂ : 0 ≤ C₂) (hρ : 0 < ρ) :
    barotropicSoundSpeed (chaplyginPressure C₁ C₂) ρ = Real.sqrt C₂ / ρ := by
  rw [barotropicSoundSpeed_def, (hasDerivAt_chaplyginPressure C₁ C₂ hρ.ne').deriv,
    Real.sqrt_div hC₂, Real.sqrt_sq hρ.le]

/-- Derivative of the Chaplygin sound speed at $\rho > 0$ for $C_2 \ge 0$. -/
theorem hasDerivAt_barotropicSoundSpeed_chaplyginPressure (C₁ : ℝ) {C₂ ρ : ℝ}
    (hC₂ : 0 ≤ C₂) (hρ : 0 < ρ) :
    HasDerivAt (barotropicSoundSpeed (chaplyginPressure C₁ C₂)) (-Real.sqrt C₂ / ρ ^ 2) ρ := by
  have hloc : ∀ᶠ x in 𝓝 ρ,
      barotropicSoundSpeed (chaplyginPressure C₁ C₂) x = Real.sqrt C₂ / x := by
    filter_upwards [isOpen_Ioi.mem_nhds hρ] with x hx
    exact barotropicSoundSpeed_chaplyginPressure C₁ hC₂ hx
  have hdiv : HasDerivAt (fun x ↦ Real.sqrt C₂ / x) (-Real.sqrt C₂ / ρ ^ 2) ρ := by
    simpa [div_eq_mul_inv, neg_div, mul_neg] using (hasDerivAt_inv hρ.ne').const_mul (Real.sqrt C₂)
  exact hdiv.congr_of_eventuallyEq hloc

/-- Exact vanishing of the genuine nonlinearity factor for the Chaplygin gas:
$1 + c'(\rho)\frac{\rho}{c(\rho)} = 0$ for all $C_2 > 0$ and $\rho > 0$. -/
theorem genuineNonlinearityFactor_chaplyginPressure (C₁ : ℝ) {C₂ ρ : ℝ}
    (hC₂ : 0 < C₂) (hρ : 0 < ρ) :
    genuineNonlinearityFactor (chaplyginPressure C₁ C₂) ρ = 0 := by
  rw [genuineNonlinearityFactor_def,
    (hasDerivAt_barotropicSoundSpeed_chaplyginPressure C₁ hC₂.le hρ).deriv,
    barotropicSoundSpeed_chaplyginPressure C₁ hC₂.le hρ]
  have hsqrt : Real.sqrt C₂ ≠ 0 := (Real.sqrt_pos.mpr hC₂).ne'
  field_simp [hsqrt, hρ.ne']
  ring

/-- Smooth positive-sound-speed equation of state property of the polytropic gas
$p(\rho) = C \rho^\gamma$ for $C > 0$ and $\gamma > 0$. -/
theorem isPositiveSoundEOS_isenPressure (k : WithTop ℕ∞) {C γ : ℝ} (hC : 0 < C) (hγ : 0 < γ) :
    IsPositiveSoundEOS k (isenPressure C γ) := by
  refine ⟨?_, fun ρ hρ ↦ ?_⟩
  · have hmul : ContDiffOn ℝ k (fun ρ : ℝ ↦ C * ρ ^ γ) (Ioi 0) :=
      ContDiffOn.mul contDiffOn_const
        (ContDiffOn.rpow_const_of_ne contDiffOn_id fun _ hx ↦ ne_of_gt hx)
    have hf : (fun ρ : ℝ ↦ C * ρ ^ γ) = isenPressure C γ :=
      funext fun ρ ↦ (isenPressure_def C γ ρ).symm
    rwa [hf] at hmul
  · rw [(hasDerivAt_isenPressure hρ).deriv]
    exact isenSoundSpeedSq_pos hC hγ hρ

/-- Coincidence of `barotropicSoundSpeed (isenPressure C γ)` and `isenSoundSpeed C γ`
for $C > 0$, $\gamma > 0$, and $\rho > 0$. -/
theorem barotropicSoundSpeed_isenPressure {C γ ρ : ℝ}
    (hC : 0 < C) (hγ : 0 < γ) (hρ : 0 < ρ) :
    barotropicSoundSpeed (isenPressure C γ) ρ = isenSoundSpeed C γ ρ := by
  rw [barotropicSoundSpeed_def, (hasDerivAt_isenPressure hρ).deriv, isenSoundSpeedSq_def,
    isenSoundSpeed_def, Real.sqrt_mul (mul_pos hC hγ).le,
    Real.sqrt_eq_rpow (ρ ^ (γ - 1)), ← Real.rpow_mul hρ.le]
  ring_nf

/-- For a polytropic gas $p(\rho) = C \rho^\gamma$ ($C > 0$, $\gamma > 0$, $\rho > 0$), the
genuine nonlinearity factor is the positive constant $(\gamma + 1) / 2$. -/
theorem genuineNonlinearityFactor_isenPressure {C γ ρ : ℝ}
    (hC : 0 < C) (hγ : 0 < γ) (hρ : 0 < ρ) :
    genuineNonlinearityFactor (isenPressure C γ) ρ = (γ + 1) / 2 := by
  have hloc : ∀ᶠ x in 𝓝 ρ, barotropicSoundSpeed (isenPressure C γ) x = isenSoundSpeed C γ x := by
    filter_upwards [isOpen_Ioi.mem_nhds hρ] with x hx
    exact barotropicSoundSpeed_isenPressure hC hγ hx
  have hd : HasDerivAt (barotropicSoundSpeed (isenPressure C γ))
      (((γ - 1) / 2) * isenSoundSpeed C γ ρ / ρ) ρ :=
    (hasDerivAt_isenSoundSpeed (C := C) (γ := γ) hρ).congr_of_eventuallyEq hloc
  rw [genuineNonlinearityFactor_def, hd.deriv, barotropicSoundSpeed_isenPressure hC hγ hρ]
  have hc : isenSoundSpeed C γ ρ ≠ 0 := (isenSoundSpeed_pos hC hγ hρ).ne'
  field_simp [hc, hρ.ne']
  ring

end GenuineNonlinearity

/-! ### 3. Multi-Dimensional and Radial Barotropic Euler Equations and Diagonalization -/

section RadialBarotropicDiagonalization

/-- Material derivative $\partial_t \phi + \sum_{a=1}^d v_a \partial_{x_a} \phi$ on jets. -/
def materialDerivJet {d : ℕ} (v : Fin d → ℝ) (φt : ℝ) (gradPhi : Fin d → ℝ) : ℝ :=
  φt + ∑ a : Fin d, v a * gradPhi a

/-- Unfolding lemma for `CompressibleEuler.materialDerivJet`. -/
theorem materialDerivJet_def {d : ℕ} (v : Fin d → ℝ) (φt : ℝ) (gradPhi : Fin d → ℝ) :
    materialDerivJet v φt gradPhi = φt + ∑ a : Fin d, v a * gradPhi a := by
  rfl

/-- Multi-dimensional barotropic velocity transport residual
$\mathbf{B} v_i + \frac{\partial_{x_i} p}{\rho}$. -/
def barotropicVelResidual {d : ℕ} (ρ : ℝ) (v vt gradP : Fin d → ℝ)
    (dv : Fin d → Fin d → ℝ) (i : Fin d) : ℝ :=
  materialDerivJet v (vt i) (fun a ↦ dv i a) + gradP i / ρ

/-- Unfolding lemma for `CompressibleEuler.barotropicVelResidual`. -/
theorem barotropicVelResidual_def {d : ℕ} (ρ : ℝ) (v vt gradP : Fin d → ℝ)
    (dv : Fin d → Fin d → ℝ) (i : Fin d) :
    barotropicVelResidual ρ v vt gradP dv i =
      materialDerivJet v (vt i) (fun a ↦ dv i a) + gradP i / ρ := by
  rfl

/-- Multi-dimensional barotropic density transport residual
$\mathbf{B} \rho + \rho \sum_{a=1}^d \partial_{x_a} v_a$. -/
def barotropicDensityResidual {d : ℕ} (ρ ρt : ℝ) (v gradRho : Fin d → ℝ)
    (dv : Fin d → Fin d → ℝ) : ℝ :=
  materialDerivJet v ρt gradRho + ρ * ∑ a : Fin d, dv a a

/-- Unfolding lemma for `CompressibleEuler.barotropicDensityResidual`. -/
theorem barotropicDensityResidual_def {d : ℕ} (ρ ρt : ℝ) (v gradRho : Fin d → ℝ)
    (dv : Fin d → Fin d → ℝ) :
    barotropicDensityResidual ρ ρt v gradRho dv =
      materialDerivJet v ρt gradRho + ρ * ∑ a : Fin d, dv a a := by
  rfl

/-- Radial barotropic velocity residual
$\partial_t v^r + v^r \partial_r v^r + \frac{c^2}{\rho}\partial_r \rho$. -/
def radialBarotropicVelResidual (ρ vr c vt vr_r ρr : ℝ) : ℝ :=
  vt + vr * vr_r + (c ^ 2 / ρ) * ρr

/-- Unfolding lemma for `CompressibleEuler.radialBarotropicVelResidual`. -/
theorem radialBarotropicVelResidual_def (ρ vr c vt vr_r ρr : ℝ) :
    radialBarotropicVelResidual ρ vr c vt vr_r ρr = vt + vr * vr_r + (c ^ 2 / ρ) * ρr := by
  rfl

/-- Radial barotropic density residual
$\partial_t \rho + (\rho \partial_r v^r + v^r \partial_r \rho) + \frac{m}{r}\rho v^r$. -/
def radialBarotropicDensityResidual (m r ρ vr ρt ρr vr_r : ℝ) : ℝ :=
  ρt + (ρ * vr_r + vr * ρr) + m * (ρ * vr / r)

/-- Unfolding lemma for `CompressibleEuler.radialBarotropicDensityResidual`. -/
theorem radialBarotropicDensityResidual_def (m r ρ vr ρt ρr vr_r : ℝ) :
    radialBarotropicDensityResidual m r ρ vr ρt ρr vr_r =
      ρt + (ρ * vr_r + vr * ρr) + m * (ρ * vr / r) := by
  rfl

/-- Predicate asserting that a radial first-order jet satisfies the barotropic Euler system with
geometric factor $m$. -/
def IsRadialBarotropicEulerJet (m r ρ vr c ρt ρr vt vr_r : ℝ) : Prop :=
  radialBarotropicVelResidual ρ vr c vt vr_r ρr = 0 ∧
    radialBarotropicDensityResidual m r ρ vr ρt ρr vr_r = 0

@[simp, grind =]
theorem isRadialBarotropicEulerJet_iff (m r ρ vr c ρt ρr vt vr_r : ℝ) :
    IsRadialBarotropicEulerJet m r ρ vr c ρt ρr vt vr_r ↔
      radialBarotropicVelResidual ρ vr c vt vr_r ρr = 0 ∧
        radialBarotropicDensityResidual m r ρ vr ρt ρr vr_r = 0 := by
  rfl

/-- Radial reduction of the $i$-th Cartesian barotropic velocity residual along a unit direction
$\mathbf{n}$ ($\sum_a n_a^2 = 1$) with $p_r = c^2 \rho_r$. -/
theorem barotropicVelResidual_radial_eq {d : ℕ} (r ρ vr c vt vr_r ρr : ℝ)
    (dir : Fin d → ℝ) (hdir : ∑ a : Fin d, (dir a) ^ 2 = 1) (i : Fin d) :
    barotropicVelResidual ρ (fun a ↦ vr * dir a) (fun a ↦ vt * dir a)
      (fun a ↦ c ^ 2 * ρr * dir a)
      (fun k a ↦ vr_r * dir k * dir a + (vr / r) * ((if k = a then 1 else 0) - dir k * dir a)) i =
      dir i * radialBarotropicVelResidual ρ vr c vt vr_r ρr := by
  rw [barotropicVelResidual_def, materialDerivJet_def, radialBarotropicVelResidual_def]
  have hsum : (∑ a : Fin d, vr * dir a *
      (vr_r * dir i * dir a + vr / r * ((if i = a then (1 : ℝ) else 0) - dir i * dir a))) =
      dir i * (vr * vr_r) := by
    have h1 : (∑ a : Fin d, vr * dir a *
        (vr_r * dir i * dir a + vr / r * ((if i = a then (1 : ℝ) else 0) - dir i * dir a))) =
        (dir i * (vr * vr_r - vr * (vr / r))) * (∑ a : Fin d, (dir a) ^ 2) +
          ∑ a : Fin d, (if i = a then vr * dir a * (vr / r) else 0) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      split_ifs with h <;> ring
    rw [h1, hdir, mul_one]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    ring
  rw [hsum]
  ring

/-- Radial reduction of the Cartesian barotropic density residual along a unit direction
$\mathbf{n}$ ($\sum_a n_a^2 = 1$), yielding geometric factor $m = d - 1$. -/
theorem barotropicDensityResidual_radial_eq {d : ℕ} (r ρ vr ρt ρr vr_r : ℝ)
    (dir : Fin d → ℝ) (hdir : ∑ a : Fin d, (dir a) ^ 2 = 1) :
    barotropicDensityResidual ρ ρt (fun a ↦ vr * dir a) (fun a ↦ ρr * dir a)
      (fun k a ↦ vr_r * dir k * dir a + (vr / r) * ((if k = a then 1 else 0) - dir k * dir a)) =
      radialBarotropicDensityResidual ((d : ℝ) - 1) r ρ vr ρt ρr vr_r := by
  rw [barotropicDensityResidual_def, materialDerivJet_def, radialBarotropicDensityResidual_def]
  have h1 : (∑ a : Fin d, vr * dir a * (ρr * dir a)) = (vr * ρr) * ∑ a : Fin d, (dir a) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ ↦ by ring
  have h2 : (∑ a : Fin d,
      (vr_r * dir a * dir a + vr / r * ((if a = a then (1 : ℝ) else 0) - dir a * dir a))) =
      (vr_r - vr / r) * (∑ a : Fin d, (dir a) ^ 2) + (d : ℝ) * (vr / r) := by
    have hcongr : (∑ a : Fin d,
        (vr_r * dir a * dir a + vr / r * ((if a = a then (1 : ℝ) else 0) - dir a * dir a))) =
        (∑ a : Fin d, (vr_r - vr / r) * (dir a) ^ 2) + ∑ _a : Fin d, vr / r := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ ↦ by simp only [↓reduceIte]; ring
    rw [hcongr, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  rw [h1, h2, hdir]
  ring

/-- Outgoing characteristic directional derivative $(L \phi) = \phi_t + (v^r + c)\phi_r$ on jets. -/
def outgoingCharJet (vr c φt φr : ℝ) : ℝ :=
  φt + (vr + c) * φr

/-- Unfolding lemma for `CompressibleEuler.outgoingCharJet`. -/
theorem outgoingCharJet_def (vr c φt φr : ℝ) :
    outgoingCharJet vr c φt φr = φt + (vr + c) * φr := by
  rfl

/-- Ingoing characteristic directional derivative $(\underline{L} \phi) = \phi_t + (v^r - c)\phi_r$
on jets. -/
def ingoingCharJet (vr c φt φr : ℝ) : ℝ :=
  φt + (vr - c) * φr

/-- Unfolding lemma for `CompressibleEuler.ingoingCharJet`. -/
theorem ingoingCharJet_def (vr c φt φr : ℝ) :
    ingoingCharJet vr c φt φr = φt + (vr - c) * φr := by
  rfl

/-- Exact equivalence between the radial barotropic Euler system and the diagonalized
Riemann-invariant characteristic transport system whenever $\rho \ne 0$ and $c \ne 0$. -/
theorem isRadialBarotropicEulerJet_iff_riemannTransport
    {m r ρ vr c ρt ρr vt vr_r rPlus rMinus : ℝ}
    (hρ : ρ ≠ 0) (hc : c ≠ 0) (hv : vr = rPlus - rMinus) :
    IsRadialBarotropicEulerJet m r ρ vr c ρt ρr vt vr_r ↔
      outgoingCharJet vr c ((c / ρ * ρt + vt) / 2) ((c / ρ * ρr + vr_r) / 2) =
        (m * c / (2 * r)) * (rMinus - rPlus) ∧
      ingoingCharJet vr c ((c / ρ * ρt - vt) / 2) ((c / ρ * ρr - vr_r) / 2) =
        (m * c / (2 * r)) * (rMinus - rPlus) := by
  rw [isRadialBarotropicEulerJet_iff, radialBarotropicVelResidual_def,
    radialBarotropicDensityResidual_def, outgoingCharJet_def, ingoingCharJet_def, hv]
  constructor
  · rintro ⟨hvel, hden⟩
    have hvt : vt = -(rPlus - rMinus) * vr_r - c ^ 2 / ρ * ρr := by linarith
    have hρt : ρt = -(ρ * vr_r + (rPlus - rMinus) * ρr) - m * (ρ * (rPlus - rMinus) / r) := by
      linarith
    rw [hvt, hρt]
    constructor <;> { field_simp [hρ]; ring }
  · rintro ⟨hout, hin⟩
    have hdiff := sub_eq_zero.mpr (hout.trans hin.symm)
    have hsum := congrArg₂ (· + ·) hout hin
    have hvel : vt + (rPlus - rMinus) * vr_r + c ^ 2 / ρ * ρr = 0 := by
      have h1 : ρ * (vt + (rPlus - rMinus) * vr_r + c ^ 2 / ρ * ρr) = 0 := by
        have h2 : ρ * (((c / ρ * ρt + vt) / 2 + (rPlus - rMinus + c) * ((c / ρ * ρr + vr_r) / 2)) -
            ((c / ρ * ρt - vt) / 2 + (rPlus - rMinus - c) * ((c / ρ * ρr - vr_r) / 2))) = 0 := by
          rw [hdiff, mul_zero]
        convert h2 using 1
        field_simp [hρ]
        ring
      exact (mul_eq_zero.mp h1).resolve_left hρ
    have hden : ρt + (ρ * vr_r + (rPlus - rMinus) * ρr) + m * (ρ * (rPlus - rMinus) / r) = 0 := by
      have h1 : c * (ρt + (ρ * vr_r + (rPlus - rMinus) * ρr) +
          m * (ρ * (rPlus - rMinus) / r)) / ρ = 0 := by
        have h2 : ((c / ρ * ρt + vt) / 2 + (rPlus - rMinus + c) * ((c / ρ * ρr + vr_r) / 2)) +
            ((c / ρ * ρt - vt) / 2 + (rPlus - rMinus - c) * ((c / ρ * ρr - vr_r) / 2)) -
            ((m * c / (2 * r)) * (rMinus - rPlus) + (m * c / (2 * r)) * (rMinus - rPlus)) = 0 := by
          rw [hsum, sub_self]
        convert h2 using 1
        field_simp [hρ]
        ring
      have hnum : c * (ρt + (ρ * vr_r + (rPlus - rMinus) * ρr) +
          m * (ρ * (rPlus - rMinus) / r)) = 0 :=
        (div_eq_zero_iff.mp h1).resolve_right hρ
      exact (mul_eq_zero.mp hnum).resolve_left hc
    exact ⟨hvel, hden⟩

/-- Discrete time-reversal invariance $(t, r) \mapsto (-t, r)$, $(\rho, v^r) \mapsto (\rho, -v^r)$
of the radial barotropic Euler jet system. -/
theorem isRadialBarotropicEulerJet_timeReversal (m r ρ vr c ρt ρr vt vr_r : ℝ) :
    IsRadialBarotropicEulerJet m r ρ (-vr) c (-ρt) ρr vt (-vr_r) ↔
      IsRadialBarotropicEulerJet m r ρ vr c ρt ρr vt vr_r := by
  simp only [isRadialBarotropicEulerJet_iff, radialBarotropicVelResidual_def,
    radialBarotropicDensityResidual_def]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linear_combination h1, by linear_combination -h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linear_combination h1, by linear_combination -h2⟩

end RadialBarotropicDiagonalization

/-! ### 4. Acoustical Lorentzian Metric on $\mathbb{R} \times \mathbb{R}^d$ -/

section AcousticalMetric

/-- Acoustical symmetric bilinear form on $\mathbb{R} \times \mathbb{R}^d$:
$\mathbf{g}(\xi, \eta) = -\xi_0 \eta_0 + c^{-2}\sum_{a=1}^d (\xi_a - v_a \xi_0)(\eta_a -
v_a \eta_0)$. -/
def acousticalBilin {d : ℕ} (c : ℝ) (v : EuclideanSpace ℝ (Fin d))
    (ξ η : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  -ξ.1 * η.1 + c⁻¹ ^ 2 * ∑ a : Fin d, (ξ.2 a - v a * ξ.1) * (η.2 a - v a * η.1)

/-- Unfolding lemma for `CompressibleEuler.acousticalBilin`. -/
theorem acousticalBilin_def {d : ℕ} (c : ℝ) (v : EuclideanSpace ℝ (Fin d))
    (ξ η : ℝ × EuclideanSpace ℝ (Fin d)) :
    acousticalBilin c v ξ η =
      -ξ.1 * η.1 + c⁻¹ ^ 2 * ∑ a : Fin d, (ξ.2 a - v a * ξ.1) * (η.2 a - v a * η.1) := by
  rfl

/-- Symmetry of the acoustical bilinear form. -/
theorem acousticalBilin_comm {d : ℕ} (c : ℝ) (v : EuclideanSpace ℝ (Fin d))
    (ξ η : ℝ × EuclideanSpace ℝ (Fin d)) :
    acousticalBilin c v ξ η = acousticalBilin c v η ξ := by
  rw [acousticalBilin_def, acousticalBilin_def]
  congr 1
  · ring
  · congr 1; exact Finset.sum_congr rfl fun a _ ↦ by ring

/-- Pairing with the material derivative vector $\mathbf{B} = (1, \mathbf{v})$ yields $-\eta_0$,
exhibiting $\mathbf{B}$ as the unit past-gradient / future-timelike normal to $\{t = t_0\}$. -/
@[simp, grind =]
theorem acousticalBilin_material_left {d : ℕ} (c : ℝ) (v : EuclideanSpace ℝ (Fin d))
    (η : ℝ × EuclideanSpace ℝ (Fin d)) :
    acousticalBilin c v (1, v) η = -η.1 := by
  simp [acousticalBilin_def]

@[simp, grind =]
theorem acousticalBilin_material_right {d : ℕ} (c : ℝ) (v : EuclideanSpace ℝ (Fin d))
    (ξ : ℝ × EuclideanSpace ℝ (Fin d)) :
    acousticalBilin c v ξ (1, v) = -ξ.1 := by
  rw [acousticalBilin_comm, acousticalBilin_material_left]

/-- Unit timelike normalization $\mathbf{g}(\mathbf{B}, \mathbf{B}) = -1$. -/
@[grind =]
theorem acousticalBilin_material_self {d : ℕ} (c : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    acousticalBilin c v (1, v) (1, v) = -1 := by
  simp

/-- On purely spatial vectors $(0, \mathbf{w})$ tangent to $\{t = t_0\}$, the acoustical quadratic
form equals $c^{-2} \|\mathbf{w}\|^2$. -/
@[simp, grind =]
theorem acousticalBilin_spatial {d : ℕ} (c : ℝ) (v w : EuclideanSpace ℝ (Fin d)) :
    acousticalBilin c v (0, w) (0, w) = c⁻¹ ^ 2 * ‖w‖ ^ 2 := by
  rw [acousticalBilin_def, EuclideanSpace.norm_sq_eq]
  simp [sq]

/-- Strict spacelike positivity on nonzero vectors tangent to $\{t = t_0\}$ when $c \ne 0$. -/
theorem acousticalBilin_spatial_pos {d : ℕ} {c : ℝ} (hc : c ≠ 0)
    (v : EuclideanSpace ℝ (Fin d)) {w : EuclideanSpace ℝ (Fin d)} (hw : w ≠ 0) :
    0 < acousticalBilin c v (0, w) (0, w) := by
  rw [acousticalBilin_spatial]
  exact mul_pos (sq_pos_of_ne_zero (inv_ne_zero hc)) (sq_pos_of_pos (norm_pos_iff.mpr hw))

/-- Every nonzero acoustical-causal vector ($\mathbf{g}(\xi, \xi) \le 0$) when $c \ne 0$ has
nonzero temporal component $\xi_0 \ne 0$. -/
theorem temporal_ne_zero_of_acousticalCausal {d : ℕ} {c : ℝ} (hc : c ≠ 0)
    {v : EuclideanSpace ℝ (Fin d)} {ξ : ℝ × EuclideanSpace ℝ (Fin d)}
    (hξ : ξ ≠ 0) (hcausal : acousticalBilin c v ξ ξ ≤ 0) :
    ξ.1 ≠ 0 := by
  intro h0
  have h0pair : ξ = (0, ξ.2) := Prod.ext h0 rfl
  have hw : ξ.2 ≠ 0 := fun hw0 ↦ hξ (Prod.ext h0 hw0)
  rw [h0pair] at hcausal
  exact (not_lt_of_ge hcausal (acousticalBilin_spatial_pos hc v hw)).elim

/-- Along a unit radial direction $\mathbf{n}$ ($\|\mathbf{n}\| = 1$) with radial
velocity $\mathbf{v} = v_r \mathbf{n}$ and $c \ne 0$, the outgoing and ingoing radial
characteristic vectors $(1, (v_r \pm c)\mathbf{n})$ are acoustical null vectors with
mutual pairing $-2$. -/
theorem acousticalBilin_radialNull {d : ℕ} {c : ℝ} (hc : c ≠ 0) (vr : ℝ)
    {dir : EuclideanSpace ℝ (Fin d)} (hdir : ‖dir‖ = 1) :
    acousticalBilin c (vr • dir) (1, (vr + c) • dir) (1, (vr + c) • dir) = 0 ∧
      acousticalBilin c (vr • dir) (1, (vr - c) • dir) (1, (vr - c) • dir) = 0 ∧
      acousticalBilin c (vr • dir) (1, (vr + c) • dir) (1, (vr - c) • dir) = -2 := by
  have hsum : ∑ a : Fin d, (dir a) ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq dir
    rw [hdir, one_pow] at h
    simpa [Real.norm_eq_abs, sq_abs] using h.symm
  refine ⟨?_, ?_, ?_⟩
  · rw [acousticalBilin_def]
    have hs : (∑ a : Fin d, (((vr + c) • dir) a - (vr • dir) a * 1) *
        (((vr + c) • dir) a - (vr • dir) a * 1)) = c ^ 2 * ∑ a : Fin d, (dir a) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp only [PiLp.smul_apply, smul_eq_mul]
      ring
    rw [hs, hsum, mul_one]
    field_simp [hc]
    ring
  · rw [acousticalBilin_def]
    have hs : (∑ a : Fin d, (((vr - c) • dir) a - (vr • dir) a * 1) *
        (((vr - c) • dir) a - (vr • dir) a * 1)) = c ^ 2 * ∑ a : Fin d, (dir a) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp only [PiLp.smul_apply, smul_eq_mul]
      ring
    rw [hs, hsum, mul_one]
    field_simp [hc]
    ring
  · rw [acousticalBilin_def]
    have hs : (∑ a : Fin d, (((vr + c) • dir) a - (vr • dir) a * 1) *
        (((vr - c) • dir) a - (vr • dir) a * 1)) = -(c ^ 2) * ∑ a : Fin d, (dir a) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp only [PiLp.smul_apply, smul_eq_mul]
      ring
    rw [hs, hsum, mul_one]
    field_simp [hc]
    ring

end AcousticalMetric

end CompressibleEuler
