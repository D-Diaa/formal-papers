/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ConservationLaw.BarotropicWave
public import PaperLib.Analysis.Bifurcation.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Barotropic Characteristic Speeds and Transonic Steady-State Bifurcation

This module develops characteristic speed bounds, sonic/subsonic/supersonic regime
classifications, and local transonic saddle-node bifurcation theory for steady one-dimensional
barotropic momentum balance under standard Lean axioms.

## Main declarations

* **Characteristic gaps, wave-speed bounds, and flow regimes**:
  `charSpeedOne_lt_charSpeedThree_iff`, `charSpeedThree_sub_charSpeedOne`,
  `barotropicWaveSpeedBound`, `barotropicWaveSpeedBound_eq_max_abs`, `IsSonicState`,
  `IsSubsonicState`, `IsSupersonicState`, and `sonic_subsonic_supersonic_trichotomy`.
* **Sonic loci, steady momentum flux, and transonic bifurcation**:
  `barotropicSonicResidual`, `steadyMomentumFlux`, `steadyMomentumFluxResidual`,
  `isInvertible_spatialFDeriv_steadyMomentumFluxResidual_iff`,
  `isBifurcationPointAlong_steadyMomentumFlux_implies_sonic`,
  `strictAntiOn_steadyMomentumFlux_supersonic`, `strictMonoOn_steadyMomentumFlux_subsonic`,
  `sonicTransonic_bifurcationSolutionBranch`, `isentropicGammaTwo_transonicSteady`, and
  `barotropicNonSonic_noBifurcation`.
-/

public section

noncomputable section

open Filter Set Topology

namespace PaperLib.Analysis.PDE.BarotropicFlow

/-! ### 1. Characteristic Speed Gaps, Wave-Speed Bounds, and Flow Regimes -/

section CharacteristicRegimes

/-- Characteristic speed separation $\lambda_1 < \lambda_3 \iff P'(\rho) > 0$. -/
@[simp]
theorem charSpeedOne_lt_charSpeedThree_iff (P' : ℝ → ℝ) (ρ u : ℝ) :
    ConservationLaw.charSpeedOne P' ρ u < ConservationLaw.charSpeedThree P' ρ u ↔
      0 < P' ρ := by
  rw [ConservationLaw.charSpeedOne_def, ConservationLaw.charSpeedThree_def,
    ConservationLaw.soundSpeed_def]
  exact ⟨fun h ↦ Real.sqrt_pos.mp (by linarith), fun h ↦ by linarith [Real.sqrt_pos.mpr h]⟩

/-- Characteristic speed gap identity $\lambda_3(\rho, u) - \lambda_1(\rho, u) = 2 c(\rho)$. -/
@[simp, grind =]
theorem charSpeedThree_sub_charSpeedOne (P' : ℝ → ℝ) (ρ u : ℝ) :
    ConservationLaw.charSpeedThree P' ρ u - ConservationLaw.charSpeedOne P' ρ u =
      2 * ConservationLaw.soundSpeed P' ρ := by
  rw [ConservationLaw.charSpeedThree_def, ConservationLaw.charSpeedOne_def]; ring

/-- Positivity of the characteristic gap $\lambda_3 - \lambda_1 > 0$ iff $P'(\rho) > 0$. -/
theorem charSpeedThree_sub_charSpeedOne_pos_iff (P' : ℝ → ℝ) (ρ u : ℝ) :
    0 < ConservationLaw.charSpeedThree P' ρ u - ConservationLaw.charSpeedOne P' ρ u ↔
      0 < P' ρ := by
  rw [sub_pos, charSpeedOne_lt_charSpeedThree_iff]

/-- Sum of the first and third characteristic speeds: $\lambda_1 + \lambda_3 = 2 u$. -/
theorem charSpeedOne_add_charSpeedThree (P' : ℝ → ℝ) (ρ u : ℝ) :
    ConservationLaw.charSpeedOne P' ρ u + ConservationLaw.charSpeedThree P' ρ u = 2 * u := by
  rw [ConservationLaw.charSpeedOne_def, ConservationLaw.charSpeedThree_def]; ring

/-- Product of characteristic speeds: $\lambda_1 \lambda_3 = u^2 - c(\rho)^2$. -/
theorem charSpeedOne_mul_charSpeedThree (P' : ℝ → ℝ) (ρ u : ℝ) :
    ConservationLaw.charSpeedOne P' ρ u * ConservationLaw.charSpeedThree P' ρ u =
      u ^ 2 - ConservationLaw.soundSpeed P' ρ ^ 2 := by
  rw [ConservationLaw.charSpeedOne_def, ConservationLaw.charSpeedThree_def]; ring

/-- When $P'(\rho) \ge 0$, the characteristic speed product equals $u^2 - P'(\rho)$. -/
theorem charSpeedOne_mul_charSpeedThree_of_nonneg {P' : ℝ → ℝ} {ρ : ℝ} (hP' : 0 ≤ P' ρ)
    (u : ℝ) :
    ConservationLaw.charSpeedOne P' ρ u * ConservationLaw.charSpeedThree P' ρ u =
      u ^ 2 - P' ρ := by
  rw [charSpeedOne_mul_charSpeedThree, ConservationLaw.sq_soundSpeed hP']

/-- Spectral radius bound $|u| + c(\rho)$ for barotropic characteristic speeds. -/
def barotropicWaveSpeedBound (P' : ℝ → ℝ) (ρ u : ℝ) : ℝ :=
  |u| + ConservationLaw.soundSpeed P' ρ

/-- Definitional unfolding of `barotropicWaveSpeedBound`. -/
theorem barotropicWaveSpeedBound_def (P' : ℝ → ℝ) (ρ u : ℝ) :
    barotropicWaveSpeedBound P' ρ u = |u| + ConservationLaw.soundSpeed P' ρ := (rfl)

/-- Nonnegativity of `barotropicWaveSpeedBound`. -/
theorem barotropicWaveSpeedBound_nonneg (P' : ℝ → ℝ) (ρ u : ℝ) :
    0 ≤ barotropicWaveSpeedBound P' ρ u :=
  add_nonneg (abs_nonneg u) (ConservationLaw.soundSpeed_nonneg P' ρ)

/-- Positivity of `barotropicWaveSpeedBound` whenever $P'(\rho) > 0$. -/
theorem barotropicWaveSpeedBound_pos_of_pos {P' : ℝ → ℝ} {ρ : ℝ} (hP' : 0 < P' ρ) (u : ℝ) :
    0 < barotropicWaveSpeedBound P' ρ u :=
  add_pos_of_nonneg_of_pos (abs_nonneg u) (ConservationLaw.soundSpeed_pos hP')

/-- The barotropic wave-speed bound equals $\max(|\lambda_1|, |\lambda_3|)$. -/
theorem barotropicWaveSpeedBound_eq_max_abs (P' : ℝ → ℝ) (ρ u : ℝ) :
    barotropicWaveSpeedBound P' ρ u =
      max |ConservationLaw.charSpeedOne P' ρ u| |ConservationLaw.charSpeedThree P' ρ u| := by
  rw [barotropicWaveSpeedBound_def, ConservationLaw.charSpeedOne_def,
    ConservationLaw.charSpeedThree_def]
  set c := ConservationLaw.soundSpeed P' ρ
  have hc : 0 ≤ c := ConservationLaw.soundSpeed_nonneg P' ρ
  apply le_antisymm
  · rcases le_total 0 u with hu | hu
    · calc |u| + c = u + c := by rw [abs_of_nonneg hu]
        _ = |u + c| := (abs_of_nonneg (add_nonneg hu hc)).symm
        _ ≤ max |u - c| |u + c| := le_max_right _ _
    · calc |u| + c = -u + c := by rw [abs_of_nonpos hu]
        _ = -(u - c) := by ring
        _ = |u - c| := (abs_of_nonpos (sub_nonpos.mpr (hu.trans hc))).symm
        _ ≤ max |u - c| |u + c| := le_max_left _ _
  · refine max_le ?_ ?_
    · calc |u - c| ≤ |u| + |c| := abs_sub u c
        _ = |u| + c := by rw [abs_of_nonneg hc]
    · calc |u + c| ≤ |u| + |c| := abs_add_le u c
        _ = |u| + c := by rw [abs_of_nonneg hc]

/-- Sonic flow regime predicate: $|u| = c(\rho)$. -/
def IsSonicState (P' : ℝ → ℝ) (ρ u : ℝ) : Prop := |u| = ConservationLaw.soundSpeed P' ρ

/-- Definitional unfolding of `IsSonicState`. -/
theorem isSonicState_def (P' : ℝ → ℝ) (ρ u : ℝ) :
    IsSonicState P' ρ u = (|u| = ConservationLaw.soundSpeed P' ρ) := (rfl)

/-- Equivalence characterization of `IsSonicState`. -/
@[simp, grind =] theorem isSonicState_iff (P' : ℝ → ℝ) (ρ u : ℝ) :
    IsSonicState P' ρ u ↔ |u| = ConservationLaw.soundSpeed P' ρ := (Iff.rfl)

/-- Subsonic flow regime predicate: $|u| < c(\rho)$. -/
def IsSubsonicState (P' : ℝ → ℝ) (ρ u : ℝ) : Prop := |u| < ConservationLaw.soundSpeed P' ρ

/-- Definitional unfolding of `IsSubsonicState`. -/
theorem isSubsonicState_def (P' : ℝ → ℝ) (ρ u : ℝ) :
    IsSubsonicState P' ρ u = (|u| < ConservationLaw.soundSpeed P' ρ) := (rfl)

/-- Equivalence characterization of `IsSubsonicState`. -/
@[simp, grind =] theorem isSubsonicState_iff (P' : ℝ → ℝ) (ρ u : ℝ) :
    IsSubsonicState P' ρ u ↔ |u| < ConservationLaw.soundSpeed P' ρ := (Iff.rfl)

/-- Supersonic flow regime predicate: $c(\rho) < |u|$. -/
def IsSupersonicState (P' : ℝ → ℝ) (ρ u : ℝ) : Prop := ConservationLaw.soundSpeed P' ρ < |u|

/-- Definitional unfolding of `IsSupersonicState`. -/
theorem isSupersonicState_def (P' : ℝ → ℝ) (ρ u : ℝ) :
    IsSupersonicState P' ρ u = (ConservationLaw.soundSpeed P' ρ < |u|) := (rfl)

/-- Equivalence characterization of `IsSupersonicState`. -/
@[simp, grind =] theorem isSupersonicState_iff (P' : ℝ → ℝ) (ρ u : ℝ) :
    IsSupersonicState P' ρ u ↔ ConservationLaw.soundSpeed P' ρ < |u| := (Iff.rfl)

/-- Squared characterization of sonic states when $P'(\rho) \ge 0$. -/
theorem isSonicState_iff_sq {P' : ℝ → ℝ} {ρ : ℝ} (hP' : 0 ≤ P' ρ) (u : ℝ) :
    IsSonicState P' ρ u ↔ u ^ 2 = P' ρ := by
  rw [isSonicState_iff, ← sq_eq_sq₀ (abs_nonneg u) (ConservationLaw.soundSpeed_nonneg P' ρ),
    sq_abs, ConservationLaw.sq_soundSpeed hP']

/-- Squared characterization of subsonic states when $P'(\rho) \ge 0$. -/
theorem isSubsonicState_iff_sq {P' : ℝ → ℝ} {ρ : ℝ} (hP' : 0 ≤ P' ρ) (u : ℝ) :
    IsSubsonicState P' ρ u ↔ u ^ 2 < P' ρ := by
  rw [isSubsonicState_iff, ← sq_lt_sq₀ (abs_nonneg u) (ConservationLaw.soundSpeed_nonneg P' ρ),
    sq_abs, ConservationLaw.sq_soundSpeed hP']

/-- Squared characterization of supersonic states when $P'(\rho) \ge 0$. -/
theorem isSupersonicState_iff_sq {P' : ℝ → ℝ} {ρ : ℝ} (hP' : 0 ≤ P' ρ) (u : ℝ) :
    IsSupersonicState P' ρ u ↔ P' ρ < u ^ 2 := by
  rw [isSupersonicState_iff, ← sq_lt_sq₀ (ConservationLaw.soundSpeed_nonneg P' ρ) (abs_nonneg u),
    sq_abs, ConservationLaw.sq_soundSpeed hP']

/-- Product characterization of sonic states: $\lambda_1 \lambda_3 = 0$. -/
theorem isSonicState_iff_charSpeed_mul_eq_zero (P' : ℝ → ℝ) (ρ u : ℝ) :
    IsSonicState P' ρ u ↔
      ConservationLaw.charSpeedOne P' ρ u * ConservationLaw.charSpeedThree P' ρ u = 0 := by
  rw [charSpeedOne_mul_charSpeedThree, sub_eq_zero, ← sq_abs u,
    sq_eq_sq₀ (abs_nonneg u) (ConservationLaw.soundSpeed_nonneg P' ρ), isSonicState_iff]

/-- Product characterization of subsonic states: $\lambda_1 \lambda_3 < 0$. -/
theorem isSubsonicState_iff_charSpeed_mul_neg (P' : ℝ → ℝ) (ρ u : ℝ) :
    IsSubsonicState P' ρ u ↔
      ConservationLaw.charSpeedOne P' ρ u * ConservationLaw.charSpeedThree P' ρ u < 0 := by
  rw [charSpeedOne_mul_charSpeedThree, sub_neg, ← sq_abs u,
    sq_lt_sq₀ (abs_nonneg u) (ConservationLaw.soundSpeed_nonneg P' ρ), isSubsonicState_iff]

/-- Product characterization of supersonic states: $\lambda_1 \lambda_3 > 0$. -/
theorem isSupersonicState_iff_charSpeed_mul_pos (P' : ℝ → ℝ) (ρ u : ℝ) :
    IsSupersonicState P' ρ u ↔
      0 < ConservationLaw.charSpeedOne P' ρ u * ConservationLaw.charSpeedThree P' ρ u := by
  rw [charSpeedOne_mul_charSpeedThree, sub_pos, ← sq_abs u,
    sq_lt_sq₀ (ConservationLaw.soundSpeed_nonneg P' ρ) (abs_nonneg u), isSupersonicState_iff]

/-- Mutual-exclusion trichotomy for sonic, subsonic, and supersonic barotropic flow states. -/
theorem sonic_subsonic_supersonic_trichotomy (P' : ℝ → ℝ) (ρ u : ℝ) :
    (IsSonicState P' ρ u ∧ ¬ IsSubsonicState P' ρ u ∧ ¬ IsSupersonicState P' ρ u) ∨
      (IsSubsonicState P' ρ u ∧ ¬ IsSonicState P' ρ u ∧ ¬ IsSupersonicState P' ρ u) ∨
      (IsSupersonicState P' ρ u ∧ ¬ IsSonicState P' ρ u ∧ ¬ IsSubsonicState P' ρ u) := by
  rw [isSonicState_iff, isSubsonicState_iff, isSupersonicState_iff]
  rcases lt_trichotomy |u| (ConservationLaw.soundSpeed P' ρ) with hlt | heq | hgt
  · right; left; exact ⟨hlt, hlt.ne, hlt.not_gt⟩
  · left; exact ⟨heq, heq.not_lt, heq.not_gt⟩
  · right; right; exact ⟨hgt, hgt.ne', hgt.not_gt⟩

end CharacteristicRegimes

/-! ### 2. Sonic Loci, Steady Momentum Flux, and Transonic Bifurcation Branches -/

section SonicAndSteadyMomentum

/-- Sonic locus residual $(\rho, u) \mapsto \lambda_1(\rho, u)\,\lambda_3(\rho, u)$. -/
def barotropicSonicResidual (P' : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  ConservationLaw.charSpeedOne P' p.1 p.2 * ConservationLaw.charSpeedThree P' p.1 p.2

/-- Definitional unfolding of `barotropicSonicResidual`. -/
theorem barotropicSonicResidual_def (P' : ℝ → ℝ) (p : ℝ × ℝ) :
    barotropicSonicResidual P' p =
      ConservationLaw.charSpeedOne P' p.1 p.2 * ConservationLaw.charSpeedThree P' p.1 p.2 := (rfl)

/-- Membership in `Bifurcation.solutionSet (barotropicSonicResidual P')` characterizes sonic
states. -/
@[grind =] theorem mem_solutionSet_barotropicSonicResidual_iff (P' : ℝ → ℝ) (p : ℝ × ℝ) :
    p ∈ Bifurcation.solutionSet (barotropicSonicResidual P') ↔ IsSonicState P' p.1 p.2 := by
  rw [Bifurcation.mem_solutionSet_iff, barotropicSonicResidual_def,
    isSonicState_iff_charSpeed_mul_eq_zero]

/-- Positive sound-speed curve $\rho \mapsto c(\rho)$ is a solution branch of
`barotropicSonicResidual P'` on any density set `S`. -/
theorem isSolutionBranchOn_soundSpeed_sonicResidual (P' : ℝ → ℝ) (S : Set ℝ) :
    Bifurcation.IsSolutionBranchOn (barotropicSonicResidual P')
      (ConservationLaw.soundSpeed P') S := fun ρ _ ↦ by
  rw [barotropicSonicResidual_def, ConservationLaw.charSpeedOne_def, sub_self, zero_mul]

/-- Negative sound-speed curve $\rho \mapsto -c(\rho)$ is a solution branch of
`barotropicSonicResidual P'` on any density set `S`. -/
theorem isSolutionBranchOn_neg_soundSpeed_sonicResidual (P' : ℝ → ℝ) (S : Set ℝ) :
    Bifurcation.IsSolutionBranchOn (barotropicSonicResidual P')
      (fun ρ ↦ -ConservationLaw.soundSpeed P' ρ) S := fun ρ _ ↦ by
  rw [barotropicSonicResidual_def, ConservationLaw.charSpeedThree_def, neg_add_cancel, mul_zero]

/-- When $P'(\rho) \ge 0$ globally, $\rho \mapsto \sqrt{P'(\rho)}$ is a global solution branch. -/
theorem isSolutionBranch_soundSpeed_sonicResidual_of_nonneg {P' : ℝ → ℝ}
    (hP' : ∀ ρ, 0 ≤ P' ρ) :
    Bifurcation.IsSolutionBranch (barotropicSonicResidual P') (ConservationLaw.soundSpeed P') :=
  fun ρ ↦ by
    rw [barotropicSonicResidual_def, charSpeedOne_mul_charSpeedThree_of_nonneg (hP' ρ),
      ConservationLaw.sq_soundSpeed (hP' ρ), sub_self]

/-- Steady barotropic momentum flux $\Phi(\rho) = q^2 / \rho + P(\rho)$. -/
def steadyMomentumFlux (P : ℝ → ℝ) (q ρ : ℝ) : ℝ := q ^ 2 / ρ + P ρ

/-- Definitional unfolding of `steadyMomentumFlux`. -/
theorem steadyMomentumFlux_def (P : ℝ → ℝ) (q ρ : ℝ) :
    steadyMomentumFlux P q ρ = q ^ 2 / ρ + P ρ := (rfl)

/-- Parametric steady momentum-flux residual $F(\mu, \rho) = q^2 / \rho + P(\rho) - \mu$. -/
def steadyMomentumFluxResidual (P : ℝ → ℝ) (q : ℝ) (p : ℝ × ℝ) : ℝ :=
  steadyMomentumFlux P q p.2 - p.1

/-- Definitional unfolding of `steadyMomentumFluxResidual`. -/
theorem steadyMomentumFluxResidual_def (P : ℝ → ℝ) (q : ℝ) (p : ℝ × ℝ) :
    steadyMomentumFluxResidual P q p = steadyMomentumFlux P q p.2 - p.1 := (rfl)

/-- Derivative of `steadyMomentumFlux P q` at $\rho \neq 0$:
$\Phi'(\rho) = P'(\rho) - (q / \rho)^2$. -/
theorem hasDerivAt_steadyMomentumFlux {P : ℝ → ℝ} {P'_ρ ρ : ℝ} (q : ℝ)
    (hP : HasDerivAt P P'_ρ ρ) (hρ : ρ ≠ 0) :
    HasDerivAt (steadyMomentumFlux P q) (P'_ρ - (q / ρ) ^ 2) ρ := by
  have heq : (fun r ↦ q ^ 2 * r⁻¹ + P r) = steadyMomentumFlux P q := by
    ext r; rw [steadyMomentumFlux_def, div_eq_mul_inv]
  rw [← heq]
  refine (((hasDerivAt_inv hρ).const_mul (q ^ 2)).add hP).congr_deriv ?_
  field_simp [hρ]; ring

/-- Spatial Fréchet derivative of `steadyMomentumFluxResidual P q` at $(\mu, \rho)$
($\rho \neq 0$). -/
theorem spatialFDeriv_steadyMomentumFluxResidual {P : ℝ → ℝ} {P'_ρ q μ ρ : ℝ}
    (hP : HasDerivAt P P'_ρ ρ) (hρ : ρ ≠ 0) :
    spatialFDeriv (𝕜 := ℝ) (steadyMomentumFluxResidual P q) ρ μ =
      (P'_ρ - (q / ρ) ^ 2) • ContinuousLinearMap.id ℝ ℝ := by
  have hd := hasDerivAt_steadyMomentumFlux q hP hρ
  have hres : steadyMomentumFluxResidual P q = fun p ↦ steadyMomentumFlux P q p.2 - p.1 := by
    ext p; rw [steadyMomentumFluxResidual_def]
  have hdiff : DifferentiableAt ℝ (steadyMomentumFluxResidual P q) (μ, ρ) := by
    rw [hres]
    exact (hd.differentiableAt.comp (μ, ρ) (differentiableAt_snd (𝕜 := ℝ))).sub
      (differentiableAt_fst (𝕜 := ℝ))
  have hslice : HasDerivAt (fun y ↦ steadyMomentumFluxResidual P q (μ, y))
      (P'_ρ - (q / ρ) ^ 2) ρ := by
    simpa [steadyMomentumFluxResidual_def] using hd.sub_const μ
  rw [← fderiv_timeSlice hdiff, hslice.hasFDerivAt.fderiv]
  ext; simp [smul_eq_mul]

private lemma isInvertible_smul_id_real_iff (a : ℝ) :
    (a • ContinuousLinearMap.id ℝ ℝ).IsInvertible ↔ a ≠ 0 := by
  constructor
  · intro h ha
    rw [ha, zero_smul, ContinuousLinearMap.isInvertible_zero_iff] at h
    exact (not_subsingleton ℝ) h.1
  · intro ha
    refine ContinuousLinearMap.IsInvertible.of_inverse
      (g := a⁻¹ • ContinuousLinearMap.id ℝ ℝ) (by ext; simp [ha]) (by ext; simp [ha])

/-- Invertibility of the spatial Jacobian of `steadyMomentumFluxResidual P q` at $(\mu, \rho)$
($\rho \neq 0$, $P'(\rho) \ge 0$) is equivalent to non-sonicity. -/
theorem isInvertible_spatialFDeriv_steadyMomentumFluxResidual_iff
    {P P' : ℝ → ℝ} {q μ ρ : ℝ} (hP : HasDerivAt P (P' ρ) ρ) (hP'_nn : 0 ≤ P' ρ)
    (hρ : ρ ≠ 0) :
    (spatialFDeriv (𝕜 := ℝ) (steadyMomentumFluxResidual P q) ρ μ).IsInvertible ↔
      ¬ IsSonicState P' ρ (q / ρ) := by
  rw [spatialFDeriv_steadyMomentumFluxResidual hP hρ, isInvertible_smul_id_real_iff,
    ne_eq, sub_eq_zero, eq_comm, ← isSonicState_iff_sq hP'_nn]

/-- Non-sonic continuous local solution branches of `steadyMomentumFluxResidual P q` cannot
bifurcate at $\mu_0$. -/
theorem not_isBifurcationPointAlong_steadyMomentumFlux_of_nonSonic
    {P P' : ℝ → ℝ} {q : ℝ} {γ : ℝ → ℝ} {μ₀ : ℝ}
    (hP_cd : ContDiffAt ℝ 1 P (γ μ₀)) (hP : HasDerivAt P (P' (γ μ₀)) (γ μ₀))
    (hP'_nn : 0 ≤ P' (γ μ₀)) (hγ0 : γ μ₀ ≠ 0)
    (hγ : ∀ᶠ μ in 𝓝 μ₀, steadyMomentumFluxResidual P q (μ, γ μ) = 0)
    (hγc : ContinuousAt γ μ₀) (hns : ¬ IsSonicState P' (γ μ₀) (q / γ μ₀)) :
    ¬ Bifurcation.IsBifurcationPointAlong (steadyMomentumFluxResidual P q) γ μ₀ := by
  intro hbif
  have hF : ContDiffAt ℝ 1 (steadyMomentumFluxResidual P q) (μ₀, γ μ₀) :=
    ((contDiffAt_const.div contDiffAt_snd hγ0).add
      (hP_cd.comp (μ₀, γ μ₀) contDiffAt_snd)).sub contDiffAt_fst
  exact (hF.not_isInvertible_spatialFDeriv_of_isBifurcationPointAlong le_rfl hγ hγc hbif)
    ((isInvertible_spatialFDeriv_steadyMomentumFluxResidual_iff hP hP'_nn hγ0).mpr hns)

/-- Any bifurcation point along a $C^1$ local solution branch of `steadyMomentumFluxResidual P q`
must occur at a sonic state. -/
theorem isBifurcationPointAlong_steadyMomentumFlux_implies_sonic
    {P P' : ℝ → ℝ} {q : ℝ} {γ : ℝ → ℝ} {μ₀ : ℝ}
    (hP_cd : ContDiffAt ℝ 1 P (γ μ₀)) (hP : HasDerivAt P (P' (γ μ₀)) (γ μ₀))
    (hP'_nn : 0 ≤ P' (γ μ₀)) (hγ0 : γ μ₀ ≠ 0)
    (hγ : ∀ᶠ μ in 𝓝 μ₀, steadyMomentumFluxResidual P q (μ, γ μ) = 0)
    (hγc : ContinuousAt γ μ₀)
    (hbif : Bifurcation.IsBifurcationPointAlong (steadyMomentumFluxResidual P q) γ μ₀) :
    IsSonicState P' (γ μ₀) (q / γ μ₀) := by
  by_contra hns
  exact not_isBifurcationPointAlong_steadyMomentumFlux_of_nonSonic
    hP_cd hP hP'_nn hγ0 hγ hγc hns hbif

private lemma strictMonoOn_sq_mul_deriv {P P' P'' : ℝ → ℝ}
    (hP : ∀ ρ > 0, HasDerivAt P (P' ρ) ρ) (hP' : ∀ ρ > 0, HasDerivAt P' (P'' ρ) ρ)
    (hconv : ∀ ρ > 0, 0 < ρ * P'' ρ + 2 * P' ρ) :
    StrictMonoOn (fun ρ ↦ ρ ^ 2 * P' ρ) (Ioi 0) := fun _ hρ₁ _ _ hlt ↦
  let ⟨h1, h2⟩ := ConservationLaw.sq_mul_deriv_lt_secant_lt_sq_mul_deriv
    (ConservationLaw.strictConvexOn_comp_inv hP hP' hconv) hP hρ₁ hlt
  h1.trans h2

private lemma q_sq_eq_of_isSonicState {P' : ℝ → ℝ} {q ρs : ℝ} (hρs : 0 < ρs)
    (hP' : 0 ≤ P' ρs) (hsonic : IsSonicState P' ρs (q / ρs)) :
    q ^ 2 = ρs ^ 2 * P' ρs := by
  have hsq := (isSonicState_iff_sq hP' (q / ρs)).mp hsonic
  rw [div_pow] at hsq; field_simp [hρs.ne'] at hsq ⊢; linarith

/-- Under genuine nonlinearity $\rho P''(\rho) + 2 P'(\rho) > 0$, `steadyMomentumFlux P q`
is strictly decreasing on the supersonic density interval $(0, \rho_s]$. -/
theorem strictAntiOn_steadyMomentumFlux_supersonic {P P' P'' : ℝ → ℝ}
    (hP : ∀ ρ > 0, HasDerivAt P (P' ρ) ρ) (hP' : ∀ ρ > 0, HasDerivAt P' (P'' ρ) ρ)
    (hP'_pos : ∀ ρ > 0, 0 < P' ρ) (hconv : ∀ ρ > 0, 0 < ρ * P'' ρ + 2 * P' ρ)
    {q ρs : ℝ} (hρs : 0 < ρs) (hsonic : IsSonicState P' ρs (q / ρs)) :
    StrictAntiOn (steadyMomentumFlux P q) (Ioc 0 ρs) := by
  have hsc := ConservationLaw.strictConvexOn_comp_inv hP hP' hconv
  have hsm := strictMonoOn_sq_mul_deriv hP hP' hconv
  have hqsq := q_sq_eq_of_isSonicState hρs (hP'_pos ρs hρs).le hsonic
  intro ρ₁ hρ₁ ρ₂ hρ₂ hlt
  have hρ₁_pos : 0 < ρ₁ := hρ₁.1
  have hρ₂_pos : 0 < ρ₂ := hρ₁_pos.trans hlt
  have hlt_q : ρ₁ * ρ₂ * (P ρ₂ - P ρ₁) / (ρ₂ - ρ₁) < q ^ 2 :=
    (ConservationLaw.sq_mul_deriv_lt_secant_lt_sq_mul_deriv hsc hP hρ₁_pos hlt).2.trans_le
      (hqsq ▸ hsm.monotoneOn hρ₂_pos hρs hρ₂.2)
  have hmul : P ρ₂ - P ρ₁ < q ^ 2 * (ρ₂ - ρ₁) / (ρ₁ * ρ₂) := by
    rw [lt_div_iff₀ (mul_pos hρ₁_pos hρ₂_pos)]
    linarith [(div_lt_iff₀ (sub_pos.mpr hlt)).mp hlt_q]
  have hdiff : q ^ 2 * (ρ₂ - ρ₁) / (ρ₁ * ρ₂) = q ^ 2 / ρ₁ - q ^ 2 / ρ₂ := by
    field_simp [hρ₁_pos.ne', hρ₂_pos.ne']
  rw [steadyMomentumFlux_def, steadyMomentumFlux_def]; linarith

/-- Under genuine nonlinearity $\rho P''(\rho) + 2 P'(\rho) > 0$, `steadyMomentumFlux P q`
is strictly increasing on the subsonic density interval $[\rho_s, \infty)$. -/
theorem strictMonoOn_steadyMomentumFlux_subsonic {P P' P'' : ℝ → ℝ}
    (hP : ∀ ρ > 0, HasDerivAt P (P' ρ) ρ) (hP' : ∀ ρ > 0, HasDerivAt P' (P'' ρ) ρ)
    (hP'_pos : ∀ ρ > 0, 0 < P' ρ) (hconv : ∀ ρ > 0, 0 < ρ * P'' ρ + 2 * P' ρ)
    {q ρs : ℝ} (hρs : 0 < ρs) (hsonic : IsSonicState P' ρs (q / ρs)) :
    StrictMonoOn (steadyMomentumFlux P q) (Ici ρs) := by
  have hsc := ConservationLaw.strictConvexOn_comp_inv hP hP' hconv
  have hsm := strictMonoOn_sq_mul_deriv hP hP' hconv
  have hqsq := q_sq_eq_of_isSonicState hρs (hP'_pos ρs hρs).le hsonic
  intro ρ₁ hρ₁ ρ₂ _hρ₂ hlt
  have hρ₁_pos : 0 < ρ₁ := hρs.trans_le hρ₁
  have hρ₂_pos : 0 < ρ₂ := hρ₁_pos.trans hlt
  have hq_lt : q ^ 2 < ρ₁ * ρ₂ * (P ρ₂ - P ρ₁) / (ρ₂ - ρ₁) :=
    (hqsq ▸ hsm.monotoneOn hρs hρ₁_pos hρ₁).trans_lt
      (ConservationLaw.sq_mul_deriv_lt_secant_lt_sq_mul_deriv hsc hP hρ₁_pos hlt).1
  have hmul : q ^ 2 * (ρ₂ - ρ₁) / (ρ₁ * ρ₂) < P ρ₂ - P ρ₁ := by
    rw [div_lt_iff₀ (mul_pos hρ₁_pos hρ₂_pos)]
    linarith [(lt_div_iff₀ (sub_pos.mpr hlt)).mp hq_lt]
  have hdiff : q ^ 2 * (ρ₂ - ρ₁) / (ρ₁ * ρ₂) = q ^ 2 / ρ₁ - q ^ 2 / ρ₂ := by
    field_simp [hρ₁_pos.ne', hρ₂_pos.ne']
  rw [steadyMomentumFlux_def, steadyMomentumFlux_def]; linarith

private lemma continuousOn_of_strictAntiOn_inv {Φ γ : ℝ → ℝ} {a b μc μ₁ : ℝ}
    (hab : a < b) (hμ : μc < μ₁) (hΦ_anti : StrictAntiOn Φ (Icc a b))
    (hγ_mem : ∀ μ ∈ Icc μc μ₁, γ μ ∈ Icc a b) (hγ_eq : ∀ μ ∈ Icc μc μ₁, Φ (γ μ) = μ)
    (hγ_off : ∀ μ, μ ≤ μc → γ μ = b) :
    ContinuousAt γ μc ∧ ContinuousOn γ (Ico μc μ₁) := by
  have hb : γ μc = b := hγ_off μc le_rfl
  have hΦb : Φ b = μc := by rw [← hb]; exact hγ_eq μc ⟨le_rfl, hμ.le⟩
  have hcat : ContinuousAt γ μc := by
    rw [Metric.continuousAt_iff]; intro ε hε
    set δ₀ := min (ε / 2) ((b - a) / 2)
    have hδ₀_pos : 0 < δ₀ := lt_min (half_pos hε) (half_pos (sub_pos.mpr hab))
    have hδ₀_lt : δ₀ < b - a := (min_le_right _ _).trans_lt (half_lt_self (sub_pos.mpr hab))
    have h_mem : b - δ₀ ∈ Icc a b := ⟨by linarith, by linarith⟩
    have hμhi : μc < Φ (b - δ₀) := hΦb ▸ hΦ_anti h_mem ⟨hab.le, le_rfl⟩ (by linarith)
    refine ⟨min (Φ (b - δ₀) - μc) (μ₁ - μc), lt_min (sub_pos.mpr hμhi) (sub_pos.mpr hμ), ?_⟩
    intro μ hdist; rw [Real.dist_eq] at hdist ⊢
    rcases le_or_gt μ μc with hle | hgt
    · rw [hγ_off μ hle, hb, sub_self, abs_zero]; exact hε
    · have hμ_mem : μ ∈ Icc μc μ₁ :=
        ⟨hgt.le, by linarith [abs_lt.mp hdist, min_le_right (Φ (b - δ₀) - μc) (μ₁ - μc)]⟩
      have hμ_lt : μ < Φ (b - δ₀) :=
        by linarith [abs_lt.mp hdist, min_le_left (Φ (b - δ₀) - μc) (μ₁ - μc)]
      have hγ_gt : b - δ₀ < γ μ := by
        by_contra hle'; push Not at hle'
        have hleΦ := hΦ_anti.antitoneOn (hγ_mem μ hμ_mem) h_mem hle'
        rw [hγ_eq μ hμ_mem] at hleΦ; linarith
      have hγ_le : γ μ ≤ b := (hγ_mem μ hμ_mem).2
      rw [hb, abs_sub_lt_iff]; constructor <;> linarith [min_le_left (ε / 2) ((b - a) / 2)]
  refine ⟨hcat, fun μ₀ hμ₀ ↦ ?_⟩
  rcases eq_or_lt_of_le hμ₀.1 with rfl | hμ₀_gt
  · exact hcat.continuousWithinAt
  · rw [Metric.continuousWithinAt_iff]; intro ε hε
    have hγ₀_mem := hγ_mem μ₀ ⟨hμ₀.1, hμ₀.2.le⟩
    have hγ₀_lt : γ μ₀ < b := lt_of_le_of_ne hγ₀_mem.2 fun hEq ↦ by
      have := hγ_eq μ₀ ⟨hμ₀.1, hμ₀.2.le⟩; rw [hEq, hΦb] at this; linarith
    have hγ₀_gt : a < γ μ₀ := lt_of_le_of_ne hγ₀_mem.1 fun hEq ↦ by
      have h1 : μ₀ = Φ a := by rw [hEq, hγ_eq μ₀ ⟨hμ₀.1, hμ₀.2.le⟩]
      have h2 : Φ (γ μ₁) = μ₁ := hγ_eq μ₁ ⟨hμ.le, le_rfl⟩
      have h3 := hΦ_anti.antitoneOn ⟨le_rfl, hab.le⟩ (hγ_mem μ₁ ⟨hμ.le, le_rfl⟩)
        (hγ_mem μ₁ ⟨hμ.le, le_rfl⟩).1
      linarith [hμ₀.2]
    set δ₀ := min (ε / 2) (min (γ μ₀ - a) (b - γ μ₀))
    have hδ₀_pos : 0 < δ₀ :=
      lt_min (half_pos hε) (lt_min (sub_pos.mpr hγ₀_gt) (sub_pos.mpr hγ₀_lt))
    have hδ₀_le_ε : δ₀ ≤ ε / 2 := min_le_left _ _
    have hδ₀_le_left : δ₀ ≤ γ μ₀ - a := (min_le_right _ _).trans (min_le_left _ _)
    have hδ₀_le_right : δ₀ ≤ b - γ μ₀ := (min_le_right _ _).trans (min_le_right _ _)
    have hlo_mem : γ μ₀ - δ₀ ∈ Icc a b := ⟨by linarith, by linarith⟩
    have hhi_mem : γ μ₀ + δ₀ ∈ Icc a b := ⟨by linarith, by linarith⟩
    have hμ₀_eq : Φ (γ μ₀) = μ₀ := hγ_eq μ₀ ⟨hμ₀.1, hμ₀.2.le⟩
    have hμ_lo : Φ (γ μ₀ + δ₀) < μ₀ := by linarith [hμ₀_eq, hΦ_anti hγ₀_mem hhi_mem (by linarith)]
    have hμ_hi : μ₀ < Φ (γ μ₀ - δ₀) := by linarith [hμ₀_eq, hΦ_anti hlo_mem hγ₀_mem (by linarith)]
    refine ⟨min (μ₀ - Φ (γ μ₀ + δ₀)) (Φ (γ μ₀ - δ₀) - μ₀),
      lt_min (sub_pos.mpr hμ_lo) (sub_pos.mpr hμ_hi), ?_⟩
    intro μ hμ_ico hdist; rw [Real.dist_eq] at hdist ⊢
    have hμ_icc : μ ∈ Icc μc μ₁ := ⟨hμ_ico.1, hμ_ico.2.le⟩
    have hlt_hi : γ μ < γ μ₀ + δ₀ := by
      by_contra hge; push Not at hge
      have hleΦ := hΦ_anti.antitoneOn hhi_mem (hγ_mem μ hμ_icc) hge
      rw [hγ_eq μ hμ_icc] at hleΦ
      linarith [abs_lt.mp hdist, min_le_left (μ₀ - Φ (γ μ₀ + δ₀)) (Φ (γ μ₀ - δ₀) - μ₀)]
    have hgt_lo : γ μ₀ - δ₀ < γ μ := by
      by_contra hle; push Not at hle
      have hleΦ := hΦ_anti.antitoneOn (hγ_mem μ hμ_icc) hlo_mem hle
      rw [hγ_eq μ hμ_icc] at hleΦ
      linarith [abs_lt.mp hdist, min_le_right (μ₀ - Φ (γ μ₀ + δ₀)) (Φ (γ μ₀ - δ₀) - μ₀)]
    rw [abs_sub_lt_iff]; constructor <;> linarith

private lemma continuousOn_of_strictMonoOn_inv {Φ γ : ℝ → ℝ} {a b μc μ₁ : ℝ}
    (hab : a < b) (hμ : μc < μ₁) (hΦ_mono : StrictMonoOn Φ (Icc a b))
    (hγ_mem : ∀ μ ∈ Icc μc μ₁, γ μ ∈ Icc a b) (hγ_eq : ∀ μ ∈ Icc μc μ₁, Φ (γ μ) = μ)
    (hγ_off : ∀ μ, μ ≤ μc → γ μ = a) :
    ContinuousAt γ μc ∧ ContinuousOn γ (Ico μc μ₁) := by
  have hanti : StrictAntiOn (fun x ↦ Φ (-x)) (Icc (-b) (-a)) := fun x hx y hy hxy ↦
    hΦ_mono ⟨by linarith [hy.2], by linarith [hy.1]⟩
      ⟨by linarith [hx.2], by linarith [hx.1]⟩ (by linarith)
  have hneg := continuousOn_of_strictAntiOn_inv (Φ := fun x ↦ Φ (-x)) (γ := fun μ ↦ -γ μ)
    (a := -b) (b := -a) (by linarith) hμ hanti
    (fun μ hμ' ↦ ⟨by linarith [(hγ_mem μ hμ').2], by linarith [(hγ_mem μ hμ').1]⟩)
    (fun μ hμ' ↦ by simp [hγ_eq μ hμ']) (fun μ hμ' ↦ by simp [hγ_off μ hμ'])
  exact ⟨by simpa using hneg.1.neg, by simpa using hneg.2.neg⟩

private lemma isBifurcationPointAlong_of_companionBranch {F : ℝ × ℝ → ℝ} {γ γ' : ℝ → ℝ}
    {μc μ₁ : ℝ} (hμc_lt : μc < μ₁) (hγc : F (μc, γ μc) = 0)
    (hγ'_at : γ' μc = γ μc) (hγ'_cont : ContinuousAt γ' μc)
    (hγ'_sol : ∀ μ ∈ Set.Ioo μc μ₁, F (μ, γ' μ) = 0)
    (hγ'_ne : ∀ μ ∈ Set.Ioo μc μ₁, γ' μ ≠ γ μ) :
    Bifurcation.IsBifurcationPointAlong F γ μc := by
  rw [Bifurcation.isBifurcationPointAlong_iff_forall_ball]
  refine ⟨hγc, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.continuousAt_iff.mp hγ'_cont ε hε
  let t := min (ε / 2) (min (δ / 2) ((μ₁ - μc) / 2))
  have ht_pos : 0 < t :=
    lt_min (half_pos hε) (lt_min (half_pos hδ_pos) (half_pos (sub_pos.mpr hμc_lt)))
  have ht_le_ε : t ≤ ε / 2 := min_le_left _ _
  have ht_le_δ : t ≤ δ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have ht_le_μ : t ≤ (μ₁ - μc) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hμ_ioo : μc + t ∈ Set.Ioo μc μ₁ := ⟨by linarith, by linarith⟩
  have hμ_dist_δ : dist (μc + t) μc < δ := by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos ht_pos]; linarith
  have hμ_dist_ε : μc + t ∈ Metric.ball μc ε := by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos ht_pos]; linarith
  exact ⟨μc + t, hμ_dist_ε, γ' (μc + t),
    by rw [Metric.mem_ball, ← hγ'_at]; exact hδ_ball hμ_dist_δ,
    hγ'_sol _ hμ_ioo, hγ'_ne _ hμ_ioo⟩

/-- **Transonic Saddle-Node Bifurcation Theorem**: under genuine nonlinearity
$\rho P''(\rho) + 2 P'(\rho) > 0$ and $P'(\rho) > 0$, at any sonic state $(\rho_s, q / \rho_s)$
with $\mu_c = \Phi(\rho_s)$, there exist $\mu_1 > \mu_c$ and continuous supersonic/subsonic
branches $\gamma_{\mathrm{sup}}, \gamma_{\mathrm{sub}}$ of `steadyMomentumFluxResidual P q` on
$[\mu_c, \mu_1)$ bifurcating from $(\mu_c, \rho_s)$. -/
theorem sonicTransonic_bifurcationSolutionBranch {P P' P'' : ℝ → ℝ}
    (hP : ∀ ρ > 0, HasDerivAt P (P' ρ) ρ) (hP' : ∀ ρ > 0, HasDerivAt P' (P'' ρ) ρ)
    (hP'_pos : ∀ ρ > 0, 0 < P' ρ) (hconv : ∀ ρ > 0, 0 < ρ * P'' ρ + 2 * P' ρ)
    {q ρs : ℝ} (hρs : 0 < ρs) (hsonic : IsSonicState P' ρs (q / ρs)) :
    ∃ μ₁ > steadyMomentumFlux P q ρs, ∃ γ_sup γ_sub : ℝ → ℝ,
      γ_sup (steadyMomentumFlux P q ρs) = ρs ∧ γ_sub (steadyMomentumFlux P q ρs) = ρs ∧
      ContinuousAt γ_sup (steadyMomentumFlux P q ρs) ∧
      ContinuousAt γ_sub (steadyMomentumFlux P q ρs) ∧
      ContinuousOn γ_sup (Set.Ico (steadyMomentumFlux P q ρs) μ₁) ∧
      ContinuousOn γ_sub (Set.Ico (steadyMomentumFlux P q ρs) μ₁) ∧
      Bifurcation.IsSolutionBranchOn (steadyMomentumFluxResidual P q) γ_sup
        (Set.Ico (steadyMomentumFlux P q ρs) μ₁) ∧
      Bifurcation.IsSolutionBranchOn (steadyMomentumFluxResidual P q) γ_sub
        (Set.Ico (steadyMomentumFlux P q ρs) μ₁) ∧
      (∀ μ ∈ Set.Ioo (steadyMomentumFlux P q ρs) μ₁,
        0 < γ_sup μ ∧ γ_sup μ < ρs ∧ ρs < γ_sub μ ∧
          IsSupersonicState P' (γ_sup μ) (q / γ_sup μ) ∧
          IsSubsonicState P' (γ_sub μ) (q / γ_sub μ)) ∧
      Bifurcation.IsBifurcationPointAlong (steadyMomentumFluxResidual P q) γ_sup
        (steadyMomentumFlux P q ρs) ∧
      Bifurcation.IsBifurcationPointAlong (steadyMomentumFluxResidual P q) γ_sub
        (steadyMomentumFlux P q ρs) := by
  let μc := steadyMomentumFlux P q ρs
  let ρ_lo := ρs / 2
  let ρ_hi := 2 * ρs
  have hρ_lo : 0 < ρ_lo := half_pos hρs
  have hρ_lo_lt : ρ_lo < ρs := half_lt_self hρs
  have hρs_lt : ρs < ρ_hi := by linarith
  have hanti := strictAntiOn_steadyMomentumFlux_supersonic hP hP' hP'_pos hconv hρs hsonic
  have hmono := strictMonoOn_steadyMomentumFlux_subsonic hP hP' hP'_pos hconv hρs hsonic
  let μ₁ := min (steadyMomentumFlux P q ρ_lo) (steadyMomentumFlux P q ρ_hi)
  have hμc_lt : μc < μ₁ := lt_min
    (hanti ⟨hρ_lo, hρ_lo_lt.le⟩ ⟨hρs, le_rfl⟩ hρ_lo_lt) (hmono le_rfl hρs_lt.le hρs_lt)
  have hΦ_cont : ContinuousOn (steadyMomentumFlux P q) (Ioi 0) := fun ρ hρ ↦
    (hasDerivAt_steadyMomentumFlux q (hP ρ hρ) hρ.ne').continuousAt.continuousWithinAt
  have hsup_ex : ∀ μ ∈ Icc μc μ₁, ∃ ρ ∈ Icc ρ_lo ρs, steadyMomentumFlux P q ρ = μ :=
    fun μ hμ ↦ intermediate_value_Icc' hρ_lo_lt.le
      (hΦ_cont.mono fun _ hx ↦ hρ_lo.trans_le hx.1) ⟨hμ.1, hμ.2.trans (min_le_left _ _)⟩
  have hsub_ex : ∀ μ ∈ Icc μc μ₁, ∃ ρ ∈ Icc ρs ρ_hi, steadyMomentumFlux P q ρ = μ :=
    fun μ hμ ↦ intermediate_value_Icc hρs_lt.le
      (hΦ_cont.mono fun _ hx ↦ hρs.trans_le hx.1) ⟨hμ.1, hμ.2.trans (min_le_right _ _)⟩
  classical
  let γ_sup : ℝ → ℝ := fun μ ↦
    if h : μ ∈ Icc μc μ₁ then Classical.choose (hsup_ex μ h) else ρs
  let γ_sub : ℝ → ℝ := fun μ ↦
    if h : μ ∈ Icc μc μ₁ then Classical.choose (hsub_ex μ h) else ρs
  have hγ_sup_mem : ∀ μ ∈ Icc μc μ₁, γ_sup μ ∈ Icc ρ_lo ρs := fun μ hμ ↦ by
    dsimp [γ_sup]; split_ifs; exact (Classical.choose_spec (hsup_ex μ hμ)).1
  have hγ_sup_eq : ∀ μ ∈ Icc μc μ₁, steadyMomentumFlux P q (γ_sup μ) = μ := fun μ hμ ↦ by
    dsimp [γ_sup]; split_ifs; exact (Classical.choose_spec (hsup_ex μ hμ)).2
  have hγ_sup_off : ∀ μ, μ ≤ μc → γ_sup μ = ρs := fun μ hμ ↦ by
    rcases eq_or_lt_of_le hμ with rfl | hlt
    · have hmem := hγ_sup_mem μc ⟨le_rfl, hμc_lt.le⟩
      exact hanti.injOn ⟨hρ_lo.trans_le hmem.1, hmem.2⟩ ⟨hρs, le_rfl⟩
        (hγ_sup_eq μc ⟨le_rfl, hμc_lt.le⟩)
    · dsimp [γ_sup]; split_ifs with h
      · exact False.elim (hlt.not_ge h.1)
      · rfl
  have hγ_sub_mem : ∀ μ ∈ Icc μc μ₁, γ_sub μ ∈ Icc ρs ρ_hi := fun μ hμ ↦ by
    dsimp [γ_sub]; split_ifs; exact (Classical.choose_spec (hsub_ex μ hμ)).1
  have hγ_sub_eq : ∀ μ ∈ Icc μc μ₁, steadyMomentumFlux P q (γ_sub μ) = μ := fun μ hμ ↦ by
    dsimp [γ_sub]; split_ifs; exact (Classical.choose_spec (hsub_ex μ hμ)).2
  have hγ_sub_off : ∀ μ, μ ≤ μc → γ_sub μ = ρs := fun μ hμ ↦ by
    rcases eq_or_lt_of_le hμ with rfl | hlt
    · exact hmono.injOn (hγ_sub_mem μc ⟨le_rfl, hμc_lt.le⟩).1 le_rfl
        (hγ_sub_eq μc ⟨le_rfl, hμc_lt.le⟩)
    · dsimp [γ_sub]; split_ifs with h
      · exact False.elim (hlt.not_ge h.1)
      · rfl
  have hsup_cont := continuousOn_of_strictAntiOn_inv hρ_lo_lt hμc_lt
    (hanti.mono fun _ hx ↦ ⟨hρ_lo.trans_le hx.1, hx.2⟩) hγ_sup_mem hγ_sup_eq hγ_sup_off
  have hsub_cont := continuousOn_of_strictMonoOn_inv hρs_lt hμc_lt
    (hmono.mono fun _ hx ↦ hx.1) hγ_sub_mem hγ_sub_eq hγ_sub_off
  have hsup_at : γ_sup μc = ρs := hγ_sup_off μc le_rfl
  have hsub_at : γ_sub μc = ρs := hγ_sub_off μc le_rfl
  have hsup_br : Bifurcation.IsSolutionBranchOn (steadyMomentumFluxResidual P q) γ_sup
      (Set.Ico μc μ₁) := fun μ hμ ↦ by
    rw [steadyMomentumFluxResidual_def, hγ_sup_eq μ ⟨hμ.1, hμ.2.le⟩, sub_self]
  have hsub_br : Bifurcation.IsSolutionBranchOn (steadyMomentumFluxResidual P q) γ_sub
      (Set.Ico μc μ₁) := fun μ hμ ↦ by
    rw [steadyMomentumFluxResidual_def, hγ_sub_eq μ ⟨hμ.1, hμ.2.le⟩, sub_self]
  have hsm := strictMonoOn_sq_mul_deriv hP hP' hconv
  have hqsq := q_sq_eq_of_isSonicState hρs (hP'_pos ρs hρs).le hsonic
  have hreg : ∀ μ ∈ Set.Ioo μc μ₁,
      0 < γ_sup μ ∧ γ_sup μ < ρs ∧ ρs < γ_sub μ ∧
        IsSupersonicState P' (γ_sup μ) (q / γ_sup μ) ∧
        IsSubsonicState P' (γ_sub μ) (q / γ_sub μ) := by
    intro μ hμ
    have hμ_icc : μ ∈ Icc μc μ₁ := ⟨hμ.1.le, hμ.2.le⟩
    have hsup_pos : 0 < γ_sup μ := hρ_lo.trans_le (hγ_sup_mem μ hμ_icc).1
    have hsup_lt : γ_sup μ < ρs := lt_of_le_of_ne (hγ_sup_mem μ hμ_icc).2 fun heq ↦
      hμ.1.ne (by simpa [heq] using hγ_sup_eq μ hμ_icc)
    have hsub_gt : ρs < γ_sub μ := lt_of_le_of_ne (hγ_sub_mem μ hμ_icc).1 fun heq ↦
      hμ.1.ne (by simpa [← heq] using hγ_sub_eq μ hμ_icc)
    have hsub_pos : 0 < γ_sub μ := hρs.trans hsub_gt
    have hsup_state : IsSupersonicState P' (γ_sup μ) (q / γ_sup μ) := by
      rw [isSupersonicState_iff_sq (hP'_pos _ hsup_pos).le, div_pow]
      have hlt_sq := hsm hsup_pos hρs hsup_lt; dsimp only at hlt_sq; rw [← hqsq] at hlt_sq
      exact (lt_div_iff₀ (sq_pos_of_pos hsup_pos)).mpr (by linarith)
    have hsub_state : IsSubsonicState P' (γ_sub μ) (q / γ_sub μ) := by
      rw [isSubsonicState_iff_sq (hP'_pos _ hsub_pos).le, div_pow]
      have hlt_sq := hsm hρs hsub_pos hsub_gt; dsimp only at hlt_sq; rw [← hqsq] at hlt_sq
      exact (div_lt_iff₀ (sq_pos_of_pos hsub_pos)).mpr (by linarith)
    exact ⟨hsup_pos, hsup_lt, hsub_gt, hsup_state, hsub_state⟩
  exact ⟨μ₁, hμc_lt, γ_sup, γ_sub, hsup_at, hsub_at, hsup_cont.1, hsub_cont.1,
    hsup_cont.2, hsub_cont.2, hsup_br, hsub_br, hreg,
    isBifurcationPointAlong_of_companionBranch hμc_lt (hsup_br μc ⟨le_rfl, hμc_lt⟩)
      (hsub_at.trans hsup_at.symm) hsub_cont.1 (fun μ hμ ↦ hsub_br μ ⟨hμ.1.le, hμ.2⟩)
      (fun μ hμ ↦ ((hreg μ hμ).2.1.trans (hreg μ hμ).2.2.1).ne'),
    isBifurcationPointAlong_of_companionBranch hμc_lt (hsub_br μc ⟨le_rfl, hμc_lt⟩)
      (hsup_at.trans hsub_at.symm) hsup_cont.1 (fun μ hμ ↦ hsup_br μ ⟨hμ.1.le, hμ.2⟩)
      (fun μ hμ ↦ ((hreg μ hμ).2.1.trans (hreg μ hμ).2.2.1).ne)⟩

/-- Transonic saddle-node bifurcation for the isentropic $\gamma = 2$ pressure law
$P(\rho) = \rho^2 / 2$, mass flux $q = 1$, and sonic density $\rho_s = 1$ ($\mu_c = 3/2$). -/
theorem isentropicGammaTwo_transonicSteady :
    IsSonicState (fun ρ ↦ ρ) 1 (1 / 1) ∧
      steadyMomentumFlux (fun ρ ↦ ρ ^ 2 / 2) 1 1 = 3 / 2 ∧
      ∃ μ₁ > (3 / 2 : ℝ), ∃ γ_sup γ_sub : ℝ → ℝ,
        Bifurcation.IsSolutionBranchOn
          (steadyMomentumFluxResidual (fun ρ ↦ ρ ^ 2 / 2) 1) γ_sup (Set.Ico (3 / 2) μ₁) ∧
        Bifurcation.IsSolutionBranchOn
          (steadyMomentumFluxResidual (fun ρ ↦ ρ ^ 2 / 2) 1) γ_sub (Set.Ico (3 / 2) μ₁) ∧
        (∀ μ ∈ Set.Ioo (3 / 2) μ₁,
          γ_sup μ < 1 ∧ 1 < γ_sub μ ∧
            IsSupersonicState (fun ρ ↦ ρ) (γ_sup μ) (1 / γ_sup μ) ∧
            IsSubsonicState (fun ρ ↦ ρ) (γ_sub μ) (1 / γ_sub μ)) ∧
        Bifurcation.IsBifurcationPointAlong
          (steadyMomentumFluxResidual (fun ρ ↦ ρ ^ 2 / 2) 1) γ_sup (3 / 2) ∧
        Bifurcation.IsBifurcationPointAlong
          (steadyMomentumFluxResidual (fun ρ ↦ ρ ^ 2 / 2) 1) γ_sub (3 / 2) := by
  have hsonic : IsSonicState (fun ρ ↦ ρ) 1 (1 / 1) := by
    rw [isSonicState_iff_sq (by norm_num : (0 : ℝ) ≤ 1)]; norm_num
  have hμc : steadyMomentumFlux (fun ρ ↦ ρ ^ 2 / 2) 1 1 = 3 / 2 := by
    rw [steadyMomentumFlux_def]; norm_num
  obtain ⟨μ₁, hμ₁, γ_sup, γ_sub, _, _, _, _, _, _, hbr_sup, hbr_sub, hreg, hbif_sup, hbif_sub⟩ :=
    sonicTransonic_bifurcationSolutionBranch (P := fun ρ ↦ ρ ^ 2 / 2) (P' := fun ρ ↦ ρ)
      (P'' := fun _ ↦ 1) (fun ρ _ ↦ by simpa using (hasDerivAt_pow 2 ρ).div_const 2)
      (fun ρ _ ↦ hasDerivAt_id ρ) (fun _ hρ ↦ hρ) (fun ρ hρ ↦ by linarith) one_pos hsonic
  rw [hμc] at hμ₁ hbr_sup hbr_sub hreg hbif_sup hbif_sub
  exact ⟨hsonic, hμc, μ₁, hμ₁, γ_sup, γ_sub, hbr_sup, hbr_sub,
    fun μ hμ ↦ let h := hreg μ hμ; ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩,
    hbif_sup, hbif_sub⟩

/-- Absence of bifurcation at a strictly subsonic steady state: for $P(\rho) = \rho$,
$q = 1$, and $\mu_0 = 5/2$, $\gamma(\mu) = (\mu + \sqrt{\mu^2 - 4}) / 2$ has $\gamma(5/2) = 2$,
subsonic velocity $u = 1/2 < 1$, and no bifurcation at $\mu_0 = 5/2$. -/
theorem barotropicNonSonic_noBifurcation :
    let γ : ℝ → ℝ := fun μ ↦ (μ + Real.sqrt (μ ^ 2 - 4)) / 2
    γ (5 / 2) = 2 ∧ IsSubsonicState (fun _ ↦ 1) 2 (1 / 2) ∧
      ¬ IsSonicState (fun _ ↦ 1) 2 (1 / 2) ∧
      ¬ Bifurcation.IsBifurcationPointAlong
        (steadyMomentumFluxResidual (fun ρ ↦ ρ) 1) γ (5 / 2) := by
  intro γ
  have hγ0 : γ (5 / 2) = 2 := by
    dsimp [γ]; rw [show (5 / 2 : ℝ) ^ 2 - 4 = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hsub : IsSubsonicState (fun _ ↦ 1) 2 (1 / 2) := by
    rw [isSubsonicState_iff_sq (by norm_num : (0 : ℝ) ≤ 1)]; norm_num
  have hns : ¬ IsSonicState (fun _ ↦ 1) 2 (1 / 2) := by
    rw [isSonicState_iff_sq (by norm_num : (0 : ℝ) ≤ 1)]; norm_num
  have hbranch : ∀ᶠ μ in 𝓝 (5 / 2 : ℝ),
      steadyMomentumFluxResidual (fun ρ ↦ ρ) 1 (μ, γ μ) = 0 := by
    filter_upwards [Ioi_mem_nhds (by norm_num : (2 : ℝ) < 5 / 2)] with μ hμ
    have hμ2 : 2 < μ := hμ
    have hμ_sq : 0 < μ ^ 2 - 4 := by nlinarith
    have hs_pos : 0 < Real.sqrt (μ ^ 2 - 4) := Real.sqrt_pos.mpr hμ_sq
    have hγ_pos : 0 < γ μ := by dsimp [γ]; linarith
    have hsq_s : Real.sqrt (μ ^ 2 - 4) ^ 2 = μ ^ 2 - 4 := Real.sq_sqrt hμ_sq.le
    have hquad : (γ μ) ^ 2 - μ * γ μ + 1 = 0 := by
      dsimp [γ]
      linarith [show ((μ + Real.sqrt (μ ^ 2 - 4)) / 2) ^ 2 -
          μ * ((μ + Real.sqrt (μ ^ 2 - 4)) / 2) + 1 =
          (Real.sqrt (μ ^ 2 - 4) ^ 2 - (μ ^ 2 - 4)) / 4 by ring]
    rw [steadyMomentumFluxResidual_def, steadyMomentumFlux_def, one_pow]
    field_simp [hγ_pos.ne']; linarith
  refine ⟨hγ0, hsub, hns, not_isBifurcationPointAlong_steadyMomentumFlux_of_nonSonic
    (P' := fun _ ↦ 1) contDiffAt_id (by rw [hγ0]; exact hasDerivAt_id 2)
    (by norm_num) (by rw [hγ0]; norm_num) hbranch (by dsimp [γ]; fun_prop)
    (by rw [hγ0]; simpa using hns)⟩

end SonicAndSteadyMomentum

end PaperLib.Analysis.PDE.BarotropicFlow

end
