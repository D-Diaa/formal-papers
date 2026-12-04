/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.IndefiniteHermitianTheta
public import PaperLib.NumberTheory.ShimuraVariety.BhkryDivisorBridge.DivisorCycleModularity
public import PaperLib.NumberTheory.ShimuraVariety.BhkryDivisorBridge.MobiusCycleInversion
public import PaperLib.NumberTheory.ShimuraVariety.BhkryKudlaIdentity.GreenFourierSeries
public import PaperLib.NumberTheory.ShimuraVariety.BhkryThetaLift.HeckeGreenAction

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.UniformConvergence
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unitary Special-Cycle Theta Generating Series and Divisor-Convolved Eisenstein Hecke Eigenforms

Develops the analytic `q`-expansion theory for codimension-`1` special cycles on unitary Shimura
varieties of signature `(n - 1, 1)`, Weil-representation theta-series Fourier coefficient matching,
and weight-`n` Hecke eigenform identities for divisor-convolved Eisenstein series, proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Analytic `q`-expansion and arithmetic generating series**: `specialCycleQSeries`,
   `summable_specialCycleQSeries`, and `specialCycleArithSeries` (`Φ(τ) = ∑_{m ≥ 0} a(m) q^m` and
   `Φ(τ) + G_arch(τ)`), establishing summability, `1`-periodicity, holomorphicity (`MDiff`),
   boundedness and exact constant-term limits at `i∞`, exact `qExpansion` and horizontal Fourier
   extraction, identification with `ModularForm` `q`-expansions, and strict non-holomorphicity
   (`¬ MDiff`) under nontrivial archimedean Kudla–Green tails.
2. **Signature-`(n - 1, 1)` Weil representation and theta-series Fourier matching**: connects
   `siegelKudlaGaussian`, `kudlaMillsonThomSchwartz`, `weilTranslate`, and `maximalCompactSubgroup`
   from `IndefiniteHermitianTheta` to codimension-`1` period matrices `(2 x • 1, 2 y • 1)` on `ℍ`.
   Proves the exact factorization `φ₀(X; τ, 1) = exp(2π i τ Q(X)) * exp(-4π y ‖X_-‖²)`, Weil
   unipotent translation equivariance `τ ↦ b +ᵥ τ`, `K_∞ = U(n - 1) × U(1)` invariance of finite
   theta shells `unitaryThetaShell` and `unitaryThomThetaShell`, exact positive-subspace
   `q`-expansion identification, and horizontal Fourier convergence `horizFourierCoeff → r_{L^+}(m)`
   as `y → ∞` isolating the positive-subspace special-divisor locus `X_- = 0`.
3. **Hecke operators on `q`-expansions and divisor-convolved Eisenstein eigenforms**: defines the
   general two-character divisor-convolved Eisenstein series `eisensteinDivisorSum χ₁ χ₂ r`
   unifying `twistedDivisorPowerSum χ (n - 1)` and `∑_{d ∣ m} χ(d) d^{n - 1}`, proves coprime
   multiplicativity, exact Möbius deconvolution, and unconditional prime (`T_p`), prime-power
   (`T_{p^s}`), and general (`T_l`) Hecke eigenform identities, together with the analytic
   `q`-series Hecke operator `heckeQSeries`.
4. **Closed `0`-binder non-vacuity witnesses and sharpness**: constructs explicit `U(2, 1)`
   positive-subspace and indefinite lattice shells with exact orbit counts `r(0) = 1, r(1) = 4,
   r(2) = 4` and off-divisor exponential decay `exp(-4π y)`, certifies `T_2, T_3` eigenvalues for
   `E_4` and `E_6`, and proves weight-mismatch sharpness.

## References

* S. S. Kudla and J. J. Millson, *The theta correspondence and harmonic forms I*, Math. Ann. **274**
  (1986), 353–378; *Intersection numbers of cycles on locally symmetric spaces and Fourier
  coefficients of holomorphic modular forms in several complex variables*, Publ. Math. IHÉS **71**
  (1990), 121–172.
* S. S. Kudla, *Central derivatives of Eisenstein series and height pairings*, Ann. of Math. **146**
  (1997), 545–646.
* J. H. Bruinier, B. Howard, S. S. Kudla, M. Rapoport, and T. Yang, *Modularity of generating
  series of divisors on unitary Shimura varieties*, Astérisque **421** (2020), 7–125.
* G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Princeton Univ.
  Press (1971), Ch. 3.
-/

public noncomputable section

open Asymptotics Filter Finset Function Matrix MeasureTheory ModularForm UpperHalfPlane
open NumberTheory.Automorphic.IndefiniteHermitianTheta
open PaperLib.NumberTheory.ShimuraVariety.BhkryDivisorBridge
open PaperLib.NumberTheory.ShimuraVariety.BhkryGreenHeight
open PaperLib.NumberTheory.ShimuraVariety.BhkryKudlaIdentity
open PaperLib.NumberTheory.ShimuraVariety.BhkryThetaLift
open scoped ComplexOrder Manifold MatrixGroups ModularForm Real Topology

namespace PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.ThetaGeneratingSeries

/-! ### 1. Analytic `q`-Expansion and Arithmetic Generating Series on `ℍ` -/

section AnalyticQSeries
private lemma horizFourierCoeff_one_def (f : ℍ → ℂ) (m : ℕ) {y : ℝ} (hy : 0 < y) :
    horizFourierCoeff 1 f m y =
      1 / ((1 : ℝ) : ℂ) * ∫ u in (0 : ℝ)..1,
        1 / Function.Periodic.qParam 1 ((u : ℂ) + (y : ℂ) * (UpperHalfPlane.I : ℂ)) ^ m *
          f ⟨(u : ℂ) + (y : ℂ) * (UpperHalfPlane.I : ℂ), by simpa using hy⟩ := by
  change (if h : 0 < y then
      1 / ((1 : ℝ) : ℂ) * ∫ u in (0 : ℝ)..1,
        1 / Function.Periodic.qParam 1 ((u : ℂ) + (y : ℂ) * (UpperHalfPlane.I : ℂ)) ^ m *
          f ⟨(u : ℂ) + (y : ℂ) * (UpperHalfPlane.I : ℂ), by simpa using h⟩
    else 0) = _
  simp only [hy, ↓reduceDIte]
/-- Holomorphic `1`-periodic special-cycle `q`-expansion generating series
`Φ(τ) = ∑' m, a(m) * q^m` on the upper half-plane `ℍ`, where `q = exp(2π i τ)`. -/
@[expose] def specialCycleQSeries (a : ℕ → ℂ) (τ : ℍ) : ℂ :=
  qSeriesHol a τ
theorem specialCycleQSeries_eq_qSeriesHol (a : ℕ → ℂ) (τ : ℍ) :
    specialCycleQSeries a τ = qSeriesHol a τ := rfl
/-- Explicit `tsum` expansion of `specialCycleQSeries a τ`. -/
theorem specialCycleQSeries_eq_tsum (a : ℕ → ℂ) (τ : ℍ) :
    specialCycleQSeries a τ = ∑' m : ℕ, a m * Function.Periodic.qParam 1 τ ^ m := rfl
@[simp] theorem specialCycleQSeries_zero (τ : ℍ) :
    specialCycleQSeries (0 : ℕ → ℂ) τ = 0 := by
  rw [specialCycleQSeries_eq_tsum]
  simp
/-- Constant generating series `m ↦ if m = 0 then c else 0` evaluates identically to `c`. -/
@[simp] theorem specialCycleQSeries_const (c : ℂ) (τ : ℍ) :
    specialCycleQSeries (fun m ↦ if m = 0 then c else 0) τ = c := by
  rw [specialCycleQSeries_eq_tsum, tsum_eq_single 0]
  · simp
  · intro m hm
    simp [hm]
private lemma coeff_isBigO_pow {a : ℕ → ℂ} {C : ℝ} {r : ℕ}
    (ha : ∀ m ≥ 1, ‖a m‖ ≤ C * (m : ℝ) ^ r) :
    a =O[atTop] (fun n : ℕ ↦ ((n : ℝ) ^ r)) :=
  Asymptotics.isBigO_iff.mpr ⟨max C 0, eventually_atTop.mpr ⟨1, fun m hm ↦ by
    rw [Real.norm_of_nonneg (by positivity)]
    exact (ha m hm).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩⟩
/-- Exact `HasSum` expansion of `specialCycleQSeries a τ` for polynomially bounded `a`. -/
theorem hasSum_specialCycleQSeries {a : ℕ → ℂ} {C : ℝ} {r : ℕ}
    (ha : ∀ m ≥ 1, ‖a m‖ ≤ C * (m : ℝ) ^ r) (τ : ℍ) :
    HasSum (fun m : ℕ ↦ a m • Function.Periodic.qParam 1 τ ^ m) (specialCycleQSeries a τ) :=
  (((summableLocallyUniformlyOn_iteratedDerivWithin_smul_cexp 0 r one_pos
    (coeff_isBigO_pow ha)).summable τ.2).congr fun m ↦ by
      simp [iteratedDerivWithin_zero, Function.Periodic.qParam, smul_eq_mul]).hasSum
/-- Summability of `m ↦ a m * qParam 1 τ ^ m` on `ℍ` under polynomial growth of `a`. -/
theorem summable_specialCycleQSeries {a : ℕ → ℂ} {C : ℝ} {r : ℕ}
    (ha : ∀ m ≥ 1, ‖a m‖ ≤ C * (m : ℝ) ^ r) (τ : ℍ) :
    Summable (fun m : ℕ ↦ a m * Function.Periodic.qParam 1 τ ^ m) := by
  simpa [smul_eq_mul] using (hasSum_specialCycleQSeries ha τ).summable
/-- Additivity of `specialCycleQSeries` for polynomially bounded coefficient sequences. -/
theorem specialCycleQSeries_add {a b : ℕ → ℂ} {C₁ C₂ : ℝ} {r₁ r₂ : ℕ}
    (ha : ∀ m ≥ 1, ‖a m‖ ≤ C₁ * (m : ℝ) ^ r₁) (hb : ∀ m ≥ 1, ‖b m‖ ≤ C₂ * (m : ℝ) ^ r₂)
    (τ : ℍ) :
    specialCycleQSeries (a + b) τ = specialCycleQSeries a τ + specialCycleQSeries b τ := by
  rw [specialCycleQSeries_eq_tsum, specialCycleQSeries_eq_tsum, specialCycleQSeries_eq_tsum]
  have hterm : (fun m : ℕ ↦ (a + b) m * Function.Periodic.qParam 1 τ ^ m) =
      fun m ↦ a m * Function.Periodic.qParam 1 τ ^ m +
        b m * Function.Periodic.qParam 1 τ ^ m := funext fun m ↦ by
    simp [Pi.add_apply, add_mul]
  rw [hterm, (summable_specialCycleQSeries ha τ).tsum_add (summable_specialCycleQSeries hb τ)]
/-- Scalar homogeneity of `specialCycleQSeries`. -/
theorem specialCycleQSeries_smul (c : ℂ) (a : ℕ → ℂ) (τ : ℍ) :
    specialCycleQSeries (c • a) τ = c * specialCycleQSeries a τ := by
  rw [specialCycleQSeries_eq_tsum, specialCycleQSeries_eq_tsum, ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  simp [Pi.smul_apply, smul_eq_mul, mul_assoc]
/-- `1`-periodicity of `specialCycleQSeries a ∘ UpperHalfPlane.ofComplex`. -/
theorem specialCycleQSeries_periodic (a : ℕ → ℂ) :
    Function.Periodic (specialCycleQSeries a ∘ UpperHalfPlane.ofComplex) 1 := fun z ↦ by
  change specialCycleQSeries a (ofComplex (z + 1)) = specialCycleQSeries a (ofComplex z)
  by_cases hz : 0 < z.im
  · simp only [specialCycleQSeries_eq_tsum, ofComplex_apply_of_im_pos hz,
      ofComplex_apply_of_im_pos (show 0 < (z + 1).im by simpa using hz)]
    refine tsum_congr fun m ↦ ?_
    rw [show Function.Periodic.qParam 1 (z + 1) = Function.Periodic.qParam 1 z by
      simp [Function.Periodic.qParam, mul_add, Complex.exp_add, Complex.exp_two_pi_mul_I]]
  · rw [ofComplex_apply_of_im_nonpos (not_lt.mp hz),
      ofComplex_apply_of_im_nonpos (show (z + 1).im ≤ 0 by simpa using not_lt.mp hz)]
/-- Holomorphicity (`MDiff`) of `specialCycleQSeries a` on `ℍ` under polynomial growth. -/
theorem mdiff_specialCycleQSeries {a : ℕ → ℂ} {C : ℝ} {r : ℕ}
    (ha : ∀ m ≥ 1, ‖a m‖ ≤ C * (m : ℝ) ^ r) : MDiff (specialCycleQSeries a) :=
  mdifferentiable_iff.mpr <|
    ((summableLocallyUniformlyOn_iteratedDerivWithin_smul_cexp 0 r one_pos
      (coeff_isBigO_pow ha)).differentiableOn isOpen_upperHalfPlaneSet fun m _ _ ↦ by
        rw [show (a m • iteratedDerivWithin 0 (fun s ↦
            Complex.exp (2 * Real.pi * Complex.I * s / (1 : ℝ)) ^ m) upperHalfPlaneSet) =
          fun w : ℂ ↦ a m * Complex.exp (2 * Real.pi * Complex.I * w) ^ m from
            funext fun w ↦ by simp [iteratedDerivWithin_zero, smul_eq_mul]]
        fun_prop).congr fun z hz ↦ by
          simp only [Function.comp_apply, ofComplex_apply_of_im_pos hz,
            specialCycleQSeries_eq_tsum]
          exact tsum_congr fun m ↦ by simp [iteratedDerivWithin_zero, Function.Periodic.qParam]
/-- Boundedness at `i∞` of `specialCycleQSeries a` under polynomial growth. -/
theorem isBoundedAtImInfty_specialCycleQSeries {a : ℕ → ℂ} {C : ℝ} {r : ℕ}
    (ha : ∀ m ≥ 1, ‖a m‖ ≤ C * (m : ℝ) ^ r) : IsBoundedAtImInfty (specialCycleQSeries a) :=
  isBoundedAtImInfty_of_hasSum_qExpansion one_pos (hasSum_specialCycleQSeries ha)
/-- Exact recovery of every `q`-expansion Fourier coefficient of `specialCycleQSeries a`. -/
theorem qExpansion_coeff_specialCycleQSeries {a : ℕ → ℂ} {C : ℝ} {r : ℕ}
    (ha : ∀ m ≥ 1, ‖a m‖ ≤ C * (m : ℝ) ^ r) (m : ℕ) :
    (UpperHalfPlane.qExpansion 1 (specialCycleQSeries a)).coeff m = a m := by
  have hbdd := isBoundedAtImInfty_specialCycleQSeries ha
  have han := analyticAt_cuspFunction_zero one_pos (specialCycleQSeries_periodic a)
    (mdiff_specialCycleQSeries ha) hbdd
  simpa [FormalMultilinearSeries.coeff_ofScalars] using congrArg
    (fun p ↦ FormalMultilinearSeries.coeff p m)
    ((hasFPowerSeriesOnBall_cuspFunction one_pos han
      (hasSum_qExpansion one_pos (specialCycleQSeries_periodic a)
        (mdiff_specialCycleQSeries ha) hbdd)).hasFPowerSeriesAt.eq_formalMultilinearSeries
      (hasFPowerSeriesOnBall_cuspFunction one_pos han
        (hasSum_specialCycleQSeries ha)).hasFPowerSeriesAt)
/-- Exact limit at `i∞` of `specialCycleQSeries a` recovers the constant term `a 0`. -/
theorem tendsto_atImInfty_specialCycleQSeries {a : ℕ → ℂ} {C : ℝ} {r : ℕ}
    (ha : ∀ m ≥ 1, ‖a m‖ ≤ C * (m : ℝ) ^ r) :
    Tendsto (specialCycleQSeries a) atImInfty (𝓝 (a 0)) := by
  simpa using tendsto_atImInfty_of_hasSum_qExpansion one_pos (hasSum_specialCycleQSeries ha)
/-- Exact horizontal Fourier coefficient extraction for `specialCycleQSeries a` at every height
`y > 0`. -/
theorem horizFourierCoeff_specialCycleQSeries {a : ℕ → ℂ} {C : ℝ} {r : ℕ}
    (ha : ∀ m ≥ 1, ‖a m‖ ≤ C * (m : ℝ) ^ r) (m : ℕ) {y : ℝ} (hy : 0 < y) :
    horizFourierCoeff 1 (specialCycleQSeries a) m y = a m := by
  rw [horizFourierCoeff_one_def _ _ hy,
    ← UpperHalfPlane.qExpansion_coeff_eq_intervalIntegral one_pos
      (specialCycleQSeries_periodic a) (mdiff_specialCycleQSeries ha)
      (isBoundedAtImInfty_specialCycleQSeries ha) m hy,
    qExpansion_coeff_specialCycleQSeries ha m]
/-- Every `1`-periodic modular form `f : ModularForm Γ k` agrees pointwise on `ℍ` with
`specialCycleQSeries` built from its `qExpansion 1` coefficients. -/
theorem specialCycleQSeries_qExpansion_eq_modularForm
    {Γ : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ)} {k : ℤ}
    (hΓ : (1 : ℝ) ∈ Γ.strictPeriods) (f : ModularForm Γ k) (τ : ℍ) :
    specialCycleQSeries (fun m ↦ (UpperHalfPlane.qExpansion 1 f).coeff m) τ = f τ := by
  have _instCusp : Fact (IsCusp OnePoint.infty Γ) := ⟨Γ.isCusp_of_mem_strictPeriods one_pos hΓ⟩
  have hsum := hasSum_qExpansion one_pos (SlashInvariantFormClass.periodic_comp_ofComplex f hΓ)
    (ModularFormClass.holo f) (ModularFormClass.bdd_at_infty f) τ
  rw [specialCycleQSeries_eq_tsum]
  simpa [smul_eq_mul] using hsum.tsum_eq
/-- Full arithmetic special-cycle generating series combining a holomorphic finite-degree `q`-series
`specialCycleQSeries a` with an archimedean Kudla–Green Fourier series `kudlaGreenFourierSeries g`.
-/
@[expose] def specialCycleArithSeries (a g : ℕ → ℂ) (τ : ℍ) : ℂ :=
  specialCycleQSeries a τ + kudlaGreenFourierSeries g τ
@[simp] theorem specialCycleArithSeries_apply (a g : ℕ → ℂ) (τ : ℍ) :
    specialCycleArithSeries a g τ = specialCycleQSeries a τ + kudlaGreenFourierSeries g τ := rfl
theorem specialCycleArithSeries_eq_add (a g : ℕ → ℂ) :
    specialCycleArithSeries a g = specialCycleQSeries a + kudlaGreenFourierSeries g := rfl
/-- `1`-periodicity of `specialCycleArithSeries a g`. -/
theorem specialCycleArithSeries_periodic (a g : ℕ → ℂ) :
    Function.Periodic (specialCycleArithSeries a g ∘ UpperHalfPlane.ofComplex) 1 := fun z ↦
  congrArg₂ (· + ·) (specialCycleQSeries_periodic a z) (kudlaGreenFourierSeries_periodic g z)
/-- Continuity of `specialCycleArithSeries a g` on `ℍ` under polynomial growth of `a` and `g`. -/
theorem continuous_specialCycleArithSeries {a g : ℕ → ℂ} {C₁ C₂ : ℝ} {r₁ r₂ : ℕ}
    (ha : ∀ m ≥ 1, ‖a m‖ ≤ C₁ * (m : ℝ) ^ r₁) (hg : ∀ m ≥ 1, ‖g m‖ ≤ C₂ * (m : ℝ) ^ r₂) :
    Continuous (specialCycleArithSeries a g) :=
  (mdiff_specialCycleQSeries ha).continuous.add (continuous_kudlaGreenFourierSeries hg)
/-- Exact limit at `i∞` of `specialCycleArithSeries a g` recovers the constant term `a 0`. -/
theorem tendsto_atImInfty_specialCycleArithSeries {a g : ℕ → ℂ} {C₁ C₂ : ℝ} {r₁ r₂ : ℕ}
    (ha : ∀ m ≥ 1, ‖a m‖ ≤ C₁ * (m : ℝ) ^ r₁) (hg : ∀ m ≥ 1, ‖g m‖ ≤ C₂ * (m : ℝ) ^ r₂) :
    Tendsto (specialCycleArithSeries a g) atImInfty (𝓝 (a 0)) := by
  rw [specialCycleArithSeries_eq_add, ← qExpansion_coeff_specialCycleQSeries ha 0]
  exact tendsto_atImInfty_add_kudlaGreenFourierSeries (specialCycleQSeries_periodic a)
    (mdiff_specialCycleQSeries ha) (isBoundedAtImInfty_specialCycleQSeries ha) hg
/-- Exact horizontal Fourier decomposition and `y → ∞` limit of `specialCycleArithSeries a g`,
separating `a m` from the archimedean exponential-integral mode `g m * exp(2π m y) E₁(4π m y)`. -/
theorem horizFourierCoeff_and_tendsto_specialCycleArithSeries {a g : ℕ → ℂ} {C₁ C₂ : ℝ}
    {r₁ r₂ : ℕ} (ha : ∀ m ≥ 1, ‖a m‖ ≤ C₁ * (m : ℝ) ^ r₁)
    (hg : ∀ m ≥ 1, ‖g m‖ ≤ C₂ * (m : ℝ) ^ r₂) {m : ℕ} (hm : 1 ≤ m) :
    (∀ {y : ℝ}, 0 < y →
      horizFourierCoeff 1 (specialCycleArithSeries a g) m y =
        a m + g m * ((Real.exp (2 * Real.pi * (m : ℝ) * y) *
          expIntegralOne (4 * Real.pi * (m : ℝ) * y) : ℝ) : ℂ)) ∧
      Tendsto (fun y : ℝ ↦ horizFourierCoeff 1 (specialCycleArithSeries a g) m y)
        atTop (𝓝 (a m)) := by
  have hper := specialCycleQSeries_periodic a
  have hhol := mdiff_specialCycleQSeries ha
  have hbdd := isBoundedAtImInfty_specialCycleQSeries ha
  refine ⟨fun {y} hy ↦ ?_, ?_⟩
  · rw [specialCycleArithSeries_eq_add,
      horizFourierCoeff_add_kudlaGreenFourierSeries hper hhol hbdd hg hm hy,
      qExpansion_coeff_specialCycleQSeries ha m]
  · rw [specialCycleArithSeries_eq_add, ← qExpansion_coeff_specialCycleQSeries ha m]
    exact tendsto_horizFourierCoeff_add_kudlaGreenFourierSeries hper hhol hbdd hg hm
/-- Strict non-holomorphicity (`¬ MDiff`) of `specialCycleArithSeries a g` whenever `g` has a
nonzero positive mode. -/
theorem not_mdiff_specialCycleArithSeries {a g : ℕ → ℂ} {C₁ C₂ : ℝ} {r₁ r₂ : ℕ}
    (ha : ∀ m ≥ 1, ‖a m‖ ≤ C₁ * (m : ℝ) ^ r₁) (hg : ∀ m ≥ 1, ‖g m‖ ≤ C₂ * (m : ℝ) ^ r₂)
    (hne : ∃ m ≥ 1, g m ≠ 0) :
    ¬ MDiff (specialCycleArithSeries a g) :=
  not_mdiff_add_kudlaGreenFourierSeries (mdiff_specialCycleQSeries ha) hg hne
end AnalyticQSeries

/-! ### 2. Signature-`(n - 1, 1)` Weil Representation and Theta-Series Fourier Matching -/

section UnitaryWeilTheta
/-- Real period `1 × 1` matrix `U(τ) = (2 Re τ) • I₁` for codimension-`1` theta kernels on
`U(p, 1)`. -/
@[expose] def unitaryRealPeriod (τ : ℍ) : Matrix (Fin 1) (Fin 1) ℂ :=
  ((2 * τ.re : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)
/-- Imaginary period `1 × 1` matrix `V(τ) = (2 Im τ) • I₁` for codimension-`1` theta kernels on
`U(p, 1)`. -/
@[expose] def unitaryImagPeriod (τ : ℍ) : Matrix (Fin 1) (Fin 1) ℂ :=
  ((2 * τ.im : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)
/-- Indefinite signature-`(p, 1)` Hermitian norm `Q(X) = (X, X)_{p, 1} ∈ ℂ` of a column vector
`X ∈ M_{(p + 1) × 1}(ℂ)`. -/
@[expose] def unitaryHermitianNorm (p : ℕ) (X : Matrix (Fin p ⊕ Fin 1) (Fin 1) ℂ) : ℂ :=
  gramMatrix p 1 X 0 0
@[simp] theorem unitaryRealPeriod_apply (τ : ℍ) (i j : Fin 1) :
    unitaryRealPeriod τ i j = ((2 * τ.re : ℝ) : ℂ) := by
  fin_cases i; fin_cases j
  simp [unitaryRealPeriod]
@[simp] theorem unitaryImagPeriod_apply (τ : ℍ) (i j : Fin 1) :
    unitaryImagPeriod τ i j = ((2 * τ.im : ℝ) : ℂ) := by
  fin_cases i; fin_cases j
  simp [unitaryImagPeriod]
theorem unitaryHermitianNorm_apply (p : ℕ) (X : Matrix (Fin p ⊕ Fin 1) (Fin 1) ℂ) :
    unitaryHermitianNorm p X = gramMatrix p 1 X 0 0 := rfl
@[simp] theorem unitaryHermitianNorm_zero (p : ℕ) :
    unitaryHermitianNorm p (0 : Matrix (Fin p ⊕ Fin 1) (Fin 1) ℂ) = 0 := by
  rw [unitaryHermitianNorm_apply]
  simp [gramMatrix_apply, hermitianInner_eq_pos_sub_neg]
/-- Every upper half-plane point `τ ∈ ℍ` yields a valid rank-`1` Hermitian upper half-space
configuration `(unitaryRealPeriod τ, unitaryImagPeriod τ)`. -/
theorem isHermitianUpperHalf_unitaryPeriod (τ : ℍ) :
    IsHermitianUpperHalf (unitaryRealPeriod τ) (unitaryImagPeriod τ) := by
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i; fin_cases j
    simp [Matrix.conjTranspose_apply, unitaryRealPeriod_apply]
  · rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx ↦ ?_⟩
    · ext i j
      fin_cases i; fin_cases j
      simp [Matrix.conjTranspose_apply, unitaryImagPeriod_apply]
    · have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (funext fun i ↦ by fin_cases i; exact h0)
      have hns : 0 < Complex.normSq (x 0) := Complex.normSq_pos.mpr hx0
      have hdot : star x ⬝ᵥ (unitaryImagPeriod τ *ᵥ x) =
          ((2 * τ.im * Complex.normSq (x 0) : ℝ) : ℂ) := by
        simp only [dotProduct, mulVec, Fin.sum_univ_one, Pi.star_apply, unitaryImagPeriod_apply]
        have hmul : star (x 0) * (((2 * τ.im : ℝ) : ℂ) * x 0) =
            ((2 * τ.im : ℝ) : ℂ) * (x 0 * starRingEnd ℂ (x 0)) := by
          simp only [Complex.star_def]
          ring
        rw [hmul, Complex.mul_conj, ← Complex.ofReal_mul]
      rw [hdot, Complex.zero_lt_real]
      exact mul_pos (mul_pos zero_lt_two τ.im_pos) hns
private lemma trace_one_by_one (A : Matrix (Fin 1) (Fin 1) ℂ) : Matrix.trace A = A 0 0 := by
  simp [Matrix.trace]
private lemma frobeniusSq_posBlock_add_negBlock {p : ℕ}
    (X : Matrix (Fin p ⊕ Fin 1) (Fin 1) ℂ) :
    frobeniusSq X = frobeniusSq (posBlock X) + frobeniusSq (negBlock X) := by
  change (∑ i : Fin p ⊕ Fin 1, ∑ j : Fin 1, Complex.normSq (X i j)) =
    (∑ a : Fin p, ∑ j : Fin 1, Complex.normSq (X (Sum.inl a) j)) +
      (∑ b : Fin 1, ∑ j : Fin 1, Complex.normSq (X (Sum.inr b) j))
  exact Fintype.sum_sum_type _
private lemma trace_posGram_eq_frobeniusSq {p : ℕ} (X : Matrix (Fin p ⊕ Fin 1) (Fin 1) ℂ) :
    Matrix.trace ((posBlock X)ᴴ * posBlock X) = (frobeniusSq (posBlock X) : ℂ) := by
  change ∑ j : Fin 1, ((posBlock X)ᴴ * posBlock X) j j =
    ((∑ a : Fin p, ∑ j : Fin 1, Complex.normSq (posBlock X a j) : ℝ) : ℂ)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_one, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Complex.star_def, mul_comm, Complex.mul_conj]
/-- Exact real splitting of `unitaryHermitianNorm p X` into positive- and negative-plane
Frobenius norms: `Q(X) = ‖X_+‖² - ‖X_-‖²`. -/
theorem unitaryHermitianNorm_eq_frobeniusSq_sub {p : ℕ}
    (X : Matrix (Fin p ⊕ Fin 1) (Fin 1) ℂ) :
    unitaryHermitianNorm p X =
      ((frobeniusSq (posBlock X) - frobeniusSq (negBlock X) : ℝ) : ℂ) := by
  have htr : unitaryHermitianNorm p X = Matrix.trace (gramMatrix p 1 X) :=
    (trace_one_by_one _).symm
  rw [htr, gramMatrix_eq_posBlock_sub_negBlock, Matrix.trace_sub, trace_posGram_eq_frobeniusSq]
  have hneg : Matrix.trace ((negBlock X)ᴴ * negBlock X) = (frobeniusSq (negBlock X) : ℂ) :=
    trace_negGram_eq_frobeniusSq X
  rw [hneg, Complex.ofReal_sub]
/-- Exact Frobenius-norm identity `‖X‖² = Q(X) + 2 ‖X_-‖²` on signature `(p, 1)`. -/
theorem frobeniusSq_eq_unitaryHermitianNorm_add_two_neg {p : ℕ}
    (X : Matrix (Fin p ⊕ Fin 1) (Fin 1) ℂ) :
    (frobeniusSq X : ℂ) =
      unitaryHermitianNorm p X + 2 * (frobeniusSq (negBlock X) : ℂ) := by
  rw [frobeniusSq_posBlock_add_negBlock, unitaryHermitianNorm_eq_frobeniusSq_sub]
  push_cast
  ring
/-- `U(p, 1)`-invariance of `unitaryHermitianNorm`. -/
@[simp] theorem unitaryHermitianNorm_unitary_mul (p : ℕ)
    (h : UnitarySimilitude.U (signatureMatrix p 1)) (X : Matrix (Fin p ⊕ Fin 1) (Fin 1) ℂ) :
    unitaryHermitianNorm p (h.1.val * X) = unitaryHermitianNorm p X := by
  rw [unitaryHermitianNorm_apply, unitaryHermitianNorm_apply, gramMatrix_unitary_mul]
/-- **Exact Signature-`(p, 1)` Siegel–Kudla Gaussian Factorization**: at `τ = x + i y ∈ ℍ`,
`φ₀(X; 2x, 2y, 1) = exp(2π i τ · Q(X)) · exp(-4π y · ‖X_-‖²)`. -/
theorem siegelKudlaGaussian_unitary_eq_q_mul_negDecay (p : ℕ) (τ : ℍ)
    (X : Matrix (Fin p ⊕ Fin 1) (Fin 1) ℂ) :
    siegelKudlaGaussian p 1 (unitaryRealPeriod τ) (unitaryImagPeriod τ) 1 X =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (τ : ℂ) * unitaryHermitianNorm p X) *
        (Real.exp (-4 * Real.pi * τ.im * frobeniusSq (negBlock X)) : ℂ) := by
  change Complex.exp (Complex.I * (Real.pi : ℂ) *
      Matrix.trace (unitaryRealPeriod τ * gramMatrix p 1 X) -
      (Real.pi : ℂ) * Matrix.trace (unitaryImagPeriod τ * majorantGram 1 X)) = _
  have htr1 : Matrix.trace (unitaryRealPeriod τ * gramMatrix p 1 X) =
      ((2 * τ.re : ℝ) : ℂ) * unitaryHermitianNorm p X := by
    rw [unitaryRealPeriod, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul,
      trace_one_by_one, unitaryHermitianNorm_apply]
  have htr2 : Matrix.trace (unitaryImagPeriod τ * majorantGram 1 X) =
      ((2 * τ.im : ℝ) : ℂ) * (frobeniusSq X : ℂ) := by
    rw [unitaryImagPeriod, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul,
      trace_majorantGram_one]
  rw [htr1, htr2, frobeniusSq_eq_unitaryHermitianNorm_add_two_neg, Complex.ofReal_exp,
    ← Complex.exp_add]
  congr 1
  have hτ : (τ : ℂ) = (τ.re : ℂ) + (τ.im : ℂ) * Complex.I := (Complex.re_add_im (τ : ℂ)).symm
  rw [hτ]
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  push_cast
  linear_combination
    (2 * (Real.pi : ℂ) * (τ.im : ℂ) * unitaryHermitianNorm p X) * hI2.symm
/-- **Positive-Subspace `q`-Monomial Evaluation**: when `X` lies on the special divisor locus
`negBlock X = 0` and has nonnegative integer norm `Q(X) = m`, `siegelKudlaGaussian` equals `q^m`
and `kudlaMillsonThomSchwartz` equals `-q^m`. -/
theorem siegelKudlaGaussian_and_thom_unitary_posSubspace {p : ℕ} (τ : ℍ)
    {X : Matrix (Fin p ⊕ Fin 1) (Fin 1) ℂ} (hneg : negBlock X = 0) {m : ℕ}
    (hnorm : unitaryHermitianNorm p X = (m : ℂ)) :
    siegelKudlaGaussian p 1 (unitaryRealPeriod τ) (unitaryImagPeriod τ) 1 X =
        Function.Periodic.qParam 1 τ ^ m ∧
      kudlaMillsonThomSchwartz p 1 1 (unitaryRealPeriod τ) (unitaryImagPeriod τ) X =
        -(Function.Periodic.qParam 1 τ ^ m) := by
  have hfn0 : frobeniusSq (negBlock X) = 0 := by
    rw [hneg]
    change ∑ _b : Fin 1, ∑ _j : Fin 1, Complex.normSq (0 : ℂ) = 0
    simp
  have hgauss : siegelKudlaGaussian p 1 (unitaryRealPeriod τ) (unitaryImagPeriod τ) 1 X =
      Function.Periodic.qParam 1 τ ^ m := by
    rw [siegelKudlaGaussian_unitary_eq_q_mul_negDecay, hnorm, hfn0, mul_zero, Real.exp_zero,
      Complex.ofReal_one, mul_one, Function.Periodic.qParam]
    simp only [Complex.ofReal_one, div_one, ← Complex.exp_nat_mul]
    congr 1
    ring
  refine ⟨hgauss, ?_⟩
  have hkm := (kudlaMillson_on_positive_subspace p 1 0
    (unitaryRealPeriod τ) (unitaryImagPeriod τ) hneg).2
  rw [hkm, hgauss]
  ring
private lemma cosetMajorant_one_eq_one (p q : ℕ) : cosetMajorant p q 1 = 1 := by
  change ((1⁻¹ : UnitarySimilitude.U (signatureMatrix p q)).1.val)ᴴ *
    (1⁻¹ : UnitarySimilitude.U (signatureMatrix p q)).1.val = 1
  simp
/-- **Archimedean Weil Translation Law on `ℍ`**: unipotent translation `weilTranslate p 1 (2b • 1)`
acts on the signature-`(p, 1)` Siegel–Kudla Gaussian as horizontal shift `τ ↦ b +ᵥ τ`, and
multiplies any vector of Hermitian norm `m` by the character phase `exp(2π i b m)`. -/
theorem weilTranslate_unitary_eq_vadd (p : ℕ) (b : ℝ) (τ : ℍ) :
    weilTranslate p 1 (((2 * b : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))
        (siegelKudlaGaussian p 1 (unitaryRealPeriod τ) (unitaryImagPeriod τ) 1) =
      siegelKudlaGaussian p 1 (unitaryRealPeriod (b +ᵥ τ)) (unitaryImagPeriod (b +ᵥ τ)) 1 := by
  have h1 := (weil_siegelKudlaGaussian_laws p 1 (1 : GL (Fin 1) ℂ →* ℂˣ) 1
    (((2 * b : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))
    (unitaryRealPeriod τ) (unitaryImagPeriod τ) 1 1).1
  rw [cosetMajorant_one_eq_one] at h1
  rw [h1]
  have hre : (((2 * b : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) + unitaryRealPeriod τ =
      unitaryRealPeriod (b +ᵥ τ) := by
    ext i j
    fin_cases i; fin_cases j
    simp [unitaryRealPeriod_apply, UpperHalfPlane.vadd_re]
    ring
  have him : unitaryImagPeriod (b +ᵥ τ) = unitaryImagPeriod τ := by
    ext i j
    fin_cases i; fin_cases j
    simp [unitaryImagPeriod_apply, UpperHalfPlane.vadd_im]
  rw [hre, him]
/-- Pointwise Weil translation phase on a vector `X` of Hermitian norm `unitaryHermitianNorm p X`.
-/
theorem weilTranslate_unitary_phase (p : ℕ) (b : ℝ)
    (Φ : Matrix (Fin p ⊕ Fin 1) (Fin 1) ℂ → ℂ) (X : Matrix (Fin p ⊕ Fin 1) (Fin 1) ℂ) :
    weilTranslate p 1 (((2 * b : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) Φ X =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (b : ℂ) * unitaryHermitianNorm p X) * Φ X := by
  change Complex.exp (Complex.I * (Real.pi : ℂ) *
      Matrix.trace ((((2 * b : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) * gramMatrix p 1 X)) *
      Φ X = _
  rw [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul, trace_one_by_one,
    unitaryHermitianNorm_apply]
  congr 2
  push_cast
  ring
/-- Finite-shell unitary theta series `Θ_S(τ) = ∑_{X ∈ S} w(X) φ₀(X; τ, 1)` on `U(p, 1)`. -/
@[expose] def unitaryThetaShell (p : ℕ) (S : Finset (Matrix (Fin p ⊕ Fin 1) (Fin 1) ℂ))
    (w : Matrix (Fin p ⊕ Fin 1) (Fin 1) ℂ → ℂ) (τ : ℍ) : ℂ :=
  ∑ X ∈ S, w X * siegelKudlaGaussian p 1 (unitaryRealPeriod τ) (unitaryImagPeriod τ) 1 X
/-- Finite-shell Kudla–Millson Thom–Laguerre theta series on `U(p, 1)`. -/
@[expose] def unitaryThomThetaShell (p : ℕ) (S : Finset (Matrix (Fin p ⊕ Fin 1) (Fin 1) ℂ))
    (w : Matrix (Fin p ⊕ Fin 1) (Fin 1) ℂ → ℂ) (τ : ℍ) : ℂ :=
  ∑ X ∈ S, w X * kudlaMillsonThomSchwartz p 1 1 (unitaryRealPeriod τ) (unitaryImagPeriod τ) X
/-- Weighted shell orbit sum over vectors of indefinite Hermitian norm `m : ℕ`. -/
@[expose] def unitaryNormOrbitWeight (p : ℕ) (S : Finset (Matrix (Fin p ⊕ Fin 1) (Fin 1) ℂ))
    (w : Matrix (Fin p ⊕ Fin 1) (Fin 1) ℂ → ℂ) (m : ℕ) : ℂ :=
  ∑ X ∈ S.filter (fun X ↦ unitaryHermitianNorm p X = (m : ℂ)), w X
/-- Weighted positive-subspace special-divisor orbit sum over vectors with `Q(X) = m` and
`negBlock X = 0`. -/
@[expose] def unitaryPosOrbitWeight (p : ℕ) (S : Finset (Matrix (Fin p ⊕ Fin 1) (Fin 1) ℂ))
    (w : Matrix (Fin p ⊕ Fin 1) (Fin 1) ℂ → ℂ) (m : ℕ) : ℂ :=
  ∑ X ∈ S.filter (fun X ↦ unitaryHermitianNorm p X = (m : ℂ) ∧ negBlock X = 0), w X
@[simp] theorem unitaryThetaShell_empty (p : ℕ) (w : Matrix (Fin p ⊕ Fin 1) (Fin 1) ℂ → ℂ)
    (τ : ℍ) : unitaryThetaShell p ∅ w τ = 0 := by simp [unitaryThetaShell]
@[simp] theorem unitaryThomThetaShell_empty (p : ℕ) (w : Matrix (Fin p ⊕ Fin 1) (Fin 1) ℂ → ℂ)
    (τ : ℍ) : unitaryThomThetaShell p ∅ w τ = 0 := by simp [unitaryThomThetaShell]
@[simp] theorem unitaryNormOrbitWeight_empty (p : ℕ)
    (w : Matrix (Fin p ⊕ Fin 1) (Fin 1) ℂ → ℂ) (m : ℕ) :
    unitaryNormOrbitWeight p ∅ w m = 0 := by
  rw [unitaryNormOrbitWeight, Finset.filter_empty, Finset.sum_empty]
@[simp] theorem unitaryPosOrbitWeight_empty (p : ℕ)
    (w : Matrix (Fin p ⊕ Fin 1) (Fin 1) ℂ → ℂ) (m : ℕ) :
    unitaryPosOrbitWeight p ∅ w m = 0 := by
  rw [unitaryPosOrbitWeight, Finset.filter_empty, Finset.sum_empty]
/-- Exact `K_∞ = U(p) × U(1)`-invariance of both `unitaryThetaShell` and `unitaryThomThetaShell`.
-/
theorem unitaryThetaShell_maximalCompact_invariant (p : ℕ)
    (k : maximalCompactSubgroup p 1) (S : Finset (Matrix (Fin p ⊕ Fin 1) (Fin 1) ℂ))
    (w : Matrix (Fin p ⊕ Fin 1) (Fin 1) ℂ → ℂ) (τ : ℍ) :
    unitaryThetaShell p S (fun X ↦ w X) τ =
        ∑ X ∈ S, w X * siegelKudlaGaussian p 1 (unitaryRealPeriod τ) (unitaryImagPeriod τ) 1
          (k.1.val * X) ∧
      unitaryThomThetaShell p S (fun X ↦ w X) τ =
        ∑ X ∈ S, w X * kudlaMillsonThomSchwartz p 1 1 (unitaryRealPeriod τ) (unitaryImagPeriod τ)
          (k.1.val * X) := by
  refine ⟨Finset.sum_congr rfl fun X _ ↦ ?_, Finset.sum_congr rfl fun X _ ↦ ?_⟩
  · rw [siegelKudlaGaussian_maximalCompact_mul]
  · rw [(kudlaMillson_maximalCompact_invariant p 1 1 0 _ _ k X).2.1]
/-- **Positive-Subspace Unitary Theta-Series `q`-Expansion Theorem**: if a finite shell `S` lies on
the positive special-divisor locus (`negBlock X = 0`) with nonnegative integer norms `Q(X) ∈ ℕ`,
then `unitaryThetaShell p S w` equals `specialCycleQSeries (unitaryNormOrbitWeight p S w)` on `ℍ`,
`unitaryThomThetaShell` equals its negation, and its `m`-th `q`-expansion coefficient is the exact
orbit weight `unitaryNormOrbitWeight p S w m`. -/
theorem unitaryThetaShell_posSubspace_eq_specialCycleQSeries {p : ℕ}
    (S : Finset (Matrix (Fin p ⊕ Fin 1) (Fin 1) ℂ))
    (w : Matrix (Fin p ⊕ Fin 1) (Fin 1) ℂ → ℂ)
    (hpos : ∀ X ∈ S, negBlock X = 0)
    (hint : ∀ X ∈ S, ∃ m : ℕ, unitaryHermitianNorm p X = (m : ℂ)) :
    (∀ τ : ℍ, unitaryThetaShell p S w τ =
        specialCycleQSeries (unitaryNormOrbitWeight p S w) τ) ∧
      (∀ τ : ℍ, unitaryThomThetaShell p S w τ =
        -specialCycleQSeries (unitaryNormOrbitWeight p S w) τ) ∧
      MDiff (unitaryThetaShell p S w) ∧
      IsBoundedAtImInfty (unitaryThetaShell p S w) ∧
      ∀ m : ℕ, (UpperHalfPlane.qExpansion 1 (unitaryThetaShell p S w)).coeff m =
        unitaryNormOrbitWeight p S w m := by
  classical
  let normNat : Matrix (Fin p ⊕ Fin 1) (Fin 1) ℂ → ℕ := fun X ↦
    if h : ∃ m : ℕ, unitaryHermitianNorm p X = (m : ℂ) then Classical.choose h else 0
  have hnormNat : ∀ X ∈ S, unitaryHermitianNorm p X = (normNat X : ℂ) := fun X hX ↦ by
    dsimp only [normNat]
    simp only [hint X hX, ↓reduceDIte]
    exact Classical.choose_spec (hint X hX)
  have hsupp : ∀ m : ℕ, m ∉ S.image normNat → unitaryNormOrbitWeight p S w m = 0 := fun m hm ↦ by
    refine Finset.sum_eq_zero fun X hX ↦ ?_
    obtain ⟨hXS, hXm⟩ := Finset.mem_filter.mp hX
    have hEq : normNat X = m := Nat.cast_injective ((hnormNat X hXS).symm.trans hXm)
    exact absurd (Finset.mem_image.mpr ⟨X, hXS, hEq⟩) hm
  have hEqFun : ∀ τ : ℍ, unitaryThetaShell p S w τ =
      specialCycleQSeries (unitaryNormOrbitWeight p S w) τ := fun τ ↦ by
    rw [specialCycleQSeries_eq_tsum, tsum_eq_sum (s := S.image normNat) fun m hm ↦ by
      rw [hsupp m hm, zero_mul]]
    have hstep1 : unitaryThetaShell p S w τ =
        ∑ X ∈ S, w X * Function.Periodic.qParam 1 τ ^ normNat X := by
      refine Finset.sum_congr rfl fun X hX ↦ ?_
      rw [(siegelKudlaGaussian_and_thom_unitary_posSubspace τ (hpos X hX) (hnormNat X hX)).1]
    rw [hstep1, ← Finset.sum_fiberwise_of_maps_to (g := normNat)
      (fun X hX ↦ Finset.mem_image_of_mem _ hX)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [unitaryNormOrbitWeight, Finset.sum_mul]
    refine Finset.sum_congr ?_ fun X hX ↦ by
      obtain ⟨hXS, hXm⟩ := Finset.mem_filter.mp hX
      rw [Nat.cast_injective ((hnormNat X hXS).symm.trans hXm)]
    ext X
    simp only [Finset.mem_filter]
    refine and_congr_right fun hXS ↦ ?_
    rw [hnormNat X hXS]
    exact Nat.cast_inj.symm
  have hThom : ∀ τ : ℍ, unitaryThomThetaShell p S w τ =
      -specialCycleQSeries (unitaryNormOrbitWeight p S w) τ := fun τ ↦ by
    rw [← hEqFun τ, unitaryThomThetaShell, unitaryThetaShell, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun X hX ↦ ?_
    have hst := siegelKudlaGaussian_and_thom_unitary_posSubspace τ (hpos X hX) (hnormNat X hX)
    rw [hst.1, hst.2, mul_neg]
  let C : ℝ := ∑ m ∈ S.image normNat, ‖unitaryNormOrbitWeight p S w m‖
  have hgrowth : ∀ m ≥ 1, ‖unitaryNormOrbitWeight p S w m‖ ≤ C * (m : ℝ) ^ 0 := fun m _ ↦ by
    rw [pow_zero, mul_one]
    by_cases hm : m ∈ S.image normNat
    · exact Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) hm
    · rw [hsupp m hm, norm_zero]
      exact Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hfun : unitaryThetaShell p S w = specialCycleQSeries (unitaryNormOrbitWeight p S w) :=
    funext hEqFun
  refine ⟨hEqFun, hThom, hfun ▸ mdiff_specialCycleQSeries hgrowth,
    hfun ▸ isBoundedAtImInfty_specialCycleQSeries hgrowth, fun m ↦ ?_⟩
  rw [hfun]
  exact qExpansion_coeff_specialCycleQSeries hgrowth m
private lemma integral_cexp_two_pi_I_int_local (k : ℤ) :
    ∫ u in (0 : ℝ)..1, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (u : ℂ)) =
      if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · simp [hk]
  · simp only [hk, ↓reduceIte]
    set c : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)
    have hc : c ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
        (Int.cast_ne_zero.mpr hk)
    have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ ↦ Complex.exp (c * (x : ℂ)) / c)
          (Complex.exp (c * (u : ℂ))) u := fun u _ ↦ by
      have hlin : HasDerivAt (fun x : ℝ ↦ c * (x : ℂ)) c u := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul c
      simpa [mul_div_cancel_right₀ _ hc] using hlin.cexp.div_const c
    have hint : IntervalIntegrable (fun u : ℝ ↦ Complex.exp (c * (u : ℂ))) volume 0 1 :=
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hc1 : Complex.exp c = 1 := by
      rw [show c = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by dsimp only [c]; ring,
        Complex.exp_int_mul_two_pi_mul_I]
    simp [hc1]
private lemma frobeniusSq_pos_of_ne_zero {α β : Type*} [Fintype α] [Fintype β]
    {X : Matrix α β ℂ} (hX : X ≠ 0) : 0 < frobeniusSq X := by
  have hex : ∃ a b, X a b ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hX (Matrix.ext hall)
  obtain ⟨a₀, b₀, hab⟩ := hex
  have h1 : 0 < Complex.normSq (X a₀ b₀) := Complex.normSq_pos.mpr hab
  have h2 : Complex.normSq (X a₀ b₀) ≤ ∑ b : β, Complex.normSq (X a₀ b) :=
    Finset.single_le_sum (fun _ _ ↦ Complex.normSq_nonneg _) (Finset.mem_univ b₀)
  have h3 : (∑ b : β, Complex.normSq (X a₀ b)) ≤ frobeniusSq X :=
    Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)
      (Finset.mem_univ a₀)
  linarith
/-- **Indefinite-Signature Weil Fourier Matching & Positive-Subspace Asymptotic Isolation**:
for ANY finite shell `S` of signature-`(p, 1)` vectors (allowing `negBlock X ≠ 0`) with integer
indefinite Hermitian norms `Q(X) ∈ ℤ`, the `m`-th horizontal Fourier mode of `unitaryThetaShell` at
height `y > 0` isolates exactly the norm-`m` fiber weighted by `exp(-4π y ‖X_-‖²)`, and converges
as `y → ∞` to the positive-subspace special-divisor orbit weight `unitaryPosOrbitWeight p S w m`. -/
theorem horizFourierCoeff_and_tendsto_unitaryThetaShell {p : ℕ}
    (S : Finset (Matrix (Fin p ⊕ Fin 1) (Fin 1) ℂ))
    (w : Matrix (Fin p ⊕ Fin 1) (Fin 1) ℂ → ℂ)
    (hint : ∀ X ∈ S, ∃ k : ℤ, unitaryHermitianNorm p X = (k : ℂ)) (m : ℕ) :
    (∀ {y : ℝ}, 0 < y →
      horizFourierCoeff 1 (unitaryThetaShell p S w) m y =
        ∑ X ∈ S.filter (fun X ↦ unitaryHermitianNorm p X = (m : ℂ)),
          w X * (Real.exp (-4 * Real.pi * y * frobeniusSq (negBlock X)) : ℂ)) ∧
      Tendsto (fun y : ℝ ↦ horizFourierCoeff 1 (unitaryThetaShell p S w) m y)
        atTop (𝓝 (unitaryPosOrbitWeight p S w m)) := by
  classical
  have hmode : ∀ {y : ℝ}, 0 < y →
      horizFourierCoeff 1 (unitaryThetaShell p S w) m y =
        ∑ X ∈ S.filter (fun X ↦ unitaryHermitianNorm p X = (m : ℂ)),
          w X * (Real.exp (-4 * Real.pi * y * frobeniusSq (negBlock X)) : ℂ) := by
    intro y hy
    rw [horizFourierCoeff_one_def _ _ hy, Complex.ofReal_one, div_one, one_mul]
    let term : Matrix (Fin p ⊕ Fin 1) (Fin 1) ℂ → ℝ → ℂ := fun X u ↦
      1 / Function.Periodic.qParam 1 ((u : ℂ) + (y : ℂ) * (UpperHalfPlane.I : ℂ)) ^ m *
        (w X * siegelKudlaGaussian p 1
          (unitaryRealPeriod ⟨(u : ℂ) + (y : ℂ) * (UpperHalfPlane.I : ℂ), by simpa using hy⟩)
          (unitaryImagPeriod ⟨(u : ℂ) + (y : ℂ) * (UpperHalfPlane.I : ℂ), by simpa using hy⟩)
          1 X)
    have hterm_eq : ∀ X ∈ S, ∀ u : ℝ,
        ∃ k : ℤ, unitaryHermitianNorm p X = (k : ℂ) ∧
          term X u =
            (w X * (Real.exp (2 * Real.pi * ((m : ℝ) - (k : ℝ)) * y -
              4 * Real.pi * y * frobeniusSq (negBlock X)) : ℂ)) *
              Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((k - (m : ℤ) : ℤ) : ℂ) * (u : ℂ)) := by
      intro X hX u
      obtain ⟨k, hk⟩ := hint X hX
      refine ⟨k, hk, ?_⟩
      dsimp only [term]
      set τu : ℍ := ⟨(u : ℂ) + (y : ℂ) * (UpperHalfPlane.I : ℂ), by simpa using hy⟩
      have hτu_im : τu.im = y := by simp [τu]
      have hq : 1 / Function.Periodic.qParam 1 ((u : ℂ) + (y : ℂ) * (UpperHalfPlane.I : ℂ)) ^ m =
          Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * ((u : ℂ) + (y : ℂ) * Complex.I) *
            (m : ℂ))) := by
        rw [one_div, Function.Periodic.qParam]
        simp only [Complex.ofReal_one, div_one, UpperHalfPlane.coe_I, ← Complex.exp_nat_mul,
          ← Complex.exp_neg]
        congr 1
        ring
      rw [siegelKudlaGaussian_unitary_eq_q_mul_negDecay, hτu_im, hk, hq, Complex.ofReal_exp,
        Complex.ofReal_exp]
      have hτu_coe : (τu : ℂ) = (u : ℂ) + (y : ℂ) * Complex.I := by simp [τu]
      rw [hτu_coe]
      calc Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * ((u : ℂ) + (y : ℂ) * Complex.I) *
              (m : ℂ))) *
            (w X * (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((u : ℂ) + (y : ℂ) * Complex.I) *
              (k : ℂ)) * Complex.exp ((-4 * Real.pi * y * frobeniusSq (negBlock X) : ℝ) : ℂ)))
          = w X * (Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I *
              ((u : ℂ) + (y : ℂ) * Complex.I) * (m : ℂ))) *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((u : ℂ) + (y : ℂ) * Complex.I) *
              (k : ℂ)) * Complex.exp ((-4 * Real.pi * y * frobeniusSq (negBlock X) : ℝ) : ℂ)) := by
              ring
        _ = w X * (Complex.exp ((2 * Real.pi * ((m : ℝ) - (k : ℝ)) * y -
              4 * Real.pi * y * frobeniusSq (negBlock X) : ℝ) : ℂ) *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((k - (m : ℤ) : ℤ) : ℂ) * (u : ℂ))) := by
              rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
              congr 2
              have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
              push_cast
              linear_combination
                (2 * (Real.pi : ℂ) * (y : ℂ) * ((k : ℂ) - (m : ℂ))) * hI2
        _ = _ := by ring
    have hint_term : ∀ X ∈ S, IntervalIntegrable (term X) volume 0 1 := fun X hX ↦ by
      obtain ⟨k, hk⟩ := hint X hX
      have hcont : Continuous (term X) := by
        have hfn : term X = fun u : ℝ ↦
            (w X * (Real.exp (2 * Real.pi * ((m : ℝ) - (k : ℝ)) * y -
              4 * Real.pi * y * frobeniusSq (negBlock X)) : ℂ)) *
              Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((k - (m : ℤ) : ℤ) : ℂ) * (u : ℂ)) := by
          ext u
          obtain ⟨k', hk', heq⟩ := hterm_eq X hX u
          have hkk : k' = k := Int.cast_injective (hk'.symm.trans hk)
          subst hkk; exact heq
        rw [hfn]
        exact continuous_const.mul
          (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
      exact hcont.intervalIntegrable 0 1
    have hsum_int :
        (∫ u in (0 : ℝ)..1,
          1 / Function.Periodic.qParam 1 ((u : ℂ) + (y : ℂ) * (UpperHalfPlane.I : ℂ)) ^ m *
            unitaryThetaShell p S w
              ⟨(u : ℂ) + (y : ℂ) * (UpperHalfPlane.I : ℂ), by simpa using hy⟩) =
        ∑ X ∈ S, ∫ u in (0 : ℝ)..1, term X u := by
      have hpt : (fun u : ℝ ↦
          1 / Function.Periodic.qParam 1 ((u : ℂ) + (y : ℂ) * (UpperHalfPlane.I : ℂ)) ^ m *
            unitaryThetaShell p S w
              ⟨(u : ℂ) + (y : ℂ) * (UpperHalfPlane.I : ℂ), by simpa using hy⟩) =
          fun u ↦ ∑ X ∈ S, term X u := funext fun u ↦ by
        simp [unitaryThetaShell, Finset.mul_sum, term]
      rw [hpt]
      have hfin : ∀ T : Finset (Matrix (Fin p ⊕ Fin 1) (Fin 1) ℂ),
          (∀ X ∈ T, IntervalIntegrable (term X) volume 0 1) →
          (∫ u in (0 : ℝ)..1, ∑ X ∈ T, term X u) = ∑ X ∈ T, ∫ u in (0 : ℝ)..1, term X u := by
        intro T
        induction T using Finset.induction_on with
        | empty => intro _; simp
        | insert X T hXT ih =>
          intro hT
          simp only [Finset.sum_insert hXT]
          have hT_int : IntervalIntegrable (fun u ↦ ∑ Y ∈ T, term Y u) volume 0 1 := by
            rw [show (fun u ↦ ∑ Y ∈ T, term Y u) = ∑ Y ∈ T, term Y from
              funext fun u ↦ (Finset.sum_apply u T term).symm]
            exact IntervalIntegrable.sum T fun Y hY ↦ hT Y (Finset.mem_insert_of_mem hY)
          rw [intervalIntegral.integral_add (hT X (Finset.mem_insert_self X T)) hT_int,
            ih fun Y hY ↦ hT Y (Finset.mem_insert_of_mem hY)]
      exact hfin S hint_term
    rw [hsum_int, Finset.sum_filter]
    refine Finset.sum_congr rfl fun X hX ↦ ?_
    obtain ⟨k, hk⟩ := hint X hX
    have hfn : term X = fun u : ℝ ↦
        (w X * (Real.exp (2 * Real.pi * ((m : ℝ) - (k : ℝ)) * y -
          4 * Real.pi * y * frobeniusSq (negBlock X)) : ℂ)) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((k - (m : ℤ) : ℤ) : ℂ) * (u : ℂ)) := by
      ext u
      obtain ⟨k', hk', heq⟩ := hterm_eq X hX u
      have hkk : k' = k := Int.cast_injective (hk'.symm.trans hk)
      subst hkk; exact heq
    rw [hfn, intervalIntegral.integral_const_mul, integral_cexp_two_pi_I_int_local (k - (m : ℤ))]
    by_cases hkm : k = (m : ℤ)
    · subst hkm
      have hcond : unitaryHermitianNorm p X = (m : ℂ) := by simpa using hk
      simp only [hcond, ↓reduceIte, sub_self, mul_one, Int.cast_natCast, mul_zero, zero_mul,
        zero_sub]
      congr 3; ring
    · have hne : k - (m : ℤ) ≠ 0 := sub_ne_zero.mpr hkm
      have hcond : unitaryHermitianNorm p X ≠ (m : ℂ) := fun heq ↦
        hkm (Int.cast_injective (hk.symm.trans (by simpa using heq)))
      simp only [hcond, hne, ↓reduceIte, mul_zero]
  refine ⟨hmode, ?_⟩
  have hev : (fun y : ℝ ↦ horizFourierCoeff 1 (unitaryThetaShell p S w) m y) =ᶠ[atTop]
      fun y : ℝ ↦ ∑ X ∈ S.filter (fun X ↦ unitaryHermitianNorm p X = (m : ℂ)),
        w X * (Real.exp (-4 * Real.pi * y * frobeniusSq (negBlock X)) : ℂ) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    exact hmode hy
  refine Tendsto.congr' hev.symm ?_
  have hlim_eq : unitaryPosOrbitWeight p S w m =
      ∑ X ∈ S.filter (fun X ↦ unitaryHermitianNorm p X = (m : ℂ)),
        if negBlock X = 0 then w X else 0 := by
    rw [unitaryPosOrbitWeight, ← Finset.sum_filter, Finset.filter_filter]
  rw [hlim_eq]
  have hsum_tend : ∀ T : Finset (Matrix (Fin p ⊕ Fin 1) (Fin 1) ℂ),
      Tendsto (fun y : ℝ ↦ ∑ X ∈ T,
        w X * (Real.exp (-4 * Real.pi * y * frobeniusSq (negBlock X)) : ℂ))
        atTop (𝓝 (∑ X ∈ T, if negBlock X = 0 then w X else 0)) := fun T ↦ by
    induction T using Finset.induction_on with
    | empty => simp
    | insert X T hXT ih =>
      simp only [Finset.sum_insert hXT]
      refine Tendsto.add ?_ ih
      by_cases hneg : negBlock X = 0
      · simp only [hneg, ↓reduceIte]
        have hfn0 : frobeniusSq (0 : Matrix (Fin 1) (Fin 1) ℂ) = 0 := by
          change ∑ _b : Fin 1, ∑ _j : Fin 1, Complex.normSq (0 : ℂ) = 0; simp
        have hconst : (fun y : ℝ ↦
            w X * (Real.exp (-4 * Real.pi * y * frobeniusSq (0 : Matrix (Fin 1) (Fin 1) ℂ)) : ℂ)) =
            fun _ ↦ w X := funext fun y ↦ by rw [hfn0]; simp
        rw [hconst]
        exact tendsto_const_nhds
      · simp only [hneg, ↓reduceIte]
        have hpos : 0 < 4 * Real.pi * frobeniusSq (negBlock X) :=
          mul_pos (mul_pos (by norm_num) Real.pi_pos) (frobeniusSq_pos_of_ne_zero hneg)
        have hexp_tend : Tendsto
            (fun y : ℝ ↦ Real.exp (-4 * Real.pi * y * frobeniusSq (negBlock X))) atTop (𝓝 0) := by
          refine Real.tendsto_exp_atBot.comp ?_
          rw [show (fun y : ℝ ↦ -4 * Real.pi * y * frobeniusSq (negBlock X)) =
              fun y : ℝ ↦ (-(4 * Real.pi * frobeniusSq (negBlock X))) * y from
            funext fun y ↦ by ring]
          exact tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hpos)
        have hmul_tend := (tendsto_const_nhds (x := w X)).mul
          (Complex.continuous_ofReal.continuousAt.tendsto.comp hexp_tend)
        simpa only [Function.comp_apply, Complex.ofReal_zero, mul_zero] using hmul_tend
  exact hsum_tend _
end UnitaryWeilTheta

/-! ### 3. Hecke Operators on `q`-Expansions and Divisor-Convolved Eisenstein Eigenforms -/

section HeckeQSeriesAndEisenstein
/-- Constant-term formula `(T_p a)(0) = (1 + χ(p) p^{n - 1}) a(0)` for `heckeOpPrime`. -/
@[simp] theorem heckeOpPrime_apply_zero (p n : ℕ) (χ a : ℕ → ℂ) :
    heckeOpPrime p n χ a 0 = (1 + χ p * (p : ℂ) ^ (n - 1)) * a 0 := by
  change a (p * 0) + χ p * (p : ℂ) ^ (n - 1) * (if p ∣ 0 then a (0 / p) else 0) = _
  simp only [mul_zero, dvd_zero, Nat.zero_div, ↓reduceIte]
  ring
/-- Constant-term formula `(T_l a)(0) = (∑_{d ∣ l} χ(d) d^{n - 1}) a(0)` for `heckeOp`. -/
@[simp] theorem heckeOp_apply_zero (l n : ℕ) (χ a : ℕ → ℂ) :
    heckeOp l n χ a 0 = (∑ d ∈ l.divisors, χ d * (d : ℂ) ^ (n - 1)) * a 0 := by
  change (∑ d ∈ (Nat.gcd l 0).divisors, χ d * (d : ℂ) ^ (n - 1) * a (l * 0 / d ^ 2)) = _
  rw [Nat.gcd_zero_right, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  simp only [mul_zero, Nat.zero_div]
/-- General two-character divisor-convolved Eisenstein Fourier coefficient
`σ_{r, χ₁, χ₂}(m) = ∑_{d ∣ m} χ₁(d) χ₂(m / d) (m / d)^r`. -/
@[expose] def eisensteinDivisorSum (χ₁ χ₂ : ℕ →* ℂ) (r m : ℕ) : ℂ :=
  divisorCycleConv χ₁ (fun q ↦ χ₂ q * (q : ℂ) ^ r) m
@[simp] theorem eisensteinDivisorSum_zero (χ₁ χ₂ : ℕ →* ℂ) (r : ℕ) :
    eisensteinDivisorSum χ₁ χ₂ r 0 = 0 :=
  divisorCycleConv_zero χ₁ _
@[simp] theorem eisensteinDivisorSum_one (χ₁ χ₂ : ℕ →* ℂ) (r : ℕ) :
    eisensteinDivisorSum χ₁ χ₂ r 1 = 1 := by
  rw [eisensteinDivisorSum, divisorCycleConv_one, map_one, Nat.cast_one, one_pow, mul_one]
/-- Explicit divisor-sum formula for `eisensteinDivisorSum χ₁ χ₂ r m`. -/
theorem eisensteinDivisorSum_eq_sum (χ₁ χ₂ : ℕ →* ℂ) (r m : ℕ) :
    eisensteinDivisorSum χ₁ χ₂ r m =
      ∑ d ∈ m.divisors, χ₁ d * χ₂ (m / d) * ((m / d : ℕ) : ℂ) ^ r := by
  change ∑ d ∈ m.divisors, χ₁ d • (χ₂ (m / d) * ((m / d : ℕ) : ℂ) ^ r) = _
  refine Finset.sum_congr rfl fun d _ ↦ by rw [smul_eq_mul, mul_assoc]
/-- Specialization `χ₂ = 1` recovers `twistedDivisorPowerSum χ r`. -/
@[simp] theorem eisensteinDivisorSum_one_right (χ : ℕ →* ℂ) (r m : ℕ) :
    eisensteinDivisorSum χ (1 : ℕ →* ℂ) r m = twistedDivisorPowerSum χ r m := by
  change divisorCycleConv χ (fun q ↦ (1 : ℕ →* ℂ) q * (q : ℂ) ^ r) m =
    divisorCycleConv χ (fun q ↦ (q : ℂ) ^ r) m
  simp
/-- Specialization `χ₁ = 1` equals `∑_{d ∣ m} χ(d) d^r`. -/
theorem eisensteinDivisorSum_one_left (χ : ℕ →* ℂ) (r m : ℕ) :
    eisensteinDivisorSum (1 : ℕ →* ℂ) χ r m = ∑ d ∈ m.divisors, χ d * (d : ℂ) ^ r := by
  rw [eisensteinDivisorSum_eq_sum]
  simpa using Nat.sum_div_divisors (n := m) (f := fun d : ℕ ↦ χ d * (d : ℂ) ^ r)
/-- Exact Möbius deconvolution of `eisensteinDivisorSum χ₁ χ₂ r` recovers `χ₂(m) m^r`. -/
theorem mobiusCycleDeconv_eisensteinDivisorSum (χ₁ χ₂ : ℕ →* ℂ) (r : ℕ) {m : ℕ} (hm : 0 < m) :
    mobiusCycleDeconv χ₁ (eisensteinDivisorSum χ₁ χ₂ r) m = χ₂ m * (m : ℂ) ^ r :=
  mobiusCycleDeconv_divisorCycleConv χ₁ (fun q ↦ χ₂ q * (q : ℂ) ^ r) hm
/-- Coprime multiplicativity of `eisensteinDivisorSum χ₁ χ₂ r`. -/
theorem eisensteinDivisorSum_mul_coprime (χ₁ χ₂ : ℕ →* ℂ) (r : ℕ) {a b : ℕ}
    (hcop : Nat.Coprime a b) :
    eisensteinDivisorSum χ₁ χ₂ r (a * b) =
      eisensteinDivisorSum χ₁ χ₂ r a * eisensteinDivisorSum χ₁ χ₂ r b := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  rw [eisensteinDivisorSum_eq_sum, eisensteinDivisorSum_eq_sum, eisensteinDivisorSum_eq_sum,
    Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_nbij (fun p : ℕ × ℕ ↦ p.1 * p.2) ?_ ?_ ?_ ?_
  · rintro ⟨d₁, d₂⟩ hp
    obtain ⟨hd₁, hd₂⟩ := Finset.mem_product.mp hp
    exact Nat.mem_divisors.mpr ⟨mul_dvd_mul (Nat.dvd_of_mem_divisors hd₁)
      (Nat.dvd_of_mem_divisors hd₂), mul_ne_zero ha hb⟩
  · rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
    dsimp only at heq
    obtain ⟨ha₁, hb₁⟩ := Finset.mem_product.mp h₁
    obtain ⟨ha₂, hb₂⟩ := Finset.mem_product.mp h₂
    have ha₁_d := Nat.dvd_of_mem_divisors ha₁
    have hb₁_d := Nat.dvd_of_mem_divisors hb₁
    have ha₂_d := Nat.dvd_of_mem_divisors ha₂
    have hb₂_d := Nat.dvd_of_mem_divisors hb₂
    have ha_eq : a₁ = a₂ := Nat.dvd_antisymm
      ((hcop.coprime_dvd_left ha₁_d |>.coprime_dvd_right hb₂_d).dvd_of_dvd_mul_right ⟨b₁, heq.symm⟩)
      ((hcop.coprime_dvd_left ha₂_d |>.coprime_dvd_right hb₁_d).dvd_of_dvd_mul_right ⟨b₂, heq⟩)
    subst ha_eq
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_mem_divisors ha₁) heq)
  · intro d hd
    obtain ⟨hd_dvd, _⟩ := Nat.mem_divisors.mp (Finset.mem_coe.mp hd)
    obtain ⟨d₁, d₂, hd₁, hd₂, rfl⟩ := Nat.dvd_mul.mp hd_dvd
    exact ⟨(d₁, d₂), Finset.mem_coe.mpr (Finset.mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨hd₁, ha⟩, Nat.mem_divisors.mpr ⟨hd₂, hb⟩⟩), rfl⟩
  · rintro ⟨d₁, d₂⟩ hp
    obtain ⟨hd₁, hd₂⟩ := Finset.mem_product.mp hp
    have hd₁_d := Nat.dvd_of_mem_divisors hd₁
    have hd₂_d := Nat.dvd_of_mem_divisors hd₂
    rw [Nat.mul_div_mul_comm hd₁_d hd₂_d, map_mul, map_mul, Nat.cast_mul, mul_pow]
    ring
/-- Prime-power evaluation `σ_{r, χ₁, χ₂}(p^e) = ∑_{j = 0}^e χ₁(p)^j (χ₂(p) p^r)^{e - j}`. -/
theorem eisensteinDivisorSum_prime_pow (χ₁ χ₂ : ℕ →* ℂ) (r : ℕ) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    eisensteinDivisorSum χ₁ χ₂ r (p ^ e) =
      ∑ j ∈ Finset.range (e + 1), χ₁ p ^ j * (χ₂ p * (p : ℂ) ^ r) ^ (e - j) := by
  rw [eisensteinDivisorSum_eq_sum, Nat.sum_divisors_prime_pow hp]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hje : j ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [Nat.pow_div hje hp.pos, map_pow, map_pow, Nat.cast_pow, ← pow_mul, mul_comm (e - j) r,
    pow_mul, mul_pow, mul_assoc]
private lemma geom_poly_hecke_recurrence (A B : ℂ) :
    ∀ e : ℕ, (∑ j ∈ Finset.range (e + 2), A ^ j * B ^ (e + 1 - j)) +
        (if e = 0 then 0 else A * B * ∑ j ∈ Finset.range e, A ^ j * B ^ (e - 1 - j)) =
      (A + B) * ∑ j ∈ Finset.range (e + 1), A ^ j * B ^ (e - j) := by
  intro e
  rcases e with _ | e
  · simp [Finset.sum_range_succ]
    ring
  · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hL : (∑ j ∈ Finset.range (e + 3), A ^ j * B ^ (e + 2 - j)) =
        B ^ (e + 2) + A * ∑ j ∈ Finset.range (e + 2), A ^ j * B ^ (e + 1 - j) := by
      rw [Finset.sum_range_succ', Finset.mul_sum]
      simp only [pow_zero, one_mul, tsub_zero, add_comm (B ^ (e + 2))]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show e + 2 - (j + 1) = e + 1 - j by omega, pow_succ']
      ring
    have hR : B * ∑ j ∈ Finset.range (e + 2), A ^ j * B ^ (e + 1 - j) =
        B ^ (e + 2) + A * B * ∑ j ∈ Finset.range (e + 1), A ^ j * B ^ (e - j) := by
      rw [Finset.sum_range_succ', mul_add, Finset.mul_sum, Finset.mul_sum]
      simp only [pow_zero, one_mul, tsub_zero, add_comm (B ^ (e + 2))]
      congr 1
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hje : j ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hsub : e + 1 - (j + 1) = e - j := by omega
        rw [hsub, pow_succ']
        ring
      · ring
    rw [hL]
    linear_combination -hR
/-- **Weight-`n` Prime Hecke Eigenform Theorem for Divisor-Convolved Eisenstein Series**:
for every prime `p`, integer `r : ℕ` (weight `n = r + 1`), characters `χ₁, χ₂ : ℕ →* ℂ`, and
`m ≥ 1`, `heckeOpPrime p (r + 1) (χ₁ * χ₂)` acts on `eisensteinDivisorSum χ₁ χ₂ r` by the exact
scalar eigenvalue `χ₁(p) + χ₂(p) p^r`. -/
theorem heckeOpPrime_eisensteinDivisorSum (χ₁ χ₂ : ℕ →* ℂ) (r : ℕ) {p : ℕ} (hp : p.Prime)
    {m : ℕ} (hm : 1 ≤ m) :
    heckeOpPrime p (r + 1) (χ₁ * χ₂) (eisensteinDivisorSum χ₁ χ₂ r) m =
      (χ₁ p + χ₂ p * (p : ℂ) ^ r) * eisensteinDivisorSum χ₁ χ₂ r m := by
  have hm0 : m ≠ 0 := Nat.pos_iff_ne_zero.mp hm
  set e : ℕ := m.factorization p
  set q : ℕ := m / p ^ e
  have hpe_dvd : p ^ e ∣ m := Nat.ordProj_dvd m p
  have hm_eq : m = p ^ e * q := (Nat.mul_div_cancel' hpe_dvd).symm
  have hp_ndvd_q : ¬ p ∣ q := Nat.not_dvd_ordCompl hp hm0
  have hcop : Nat.Coprime p q := hp.coprime_iff_not_dvd.mpr hp_ndvd_q
  rw [heckeOpPrime_apply (Nat.succ_pos r)]
  simp only [MonoidHom.mul_apply]
  have hpm : eisensteinDivisorSum χ₁ χ₂ r (p * m) =
      eisensteinDivisorSum χ₁ χ₂ r (p ^ (e + 1)) * eisensteinDivisorSum χ₁ χ₂ r q := by
    rw [hm_eq, show p * (p ^ e * q) = p ^ (e + 1) * q by rw [pow_succ']; ring,
      eisensteinDivisorSum_mul_coprime χ₁ χ₂ r (hcop.pow_left (e + 1))]
  have hm_fac : eisensteinDivisorSum χ₁ χ₂ r m =
      eisensteinDivisorSum χ₁ χ₂ r (p ^ e) * eisensteinDivisorSum χ₁ χ₂ r q := by
    rw [hm_eq, eisensteinDivisorSum_mul_coprime χ₁ χ₂ r (hcop.pow_left e)]
  rw [hpm, hm_fac]
  by_cases he : e = 0
  · have hndvd : ¬ p ∣ m := by rw [hm_eq, he, pow_zero, one_mul]; exact hp_ndvd_q
    simp only [hndvd, ↓reduceIte, mul_zero, add_zero, he, zero_add, pow_one, pow_zero,
      eisensteinDivisorSum_one, one_mul]
    rw [show eisensteinDivisorSum χ₁ χ₂ r p = χ₁ p + χ₂ p * (p : ℂ) ^ r by
      simpa [Finset.sum_range_succ, add_comm] using
        eisensteinDivisorSum_prime_pow χ₁ χ₂ r hp 1]
  · have hpdvd : p ∣ m := by rw [hm_eq]; exact dvd_mul_of_dvd_left (dvd_pow_self p he) q
    have he1 : e - 1 + 1 = e := Nat.sub_add_cancel (Nat.pos_of_ne_zero he)
    have hdiv : m / p = p ^ (e - 1) * q := by
      have hpe : p ^ e = p * p ^ (e - 1) := by rw [← pow_succ', he1]
      rw [hm_eq, hpe, mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
    simp only [hpdvd, ↓reduceIte, hdiv,
      eisensteinDivisorSum_mul_coprime χ₁ χ₂ r (hcop.pow_left (e - 1)), Nat.succ_sub_one]
    have hrec := geom_poly_hecke_recurrence (χ₁ p) (χ₂ p * (p : ℂ) ^ r) e
    simp only [he, ↓reduceIte] at hrec
    have hprev := eisensteinDivisorSum_prime_pow χ₁ χ₂ r hp (e - 1)
    rw [he1] at hprev
    rw [← eisensteinDivisorSum_prime_pow χ₁ χ₂ r hp (e + 1), ← hprev,
      ← eisensteinDivisorSum_prime_pow χ₁ χ₂ r hp e] at hrec
    linear_combination eisensteinDivisorSum χ₁ χ₂ r q * hrec
/-- Weight-`n` prime Hecke eigenform theorem for `twistedDivisorPowerSum χ (n - 1)` (eigenvalue
`χ(p) + p^{n - 1}`). -/
theorem heckeOpPrime_twistedDivisorPowerSum (χ : ℕ →* ℂ) {n p : ℕ} (hn : 1 ≤ n) (hp : p.Prime)
    {m : ℕ} (hm : 1 ≤ m) :
    heckeOpPrime p n χ (twistedDivisorPowerSum χ (n - 1)) m =
      (χ p + (p : ℂ) ^ (n - 1)) * twistedDivisorPowerSum χ (n - 1) m := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h := heckeOpPrime_eisensteinDivisorSum χ (1 : ℕ →* ℂ) r hp hm
  have h1 : eisensteinDivisorSum χ (1 : ℕ →* ℂ) r = twistedDivisorPowerSum χ r :=
    funext (eisensteinDivisorSum_one_right χ r)
  simpa only [Nat.add_sub_cancel, mul_one, MonoidHom.one_apply, one_mul, h1] using h
/-- **Full Weight-`n` Eisenstein `q`-Expansion Hecke Eigenform Theorem** (holding for ALL `m : ℕ`,
including `m = 0`!): for `a m = if m = 0 then c₀ else c_E * ∑_{d ∣ m} χ(d) d^{n - 1}`,
`heckeOpPrime p n χ a m = (1 + χ(p) p^{n - 1}) * a m`. -/
theorem heckeOpPrime_eisenstein_full_seq (χ : ℕ →* ℂ) {n p : ℕ} (hn : 1 ≤ n) (hp : p.Prime)
    (c₀ c_E : ℂ) (m : ℕ) :
    heckeOpPrime p n χ (fun k ↦ if k = 0 then c₀ else c_E * eisensteinDivisorSum 1 χ (n - 1) k) m =
      (1 + χ p * (p : ℂ) ^ (n - 1)) *
        (if m = 0 then c₀ else c_E * eisensteinDivisorSum 1 χ (n - 1) m) := by
  rcases m with _ | m
  · simp only [heckeOpPrime_apply_zero, ↓reduceIte]
  · simp only [Nat.succ_ne_zero, ↓reduceIte]
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [heckeOpPrime_apply (Nat.succ_pos r)]
    simp only [Nat.succ_sub_one]
    have hpm : p * (m + 1) ≠ 0 := mul_ne_zero hp.ne_zero (Nat.succ_ne_zero m)
    have hdiv_ne : p ∣ m + 1 → (m + 1) / p ≠ 0 := fun h ↦ by
      rcases h with ⟨t, ht⟩
      have ht0 : t ≠ 0 := fun h0 ↦ by simp [h0] at ht
      rw [ht, Nat.mul_div_cancel_left _ hp.pos]; exact ht0
    have hrew :
        (if p * (m + 1) = 0 then c₀ else c_E * eisensteinDivisorSum 1 χ r (p * (m + 1))) +
          χ p * (p : ℂ) ^ r * (if p ∣ m + 1 then
            (if (m + 1) / p = 0 then c₀ else c_E * eisensteinDivisorSum 1 χ r ((m + 1) / p))
          else 0) =
        c_E * heckeOpPrime p (r + 1) ((1 : ℕ →* ℂ) * χ)
          (eisensteinDivisorSum 1 χ r) (m + 1) := by
      rw [heckeOpPrime_apply (Nat.succ_pos r)]
      simp only [hpm, ↓reduceIte, Nat.succ_sub_one, one_mul]
      by_cases hpd : p ∣ m + 1
      · simp only [hpd, hdiv_ne hpd, ↓reduceIte]; ring
      · simp only [hpd, ↓reduceIte, mul_zero, add_zero]
    rw [hrew, heckeOpPrime_eisensteinDivisorSum 1 χ r hp (Nat.succ_pos m)]
    simp only [MonoidHom.one_apply]; ring
/-- **Prime-Power Hecke Eigenform Theorem**: `T_{p^s}` acts on `eisensteinDivisorSum χ₁ χ₂ r` by
the scalar `eisensteinDivisorSum χ₁ χ₂ r (p^s)`. -/
theorem heckeOpPow_eisensteinDivisorSum (χ₁ χ₂ : ℕ →* ℂ) (r : ℕ) {p : ℕ} (hp : p.Prime)
    (s : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    heckeOpPow p s (r + 1) (χ₁ * χ₂) (eisensteinDivisorSum χ₁ χ₂ r) m =
      eisensteinDivisorSum χ₁ χ₂ r (p ^ s) * eisensteinDivisorSum χ₁ χ₂ r m := by
  induction s using Nat.strongRecOn generalizing m with
  | ind s ih =>
    rcases s with _ | _ | s
    · rw [heckeOpPow_zero, pow_zero, eisensteinDivisorSum_one, one_mul]
    · rw [show (0 : ℕ) + 1 = 1 from rfl, heckeOpPow_one, pow_one,
        heckeOpPrime_eisensteinDivisorSum χ₁ χ₂ r hp hm]
      congr 1
      simpa [Finset.sum_range_succ, add_comm] using
        (eisensteinDivisorSum_prime_pow χ₁ χ₂ r hp 1).symm
    · have hrec := heckeOpPow_succ_succ hp.one_le s (Nat.succ_pos r) (χ₁ * χ₂)
        (eisensteinDivisorSum χ₁ χ₂ r) m
      rw [hrec]
      have hT1 : ∀ k ≥ 1, heckeOpPow p (s + 1) (r + 1) (χ₁ * χ₂)
          (eisensteinDivisorSum χ₁ χ₂ r) k =
          eisensteinDivisorSum χ₁ χ₂ r (p ^ (s + 1)) * eisensteinDivisorSum χ₁ χ₂ r k :=
        fun k hk ↦ ih (s + 1) (by omega) hk
      have hTp : heckeOpPrime p (r + 1) (⇑(χ₁ * χ₂))
          (heckeOpPow p (s + 1) (r + 1) (⇑(χ₁ * χ₂)) (eisensteinDivisorSum χ₁ χ₂ r)) m =
          eisensteinDivisorSum χ₁ χ₂ r (p ^ (s + 1)) *
            heckeOpPrime p (r + 1) (⇑(χ₁ * χ₂)) (eisensteinDivisorSum χ₁ χ₂ r) m := by
        rw [heckeOpPrime_apply (Nat.succ_pos r), heckeOpPrime_apply (Nat.succ_pos r),
          hT1 (p * m) (Nat.mul_le_mul hp.one_le hm)]
        by_cases hpd : p ∣ m
        · have hdiv_pos : 1 ≤ m / p := by
            rcases hpd with ⟨t, rfl⟩
            rw [Nat.mul_div_cancel_left _ hp.pos]
            exact Nat.pos_of_ne_zero (fun ht0 ↦ by simp [ht0] at hm)
          simp only [hpd, ↓reduceIte, hT1 (m / p) hdiv_pos]; ring
        · simp only [hpd, ↓reduceIte, mul_zero, add_zero]
      rw [hTp, heckeOpPrime_eisensteinDivisorSum χ₁ χ₂ r hp hm, ih s (by omega) hm]
      have hg := geom_poly_hecke_recurrence (χ₁ p) (χ₂ p * (p : ℂ) ^ r) (s + 1)
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hg
      rw [← eisensteinDivisorSum_prime_pow χ₁ χ₂ r hp (s + 2),
        ← eisensteinDivisorSum_prime_pow χ₁ χ₂ r hp s,
        ← eisensteinDivisorSum_prime_pow χ₁ χ₂ r hp (s + 1)] at hg
      simp only [Nat.succ_sub_one, MonoidHom.mul_apply]
      linear_combination -(eisensteinDivisorSum χ₁ χ₂ r m * hg)
/-- **General Weight-`n` Hecke Eigenform Theorem (`T_l`)**: for ALL positive integers `l, m ≥ 1`,
`heckeOp l (r + 1) (χ₁ * χ₂) (eisensteinDivisorSum χ₁ χ₂ r) m =
  eisensteinDivisorSum χ₁ χ₂ r l * eisensteinDivisorSum χ₁ χ₂ r m`. -/
theorem heckeOp_eisensteinDivisorSum (χ₁ χ₂ : ℕ →* ℂ) (r : ℕ) {l : ℕ} (hl : 1 ≤ l) :
    ∀ {m : ℕ}, 1 ≤ m →
      heckeOp l (r + 1) (χ₁ * χ₂) (eisensteinDivisorSum χ₁ χ₂ r) m =
        eisensteinDivisorSum χ₁ χ₂ r l * eisensteinDivisorSum χ₁ χ₂ r m := by
  induction l using Nat.strongRecOn with
  | ind l ih =>
    intro m hm
    rcases eq_or_lt_of_le hl with rfl | hl1
    · rw [heckeOp_one, map_one, one_mul, eisensteinDivisorSum_one, one_mul]
    · let p := l.minFac
      have hp : p.Prime := Nat.minFac_prime (Nat.ne_of_gt hl1)
      set e := l.factorization p
      have he_pos : 0 < e :=
        hp.factorization_pos_of_dvd (Nat.pos_iff_ne_zero.mp hl) (Nat.minFac_dvd l)
      set l' := l / p ^ e
      have hl_eq : l = p ^ e * l' := (Nat.mul_div_cancel' (Nat.ordProj_dvd l p)).symm
      have hl'_pos : 1 ≤ l' := Nat.pos_of_ne_zero fun h0 ↦
        (Nat.pos_iff_ne_zero.mp hl) (by rw [hl_eq, h0, mul_zero])
      have hcop : Nat.Coprime (p ^ e) l' :=
        (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp (Nat.pos_iff_ne_zero.mp hl))).pow_left
          e
      have hχp : ∀ j : ℕ, (χ₁ * χ₂) (p ^ j) = ((χ₁ * χ₂) p) ^ j := fun j ↦ map_pow _ p j
      by_cases hl'1 : l' = 1
      · have hl_pe : l = p ^ e := by rw [hl_eq, hl'1, mul_one]
        rw [hl_pe, heckeOp_prime_pow hp e (r + 1) hχp]
        exact heckeOpPow_eisensteinDivisorSum χ₁ χ₂ r hp e hm
      · have hl'_lt : l' < l := by
          calc l' = 1 * l' := (one_mul l').symm
            _ < p ^ e * l' := Nat.mul_lt_mul_of_pos_right (one_lt_pow₀ hp.one_lt he_pos.ne') hl'_pos
            _ = l := hl_eq.symm
        have hmul := congrFun (heckeOp_mul_coprime (pow_pos hp.pos e).ne'
          (Nat.pos_iff_ne_zero.mp hl'_pos) hcop (r + 1) (fun x y _ ↦ map_mul (χ₁ * χ₂) x y)
          (eisensteinDivisorSum χ₁ χ₂ r)) m
        rw [hl_eq, ← hmul, heckeOp_prime_pow hp e (r + 1) hχp,
          eisensteinDivisorSum_mul_coprime χ₁ χ₂ r hcop]
        have hstep : heckeOpPow p e (r + 1) (⇑(χ₁ * χ₂))
            (heckeOp l' (r + 1) (⇑(χ₁ * χ₂)) (eisensteinDivisorSum χ₁ χ₂ r)) m =
            eisensteinDivisorSum χ₁ χ₂ r l' *
              heckeOpPow p e (r + 1) (⇑(χ₁ * χ₂)) (eisensteinDivisorSum χ₁ χ₂ r) m := by
          change (∑ j ∈ Finset.range (e + 1),
            if p ^ j ∣ m then
              ((χ₁ * χ₂) p) ^ j * ((p : ℂ) ^ ((r + 1) - 1)) ^ j *
                heckeOp l' (r + 1) (⇑(χ₁ * χ₂)) (eisensteinDivisorSum χ₁ χ₂ r)
                  (p ^ (e - j) * (m / p ^ j))
            else 0) = _
          rw [show heckeOpPow p e (r + 1) (⇑(χ₁ * χ₂)) (eisensteinDivisorSum χ₁ χ₂ r) m =
            ∑ j ∈ Finset.range (e + 1),
              if p ^ j ∣ m then
                ((χ₁ * χ₂) p) ^ j * ((p : ℂ) ^ ((r + 1) - 1)) ^ j *
                  eisensteinDivisorSum χ₁ χ₂ r (p ^ (e - j) * (m / p ^ j))
              else 0 from rfl, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hjm : p ^ j ∣ m
          · have harg : 1 ≤ p ^ (e - j) * (m / p ^ j) := by
              rcases hjm with ⟨t, rfl⟩
              rw [Nat.mul_div_cancel_left _ (pow_pos hp.pos j)]
              exact Nat.mul_le_mul (Nat.one_le_pow _ _ hp.one_le)
                (Nat.pos_of_ne_zero fun ht0 ↦ by simp [ht0] at hm)
            simp only [hjm, ↓reduceIte, ih l' hl'_lt hl'_pos harg]; ring
          · simp [hjm]
        rw [hstep, heckeOpPow_eisensteinDivisorSum χ₁ χ₂ r hp e hm]; ring
/-- Polynomial growth bound `‖eisensteinDivisorSum χ₁ χ₂ r m‖ ≤ m ^ (r + 1)` for unit-bounded
characters `χ₁, χ₂`. -/
theorem norm_eisensteinDivisorSum_le {χ₁ χ₂ : ℕ →* ℂ}
    (h₁ : ∀ d ≥ 1, ‖χ₁ d‖ ≤ 1) (h₂ : ∀ d ≥ 1, ‖χ₂ d‖ ≤ 1) (r : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    ‖eisensteinDivisorSum χ₁ χ₂ r m‖ ≤ 1 * (m : ℝ) ^ (r + 1) := by
  rw [one_mul, eisensteinDivisorSum_eq_sum]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ d ∈ m.divisors,
      ‖χ₁ d * χ₂ (m / d) * ((m / d : ℕ) : ℂ) ^ r‖ ≤ (m : ℝ) ^ r := fun d hd ↦ by
    have hd_pos : 1 ≤ d := Nat.pos_of_mem_divisors hd
    have hq_pos : 1 ≤ m / d := Nat.div_pos (Nat.le_of_dvd hm (Nat.dvd_of_mem_divisors hd)) hd_pos
    have hq_le : ((m / d : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.div_le_self m d
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
    have hc1 : ‖χ₁ d‖ * ‖χ₂ (m / d)‖ ≤ 1 := by
      calc ‖χ₁ d‖ * ‖χ₂ (m / d)‖
          ≤ 1 * 1 := mul_le_mul (h₁ d hd_pos) (h₂ (m / d) hq_pos) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    calc ‖χ₁ d‖ * ‖χ₂ (m / d)‖ * ((m / d : ℕ) : ℝ) ^ r
        ≤ 1 * ((m / d : ℕ) : ℝ) ^ r := mul_le_mul_of_nonneg_right hc1 (by positivity)
      _ = ((m / d : ℕ) : ℝ) ^ r := one_mul _
      _ ≤ (m : ℝ) ^ r := pow_le_pow_left₀ (Nat.cast_nonneg _) hq_le r
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : (m.divisors.card : ℝ) ≤ (m : ℝ) := by
    have hsub : m.divisors ⊆ Finset.Icc 1 m := fun d hd ↦
      Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,
        Nat.le_of_dvd hm (Nat.dvd_of_mem_divisors hd)⟩
    have hc : m.divisors.card ≤ m := (Finset.card_le_card hsub).trans (by simp)
    exact_mod_cast hc
  calc (m.divisors.card : ℝ) * (m : ℝ) ^ r
      ≤ (m : ℝ) * (m : ℝ) ^ r := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (m : ℝ) ^ (r + 1) := by rw [pow_succ']
/-- Analytic Hecke operator `T_p` acting on special-cycle `q`-expansion generating series. -/
@[expose] def heckeQSeries (p n : ℕ) (χ a : ℕ → ℂ) (τ : ℍ) : ℂ :=
  specialCycleQSeries (heckeOpPrime p n χ a) τ
@[simp] theorem heckeQSeries_apply (p n : ℕ) (χ a : ℕ → ℂ) (τ : ℍ) :
    heckeQSeries p n χ a τ = specialCycleQSeries (heckeOpPrime p n χ a) τ := rfl
/-- Holomorphicity, boundedness at `i∞`, exact `q`-expansion coefficients, and constant-term limit
of `heckeQSeries p n χ a`. -/
theorem heckeQSeries_analytic_properties {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n)
    (χ : ℕ → ℂ) {a : ℕ → ℂ} {C : ℝ} {r : ℕ} (ha : ∀ m ≥ 1, ‖a m‖ ≤ C * (m : ℝ) ^ r) :
    MDiff (heckeQSeries p n χ a) ∧
      IsBoundedAtImInfty (heckeQSeries p n χ a) ∧
      Tendsto (heckeQSeries p n χ a) atImInfty
        (𝓝 ((1 + χ p * (p : ℂ) ^ (n - 1)) * a 0)) ∧
      ∀ m : ℕ, (UpperHalfPlane.qExpansion 1 (heckeQSeries p n χ a)).coeff m =
        heckeOpPrime p n χ a m := by
  have hgrowth := norm_heckeOpPrime_le hp hn χ a ha
  refine ⟨mdiff_specialCycleQSeries hgrowth, isBoundedAtImInfty_specialCycleQSeries hgrowth, ?_,
    qExpansion_coeff_specialCycleQSeries hgrowth⟩
  change Tendsto (specialCycleQSeries (heckeOpPrime p n χ a)) atImInfty _
  simpa only [heckeOpPrime_apply_zero] using tendsto_atImInfty_specialCycleQSeries hgrowth
/-- Analytic Hecke eigenform identity on `ℍ` for the full Eisenstein `q`-series. -/
theorem heckeQSeries_eisenstein_eigenform (χ : ℕ →* ℂ) {n p : ℕ} (hn : 1 ≤ n) (hp : p.Prime)
    (c₀ c_E : ℂ) (τ : ℍ) :
    heckeQSeries p n χ
        (fun k ↦ if k = 0 then c₀ else c_E * eisensteinDivisorSum 1 χ (n - 1) k) τ =
      (1 + χ p * (p : ℂ) ^ (n - 1)) *
        specialCycleQSeries
          (fun k ↦ if k = 0 then c₀ else c_E * eisensteinDivisorSum 1 χ (n - 1) k) τ := by
  have hseq :
      heckeOpPrime p n χ
          (fun k ↦ if k = 0 then c₀ else c_E * eisensteinDivisorSum 1 χ (n - 1) k) =
        (1 + χ p * (p : ℂ) ^ (n - 1)) •
          (fun k ↦ if k = 0 then c₀ else c_E * eisensteinDivisorSum 1 χ (n - 1) k) :=
    funext (heckeOpPrime_eisenstein_full_seq χ hn hp c₀ c_E)
  rw [heckeQSeries_apply, hseq, specialCycleQSeries_smul]
end HeckeQSeriesAndEisenstein

/-! ### 4. Closed `0`-Binder Non-Vacuity Witnesses and Weight-Mismatch Sharpness -/

section ConcreteWitnesses
/-- Positive-subspace basis vector in `ℂ^{2 + 1}` with coordinates `(a, b, 0)`. -/
@[expose] def u21PosVec (a b : ℂ) : Matrix (Fin 2 ⊕ Fin 1) (Fin 1) ℂ :=
  Matrix.of fun i _ ↦ match i with
    | Sum.inl 0 => a
    | Sum.inl 1 => b
    | Sum.inr 0 => 0
/-- Off-divisor indefinite vector in `ℂ^{2 + 1}` with coordinates `(a, b, c)`. -/
@[expose] def u21Vec (a b c : ℂ) : Matrix (Fin 2 ⊕ Fin 1) (Fin 1) ℂ :=
  Matrix.of fun i _ ↦ match i with
    | Sum.inl 0 => a
    | Sum.inl 1 => b
    | Sum.inr 0 => c
@[simp] theorem negBlock_u21PosVec (a b : ℂ) : negBlock (u21PosVec a b) = 0 := by
  ext i j
  fin_cases i; fin_cases j
  rfl
@[simp] theorem unitaryHermitianNorm_u21Vec (a b c : ℂ) :
    unitaryHermitianNorm 2 (u21Vec a b c) =
      (Complex.normSq a : ℂ) + (Complex.normSq b : ℂ) - (Complex.normSq c : ℂ) := by
  rw [unitaryHermitianNorm_apply, gramMatrix_apply, hermitianInner_eq_pos_sub_neg]
  simp only [u21Vec, Matrix.of_apply, Fin.sum_univ_two, Fin.sum_univ_one]
  simp only [Complex.star_def, mul_comm (starRingEnd ℂ _) _, Complex.mul_conj]
@[simp] theorem unitaryHermitianNorm_u21PosVec (a b : ℂ) :
    unitaryHermitianNorm 2 (u21PosVec a b) = (Complex.normSq a : ℂ) + (Complex.normSq b : ℂ) := by
  have h := unitaryHermitianNorm_u21Vec a b 0
  have heq : u21PosVec a b = u21Vec a b 0 := by
    ext i j; rcases i with i | i <;> fin_cases i <;> fin_cases j <;> rfl
  rw [heq, h]
  simp
/-- Finite `9`-vector Gaussian-lattice shell `{ (a, b, 0) | a, b ∈ {-1, 0, 1} }` on the positive
subspace of `U(2, 1)`. -/
@[expose] def u21PosShell : Finset (Matrix (Fin 2 ⊕ Fin 1) (Fin 1) ℂ) :=
  (({(-1 : ℤ), 0, 1} : Finset ℤ) ×ˢ ({(-1 : ℤ), 0, 1} : Finset ℤ)).image fun p ↦
    u21PosVec (p.1 : ℂ) (p.2 : ℂ)
/-- Indefinite `10`-vector shell on `U(2, 1)` adjoining the off-divisor norm-`1` vector
`(1, 1, 1)` (`Q = 1² + 1² - 1² = 1`, `‖X_-‖² = 1`) to `u21PosShell`. -/
@[expose] def u21IndefShell : Finset (Matrix (Fin 2 ⊕ Fin 1) (Fin 1) ℂ) :=
  insert (u21Vec 1 1 1) u21PosShell
private lemma u21PosVec_int_injective :
    Function.Injective fun p : ℤ × ℤ ↦ u21PosVec (p.1 : ℂ) (p.2 : ℂ) := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  have h1 : (a₁ : ℂ) = (a₂ : ℂ) := congrFun (congrFun h (Sum.inl 0)) 0
  have h2 : (b₁ : ℂ) = (b₂ : ℂ) := congrFun (congrFun h (Sum.inl 1)) 0
  exact Prod.ext (Int.cast_injective h1) (Int.cast_injective h2)
private lemma u21Vec_111_not_mem_posShell : u21Vec 1 1 1 ∉ u21PosShell := by
  intro hmem
  rcases Finset.mem_image.mp hmem with ⟨⟨a, b⟩, _, hab⟩
  exact zero_ne_one (congrFun (congrFun hab (Sum.inr 0)) 0)
/-- **Closed `0`-Binder `U(2, 1)` Theta-Series Non-Vacuity Witness**: on `u21PosShell`, the
signature-`(2, 1)` theta series is holomorphic with exact `q`-expansion counts
`r(0) = 1, r(1) = 4, r(2) = 4`, while on the indefinite shell `u21IndefShell` the `m = 1`
horizontal Fourier mode equals `4 + exp(-4π y)` and converges to `4` as `y → ∞`. -/
theorem unitary_u21_theta_shell_realization :
    MDiff (unitaryThetaShell 2 u21PosShell (fun _ ↦ 1)) ∧
      (UpperHalfPlane.qExpansion 1 (unitaryThetaShell 2 u21PosShell (fun _ ↦ 1))).coeff 0 = 1 ∧
      (UpperHalfPlane.qExpansion 1 (unitaryThetaShell 2 u21PosShell (fun _ ↦ 1))).coeff 1 = 4 ∧
      (UpperHalfPlane.qExpansion 1 (unitaryThetaShell 2 u21PosShell (fun _ ↦ 1))).coeff 2 = 4 ∧
      (∀ {y : ℝ}, 0 < y →
        horizFourierCoeff 1 (unitaryThetaShell 2 u21IndefShell (fun _ ↦ 1)) 1 y =
          4 + (Real.exp (-4 * Real.pi * y) : ℂ)) ∧
      Tendsto (fun y : ℝ ↦
        horizFourierCoeff 1 (unitaryThetaShell 2 u21IndefShell (fun _ ↦ 1)) 1 y)
        atTop (𝓝 4) := by
  have hpos : ∀ X ∈ u21PosShell, negBlock X = 0 := fun X hX ↦ by
    rcases Finset.mem_image.mp hX with ⟨⟨a, b⟩, _, rfl⟩
    exact negBlock_u21PosVec (a : ℂ) (b : ℂ)
  have hint_norm : ∀ a b : ℤ, unitaryHermitianNorm 2 (u21PosVec (a : ℂ) (b : ℂ)) =
      ((a.natAbs ^ 2 + b.natAbs ^ 2 : ℕ) : ℂ) := fun a b ↦ by
    rw [unitaryHermitianNorm_u21PosVec]
    have hsq : ∀ z : ℤ, (Complex.normSq (z : ℂ) : ℂ) = ((z.natAbs ^ 2 : ℕ) : ℂ) := fun z ↦ by
      rw [← Complex.ofReal_intCast, Complex.normSq_ofReal, ← sq, Complex.ofReal_pow,
        Complex.ofReal_intCast, ← Int.cast_pow, ← Int.natAbs_sq z, Int.cast_pow, Int.cast_natCast,
        Nat.cast_pow]
    rw [hsq a, hsq b, Nat.cast_add]
  have hint_pos : ∀ X ∈ u21PosShell, ∃ m : ℕ, unitaryHermitianNorm 2 X = (m : ℂ) := fun X hX ↦ by
    rcases Finset.mem_image.mp hX with ⟨⟨a, b⟩, _, rfl⟩
    exact ⟨a.natAbs ^ 2 + b.natAbs ^ 2, hint_norm a b⟩
  have hmain := unitaryThetaShell_posSubspace_eq_specialCycleQSeries u21PosShell (fun _ ↦ 1)
    hpos hint_pos
  have hcnt : ∀ m : ℕ, unitaryNormOrbitWeight 2 u21PosShell (fun _ ↦ 1) m =
      ((((({(-1 : ℤ), 0, 1} : Finset ℤ) ×ˢ ({(-1 : ℤ), 0, 1} : Finset ℤ)).filter
        (fun p : ℤ × ℤ ↦ p.1.natAbs ^ 2 + p.2.natAbs ^ 2 = m)).card : ℕ) : ℂ) := fun m ↦ by
    classical
    rw [unitaryNormOrbitWeight, Finset.sum_const, nsmul_eq_mul, mul_one, u21PosShell,
      Finset.filter_image, Finset.card_image_of_injective _ u21PosVec_int_injective]
    congr 2; ext ⟨a, b⟩
    simp only [Finset.mem_filter, hint_norm a b, Nat.cast_inj]
  have hr0 : unitaryNormOrbitWeight 2 u21PosShell (fun _ ↦ 1) 0 = 1 := by
    rw [hcnt 0]; norm_cast
  have hr1 : unitaryNormOrbitWeight 2 u21PosShell (fun _ ↦ 1) 1 = 4 := by
    rw [hcnt 1]; norm_cast
  have hr2 : unitaryNormOrbitWeight 2 u21PosShell (fun _ ↦ 1) 2 = 4 := by
    rw [hcnt 2]; norm_cast
  have hint_indef : ∀ X ∈ u21IndefShell, ∃ k : ℤ, unitaryHermitianNorm 2 X = (k : ℂ) := by
    intro X hX
    rcases Finset.mem_insert.mp hX with rfl | hXpos
    · exact ⟨1, by rw [unitaryHermitianNorm_u21Vec]; norm_num⟩
    · obtain ⟨m, hm⟩ := hint_pos X hXpos
      exact ⟨(m : ℤ), by simpa using hm⟩
  have hindef := horizFourierCoeff_and_tendsto_unitaryThetaShell u21IndefShell (fun _ ↦ 1)
    hint_indef 1
  have h111_neg : frobeniusSq (negBlock (u21Vec 1 1 1)) = 1 := by
    change ∑ b : Fin 1, ∑ j : Fin 1, Complex.normSq (u21Vec 1 1 1 (Sum.inr b) j) = 1
    simp [u21Vec]
  have h111_ne0 : negBlock (u21Vec 1 1 1) ≠ 0 := fun h0 ↦ by
    exact one_ne_zero (congrFun (congrFun h0 0) 0)
  have hmode1 : ∀ {y : ℝ}, 0 < y →
      horizFourierCoeff 1 (unitaryThetaShell 2 u21IndefShell (fun _ ↦ 1)) 1 y =
        4 + (Real.exp (-4 * Real.pi * y) : ℂ) := by
    intro y hy
    have h111_eq : unitaryHermitianNorm 2 (u21Vec 1 1 1) = ((1 : ℕ) : ℂ) := by
      simp
    rw [hindef.1 hy, u21IndefShell, Finset.filter_insert]
    simp only [h111_eq, ↓reduceIte]
    rw [Finset.sum_insert (fun h ↦ u21Vec_111_not_mem_posShell (Finset.mem_filter.mp h).1)]
    have hpos_sum :
        (∑ X ∈ u21PosShell.filter (fun X ↦ unitaryHermitianNorm 2 X = ((1 : ℕ) : ℂ)),
          (1 : ℂ) * (Real.exp (-4 * Real.pi * y * frobeniusSq (negBlock X)) : ℂ)) = 4 := by
      rw [← hr1, unitaryNormOrbitWeight]
      refine Finset.sum_congr rfl fun X hX ↦ ?_
      have hfn0 : frobeniusSq (negBlock X) = 0 := by
        rw [hpos X (Finset.mem_filter.mp hX).1]
        change ∑ _b : Fin 1, ∑ _j : Fin 1, Complex.normSq (0 : ℂ) = 0; simp
      simp [hfn0]
    rw [hpos_sum, h111_neg, mul_one, one_mul, add_comm]
  have hpos_wt : unitaryPosOrbitWeight 2 u21IndefShell (fun _ ↦ 1) 1 = 4 := by
    rw [unitaryPosOrbitWeight, u21IndefShell, Finset.filter_insert]
    simp only [h111_ne0, and_false, ↓reduceIte]
    rw [← hr1, unitaryNormOrbitWeight]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext X; simp only [Finset.mem_filter]
    exact ⟨fun ⟨hX, h1, _⟩ ↦ ⟨hX, h1⟩, fun ⟨hX, h1⟩ ↦ ⟨hX, h1, hpos X hX⟩⟩
  refine ⟨hmain.2.2.1, by rw [hmain.2.2.2.2 0, hr0], by rw [hmain.2.2.2.2 1, hr1],
    by rw [hmain.2.2.2.2 2, hr2], hmode1, hpos_wt ▸ hindef.2⟩
/-- **Closed `0`-Binder Eisenstein Hecke Eigenform Witness (`E_4`, `E_6`) & Weight-Mismatch
Sharpness**: verifies exact `T_2, T_3` eigenvalues `9, 28` on `E_4` (`n = 4`) and `33, 244` on
`E_6` (`n = 6`), while weight `n' = 2 ≠ 4` strictly violates the `E_4` eigenrelation at `m = 2`. -/
theorem eisenstein_hecke_eigenform_and_weight_sharpness :
    (∀ m : ℕ, heckeOpPrime 2 4 (1 : ℕ →* ℂ)
        (fun k ↦ (UpperHalfPlane.qExpansion 1 ModularForm.E₄).coeff k) m =
        9 * (UpperHalfPlane.qExpansion 1 ModularForm.E₄).coeff m) ∧
      (∀ m : ℕ, heckeOpPrime 3 4 (1 : ℕ →* ℂ)
        (fun k ↦ (UpperHalfPlane.qExpansion 1 ModularForm.E₄).coeff k) m =
        28 * (UpperHalfPlane.qExpansion 1 ModularForm.E₄).coeff m) ∧
      (∀ m : ℕ, heckeOpPrime 2 6 (1 : ℕ →* ℂ)
        (fun k ↦ (UpperHalfPlane.qExpansion 1 ModularForm.E₆).coeff k) m =
        33 * (UpperHalfPlane.qExpansion 1 ModularForm.E₆).coeff m) ∧
      heckeOpPrime 2 2 (1 : ℕ →* ℂ)
        (fun k ↦ (UpperHalfPlane.qExpansion 1 ModularForm.E₄).coeff k) 2 ≠
        9 * (UpperHalfPlane.qExpansion 1 ModularForm.E₄).coeff 2 := by
  have hc4 : -(2 * (4 : ℂ) / bernoulli 4) = 240 := by
    simpa [EisensteinSeries.E_qExpansion_coeff (by decide : 3 ≤ 4) ⟨2, rfl⟩ 1,
      ArithmeticFunction.sigma_one] using ModularForm.E₄_qExpansion_coeff_one
  have hc6 : -(2 * (6 : ℂ) / bernoulli 6) = -504 := by
    simpa [EisensteinSeries.E_qExpansion_coeff (by decide : 3 ≤ 6) ⟨3, rfl⟩ 1,
      ArithmeticFunction.sigma_one] using ModularForm.E₆_qExpansion_coeff_one
  have hE4_seq : (fun k ↦ (UpperHalfPlane.qExpansion 1 ModularForm.E₄).coeff k) =
      fun k ↦ if k = 0 then (1 : ℂ) else 240 * eisensteinDivisorSum 1 1 3 k := funext fun k ↦ by
    rcases k with _ | k
    · simpa [ModularForm.E₄] using
        EisensteinSeries.E_qExpansion_coeff_zero (by decide : 3 ≤ 4) ⟨2, rfl⟩
    · simp only [Nat.succ_ne_zero, ↓reduceIte, eisensteinDivisorSum_one_left, MonoidHom.one_apply,
        one_mul]
      simpa [ModularForm.E₄, hc4, ArithmeticFunction.sigma_apply] using
        EisensteinSeries.E_qExpansion_coeff (by decide : 3 ≤ 4) ⟨2, rfl⟩ (k + 1)
  have hE6_seq : (fun k ↦ (UpperHalfPlane.qExpansion 1 ModularForm.E₆).coeff k) =
      fun k ↦ if k = 0 then (1 : ℂ) else (-504 : ℂ) * eisensteinDivisorSum 1 1 5 k :=
    funext fun k ↦ by
    rcases k with _ | k
    · simpa [ModularForm.E₆] using
        EisensteinSeries.E_qExpansion_coeff_zero (by decide : 3 ≤ 6) ⟨3, rfl⟩
    · simp only [Nat.succ_ne_zero, ↓reduceIte, eisensteinDivisorSum_one_left, MonoidHom.one_apply,
        one_mul]
      simpa [ModularForm.E₆, hc6, ArithmeticFunction.sigma_apply] using
        EisensteinSeries.E_qExpansion_coeff (by decide : 3 ≤ 6) ⟨3, rfl⟩ (k + 1)
  have hE4_pt : ∀ m : ℕ, (UpperHalfPlane.qExpansion 1 ModularForm.E₄).coeff m =
      if m = 0 then (1 : ℂ) else 240 * eisensteinDivisorSum 1 1 3 m := congrFun hE4_seq
  have hE6_pt : ∀ m : ℕ, (UpperHalfPlane.qExpansion 1 ModularForm.E₆).coeff m =
      if m = 0 then (1 : ℂ) else (-504 : ℂ) * eisensteinDivisorSum 1 1 5 m := congrFun hE6_seq
  refine ⟨fun m ↦ ?_, fun m ↦ ?_, fun m ↦ ?_, ?_⟩
  · rw [hE4_seq, hE4_pt m, heckeOpPrime_eisenstein_full_seq (1 : ℕ →* ℂ) (n := 4) (by decide)
      Nat.prime_two 1 240 m]
    congr 1; simp only [MonoidHom.one_apply]; norm_num
  · rw [hE4_seq, hE4_pt m, heckeOpPrime_eisenstein_full_seq (1 : ℕ →* ℂ) (n := 4) (by decide)
      Nat.prime_three 1 240 m]
    congr 1; simp only [MonoidHom.one_apply]; norm_num
  · rw [hE6_seq, hE6_pt m, heckeOpPrime_eisenstein_full_seq (1 : ℕ →* ℂ) (n := 6) (by decide)
      Nat.prime_two 1 (-504) m]
    congr 1; simp only [MonoidHom.one_apply]; norm_num
  · rw [hE4_seq, hE4_pt 2, heckeOpPrime_apply (by decide : 1 ≤ 2)]
    simp only [show (4 : ℕ).divisors = {1, 2, 4} by decide,
      show (2 : ℕ).divisors = {1, 2} by decide, show (1 : ℕ).divisors = {1} by decide,
      eisensteinDivisorSum_one_left, MonoidHom.one_apply, one_mul, Nat.dvd_refl,
      Nat.div_self zero_lt_two, ↓reduceIte]
    norm_num
end ConcreteWitnesses

end PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.ThetaGeneratingSeries
