/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.PatlakKellerSegel.MildSolution
public import PaperLib.Analysis.PDE.PatlakKellerSegel.Operators
public import PaperLib.Meta.Megatheorem
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.Calculus.Gradient
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import PaperLib.Analysis.PDE.PatlakKellerSegel.WeiDichotomy
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# 2D Patlak–Keller–Segel Free Energy, Virial Symmetrization, and `8π` Steady States

This module develops the logarithmic free energy, second spatial moment, virial rate and nonlocal
Fubini symmetrization identity, supercritical `M > 8π` virial finite-time blow-up bound, and exact
`8π`-mass stationary states for the two-dimensional parabolic–elliptic Patlak–Keller–Segel
chemotaxis system on `EuclideanSpace ℝ (Fin 2)`, together with the Blanchet–Dolbeault–Perthame
(`M < 8π`) global free-energy solution theorem and its maximal Kato-class upgrade via Dongyi Wei's
dichotomy.

## Main definitions

* `PaperLib.Analysis.PDE.PatlakKellerSegel.kellerSegelFreeEnergy`: 2D logarithmic free energy
  `ℱ[ρ] = ∫ ρ log ρ + (4π)⁻¹ ∬ ρ(x) ρ(y) log ‖x - y‖ dy dx`.
* `PaperLib.Analysis.PDE.PatlakKellerSegel.kellerSegelSecondMoment`: second spatial moment
  `I[ρ] = ∫ ‖x‖² ρ(x) dx`.
* `PaperLib.Analysis.PDE.PatlakKellerSegel.kellerSegelVirialRate`: virial rate
  `4 M (1 - M / (8π))`.
* `PaperLib.Analysis.PDE.PatlakKellerSegel.kellerSegelSteadyDensity`,
  `PaperLib.Analysis.PDE.PatlakKellerSegel.kellerSegelSteadyPotential`: exact `8π`-mass
  stationary density `ρ_λ(x) = 8 λ² / (λ² + ‖x‖²)²` and potential `c_λ(x) = -2 log(λ² + ‖x‖²)`.

## Main results

* `PaperLib.Analysis.PDE.PatlakKellerSegel.kellerSegelFreeEnergy_translate`: translation invariance
  of the logarithmic free energy under standard Lean axioms.
* `PaperLib.Analysis.PDE.PatlakKellerSegel.keller_segel_virial_symmetrization`: nonlocal virial
  symmetrization identity under standard Lean axioms.
* `PaperLib.Analysis.PDE.PatlakKellerSegel.virial_supercritical_blowup_bound`: supercritical
  `M > 8π` virial finite-time blow-up bound under standard Lean axioms.
* `PaperLib.Analysis.PDE.PatlakKellerSegel.neg_laplacian_kellerSegelSteadyPotential`,
  `PaperLib.Analysis.PDE.PatlakKellerSegel.gradient_kellerSegelSteadyDensity`,
  `PaperLib.Analysis.PDE.PatlakKellerSegel.integral_kellerSegelSteadyDensity`: Poisson equation
  `-Δ c_λ = ρ_λ`, flux balance `∇ ρ_λ = ρ_λ • ∇ c_λ`, and `8π` total mass under standard Lean
  axioms.
* `PaperLib.Analysis.PDE.PatlakKellerSegel.blanchet_dolbeault_perthame_subcritical_global`:
  Blanchet–Dolbeault–Perthame (`M < 8π`) global free-energy nonnegative mild solution theorem.
* `PaperLib.Analysis.PDE.PatlakKellerSegel.blanchet_dolbeault_perthame_subcritical_maximal`:
  maximal Kato-class uniqueness upgrade via `wei_twod_pks_dichotomy`.

## References

* A. Blanchet, J. Dolbeault, and B. Perthame, *Two-dimensional Keller-Segel model: Optimal critical
  mass and qualitative properties of the solutions*, *Electron. J. Differential Equations* **2006**
  (2006), no. 44, 1–32.
* D. Wei, *Global well-posedness and blow-up for the 2-D Patlak–Keller–Segel equation*,
  *J. Funct. Anal.* **274** (2018), no. 2, 388–401.
* M. E. Taylor, *Partial differential equations I. Basic theory* (2011), Applied Mathematical
  Sciences **115**, Springer, New York, Chapters 2, 3, and 5, ISBN 978-1-4419-7054-1,
  doi:10.1007/978-1-4419-7055-8.
-/

public section

noncomputable section

namespace PaperLib.Analysis.PDE.PatlakKellerSegel

open Filter Function _root_.MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal Gradient InnerProductSpace Laplacian NNReal Topology
open _root_.PatlakKellerSegel

/-! ### 1. Free Energy, Second Moment, and Virial Symmetrization -/

/-- **2D Patlak–Keller–Segel logarithmic free energy**
`ℱ[ρ] = ∫_{ℝ^2} ρ(x) log ρ(x) dx + (1 / (4π)) ∫_{ℝ^2} ∫_{ℝ^2} ρ(x) ρ(y) log ‖x - y‖ dy dx`. -/
@[expose]
def kellerSegelFreeEnergy (ρ : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  (∫ x : EuclideanSpace ℝ (Fin 2), ρ x * Real.log (ρ x)) +
    (1 / (4 * Real.pi)) *
      ∫ x : EuclideanSpace ℝ (Fin 2), ∫ y : EuclideanSpace ℝ (Fin 2),
        ρ x * ρ y * Real.log ‖x - y‖

/-- At the zero density, `kellerSegelFreeEnergy 0 = 0`. -/
@[simp, grind =]
theorem kellerSegelFreeEnergy_zero : kellerSegelFreeEnergy 0 = 0 := by
  simp [kellerSegelFreeEnergy]

/-- Spatial translation invariance of `kellerSegelFreeEnergy`. -/
theorem kellerSegelFreeEnergy_translate (ρ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (z₀ : EuclideanSpace ℝ (Fin 2)) :
    kellerSegelFreeEnergy (fun x ↦ ρ (x + z₀)) = kellerSegelFreeEnergy ρ := by
  rw [kellerSegelFreeEnergy, kellerSegelFreeEnergy]
  have hent :
      (∫ x : EuclideanSpace ℝ (Fin 2), ρ (x + z₀) * Real.log (ρ (x + z₀))) =
        ∫ x : EuclideanSpace ℝ (Fin 2), ρ x * Real.log (ρ x) :=
    integral_add_right_eq_self (fun x : EuclideanSpace ℝ (Fin 2) ↦ ρ x * Real.log (ρ x)) z₀
  have hint :
      (∫ x : EuclideanSpace ℝ (Fin 2), ∫ y : EuclideanSpace ℝ (Fin 2),
          ρ (x + z₀) * ρ (y + z₀) * Real.log ‖x - y‖) =
        ∫ x : EuclideanSpace ℝ (Fin 2), ∫ y : EuclideanSpace ℝ (Fin 2),
          ρ x * ρ y * Real.log ‖x - y‖ := by
    have hinner : ∀ x : EuclideanSpace ℝ (Fin 2),
        (∫ y : EuclideanSpace ℝ (Fin 2), ρ (x + z₀) * ρ (y + z₀) * Real.log ‖x - y‖) =
          ∫ y : EuclideanSpace ℝ (Fin 2), ρ (x + z₀) * ρ y * Real.log ‖(x + z₀) - y‖ := by
      intro x
      have heq :
          (fun y : EuclideanSpace ℝ (Fin 2) ↦ ρ (x + z₀) * ρ (y + z₀) * Real.log ‖x - y‖) =
            fun y ↦ ρ (x + z₀) * ρ (y + z₀) * Real.log ‖(x + z₀) - (y + z₀)‖ := by
        ext y; rw [add_sub_add_right_eq_sub]
      rw [heq]
      exact integral_add_right_eq_self
        (fun y : EuclideanSpace ℝ (Fin 2) ↦ ρ (x + z₀) * ρ y * Real.log ‖(x + z₀) - y‖) z₀
    simp_rw [hinner]
    exact integral_add_right_eq_self
      (fun x : EuclideanSpace ℝ (Fin 2) ↦
        ∫ y : EuclideanSpace ℝ (Fin 2), ρ x * ρ y * Real.log ‖x - y‖) z₀
  rw [hent, hint]

/-- **Second spatial moment** `I[ρ] = ∫_{ℝ^2} ‖x‖^2 ρ(x) dx` on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose]
def kellerSegelSecondMoment (ρ : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  ∫ x : EuclideanSpace ℝ (Fin 2), ‖x‖ ^ 2 * ρ x

/-- At the zero density, `kellerSegelSecondMoment 0 = 0`. -/
@[simp, grind =]
theorem kellerSegelSecondMoment_zero : kellerSegelSecondMoment 0 = 0 := by
  simp [kellerSegelSecondMoment]

/-- Nonnegativity of `kellerSegelSecondMoment` for a.e. nonnegative densities. -/
theorem kellerSegelSecondMoment_nonneg {ρ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hρ : 0 ≤ᵐ[volume] ρ) :
    0 ≤ kellerSegelSecondMoment ρ := by
  rw [kellerSegelSecondMoment]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hρ] with x hx
  exact mul_nonneg (sq_nonneg _) hx

/-- Scalar homogeneity of `kellerSegelSecondMoment`. -/
theorem kellerSegelSecondMoment_smul (c : ℝ) (ρ : EuclideanSpace ℝ (Fin 2) → ℝ) :
    kellerSegelSecondMoment (c • ρ) = c * kellerSegelSecondMoment ρ := by
  rw [kellerSegelSecondMoment, kellerSegelSecondMoment, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- **2D Keller–Segel virial rate** `4 M (1 - M / (8π))` governing `(d/dt) ∫ ‖x‖^2 ρ(t, x) dx`. -/
@[expose]
def kellerSegelVirialRate (M : ℝ) : ℝ :=
  4 * M * (1 - M / (8 * Real.pi))

/-- `kellerSegelVirialRate 0 = 0`. -/
@[simp, grind =]
theorem kellerSegelVirialRate_zero : kellerSegelVirialRate 0 = 0 := by
  simp [kellerSegelVirialRate]

/-- At the critical `8π` mass threshold, `kellerSegelVirialRate (8 * π) = 0`. -/
@[simp, grind =]
theorem kellerSegelVirialRate_eight_pi : kellerSegelVirialRate (8 * Real.pi) = 0 := by
  rw [kellerSegelVirialRate]
  have hpi : (8 : ℝ) * Real.pi ≠ 0 := by positivity
  rw [div_self hpi, sub_self, mul_zero]

/-- Expanded quadratic form `kellerSegelVirialRate M = 4 * M - M ^ 2 / (2 * π)`. -/
theorem kellerSegelVirialRate_eq_sub (M : ℝ) :
    kellerSegelVirialRate M = 4 * M - M ^ 2 / (2 * Real.pi) := by
  rw [kellerSegelVirialRate]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hpi]
  ring

/-- For `M > 0`, the virial rate is strictly negative if and only if `M > 8π`. -/
theorem kellerSegelVirialRate_neg_iff {M : ℝ} (hM : 0 < M) :
    kellerSegelVirialRate M < 0 ↔ 8 * Real.pi < M := by
  rw [kellerSegelVirialRate]
  have h4M : 0 < 4 * M := by positivity
  have h8pi : 0 < 8 * Real.pi := by positivity
  constructor
  · intro hlt
    have hsub : 1 - M / (8 * Real.pi) < 0 :=
      by_contra fun hge ↦ not_le_of_gt hlt (mul_nonneg h4M.le (not_lt.mp hge))
    have hdiv : 1 < M / (8 * Real.pi) := by linarith
    exact (one_lt_div h8pi).mp hdiv
  · intro hgt
    have hdiv : 1 < M / (8 * Real.pi) := (one_lt_div h8pi).mpr hgt
    exact mul_neg_of_pos_of_neg h4M (by linarith)

/-- For `M > 0`, the virial rate is strictly positive if and only if `M < 8π`. -/
theorem kellerSegelVirialRate_pos_iff {M : ℝ} (hM : 0 < M) :
    0 < kellerSegelVirialRate M ↔ M < 8 * Real.pi := by
  rw [kellerSegelVirialRate, mul_pos_iff_of_pos_left (by positivity : 0 < 4 * M), sub_pos,
    div_lt_one (by positivity : 0 < 8 * Real.pi)]

/-- Pointwise off-diagonal symmetrization of the planar Newtonian drift kernel:
`⟪x, K(x - y)⟫ + ⟪y, K(y - x)⟫ = -(1 / (2π))` for `x ≠ y` in `ℝ^2`. -/
theorem planarDriftKernel_symmetrization {x y : EuclideanSpace ℝ (Fin 2)} (hxy : x ≠ y) :
    ⟪x, planarDriftKernel (x - y)⟫_ℝ +
      ⟪y, planarDriftKernel (y - x)⟫_ℝ = -(1 / (2 * Real.pi)) := by
  have hyx : y - x = -(x - y) := (neg_sub x y).symm
  rw [hyx, planarDriftKernel_neg, inner_neg_right, ← sub_eq_add_neg, ← inner_sub_left,
    planarDriftKernel_def, inner_smul_right, real_inner_self_eq_norm_sq]
  have hne : ‖x - y‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hne, hpi]

private lemma ae_ne_prod_euclidean_two :
    ∀ᵐ p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ∂(volume.prod volume),
      p.1 ≠ p.2 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin 2)) := ⟨0, EuclideanSpace.single 0 1, fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp at h0⟩
  have hdiag_meas : MeasurableSet
      {p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) | p.1 = p.2} :=
    (isClosed_eq continuous_fst continuous_snd).measurableSet
  rw [ae_iff]
  have hset : {p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) | ¬ p.1 ≠ p.2} =
      {p | p.1 = p.2} := by
    ext p; simp
  rw [hset, Measure.prod_apply hdiag_meas]
  simp

/-- **2D Keller–Segel Nonlocal Virial Symmetrization Identity** (standard Lean axioms):
for any integrable density `ρ : ℝ^2 → ℝ` whose pairwise drift interaction
`(x, y) ↦ ρ(x) ρ(y) ⟪x, K(x - y)⟫` is product-integrable on `ℝ^2 × ℝ^2`,
`4 ∫ ρ + 2 ∫ ρ(x) ⟪x, ∇c(x)⟫ dx = 4 M (1 - M / (8π))` with `M = ∫ ρ`. -/
theorem keller_segel_virial_symmetrization {ρ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hgrad : ∀ᵐ x ∂volume,
      Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦
        ρ y • planarDriftKernel (x - y)) volume)
    (hpair : Integrable
      (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        ρ p.1 * ρ p.2 * ⟪p.1, planarDriftKernel (p.1 - p.2)⟫_ℝ)
      (volume.prod volume)) :
    4 * (∫ x : EuclideanSpace ℝ (Fin 2), ρ x) +
      2 * (∫ x : EuclideanSpace ℝ (Fin 2),
        ρ x * ⟪x, chemotacticGrad ρ x⟫_ℝ) =
      kellerSegelVirialRate (∫ x : EuclideanSpace ℝ (Fin 2), ρ x) := by
  let E := EuclideanSpace ℝ (Fin 2)
  let Φ : E × E → ℝ := fun p ↦
    ρ p.1 * ρ p.2 * ⟪p.1, planarDriftKernel (p.1 - p.2)⟫_ℝ
  have hinner_eq :
      (∫ x : E, ρ x * ⟪x, chemotacticGrad ρ x⟫_ℝ) =
        ∫ p : E × E, Φ p ∂(volume.prod volume) := by
    rw [integral_prod Φ hpair]
    refine integral_congr_ae ?_
    filter_upwards [hgrad] with x hx
    rw [chemotacticGrad_def]
    have hclm := (innerSL ℝ x).integral_comp_comm hx
    simp only [innerSL_apply_apply] at hclm
    rw [← hclm, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp only [inner_smul_right, Φ]
    ring
  have hswap : (∫ p : E × E, Φ p.swap ∂(volume.prod volume)) =
      ∫ p : E × E, Φ p ∂(volume.prod volume) :=
    integral_prod_swap Φ
  have hpair_swap : Integrable (fun p : E × E ↦ Φ p.swap) (volume.prod volume) := hpair.swap
  have hsum_pair :
      2 * (∫ p : E × E, Φ p ∂(volume.prod volume)) =
        ∫ p : E × E, (Φ p + Φ p.swap) ∂(volume.prod volume) := by
    rw [integral_add hpair hpair_swap, hswap]
    ring
  have hae_const :
      (fun p : E × E ↦ Φ p + Φ p.swap) =ᵐ[volume.prod volume]
        fun p : E × E ↦ -(1 / (2 * Real.pi)) * (ρ p.1 * ρ p.2) := by
    filter_upwards [ae_ne_prod_euclidean_two] with p hp
    dsimp only [Φ, Prod.swap]
    have hsym := planarDriftKernel_symmetrization hp
    calc ρ p.1 * ρ p.2 * ⟪p.1, planarDriftKernel (p.1 - p.2)⟫_ℝ +
          ρ p.2 * ρ p.1 * ⟪p.2, planarDriftKernel (p.2 - p.1)⟫_ℝ
        = (ρ p.1 * ρ p.2) *
            (⟪p.1, planarDriftKernel (p.1 - p.2)⟫_ℝ +
              ⟪p.2, planarDriftKernel (p.2 - p.1)⟫_ℝ) := by ring
      _ = (ρ p.1 * ρ p.2) * (-(1 / (2 * Real.pi))) := by rw [hsym]
      _ = -(1 / (2 * Real.pi)) * (ρ p.1 * ρ p.2) := by ring
  rw [hinner_eq, hsum_pair, integral_congr_ae hae_const, integral_const_mul,
    integral_prod_mul ρ ρ, kellerSegelVirialRate_eq_sub]
  ring

/-- **Supercritical `M > 8π` Virial Finite-Time Blow-Up Bound** (standard Lean axioms):
if `8π < M`, `0 < T`, and `I : ℝ → ℝ` is continuous on `[0, T]`, differentiable on `(0, T)` with
`deriv I t ≤ kellerSegelVirialRate M` on `(0, T)`, and satisfies `0 ≤ I T`, then
`T ≤ 2π I(0) / (M (M - 8π))`. -/
theorem virial_supercritical_blowup_bound {M T : ℝ} (hM : 8 * Real.pi < M) (hT : 0 < T)
    {I : ℝ → ℝ} (hI_cont : ContinuousOn I (Icc 0 T))
    (hI_diff : ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ I t)
    (hI_deriv : ∀ t ∈ Ioo 0 T, deriv I t ≤ kellerSegelVirialRate M)
    (hIT_nn : 0 ≤ I T) :
    T ≤ 2 * Real.pi * I 0 / (M * (M - 8 * Real.pi)) := by
  obtain ⟨s, hs, hsl⟩ := exists_deriv_eq_slope I hT hI_cont
    (fun t ht ↦ (hI_diff t ht).differentiableWithinAt)
  have hle : (I T - I 0) / T ≤ kellerSegelVirialRate M := by
    rw [sub_zero] at hsl
    rw [← hsl]
    exact hI_deriv s hs
  have hdiff_le : I T - I 0 ≤ kellerSegelVirialRate M * T := (div_le_iff₀ hT).mp hle
  have hM_pos : 0 < M := by linarith [Real.pi_pos]
  have hden_pos : 0 < M * (M - 8 * Real.pi) := mul_pos hM_pos (sub_pos.mpr hM)
  have hpi_pos : 0 < 2 * Real.pi := by positivity
  have hrate : kellerSegelVirialRate M = -(M * (M - 8 * Real.pi)) / (2 * Real.pi) := by
    rw [kellerSegelVirialRate_eq_sub]
    field_simp [Real.pi_pos.ne']
    ring
  rw [hrate] at hdiff_le
  have hmul : (M * (M - 8 * Real.pi)) * T ≤ 2 * Real.pi * I 0 := by
    have h1 := mul_le_mul_of_nonneg_left hdiff_le hpi_pos.le
    have h2 : 2 * Real.pi * (-(M * (M - 8 * Real.pi)) / (2 * Real.pi) * T) =
        -(M * (M - 8 * Real.pi) * T) := by
      field_simp [Real.pi_pos.ne']
    rw [h2] at h1
    have hIT_mul : 0 ≤ 2 * Real.pi * I T := mul_nonneg hpi_pos.le hIT_nn
    linarith
  exact (le_div_iff₀' hden_pos).mpr hmul

/-! ### 2. Exact `8π`-Mass Stationary States -/

/-- **Exact `8π`-mass 2D Keller–Segel stationary density**
`ρ_λ(x) = 8 λ^2 / (λ^2 + ‖x‖^2)^2` for `λ > 0` (`0` for `λ ≤ 0`). -/
@[expose]
def kellerSegelSteadyDensity (lam : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if 0 < lam then 8 * lam ^ 2 / (lam ^ 2 + ‖x‖ ^ 2) ^ 2 else 0

/-- Evaluation of `kellerSegelSteadyDensity` for `λ > 0`. -/
@[simp, grind =]
theorem kellerSegelSteadyDensity_of_pos {lam : ℝ} (hlam : 0 < lam)
    (x : EuclideanSpace ℝ (Fin 2)) :
    kellerSegelSteadyDensity lam x = 8 * lam ^ 2 / (lam ^ 2 + ‖x‖ ^ 2) ^ 2 := by
  simp [kellerSegelSteadyDensity, hlam]

/-- Guarded vanishing of `kellerSegelSteadyDensity` for `λ ≤ 0`. -/
@[simp, grind =]
theorem kellerSegelSteadyDensity_of_nonpos {lam : ℝ} (hlam : lam ≤ 0)
    (x : EuclideanSpace ℝ (Fin 2)) :
    kellerSegelSteadyDensity lam x = 0 := by
  simp [kellerSegelSteadyDensity, not_lt.mpr hlam]

/-- Strict positivity `0 < kellerSegelSteadyDensity lam x` for `λ > 0`. -/
theorem kellerSegelSteadyDensity_pos {lam : ℝ} (hlam : 0 < lam) (x : EuclideanSpace ℝ (Fin 2)) :
    0 < kellerSegelSteadyDensity lam x := by
  rw [kellerSegelSteadyDensity_of_pos hlam]
  positivity

/-- **Exact 2D Keller–Segel stationary chemoattractant potential**
`c_λ(x) = -2 log(λ^2 + ‖x‖^2)` for `λ > 0` (`0` for `λ ≤ 0`). -/
@[expose]
def kellerSegelSteadyPotential (lam : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if 0 < lam then -2 * Real.log (lam ^ 2 + ‖x‖ ^ 2) else 0

/-- Evaluation of `kellerSegelSteadyPotential` for `λ > 0`. -/
@[simp, grind =]
theorem kellerSegelSteadyPotential_of_pos {lam : ℝ} (hlam : 0 < lam)
    (x : EuclideanSpace ℝ (Fin 2)) :
    kellerSegelSteadyPotential lam x = -2 * Real.log (lam ^ 2 + ‖x‖ ^ 2) := by
  simp [kellerSegelSteadyPotential, hlam]

/-- Guarded vanishing of `kellerSegelSteadyPotential` for `λ ≤ 0`. -/
@[simp, grind =]
theorem kellerSegelSteadyPotential_of_nonpos {lam : ℝ} (hlam : lam ≤ 0)
    (x : EuclideanSpace ℝ (Fin 2)) :
    kellerSegelSteadyPotential lam x = 0 := by
  simp [kellerSegelSteadyPotential, not_lt.mpr hlam]

/-- Boltzmann–Gibbs equilibrium relation `ρ_λ(x) = 8 λ^2 exp(c_λ(x))` for `λ > 0`. -/
theorem kellerSegelSteadyDensity_eq_exp_potential {lam : ℝ} (hlam : 0 < lam)
    (x : EuclideanSpace ℝ (Fin 2)) :
    kellerSegelSteadyDensity lam x =
      8 * lam ^ 2 * Real.exp (kellerSegelSteadyPotential lam x) := by
  rw [kellerSegelSteadyDensity_of_pos hlam, kellerSegelSteadyPotential_of_pos hlam]
  have hden : 0 < lam ^ 2 + ‖x‖ ^ 2 := by positivity
  rw [show -2 * Real.log (lam ^ 2 + ‖x‖ ^ 2) = -(2 * Real.log (lam ^ 2 + ‖x‖ ^ 2)) by ring,
    Real.exp_neg, show (2 : ℝ) * Real.log (lam ^ 2 + ‖x‖ ^ 2) =
      ((2 : ℕ) : ℝ) * Real.log (lam ^ 2 + ‖x‖ ^ 2) by norm_num,
    Real.exp_nat_mul, Real.exp_log hden, div_eq_mul_inv]

/-- Exact Poisson equation `-Δ c_λ = ρ_λ` on `ℝ^2` for `λ > 0`. -/
theorem neg_laplacian_kellerSegelSteadyPotential {lam : ℝ} (hlam : 0 < lam)
    (x : EuclideanSpace ℝ (Fin 2)) :
    -Δ (kellerSegelSteadyPotential lam) x = kellerSegelSteadyDensity lam x := by
  let q : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ lam ^ 2 + ‖y‖ ^ 2
  let F : ℝ → ℝ := fun s ↦ -2 * Real.log s
  have hqx_pos : 0 < q x := by dsimp only [q]; positivity
  have hpot_eq : kellerSegelSteadyPotential lam = F ∘ q := by
    ext y; simp [kellerSegelSteadyPotential_of_pos hlam, F, q]
  have hF_c2 : ContDiffAt ℝ 2 F (q x) :=
    contDiffAt_const.mul (Real.contDiffAt_log.mpr hqx_pos.ne')
  have hq_c2 : ContDiffAt ℝ 2 q x :=
    (contDiff_const.add (contDiff_norm_sq ℝ)).contDiffAt
  have hq_grad : ∇ q x = (2 : ℝ) • x := by
    have hrew : q = fun y : EuclideanSpace ℝ (Fin 2) ↦ (2 : ℝ) / 2 * ‖y‖ ^ 2 + lam ^ 2 := by
      ext y; dsimp only [q]; ring
    rw [hrew, TauCeti.gradient_mul_norm_sq_add]
  have hq_grad_sq : ‖∇ q x‖ ^ 2 = 4 * ‖x‖ ^ 2 := by
    rw [hq_grad, norm_smul, mul_pow, Real.norm_eq_abs]
    norm_num
  have hq_lap : Δ q x = 4 := by
    let ρ : ℝ → ℝ := fun r ↦ lam ^ 2 + r
    have hρ_c2 : ContDiff ℝ 2 ρ := contDiff_const.add contDiff_id
    have hρ_d1 : ∀ r, deriv ρ r = 1 := fun r ↦ ((hasDerivAt_id r).const_add (lam ^ 2)).deriv
    have hρ_d2 : deriv (deriv ρ) (‖x‖ ^ 2) = 0 := by
      rw [show deriv ρ = fun _ ↦ (1 : ℝ) from funext hρ_d1, deriv_const]
    have hq_r : q = fun y : EuclideanSpace ℝ (Fin 2) ↦ ρ (‖y‖ ^ 2) := rfl
    rw [hq_r, hρ_c2.laplacian_comp_norm_sq x, hρ_d2, hρ_d1, finrank_euclideanSpace_fin]
    norm_num
  have hF_d1_all : ∀ s ≠ 0, deriv F s = -2 * s⁻¹ := fun s hs ↦
    ((Real.hasDerivAt_log hs).const_mul (-2)).deriv
  have hF_d2 : deriv (deriv F) (q x) = 2 / (q x) ^ 2 := by
    have hev : deriv F =ᶠ[𝓝 (q x)] fun s ↦ -2 * s⁻¹ := by
      filter_upwards [Ioi_mem_nhds hqx_pos] with s hs
      exact hF_d1_all s hs.ne'
    have hd : HasDerivAt (fun s ↦ -2 * s⁻¹) (2 / (q x) ^ 2) (q x) :=
      ((hasDerivAt_inv hqx_pos.ne').const_mul (-2)).congr_deriv
        (by field_simp [hqx_pos.ne'])
    exact (hev.hasDerivAt_iff.mpr hd).deriv
  rw [hpot_eq, hF_c2.laplacian_comp hq_c2, hF_d2, hF_d1_all (q x) hqx_pos.ne', hq_grad_sq, hq_lap,
    kellerSegelSteadyDensity_of_pos hlam]
  dsimp only [q]
  field_simp [hqx_pos.ne']
  ring

/-- Stationary chemotactic flux balance `∇ ρ_λ(x) = ρ_λ(x) • ∇ c_λ(x)` on `ℝ^2` for `λ > 0`. -/
theorem gradient_kellerSegelSteadyDensity {lam : ℝ} (hlam : 0 < lam)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ∇ (kellerSegelSteadyDensity lam) x =
      kellerSegelSteadyDensity lam x • ∇ (kellerSegelSteadyPotential lam) x := by
  let q : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ lam ^ 2 + ‖y‖ ^ 2
  have hqx_pos : 0 < q x := by dsimp only [q]; positivity
  have hq_grad : HasGradientAt q ((2 : ℝ) • x) x := by
    have hrew : q = fun y : EuclideanSpace ℝ (Fin 2) ↦ (2 : ℝ) / 2 * ‖y‖ ^ 2 + lam ^ 2 := by
      ext y; dsimp only [q]; ring
    rw [hrew]
    exact TauCeti.hasGradientAt_mul_norm_sq_add 2 (lam ^ 2) x
  have hpot_eq : kellerSegelSteadyPotential lam = (fun s : ℝ ↦ -2 * Real.log s) ∘ q := by
    ext y; simp [kellerSegelSteadyPotential_of_pos hlam, q]
  have hpot_grad : HasGradientAt (kellerSegelSteadyPotential lam)
      ((-2 * (q x)⁻¹) • ((2 : ℝ) • x)) x := by
    rw [hpot_eq]
    exact ((Real.hasDerivAt_log hqx_pos.ne').const_mul (-2)).comp_hasGradientAt hq_grad
  have hden_eq : kellerSegelSteadyDensity lam =
      (fun u : ℝ ↦ 8 * lam ^ 2 * Real.exp u) ∘ kellerSegelSteadyPotential lam := by
    ext y; exact kellerSegelSteadyDensity_eq_exp_potential hlam y
  have hden_grad : HasGradientAt (kellerSegelSteadyDensity lam)
      ((8 * lam ^ 2 * Real.exp (kellerSegelSteadyPotential lam x)) •
        ((-2 * (q x)⁻¹) • ((2 : ℝ) • x))) x := by
    rw [hden_eq]
    exact ((Real.hasDerivAt_exp _).const_mul (8 * lam ^ 2)).comp_hasGradientAt hpot_grad
  rw [hden_grad.gradient, hpot_grad.gradient, ← kellerSegelSteadyDensity_eq_exp_potential hlam x]

private lemma integral_eq_integral_toSphere_Ioi {n : ℕ} (hn : 0 < n)
    {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF : Integrable F volume) :
    ∫ x, F x =
      ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (∫ r in Ioi (0 : ℝ), r ^ (n - 1) * F (r • (θ : EuclideanSpace ℝ (Fin n))))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    ⟨⟨0, EuclideanSpace.single ⟨0, hn⟩ 1, fun h ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, hn⟩) h
      simp at h0⟩⟩
  let E := EuclideanSpace ℝ (Fin n)
  let μ : Measure E := volume
  have hmp := μ.measurePreserving_homeomorphUnitSphereProd
  rw [finrank_euclideanSpace_fin] at hmp
  let g : sphere (0 : E) 1 × Ioi (0 : ℝ) → ℝ := fun p ↦ F (p.2.1 • p.1.1)
  have hcomp : g ∘ homeomorphUnitSphereProd E = fun x : ({(0 : E)}ᶜ : Set E) ↦ F x.1 := by
    funext x
    simp only [g, Function.comp_apply, homeomorphUnitSphereProd_apply_fst_coe,
      homeomorphUnitSphereProd_apply_snd_coe]
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr x.2), one_smul]
  have hF_comap : Integrable (fun x : ({(0 : E)}ᶜ : Set E) ↦ F x.1) (μ.comap Subtype.val) := by
    change Integrable (F ∘ Subtype.val) (μ.comap Subtype.val)
    rw [← integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl]
    exact hF.integrableOn
  have hg_int : Integrable g (μ.toSphere.prod (Measure.volumeIoiPow (n - 1))) := by
    rw [← hmp.integrable_comp_emb (Homeomorph.measurableEmbedding _), hcomp]
    exact hF_comap
  calc ∫ x, F x ∂μ
      = ∫ x : ({(0 : E)}ᶜ : Set E), F x.1 ∂(μ.comap Subtype.val) := by
          rw [integral_subtype_comap (measurableSet_singleton _).compl F, restrict_compl_singleton]
    _ = ∫ p, g p ∂(μ.toSphere.prod (Measure.volumeIoiPow (n - 1))) := by
          have h := hmp.integral_comp (Homeomorph.measurableEmbedding _) g
          simpa only [Function.comp_def, ← congrFun hcomp] using h
    _ = ∫ θ : sphere (0 : E) 1,
          (∫ r : Ioi (0 : ℝ), g (θ, r) ∂(Measure.volumeIoiPow (n - 1))) ∂μ.toSphere :=
          integral_prod g hg_int
    _ = ∫ θ : sphere (0 : E) 1,
          (∫ r in Ioi (0 : ℝ), r ^ (n - 1) * F (r • (θ : E))) ∂μ.toSphere := by
          refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
          simp only [g, Measure.volumeIoiPow, ENNReal.ofReal]
          rw [integral_withDensity_eq_integral_smul
              ((measurable_subtype_coe.pow_const _).real_toNNReal),
            integral_subtype_comap measurableSet_Ioi
              fun r ↦ Real.toNNReal (r ^ (n - 1)) • F (r • (θ : E))]
          refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
          rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg hr.out.le _), smul_eq_mul]

/-- Exact critical total mass `∫_{ℝ^2} ρ_λ(x) dx = 8π` and global `L^1(ℝ^2)` integrability of
`kellerSegelSteadyDensity lam` for every `λ > 0`. -/
theorem integral_kellerSegelSteadyDensity {lam : ℝ} (hlam : 0 < lam) :
    Integrable (kellerSegelSteadyDensity lam) volume ∧
      ∫ x : EuclideanSpace ℝ (Fin 2), kellerSegelSteadyDensity lam x = 8 * Real.pi := by
  let E := EuclideanSpace ℝ (Fin 2)
  have hjap : Integrable (fun x : E ↦ ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(4 : ℝ) / 2)) volume := by
    refine integrable_rpow_neg_one_add_norm_sq ?_
    rw [finrank_euclideanSpace_fin]
    norm_num
  set m₀ : ℝ := min (lam ^ 2) 1
  have hm₀_pos : 0 < m₀ := lt_min (sq_pos_of_pos hlam) zero_lt_one
  have hcont : Continuous (kellerSegelSteadyDensity lam) := by
    rw [show kellerSegelSteadyDensity lam = fun x : E ↦ 8 * lam ^ 2 / (lam ^ 2 + ‖x‖ ^ 2) ^ 2 from
      funext (kellerSegelSteadyDensity_of_pos hlam)]
    exact continuous_const.div
      ((continuous_const.add (continuous_norm.pow 2)).pow 2)
      (fun x ↦ by positivity)
  have hint : Integrable (kellerSegelSteadyDensity lam) volume := by
    refine (hjap.const_mul (8 * lam ^ 2 / m₀ ^ 2)).mono' hcont.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (kellerSegelSteadyDensity_pos hlam x).le,
      kellerSegelSteadyDensity_of_pos hlam]
    have h1_pos : 0 < (1 : ℝ) + ‖x‖ ^ 2 := by positivity
    have hrpow : ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(4 : ℝ) / 2) = 1 / ((1 : ℝ) + ‖x‖ ^ 2) ^ 2 := by
      rw [show -(4 : ℝ) / 2 = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg h1_pos.le,
        Real.rpow_natCast, one_div]
    rw [hrpow]
    have hlow : m₀ * (1 + ‖x‖ ^ 2) ≤ lam ^ 2 + ‖x‖ ^ 2 := by
      have hm1 : m₀ ≤ lam ^ 2 := min_le_left _ _
      have hm2 : m₀ * ‖x‖ ^ 2 ≤ 1 * ‖x‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
      linarith
    have hsq_le : (m₀ * (1 + ‖x‖ ^ 2)) ^ 2 ≤ (lam ^ 2 + ‖x‖ ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hlow 2
    calc 8 * lam ^ 2 / (lam ^ 2 + ‖x‖ ^ 2) ^ 2
        ≤ 8 * lam ^ 2 / (m₀ * (1 + ‖x‖ ^ 2)) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hsq_le
      _ = 8 * lam ^ 2 / m₀ ^ 2 * (1 / (1 + ‖x‖ ^ 2) ^ 2) := by
          field_simp [hm₀_pos.ne', h1_pos.ne']
  refine ⟨hint, ?_⟩
  rw [integral_eq_integral_toSphere_Ioi (by decide : 0 < 2) hint]
  have hrad_int : ∀ θ : sphere (0 : E) 1,
      (∫ r in Ioi (0 : ℝ), r ^ (2 - 1) * kellerSegelSteadyDensity lam (r • (θ : E))) = 4 := by
    intro θ
    have hθ : ‖(θ : E)‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
    have hcongr : ∀ r ∈ Ioi (0 : ℝ),
        r ^ (2 - 1) * kellerSegelSteadyDensity lam (r • (θ : E)) =
          r * (8 * lam ^ 2 / (lam ^ 2 + r ^ 2) ^ 2) := by
      intro r hr
      rw [pow_one, kellerSegelSteadyDensity_of_pos hlam, norm_smul, Real.norm_of_nonneg hr.out.le,
        hθ, mul_one]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
    let g : ℝ → ℝ := fun r ↦ -4 * lam ^ 2 / (lam ^ 2 + r ^ 2)
    let g' : ℝ → ℝ := fun r ↦ r * (8 * lam ^ 2 / (lam ^ 2 + r ^ 2) ^ 2)
    have hderiv : ∀ r ∈ Ici (0 : ℝ), HasDerivAt g (g' r) r := by
      intro r _
      have hden_pos : 0 < lam ^ 2 + r ^ 2 := by positivity
      have hd_den : HasDerivAt (fun s : ℝ ↦ lam ^ 2 + s ^ 2) (2 * r) r := by
        simpa using ((hasDerivAt_pow 2 r).const_add (lam ^ 2))
      have hd := (hd_den.inv hden_pos.ne').const_mul (-4 * lam ^ 2)
      refine hd.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by simp [g, div_eq_mul_inv])
        |>.congr_deriv ?_
      dsimp only [g']
      field_simp [hden_pos.ne']
      ring
    have hg'_nn : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ g' r := fun r hr ↦ by
      dsimp only [g']
      have hr0 : 0 ≤ r := hr.out.le
      positivity
    have hg_top : Tendsto g atTop (𝓝 0) := by
      have hden_top : Tendsto (fun r : ℝ ↦ lam ^ 2 + r ^ 2) atTop atTop :=
        tendsto_atTop_add_const_left atTop (lam ^ 2) (tendsto_pow_atTop (by norm_num))
      have hg_eq : g = fun r : ℝ ↦ (-4 * lam ^ 2) * (lam ^ 2 + r ^ 2)⁻¹ := by
        ext r; dsimp only [g]; ring
      rw [hg_eq, ← mul_zero (-4 * lam ^ 2)]
      exact (tendsto_inv_atTop_zero.comp hden_top).const_mul (-4 * lam ^ 2)
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hg'_nn hg_top]
    dsimp only [g]
    have hlam2 : lam ^ 2 ≠ 0 := (sq_pos_of_pos hlam).ne'
    field_simp [hlam2]
    ring
  simp_rw [hrad_int]
  rw [integral_const, smul_eq_mul, Measure.real_def, Measure.toSphere_apply_univ,
    finrank_euclideanSpace_fin, EuclideanSpace.volume_ball]
  simp only [Fintype.card_fin, Nat.cast_ofNat, one_pow, ENNReal.ofReal_one, one_mul]
  have hgamma2 : Real.Gamma ((2 : ℝ) / 2 + 1) = 1 := by
    rw [show (2 : ℝ) / 2 + 1 = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one,
      mul_one]
  rw [hgamma2, Real.sq_sqrt Real.pi_pos.le, div_one,
    show ((2 : ℝ≥0∞) * ENNReal.ofReal Real.pi).toReal = 2 * Real.pi by
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_ofReal Real.pi_pos.le]]
  ring

example : ∃ lam : ℝ, 0 < lam ∧
    (∀ x : EuclideanSpace ℝ (Fin 2),
      0 < kellerSegelSteadyDensity lam x ∧
      -Δ (kellerSegelSteadyPotential lam) x = kellerSegelSteadyDensity lam x ∧
      ∇ (kellerSegelSteadyDensity lam) x =
        kellerSegelSteadyDensity lam x • ∇ (kellerSegelSteadyPotential lam) x) ∧
    Integrable (kellerSegelSteadyDensity lam) volume ∧
    ∫ x : EuclideanSpace ℝ (Fin 2), kellerSegelSteadyDensity lam x = 8 * Real.pi :=
  ⟨1, one_pos, fun x ↦ ⟨kellerSegelSteadyDensity_pos one_pos x,
    neg_laplacian_kellerSegelSteadyPotential one_pos x,
    gradient_kellerSegelSteadyDensity one_pos x⟩,
    integral_kellerSegelSteadyDensity one_pos⟩

/-! ### 3. Blanchet–Dolbeault–Perthame Subcritical Global Existence and Maximal Upgrade -/

/-- **Blanchet–Dolbeault–Perthame Subcritical `M < 8π` Global Free-Energy Solution**
(A. Blanchet, J. Dolbeault, and B. Perthame, *Two-dimensional Keller-Segel model: Optimal critical
mass and qualitative properties of the solutions*, *Electron. J. Differential Equations* **2006**
(2006), no. 44, 1–32, Theorem 1.1, p. 3). -/
megatheorem blanchet_dolbeault_perthame_subcritical_global
    {ρ₀ : EuclideanSpace ℝ (Fin 2) → ℝ} (hρ₀_int : Integrable ρ₀ volume)
    (hρ₀_nn : 0 ≤ᵐ[volume] ρ₀)
    (hρ₀_mass : ∫ x : EuclideanSpace ℝ (Fin 2), ρ₀ x < 8 * Real.pi)
    (hρ₀_mom : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2 * ρ₀ x) volume)
    (hρ₀_ent : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ρ₀ x * Real.log (ρ₀ x)) volume) :
    ∃ ρ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ,
      IsNonnegTwoDPKSMildSolutionUpTo ρ₀ ⊤ ρ ∧
      (∀ t : ℝ, 0 ≤ t →
        ∫ x : EuclideanSpace ℝ (Fin 2), ρ t x = ∫ x : EuclideanSpace ℝ (Fin 2), ρ₀ x) ∧
      (∀ t : ℝ, 0 ≤ t →
        Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2 * ρ t x) volume ∧
        kellerSegelSecondMoment (ρ t) =
          kellerSegelSecondMoment ρ₀ +
            kellerSegelVirialRate (∫ x : EuclideanSpace ℝ (Fin 2), ρ₀ x) * t ∧
        kellerSegelFreeEnergy (ρ t) ≤ kellerSegelFreeEnergy ρ₀)

/-- **Maximal Kato-Class Uniqueness Upgrade of Blanchet–Dolbeault–Perthame (`M < 8π`)**:
combining `blanchet_dolbeault_perthame_subcritical_global` with Dongyi Wei's dichotomy
`wei_twod_pks_dichotomy` promotes the global nonnegative mild solution to the unique maximal
nonnegative mild solution `IsMaximalTwoDPKSMildSolution ρ₀ ⊤ ρ`. -/
@[megatheorem_corollary]
theorem blanchet_dolbeault_perthame_subcritical_maximal
    {ρ₀ : EuclideanSpace ℝ (Fin 2) → ℝ} (hρ₀_int : Integrable ρ₀ volume)
    (hρ₀_nn : 0 ≤ᵐ[volume] ρ₀)
    (hρ₀_mass : ∫ x : EuclideanSpace ℝ (Fin 2), ρ₀ x < 8 * Real.pi)
    (hρ₀_mom : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2 * ρ₀ x) volume)
    (hρ₀_ent : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ρ₀ x * Real.log (ρ₀ x)) volume) :
    ∃ ρ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ,
      IsMaximalTwoDPKSMildSolution ρ₀ ⊤ ρ ∧
      (∀ t : ℝ, 0 ≤ t →
        ∫ x : EuclideanSpace ℝ (Fin 2), ρ t x = ∫ x : EuclideanSpace ℝ (Fin 2), ρ₀ x) ∧
      (∀ t : ℝ, 0 ≤ t →
        Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2 * ρ t x) volume ∧
        kellerSegelSecondMoment (ρ t) =
          kellerSegelSecondMoment ρ₀ +
            kellerSegelVirialRate (∫ x : EuclideanSpace ℝ (Fin 2), ρ₀ x) * t ∧
        kellerSegelFreeEnergy (ρ t) ≤ kellerSegelFreeEnergy ρ₀) := by
  obtain ⟨ρ, hsol, hmass, hfe⟩ :=
    blanchet_dolbeault_perthame_subcritical_global hρ₀_int hρ₀_nn hρ₀_mass hρ₀_mom hρ₀_ent
  obtain ⟨T_star, n, hn_max, hglob, _⟩ :=
    PaperLib.PatlakKellerSegel.wei_twod_pks_dichotomy hρ₀_int hρ₀_nn
  have hT : T_star = ⊤ := hglob.mpr hρ₀_mass.le
  rw [hT] at hn_max
  refine ⟨ρ, ⟨hsol, fun T' n' hn' ↦ ⟨le_top, fun t ht0 ht' ↦ ?_⟩⟩, hmass, hfe⟩
  have h1 : n' t =ᵐ[volume] n t := (hn_max.2 T' n' hn').2 t ht0 ht'
  have h2 : ρ t =ᵐ[volume] n t := (hn_max.2 ⊤ ρ hsol).2 t ht0 ENNReal.ofReal_lt_top
  exact h1.trans h2.symm

example :
    let ρ₀ : EuclideanSpace ℝ (Fin 2) → ℝ := (ball 0 1).indicator (fun _ ↦ (1 : ℝ))
    ρ₀ 0 = 1 ∧
    Integrable ρ₀ volume ∧
    (0 ≤ᵐ[volume] ρ₀) ∧
    (∫ x : EuclideanSpace ℝ (Fin 2), ρ₀ x) < 8 * Real.pi ∧
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2 * ρ₀ x) volume ∧
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ρ₀ x * Real.log (ρ₀ x)) volume := by
  let ρ₀ : EuclideanSpace ℝ (Fin 2) → ℝ := (ball 0 1).indicator (fun _ ↦ (1 : ℝ))
  have h0 : ρ₀ 0 = 1 := by simp [ρ₀]
  have hint : Integrable ρ₀ volume :=
    (integrableOn_const (hs := measure_ball_lt_top.ne)).integrable_indicator measurableSet_ball
  have hnn : 0 ≤ᵐ[volume] ρ₀ := ae_of_all _ fun x ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) x
  have hmass : ∫ x : EuclideanSpace ℝ (Fin 2), ρ₀ x < 8 * Real.pi := by
    have hvol : ∫ x : EuclideanSpace ℝ (Fin 2), ρ₀ x = Real.pi := by
      rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, mul_one,
        Measure.real_def, EuclideanSpace.volume_ball]
      simp only [Fintype.card_fin, Nat.cast_ofNat, one_pow, ENNReal.ofReal_one, one_mul]
      have hgamma2 : Real.Gamma ((2 : ℝ) / 2 + 1) = 1 := by
        rw [show (2 : ℝ) / 2 + 1 = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero,
          Real.Gamma_one, mul_one]
      rw [hgamma2, Real.sq_sqrt Real.pi_pos.le, div_one, ENNReal.toReal_ofReal Real.pi_pos.le]
    rw [hvol]
    linarith [Real.pi_pos]
  have hmom : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2 * ρ₀ x) volume := by
    have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2 * ρ₀ x) =
        (ball 0 1).indicator (fun x ↦ ‖x‖ ^ 2) := by
      ext x
      by_cases hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 <;> simp [ρ₀, hx]
    rw [heq]
    refine IntegrableOn.integrable_indicator ?_ measurableSet_ball
    exact ((continuous_norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
  have hent : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ρ₀ x * Real.log (ρ₀ x)) volume := by
    have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ ρ₀ x * Real.log (ρ₀ x)) = 0 := by
      ext x
      by_cases hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 <;> simp [ρ₀, hx]
    rw [heq]
    exact integrable_zero _ _ _
  exact ⟨h0, hint, hnn, hmass, hmom, hent⟩

end PaperLib.Analysis.PDE.PatlakKellerSegel

end
