/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.PeriodicBox.Convolution
public import PaperLib.Analysis.Sobolev.PeriodicBox.LittlewoodPaley

import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# `Lᵖ`–`Lᵠ` Periodic Littlewood–Paley Bernstein Inequalities (`1 ≤ p ≤ q ≤ ∞`)

This module combines `PeriodicBox.LittlewoodPaley` and `PeriodicBox.Convolution` to establish
the full `Lᵖ`–`Lᵠ` Bernstein inequalities (`1 ≤ p ≤ q ≤ ∞`, `σ : ℝ`) on periodic boxes
`boxDomain 0 L` under standard Lean axioms.

## Main definitions

* `PaperLib.PeriodicBox.enlargedRadialCutoff`: smooth compactly supported radial annulus cutoff
  equal to `1` on `φ.rIn / 2 ≤ ‖ξ‖ ≤ φ.rOut` and vanishing for `‖ξ‖ ≤ φ.rIn / 4` or
  `2 * φ.rOut ≤ ‖ξ‖`.
* `PaperLib.PeriodicBox.lpPowerSchwartz`: smooth compactly supported Schwartz multiplier equal to
  `‖ξ‖^σ` on the dilated annulus `φ.rIn / 2 ≤ ‖ξ‖ ≤ φ.rOut`.
* `PaperLib.PeriodicBox.lpSymbolKernel`: Schwartz convolution kernel
  `𝓕⁻¹ (η ↦ lpPowerSchwartz d φ σ (2π η))` representing `(-Δ)^{σ/2}` on dyadic blocks.

## Main results

* `PaperLib.PeriodicBox.contDiff_eval_of_coeff_eq_zero`,
  `PaperLib.PeriodicBox.boxFourierCoeff_eval_of_coeff_eq_zero`,
  `PaperLib.PeriodicBox.exists_modeBox_lpBlock`,
  `PaperLib.PeriodicBox.contDiff_eval_lpBlock`,
  `PaperLib.PeriodicBox.contDiff_eval_fracLaplacian_lpBlock`: finite Fourier support, `C^∞`
  spatial synthesis, and exact Fourier coefficients for dyadic Littlewood–Paley blocks.
* `PaperLib.PeriodicBox.eval_fracLaplacian_lpBlock_eq_boxConv`,
  `PaperLib.PeriodicBox.eval_fracLaplacianL2_lpBlock_eq_boxConv`: pointwise periodic convolution
  representation of `(-Δ)^{σ/2}` on Littlewood–Paley blocks.
* `PaperLib.PeriodicBox.bernstein_eLpNorm_fracLaplacian_le_uniform`,
  `PaperLib.PeriodicBox.bernstein_eLpNorm_fracLaplacian_le`,
  `PaperLib.PeriodicBox.bernstein_eLpNorm_lpBlock_le`,
  `PaperLib.PeriodicBox.bernstein_eLpNorm_fracLaplacianL2_le`,
  `PaperLib.PeriodicBox.bernstein_eLpNorm_toL2_fracLaplacianL2_le`: full uniform `Lᵖ`–`Lᵠ`
  Bernstein upper bounds (`1 ≤ p ≤ q ≤ ∞`, `σ : ℝ`) and `fracLaplacianL2`/`toL2` specializations.
* `PaperLib.PeriodicBox.le_bernstein_eLpNorm_fracLaplacian`,
  `PaperLib.PeriodicBox.le_bernstein_eLpNorm_fracLaplacianL2`,
  `PaperLib.PeriodicBox.eLpNorm_eval_two_eq_norm_lpBlock`,
  `PaperLib.PeriodicBox.bernstein_eLpNorm_fracLaplacianL2_two_le`: lower `L^q` Bernstein bounds
  (`p = q`), `L²` norm identification, and `L²`–`Lᵠ` specialization.

## References

* H. Bahouri, J.-Y. Chemin, and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Grundlehren der mathematischen Wissenschaften **343**, Springer, 2011,
  `doi:10.1007/978-3-642-16830-7`.
* J. Duoandikoetxea, *Fourier Analysis*, Graduate Studies in Mathematics **29**, American
  Mathematical Society, 2000, `doi:10.1090/gsm/029`.
* L. Grafakos, *Modern Fourier Analysis*, 3rd ed., Graduate Texts in Mathematics **250**, Springer,
  2014, `doi:10.1007/978-1-4939-1230-8`.
* E. M. Stein and G. Weiss, *Introduction to Fourier Analysis on Euclidean Spaces*, Princeton
  University Press, 1972, `doi:10.1515/9781400883899`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory PeriodicBox
open scoped ContDiff ENNReal FourierTransform InnerProductSpace RealInnerProductSpace SchwartzMap

namespace PaperLib.PeriodicBox

/-! ### 1. Smooth Radial Frequency Symbols and Convolution Representation -/

section RadialSymbolAndConvolution

variable {d : ℕ}

private theorem integrableOn_boxDomain_of_continuous (L : Fin d → ℝ) {F : (Fin d → ℝ) → ℂ}
    (hF : Continuous F) : Integrable F (volume.restrict (boxDomain 0 L)) :=
  (hF.continuousOn.integrableOn_compact (isCompact_univ_pi fun _ ↦ isCompact_Icc)).mono_set
    fun _ hx _ _ ↦ ⟨(mem_boxDomain.1 hx _).1.le, (mem_boxDomain.1 hx _).2.le⟩

private def boxToTorus0 (L : Fin d → ℝ) (x : Fin d → ℝ) : UnitAddTorus (Fin d) :=
  fun j ↦ ((x j / L j : ℝ) : UnitAddCircle)

private def torusToBox0 (L : Fin d → ℝ) (z : UnitAddTorus (Fin d)) : Fin d → ℝ :=
  fun j ↦ L j * (AddCircle.equivIoc (1 : ℝ) 0 (z j) : ℝ)

private theorem boxToTorus0_torusToBox0 {L : Fin d → ℝ} (hL : ∀ j, 0 < L j)
    (z : UnitAddTorus (Fin d)) : boxToTorus0 L (torusToBox0 L z) = z := by
  ext j
  simp only [boxToTorus0, torusToBox0, mul_div_cancel_left₀ _ (hL j).ne']
  exact AddCircle.coe_equivIoc

private theorem apply_torusToBox0_boxToTorus0_of_periodic {E : Type*} {L : Fin d → ℝ}
    (hL : ∀ j, 0 < L j) {g : (Fin d → ℝ) → E}
    (hg : ∀ z (m : Fin d → ℤ), g (fun i ↦ z i + (m i : ℝ) * L i) = g z) (x : Fin d → ℝ) :
    g (torusToBox0 L (boxToTorus0 L x)) = g x := by
  let y := torusToBox0 L (boxToTorus0 L x)
  obtain ⟨m, hm⟩ := TauCeti.UnitAddTorus.coe_eq_coe_iff.1
    (boxToTorus0_torusToBox0 hL (boxToTorus0 L x))
  conv_rhs => rw [show x = fun j ↦ y j + (m j : ℝ) * L j from funext fun j ↦ by
    have hmj := congrFun hm j
    simp only [Pi.add_apply] at hmj
    rw [← div_mul_cancel₀ (x j) (hL j).ne', hmj, _root_.add_mul, div_mul_cancel₀ _ (hL j).ne'],
    hg y m]

private theorem exists_norm_le_of_continuous_periodic {L : Fin d → ℝ} (hL : ∀ i, 0 < L i)
    {K : (Fin d → ℝ) → ℂ} (hK_cont : Continuous K)
    (hK_per : ∀ z (m : Fin d → ℤ), K (fun i ↦ z i + (m i : ℝ) * L i) = K z) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : Fin d → ℝ, ‖K z‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_univ_pi fun _ ↦ isCompact_Icc).exists_bound_of_continuousOn
    (s := Set.univ.pi fun i ↦ Set.Icc (0 : ℝ) (L i)) hK_cont.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun z ↦ ?_⟩
  rw [← apply_torusToBox0_boxToTorus0_of_periodic hL hK_per z]
  refine (hM _ fun i _ ↦ ?_).trans (le_max_left _ _)
  have hIoc := (AddCircle.equivIoc (1 : ℝ) 0 (boxToTorus0 L z i)).2
  simp only [Set.mem_Ioc, zero_add] at hIoc
  exact ⟨mul_nonneg (hL i).le hIoc.1.le, mul_le_of_le_one_right (hL i).le hIoc.2⟩

/-- Smooth compactly supported radial annulus cutoff equal to `1` on
`φ.rIn / 2 ≤ ‖ξ‖ ≤ φ.rOut` and vanishing for `‖ξ‖ ≤ φ.rIn / 4` or `2 * φ.rOut ≤ ‖ξ‖`. -/
def enlargedRadialCutoff (d : ℕ) (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    (ξ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (⟨φ.rOut ^ 2, (2 * φ.rOut) ^ 2, pow_pos φ.rOut_pos 2, by nlinarith [φ.rOut_pos]⟩ :
      ContDiffBump (0 : ℝ)) (‖ξ‖ ^ 2) -
    (⟨(φ.rIn / 4) ^ 2, (φ.rIn / 2) ^ 2, pow_pos (div_pos φ.rIn_pos (by norm_num)) 2,
      by nlinarith [φ.rIn_pos]⟩ : ContDiffBump (0 : ℝ)) (‖ξ‖ ^ 2)

/-- Unfolding formula for `enlargedRadialCutoff` as a difference of two radial `ContDiffBump`
functions composed with `‖·‖ ^ 2`. -/
theorem enlargedRadialCutoff_def (d : ℕ) (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    (ξ : EuclideanSpace ℝ (Fin d)) :
    enlargedRadialCutoff d φ ξ =
      (⟨φ.rOut ^ 2, (2 * φ.rOut) ^ 2, pow_pos φ.rOut_pos 2, by nlinarith [φ.rOut_pos]⟩ :
        ContDiffBump (0 : ℝ)) (‖ξ‖ ^ 2) -
      (⟨(φ.rIn / 4) ^ 2, (φ.rIn / 2) ^ 2, pow_pos (div_pos φ.rIn_pos (by norm_num)) 2,
        by nlinarith [φ.rIn_pos]⟩ : ContDiffBump (0 : ℝ)) (‖ξ‖ ^ 2) := by rfl

/-- The enlarged radial annulus cutoff `enlargedRadialCutoff d φ` is `C^∞` on `ℝᵈ`. -/
@[fun_prop]
theorem contDiff_enlargedRadialCutoff (d : ℕ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) :
    ContDiff ℝ ∞ (enlargedRadialCutoff d φ) :=
  ((ContDiffBump.contDiff _).comp (contDiff_norm_sq ℝ)).sub
    ((ContDiffBump.contDiff _).comp (contDiff_norm_sq ℝ))

private theorem bump_sq_one {a b x : ℝ} (ha : 0 < a) (hab : a < b) (hxa : x ^ 2 ≤ a) :
    (⟨a, b, ha, hab⟩ : ContDiffBump (0 : ℝ)) (x ^ 2) = 1 :=
  ContDiffBump.one_of_mem_closedBall _ (Metric.mem_closedBall.2 <| by
    simpa [dist_zero_right, Real.norm_of_nonneg (sq_nonneg x)] using hxa)

private theorem bump_sq_zero {a b x : ℝ} (ha : 0 < a) (hab : a < b) (hbx : b ≤ x ^ 2) :
    (⟨a, b, ha, hab⟩ : ContDiffBump (0 : ℝ)) (x ^ 2) = 0 :=
  ContDiffBump.zero_of_le_dist _ <| by
    simpa [dist_zero_right, Real.norm_of_nonneg (sq_nonneg x)] using hbx

/-- `enlargedRadialCutoff d φ` equals `1` on the dilated annulus `φ.rIn / 2 ≤ ‖ξ‖ ≤ φ.rOut`. -/
theorem enlargedRadialCutoff_eq_one {φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))}
    {ξ : EuclideanSpace ℝ (Fin d)} (h1 : φ.rIn / 2 ≤ ‖ξ‖) (h2 : ‖ξ‖ ≤ φ.rOut) :
    enlargedRadialCutoff d φ ξ = 1 := by
  rw [enlargedRadialCutoff_def, bump_sq_one _ _ (pow_le_pow_left₀ (norm_nonneg _) h2 2),
    bump_sq_zero _ _ (pow_le_pow_left₀ (half_pos φ.rIn_pos).le h1 2), sub_zero]

/-- `enlargedRadialCutoff d φ` vanishes inside the inner ball `‖ξ‖ ≤ φ.rIn / 4`. -/
theorem enlargedRadialCutoff_eq_zero_of_norm_le {φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))}
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ‖ξ‖ ≤ φ.rIn / 4) :
    enlargedRadialCutoff d φ ξ = 0 := by
  rw [enlargedRadialCutoff_def, bump_sq_one _ _ (pow_le_pow_left₀ (norm_nonneg _)
      (hξ.trans (by linarith [φ.rIn_lt_rOut, φ.rIn_pos])) 2),
    bump_sq_one _ _ (pow_le_pow_left₀ (norm_nonneg _) hξ 2), sub_self]

/-- `enlargedRadialCutoff d φ` vanishes outside the outer ball `2 * φ.rOut ≤ ‖ξ‖`. -/
theorem enlargedRadialCutoff_eq_zero_of_le_norm {φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))}
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : 2 * φ.rOut ≤ ‖ξ‖) :
    enlargedRadialCutoff d φ ξ = 0 := by
  rw [enlargedRadialCutoff_def, bump_sq_zero _ _ (pow_le_pow_left₀ (mul_pos two_pos φ.rOut_pos).le
      hξ 2), bump_sq_zero _ _ (pow_le_pow_left₀ (half_pos φ.rIn_pos).le
      ((by linarith [φ.rIn_lt_rOut, φ.rIn_pos] : φ.rIn / 2 ≤ 2 * φ.rOut).trans hξ) 2), sub_self]

/-- `enlargedRadialCutoff d φ` has compact support (contained in `closedBall 0 (2 * φ.rOut)`). -/
theorem hasCompactSupport_enlargedRadialCutoff (d : ℕ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) :
    HasCompactSupport (enlargedRadialCutoff d φ) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (2 * φ.rOut))
    fun _ hξ ↦ enlargedRadialCutoff_eq_zero_of_le_norm
      (not_le.1 (by simpa [Metric.mem_closedBall, dist_zero_right] using hξ)).le

private def lpPowerFun (d : ℕ) (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (σ : ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) : ℂ :=
  (enlargedRadialCutoff d φ ξ : ℂ) * (((‖ξ‖ ^ 2) ^ (σ / 2) : ℝ) : ℂ)

private theorem contDiff_lpPowerFun (d : ℕ) (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    (σ : ℝ) : ContDiff ℝ ∞ (lpPowerFun d φ σ) := by
  rw [contDiff_iff_contDiffAt]
  intro ξ
  rcases lt_or_ge ‖ξ‖ (φ.rIn / 4) with hξ | hξ
  · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hξ] with y hy
    simp [lpPowerFun, enlargedRadialCutoff_eq_zero_of_norm_le hy.le]
  · exact (Complex.ofRealCLM.contDiff.contDiffAt.comp _ (contDiff_enlargedRadialCutoff d
      φ).contDiffAt).mul (Complex.ofRealCLM.contDiff.contDiffAt.comp _
        ((contDiff_norm_sq ℝ).contDiffAt.rpow_const_of_ne
          (pow_pos ((div_pos φ.rIn_pos (by norm_num)).trans_le hξ) 2).ne'))

/-- Smooth compactly supported radial Schwartz multiplier equal to `‖ξ‖^σ` on the dilated
annulus `φ.rIn / 2 ≤ ‖ξ‖ ≤ φ.rOut`. -/
def lpPowerSchwartz (d : ℕ) (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (σ : ℝ) :
    𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  HasCompactSupport.toSchwartzMap
    (HasCompactSupport.intro (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (2 * φ.rOut))
      fun _ hξ ↦ by simp [lpPowerFun, enlargedRadialCutoff_eq_zero_of_le_norm
        (not_le.1 (by simpa [Metric.mem_closedBall, dist_zero_right] using hξ)).le])
    (contDiff_lpPowerFun d φ σ)

/-- Pointwise evaluation of the smooth radial Schwartz multiplier `lpPowerSchwartz`. -/
@[simp] theorem lpPowerSchwartz_apply (d : ℕ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (σ : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    lpPowerSchwartz d φ σ ξ =
      (enlargedRadialCutoff d φ ξ : ℂ) * (((‖ξ‖ ^ 2) ^ (σ / 2) : ℝ) : ℂ) :=
  HasCompactSupport.toSchwartzMap_toFun _ _ _

/-- Schwartz convolution kernel `𝓕⁻¹ (ξ ↦ lpPowerSchwartz d φ σ (2π ξ))` representing `Λ^σ`
on frequency-localized Littlewood–Paley blocks. -/
def lpSymbolKernel (d : ℕ) (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (σ : ℝ) :
    𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  𝓕⁻ (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x : EuclideanSpace ℝ (Fin d) ↦ (2 * Real.pi) • x
      invFun := fun x : EuclideanSpace ℝ (Fin d) ↦ (2 * Real.pi)⁻¹ • x
      map_add' := fun _ _ ↦ smul_add _ _ _
      map_smul' := fun _ _ ↦ smul_comm _ _ _
      left_inv := fun _ ↦ inv_smul_smul₀ (by positivity) _
      right_inv := fun _ ↦ smul_inv_smul₀ (by positivity) _ }) (lpPowerSchwartz d φ σ))

/-- Unfolding formula for `lpSymbolKernel` as the inverse Fourier transform of the `2π`-rescaled
multiplier `lpPowerSchwartz`. -/
theorem lpSymbolKernel_def (d : ℕ) (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (σ : ℝ) :
    lpSymbolKernel d φ σ = 𝓕⁻ (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (LinearEquiv.toContinuousLinearEquiv
        { toFun := fun x : EuclideanSpace ℝ (Fin d) ↦ (2 * Real.pi) • x
          invFun := fun x : EuclideanSpace ℝ (Fin d) ↦ (2 * Real.pi)⁻¹ • x
          map_add' := fun _ _ ↦ smul_add _ _ _
          map_smul' := fun _ _ ↦ smul_comm _ _ _
          left_inv := fun _ ↦ inv_smul_smul₀ (by positivity) _
          right_inv := fun _ ↦ smul_inv_smul₀ (by positivity) _ })
      (lpPowerSchwartz d φ σ)) := by rfl

/-- The Fourier transform of `lpSymbolKernel d φ σ` recovers `lpPowerSchwartz d φ σ (2π • η)`. -/
@[simp] theorem fourier_lpSymbolKernel (d : ℕ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (σ : ℝ) (η : EuclideanSpace ℝ (Fin d)) :
    𝓕 (lpSymbolKernel d φ σ : EuclideanSpace ℝ (Fin d) → ℂ) η =
      lpPowerSchwartz d φ σ ((2 * Real.pi) • η) := by
  rw [lpSymbolKernel_def, ← SchwartzMap.fourier_coe, FourierTransform.fourier_fourierInv_eq]
  rfl

private theorem contDiff_boxChar0 (L : Fin d → ℝ) (k : Fin d → ℤ) {M : WithTop ℕ∞} :
    ContDiff ℝ M (boxChar 0 L k) := by
  rw [show boxChar 0 L k = fun x ↦ Complex.exp (Complex.I * (Complex.ofRealCLM <|
      ∑ j : Fin d, freq (fun i ↦ L i - (0 : Fin d → ℝ) i) k j *
        (x j - (0 : Fin d → ℝ) j))) from funext fun _ ↦ by
      rw [boxChar_def, Complex.ofRealCLM_apply]]
  exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp <| ContDiff.sum fun j _ ↦
    contDiff_const.mul ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin d)
      (φ := fun _ ↦ ℝ) j).contDiff.sub contDiff_const))).cexp

/-- Any field with finitely supported Fourier coefficients has `C^∞` spatial synthesis
`eval 0 L u` for every regularity order `s : ℝ`. -/
@[fun_prop]
theorem contDiff_eval_of_coeff_eq_zero {L : Fin d → ℝ} {s : ℝ} {S : Finset (Fin d → ℤ)}
    {u : PeriodicBoxSobolev (fun j ↦ L j - (0 : Fin d → ℝ) j) s}
    (hu : ∀ k ∉ S, u.coeff k = 0) {M : WithTop ℕ∞} : ContDiff ℝ M (eval 0 L u) := by
  rw [show eval 0 L u = fun x ↦ ∑ k ∈ S, u.coeff k * boxChar 0 L k x from funext fun x ↦ by
    rw [eval_def, tsum_eq_sum fun k hk ↦ by simp [hu k hk]]]
  exact ContDiff.sum fun k _ ↦ contDiff_const.mul (contDiff_boxChar0 L k)

/-- Exact box Fourier coefficients for any field with finitely supported Fourier series. -/
theorem boxFourierCoeff_eval_of_coeff_eq_zero {L : Fin d → ℝ} (hL : ∀ i, 0 < L i) {s : ℝ}
    {S : Finset (Fin d → ℤ)} {u : PeriodicBoxSobolev (fun j ↦ L j - (0 : Fin d → ℝ) j) s}
    (hu : ∀ k ∉ S, u.coeff k = 0) (k : Fin d → ℤ) :
    boxFourierCoeff 0 L (eval 0 L u) k = u.coeff k := by
  have : IsFiniteMeasure (volume.restrict (boxDomain 0 L)) := isFiniteMeasure_boxDomain hL
  let f : (Fin d → ℤ) → (Fin d → ℝ) → ℂ := fun m x ↦
    u.coeff m * boxChar 0 L m x * starRingEnd ℂ (boxChar 0 L k x)
  have hterm (m : Fin d → ℤ) : ((boxVol (fun i ↦ L i - (0 : Fin d → ℝ) i) : ℝ) : ℂ)⁻¹ *
      ∫ x in boxDomain 0 L, f m x = if k = m then u.coeff k else 0 := by
    have hmul : ∫ x in boxDomain 0 L, f m x = u.coeff m *
        ∫ x in boxDomain 0 L, boxChar 0 L m x * starRingEnd ℂ (boxChar 0 L k x) := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only [f]; ring)
    rw [hmul, mul_left_comm, ← boxFourierCoeff_def,
      boxFourierCoeff_boxChar (0 : Fin d → ℝ) L (fun j ↦ by simpa using hL j) m k]
    by_cases hkm : k = m <;> simp [hkm]
  rw [boxFourierCoeff_def, show (fun x ↦ eval 0 L u x * starRingEnd ℂ (boxChar 0 L k x)) =
      fun x ↦ ∑ m ∈ S, f m x from funext fun x ↦ by
        rw [eval_def, tsum_eq_sum fun m hm ↦ by simp [hu m hm], Finset.sum_mul],
    integral_finsetSum (f := f) S fun m _ ↦ integrableOn_boxDomain_of_continuous L
      ((continuous_const.mul (continuous_boxChar 0 L m)).mul
        (Complex.continuous_conj.comp (continuous_boxChar 0 L k))),
    Finset.mul_sum, Finset.sum_congr rfl fun m _ ↦ hterm m]
  by_cases hk : k ∈ S
  · rw [Finset.sum_eq_single k (fun m _ hm ↦ by simp [Ne.symm hm]) (fun h ↦ absurd hk h)]
    simp
  · rw [Finset.sum_eq_zero fun m hm ↦ by simp [show k ≠ m from fun h ↦ hk (h ▸ hm)], hu k hk]

/-- Every dyadic block `lpBlock L s φ j u` has Fourier support inside a finite `modeBox d N`. -/
theorem exists_modeBox_lpBlock (L : Fin d → ℝ) (s : ℝ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (j : ℤ) (u : PeriodicBoxSobolev L s) :
    ∃ N : ℕ, ∀ k ∉ modeBox d N, (lpBlock L s φ j u).coeff k = 0 := by
  let M : ℕ := Nat.ceil (maxLen L * ((2 : ℝ) ^ j * φ.rOut) / (2 * Real.pi)) + 1
  refine ⟨2 * M, fun k hk ↦ ?_⟩
  by_contra hne
  have hlt := lt_of_not_ge fun hge ↦ hne (lpBlock_coeff_eq_zero_of_le_norm L s φ hge u)
  apply hk
  rw [mem_modeBox]
  intro i
  have hpi : 0 < 2 * Real.pi := by positivity
  have hLi : 0 < safeLen (L i) := safeLen_pos (L i)
  have h1 : 2 * Real.pi * |(k i : ℝ)| / safeLen (L i) < (2 : ℝ) ^ j * φ.rOut := by
    have hfi := PiLp.norm_apply_le (freqVec L k) i
    simp only [Real.norm_eq_abs, freqVec_apply, freq_def, abs_div, abs_mul,
      abs_of_pos (two_pos : (0 : ℝ) < 2), abs_of_pos Real.pi_pos, abs_of_pos hLi] at hfi
    linarith
  have h2 : |(k i : ℝ)| < safeLen (L i) * ((2 : ℝ) ^ j * φ.rOut) / (2 * Real.pi) := by
    rw [lt_div_iff₀ hpi]
    rw [div_lt_iff₀ hLi] at h1
    linarith
  have h3 : |(k i : ℝ)| ≤ (M : ℝ) := h2.le.trans <| (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_maxLen L i) (mul_nonneg (zpow_nonneg zero_le_two _)
      φ.rOut_pos.le)) hpi.le).trans ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _))
  rw [Nat.mul_div_right _ two_pos]
  exact_mod_cast h3

/-- Spatial synthesis `eval 0 L (lpBlock ... u)` of a dyadic Littlewood–Paley block is `C^∞` on
`ℝᵈ` for every regularity order `s : ℝ`. -/
@[fun_prop]
theorem contDiff_eval_lpBlock (L : Fin d → ℝ) (s : ℝ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (j : ℤ)
    (u : PeriodicBoxSobolev (fun i ↦ L i - (0 : Fin d → ℝ) i) s) {M : WithTop ℕ∞} :
    ContDiff ℝ M (eval 0 L (lpBlock (fun i ↦ L i - (0 : Fin d → ℝ) i) s φ j u)) :=
  let ⟨_, hN⟩ := exists_modeBox_lpBlock _ s φ j u; contDiff_eval_of_coeff_eq_zero hN

/-- Spatial synthesis `eval 0 L (fracLaplacian ... (lpBlock ... u))` is `C^∞` on `ℝᵈ` for every
regularity order `s` and fractional order `σ`. -/
@[fun_prop]
theorem contDiff_eval_fracLaplacian_lpBlock (L : Fin d → ℝ) (s σ : ℝ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (j : ℤ)
    (u : PeriodicBoxSobolev (fun i ↦ L i - (0 : Fin d → ℝ) i) s) {M : WithTop ℕ∞} :
    ContDiff ℝ M (eval 0 L (fracLaplacian (fun i ↦ L i - (0 : Fin d → ℝ) i) s σ
      (lpBlock (fun i ↦ L i - (0 : Fin d → ℝ) i) s φ j u))) :=
  let ⟨N, hN⟩ := exists_modeBox_lpBlock (fun i ↦ L i - (0 : Fin d → ℝ) i) s φ j u
  contDiff_eval_of_coeff_eq_zero (S := modeBox d N) fun k hk ↦ by
    rw [fracLaplacian_coeff, hN k hk, MulZeroClass.mul_zero]

private theorem eq_of_boxFourierCoeff_eq_of_continuous_periodic {L : Fin d → ℝ}
    (hL : ∀ i, 0 < L i) {F₁ F₂ : (Fin d → ℝ) → ℂ} (h1c : Continuous F₁) (h2c : Continuous F₂)
    (h1p : ∀ z (m : Fin d → ℤ), F₁ (fun i ↦ z i + (m i : ℝ) * L i) = F₁ z)
    (h2p : ∀ z (m : Fin d → ℤ), F₂ (fun i ↦ z i + (m i : ℝ) * L i) = F₂ z)
    (hfc : ∀ k, boxFourierCoeff 0 L F₁ k = boxFourierCoeff 0 L F₂ k) (x : Fin d → ℝ) :
    F₁ x = F₂ x := by
  -- Step 1: Identify `F₁` and `F₂` in `L²(boxDomain 0 L)` from equality of all Fourier modes.
  let μ := volume.restrict (boxDomain 0 L)
  have : IsFiniteMeasure μ := isFiniteMeasure_boxDomain hL
  obtain ⟨M₁, _, hM₁⟩ := exists_norm_le_of_continuous_periodic hL h1c h1p
  obtain ⟨M₂, _, hM₂⟩ := exists_norm_le_of_continuous_periodic hL h2c h2p
  have hm₁ : MemLp F₁ 2 μ := MemLp.of_bound h1c.aestronglyMeasurable M₁ (Eventually.of_forall hM₁)
  have hm₂ : MemLp F₂ 2 μ := MemLp.of_bound h2c.aestronglyMeasurable M₂ (Eventually.of_forall hM₂)
  have hl2 : hm₁.toLp F₁ = hm₂.toLp F₂ := by
    apply (toL2 0 L (fun i ↦ by simpa using hL i)).symm.injective
    ext k
    have hcoe (F) (hm : MemLp F 2 μ) :
        (∫ y in boxDomain 0 L, (hm.toLp F : (Fin d → ℝ) → ℂ) y * starRingEnd ℂ (boxChar 0 L k y)) =
        ∫ y in boxDomain 0 L, F y * starRingEnd ℂ (boxChar 0 L k y) :=
      integral_congr_ae (hm.coeFn_toLp.mono fun _ hy ↦ by dsimp only; rw [hy])
    have hfc' := hfc k
    rw [toL2_symm_coeff, toL2_symm_coeff, boxFourierCoeff_def, boxFourierCoeff_def,
      hcoe F₁ hm₁, hcoe F₂ hm₂]
    rw [boxFourierCoeff_def, boxFourierCoeff_def] at hfc'
    exact hfc'
  -- Step 2: Upgrade a.e. equality on the open box to everywhere equality via continuity and
  -- `L`-periodicity.
  have hae : ∀ᵐ z ∂μ, F₁ z = F₂ z :=
    (hm₁.coeFn_toLp.symm.trans (by rw [hl2])).trans hm₂.coeFn_toLp
  have hbox : Set.EqOn F₁ F₂ (boxDomain 0 L) := fun y hy ↦ by
    by_contra hne
    let U := {z | F₁ z ≠ F₂ z} ∩ boxDomain 0 L
    have hUo : IsOpen U := (isOpen_ne_fun h1c h2c).inter (isOpen_boxDomain 0 L)
    have hU0 : μ U = 0 := by
      rw [Measure.restrict_apply hUo.measurableSet, Set.inter_eq_left.2 Set.inter_subset_right,
        ← Measure.restrict_apply (isOpen_ne_fun h1c h2c).measurableSet]
      exact (MeasureTheory.ae_iff (μ := μ)).1 hae
    exact (by rw [Measure.restrict_apply hUo.measurableSet, Set.inter_eq_left.2
      Set.inter_subset_right]; exact hUo.measure_pos volume ⟨y, hne, hy⟩ : 0 < μ U).ne' hU0
  rw [← apply_torusToBox0_boxToTorus0_of_periodic hL h1p x,
    ← apply_torusToBox0_boxToTorus0_of_periodic hL h2p x]
  refine closure_minimal hbox (isClosed_eq h1c h2c) ?_
  rw [boxDomain_def, closure_pi_set]
  intro i _
  change torusToBox0 L (boxToTorus0 L x) i ∈ closure (Set.Ioo (0 : ℝ) (L i))
  rw [closure_Ioo (hL i).ne]
  have hIoc := (AddCircle.equivIoc (1 : ℝ) 0 (boxToTorus0 L x i)).2
  simp only [Set.mem_Ioc, zero_add] at hIoc
  exact ⟨mul_nonneg (hL i).le hIoc.1.le, mul_le_of_le_one_right (hL i).le hIoc.2⟩

/-- **Convolution representation of `(-Δ)^{σ/2}` on a Littlewood–Paley block**:
`eval 0 L (Λ^σ Δ_j u) x = (2^j)^σ • boxConv L K_j (eval 0 L (Δ_j u)) x` everywhere on `ℝᵈ`,
where `K_j = perKernelOfSchwartz L (schwartzRescale j (lpSymbolKernel d φ σ))`. -/
theorem eval_fracLaplacian_lpBlock_eq_boxConv {L : Fin d → ℝ} (hL : ∀ i, 0 < L i) (j : ℤ)
    (s σ : ℝ) (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    (u : PeriodicBoxSobolev (fun i ↦ L i - (0 : Fin d → ℝ) i) s) (x : Fin d → ℝ) :
    eval 0 L (fracLaplacian (fun i ↦ L i - (0 : Fin d → ℝ) i) s σ
        (lpBlock (fun i ↦ L i - (0 : Fin d → ℝ) i) s φ j u)) x =
      ((((2 : ℝ) ^ j) ^ σ : ℝ) : ℂ) •
        boxConv L (perKernelOfSchwartz L (schwartzRescale j (lpSymbolKernel d φ σ)))
          (eval 0 L (lpBlock (fun i ↦ L i - (0 : Fin d → ℝ) i) s φ j u)) x := by
  -- Step 1: Both sides are continuous and `L`-periodic, so reduce to comparing box Fourier modes.
  let L' : Fin d → ℝ := fun i ↦ L i - (0 : Fin d → ℝ) i
  have hL' : L' = L := funext fun i ↦ sub_zero (L i)
  let v := lpBlock L' s φ j u
  let K := perKernelOfSchwartz L (schwartzRescale j (lpSymbolKernel d φ σ))
  let F₁ := eval 0 L (fracLaplacian L' s σ v)
  let F₂ : (Fin d → ℝ) → ℂ := fun y ↦ ((((2 : ℝ) ^ j) ^ σ : ℝ) : ℂ) • boxConv L K (eval 0 L v) y
  have h0L : ∀ i, (0 : Fin d → ℝ) i < L i := fun i ↦ by simpa using hL i
  obtain ⟨N, hN⟩ := exists_modeBox_lpBlock L' s φ j u
  have hK_cont := continuous_perKernelOfSchwartz hL (schwartzRescale j (lpSymbolKernel d φ σ))
  have hK_per : ∀ z (m : Fin d → ℤ), K (fun i ↦ z i + (m i : ℝ) * L i) = K z :=
    fun z m ↦ perKernelOfSchwartz_periodic L _ z m
  have hv_int := integrableOn_boxDomain_of_continuous L
    (contDiff_eval_lpBlock L s φ j u (M := 0)).continuous
  refine eq_of_boxFourierCoeff_eq_of_continuous_periodic (F₁ := F₁) (F₂ := F₂) hL
    (contDiff_eval_fracLaplacian_lpBlock L s σ φ j u (M := 0)).continuous
    ((continuous_boxConv hK_cont hv_int).const_smul ((((2 : ℝ) ^ j) ^ σ : ℝ) : ℂ))
    (fun z m ↦ by dsimp only [F₁]; simpa only [Pi.zero_apply, sub_zero] using
      eval_periodic h0L (fracLaplacian L' s σ v) z m)
    (fun z m ↦ by dsimp only [F₂]; rw [boxConv_periodic L hK_per]) (fun k ↦ ?_) x
  -- Step 2: Evaluate both Fourier coefficients via convolution multiplication and Poisson
  -- summation, then check agreement inside and outside the dyadic frequency annulus.
  rw [boxFourierCoeff_eval_of_coeff_eq_zero hL (S := modeBox d N)
      (fun m hm ↦ by rw [fracLaplacian_coeff, hN m hm, MulZeroClass.mul_zero]) k,
    show boxFourierCoeff 0 L F₂ k = ((((2 : ℝ) ^ j) ^ σ : ℝ) : ℂ) *
        boxFourierCoeff 0 L (boxConv L K (eval 0 L v)) k from by
      rw [boxFourierCoeff_def, boxFourierCoeff_def]
      simp_rw [F₂, smul_eq_mul, _root_.mul_assoc, integral_const_mul]
      ring,
    boxFourierCoeff_boxConv hL hK_cont hK_per hv_int k,
    boxFourierCoeff_eval_of_coeff_eq_zero hL hN k,
    boxFourierCoeff_perKernelOfSchwartz hL _ k, fourier_schwartzRescale, fourier_lpSymbolKernel,
    ← _root_.mul_assoc (((boxVol L : ℝ) : ℂ)),
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 (boxVol_pos L).ne'), one_mul]
  by_cases hk : k = 0
  · subst hk; simp [v]
  · by_cases hann :
        (2 : ℝ) ^ (j - 1) * φ.rIn < ‖freqVec L' k‖ ∧ ‖freqVec L' k‖ < (2 : ℝ) ^ j * φ.rOut
    · have h2j : (0 : ℝ) < (2 : ℝ) ^ j := zpow_pos two_pos j
      have hvec : (2 * Real.pi) • (((2 : ℝ) ^ j)⁻¹ •
          ((WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦ (k i : ℝ) / L i)) =
          ((2 : ℝ) ^ j)⁻¹ • freqVec L' k := by
        rw [smul_comm]
        congr 1
        ext i
        simp [freqVec_apply, hL', freq_of_pos (hL i)]
        ring
      have hnorm1 : φ.rIn / 2 ≤ ‖((2 : ℝ) ^ j)⁻¹ • freqVec L' k‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 h2j.le), inv_mul_eq_div,
          le_div_iff₀ h2j, _root_.mul_comm]
        have hlt := hann.1
        rw [zpow_sub_one₀ two_ne_zero] at hlt
        linarith
      have hnorm2 : ‖((2 : ℝ) ^ j)⁻¹ • freqVec L' k‖ ≤ φ.rOut := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 h2j.le), inv_mul_eq_div,
          div_le_iff₀ h2j, _root_.mul_comm]
        exact hann.2.le
      rw [hvec, lpPowerSchwartz_apply, enlargedRadialCutoff_eq_one hnorm1 hnorm2,
        Complex.ofReal_one, one_mul, fracLaplacian_coeff, fracLaplacianWeight_of_ne_zero _ _ hk,
        ← _root_.mul_assoc]
      congr 1
      norm_cast
      have hfk : 0 < freqSq L' k := freqSq_pos_of_ne_zero L' hk
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 h2j.le), mul_pow, inv_pow,
        norm_freqVec_sq, Real.mul_rpow (inv_nonneg.2 (sq_nonneg _)) hfk.le,
        Real.inv_rpow (sq_nonneg _), ← Real.rpow_two ((2 : ℝ) ^ j), ← Real.rpow_mul h2j.le,
        show (2 : ℝ) * (σ / 2) = σ by ring, ← _root_.mul_assoc,
        mul_inv_cancel₀ (Real.rpow_pos_of_pos h2j σ).ne', one_mul]
    · simp [v, lpBlock_coeff_eq_zero_of_not_mem_annulus L' s φ hann u]

/-- `fracLaplacianL2` convolution representation on Littlewood–Paley blocks (`σ ≤ s`). -/
theorem eval_fracLaplacianL2_lpBlock_eq_boxConv {L : Fin d → ℝ} (hL : ∀ i, 0 < L i) (j : ℤ)
    {s : ℝ} (σ : ℝ) (hσ : σ ≤ s) (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    (u : PeriodicBoxSobolev (fun i ↦ L i - (0 : Fin d → ℝ) i) s) (x : Fin d → ℝ) :
    eval 0 L (fracLaplacianL2 (fun i ↦ L i - (0 : Fin d → ℝ) i) σ hσ
        (lpBlock (fun i ↦ L i - (0 : Fin d → ℝ) i) s φ j u)) x =
      ((((2 : ℝ) ^ j) ^ σ : ℝ) : ℂ) •
        boxConv L (perKernelOfSchwartz L (schwartzRescale j (lpSymbolKernel d φ σ)))
          (eval 0 L (lpBlock (fun i ↦ L i - (0 : Fin d → ℝ) i) s φ j u)) x := by
  rw [← inclusion_fracLaplacian _ hσ, eval_inclusion]
  exact eval_fracLaplacian_lpBlock_eq_boxConv hL j s σ φ u x

end RadialSymbolAndConvolution

/-! ### 2. Full `Lᵖ`–`Lᵠ` Bernstein Inequalities -/

section BernsteinInequalities

variable {d : ℕ}

private theorem r_bernstein_params {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q) :
    let r : ℝ≥0∞ := (1 - (p⁻¹ - q⁻¹))⁻¹
    1 ≤ r ∧ p⁻¹ + r⁻¹ = 1 + q⁻¹ ∧ 1 - r.toReal⁻¹ = p.toReal⁻¹ - q.toReal⁻¹ ∧
      0 ≤ 1 - r.toReal⁻¹ ∧ 1 - r.toReal⁻¹ ≤ 1 := by
  intro r; have hp1 : p⁻¹ ≤ 1 := ENNReal.inv_le_one.2 hp
  have hqp : q⁻¹ ≤ p⁻¹ := ENNReal.inv_le_inv.2 hpq
  have hp_top : p⁻¹ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hp1
  have hq_top : q⁻¹ ≠ ⊤ := ne_top_of_le_ne_top hp_top hqp
  have hsub1 : p⁻¹ - q⁻¹ ≤ 1 := tsub_le_self.trans hp1
  have hrinv : r⁻¹ = 1 - (p⁻¹ - q⁻¹) := inv_inv _
  have hrinv_top : r⁻¹ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hrinv ▸ tsub_le_self)
  have h_sum : p⁻¹ + r⁻¹ = 1 + q⁻¹ := (ENNReal.toReal_eq_toReal_iff'
    (ENNReal.add_ne_top.2 ⟨hp_top, hrinv_top⟩)
    (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hq_top⟩)).1 <| by
    rw [ENNReal.toReal_add hp_top hrinv_top, ENNReal.toReal_add ENNReal.one_ne_top hq_top, hrinv,
      ENNReal.toReal_sub_of_le hsub1 ENNReal.one_ne_top, ENNReal.toReal_sub_of_le hqp hp_top,
      ENNReal.toReal_one]; ring
  have h_exp : 1 - r.toReal⁻¹ = p.toReal⁻¹ - q.toReal⁻¹ := by
    rw [← ENNReal.toReal_inv, hrinv, ENNReal.toReal_sub_of_le hsub1 ENNReal.one_ne_top,
      ENNReal.toReal_sub_of_le hqp hp_top, ENNReal.toReal_one, ENNReal.toReal_inv,
      ENNReal.toReal_inv]; ring
  have h0 : 0 ≤ p.toReal⁻¹ - q.toReal⁻¹ := by
    rw [← ENNReal.toReal_inv, ← ENNReal.toReal_inv]
    exact sub_nonneg.2 (ENNReal.toReal_mono hp_top hqp)
  have hpa : p.toReal⁻¹ ≤ 1 := by
    rw [← ENNReal.toReal_inv]; exact (ENNReal.toReal_mono ENNReal.one_ne_top hp1).trans_eq (by simp)
  have hqb : 0 ≤ q.toReal⁻¹ := by positivity
  exact ⟨ENNReal.one_le_inv.2 tsub_le_self, h_sum, h_exp, by linarith, by linarith⟩

private theorem rpow_le_max_one {x t : ℝ} (hx : 0 ≤ x) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    x ^ t ≤ max x 1 :=
  (Real.rpow_le_rpow hx (le_max_left _ _) ht0).trans
    ((Real.rpow_le_rpow_of_exponent_le (le_max_right _ _) ht1).trans_eq (Real.rpow_one _))

/-- **Uniform `Lᵖ`–`Lᵠ` Bernstein inequality** on isotropic periodic boxes `[0, L₀]^d`:
there exists `C > 0` depending only on `d, φ, σ` (independent of `L₀, j, p, q, s, u`) such that
for all `L₀ > 0`, `j : ℤ`, `s : ℝ`, `1 ≤ p ≤ q ≤ ∞`, and `u`,
`‖eval 0 L (Λ^σ Δ_j u)‖_{L^q} ≤ C * (2^j)^{σ + d (1/p - 1/q)} * ‖eval 0 L (Δ_j u)‖_{L^p}`. -/
theorem bernstein_eLpNorm_fracLaplacian_le_uniform (d : ℕ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (σ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {L₀ : ℝ}, 0 < L₀ → ∀ (j : ℤ) (s : ℝ) {p q : ℝ≥0∞},
      1 ≤ p → p ≤ q → ∀ (u : PeriodicBoxSobolev (fun i ↦ L₀ - (0 : Fin d → ℝ) i) s),
      eLpNorm (eval 0 (fun _ : Fin d ↦ L₀)
          (fracLaplacian (fun i ↦ L₀ - (0 : Fin d → ℝ) i) s σ
            (lpBlock (fun i ↦ L₀ - (0 : Fin d → ℝ) i) s φ j u)))
          q (volume.restrict (boxDomain 0 (fun _ : Fin d ↦ L₀))) ≤
        ENNReal.ofReal (C * ((2 : ℝ) ^ j) ^ (σ + (d : ℝ) * (p.toReal⁻¹ - q.toReal⁻¹))) *
          eLpNorm (eval 0 (fun _ : Fin d ↦ L₀)
              (lpBlock (fun i ↦ L₀ - (0 : Fin d → ℝ) i) s φ j u))
            p (volume.restrict (boxDomain 0 (fun _ : Fin d ↦ L₀))) := by
  -- Step 1: Extract scale-uniform `L∞` and `L¹` bounds on the periodized dyadic symbol kernel.
  let g := lpSymbolKernel d φ σ
  obtain ⟨C_top, hC_top, hK_top⟩ := exists_eLpNorm_perKernelOfSchwartz_rescale_top_le d g
    (div_pos (mul_pos two_pos Real.pi_pos) φ.rOut_pos)
  let C_one := ∫ y : EuclideanSpace ℝ (Fin d), ‖g y‖
  have hC_one_nn : 0 ≤ C_one := integral_nonneg fun _ ↦ norm_nonneg _
  let M_top := max C_top 1
  let M_one := max C_one 1
  refine ⟨M_top * M_one, by positivity, fun {L₀} hL₀ j s {p q} hp hpq u ↦ ?_⟩
  let L : Fin d → ℝ := fun _ ↦ L₀
  let L' : Fin d → ℝ := fun i ↦ L₀ - (0 : Fin d → ℝ) i
  have hL' : L' = L := funext fun i ↦ by simp [L', L]
  let μ := volume.restrict (boxDomain 0 L)
  have hL : ∀ i, 0 < L i := fun _ ↦ hL₀
  have hvanish (hz : lpBlock L' s φ j u = 0) : eLpNorm (eval 0 L (fracLaplacian L' s σ
      (lpBlock L' s φ j u))) q μ ≤ ENNReal.ofReal (M_top * M_one *
        ((2 : ℝ) ^ j) ^ (σ + (d : ℝ) * (p.toReal⁻¹ - q.toReal⁻¹))) *
      eLpNorm (eval 0 L (lpBlock L' s φ j u)) p μ := by
    rw [show eval 0 L (fracLaplacian L' s σ (lpBlock L' s φ j u)) = 0 from
      funext fun _ ↦ by rw [hz, map_zero, eval_zero]; rfl, eLpNorm_zero]
    exact zero_le
  -- Step 2: Handle degenerate zero-block regimes (`d = 0` or dyadic shell below `minFreq`).
  by_cases hd : d = 0
  · subst hd
    refine hvanish ?_
    ext k
    rw [Subsingleton.elim k 0, zero_coeff]
    exact (isZeroMean_iff _).1 (isZeroMean_lpBlock _ s φ j u)
  · by_cases hlow : (2 : ℝ) ^ j * φ.rOut ≤ minFreq L'
    · exact hvanish (lpBlock_eq_zero_of_le_minFreq L' s φ hlow u)
    · -- Step 3: Apply convolution representation, periodic Young's inequality, and `L¹`/`L∞`
      -- interpolation of the periodized kernel `K`.
      have hlt := lt_of_not_ge hlow
      rw [hL', minFreq_eq_of_const hL₀ (Nat.pos_of_ne_zero hd)] at hlt
      have hc0_le : 2 * Real.pi / φ.rOut ≤ (2 : ℝ) ^ j * L₀ := by
        rw [div_lt_iff₀ hL₀] at hlt
        rw [div_le_iff₀ φ.rOut_pos]
        linarith
      let K := perKernelOfSchwartz L (schwartzRescale j g)
      have hconv : eval 0 L (fracLaplacian L' s σ (lpBlock L' s φ j u)) =
          ((((2 : ℝ) ^ j) ^ σ : ℝ) : ℂ) • boxConv L K (eval 0 L (lpBlock L' s φ j u)) :=
        funext (eval_fracLaplacian_lpBlock_eq_boxConv hL j s σ φ u)
      obtain ⟨hr1, hpqr, hexp, hθ0, hθ1⟩ := r_bernstein_params hp hpq
      let r : ℝ≥0∞ := (1 - (p⁻¹ - q⁻¹))⁻¹
      let θ := 1 - r.toReal⁻¹
      have h2j : (0 : ℝ) < (2 : ℝ) ^ j := zpow_pos two_pos j
      have h2jσ : (0 : ℝ) < ((2 : ℝ) ^ j) ^ σ := Real.rpow_pos_of_pos h2j σ
      have hyoung := eLpNorm_boxConv_le hL (fun z m ↦ perKernelOfSchwartz_periodic L _ z m)
        (continuous_perKernelOfSchwartz hL (schwartzRescale j g)).aestronglyMeasurable
        (contDiff_eval_lpBlock L s φ j u (M := 0)).continuous.aestronglyMeasurable hp hr1 hpqr
      have hKr_le : eLpNorm K r μ ≤ ENNReal.ofReal (M_top * M_one * ((2 : ℝ) ^ j) ^ (d * θ)) := by
        have h1θ : 0 ≤ 1 - θ := by dsimp only [θ]; linarith
        have h1 : eLpNorm K ⊤ μ ^ θ ≤ ENNReal.ofReal ((C_top * ((2 : ℝ) ^ j) ^ d) ^ θ) :=
          (ENNReal.rpow_le_rpow (hK_top hL₀ hc0_le) hθ0).trans_eq <|
            ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hC_top.le (by positivity)) hθ0
        have h2 : eLpNorm K 1 μ ^ r.toReal⁻¹ ≤ ENNReal.ofReal (C_one ^ (1 - θ)) := by
          rw [show r.toReal⁻¹ = 1 - θ by dsimp only [θ]; ring]
          exact (ENNReal.rpow_le_rpow (eLpNorm_perKernelOfSchwartz_rescale_one_le hL j g)
            h1θ).trans_eq (ENNReal.ofReal_rpow_of_nonneg hC_one_nn h1θ)
        refine (eLpNorm_le_top_rpow_mul_one_rpow K hr1).trans ((mul_le_mul' h1 h2).trans ?_)
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hMt := rpow_le_max_one hC_top.le hθ0 hθ1
        have hMo := rpow_le_max_one hC_one_nn h1θ (by linarith)
        calc (C_top * ((2 : ℝ) ^ j) ^ d) ^ θ * C_one ^ (1 - θ)
              = C_top ^ θ * C_one ^ (1 - θ) * ((2 : ℝ) ^ j) ^ ((d : ℝ) * θ) := by
                rw [Real.mul_rpow hC_top.le (by positivity), ← Real.rpow_natCast _ d,
                  ← Real.rpow_mul h2j.le]
                ring
          _ ≤ M_top * M_one * ((2 : ℝ) ^ j) ^ ((d : ℝ) * θ) := by gcongr
      rw [hconv, eLpNorm_const_smul, show ‖((((2 : ℝ) ^ j) ^ σ : ℝ) : ℂ)‖ₑ =
        ENNReal.ofReal (((2 : ℝ) ^ j) ^ σ) from (eNorm_algebraMap' (𝕜' := ℂ) _).trans
          (Real.eNorm_eq_ofReal h2jσ.le)]
      refine (mul_le_mul_of_nonneg_left (hyoung.trans (mul_le_mul_of_nonneg_right hKr_le zero_le))
        zero_le).trans_eq ?_
      rw [← _root_.mul_assoc, ← ENNReal.ofReal_mul h2jσ.le]
      congr 2
      rw [← hexp, Real.rpow_add h2j]
      ring

/-- **Full `Lᵖ`–`Lᵠ` Bernstein inequality** (`1 ≤ p ≤ q ≤ ∞`, `σ : ℝ`) for `eval 0 L` of
`fracLaplacian L s σ (lpBlock L s φ j u)`. -/
theorem bernstein_eLpNorm_fracLaplacian_le (d : ℕ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (σ : ℝ) {p q : ℝ≥0∞} (hp : 1 ≤ p)
    (hpq : p ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ {L₀ : ℝ}, 0 < L₀ → ∀ (j : ℤ) (s : ℝ)
      (u : PeriodicBoxSobolev (fun i ↦ L₀ - (0 : Fin d → ℝ) i) s),
      eLpNorm (eval 0 (fun _ : Fin d ↦ L₀)
          (fracLaplacian (fun i ↦ L₀ - (0 : Fin d → ℝ) i) s σ
            (lpBlock (fun i ↦ L₀ - (0 : Fin d → ℝ) i) s φ j u)))
          q (volume.restrict (boxDomain 0 (fun _ : Fin d ↦ L₀))) ≤
        ENNReal.ofReal (C * ((2 : ℝ) ^ j) ^ (σ + (d : ℝ) * (p.toReal⁻¹ - q.toReal⁻¹))) *
          eLpNorm (eval 0 (fun _ : Fin d ↦ L₀)
              (lpBlock (fun i ↦ L₀ - (0 : Fin d → ℝ) i) s φ j u))
            p (volume.restrict (boxDomain 0 (fun _ : Fin d ↦ L₀))) :=
  let ⟨C, hC, hbd⟩ := bernstein_eLpNorm_fracLaplacian_le_uniform d φ σ
  ⟨C, hC, fun hL₀ j s u ↦ hbd hL₀ j s hp hpq u⟩

/-- Pure `Lᵖ`–`Lᵠ` Bernstein embedding (`σ = 0`) for Littlewood–Paley blocks. -/
theorem bernstein_eLpNorm_lpBlock_le (d : ℕ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) {p q : ℝ≥0∞} (hp : 1 ≤ p)
    (hpq : p ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ {L₀ : ℝ}, 0 < L₀ → ∀ (j : ℤ) (s : ℝ)
      (u : PeriodicBoxSobolev (fun i ↦ L₀ - (0 : Fin d → ℝ) i) s),
      eLpNorm (eval 0 (fun _ : Fin d ↦ L₀)
          (lpBlock (fun i ↦ L₀ - (0 : Fin d → ℝ) i) s φ j u))
          q (volume.restrict (boxDomain 0 (fun _ : Fin d ↦ L₀))) ≤
        ENNReal.ofReal (C * ((2 : ℝ) ^ j) ^ ((d : ℝ) * (p.toReal⁻¹ - q.toReal⁻¹))) *
          eLpNorm (eval 0 (fun _ : Fin d ↦ L₀)
              (lpBlock (fun i ↦ L₀ - (0 : Fin d → ℝ) i) s φ j u))
            p (volume.restrict (boxDomain 0 (fun _ : Fin d ↦ L₀))) := by
  obtain ⟨C, hC, hbd⟩ := bernstein_eLpNorm_fracLaplacian_le d φ 0 hp hpq
  refine ⟨C, hC, fun {L₀} hL₀ j s u ↦ ?_⟩
  have heq : eval 0 (fun _ : Fin d ↦ L₀) (fracLaplacian (fun i ↦ L₀ - (0 : Fin d → ℝ) i) s 0
      (lpBlock (fun i ↦ L₀ - (0 : Fin d → ℝ) i) s φ j u)) =
      eval 0 (fun _ : Fin d ↦ L₀) (lpBlock (fun i ↦ L₀ - (0 : Fin d → ℝ) i) s φ j u) :=
    funext fun x ↦ by
      rw [← eval_inclusion 0 (fun _ : Fin d ↦ L₀) (by linarith : s ≤ s - 0) _ x,
        fracLaplacian_zero_of_isZeroMean _ s (isZeroMean_lpBlock _ s φ j u)]
  simpa only [heq, _root_.zero_add] using hbd hL₀ j s u

private theorem eval_fracLaplacianL2_eq (L₀ : ℝ) {s : ℝ} (σ : ℝ) (hσ : σ ≤ s)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (j : ℤ)
    (u : PeriodicBoxSobolev (fun i ↦ L₀ - (0 : Fin d → ℝ) i) s) :
    eval 0 (fun _ : Fin d ↦ L₀) (fracLaplacianL2 (fun i ↦ L₀ - (0 : Fin d → ℝ) i) σ hσ
      (lpBlock (fun i ↦ L₀ - (0 : Fin d → ℝ) i) s φ j u)) =
      eval 0 (fun _ : Fin d ↦ L₀) (fracLaplacian (fun i ↦ L₀ - (0 : Fin d → ℝ) i) s σ
        (lpBlock (fun i ↦ L₀ - (0 : Fin d → ℝ) i) s φ j u)) :=
  funext fun x ↦ by rw [← inclusion_fracLaplacian _ hσ, eval_inclusion]

/-- `fracLaplacianL2` specialization of the `Lᵖ`–`Lᵠ` Bernstein inequality (`σ ≤ s`). -/
theorem bernstein_eLpNorm_fracLaplacianL2_le (d : ℕ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (σ : ℝ) {p q : ℝ≥0∞} (hp : 1 ≤ p)
    (hpq : p ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ {L₀ : ℝ}, 0 < L₀ → ∀ (j : ℤ) {s : ℝ} (hσ : σ ≤ s)
      (u : PeriodicBoxSobolev (fun i ↦ L₀ - (0 : Fin d → ℝ) i) s),
      eLpNorm (eval 0 (fun _ : Fin d ↦ L₀)
          (fracLaplacianL2 (fun i ↦ L₀ - (0 : Fin d → ℝ) i) σ hσ
            (lpBlock (fun i ↦ L₀ - (0 : Fin d → ℝ) i) s φ j u)))
          q (volume.restrict (boxDomain 0 (fun _ : Fin d ↦ L₀))) ≤
        ENNReal.ofReal (C * ((2 : ℝ) ^ j) ^ (σ + (d : ℝ) * (p.toReal⁻¹ - q.toReal⁻¹))) *
          eLpNorm (eval 0 (fun _ : Fin d ↦ L₀)
              (lpBlock (fun i ↦ L₀ - (0 : Fin d → ℝ) i) s φ j u))
            p (volume.restrict (boxDomain 0 (fun _ : Fin d ↦ L₀))) :=
  let ⟨C, hC, hbd⟩ := bernstein_eLpNorm_fracLaplacian_le d φ σ hp hpq
  ⟨C, hC, fun {L₀} hL₀ j {s} hσ u ↦ (eval_fracLaplacianL2_eq L₀ σ hσ φ j u).symm ▸ hbd hL₀ j s u⟩

private theorem toL2_inclusion_ae_eq_eval_of_finsupp {L₀ : ℝ} (hL₀ : 0 < L₀) {s : ℝ} (h0 : 0 ≤ s)
    {N : ℕ} {w : PeriodicBoxSobolev (fun i ↦ L₀ - (0 : Fin d → ℝ) i) s}
    (hw : ∀ k ∉ modeBox d N, w.coeff k = 0) :
    (toL2 0 (fun _ : Fin d ↦ L₀) (fun _ ↦ by simpa using hL₀) (inclusion h0 w) :
        (Fin d → ℝ) → ℂ) =ᵐ[volume.restrict (boxDomain 0 (fun _ : Fin d ↦ L₀))]
      eval 0 (fun _ : Fin d ↦ L₀) w := by
  let L' : Fin d → ℝ := fun i ↦ L₀ - (0 : Fin d → ℝ) i
  have hs' : (d : ℝ) / 2 < (d : ℝ) + 1 := by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  rw [show inclusion h0 w =
      inclusion (nonneg_of_div_two_lt hs') (projLift L' s ((d : ℝ) + 1) N w) by
    ext k
    simp only [inclusion_coeff, projLift_coeff]
    split_ifs with hk <;> [rfl; exact hw k hk]]
  refine (toL2_inclusion_ae_eq_eval 0 (fun _ : Fin d ↦ L₀) (fun _ ↦ by simpa using hL₀) hs'
    (projLift L' s ((d : ℝ) + 1) N w)).trans (Eventually.of_forall fun x ↦ ?_)
  rw [eval_projLift, eval_def, tsum_eq_sum fun k hk ↦ by simp [hw k hk]]

/-- `toL2` specialization of the `Lᵖ`–`Lᵠ` Bernstein inequality (`σ ≤ s`). -/
theorem bernstein_eLpNorm_toL2_fracLaplacianL2_le (d : ℕ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (σ : ℝ) {p q : ℝ≥0∞} (hp : 1 ≤ p)
    (hpq : p ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ {L₀ : ℝ} (hL₀ : 0 < L₀) (j : ℤ) {s : ℝ} (hσ : σ ≤ s)
      (u : PeriodicBoxSobolev (fun i ↦ L₀ - (0 : Fin d → ℝ) i) s),
      eLpNorm (toL2 0 (fun _ : Fin d ↦ L₀) (fun _ ↦ by simpa using hL₀)
          (fracLaplacianL2 (fun i ↦ L₀ - (0 : Fin d → ℝ) i) σ hσ
            (lpBlock (fun i ↦ L₀ - (0 : Fin d → ℝ) i) s φ j u)) : (Fin d → ℝ) → ℂ)
          q (volume.restrict (boxDomain 0 (fun _ : Fin d ↦ L₀))) ≤
        ENNReal.ofReal (C * ((2 : ℝ) ^ j) ^ (σ + (d : ℝ) * (p.toReal⁻¹ - q.toReal⁻¹))) *
          eLpNorm (eval 0 (fun _ : Fin d ↦ L₀)
              (lpBlock (fun i ↦ L₀ - (0 : Fin d → ℝ) i) s φ j u))
            p (volume.restrict (boxDomain 0 (fun _ : Fin d ↦ L₀))) := by
  obtain ⟨C, hC, hbd⟩ := bernstein_eLpNorm_fracLaplacianL2_le d φ σ hp hpq
  refine ⟨C, hC, fun {L₀} hL₀ j {s} hσ u ↦ ?_⟩
  let L' : Fin d → ℝ := fun i ↦ L₀ - (0 : Fin d → ℝ) i
  obtain ⟨N, hN⟩ := exists_modeBox_lpBlock L' s φ j u
  have hae := toL2_inclusion_ae_eq_eval_of_finsupp hL₀ le_rfl
    (w := fracLaplacianL2 L' σ hσ (lpBlock L' s φ j u)) fun k hk ↦ by
      rw [fracLaplacianL2_coeff, hN k hk, MulZeroClass.mul_zero]
  rw [inclusion_refl] at hae
  rw [eLpNorm_congr_ae hae]
  exact hbd hL₀ j hσ u

/-- **Lower `L^q` Bernstein inequality** (`p = q`, `1 ≤ q ≤ ∞`, `σ : ℝ`):
`C⁻¹ * (2^j)^σ * ‖eval 0 L (Δ_j u)‖_{L^q} ≤ ‖eval 0 L (Λ^σ Δ_j u)‖_{L^q}`. -/
theorem le_bernstein_eLpNorm_fracLaplacian (d : ℕ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (σ : ℝ) {q : ℝ≥0∞} (hq : 1 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ {L₀ : ℝ}, 0 < L₀ → ∀ (j : ℤ) (s : ℝ)
      (u : PeriodicBoxSobolev (fun i ↦ L₀ - (0 : Fin d → ℝ) i) s),
      ENNReal.ofReal (C⁻¹ * ((2 : ℝ) ^ j) ^ σ) *
          eLpNorm (eval 0 (fun _ : Fin d ↦ L₀)
              (lpBlock (fun i ↦ L₀ - (0 : Fin d → ℝ) i) s φ j u))
            q (volume.restrict (boxDomain 0 (fun _ : Fin d ↦ L₀))) ≤
        eLpNorm (eval 0 (fun _ : Fin d ↦ L₀)
            (fracLaplacian (fun i ↦ L₀ - (0 : Fin d → ℝ) i) s σ
              (lpBlock (fun i ↦ L₀ - (0 : Fin d → ℝ) i) s φ j u)))
          q (volume.restrict (boxDomain 0 (fun _ : Fin d ↦ L₀))) := by
  -- Step 1: Invert `Λ^σ` on the zero-mean dyadic block `Δ_j u` via `Λ^{-σ}`.
  obtain ⟨C, hC, hbd⟩ := bernstein_eLpNorm_fracLaplacian_le d φ (-σ) hq le_rfl
  refine ⟨C, hC, fun {L₀} hL₀ j s u ↦ ?_⟩
  let L' : Fin d → ℝ := fun i ↦ L₀ - (0 : Fin d → ℝ) i
  have hinc : inclusion (by linarith : s ≤ s - σ - -σ)
      (fracLaplacian L' (s - σ) (-σ) (lpBlock L' (s - σ) φ j (fracLaplacian L' s σ u))) =
      lpBlock L' s φ j u := by
    ext k
    by_cases hk : k = 0
    · subst hk; simp [(isZeroMean_iff _).1 (isZeroMean_lpBlock L' s φ j u)]
    · simp only [inclusion_coeff, fracLaplacian_coeff, lpBlock_coeff,
        fracLaplacianWeight_of_ne_zero _ _ hk]
      have hrp : ((freqSq L' k ^ (-σ / 2) : ℝ) : ℂ) * ((freqSq L' k ^ (σ / 2) : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Real.rpow_add (freqSq_pos_of_ne_zero L' hk),
          show -σ / 2 + σ / 2 = 0 by ring, Real.rpow_zero, Complex.ofReal_one]
      calc ((freqSq L' k ^ (-σ / 2) : ℝ) : ℂ) * ((φ.littlewoodPaley j (freqVec L' k) : ℂ) *
              (((freqSq L' k ^ (σ / 2) : ℝ) : ℂ) * u.coeff k))
          = (φ.littlewoodPaley j (freqVec L' k) : ℂ) * (((freqSq L' k ^ (-σ / 2) : ℝ) : ℂ) *
              ((freqSq L' k ^ (σ / 2) : ℝ) : ℂ) * u.coeff k) := by ring
        _ = (φ.littlewoodPaley j (freqVec L' k) : ℂ) * u.coeff k := by rw [hrp, one_mul]
  have heq : eval 0 (fun _ : Fin d ↦ L₀) (fracLaplacian L' (s - σ) (-σ)
      (lpBlock L' (s - σ) φ j (fracLaplacian L' s σ u))) =
      eval 0 (fun _ : Fin d ↦ L₀) (lpBlock L' s φ j u) := funext fun x ↦ by
    rw [← eval_inclusion 0 (fun _ : Fin d ↦ L₀) (by linarith : s ≤ s - σ - -σ) _ x, hinc]
  -- Step 2: Apply the upper Bernstein bound of order `-σ` to `Λ^σ u` and invert the scalar factor.
  have hup := hbd hL₀ j (s - σ) (fracLaplacian L' s σ u)
  rw [heq, ← lpBlock_comm_fracLaplacian, sub_self, MulZeroClass.mul_zero, _root_.add_zero] at hup
  have hfac : ENNReal.ofReal (C⁻¹ * ((2 : ℝ) ^ j) ^ σ) *
      ENNReal.ofReal (C * ((2 : ℝ) ^ j) ^ (-σ)) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), mul_mul_mul_comm, inv_mul_cancel₀ hC.ne',
      ← Real.rpow_add (zpow_pos two_pos j), add_neg_cancel, Real.rpow_zero, one_mul,
      ENNReal.ofReal_one]
  refine (mul_le_mul_of_nonneg_left hup zero_le).trans_eq ?_
  rw [← _root_.mul_assoc, hfac, one_mul]

/-- Lower `L^q` Bernstein inequality (`p = q`) for `fracLaplacianL2`. -/
theorem le_bernstein_eLpNorm_fracLaplacianL2 (d : ℕ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (σ : ℝ) {q : ℝ≥0∞} (hq : 1 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ {L₀ : ℝ}, 0 < L₀ → ∀ (j : ℤ) {s : ℝ} (hσ : σ ≤ s)
      (u : PeriodicBoxSobolev (fun i ↦ L₀ - (0 : Fin d → ℝ) i) s),
      ENNReal.ofReal (C⁻¹ * ((2 : ℝ) ^ j) ^ σ) *
          eLpNorm (eval 0 (fun _ : Fin d ↦ L₀)
              (lpBlock (fun i ↦ L₀ - (0 : Fin d → ℝ) i) s φ j u))
            q (volume.restrict (boxDomain 0 (fun _ : Fin d ↦ L₀))) ≤
        eLpNorm (eval 0 (fun _ : Fin d ↦ L₀)
            (fracLaplacianL2 (fun i ↦ L₀ - (0 : Fin d → ℝ) i) σ hσ
              (lpBlock (fun i ↦ L₀ - (0 : Fin d → ℝ) i) s φ j u)))
          q (volume.restrict (boxDomain 0 (fun _ : Fin d ↦ L₀))) :=
  let ⟨C, hC, hbd⟩ := le_bernstein_eLpNorm_fracLaplacian d φ σ hq
  ⟨C, hC, fun {L₀} hL₀ j {s} hσ u ↦ (eval_fracLaplacianL2_eq L₀ σ hσ φ j u).symm ▸ hbd hL₀ j s u⟩

/-- Exact identification of `‖eval 0 L (Δ_j u)‖_{L²(boxDomain 0 L)}` with
`‖inclusion h0 (Δ_j u)‖_{H⁰}` for `0 ≤ s`. -/
theorem eLpNorm_eval_two_eq_norm_lpBlock {L₀ : ℝ} (hL₀ : 0 < L₀) {s : ℝ} (h0 : 0 ≤ s)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (j : ℤ)
    (u : PeriodicBoxSobolev (fun i ↦ L₀ - (0 : Fin d → ℝ) i) s) :
    eLpNorm (eval 0 (fun _ : Fin d ↦ L₀)
        (lpBlock (fun i ↦ L₀ - (0 : Fin d → ℝ) i) s φ j u))
        2 (volume.restrict (boxDomain 0 (fun _ : Fin d ↦ L₀))) =
      ENNReal.ofReal ‖inclusion h0 (lpBlock (fun i ↦ L₀ - (0 : Fin d → ℝ) i) s φ j u)‖ := by
  obtain ⟨_, hN⟩ := exists_modeBox_lpBlock _ s φ j u
  rw [← eLpNorm_congr_ae (toL2_inclusion_ae_eq_eval_of_finsupp hL₀ h0 hN),
    ← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _), ← Lp.norm_def, norm_toL2]

/-- `L²`–`Lᵠ` (`2 ≤ q ≤ ∞`) Bernstein specialization connecting `eval 0 L (fracLaplacianL2 ...)`
back to the Sobolev `H⁰` norm `‖inclusion h0 (lpBlock L s φ j u)‖`. -/
theorem bernstein_eLpNorm_fracLaplacianL2_two_le (d : ℕ)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) (σ : ℝ) {q : ℝ≥0∞} (hq : 2 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ {L₀ : ℝ}, 0 < L₀ → ∀ (j : ℤ) {s : ℝ} (h0 : 0 ≤ s) (hσ : σ ≤ s)
      (u : PeriodicBoxSobolev (fun i ↦ L₀ - (0 : Fin d → ℝ) i) s),
      eLpNorm (eval 0 (fun _ : Fin d ↦ L₀)
          (fracLaplacianL2 (fun i ↦ L₀ - (0 : Fin d → ℝ) i) σ hσ
            (lpBlock (fun i ↦ L₀ - (0 : Fin d → ℝ) i) s φ j u)))
          q (volume.restrict (boxDomain 0 (fun _ : Fin d ↦ L₀))) ≤
        ENNReal.ofReal (C * ((2 : ℝ) ^ j) ^ (σ + (d : ℝ) * (1 / 2 - q.toReal⁻¹)) *
          ‖inclusion h0 (lpBlock (fun i ↦ L₀ - (0 : Fin d → ℝ) i) s φ j u)‖) := by
  obtain ⟨C, hC, hbd⟩ := bernstein_eLpNorm_fracLaplacianL2_le d φ σ (p := 2) (by norm_num) hq
  refine ⟨C, hC, fun {L₀} hL₀ j {s} h0 hσ u ↦ ?_⟩
  have h1 := hbd hL₀ j hσ u
  rw [eLpNorm_eval_two_eq_norm_lpBlock hL₀ h0 φ j u, ENNReal.toReal_ofNat, ← one_div] at h1
  exact h1.trans_eq (ENNReal.ofReal_mul (mul_nonneg hC.le (by positivity))).symm

end BernsteinInequalities

end PaperLib.PeriodicBox
