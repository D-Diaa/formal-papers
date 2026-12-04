/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.FrequencyEnvelope.BesselMultiplier
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
public import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion
public import TauCeti.Analysis.Sobolev.BesselPotential.Schwartz
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp

/-!
# Planar Affine Line Trace and Sobolev Evaluation Operators

This module develops three foundational continuous linear operators on Hilbert-valued and
complex-valued Bessel-potential Sobolev spaces `H^{s}(E, F)` over finite-dimensional real inner
product spaces, proved under standard Lean axioms:

1. **Directional `L²` weak derivative (`BesselPotentialSpace.partialDerivL2`)**: extending
   `BesselPotentialSpace.lineDerivCLM` to a bounded operator `H^{1}(E, F) →L[ℂ] L²(E, F)` of norm
   at most `2π ‖v‖` that agrees with the classical directional derivative on Schwartz functions.
2. **One-dimensional point evaluation (`BesselPotentialSpace.eval1DCLM`)**: for `s > 1 / 2` and
   `y₀ : ℝ`, a continuous linear functional `H^{s}(ℝ, F) →L[ℂ] F` agreeing with evaluation on
   Schwartz functions and on any continuous `L²` representative.
3. **Planar affine line trace (`PlanarLineTrace.lineTraceCLM`, `PlanarLineTrace.lineTraceL2CLM`)**:
   for any slope `a : ℝ` and Sobolev exponent `ν > 1 / 2`, a bounded trace operator
   `H^{ν}(ℝ²) →L[ℂ] H^{ν - 1 / 2}(ℝ)` constructed on the Fourier side via Cauchy–Schwarz along
   sheared frequency lines `(η - a p, p)`. For every Schwartz function `φ`, its `L²` trace agrees
   almost everywhere with `s ↦ φ (s, a * s)`. For `ν > 1`, traces along any two lines through the
   origin agree at `0` (`PlanarLineTrace.eval1DCLM_zero_lineTraceCLM_eq`).

## Main declarations

* `BesselPotentialSpace.lineDerivCLM_toBesselPotentialSpaceCLM`: `lineDerivCLM` agrees with
  `LineDeriv.lineDerivOp` on Schwartz functions.
* `BesselPotentialSpace.partialDerivL2`: weak directional derivative `H^{1}(E, F) →L[ℂ] L²(E, F)`.
* `BesselPotentialSpace.eval1DCLM`: continuous point evaluation on `H^{s}(ℝ, F)` for `s > 1 / 2`.
* `PlanarLineTrace.lineMap`: the linear parametrization `s ↦ (s, a * s)` in `ℝ²`.
* `PlanarLineTrace.lineTraceCLM`: affine line trace `H^{ν}(ℝ²) →L[ℂ] H^{ν - 1 / 2}(ℝ)` for
  `ν > 1 / 2`.
* `PlanarLineTrace.lineTraceL2CLM`: `L²`-valued affine line trace `H^{ν}(ℝ²) →L[ℂ] L²(ℝ)`.
* `PlanarLineTrace.eval1DCLM_zero_lineTraceCLM_eq`: zero-crossing compatibility of traces for
  `ν > 1`.
* `PlanarLineTrace.lineTraceL2CLM_gaussian_ne_zero` and
  `PlanarLineTrace.exists_ne_zero_lineTraceCLM_eq_zero`: positive and negative nontriviality
  witnesses.

## References

* G. B. Folland, *Real Analysis: Modern Techniques and Their Applications*, 2nd ed., Wiley, 1999,
  §9.3.
* M. E. Taylor, *Partial Differential Equations I*, 2nd ed., Springer, 2011, Ch. 4.
-/

public section

noncomputable section

open MeasureTheory FourierTransform TemperedDistribution
open scoped ENNReal SchwartzMap BesselPotentialSpace LineDeriv Real ComplexInnerProductSpace

/-! ### Directional `L²` weak derivatives and 1D point evaluation -/

namespace BesselPotentialSpace

section LineDerivAndPartial

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

/-- On Schwartz functions, `BesselPotentialSpace.lineDerivCLM` agrees with the classical
directional derivative `LineDeriv.lineDerivOp`. -/
@[simp]
theorem lineDerivCLM_toBesselPotentialSpaceCLM (s : ℝ) (v : E) (φ : 𝓢(E, F)) :
    lineDerivCLM s v (SchwartzMap.toBesselPotentialSpaceCLM s 2 φ) =
      SchwartzMap.toBesselPotentialSpaceCLM (s - 1) 2 (∂_{v} φ) := by
  apply BesselPotentialSpace.ext
  rw [toDistr_lineDerivCLM, SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
    SchwartzMap.toDistr_toBesselPotentialSpaceCLM]
  exact TemperedDistribution.lineDerivOp_toTemperedDistributionCLM_eq (μ := (volume : Measure E))
    φ v

/-- The weak directional derivative from `H^{1}(E, F)` into `L²(E, F)`, obtained by composing
`lineDerivCLM 1 v : H^{1}(E, F) →L[ℂ] H^{1 - 1}(E, F)` with the canonical identification
`H^{1 - 1}(E, F) →L[ℂ] H^{0}(E, F) ≃ₗᵢ[ℂ] L²(E, F)`. -/
def partialDerivL2 (v : E) : H^{1}(E, F) →L[ℂ] Lp F 2 (volume : Measure E) :=
  ((toLpₗᵢ E F 0 2).toContinuousLinearEquiv :
      H^{0}(E, F) →L[ℂ] Lp F 2 (volume : Measure E)).comp
    ((inclusion (by norm_num : (0 : ℝ) ≤ 1 - 1)).comp (lineDerivCLM 1 v))

/-- Unfolding formula for `BesselPotentialSpace.partialDerivL2`. -/
theorem partialDerivL2_def (v : E) :
    partialDerivL2 (E := E) (F := F) v =
      ((toLpₗᵢ E F 0 2).toContinuousLinearEquiv :
          H^{0}(E, F) →L[ℂ] Lp F 2 (volume : Measure E)).comp
        ((inclusion (by norm_num : (0 : ℝ) ≤ 1 - 1)).comp (lineDerivCLM 1 v)) := by
  rfl

/-- Pointwise evaluation formula for `BesselPotentialSpace.partialDerivL2`. -/
@[simp]
theorem partialDerivL2_apply (v : E) (u : H^{1}(E, F)) :
    partialDerivL2 v u =
      (inclusion (by norm_num : (0 : ℝ) ≤ 1 - 1) (lineDerivCLM 1 v u)).toLp := by
  simp [partialDerivL2]

/-- On Schwartz functions, `partialDerivL2 v` yields the `L²` class of `∂_{v} φ`. -/
theorem partialDerivL2_toBesselPotentialSpaceCLM (v : E) (φ : 𝓢(E, F)) :
    partialDerivL2 v (SchwartzMap.toBesselPotentialSpaceCLM 1 2 φ) =
      (∂_{v} φ).toLp 2 volume := by
  rw [partialDerivL2_apply, lineDerivCLM_toBesselPotentialSpaceCLM,
    inclusion_toBesselPotentialSpaceCLM, SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero]

/-- As a tempered distribution, `partialDerivL2 v u` equals the distributional directional
derivative `∂_{v} u.toDistr`. -/
theorem toDistr_partialDerivL2 (v : E) (u : H^{1}(E, F)) :
    ((partialDerivL2 v u : Lp F 2 (volume : Measure E)) : 𝓢'(E, F)) = ∂_{v} u.toDistr := by
  rw [partialDerivL2_apply, toDistr_toLp_inclusion, toDistr_lineDerivCLM]

/-- Norm estimate `‖partialDerivL2 v u‖ ≤ 2π ‖v‖ ‖u‖`. -/
theorem norm_partialDerivL2_apply_le (v : E) (u : H^{1}(E, F)) :
    ‖partialDerivL2 v u‖ ≤ 2 * Real.pi * ‖v‖ * ‖u‖ := by
  rw [partialDerivL2_apply, norm_toLp_eq]
  exact (norm_inclusion_apply_le _ _).trans (norm_lineDerivCLM_apply_le 1 v u)

/-- Operator norm bound `‖partialDerivL2 v‖ ≤ 2π ‖v‖`. -/
theorem norm_partialDerivL2_le (v : E) :
    ‖partialDerivL2 (E := E) (F := F) v‖ ≤ 2 * Real.pi * ‖v‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
  exact norm_partialDerivL2_apply_le v u

end LineDerivAndPartial

section Eval1D

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

private lemma finrank_real_lt_two_mul {s : ℝ} (hs : 1 / 2 < s) :
    (Module.finrank ℝ ℝ : ℝ) < 2 * s := by
  simp only [Module.finrank_self, Nat.cast_one]
  linarith

/-- Continuous point evaluation at `y₀ : ℝ` on the 1D Bessel-potential Sobolev space `H^{s}(ℝ, F)`
for `s > 1 / 2`, obtained by evaluating the Sobolev embedding into `C₀(ℝ, F)`. -/
def eval1DCLM {s : ℝ} (hs : 1 / 2 < s) (y₀ : ℝ) : H^{s}(ℝ, F) →L[ℂ] F :=
  LinearMap.mkContinuous
    { toFun u := toZeroAtInftyCLM (finrank_real_lt_two_mul hs) u y₀
      map_add' u v := by simp
      map_smul' c u := by simp }
    ‖toZeroAtInftyCLM (E := ℝ) (F := F) (finrank_real_lt_two_mul hs)‖
    fun u ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hpt : ‖toZeroAtInftyCLM (finrank_real_lt_two_mul hs) u y₀‖ ≤
          ‖toZeroAtInftyCLM (finrank_real_lt_two_mul hs) u‖ := by
        rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
        exact (toZeroAtInftyCLM (finrank_real_lt_two_mul hs) u).toBCF.norm_coe_le_norm y₀
      exact hpt.trans (ContinuousLinearMap.le_opNorm _ u)

/-- Unfolding formula expressing `eval1DCLM` in terms of `toZeroAtInftyCLM`. -/
theorem eval1DCLM_eq_toZeroAtInftyCLM {s : ℝ} (hs : 1 / 2 < s)
    (hs' : (Module.finrank ℝ ℝ : ℝ) < 2 * s) (y₀ : ℝ) (u : H^{s}(ℝ, F)) :
    eval1DCLM hs y₀ u = toZeroAtInftyCLM hs' u y₀ := by
  rfl

/-- On Schwartz functions, `eval1DCLM hs y₀` equals pointwise evaluation `φ y₀`. -/
@[simp]
theorem eval1DCLM_toBesselPotentialSpaceCLM {s : ℝ} (hs : 1 / 2 < s) (y₀ : ℝ) (φ : 𝓢(ℝ, F)) :
    eval1DCLM hs y₀ (SchwartzMap.toBesselPotentialSpaceCLM s 2 φ) = φ y₀ :=
  toZeroAtInftyCLM_toBesselPotentialSpaceCLM (finrank_real_lt_two_mul hs) φ y₀

/-- Point evaluation `eval1DCLM` commutes with Sobolev inclusions `H^{s}(ℝ, F) ↪ H^{r}(ℝ, F)`. -/
@[simp]
theorem eval1DCLM_inclusion {r s : ℝ} (hr : 1 / 2 < r) (hrs : r ≤ s) (y₀ : ℝ)
    (u : H^{s}(ℝ, F)) :
    eval1DCLM hr y₀ (inclusion hrs u) = eval1DCLM (lt_of_lt_of_le hr hrs) y₀ u := by
  change toZeroAtInftyCLM _ (inclusion hrs u) y₀ = toZeroAtInftyCLM _ u y₀
  rw [toZeroAtInftyCLM_inclusion]

/-- If `u : H^{s}(ℝ, F)` (`s > 1 / 2`) has an almost-everywhere continuous representative `g`,
then `eval1DCLM hs y₀ u = g y₀`. -/
theorem eval1DCLM_eq_continuous_of_ae_eq {s : ℝ} (hs : 1 / 2 < s) (y₀ : ℝ) (u : H^{s}(ℝ, F))
    {g : ℝ → F} (hg : Continuous g)
    (hae : (inclusion (by linarith : (0 : ℝ) ≤ s) u).toLp =ᵐ[volume] g) :
    eval1DCLM hs y₀ u = g y₀ := by
  have hcont : Continuous (toZeroAtInftyCLM (finrank_real_lt_two_mul hs) u : ℝ → F) :=
    (toZeroAtInftyCLM (finrank_real_lt_two_mul hs) u).continuous
  have hae' : (toZeroAtInftyCLM (finrank_real_lt_two_mul hs) u : ℝ → F) =ᵐ[volume] g :=
    (inclusion_toLp_ae_eq_toZeroAtInftyCLM (finrank_real_lt_two_mul hs)
      (by linarith) u).symm.trans hae
  have heq : (toZeroAtInftyCLM (finrank_real_lt_two_mul hs) u : ℝ → F) = g :=
    (hcont.ae_eq_iff_eq (μ := volume) hg).mp hae'
  exact congrFun heq y₀

/-- Positive witness: evaluating the 1D standard Gaussian `x ↦ exp (-x ^ 2)` at `0` via
`eval1DCLM` yields `1`. -/
theorem eval1DCLM_gaussian_zero {s : ℝ} (hs : 1 / 2 < s) :
    eval1DCLM hs 0
      (SchwartzMap.toBesselPotentialSpaceCLM s 2
        (SchwartzMap.gaussian (V := ℝ) (b := 1) (by norm_num))) = (1 : ℂ) := by
  rw [eval1DCLM_toBesselPotentialSpaceCLM, SchwartzMap.gaussian_apply]
  simp

end Eval1D

end BesselPotentialSpace

/-! ### Planar affine line traces `H^{ν}(ℝ²) →L[ℂ] H^{ν - 1 / 2}(ℝ)` -/

namespace PlanarLineTrace

/-- Two-dimensional Euclidean space `ℝ²`. -/
abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

/-- Parametrization `s ↦ (s, a * s)` of the line of slope `a` through the origin in `ℝ²`. -/
def lineMap (a : ℝ) (s : ℝ) : E2 :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![s, a * s]

/-- Unfolding formula for `PlanarLineTrace.lineMap`. -/
theorem lineMap_def (a : ℝ) :
    lineMap a = fun s ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![s, a * s] := by
  rfl

/-- First coordinate of `lineMap a s`. -/
@[simp]
theorem lineMap_apply_zero (a s : ℝ) : lineMap a s 0 = s := by
  rfl

/-- Second coordinate of `lineMap a s`. -/
@[simp]
theorem lineMap_apply_one (a s : ℝ) : lineMap a s 1 = a * s := by
  rfl

/-- Every line `lineMap a` passes through the origin at `s = 0`. -/
@[simp]
theorem lineMap_zero (a : ℝ) : lineMap a 0 = 0 := by
  ext i
  fin_cases i <;> simp [lineMap]

/-- Continuity of the line parametrization `lineMap a`. -/
theorem continuous_lineMap (a : ℝ) : Continuous (lineMap a) := by
  unfold lineMap
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp ?_
  rw [continuous_pi_iff]
  intro i
  fin_cases i
  · exact continuous_id
  · exact continuous_const.mul continuous_id

/-- Explicit operator norm constant for the planar line trace operator `H^{ν}(ℝ²) → H^{ν - 1/2}(ℝ)`
along slope `a`. -/
def traceConst (a ν : ℝ) : ℝ :=
  Real.sqrt ((1 + a ^ 2) ^ (ν - 1) * ∫ u : ℝ, (1 + u ^ 2) ^ (-ν))

/-- Unfolding formula for `PlanarLineTrace.traceConst`. -/
theorem traceConst_def (a ν : ℝ) :
    traceConst a ν = Real.sqrt ((1 + a ^ 2) ^ (ν - 1) * ∫ u : ℝ, (1 + u ^ 2) ^ (-ν)) := by
  rfl

/-- `traceConst a ν` is nonnegative. -/
theorem traceConst_nonneg (a ν : ℝ) : 0 ≤ traceConst a ν :=
  Real.sqrt_nonneg _

/-! #### Private frequency-side geometry and kernel estimates -/

/-- The planar frequency shear `(η, p) ↦ (η - a * p, p)` on `ℝ × ℝ`. -/
private def shearProdEquiv (a : ℝ) : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) where
  toFun q := (q.1 - a * q.2, q.2)
  invFun q := (q.1 + a * q.2, q.2)
  left_inv q := Prod.ext (by dsimp; ring) rfl
  right_inv q := Prod.ext (by dsimp; ring) rfl
  measurable_toFun :=
    (measurable_fst.sub (measurable_const.mul measurable_snd)).prodMk measurable_snd
  measurable_invFun :=
    (measurable_fst.add (measurable_const.mul measurable_snd)).prodMk measurable_snd

/-- The shear `(η, p) ↦ (η - a * p, p)` preserves product Lebesgue measure on `ℝ × ℝ`. -/
private lemma measurePreserving_shearProdEquiv (a : ℝ) :
    MeasurePreserving (shearProdEquiv a) volume volume := by
  refine ⟨(shearProdEquiv a).measurable, ?_⟩
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply (shearProdEquiv a).measurable hs]
  have h1 : volume ((shearProdEquiv a) ⁻¹' s) =
      ∫⁻ q : ℝ × ℝ, (s.indicator 1 ∘ shearProdEquiv a) q ∂volume := by
    rw [← lintegral_indicator_one (hs.preimage (shearProdEquiv a).measurable)]
    rfl
  rw [h1, Measure.volume_eq_prod, lintegral_prod_symm _
    ((measurable_one.indicator hs).comp (shearProdEquiv a).measurable).aemeasurable]
  have h2 : ∀ p : ℝ, (∫⁻ η : ℝ, s.indicator 1 (η - a * p, p) ∂volume) =
      ∫⁻ k : ℝ, s.indicator 1 (k, p) ∂volume := fun p ↦
    lintegral_sub_right_eq_self (fun k : ℝ ↦ s.indicator 1 (k, p)) (a * p)
  simp_rw [Function.comp_apply, shearProdEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, h2]
  rw [← lintegral_prod_symm _ (measurable_one.indicator hs).aemeasurable, ← Measure.volume_eq_prod,
    lintegral_indicator_one hs]

/-- Measurable equivalence `(η, p) ↦ (η - a * p, p)` from `ℝ × ℝ` to `E2`. -/
private def shearEquiv (a : ℝ) : (ℝ × ℝ) ≃ᵐ E2 :=
  ((shearProdEquiv a).trans MeasurableEquiv.finTwoArrow.symm).trans
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

private lemma shearEquiv_apply (a : ℝ) (q : ℝ × ℝ) :
    shearEquiv a q = (EuclideanSpace.equiv (Fin 2) ℝ).symm ![q.1 - a * q.2, q.2] := by
  ext i
  fin_cases i <;> rfl

private lemma norm_sq_shearEquiv (a : ℝ) (η p : ℝ) :
    ‖shearEquiv a (η, p)‖ ^ 2 = (η - a * p) ^ 2 + p ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, shearEquiv_apply]

private lemma inner_lineMap_shearEquiv (a s η p : ℝ) :
    inner ℝ (lineMap a s) (shearEquiv a (η, p)) = s * η := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two, lineMap, shearEquiv_apply]
  ring

/-- The measurable equivalence `shearEquiv a : ℝ × ℝ ≃ᵐ E2` preserves Lebesgue measure. -/
private lemma measurePreserving_shearEquiv (a : ℝ) :
    MeasurePreserving (shearEquiv a) volume volume := by
  have h1 : MeasurePreserving (shearProdEquiv a) volume volume :=
    measurePreserving_shearProdEquiv a
  have h2 : MeasurePreserving (MeasurableEquiv.finTwoArrow (α := ℝ)).symm volume volume :=
    (volume_preserving_finTwoArrow ℝ).symm
  have h3 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)) volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin 2)).symm
  exact h3.comp (h2.comp h1)

private lemma ae_aestronglyMeasurable_slice {f : ℝ × ℝ → ℂ}
    (hf : AEStronglyMeasurable f (volume.prod volume)) :
    ∀ᵐ η ∂(volume : Measure ℝ), AEStronglyMeasurable (fun p : ℝ ↦ f (η, p)) volume := by
  obtain ⟨g, hg, hfg⟩ := hf
  refine (Measure.ae_ae_of_ae_prod hfg).mono fun η hη ↦ ?_
  have hg' : StronglyMeasurable (fun p : ℝ ↦ g (η, p)) :=
    hg.comp_measurable (measurable_const.prodMk measurable_id)
  exact hg'.aestronglyMeasurable.congr (Filter.EventuallyEq.symm hη)

/-- The trace kernel `K_a(η, p) = (1 + η^2)^((ν - 1/2)/2) * (1 + (η - a*p)^2 + p^2)^(-ν/2)`. -/
private def traceKernel (a ν η p : ℝ) : ℝ :=
  (1 + η ^ 2) ^ ((ν - 1 / 2) / 2) * (1 + (η - a * p) ^ 2 + p ^ 2) ^ (-ν / 2)

private lemma traceKernel_nonneg (a ν η p : ℝ) : 0 ≤ traceKernel a ν η p := by
  unfold traceKernel
  positivity

private lemma traceKernel_sq (a ν η p : ℝ) :
    traceKernel a ν η p ^ 2 =
      (1 + η ^ 2) ^ (ν - 1 / 2) * (1 + (η - a * p) ^ 2 + p ^ 2) ^ (-ν) := by
  unfold traceKernel
  rw [mul_pow, ← Real.rpow_mul_natCast (by positivity),
    ← Real.rpow_mul_natCast (by positivity)]
  congr 2 <;> norm_num

private lemma continuous_traceKernel (a ν : ℝ) :
    Continuous (fun q : ℝ × ℝ ↦ traceKernel a ν q.1 q.2) := by
  unfold traceKernel
  refine Continuous.mul ?_ ?_
  · exact Continuous.rpow_const (by fun_prop) fun q ↦ Or.inl (by positivity)
  · exact Continuous.rpow_const (by fun_prop) fun q ↦ Or.inl (by positivity)

private lemma integrable_one_add_sq_rpow_neg {ν : ℝ} (hν : 1 / 2 < ν) :
    Integrable (fun u : ℝ ↦ (1 + u ^ 2) ^ (-ν)) volume := by
  have h : Integrable (fun u : ℝ ↦ (1 + ‖u‖ ^ 2) ^ (-(2 * ν) / 2)) (volume : Measure ℝ) :=
    integrable_rpow_neg_one_add_norm_sq (E := ℝ) (r := 2 * ν) (by simp; linarith)
  refine h.congr (.of_forall fun u ↦ ?_)
  simp only [Real.norm_eq_abs, sq_abs]
  congr 1
  ring

private lemma quadratic_lower_bound (a η p : ℝ) :
    (1 + a ^ 2)⁻¹ * (1 + η ^ 2) *
        (1 + ((1 + a ^ 2) / Real.sqrt (1 + η ^ 2) * (p - a * η / (1 + a ^ 2))) ^ 2) ≤
      1 + (η - a * p) ^ 2 + p ^ 2 := by
  have ha : (0 : ℝ) < 1 + a ^ 2 := by positivity
  have hη : (0 : ℝ) < 1 + η ^ 2 := by positivity
  have hsq : Real.sqrt (1 + η ^ 2) ^ 2 = 1 + η ^ 2 := Real.sq_sqrt hη.le
  have ha_ne : 1 + a ^ 2 ≠ 0 := ha.ne'
  have hη_ne : 1 + η ^ 2 ≠ 0 := hη.ne'
  have hlhs :
      (1 + a ^ 2)⁻¹ * (1 + η ^ 2) *
          (1 + ((1 + a ^ 2) / Real.sqrt (1 + η ^ 2) * (p - a * η / (1 + a ^ 2))) ^ 2) =
        (1 + a ^ 2)⁻¹ + η ^ 2 / (1 + a ^ 2) +
          (1 + a ^ 2) * (p - a * η / (1 + a ^ 2)) ^ 2 := by
    rw [mul_pow, div_pow, hsq]
    field_simp [ha_ne, hη_ne]
  have hrhs :
      1 + (η - a * p) ^ 2 + p ^ 2 =
        1 + η ^ 2 / (1 + a ^ 2) + (1 + a ^ 2) * (p - a * η / (1 + a ^ 2)) ^ 2 := by
    field_simp [ha_ne]
    ring
  rw [hlhs, hrhs]
  have hinv : (1 + a ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
  linarith

/-- Uniform `L²` energy bound for the frequency-side trace kernel along every frequency `η`. -/
private lemma lintegral_enorm_traceKernel_sq_le (a : ℝ) {ν : ℝ} (hν : 1 / 2 < ν) (η : ℝ) :
    ∫⁻ p : ℝ, ‖traceKernel a ν η p‖ₑ ^ 2 ∂volume ≤ ENNReal.ofReal (traceConst a ν ^ 2) := by
  have ha : (0 : ℝ) < 1 + a ^ 2 := by positivity
  have hη : (0 : ℝ) < 1 + η ^ 2 := by positivity
  have hR : (0 : ℝ) < Real.sqrt (1 + η ^ 2) := Real.sqrt_pos.mpr hη
  set c : ℝ := (1 + a ^ 2) / Real.sqrt (1 + η ^ 2)
  set p₀ : ℝ := a * η / (1 + a ^ 2)
  have hc : 0 < c := div_pos ha hR
  have hpt : ∀ p : ℝ,
      traceKernel a ν η p ^ 2 ≤
        (1 + η ^ 2) ^ (ν - 1 / 2) * ((1 + a ^ 2) ^ ν * (1 + η ^ 2) ^ (-ν)) *
          (1 + (c * (p - p₀)) ^ 2) ^ (-ν) := by
    intro p
    rw [traceKernel_sq]
    have hq := quadratic_lower_bound a η p
    have hbase : 0 < (1 + a ^ 2)⁻¹ * (1 + η ^ 2) * (1 + (c * (p - p₀)) ^ 2) := by positivity
    have hrpow : (1 + (η - a * p) ^ 2 + p ^ 2) ^ (-ν) ≤
        ((1 + a ^ 2)⁻¹ * (1 + η ^ 2) * (1 + (c * (p - p₀)) ^ 2)) ^ (-ν) :=
      Real.rpow_le_rpow_of_nonpos hbase hq (by linarith)
    have hsplit :
        ((1 + a ^ 2)⁻¹ * (1 + η ^ 2) * (1 + (c * (p - p₀)) ^ 2)) ^ (-ν) =
          ((1 + a ^ 2) ^ ν * (1 + η ^ 2) ^ (-ν)) * (1 + (c * (p - p₀)) ^ 2) ^ (-ν) := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        Real.inv_rpow ha.le, Real.rpow_neg ha.le, inv_inv]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hrpow.trans_eq hsplit) (by positivity)
  have hint_base : Integrable (fun u : ℝ ↦ (1 + u ^ 2) ^ (-ν)) volume :=
    integrable_one_add_sq_rpow_neg hν
  have hint_comp : Integrable (fun p : ℝ ↦ (1 + (c * (p - p₀)) ^ 2) ^ (-ν)) volume :=
    (hint_base.comp_mul_left' hc.ne').comp_sub_right p₀
  have hint_dom : Integrable (fun p : ℝ ↦
      (1 + η ^ 2) ^ (ν - 1 / 2) * ((1 + a ^ 2) ^ ν * (1 + η ^ 2) ^ (-ν)) *
        (1 + (c * (p - p₀)) ^ 2) ^ (-ν)) volume :=
    hint_comp.const_mul _
  have hdom_int :
      ∫ p : ℝ,
          (1 + η ^ 2) ^ (ν - 1 / 2) * ((1 + a ^ 2) ^ ν * (1 + η ^ 2) ^ (-ν)) *
            (1 + (c * (p - p₀)) ^ 2) ^ (-ν) =
        (1 + a ^ 2) ^ (ν - 1) * ∫ u : ℝ, (1 + u ^ 2) ^ (-ν) := by
    have hshift :
        ∫ p : ℝ, (1 + (c * (p - p₀)) ^ 2) ^ (-ν) =
          ∫ x : ℝ, (1 + (c * x) ^ 2) ^ (-ν) := by
      simpa only [sub_eq_add_neg] using
        integral_add_right_eq_self (fun x : ℝ ↦ (1 + (c * x) ^ 2) ^ (-ν)) (-p₀)
    rw [integral_const_mul, hshift,
      Measure.integral_comp_mul_left (fun u ↦ (1 + u ^ 2) ^ (-ν)) c]
    simp only [abs_of_pos (inv_pos.mpr hc), smul_eq_mul, ← mul_assoc]
    congr 1
    have hsqrt : Real.sqrt (1 + η ^ 2) = (1 + η ^ 2) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
    have h1 : (1 + η ^ 2) ^ (ν - 1 / 2) * (1 + η ^ 2) ^ (-ν) * (1 + η ^ 2) ^ (1 / 2 : ℝ) = 1 := by
      rw [← Real.rpow_add hη, ← Real.rpow_add hη]
      have : ν - 1 / 2 + -ν + 1 / 2 = 0 := by ring
      rw [this, Real.rpow_zero]
    have h2 : (1 + a ^ 2) ^ ν * (1 + a ^ 2)⁻¹ = (1 + a ^ 2) ^ (ν - 1) := by
      rw [Real.rpow_sub ha, Real.rpow_one, div_eq_mul_inv]
    have hc_inv : c⁻¹ = Real.sqrt (1 + η ^ 2) * (1 + a ^ 2)⁻¹ := by
      dsimp only [c]
      rw [inv_div, div_eq_mul_inv]
    calc
      (1 + η ^ 2) ^ (ν - 1 / 2) * (1 + a ^ 2) ^ ν * (1 + η ^ 2) ^ (-ν) * c⁻¹
          = ((1 + η ^ 2) ^ (ν - 1 / 2) * (1 + η ^ 2) ^ (-ν) * Real.sqrt (1 + η ^ 2)) *
              ((1 + a ^ 2) ^ ν * (1 + a ^ 2)⁻¹) := by
            rw [hc_inv]; ring
      _ = 1 * (1 + a ^ 2) ^ (ν - 1) := by rw [hsqrt, h1, h2]
      _ = (1 + a ^ 2) ^ (ν - 1) := one_mul _
  have hint_sq : Integrable (fun p : ℝ ↦ traceKernel a ν η p ^ 2) volume := by
    refine hint_dom.mono' ?_ (.of_forall fun p ↦ ?_)
    · exact (((continuous_traceKernel a ν).comp
        (continuous_const.prodMk continuous_id)).pow 2).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hpt p
  have hle_int : ∫ p : ℝ, traceKernel a ν η p ^ 2 ≤
      (1 + a ^ 2) ^ (ν - 1) * ∫ u : ℝ, (1 + u ^ 2) ^ (-ν) :=
    (integral_mono hint_sq hint_dom hpt).trans_eq hdom_int
  have hconst_sq : traceConst a ν ^ 2 = (1 + a ^ 2) ^ (ν - 1) * ∫ u : ℝ, (1 + u ^ 2) ^ (-ν) := by
    rw [traceConst_def, Real.sq_sqrt]
    exact mul_nonneg (by positivity) (integral_nonneg fun _ ↦ by positivity)
  have hlint : ∫⁻ p : ℝ, ‖traceKernel a ν η p‖ₑ ^ 2 ∂volume =
      ENNReal.ofReal (∫ p : ℝ, traceKernel a ν η p ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_sq (.of_forall fun _ ↦ sq_nonneg _)]
    refine lintegral_congr fun p ↦ ?_
    rw [Real.eNorm_eq_ofReal (traceKernel_nonneg a ν η p), ← ENNReal.ofReal_pow
      (traceKernel_nonneg a ν η p)]
  rw [hlint, hconst_sq]
  exact ENNReal.ofReal_le_ofReal hle_int

/-- Raw frequency-side trace integral `T_a(w)(η) = ∫ p, K_a(η, p) * w (η - a*p, p) dp`. -/
private def freqTraceFun (a ν : ℝ) (w : E2 → ℂ) (η : ℝ) : ℂ :=
  ∫ p : ℝ, (traceKernel a ν η p : ℂ) * w (shearEquiv a (η, p))

private lemma aestronglyMeasurable_freqTraceFun (a ν : ℝ) {w : E2 → ℂ}
    (hw : AEStronglyMeasurable w volume) :
    AEStronglyMeasurable (freqTraceFun a ν w) volume := by
  have hw_comp : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ w (shearEquiv a q))
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact hw.comp_measurePreserving (measurePreserving_shearEquiv a)
  have hk_meas : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ (traceKernel a ν q.1 q.2 : ℂ))
      (volume.prod volume) :=
    (Complex.continuous_ofReal.comp (continuous_traceKernel a ν)).aestronglyMeasurable
  exact (hk_meas.mul hw_comp).integral_prod_right'

/-- Pointwise `ℝ≥0∞` Cauchy–Schwarz bound for `freqTraceFun`. -/
private lemma enorm_freqTraceFun_sq_le (a : ℝ) {ν : ℝ} (hν : 1 / 2 < ν)
    {w : E2 → ℂ} (η : ℝ)
    (hwη : AEMeasurable (fun p : ℝ ↦ ‖w (shearEquiv a (η, p))‖ₑ) volume) :
    ‖freqTraceFun a ν w η‖ₑ ^ 2 ≤
      ENNReal.ofReal (traceConst a ν ^ 2) * ∫⁻ p : ℝ, ‖w (shearEquiv a (η, p))‖ₑ ^ 2 ∂volume := by
  have hk_meas : AEMeasurable (fun p : ℝ ↦ ‖traceKernel a ν η p‖ₑ) volume :=
    ((continuous_traceKernel a ν).comp
      (continuous_const.prodMk continuous_id)).aestronglyMeasurable.eNorm
  have h1 : ‖freqTraceFun a ν w η‖ₑ ≤
      ∫⁻ p : ℝ, ‖traceKernel a ν η p‖ₑ * ‖w (shearEquiv a (η, p))‖ₑ ∂volume := by
    refine (eNorm_integral_le_lintegral_eNorm _).trans_eq ?_
    refine lintegral_congr fun p ↦ ?_
    rw [eNorm_mul]
    congr 1
    simp [eNorm_eq_nnNorm, Complex.nnNorm_real]
  have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two hk_meas hwη
  simp only [ENNReal.rpow_two] at hcs
  have h2 : ‖freqTraceFun a ν w η‖ₑ ^ 2 ≤
      (∫⁻ p : ℝ, ‖traceKernel a ν η p‖ₑ ^ 2 ∂volume) *
        (∫⁻ p : ℝ, ‖w (shearEquiv a (η, p))‖ₑ ^ 2 ∂volume) := by
    calc
      ‖freqTraceFun a ν w η‖ₑ ^ 2
          ≤ ((∫⁻ p : ℝ, ‖traceKernel a ν η p‖ₑ ^ 2 ∂volume) ^ (1 / 2 : ℝ) *
              (∫⁻ p : ℝ, ‖w (shearEquiv a (η, p))‖ₑ ^ 2 ∂volume) ^ (1 / 2 : ℝ)) ^ 2 := by
            gcongr; exact h1.trans hcs
      _ = ((∫⁻ p : ℝ, ‖traceKernel a ν η p‖ₑ ^ 2 ∂volume) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) *
            ((∫⁻ p : ℝ, ‖w (shearEquiv a (η, p))‖ₑ ^ 2 ∂volume) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) := by
            rw [mul_pow]; simp only [ENNReal.rpow_two]
      _ = (∫⁻ p : ℝ, ‖traceKernel a ν η p‖ₑ ^ 2 ∂volume) *
            (∫⁻ p : ℝ, ‖w (shearEquiv a (η, p))‖ₑ ^ 2 ∂volume) := by
            rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul]; norm_num
  calc
    ‖freqTraceFun a ν w η‖ₑ ^ 2
        ≤ (∫⁻ p : ℝ, ‖traceKernel a ν η p‖ₑ ^ 2 ∂volume) *
            (∫⁻ p : ℝ, ‖w (shearEquiv a (η, p))‖ₑ ^ 2 ∂volume) := h2
    _ ≤ ENNReal.ofReal (traceConst a ν ^ 2) *
          ∫⁻ p : ℝ, ‖w (shearEquiv a (η, p))‖ₑ ^ 2 ∂volume := by
        gcongr
        exact lintegral_enorm_traceKernel_sq_le a hν η

/-- `L²` norm estimate for `freqTraceFun`. -/
private lemma eLpNorm_freqTraceFun_le (a : ℝ) {ν : ℝ} (hν : 1 / 2 < ν)
    {w : E2 → ℂ} (hw : MemLp w 2 volume) :
    eLpNorm (freqTraceFun a ν w) 2 volume ≤
      ENNReal.ofReal (traceConst a ν) * eLpNorm w 2 volume := by
  have hw_comp : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ w (shearEquiv a q))
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact hw.aestronglyMeasurable.comp_measurePreserving (measurePreserving_shearEquiv a)
  have hw_ae_meas : ∀ᵐ η ∂(volume : Measure ℝ),
      AEMeasurable (fun p : ℝ ↦ ‖w (shearEquiv a (η, p))‖ₑ) volume :=
    (ae_aestronglyMeasurable_slice hw_comp).mono fun _ h ↦ h.eNorm
  have hlint : ∫⁻ η : ℝ, ‖freqTraceFun a ν w η‖ₑ ^ 2 ∂volume ≤
      ENNReal.ofReal (traceConst a ν ^ 2) * ∫⁻ ξ : E2, ‖w ξ‖ₑ ^ 2 ∂volume := by
    calc
      ∫⁻ η : ℝ, ‖freqTraceFun a ν w η‖ₑ ^ 2 ∂volume
          ≤ ∫⁻ η : ℝ, ENNReal.ofReal (traceConst a ν ^ 2) *
              (∫⁻ p : ℝ, ‖w (shearEquiv a (η, p))‖ₑ ^ 2 ∂volume) ∂volume := by
            refine lintegral_mono_ae (hw_ae_meas.mono fun η hη ↦
              enorm_freqTraceFun_sq_le a hν η hη)
      _ = ENNReal.ofReal (traceConst a ν ^ 2) *
            ∫⁻ η : ℝ, (∫⁻ p : ℝ, ‖w (shearEquiv a (η, p))‖ₑ ^ 2 ∂volume) ∂volume :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (traceConst a ν ^ 2) *
            ∫⁻ q : ℝ × ℝ, ‖w (shearEquiv a q)‖ₑ ^ 2 ∂(volume.prod volume) := by
            rw [← lintegral_prod _ (hw_comp.eNorm.pow_const 2)]
      _ = ENNReal.ofReal (traceConst a ν ^ 2) * ∫⁻ ξ : E2, ‖w ξ‖ₑ ^ 2 ∂volume := by
            rw [← Measure.volume_eq_prod,
              (measurePreserving_shearEquiv a).lintegral_comp_emb
                (shearEquiv a).measurableEmbedding (fun ξ ↦ ‖w ξ‖ₑ ^ 2)]
  rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num)
      (aestronglyMeasurable_freqTraceFun a ν hw.aestronglyMeasurable),
    eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hw.aestronglyMeasurable,
    eLpNorm'_eq_lintegral_eNorm, eLpNorm'_eq_lintegral_eNorm]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two, one_div]
  calc
    (∫⁻ η : ℝ, ‖freqTraceFun a ν w η‖ₑ ^ 2 ∂volume) ^ (2⁻¹ : ℝ)
        ≤ (ENNReal.ofReal (traceConst a ν ^ 2) *
            ∫⁻ ξ : E2, ‖w ξ‖ₑ ^ 2 ∂volume) ^ (2⁻¹ : ℝ) := by gcongr
    _ = ENNReal.ofReal (traceConst a ν ^ 2) ^ (2⁻¹ : ℝ) *
          (∫⁻ ξ : E2, ‖w ξ‖ₑ ^ 2 ∂volume) ^ (2⁻¹ : ℝ) :=
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
    _ = ENNReal.ofReal (traceConst a ν) *
          (∫⁻ ξ : E2, ‖w ξ‖ₑ ^ 2 ∂volume) ^ (2⁻¹ : ℝ) := by
          congr 1
          rw [ENNReal.ofReal_pow (traceConst_nonneg a ν), ← ENNReal.rpow_natCast,
            ← ENNReal.rpow_mul]
          norm_num

private lemma memLp_freqTraceFun (a : ℝ) {ν : ℝ} (hν : 1 / 2 < ν)
    {w : E2 → ℂ} (hw : MemLp w 2 volume) :
    MemLp (freqTraceFun a ν w) 2 volume :=
  (eLpNorm_freqTraceFun_le a hν hw).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hw.eLpNorm_lt_top)

/-- For almost every `η`, the slice integrand `p ↦ K_a(η, p) * w (η - a*p, p)` is integrable. -/
private lemma ae_integrable_traceKernel_mul (a : ℝ) {ν : ℝ} (hν : 1 / 2 < ν)
    {w : E2 → ℂ} (hw : MemLp w 2 volume) :
    ∀ᵐ η ∂(volume : Measure ℝ),
      Integrable (fun p : ℝ ↦ (traceKernel a ν η p : ℂ) * w (shearEquiv a (η, p))) volume := by
  have hw_comp : MemLp (fun q : ℝ × ℝ ↦ w (shearEquiv a q)) 2 (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact hw.comp_measurePreserving (measurePreserving_shearEquiv a)
  have hmeas_slice : ∀ᵐ η ∂(volume : Measure ℝ),
      AEStronglyMeasurable (fun p : ℝ ↦ w (shearEquiv a (η, p))) volume :=
    ae_aestronglyMeasurable_slice hw_comp.aestronglyMeasurable
  have hfin_int : ∫⁻ η : ℝ, (∫⁻ p : ℝ, ‖w (shearEquiv a (η, p))‖ₑ ^ 2 ∂volume) ∂volume < ⊤ := by
    rw [← lintegral_prod _ (hw_comp.aestronglyMeasurable.eNorm.pow_const 2)]
    have hlt := hw_comp.eLpNorm_lt_top
    rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hw_comp.aestronglyMeasurable,
      eLpNorm'_eq_lintegral_eNorm] at hlt
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two, one_div] at hlt
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at hlt
    exact lt_irrefl ⊤ hlt
  have hfin_slice : ∀ᵐ η ∂(volume : Measure ℝ),
      ∫⁻ p : ℝ, ‖w (shearEquiv a (η, p))‖ₑ ^ 2 ∂volume < ⊤ :=
    ae_lt_top' (AEMeasurable.lintegral_prod_right'
      (hw_comp.aestronglyMeasurable.eNorm.pow_const 2)) hfin_int.ne
  filter_upwards [hmeas_slice, hfin_slice] with η hηm hηf
  have hk_meas : AEStronglyMeasurable (fun p : ℝ ↦ (traceKernel a ν η p : ℂ)) volume :=
    (Complex.continuous_ofReal.comp ((continuous_traceKernel a ν).comp
      (continuous_const.prodMk continuous_id))).aestronglyMeasurable
  refine ⟨hk_meas.mul hηm, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
    hk_meas.eNorm hηm.eNorm
  simp only [ENNReal.rpow_two, one_div] at hcs
  have hconv : ∫⁻ p : ℝ, ‖(traceKernel a ν η p : ℂ) * w (shearEquiv a (η, p))‖ₑ ∂volume =
      ∫⁻ p : ℝ, ‖(traceKernel a ν η p : ℂ)‖ₑ * ‖w (shearEquiv a (η, p))‖ₑ ∂volume :=
    lintegral_congr fun p ↦ eNorm_mul _ _
  rw [hconv]
  refine hcs.trans_lt (ENNReal.mul_lt_top ?_ ?_)
  · refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_
    have hk2 : ∫⁻ p : ℝ, ‖(traceKernel a ν η p : ℂ)‖ₑ ^ 2 ∂volume ≤
        ENNReal.ofReal (traceConst a ν ^ 2) := by
      have hsame : (fun p : ℝ ↦ ‖(traceKernel a ν η p : ℂ)‖ₑ ^ 2) =
          fun p : ℝ ↦ ‖traceKernel a ν η p‖ₑ ^ 2 := by
        ext p; simp [eNorm_eq_nnNorm, Complex.nnNorm_real]
      rw [hsame]
      exact lintegral_enorm_traceKernel_sq_le a hν η
    exact (hk2.trans_lt ENNReal.ofReal_lt_top).ne
  · exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hηf.ne

/-- Continuous linear operator `L²(E2) →L[ℂ] L²(ℝ)` implementing the planar line trace on the
Fourier side. -/
private def freqTraceCLM (a : ℝ) {ν : ℝ} (hν : 1 / 2 < ν) :
    Lp ℂ 2 (volume : Measure E2) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  LinearMap.mkContinuous
    { toFun w := (memLp_freqTraceFun a hν (Lp.memLp w)).toLp (freqTraceFun a ν w)
      map_add' w₁ w₂ := by
        apply Lp.ext
        filter_upwards [(memLp_freqTraceFun a hν (Lp.memLp (w₁ + w₂))).coeFn_toLp,
          Lp.coeFn_add ((memLp_freqTraceFun a hν (Lp.memLp w₁)).toLp _)
            ((memLp_freqTraceFun a hν (Lp.memLp w₂)).toLp _),
          (memLp_freqTraceFun a hν (Lp.memLp w₁)).coeFn_toLp,
          (memLp_freqTraceFun a hν (Lp.memLp w₂)).coeFn_toLp,
          ae_integrable_traceKernel_mul a hν (Lp.memLp w₁),
          ae_integrable_traceKernel_mul a hν (Lp.memLp w₂),
          Measure.ae_ae_of_ae_prod (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
            (p := fun q : ℝ × ℝ ↦
              (w₁ + w₂ : Lp ℂ 2 volume) (shearEquiv a q) =
                w₁ (shearEquiv a q) + w₂ (shearEquiv a q)) (by
              rw [← Measure.volume_eq_prod]
              exact (measurePreserving_shearEquiv a).quasiMeasurePreserving.ae
                (Lp.coeFn_add w₁ w₂))]
          with η h12 hadd h1 h2 hi1 hi2 hslice
        rw [h12, hadd, Pi.add_apply, h1, h2]
        unfold freqTraceFun
        rw [← integral_add hi1 hi2]
        refine integral_congr_ae (hslice.mono fun p hp ↦ ?_)
        dsimp only
        rw [hp, mul_add]
      map_smul' c w := by
        apply Lp.ext
        filter_upwards [(memLp_freqTraceFun a hν (Lp.memLp (c • w))).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_freqTraceFun a hν (Lp.memLp w)).toLp _),
          (memLp_freqTraceFun a hν (Lp.memLp w)).coeFn_toLp,
          Measure.ae_ae_of_ae_prod (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
            (p := fun q : ℝ × ℝ ↦
              (c • w : Lp ℂ 2 volume) (shearEquiv a q) = c * w (shearEquiv a q)) (by
              rw [← Measure.volume_eq_prod]
              exact (measurePreserving_shearEquiv a).quasiMeasurePreserving.ae
                (Lp.coeFn_smul c w))]
          with η hcw hsmul hw hslice
        rw [hcw, RingHom.id_apply, hsmul, Pi.smul_apply, hw, smul_eq_mul]
        unfold freqTraceFun
        rw [← integral_const_mul]
        refine integral_congr_ae (hslice.mono fun p hp ↦ ?_)
        dsimp only
        rw [hp]
        ring }
    (traceConst a ν)
    fun w ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [Lp.norm_def, Lp.norm_def,
        eLpNorm_congr_ae (memLp_freqTraceFun a hν (Lp.memLp w)).coeFn_toLp]
      have h := eLpNorm_freqTraceFun_le a hν (Lp.memLp w)
      have hto := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp w).eLpNorm_lt_top.ne) h
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (traceConst_nonneg a ν)] at hto

private lemma norm_freqTraceCLM_le (a : ℝ) {ν : ℝ} (hν : 1 / 2 < ν) :
    ‖freqTraceCLM a hν‖ ≤ traceConst a ν :=
  LinearMap.mkContinuous_norm_le _ (traceConst_nonneg a ν) _

/-! #### Public planar affine line trace operators -/

/-- The planar affine line trace operator `H^{ν}(ℝ²) →L[ℂ] H^{ν - 1 / 2}(ℝ)` along the line
`s ↦ (s, a * s)` for Sobolev order `ν > 1 / 2`. -/
def lineTraceCLM (a : ℝ) {ν : ℝ} (hν : 1 / 2 < ν) :
    H^{ν}(E2) →L[ℂ] H^{ν - 1 / 2}(ℝ) :=
  ((BesselPotentialSpace.toLpₗᵢ ℝ ℂ (ν - 1 / 2) 2).symm.toContinuousLinearEquiv :
      Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] H^{ν - 1 / 2}(ℝ)).comp
    (((Lp.fourierTransformₗᵢ (E := ℝ) (F := ℂ)).symm.toContinuousLinearEquiv :
        Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)).comp
      ((freqTraceCLM a hν).comp
        (((Lp.fourierTransformₗᵢ (E := E2) (F := ℂ)).toContinuousLinearEquiv :
            Lp ℂ 2 (volume : Measure E2) →L[ℂ] Lp ℂ 2 (volume : Measure E2)).comp
          ((BesselPotentialSpace.toLpₗᵢ E2 ℂ ν 2).toContinuousLinearEquiv :
            H^{ν}(E2) →L[ℂ] Lp ℂ 2 (volume : Measure E2)))))

/-- Frequency-domain representation of `lineTraceCLM`: for every `u : H^{ν}(ℝ²)`, the Fourier
transform of `(lineTraceCLM a hν u).toLp` equals almost everywhere
`η ↦ (1 + η ^ 2) ^ ((ν - 1 / 2) / 2) * ∫ p, (1 + (η - a * p) ^ 2 + p ^ 2) ^ (-ν / 2) *
(𝓕 u.toLp) (η - a * p, p)`. -/
theorem fourier_toLp_lineTraceCLM (a : ℝ) {ν : ℝ} (hν : 1 / 2 < ν) (u : H^{ν}(E2)) :
    (𝓕 (lineTraceCLM a hν u).toLp : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume]
      fun η : ℝ ↦
        (((1 + η ^ 2) ^ ((ν - 1 / 2) / 2) : ℝ) : ℂ) *
          ∫ p : ℝ,
            (((1 + (η - a * p) ^ 2 + p ^ 2) ^ (-ν / 2) : ℝ) : ℂ) *
              (𝓕 u.toLp : Lp ℂ 2 (volume : Measure E2))
                ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![η - a * p, p]) := by
  have h1 : (𝓕 (lineTraceCLM a hν u).toLp : Lp ℂ 2 (volume : Measure ℝ)) =
      freqTraceCLM a hν (𝓕 u.toLp) := by
    unfold lineTraceCLM
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, BesselPotentialSpace.toLpₗᵢ_apply]
    rw [← BesselPotentialSpace.toLpₗᵢ_apply, LinearIsometryEquiv.apply_symm_apply]
    exact (Lp.fourierTransformₗᵢ (E := ℝ) (F := ℂ)).apply_symm_apply _
  rw [h1]
  have hcoe : (freqTraceCLM a hν (𝓕 u.toLp) : ℝ → ℂ) =ᵐ[volume]
      freqTraceFun a ν ((𝓕 u.toLp : Lp ℂ 2 (volume : Measure E2)) : E2 → ℂ) :=
    (memLp_freqTraceFun a hν (Lp.memLp (𝓕 u.toLp))).coeFn_toLp
  refine hcoe.mono fun η hη ↦ ?_
  dsimp only
  rw [hη]
  unfold freqTraceFun traceKernel
  rw [← integral_const_mul]
  congr 1
  funext p
  rw [shearEquiv_apply]
  push_cast
  ring

/-- Operator norm bound `‖lineTraceCLM a hν‖ ≤ traceConst a ν`. -/
theorem norm_lineTraceCLM_le (a : ℝ) {ν : ℝ} (hν : 1 / 2 < ν) :
    ‖lineTraceCLM a hν‖ ≤ traceConst a ν := by
  refine ContinuousLinearMap.opNorm_le_bound _ (traceConst_nonneg a ν) fun u ↦ ?_
  have hnorm : ‖lineTraceCLM a hν u‖ = ‖freqTraceCLM a hν (𝓕 u.toLp)‖ := by
    unfold lineTraceCLM
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, LinearIsometryEquiv.norm_map,
      BesselPotentialSpace.toLpₗᵢ_apply]
    rfl
  rw [hnorm]
  calc
    ‖freqTraceCLM a hν (𝓕 u.toLp)‖
        ≤ ‖freqTraceCLM a hν‖ * ‖𝓕 u.toLp‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ traceConst a ν * ‖u‖ := by
        rw [BesselPotentialSpace.norm_fourier_toLp_eq]
        exact mul_le_mul_of_nonneg_right (norm_freqTraceCLM_le a hν) (norm_nonneg u)

/-- Pointwise norm bound `‖lineTraceCLM a hν u‖ ≤ traceConst a ν * ‖u‖`. -/
theorem norm_lineTraceCLM_apply_le (a : ℝ) {ν : ℝ} (hν : 1 / 2 < ν) (u : H^{ν}(E2)) :
    ‖lineTraceCLM a hν u‖ ≤ traceConst a ν * ‖u‖ :=
  (lineTraceCLM a hν).le_of_opNorm_le (norm_lineTraceCLM_le a hν) u

/-- The `L²`-valued affine line trace `H^{ν}(ℝ²) →L[ℂ] L²(ℝ)` along slope `a`, obtained by
composing `lineTraceCLM` with the canonical embedding `H^{ν - 1 / 2}(ℝ) →L[ℂ] L²(ℝ)`. -/
def lineTraceL2CLM (a : ℝ) {ν : ℝ} (hν : 1 / 2 < ν) :
    H^{ν}(E2) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  ((BesselPotentialSpace.toLpₗᵢ ℝ ℂ 0 2).toContinuousLinearEquiv :
      H^{0}(ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)).comp
    ((BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ ν - 1 / 2)).comp
      (lineTraceCLM a hν))

/-- Unfolding formula for `PlanarLineTrace.lineTraceL2CLM`. -/
theorem lineTraceL2CLM_def (a : ℝ) {ν : ℝ} (hν : 1 / 2 < ν) :
    lineTraceL2CLM a hν =
      ((BesselPotentialSpace.toLpₗᵢ ℝ ℂ 0 2).toContinuousLinearEquiv :
          H^{0}(ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)).comp
        ((BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ ν - 1 / 2)).comp
          (lineTraceCLM a hν)) := by
  rfl

/-- Pointwise evaluation formula for `PlanarLineTrace.lineTraceL2CLM`. -/
@[simp]
theorem lineTraceL2CLM_apply (a : ℝ) {ν : ℝ} (hν : 1 / 2 < ν) (u : H^{ν}(E2)) :
    lineTraceL2CLM a hν u =
      (BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ ν - 1 / 2)
        (lineTraceCLM a hν u)).toLp := by
  simp [lineTraceL2CLM]

/-- Operator norm bound `‖lineTraceL2CLM a hν‖ ≤ traceConst a ν`. -/
theorem norm_lineTraceL2CLM_le (a : ℝ) {ν : ℝ} (hν : 1 / 2 < ν) :
    ‖lineTraceL2CLM a hν‖ ≤ traceConst a ν := by
  refine ContinuousLinearMap.opNorm_le_bound _ (traceConst_nonneg a ν) fun u ↦ ?_
  rw [lineTraceL2CLM_apply, BesselPotentialSpace.norm_toLp_eq]
  exact (BesselPotentialSpace.norm_inclusion_apply_le _ _).trans
    (norm_lineTraceCLM_apply_le a hν u)

/-- Pointwise norm bound `‖lineTraceL2CLM a hν u‖ ≤ traceConst a ν * ‖u‖`. -/
theorem norm_lineTraceL2CLM_apply_le (a : ℝ) {ν : ℝ} (hν : 1 / 2 < ν) (u : H^{ν}(E2)) :
    ‖lineTraceL2CLM a hν u‖ ≤ traceConst a ν * ‖u‖ :=
  (lineTraceL2CLM a hν).le_of_opNorm_le (norm_lineTraceL2CLM_le a hν) u

/-! #### Schwartz trace identity and zero-crossing compatibility -/

/-- For a Schwartz function `φ : 𝓢(E2, ℂ)`, its restriction `s ↦ φ (lineMap a s)` lies in
`L²(ℝ)`. -/
private lemma memLp_comp_lineMap (a : ℝ) (φ : 𝓢(E2, ℂ)) :
    MemLp (fun s : ℝ ↦ φ (lineMap a s)) 2 (volume : Measure ℝ) := by
  obtain ⟨C₀, hC₀⟩ := φ.decay' 0 0
  obtain ⟨C, hC⟩ := φ.decay' 2 0
  have hpt : ∀ s : ℝ, ‖φ (lineMap a s)‖ ≤ (C₀ + C) * (1 + s ^ 2)⁻¹ := by
    intro s
    have h0 : ‖φ (lineMap a s)‖ ≤ C₀ := by
      have h := hC₀ (lineMap a s)
      simp only [pow_zero, one_mul, iteratedFDeriv_zero_eq_comp, Function.comp_apply,
        LinearIsometryEquiv.norm_map] at h
      exact h
    have h2 : s ^ 2 * ‖φ (lineMap a s)‖ ≤ C := by
      have hnorm : |s| ≤ ‖lineMap a s‖ := by
        simpa [lineMap] using PiLp.norm_apply_le (lineMap a s) (0 : Fin 2)
      have hsq : s ^ 2 ≤ ‖lineMap a s‖ ^ 2 := by
        rw [← sq_abs s]
        exact pow_le_pow_left₀ (abs_nonneg s) hnorm 2
      have hdec : ‖lineMap a s‖ ^ 2 * ‖φ (lineMap a s)‖ ≤ C := by
        have h := hC (lineMap a s)
        simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply,
          LinearIsometryEquiv.norm_map] at h
        exact h
      exact (mul_le_mul_of_nonneg_right hsq (norm_nonneg _)).trans hdec
    have hsum : (1 + s ^ 2) * ‖φ (lineMap a s)‖ ≤ C₀ + C := by linarith
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    linarith
  have h2 : Integrable (fun s : ℝ ↦ (1 + s ^ 2) ^ (-(2 : ℝ))) volume :=
    integrable_one_add_sq_rpow_neg (by norm_num)
  have hcont_inv : Continuous fun s : ℝ ↦ (1 + s ^ 2)⁻¹ :=
    (continuous_const.add (continuous_id.pow 2)).inv₀ fun s ↦
      (by positivity : (0 : ℝ) < 1 + s ^ 2).ne'
  have hmem1 : MemLp (fun s : ℝ ↦ (1 + s ^ 2)⁻¹) 2 (volume : Measure ℝ) := by
    rw [MemLp, eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hcont_inv.aestronglyMeasurable,
      eLpNorm'_eq_lintegral_eNorm]
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two, one_div]
    refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_
    have heq : (fun s : ℝ ↦ ‖(1 + s ^ 2)⁻¹‖ₑ ^ 2) =
        fun s : ℝ ↦ ENNReal.ofReal ((1 + s ^ 2) ^ (-(2 : ℝ))) := by
      ext s
      rw [Real.eNorm_eq_ofReal (by positivity), ← ENNReal.ofReal_pow (by positivity),
        inv_pow, Real.rpow_neg (by positivity), Real.rpow_two]
    rw [heq, ← ofReal_integral_eq_lintegral_ofReal h2 (.of_forall fun _ ↦ by positivity)]
    exact ENNReal.ofReal_ne_top
  refine (hmem1.const_mul (C₀ + C)).mono'
    ((φ.continuous.comp (continuous_lineMap a)).aestronglyMeasurable)
    (.of_forall fun s ↦ ?_)
  exact hpt s

/-- Key Schwartz trace identity: for every Schwartz function `φ : 𝓢(E2, ℂ)`, the `L²` trace
`lineTraceL2CLM a hν (toBesselPotentialSpaceCLM ν 2 φ)` agrees almost everywhere with the
pointwise restriction `s ↦ φ (lineMap a s)`. -/
theorem lineTraceL2CLM_schwartz_ae (a : ℝ) {ν : ℝ} (hν : 1 / 2 < ν) (φ : 𝓢(E2, ℂ)) :
    (lineTraceL2CLM a hν (SchwartzMap.toBesselPotentialSpaceCLM ν 2 φ) : ℝ → ℂ) =ᵐ[volume]
      fun s : ℝ ↦ φ (lineMap a s) := by
  set u := SchwartzMap.toBesselPotentialSpaceCLM ν 2 φ
  set v := lineTraceCLM a hν u
  set fLp : Lp ℂ 2 (volume : Measure ℝ) :=
    (memLp_comp_lineMap a φ).toLp (fun s ↦ φ (lineMap a s))
  suffices hLp : lineTraceL2CLM a hν u = fLp by
    rw [hLp]
    exact (memLp_comp_lineMap a φ).coeFn_toLp
  refine LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ)
    (μ := (volume : Measure ℝ)) (p := 2)) ?_
  change ((lineTraceL2CLM a hν u : Lp ℂ 2 (volume : Measure ℝ)) : 𝓢'(ℝ, ℂ)) =
    (fLp : 𝓢'(ℝ, ℂ))
  -- Step 1: Compute `𝓕 (lineTraceL2CLM a hν u)` a.e. as `η ↦ ∫ p, 𝓕 φ (η - a*p, p)`.
  have hF_u : (𝓕 u.toLp : Lp ℂ 2 (volume : Measure E2)) =ᵐ[volume]
      fun ξ : E2 ↦ (((1 + ‖ξ‖ ^ 2) ^ (ν / 2) : ℝ) : ℂ) * 𝓕 φ ξ := by
    let ψM : 𝓢(E2, ℂ) := SchwartzMap.fourierMultiplierCLM ℂ
      (fun x : E2 ↦ (((1 + ‖x‖ ^ 2) ^ (ν / 2) : ℝ) : ℂ)) φ
    have hmul : u.toLp = ψM.toLp 2 volume :=
      SchwartzMap.toLp_toBesselPotentialSpaceCLM φ
    rw [hmul, SchwartzMap.toLp_fourier_eq]
    refine (SchwartzMap.coeFn_toLp (𝓕 ψM) 2 volume).mono fun ξ hξ ↦ ?_
    rw [hξ]
    dsimp only [ψM]
    rw [SchwartzMap.fourierMultiplierCLM_apply, fourier_fourierInv_eq]
    have htemp : (fun x : E2 ↦ (((1 + ‖x‖ ^ 2) ^ (ν / 2) : ℝ) : ℂ)).HasTemperateGrowth := by
      fun_prop
    simpa [smul_eq_mul] using SchwartzMap.smulLeftCLM_apply_apply htemp (𝓕 φ) ξ
  have hF_v : (𝓕 v.toLp : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume]
      fun η : ℝ ↦ (((1 + η ^ 2) ^ ((ν - 1 / 2) / 2) : ℝ) : ℂ) *
        ∫ p : ℝ, 𝓕 φ (shearEquiv a (η, p)) := by
    have hslice : ∀ᵐ η ∂(volume : Measure ℝ), ∀ᵐ p ∂(volume : Measure ℝ),
        (𝓕 u.toLp : Lp ℂ 2 (volume : Measure E2)) (shearEquiv a (η, p)) =
          (((1 + ‖shearEquiv a (η, p)‖ ^ 2) ^ (ν / 2) : ℝ) : ℂ) * 𝓕 φ (shearEquiv a (η, p)) :=
      Measure.ae_ae_of_ae_prod (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)) (by
        rw [← Measure.volume_eq_prod]
        exact (measurePreserving_shearEquiv a).quasiMeasurePreserving.ae hF_u)
    filter_upwards [fourier_toLp_lineTraceCLM a hν u, hslice] with η hη hp
    rw [hη]
    congr 1
    refine integral_congr_ae (hp.mono fun p hpp ↦ ?_)
    dsimp only
    rw [← shearEquiv_apply a (η, p), hpp, norm_sq_shearEquiv, ← mul_assoc]
    norm_cast
    rw [← add_assoc, ← Real.rpow_add (by positivity)]
    have hexp : -ν / 2 + ν / 2 = 0 := by ring
    rw [hexp, Real.rpow_zero]
    simp
  have hF_trace : (𝓕 (lineTraceL2CLM a hν u) : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume]
      fun η : ℝ ↦ ∫ p : ℝ, 𝓕 φ (shearEquiv a (η, p)) := by
    rw [lineTraceL2CLM_apply]
    filter_upwards [BesselPotentialSpace.fourier_toLp_inclusion
        (by linarith : (0 : ℝ) ≤ ν - 1 / 2) v, hF_v] with η hinc hvη
    rw [hinc, hvη, smul_eq_mul, ← mul_assoc]
    simp only [Real.norm_eq_abs, sq_abs]
    norm_cast
    rw [← Real.rpow_add (by positivity)]
    have hexp : (0 - (ν - 1 / 2)) / 2 + (ν - 1 / 2) / 2 = 0 := by ring
    rw [hexp, Real.rpow_zero]
    simp
  -- Step 2: Pair both sides with an arbitrary test function `ψ : 𝓢(ℝ, ℂ)`.
  ext ψ
  have hLHS : ((lineTraceL2CLM a hν u : Lp ℂ 2 (volume : Measure ℝ)) : 𝓢'(ℝ, ℂ)) ψ =
      ∫ η : ℝ, (∫ p : ℝ, 𝓕 φ (shearEquiv a (η, p))) * (𝓕⁻ ψ η) := by
    have hinv : ((lineTraceL2CLM a hν u : Lp ℂ 2 (volume : Measure ℝ)) : 𝓢'(ℝ, ℂ)) =
        𝓕⁻ (𝓕 ((lineTraceL2CLM a hν u : Lp ℂ 2 (volume : Measure ℝ)) : 𝓢'(ℝ, ℂ))) :=
      (fourierInv_fourier_eq _).symm
    rw [hinv, TemperedDistribution.fourierInv_apply, Lp.fourier_toTemperedDistribution_eq,
      Lp.toTemperedDistribution_apply]
    refine integral_congr_ae (hF_trace.mono fun η hη ↦ ?_)
    dsimp only
    rw [hη, smul_eq_mul, mul_comm]
  have hRHS : (fLp : 𝓢'(ℝ, ℂ)) ψ = ∫ s : ℝ, ψ s * φ (lineMap a s) := by
    rw [Lp.toTemperedDistribution_apply]
    refine integral_congr_ae ((memLp_comp_lineMap a φ).coeFn_toLp.mono fun s hs ↦ ?_)
    dsimp only
    rw [hs, smul_eq_mul]
  rw [hLHS, hRHS]
  -- Step 3: Fubini + change of variables + Fourier inversion on `φ`.
  have hFφ_int : Integrable (fun q : ℝ × ℝ ↦ 𝓕 φ (shearEquiv a q)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (measurePreserving_shearEquiv a).integrable_comp_emb (shearEquiv a).measurableEmbedding
      |>.mpr (𝓕 φ).integrable
  have hprod_int : Integrable
      (fun x : (ℝ × ℝ) × ℝ ↦ 𝓕 φ (shearEquiv a x.1) *
        (Complex.exp (↑(2 * π * (x.2 * x.1.1)) * Complex.I) * ψ x.2))
      ((volume.prod volume).prod volume) := by
    have hnorm_eq : ∀ x : (ℝ × ℝ) × ℝ,
        ‖𝓕 φ (shearEquiv a x.1) *
            (Complex.exp (↑(2 * π * (x.2 * x.1.1)) * Complex.I) * ψ x.2)‖ =
          ‖𝓕 φ (shearEquiv a x.1)‖ * ‖ψ x.2‖ := by
      intro x
      rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    have hmeas : AEStronglyMeasurable
        (fun x : (ℝ × ℝ) × ℝ ↦ 𝓕 φ (shearEquiv a x.1) *
          (Complex.exp (↑(2 * π * (x.2 * x.1.1)) * Complex.I) * ψ x.2))
        ((volume.prod volume).prod volume) := by
      refine (hFφ_int.aestronglyMeasurable.comp_fst).mul ?_
      refine ((Complex.continuous_exp.comp ?_).aestronglyMeasurable).mul
        (ψ.continuous.aestronglyMeasurable.comp_snd)
      fun_prop
    refine (hFφ_int.norm.mul_prod ψ.integrable.norm).mono' hmeas (.of_forall fun x ↦ ?_)
    exact (hnorm_eq x).le
  have hFψ_eq : ∀ η : ℝ,
      (𝓕⁻ ψ : 𝓢(ℝ, ℂ)) η = ∫ s : ℝ, Complex.exp (↑(2 * π * (s * η)) * Complex.I) * ψ s := by
    intro η
    rw [SchwartzMap.fourierInv_apply_eq_fourier_neg, SchwartzMap.fourier_coe,
      Real.fourier_eq]
    congr 1
    funext s
    simp [Real.fourierChar_apply, Circle.smul_def, smul_eq_mul, mul_comm, mul_assoc]
  have hStepA :
      ∫ η : ℝ, (∫ p : ℝ, 𝓕 φ (shearEquiv a (η, p))) * (𝓕⁻ ψ η) =
        ∫ q : ℝ × ℝ, 𝓕 φ (shearEquiv a q) *
          (∫ s : ℝ, Complex.exp (↑(2 * π * (s * q.1)) * Complex.I) * ψ s)
          ∂(volume.prod volume) := by
    rw [integral_prod _ (by
      have h1 : Integrable (fun q : ℝ × ℝ ↦ 𝓕 φ (shearEquiv a q) * (𝓕⁻ ψ : 𝓢(ℝ, ℂ)) q.1)
          (volume.prod volume) := by
        obtain ⟨C, hC⟩ := (𝓕⁻ ψ).decay' 0 0
        have hbd : ∀ q : ℝ × ℝ, ‖𝓕 φ (shearEquiv a q) * (𝓕⁻ ψ : 𝓢(ℝ, ℂ)) q.1‖ ≤
            ‖𝓕 φ (shearEquiv a q)‖ * C := by
          intro q
          rw [norm_mul]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          have h := hC q.1
          simp only [pow_zero, one_mul, iteratedFDeriv_zero_eq_comp, Function.comp_apply,
            LinearIsometryEquiv.norm_map] at h
          exact h
        refine (hFφ_int.norm.mul_const C).mono'
          (hFφ_int.aestronglyMeasurable.mul
            (((𝓕⁻ ψ).continuous.comp continuous_fst).aestronglyMeasurable))
          (.of_forall hbd)
      exact h1.congr (.of_forall fun q ↦ by dsimp only; rw [hFψ_eq]))]
    congr 1
    funext η
    rw [← integral_mul_const, hFψ_eq]
  have hStepB :
      ∫ q : ℝ × ℝ, 𝓕 φ (shearEquiv a q) *
          (∫ s : ℝ, Complex.exp (↑(2 * π * (s * q.1)) * Complex.I) * ψ s) ∂(volume.prod volume) =
        ∫ s : ℝ,
          (∫ q : ℝ × ℝ,
            𝓕 φ (shearEquiv a q) *
              (Complex.exp (↑(2 * π * (s * q.1)) * Complex.I) * ψ s) ∂(volume.prod volume)) := by
    have hpull : ∀ q : ℝ × ℝ,
        𝓕 φ (shearEquiv a q) *
            (∫ s : ℝ, Complex.exp (↑(2 * π * (s * q.1)) * Complex.I) * ψ s) =
          ∫ s : ℝ, 𝓕 φ (shearEquiv a q) *
            (Complex.exp (↑(2 * π * (s * q.1)) * Complex.I) * ψ s) := fun q ↦
      (integral_const_mul _ _).symm
    simp_rw [hpull]
    exact integral_integral_swap hprod_int
  have hStepC : ∀ s : ℝ,
      ∫ q : ℝ × ℝ,
          𝓕 φ (shearEquiv a q) *
            (Complex.exp (↑(2 * π * (s * q.1)) * Complex.I) * ψ s) ∂(volume.prod volume) =
        ψ s * φ (lineMap a s) := by
    intro s
    have hrearr : (fun q : ℝ × ℝ ↦
        𝓕 φ (shearEquiv a q) * (Complex.exp (↑(2 * π * (s * q.1)) * Complex.I) * ψ s)) =
        fun q : ℝ × ℝ ↦
          ψ s * (Complex.exp (↑(2 * π * inner ℝ (lineMap a s) (shearEquiv a q)) * Complex.I) *
            𝓕 φ (shearEquiv a q)) := by
      ext ⟨η, p⟩
      rw [inner_lineMap_shearEquiv]
      ring
    rw [hrearr, integral_const_mul, ← Measure.volume_eq_prod,
      (measurePreserving_shearEquiv a).integral_comp' (f := shearEquiv a)
        (g := fun ξ : E2 ↦
          Complex.exp (↑(2 * π * inner ℝ (lineMap a s) ξ) * Complex.I) * 𝓕 φ ξ)]
    congr 1
    have hinv_pt :
        ∫ ξ : E2, Complex.exp (↑(2 * π * inner ℝ (lineMap a s) ξ) * Complex.I) * 𝓕 φ ξ =
          𝓕⁻ (𝓕 (φ : E2 → ℂ)) (lineMap a s) := by
      rw [Real.fourierInv_eq]
      congr 1
      funext ξ
      rw [real_inner_comm, SchwartzMap.fourier_coe]
      simp [Real.fourierChar_apply, Circle.smul_def, smul_eq_mul, mul_comm, mul_assoc]
    rw [hinv_pt, φ.continuous.fourierInv_fourier_eq φ.integrable (𝓕 φ).integrable]
  rw [hStepA, hStepB]
  congr 1
  funext s
  exact hStepC s

/-- Key Schwartz trace identity stated directly in terms of `lineTraceCLM` and `inclusion`. -/
theorem lineTraceCLM_schwartz_ae (a : ℝ) {ν : ℝ} (hν : 1 / 2 < ν) (φ : 𝓢(E2, ℂ)) :
    ((BesselPotentialSpace.toLpₗᵢ ℝ ℂ 0 2)
        (BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ ν - 1 / 2)
          (lineTraceCLM a hν (SchwartzMap.toBesselPotentialSpaceCLM ν 2 φ))) : ℝ → ℂ) =ᵐ[volume]
      fun s : ℝ ↦ φ (lineMap a s) := by
  simpa only [BesselPotentialSpace.toLpₗᵢ_apply, ← lineTraceL2CLM_apply] using
    lineTraceL2CLM_schwartz_ae a hν φ

/-- Uniqueness of `lineTraceL2CLM`: any continuous linear map `H^{ν}(ℝ²) →L[ℂ] L²(ℝ)` agreeing
with `s ↦ φ (lineMap a s)` almost everywhere on Schwartz functions equals `lineTraceL2CLM a hν`. -/
theorem lineTraceL2CLM_unique (a : ℝ) {ν : ℝ} (hν : 1 / 2 < ν)
    (T : H^{ν}(E2) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ))
    (hT : ∀ φ : 𝓢(E2, ℂ),
      (T (SchwartzMap.toBesselPotentialSpaceCLM ν 2 φ) : ℝ → ℂ) =ᵐ[volume]
        fun s : ℝ ↦ φ (lineMap a s)) :
    T = lineTraceL2CLM a hν := by
  refine BesselPotentialSpace.continuousLinearMap_ext (by norm_num) fun φ ↦ ?_
  apply Lp.ext
  exact (hT φ).trans (lineTraceL2CLM_schwartz_ae a hν φ).symm

/-- For `ν > 1` and any Schwartz function `φ : 𝓢(E2, ℂ)`, point evaluation of the line trace at
`s : ℝ` recovers `φ (lineMap a s)`. -/
@[simp]
theorem eval1DCLM_lineTraceCLM_schwartz (a : ℝ) {ν : ℝ} (hν : 1 < ν) (s : ℝ) (φ : 𝓢(E2, ℂ)) :
    BesselPotentialSpace.eval1DCLM (by linarith : 1 / 2 < ν - 1 / 2) s
      (lineTraceCLM a (by linarith : 1 / 2 < ν)
        (SchwartzMap.toBesselPotentialSpaceCLM ν 2 φ)) = φ (lineMap a s) := by
  have hae := lineTraceL2CLM_schwartz_ae a (by linarith : 1 / 2 < ν) φ
  rw [lineTraceL2CLM_apply] at hae
  exact BesselPotentialSpace.eval1DCLM_eq_continuous_of_ae_eq
    (by linarith : 1 / 2 < ν - 1 / 2) s _
    (φ.continuous.comp (continuous_lineMap a)) hae

/-- Zero-crossing compatibility: for `ν > 1` and any two slopes `a, b : ℝ`, the affine line traces
of every `u : H^{ν}(ℝ²)` along `s ↦ (s, a * s)` and `s ↦ (s, b * s)` agree at the origin `0`. -/
theorem eval1DCLM_zero_lineTraceCLM_eq (a b : ℝ) {ν : ℝ} (hν : 1 < ν) (u : H^{ν}(E2)) :
    BesselPotentialSpace.eval1DCLM (by linarith : 1 / 2 < ν - 1 / 2) 0
        (lineTraceCLM a (by linarith : 1 / 2 < ν) u) =
      BesselPotentialSpace.eval1DCLM (by linarith : 1 / 2 < ν - 1 / 2) 0
        (lineTraceCLM b (by linarith : 1 / 2 < ν) u) := by
  set Ta : H^{ν}(E2) →L[ℂ] ℂ :=
    (BesselPotentialSpace.eval1DCLM (by linarith : 1 / 2 < ν - 1 / 2) 0).comp
      (lineTraceCLM a (by linarith : 1 / 2 < ν))
  set Tb : H^{ν}(E2) →L[ℂ] ℂ :=
    (BesselPotentialSpace.eval1DCLM (by linarith : 1 / 2 < ν - 1 / 2) 0).comp
      (lineTraceCLM b (by linarith : 1 / 2 < ν))
  have hEq : Ta = Tb := by
    refine BesselPotentialSpace.continuousLinearMap_ext (by norm_num) fun φ ↦ ?_
    dsimp only [Ta, Tb]
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      eval1DCLM_lineTraceCLM_schwartz a hν 0 φ, eval1DCLM_lineTraceCLM_schwartz b hν 0 φ,
      lineMap_zero, lineMap_zero]
  exact DFunLike.congr_fun hEq u

/-! #### Positive and negative witnesses -/

/-- Positive witness: the `L²` line trace of the 2D Gaussian `x ↦ exp (-‖x‖ ^ 2)` is nonzero
along every slope `a : ℝ` and every Sobolev order `ν > 1 / 2`. -/
theorem lineTraceL2CLM_gaussian_ne_zero (a : ℝ) {ν : ℝ} (hν : 1 / 2 < ν) :
    lineTraceL2CLM a hν
      (SchwartzMap.toBesselPotentialSpaceCLM ν 2
        (SchwartzMap.gaussian (V := E2) (b := 1) (by norm_num))) ≠ 0 := by
  intro hzero
  set φ : 𝓢(E2, ℂ) := SchwartzMap.gaussian (V := E2) (b := 1) (by norm_num)
  have hae : (fun s : ℝ ↦ φ (lineMap a s)) =ᵐ[volume] (0 : ℝ → ℂ) := by
    have h1 := (lineTraceL2CLM_schwartz_ae a hν φ).symm
    rw [hzero] at h1
    exact h1.trans (Lp.coeFn_zero ℂ 2 volume)
  have hcont : Continuous (fun s : ℝ ↦ φ (lineMap a s)) :=
    φ.continuous.comp (continuous_lineMap a)
  have heq : (fun s : ℝ ↦ φ (lineMap a s)) = (0 : ℝ → ℂ) :=
    (hcont.ae_eq_iff_eq (μ := volume) continuous_const).mp hae
  have h0 : φ (lineMap a 0) = 0 := congrFun heq 0
  rw [lineMap_zero] at h0
  simp [φ, SchwartzMap.gaussian_apply] at h0

/-- Concrete positive witness at slope `a = 1 / 2`: the 2D Gaussian has nonzero `L²` trace. -/
theorem lineTraceL2CLM_half_gaussian_ne_zero {ν : ℝ} (hν : 1 / 2 < ν) :
    lineTraceL2CLM (1 / 2) hν
      (SchwartzMap.toBesselPotentialSpaceCLM ν 2
        (SchwartzMap.gaussian (V := E2) (b := 1) (by norm_num))) ≠ 0 :=
  lineTraceL2CLM_gaussian_ne_zero (1 / 2) hν

/-- Negative witness (nontrivial kernel): for every slope `a : ℝ` and Sobolev order `ν > 1 / 2`,
the Schwartz function `φ(x, y) = (y - a * x) * exp (-(x ^ 2 + y ^ 2))` defines a nonzero element
of `H^{ν}(ℝ²)` whose `H^{ν - 1 / 2}` and `L²` line traces along slope `a` vanish identically. -/
theorem exists_ne_zero_lineTraceCLM_eq_zero (a : ℝ) {ν : ℝ} (hν : 1 / 2 < ν) :
    ∃ u : H^{ν}(E2), u ≠ 0 ∧ lineTraceCLM a hν u = 0 ∧ lineTraceL2CLM a hν u = 0 := by
  let lin : E2 → ℂ := fun x ↦ ((x 1 - a * x 0 : ℝ) : ℂ)
  have hlin : lin.HasTemperateGrowth := by
    have h0 : (fun x : E2 ↦ x 0).HasTemperateGrowth :=
      (EuclideanSpace.proj (0 : Fin 2)).hasTemperateGrowth
    have h1 : (fun x : E2 ↦ x 1).HasTemperateGrowth :=
      (EuclideanSpace.proj (1 : Fin 2)).hasTemperateGrowth
    have hdiff : (fun x : E2 ↦ x 1 - a * x 0).HasTemperateGrowth :=
      h1.sub (Function.HasTemperateGrowth.const a |>.mul h0)
    exact Complex.ofRealCLM.hasTemperateGrowth.comp hdiff
  let g : 𝓢(E2, ℂ) := SchwartzMap.gaussian (V := E2) (b := 1) (by norm_num)
  let φ : 𝓢(E2, ℂ) := SchwartzMap.smulLeftCLM ℂ lin g
  let u : H^{ν}(E2) := SchwartzMap.toBesselPotentialSpaceCLM ν 2 φ
  have hφ_apply : ∀ x : E2, φ x = lin x * g x := fun x ↦ by
    simpa [φ, smul_eq_mul] using SchwartzMap.smulLeftCLM_apply_apply hlin g x
  have hu_ne : u ≠ 0 := by
    intro hu0
    have h0 : BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ ν) u = 0 := by
      rw [hu0, map_zero]
    rw [BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM] at h0
    have hLp : φ.toLp 2 volume = 0 := by
      rw [← SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero, h0, BesselPotentialSpace.toLp_zero]
    have hae : (φ : E2 → ℂ) =ᵐ[volume] (0 : E2 → ℂ) := by
      have h1 := (SchwartzMap.coeFn_toLp φ 2 volume).symm
      rw [hLp] at h1
      exact h1.trans (Lp.coeFn_zero ℂ 2 volume)
    have hφ0 : (φ : E2 → ℂ) = 0 :=
      (φ.continuous.ae_eq_iff_eq (μ := volume) continuous_const).mp hae
    let e₁ : E2 := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 1]
    have he₁ : φ e₁ = 0 := congrFun hφ0 e₁
    rw [hφ_apply] at he₁
    have hlin_e₁ : lin e₁ = 1 := by simp [lin, e₁]
    have hg_e₁ : g e₁ ≠ 0 := by
      simp [g, SchwartzMap.gaussian_apply, Complex.exp_ne_zero]
    rw [hlin_e₁, one_mul] at he₁
    exact hg_e₁ he₁
  have hL2 : lineTraceL2CLM a hν u = 0 := by
    apply Lp.ext
    filter_upwards [lineTraceL2CLM_schwartz_ae a hν φ, Lp.coeFn_zero ℂ 2 volume] with s hs hz
    rw [hs, hz, hφ_apply]
    simp [lin]
  have hHs : lineTraceCLM a hν u = 0 := by
    have hinc_toLp :
        (BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ ν - 1 / 2)
          (lineTraceCLM a hν u)).toLp = 0 := by
      rwa [← lineTraceL2CLM_apply]
    have hinc0 :
        BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ ν - 1 / 2)
          (lineTraceCLM a hν u) = 0 := by
      apply BesselPotentialSpace.injective_toLp ℝ ℂ 0 2
      simpa using hinc_toLp
    apply BesselPotentialSpace.ext
    rw [← BesselPotentialSpace.toDistr_inclusion (by linarith : (0 : ℝ) ≤ ν - 1 / 2), hinc0,
      BesselPotentialSpace.toDistr_zero, BesselPotentialSpace.toDistr_zero]
  exact ⟨u, hu_ne, hHs, hL2⟩

/-- Concrete negative witness at slope `a = 1 / 2`: `ker (lineTraceL2CLM (1 / 2) hν)` is
nontrivial. -/
theorem exists_ne_zero_lineTraceL2CLM_half_eq_zero {ν : ℝ} (hν : 1 / 2 < ν) :
    ∃ u : H^{ν}(E2), u ≠ 0 ∧ lineTraceL2CLM (1 / 2) hν u = 0 := by
  obtain ⟨u, hu, _, hL2⟩ := exists_ne_zero_lineTraceCLM_eq_zero (1 / 2) hν
  exact ⟨u, hu, hL2⟩

end PlanarLineTrace
