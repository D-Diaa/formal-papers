/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import TauCeti.Analysis.Sobolev.W1p.Zero

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p
import TauCeti.Analysis.Sobolev.W1p.Extension
import TauCeti.Analysis.Sobolev.W1p.Mollification
import TauCeti.Analysis.Sobolev.W1p.Multiplication
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-!
# Spatial Multiplicative Gagliardo--Nirenberg Inequality on `W^{1,q}_0`

Spatial multiplicative Gagliardo--Nirenberg inequalities on the homogeneous Dirichlet Sobolev
space `W^{1,q}_0(\Omega, \mu)` in every spatial dimension `d = Module.finrank ℝ E ≥ 1` and
every exponent `q > 1` (DiBenedetto, *Degenerate Parabolic Equations*, Chapter I,
Proposition 3.1).

For every open subset `Ω ⊆ E` of a finite-dimensional nontrivial real inner product space `E`
with an additive Haar measure `μ` and every `q > 1`, there exists `C > 0` depending only on
`(E, μ, q)` (independent of `Ω`) such that every `u ∈ W^{1,q}_0(Ω, μ)` satisfies
$$\int_\Omega |u|^{q(1 + 2/d)}\,d\mu \le C \left(\int_\Omega |\nabla u|^q\,d\mu\right)
  \left(\int_\Omega |u|^2\,d\mu\right)^{q/d}.$$

## Main declarations

* `MeasureTheory.exists_w1p0_gagliardoNirenberg_lintegral`: extended-real (`ℝ≥0∞`) spatial
  multiplicative Gagliardo--Nirenberg inequality on `W^{1,q}_0(Ω, μ)` for all `d ≥ 1` and `q > 1`.
* `MeasureTheory.exists_w1p0_gagliardoNirenberg`: real-valued spatial integrability and integral
  inequality on `W^{1,q}_0(Ω, μ) ∩ L^2(Ω, μ)`.
* `MeasureTheory.exists_w1p0_gagliardoNirenberg_ball_euclideanSpace_two` and
  `MeasureTheory.exists_w1p0_gagliardoNirenberg_ball_euclideanSpace_one`: concrete instantiations
  on unit balls in `EuclideanSpace ℝ (Fin 2)` and `EuclideanSpace ℝ (Fin 1)`.

## References

* E. DiBenedetto, *Degenerate Parabolic Equations*, Springer Universitext, 1993, Chapter I,
  Proposition 3.1.
-/

public section
noncomputable section

namespace MeasureTheory

open Filter Metric Module Set TopologicalSpace
open scoped Convolution Distributions ENNReal Gradient InnerProductSpace NNReal Topology

/-! ### Elementary `eLpNorm`, `lintegral`, and smooth-power approximation helpers -/

section Helpers

private lemma ae_top {E : Type*} [MeasurableSpace E] [TopologicalSpace E] {μ : Measure E}
    {P : E → Prop} (h : ∀ᵐ x ∂μ.restrict ((⊤ : Opens E) : Set E), P x) : ∀ᵐ x ∂μ, P x := by
  rwa [Opens.coe_top, Measure.restrict_univ] at h

private lemma ae_restrict_top {E : Type*} [MeasurableSpace E] [TopologicalSpace E] {μ : Measure E}
    {P : E → Prop} (h : ∀ᵐ x ∂μ, P x) : ∀ᵐ x ∂μ.restrict ((⊤ : Opens E) : Set E), P x := by
  rwa [Opens.coe_top, Measure.restrict_univ]

private lemma aesm_top {E F : Type*} [MeasurableSpace E] [TopologicalSpace E] [TopologicalSpace F]
    {μ : Measure E} {f : E → F}
    (h : AEStronglyMeasurable f (μ.restrict ((⊤ : Opens E) : Set E))) :
    AEStronglyMeasurable f μ := by
  rwa [Opens.coe_top, Measure.restrict_univ] at h

private lemma memLp_top {E F : Type*} [MeasurableSpace E] [TopologicalSpace E]
    [NormedAddCommGroup F] {μ : Measure E} {f : E → F} {p : ℝ≥0∞}
    (h : MemLp f p (μ.restrict ((⊤ : Opens E) : Set E))) : MemLp f p μ := by
  rwa [Opens.coe_top, Measure.restrict_univ] at h

private lemma lintegral_norm_rpow_eq_eLpNorm_rpow {α F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup F] {μ : Measure α} {f : α → F} {s : ℝ} (hs : 0 < s)
    (hf : AEStronglyMeasurable f μ) :
    ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ s) ∂μ = eLpNorm f (ENNReal.ofReal s) μ ^ s := by
  have hs0 : ENNReal.ofReal s ≠ 0 := (ENNReal.ofReal_pos.mpr hs).ne'
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hs0 ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal hs.le, ← ENNReal.rpow_mul, one_div_mul_cancel hs.ne', ENNReal.rpow_one]
  refine lintegral_congr fun x ↦ ?_
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hs.le]

private lemma integral_norm_rpow_eq_toReal_eLpNorm_rpow {α F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup F] {μ : Measure α} {f : α → F} {s : ℝ} (hs : 0 < s)
    (hf : MemLp f (ENNReal.ofReal s) μ) :
    Integrable (fun x ↦ ‖f x‖ ^ s) μ ∧
      ∫ x, ‖f x‖ ^ s ∂μ = (eLpNorm f (ENNReal.ofReal s) μ).toReal ^ s := by
  have hmeas : AEStronglyMeasurable (fun x ↦ ‖f x‖ ^ s) μ :=
    (continuous_norm.rpow_const fun _ ↦ Or.inr hs.le).comp_aestronglyMeasurable
      hf.aestronglyMeasurable
  have hlint := lintegral_norm_rpow_eq_eLpNorm_rpow hs hf.aestronglyMeasurable
  have hint : Integrable (fun x ↦ ‖f x‖ ^ s) μ := by
    refine ⟨hmeas, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ by positivity), hlint]
    exact ENNReal.rpow_lt_top_of_nonneg hs.le hf.eLpNorm_ne_top
  refine ⟨hint, ?_⟩
  have hofReal : ENNReal.ofReal (∫ x, ‖f x‖ ^ s ∂μ) = eLpNorm f (ENNReal.ofReal s) μ ^ s := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ by positivity),
      hlint]
  have := congrArg ENNReal.toReal hofReal
  rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ by positivity), ← ENNReal.toReal_rpow] at this

private lemma lintegral_indicator_norm_rpow {E F : Type*} [MeasurableSpace E]
    [NormedAddCommGroup F] {μ : Measure E} {s : Set E} (hs_m : MeasurableSet s)
    (f : E → F) {r : ℝ} (hr : 0 < r) :
    ∫⁻ x, ENNReal.ofReal (‖s.indicator f x‖ ^ r) ∂μ =
      ∫⁻ x in s, ENNReal.ofReal (‖f x‖ ^ r) ∂μ := by
  rw [← lintegral_indicator hs_m]
  exact lintegral_congr fun x ↦ by by_cases hx : x ∈ s <;> simp [hx, Real.zero_rpow hr.ne']

private lemma integrable_abs_rpow_of_hasCompactSupport {E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [OpensMeasurableSpace E] {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
    {u : E → ℝ} (hu : Continuous u) (huc : HasCompactSupport u) {s : ℝ} (hs : 0 < s) :
    Integrable (fun x ↦ |u x| ^ s) μ :=
  (hu.abs.rpow_const fun _ ↦ Or.inr hs.le).integrable_of_hasCompactSupport
    (HasCompactSupport.comp_left (g := fun y : ℝ ↦ |y| ^ s) huc (by simp [Real.zero_rpow hs.ne']))

private lemma memLp_abs_rpow_of_hasCompactSupport {E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [OpensMeasurableSpace E] {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
    {u : E → ℝ} (hu : Continuous u) (huc : HasCompactSupport u) {s : ℝ} (hs : 0 < s) (r : ℝ≥0∞) :
    MemLp (fun x ↦ |u x| ^ s) r μ :=
  (hu.abs.rpow_const fun _ ↦ Or.inr hs.le).memLp_of_hasCompactSupport
    (HasCompactSupport.comp_left (g := fun y : ℝ ↦ |y| ^ s) huc (by simp [Real.zero_rpow hs.ne']))

private lemma smooth_power_properties {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E → ℝ} (hu : ContDiff ℝ 1 u) (huc : HasCompactSupport u)
    {α ε : ℝ} (hα : 1 < α) (hε : 0 < ε) :
    let w : E → ℝ := fun x ↦ (u x ^ 2 + ε ^ 2) ^ (α / 2) - ε ^ α
    ContDiff ℝ 1 w ∧ HasCompactSupport w ∧ (∀ x, 0 ≤ w x) ∧ (∀ x, u x = 0 → w x = 0) ∧
      (∀ x, ‖fderiv ℝ w x‖ ≤ α * (u x ^ 2 + ε ^ 2) ^ ((α - 1) / 2) * ‖fderiv ℝ u x‖) := by
  intro w
  have hpos (x : E) : 0 < u x ^ 2 + ε ^ 2 := by positivity
  have hε_pow : (ε ^ 2) ^ (α / 2) = ε ^ α := by
    rw [← Real.rpow_natCast ε 2, ← Real.rpow_mul hε.le,
      show ((2 : ℕ) : ℝ) * (α / 2) = α by push_cast; ring]
  have hw_zero (x : E) (hx : u x = 0) : w x = 0 := by
    simp only [w, hx, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
      hε_pow, sub_self]
  refine ⟨(((hu.pow 2).add contDiff_const).rpow_const_of_ne fun x ↦ (hpos x).ne').sub
      contDiff_const,
    huc.of_isClosed_subset (isClosed_tsupport w)
      (closure_minimal (fun x hx ↦ subset_tsupport u fun h0 ↦ hx (hw_zero x h0))
        (isClosed_tsupport u)),
    fun x ↦ sub_nonneg.mpr (hε_pow ▸ Real.rpow_le_rpow (sq_nonneg ε)
      (le_add_of_nonneg_left (sq_nonneg _)) (by linarith)),
    hw_zero, fun x ↦ ?_⟩
  have hdu := (hu.differentiable one_ne_zero x).hasFDerivAt
  have hdu2 : HasFDerivAt (fun y ↦ u y ^ 2 + ε ^ 2) ((2 * u x) • fderiv ℝ u x) x := by
    simpa only [Pi.mul_apply, ← sq, ← two_smul ℝ, smul_smul] using
      (hdu.mul hdu).add_const (ε ^ 2)
  have hfd : fderiv ℝ w x = (α * (u x ^ 2 + ε ^ 2) ^ (α / 2 - 1) * u x) • fderiv ℝ u x := by
    rw [((hdu2.rpow_const (p := α / 2) (Or.inl (hpos x).ne')).sub_const (ε ^ α)).fderiv, smul_smul]
    congr 1; ring
  rw [hfd, norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by linarith : 0 < α),
    abs_of_pos (Real.rpow_pos_of_pos (hpos x) _)]
  have habs : |u x| ≤ (u x ^ 2 + ε ^ 2) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε))
  have hmul : (u x ^ 2 + ε ^ 2) ^ (α / 2 - 1) * |u x| ≤ (u x ^ 2 + ε ^ 2) ^ ((α - 1) / 2) :=
    (mul_le_mul_of_nonneg_left habs (Real.rpow_nonneg (hpos x).le _)).trans_eq
      (by rw [← Real.rpow_add (hpos x)]; congr 1; ring)
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hmul (by linarith : 0 ≤ α)) (norm_nonneg (fderiv ℝ u x))

private lemma tendsto_smooth_power_pointwise {a α : ℝ} (hα : 1 < α) :
    Tendsto (fun n : ℕ ↦ (a ^ 2 + (((n : ℝ) + 1)⁻¹) ^ 2) ^ (α / 2) - (((n : ℝ) + 1)⁻¹) ^ α)
      atTop (𝓝 (|a| ^ α)) := by
  have hε : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h1 := ((Real.continuous_rpow_const (by linarith : 0 ≤ α / 2)).tendsto (a ^ 2 + 0 ^ 2)).comp
    ((tendsto_const_nhds (x := a ^ 2)).add (hε.pow 2))
  have h2 := ((Real.continuous_rpow_const (by linarith : 0 ≤ α)).tendsto 0).comp hε
  have heq : (a ^ 2 + (0 : ℝ) ^ 2) ^ (α / 2) - (0 : ℝ) ^ α = |a| ^ α := by
    rw [Real.zero_rpow (by linarith), sub_zero, zero_pow two_ne_zero, add_zero, ← sq_abs,
      ← Real.rpow_natCast |a| 2, ← Real.rpow_mul (abs_nonneg _),
      show ((2 : ℕ) : ℝ) * (α / 2) = α by push_cast; ring]
  simpa only [Function.comp_def, heq] using h1.sub h2

private lemma integrable_smooth_power_grad {E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [OpensMeasurableSpace E] {μ : Measure E}
    [IsFiniteMeasureOnCompacts μ] {u : E → ℝ} (hu : ContDiff ℝ 1 u) (huc : HasCompactSupport u)
    {α c : ℝ} (hα : 1 < α) :
    Integrable (fun x ↦ (u x ^ 2 + c) ^ ((α - 1) / 2) * ‖fderiv ℝ u x‖) μ :=
  ((((hu.continuous.pow 2).add continuous_const).rpow_const
      fun _ ↦ Or.inr (by linarith : 0 ≤ (α - 1) / 2)).mul
    (hu.continuous_fderiv one_ne_zero).norm).integrable_of_hasCompactSupport
    ((huc.fderiv ℝ).norm.mul_left)

private lemma tendsto_smooth_power_grad_integral {E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [OpensMeasurableSpace E] {μ : Measure E}
    [IsFiniteMeasureOnCompacts μ] {u : E → ℝ} (hu : ContDiff ℝ 1 u) (huc : HasCompactSupport u)
    {α : ℝ} (hα : 1 < α) :
    Tendsto (fun n : ℕ ↦ ∫ x, (u x ^ 2 + (((n : ℝ) + 1)⁻¹) ^ 2) ^ ((α - 1) / 2) *
        ‖fderiv ℝ u x‖ ∂μ) atTop (𝓝 (∫ x, |u x| ^ (α - 1) * ‖fderiv ℝ u x‖ ∂μ)) := by
  have hε : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  refine tendsto_integral_of_dominated_convergence
    (fun x ↦ (u x ^ 2 + 1) ^ ((α - 1) / 2) * ‖fderiv ℝ u x‖)
    (fun n ↦ (integrable_smooth_power_grad (μ := μ) hu huc hα).aestronglyMeasurable)
    (integrable_smooth_power_grad (μ := μ) hu huc hα)
    (fun n ↦ Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ ?_)
  · have hle : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hpos : 0 < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
    rw [Real.norm_of_nonneg (by positivity)]; gcongr; nlinarith
  · have h1 := ((Real.continuous_rpow_const (by linarith : 0 ≤ (α - 1) / 2)).tendsto
        (u x ^ 2 + 0 ^ 2)).comp ((tendsto_const_nhds (x := u x ^ 2)).add (hε.pow 2))
    have heq : (u x ^ 2 + (0 : ℝ) ^ 2) ^ ((α - 1) / 2) = |u x| ^ (α - 1) := by
      rw [zero_pow two_ne_zero, add_zero, ← sq_abs, ← Real.rpow_natCast |u x| 2,
        ← Real.rpow_mul (abs_nonneg _),
        show ((2 : ℕ) : ℝ) * ((α - 1) / 2) = α - 1 by push_cast; ring]
    simpa only [Function.comp_def, heq] using h1.mul tendsto_const_nhds

private lemma holder_abs_rpow_fderiv {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [OpensMeasurableSpace E] {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
    {u : E → ℝ} (hu : ContDiff ℝ 1 u) (huc : HasCompactSupport u) {α q : ℝ} (hα : 1 < α)
    (hq : 1 < q) :
    ∫ x, |u x| ^ (α - 1) * ‖fderiv ℝ u x‖ ∂μ ≤
      (∫ x, |u x| ^ ((α - 1) * q / (q - 1)) ∂μ) ^ ((q - 1) / q) *
        (∫ x, ‖fderiv ℝ u x‖ ^ q ∂μ) ^ (1 / q) := by
  have hqm1 : 0 < q - 1 := by linarith
  have hconj : Real.HolderConjugate (q / (q - 1)) q := by
    rw [Real.holderConjugate_iff]
    exact ⟨(one_lt_div hqm1).mpr (by linarith), by field_simp; ring⟩
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) hconj
    (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (memLp_abs_rpow_of_hasCompactSupport hu.continuous huc (s := α - 1) (by linarith) _)
    ((hu.continuous_fderiv one_ne_zero).norm.memLp_of_hasCompactSupport (huc.fderiv ℝ).norm)
  have hexp : ∀ x, (|u x| ^ (α - 1)) ^ (q / (q - 1)) = |u x| ^ ((α - 1) * q / (q - 1)) := fun x ↦ by
    rw [← Real.rpow_mul (abs_nonneg _)]; congr 1; ring
  simpa only [hexp, show 1 / (q / (q - 1)) = (q - 1) / q by field_simp] using h

private lemma integral_sobolev_c1 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [μ.IsAddHaarMeasure] {u : E → ℝ} (hu : ContDiff ℝ 1 u) (huc : HasCompactSupport u)
    {p pstar : ℝ≥0} (hp : 1 ≤ p) (hps_pos : (0 : ℝ) < pstar) (hd : 0 < Module.finrank ℝ E)
    (hinv : (pstar : ℝ)⁻¹ = (p : ℝ)⁻¹ - (Module.finrank ℝ E : ℝ)⁻¹) :
    (∫ x, |u x| ^ (pstar : ℝ) ∂μ) ^ (1 / (pstar : ℝ)) ≤
      max (SNormLESNormFDerivOfEqConst ℝ μ p : ℝ) 1 *
        (∫ x, ‖fderiv ℝ u x‖ ^ (p : ℝ) ∂μ) ^ (1 / (p : ℝ)) := by
  have hp_pos : (0 : ℝ) < p := lt_of_lt_of_le one_pos (by exact_mod_cast hp)
  have hsob := eLpNorm_le_eLpNorm_fderiv_of_eq (F := ℝ) μ hu huc hp hd hinv
  have hmem_u : MemLp u (ENNReal.ofReal (pstar : ℝ)) μ :=
    hu.continuous.memLp_of_hasCompactSupport huc
  have hmem_du : MemLp (fderiv ℝ u) (ENNReal.ofReal (p : ℝ)) μ :=
    (hu.continuous_fderiv one_ne_zero).memLp_of_hasCompactSupport (huc.fderiv ℝ)
  rw [← ENNReal.ofReal_coe_nnreal (p := pstar), ← ENNReal.ofReal_coe_nnreal (p := p)] at hsob
  have htr := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.coe_ne_top hmem_du.eLpNorm_ne_top) hsob
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal] at htr
  have htr' := htr.trans (mul_le_mul_of_nonneg_right
    (le_max_left (SNormLESNormFDerivOfEqConst ℝ μ p : ℝ) 1) ENNReal.toReal_nonneg)
  have hu_eq : ∫ x, |u x| ^ (pstar : ℝ) ∂μ = (eLpNorm u (ENNReal.ofReal (pstar : ℝ)) μ).toReal ^
      (pstar : ℝ) := by
    simpa only [Real.norm_eq_abs] using (integral_norm_rpow_eq_toReal_eLpNorm_rpow hps_pos hmem_u).2
  rw [hu_eq, (integral_norm_rpow_eq_toReal_eLpNorm_rpow hp_pos hmem_du).2,
    ← Real.rpow_mul ENNReal.toReal_nonneg, ← Real.rpow_mul ENNReal.toReal_nonneg,
    mul_one_div_cancel hps_pos.ne', mul_one_div_cancel hp_pos.ne', Real.rpow_one, Real.rpow_one]
  exact htr'

private lemma lintegral_abs_rpow_le_liminf {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {f : ℕ → E → ℝ} {g : E → ℝ} {p : ℝ} (hp : 0 < p)
    (hmeas : ∀ n, AEStronglyMeasurable (f n) μ)
    (hae : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) :
    ∫⁻ x, ENNReal.ofReal (|g x| ^ p) ∂μ ≤
      liminf (fun n ↦ ∫⁻ x, ENNReal.ofReal (|f n x| ^ p) ∂μ) atTop := by
  have hlim_ae : ∀ᵐ x ∂μ,
      ENNReal.ofReal (|g x| ^ p) = liminf (fun n ↦ ENNReal.ofReal (|f n x| ^ p)) atTop := by
    filter_upwards [hae] with x hx
    exact (((ENNReal.continuous_ofReal.comp
      (continuous_abs.rpow_const fun _ ↦ Or.inr hp.le)).tendsto _).comp hx).liminf_eq.symm
  rw [lintegral_congr_ae hlim_ae]
  exact lintegral_liminf_le' fun n ↦
    ((continuous_abs.rpow_const fun _ ↦ Or.inr hp.le).comp_aestronglyMeasurable
      (hmeas n)).aemeasurable.ennreal_ofReal

end Helpers

/-! ### Case 1: One-dimensional spatial estimate (`d = 1`, `1 < q`) -/

section DimOne

private lemma real_c1_compactSupport_gagliardoNirenberg {v : ℝ → ℝ} (hv : ContDiff ℝ 1 v)
    (hvc : HasCompactSupport v) {q : ℝ} (hq : 1 < q) :
    ∫ x, |v x| ^ (3 * q) ≤
      (3 - 2 / q) ^ q * (∫ x, ‖fderiv ℝ v x‖ ^ q) * (∫ x, |v x| ^ 2) ^ q := by
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := by linarith
  set γ : ℝ := 3 - 2 / q
  have hγ1 : 1 < γ := by
    have : 2 / q < 2 := (div_lt_iff₀ hq0).mpr (by linarith); linarith
  have hγ0 : 0 < γ := by linarith
  obtain ⟨R, hR⟩ := hvc.isCompact.isBounded.subset_closedBall (0 : ℝ)
  set R₀ : ℝ := max R 0
  have hR₀ : tsupport v ⊆ Metric.closedBall (0 : ℝ) R₀ :=
    hR.trans (Metric.closedBall_subset_closedBall (le_max_left R 0))
  have hpoint (x : ℝ) : |v x| ^ γ ≤ γ * ∫ t, |v t| ^ (γ - 1) * ‖fderiv ℝ v t‖ := by
    set a : ℝ := min x (-R₀) - 1
    have hax : a ≤ x := by linarith [min_le_left x (-R₀)]
    have hva : v a = 0 := image_eq_zero_of_notMem_tsupport fun ha ↦ by
      have := hR₀ ha; rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at this
      linarith [min_le_right x (-R₀)]
    refine le_of_tendsto_of_tendsto (tendsto_smooth_power_pointwise hγ1)
      (tendsto_const_nhds.mul (tendsto_smooth_power_grad_integral hv hvc hγ1))
      (Eventually.of_forall fun n ↦ ?_)
    have hε : 0 < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
    obtain ⟨hw_cd, -, -, hw_zero, hw_norm⟩ := smooth_power_properties hv hvc hγ1 hε
    let wn : ℝ → ℝ :=
      fun t ↦ (v t ^ 2 + (((n : ℝ) + 1)⁻¹) ^ 2) ^ (γ / 2) - (((n : ℝ) + 1)⁻¹) ^ γ
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ (hw_cd.differentiable one_ne_zero t).hasDerivAt)
      ((hw_cd.continuous_deriv le_rfl).intervalIntegrable a x)
    rw [intervalIntegral.integral_of_le hax] at hftc
    have hwnx : wn x = ∫ t in Set.Ioc a x, deriv wn t := by
      have hwa : wn a = 0 := hw_zero a hva
      dsimp [wn] at hwa ⊢; linarith
    have hrhs_int := (integrable_smooth_power_grad (μ := volume)
      (c := (((n : ℝ) + 1)⁻¹) ^ 2) hv hvc hγ1).const_mul γ
    calc wn x ≤ |∫ t in Set.Ioc a x, deriv wn t| := hwnx ▸ le_abs_self _
      _ ≤ ∫ t in Set.Ioc a x, |deriv wn t| := abs_integral_le_integral_abs
      _ ≤ ∫ t in Set.Ioc a x,
            γ * ((v t ^ 2 + (((n : ℝ) + 1)⁻¹) ^ 2) ^ ((γ - 1) / 2) * ‖fderiv ℝ v t‖) :=
          setIntegral_mono_on (hw_cd.continuous_deriv le_rfl).abs.integrableOn_Ioc
            hrhs_int.integrableOn measurableSet_Ioc fun t _ ↦ by
              rw [← Real.norm_eq_abs, norm_deriv_eq_norm_fderiv]
              simpa only [mul_assoc] using hw_norm t
      _ ≤ ∫ t, γ * ((v t ^ 2 + (((n : ℝ) + 1)⁻¹) ^ 2) ^ ((γ - 1) / 2) * ‖fderiv ℝ v t‖) :=
          setIntegral_le_integral hrhs_int (Eventually.of_forall fun _ ↦ by positivity)
      _ = γ * ∫ t, (v t ^ 2 + (((n : ℝ) + 1)⁻¹) ^ 2) ^ ((γ - 1) / 2) * ‖fderiv ℝ v t‖ :=
          integral_const_mul γ _
  have hholder : ∫ t, |v t| ^ (γ - 1) * ‖fderiv ℝ v t‖ ≤
      (∫ t, |v t| ^ 2) ^ ((q - 1) / q) * (∫ t, ‖fderiv ℝ v t‖ ^ q) ^ (1 / q) := by
    simpa only [show (γ - 1) * q / (q - 1) = (2 : ℝ) by dsimp [γ]; field_simp; ring,
      Real.rpow_two] using holder_abs_rpow_fderiv (μ := volume) hv hvc hγ1 hq
  have hI2_nn : 0 ≤ ∫ t, |v t| ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hIg_nn : 0 ≤ ∫ t, ‖fderiv ℝ v t‖ ^ q := integral_nonneg fun _ ↦ by positivity
  have hsup (x : ℝ) : |v x| ^ (3 * q - 2) ≤
      γ ^ q * (∫ t, ‖fderiv ℝ v t‖ ^ q) * (∫ t, |v t| ^ 2) ^ (q - 1) := by
    have hr := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _)
      ((hpoint x).trans (mul_le_mul_of_nonneg_left hholder hγ0.le)) hq0.le
    rw [← Real.rpow_mul (abs_nonneg _), show γ * q = 3 * q - 2 by dsimp [γ]; field_simp,
      Real.mul_rpow hγ0.le (by positivity),
      Real.mul_rpow (Real.rpow_nonneg hI2_nn _) (Real.rpow_nonneg hIg_nn _),
      ← Real.rpow_mul hI2_nn, ← Real.rpow_mul hIg_nn,
      div_mul_cancel₀ _ hq0.ne', one_div_mul_cancel hq0.ne', Real.rpow_one] at hr
    exact hr.trans_eq (by ring)
  have hint_sq : Integrable (fun x ↦ |v x| ^ 2) volume := by
    simpa only [Real.rpow_two] using
      integrable_abs_rpow_of_hasCompactSupport (μ := volume) hv.continuous hvc two_pos
  calc ∫ x, |v x| ^ (3 * q)
      ≤ ∫ x, (γ ^ q * (∫ t, ‖fderiv ℝ v t‖ ^ q) * (∫ t, |v t| ^ 2) ^ (q - 1)) * |v x| ^ 2 := by
        refine integral_mono (integrable_abs_rpow_of_hasCompactSupport (μ := volume) hv.continuous
          hvc (by positivity : 0 < 3 * q)) (hint_sq.const_mul _) fun x ↦ ?_
        have hsplit : |v x| ^ (3 * q) = |v x| ^ (3 * q - 2) * |v x| ^ 2 := by
          rw [← Real.rpow_two |v x|, ← Real.rpow_add_of_nonneg (abs_nonneg _) (by linarith)
            two_pos.le]; congr 1; ring
        rw [hsplit]; exact mul_le_mul_of_nonneg_right (hsup x) (sq_nonneg _)
    _ = γ ^ q * (∫ t, ‖fderiv ℝ v t‖ ^ q) * ((∫ t, |v t| ^ 2) ^ (q - 1) * (∫ x, |v x| ^ 2)) := by
        rw [integral_const_mul, mul_assoc]
    _ = γ ^ q * (∫ t, ‖fderiv ℝ v t‖ ^ q) * (∫ t, |v t| ^ 2) ^ q := by
        congr 1
        rcases eq_or_lt_of_le hI2_nn with h0 | hpos
        · rw [← h0, Real.zero_rpow hq1.ne', zero_mul, Real.zero_rpow hq0.ne']
        · conv_lhs => arg 2; rw [← Real.rpow_one (∫ x, |v x| ^ 2)]
          rw [← Real.rpow_add hpos, sub_add_cancel]

private lemma exists_c1_compactSupport_gagliardoNirenberg_dim_one {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (hdim : Module.finrank ℝ E = 1) {q : ℝ} (hq : 1 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : E → ℝ), ContDiff ℝ 1 u → HasCompactSupport u →
      ∫ x, |u x| ^ (q * (1 + 2 / (Module.finrank ℝ E : ℝ))) ∂μ ≤
        C * (∫ x, ‖fderiv ℝ u x‖ ^ q ∂μ) *
          (∫ x, |u x| ^ 2 ∂μ) ^ (q / (Module.finrank ℝ E : ℝ)) := by
  let b := Module.finBasisOfFinrankEq ℝ E hdim
  have hb0 : ‖b 0‖ ≠ 0 := norm_ne_zero_iff.mpr (b.ne_zero 0)
  let φ_lin : ℝ ≃ₗ[ℝ] E := (LinearEquiv.smulOfNeZero ℝ ℝ (‖b 0‖)⁻¹ (inv_ne_zero hb0)).trans
    ((LinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.trans b.equivFun.symm)
  let φ : ℝ ≃ₗᵢ[ℝ] E :=
    { φ_lin with
      norm_map' := fun t ↦ by
        have h : φ_lin t = (‖b 0‖⁻¹ * t) • b 0 := by
          simp [φ_lin, LinearEquiv.funUnique, Basis.equivFun_symm_apply]
        rw [h, norm_smul, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), mul_assoc, mul_comm |t|, ← mul_assoc,
          inv_mul_cancel₀ hb0, one_mul]; rfl }
  let ν : Measure E := Measure.map φ volume
  have hν_haar : ν.IsAddHaarMeasure := φ.toContinuousLinearEquiv.isAddHaarMeasure_map volume
  let c : ℝ≥0 := Measure.addHaarScalarFactor μ ν
  have hc_pos : (0 : ℝ) < c := mod_cast Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ ν
  have hμ_eq : μ = (c : ℝ≥0∞) • ν := by rw [Measure.isAddLeftInvariant_eq_smul μ ν]; rfl
  have hγ_pos : 0 < 3 - 2 / q := by
    have : 2 / q < 2 := (div_lt_iff₀ (by linarith)).mpr (by linarith); linarith
  refine ⟨(c : ℝ) ^ (-q) * (3 - 2 / q) ^ q, by positivity, fun u hu huc ↦ ?_⟩
  let v : ℝ → ℝ := u ∘ φ
  have hint_scale (f : E → ℝ) (hf : Continuous f) :
      ∫ x, f x ∂μ = (c : ℝ) * ∫ t, f (φ t) := by
    rw [hμ_eq, integral_smul_measure, ENNReal.coe_toReal, smul_eq_mul,
      integral_map φ.continuous.aemeasurable hf.aestronglyMeasurable]
  have hI3 := hint_scale (fun x ↦ |u x| ^ (3 * q))
    (hu.continuous.abs.rpow_const fun _ ↦ Or.inr (by positivity))
  have hI2 := hint_scale (fun x ↦ |u x| ^ 2) (hu.continuous.abs.pow 2)
  have hIg : ∫ x, ‖fderiv ℝ u x‖ ^ q ∂μ = (c : ℝ) * ∫ t, ‖fderiv ℝ v t‖ ^ q := by
    rw [hint_scale (fun x ↦ ‖fderiv ℝ u x‖ ^ q)
      ((hu.continuous_fderiv one_ne_zero).norm.rpow_const fun _ ↦ Or.inr (by positivity))]
    congr 1; refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    have hfd : ‖fderiv ℝ v t‖ = ‖fderiv ℝ u (φ t)‖ := by
      rw [((hu.differentiable one_ne_zero (φ t)).hasFDerivAt.comp t
        (φ : ℝ →L[ℝ] E).hasFDerivAt).fderiv, (fderiv ℝ u (φ t)).opNorm_comp_linearIsometryEquiv φ]
    dsimp only; rw [hfd]
  have h1d := real_c1_compactSupport_gagliardoNirenberg (hu.comp φ.contDiff)
    (huc.comp_homeomorph φ.toHomeomorph) hq
  rw [hdim, Nat.cast_one, div_one, div_one, show q * (1 + 2) = 3 * q by ring, hI3, hIg, hI2,
    Real.mul_rpow hc_pos.le (integral_nonneg fun _ ↦ sq_nonneg _)]
  have hcq : (c : ℝ) ^ (-q) * (c : ℝ) ^ q = 1 := by
    rw [← Real.rpow_add hc_pos, neg_add_cancel, Real.rpow_zero]
  have hcancel : (c : ℝ) ^ (-q) * (3 - 2 / q) ^ q * ((c : ℝ) * ∫ t, ‖fderiv ℝ v t‖ ^ q) *
      ((c : ℝ) ^ q * (∫ t, |u (φ t)| ^ 2) ^ q) =
      (c : ℝ) * ((3 - 2 / q) ^ q * (∫ t, ‖fderiv ℝ v t‖ ^ q) * (∫ t, |u (φ t)| ^ 2) ^ q) := by
    calc _ = ((c : ℝ) ^ (-q) * (c : ℝ) ^ q) * (c : ℝ) *
          ((3 - 2 / q) ^ q * (∫ t, ‖fderiv ℝ v t‖ ^ q) * (∫ t, |u (φ t)| ^ 2) ^ q) := by ring
      _ = _ := by rw [hcq, one_mul]
  rw [hcancel]; exact mul_le_mul_of_nonneg_left h1d hc_pos.le

end DimOne

/-! ### Cases 2 and 3: Higher-dimensional spatial estimates (`2 ≤ d`) -/

section DimGeTwo

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma exists_c1_compactSupport_gagliardoNirenberg_subcritical
    (μ : Measure E) [μ.IsAddHaarMeasure] (hdim : 2 ≤ Module.finrank ℝ E)
    {q : ℝ} (hq : 1 < q) (hqd : q < (Module.finrank ℝ E : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : E → ℝ), ContDiff ℝ 1 u → HasCompactSupport u →
      ∫ x, |u x| ^ (q * (1 + 2 / (Module.finrank ℝ E : ℝ))) ∂μ ≤
        C * (∫ x, ‖fderiv ℝ u x‖ ^ q ∂μ) *
          (∫ x, |u x| ^ 2 ∂μ) ^ (q / (Module.finrank ℝ E : ℝ)) := by
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  have hd_pos : 0 < d := Nat.cast_pos.mpr (by omega)
  have hq0 : 0 < q := by linarith
  have hdq : 0 < d - q := sub_pos.mpr hqd
  let q_nn : ℝ≥0 := ⟨q, hq0.le⟩
  let qstar : ℝ≥0 := ⟨d * q / (d - q), by positivity⟩
  have hinv : (qstar : ℝ)⁻¹ = (q_nn : ℝ)⁻¹ - d⁻¹ := by
    change (d * q / (d - q))⁻¹ = q⁻¹ - d⁻¹; field_simp
  let C₀ : ℝ := max (SNormLESNormFDerivOfEqConst ℝ μ q_nn : ℝ) 1
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨C₀ ^ q, Real.rpow_pos_of_pos hC₀_pos q, fun u hu huc ↦ ?_⟩
  have hsob := integral_sobolev_c1 (μ := μ) (p := q_nn) (pstar := qstar) hu huc
    (by exact_mod_cast hq.le) (show (0 : ℝ) < (qstar : ℝ) by change 0 < d * q / (d - q); positivity)
    (by omega) hinv
  have hsob_pow :
      (∫ x, |u x| ^ (qstar : ℝ) ∂μ) ^ ((d - q) / d) ≤ C₀ ^ q * ∫ x, ‖fderiv ℝ u x‖ ^ q ∂μ := by
    have hr := Real.rpow_le_rpow
      (Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _) hsob hq0.le
    rw [← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity),
      Real.mul_rpow hC₀_pos.le (Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _),
      ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity)] at hr
    have hqeq : (q_nn : ℝ) = q := rfl
    have hqseq : (qstar : ℝ) = d * q / (d - q) := rfl
    rw [hqeq, one_div_mul_cancel hq0.ne', Real.rpow_one, hqseq,
      show 1 / (d * q / (d - q)) * q = (d - q) / d by field_simp] at hr
    simpa only [hqseq] using hr
  have hconj : Real.HolderConjugate (d / (d - q)) (d / q) := by
    rw [Real.holderConjugate_iff]
    exact ⟨(one_lt_div hdq).mpr (by linarith), by field_simp; ring⟩
  have hhold := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) hconj
    (f := fun x ↦ |u x| ^ q) (g := fun x ↦ |u x| ^ (2 * q / d))
    (Eventually.of_forall fun _ ↦ by positivity) (Eventually.of_forall fun _ ↦ by positivity)
    (memLp_abs_rpow_of_hasCompactSupport hu.continuous huc hq0 _)
    (memLp_abs_rpow_of_hasCompactSupport hu.continuous huc (by positivity) _)
  have hsplit : (fun x ↦ |u x| ^ (q * (1 + 2 / d))) =
      fun x ↦ |u x| ^ q * |u x| ^ (2 * q / d) := by
    ext x; rw [← Real.rpow_add_of_nonneg (abs_nonneg _) hq0.le (by positivity)]; congr 1; ring
  have hfac1 : (fun x ↦ (|u x| ^ q) ^ (d / (d - q))) = fun x ↦ |u x| ^ (qstar : ℝ) := by
    ext x; rw [← Real.rpow_mul (abs_nonneg _)]; congr 1; change q * (d / (d - q)) = d * q / (d - q)
    ring
  have hfac2 : (fun x ↦ (|u x| ^ (2 * q / d)) ^ (d / q)) = fun x ↦ |u x| ^ 2 := by
    ext x; rw [← Real.rpow_mul (abs_nonneg _),
      show 2 * q / d * (d / q) = (2 : ℝ) by field_simp, Real.rpow_two]
  rw [hsplit]
  rw [hfac1, hfac2, show 1 / (d / (d - q)) = (d - q) / d by field_simp,
    show 1 / (d / q) = q / d by field_simp] at hhold
  exact hhold.trans (mul_le_mul_of_nonneg_right hsob_pow
    (Real.rpow_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) _))

private lemma exists_c1_compactSupport_gagliardoNirenberg_supercritical
    (μ : Measure E) [μ.IsAddHaarMeasure] (hdim : 2 ≤ Module.finrank ℝ E)
    {q : ℝ} (hdq : (Module.finrank ℝ E : ℝ) ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : E → ℝ), ContDiff ℝ 1 u → HasCompactSupport u →
      ∫ x, |u x| ^ (q * (1 + 2 / (Module.finrank ℝ E : ℝ))) ∂μ ≤
        C * (∫ x, ‖fderiv ℝ u x‖ ^ q ∂μ) *
          (∫ x, |u x| ^ 2 ∂μ) ^ (q / (Module.finrank ℝ E : ℝ)) := by
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  have hd2 : (2 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hdim
  have hd_pos : 0 < d := by linarith
  have hd1 : 0 < d - 1 := by linarith
  have hq1 : 1 < q := by linarith
  have hq0 : 0 < q := by linarith
  set p : ℝ := q * (1 + 2 / d)
  have hp_pos : 0 < p := by positivity
  set α : ℝ := q * (d - 1) * (d + 2) / d ^ 2
  have hα_ge2 : 2 ≤ α := by rw [le_div_iff₀ (sq_pos_of_pos hd_pos)]; nlinarith
  have hα1 : 1 < α := by linarith
  have hα0 : 0 < α := by linarith
  let p1star : ℝ≥0 := ⟨d / (d - 1), by positivity⟩
  have hinv1 : (p1star : ℝ)⁻¹ = ((1 : ℝ≥0) : ℝ)⁻¹ - d⁻¹ := by
    change (d / (d - 1))⁻¹ = ((1 : ℝ≥0) : ℝ)⁻¹ - d⁻¹; rw [NNReal.coe_one]; field_simp
  let C₁ : ℝ := max (SNormLESNormFDerivOfEqConst ℝ μ 1 : ℝ) 1
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨(C₁ * α) ^ q, Real.rpow_pos_of_pos (mul_pos hC₁_pos hα0) q, fun u hu huc ↦ ?_⟩
  let w : ℕ → E → ℝ :=
    fun n x ↦ (u x ^ 2 + (((n : ℝ) + 1)⁻¹) ^ 2) ^ (α / 2) - (((n : ℝ) + 1)⁻¹) ^ α
  have hstep (n : ℕ) :
      (∫ x, |w n x| ^ (d / (d - 1)) ∂μ) ^ ((d - 1) / d) ≤
        C₁ * α * ∫ x, (u x ^ 2 + (((n : ℝ) + 1)⁻¹) ^ 2) ^ ((α - 1) / 2) * ‖fderiv ℝ u x‖ ∂μ := by
    have hε : 0 < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
    obtain ⟨hw_cd, hw_supp, -, -, hw_norm⟩ := smooth_power_properties hu huc hα1 hε
    have hsob := integral_sobolev_c1 (μ := μ) (p := 1) (pstar := p1star) hw_cd hw_supp le_rfl
      (show (0 : ℝ) < (p1star : ℝ) by change 0 < d / (d - 1); positivity) (by omega) hinv1
    change (∫ x, |w n x| ^ (d / (d - 1)) ∂μ) ^ (1 / (d / (d - 1))) ≤
      C₁ * (∫ x, ‖fderiv ℝ (w n) x‖ ^ ((1 : ℝ≥0) : ℝ) ∂μ) ^ (1 / ((1 : ℝ≥0) : ℝ)) at hsob
    rw [NNReal.coe_one, div_one, Real.rpow_one,
      show 1 / (d / (d - 1)) = (d - 1) / d by field_simp] at hsob
    have hdw_int : Integrable (fun x ↦ ‖fderiv ℝ (w n) x‖) μ :=
      (hw_cd.continuous_fderiv one_ne_zero).norm.integrable_of_hasCompactSupport
        (hw_supp.fderiv ℝ).norm
    have hrhs_int := (integrable_smooth_power_grad (μ := μ)
      (c := (((n : ℝ) + 1)⁻¹) ^ 2) hu huc hα1).const_mul α
    calc (∫ x, |w n x| ^ (d / (d - 1)) ∂μ) ^ ((d - 1) / d)
        ≤ C₁ * ∫ x, ‖fderiv ℝ (w n) x‖ ∂μ := by simpa only [Real.rpow_one] using hsob
      _ ≤ C₁ * ∫ x, α * ((u x ^ 2 + (((n : ℝ) + 1)⁻¹) ^ 2) ^ ((α - 1) / 2) *
            ‖fderiv ℝ u x‖) ∂μ := mul_le_mul_of_nonneg_left
          (integral_mono hdw_int hrhs_int fun x ↦ by simpa only [mul_assoc] using hw_norm x)
          hC₁_pos.le
      _ = C₁ * α * ∫ x, (u x ^ 2 + (((n : ℝ) + 1)⁻¹) ^ 2) ^ ((α - 1) / 2) * ‖fderiv ℝ u x‖ ∂μ := by
          rw [integral_const_mul, mul_assoc]
  have hlim_lhs :
      Tendsto (fun n ↦ (∫ x, |w n x| ^ (d / (d - 1)) ∂μ) ^ ((d - 1) / d)) atTop
        (𝓝 ((∫ x, |u x| ^ p ∂μ) ^ ((d - 1) / d))) := by
    refine ((Real.continuous_rpow_const (by positivity : 0 ≤ (d - 1) / d)).tendsto _).comp ?_
    refine tendsto_integral_of_dominated_convergence
      ((tsupport u).indicator fun x ↦ ((u x ^ 2 + 1) ^ (α / 2)) ^ (d / (d - 1)))
      (fun n ↦ ?_)
      ((((((hu.continuous.pow 2).add continuous_const).rpow_const
          fun _ ↦ Or.inr (by linarith : 0 ≤ α / 2)).rpow_const
        fun _ ↦ Or.inr (div_pos hd_pos hd1).le).locallyIntegrable.integrableOn_isCompact huc
        ).integrable_indicator huc.measurableSet)
      (fun n ↦ Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ ?_)
    · obtain ⟨hw_cd, -, -, -, -⟩ := smooth_power_properties hu huc hα1 (ε := ((n : ℝ) + 1)⁻¹)
        (inv_pos.mpr (by positivity))
      exact (hw_cd.continuous.abs.rpow_const
        fun _ ↦ Or.inr (div_pos hd_pos hd1).le).aestronglyMeasurable
    · have hε : 0 < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
      have hε_le : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      obtain ⟨-, -, hw_nn, hw_zero, -⟩ := smooth_power_properties hu huc hα1 hε
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), abs_of_nonneg (hw_nn x)]
      by_cases hx : x ∈ tsupport u
      · rw [Set.indicator_of_mem hx]
        refine Real.rpow_le_rpow (hw_nn x) ?_ (div_pos hd_pos hd1).le
        exact (sub_le_self _ (Real.rpow_nonneg hε.le _)).trans
          (Real.rpow_le_rpow (by positivity) (by nlinarith) (by linarith))
      · have hw0 := hw_zero x (image_eq_zero_of_notMem_tsupport hx)
        dsimp only at hw0 ⊢
        rw [Set.indicator_of_notMem hx, hw0, Real.zero_rpow (div_pos hd_pos hd1).ne']
    · have habs := ((Real.continuous_rpow_const (div_pos hd_pos hd1).le).tendsto _).comp
        (continuous_abs.tendsto _ |>.comp (tendsto_smooth_power_pointwise (a := u x) hα1))
      have heq : |(|u x| ^ α)| ^ (d / (d - 1)) = |u x| ^ p := by
        rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), ← Real.rpow_mul (abs_nonneg _)]
        congr 1; dsimp [α, p]; field_simp
      simpa only [Function.comp_def, heq] using habs
  have hmain := le_of_tendsto_of_tendsto hlim_lhs
    (tendsto_const_nhds.mul (tendsto_smooth_power_grad_integral hu huc hα1))
    (Eventually.of_forall hstep)
  set r : ℝ := (α - 1) * q / (q - 1)
  have hhold1 := holder_abs_rpow_fderiv (μ := μ) hu huc hα1 hq1
  set lam : ℝ := 1 - q / (d * (q - 1))
  have h1mlam_pos : 0 < 1 - lam := by dsimp [lam]; rw [sub_sub_cancel]; positivity
  have hlam_nn : 0 ≤ lam := by dsimp [lam]; rw [sub_nonneg, div_le_one (by positivity)]; nlinarith
  have hr_comb : lam * p + (1 - lam) * 2 = r := by dsimp [lam, p, r, α]; field_simp; ring
  have hI_nn : 0 ≤ ∫ x, |u x| ^ p ∂μ := integral_nonneg fun _ ↦ by positivity
  have hIg_nn : 0 ≤ ∫ x, ‖fderiv ℝ u x‖ ^ q ∂μ := integral_nonneg fun _ ↦ by positivity
  have hI2_nn : 0 ≤ ∫ x, |u x| ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hIr_bound :
      (∫ x, |u x| ^ r ∂μ) ^ ((q - 1) / q) ≤
        (∫ x, |u x| ^ p ∂μ) ^ (lam * (q - 1) / q) * (∫ x, |u x| ^ 2 ∂μ) ^ (1 / d) := by
    rcases eq_or_lt_of_le hlam_nn with hlam0 | hlam_pos
    · have hr2 : r = 2 := by rw [← hr_comb, ← hlam0]; ring
      have hqd_eq : (q - 1) / q = 1 / d := by
        have h1 : q / (d * (q - 1)) = 1 := by dsimp [lam] at hlam0; linarith
        have h2 : q = d * (q - 1) := (div_eq_one_iff_eq (by positivity)).mp h1
        field_simp; linarith
      rw [← hlam0, zero_mul, zero_div, Real.rpow_zero, one_mul, hr2, hqd_eq]
      simp_rw [Real.rpow_two]; exact le_rfl
    · have hconj2 : Real.HolderConjugate (1 / lam) (1 / (1 - lam)) := by
        rw [Real.holderConjugate_iff]
        exact ⟨(one_lt_div hlam_pos).mpr (by linarith), by field_simp; ring⟩
      have hhold2 := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) hconj2
        (f := fun x ↦ |u x| ^ (lam * p)) (g := fun x ↦ |u x| ^ ((1 - lam) * 2))
        (Eventually.of_forall fun _ ↦ by positivity) (Eventually.of_forall fun _ ↦ by positivity)
        (memLp_abs_rpow_of_hasCompactSupport hu.continuous huc (mul_pos hlam_pos hp_pos) _)
        (memLp_abs_rpow_of_hasCompactSupport hu.continuous huc (by positivity) _)
      have hsplit : (fun x ↦ |u x| ^ r) =
          fun x ↦ |u x| ^ (lam * p) * |u x| ^ ((1 - lam) * 2) := by
        ext x; rw [← Real.rpow_add_of_nonneg (abs_nonneg _) (by positivity) (by positivity),
          hr_comb]
      have hf1 : (fun x ↦ (|u x| ^ (lam * p)) ^ (1 / lam)) = fun x ↦ |u x| ^ p := by
        ext x; rw [← Real.rpow_mul (abs_nonneg _), show lam * p * (1 / lam) = p by field_simp]
      have hf2 : (fun x ↦ (|u x| ^ ((1 - lam) * 2)) ^ (1 / (1 - lam))) = fun x ↦ |u x| ^ 2 := by
        ext x; rw [← Real.rpow_mul (abs_nonneg _),
          show (1 - lam) * 2 * (1 / (1 - lam)) = (2 : ℝ) by field_simp, Real.rpow_two]
      rw [hsplit]
      rw [hf1, hf2, one_div_one_div, one_div_one_div] at hhold2
      have hrp := Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity) hhold2
        (by positivity : 0 ≤ (q - 1) / q)
      rw [Real.mul_rpow (Real.rpow_nonneg hI_nn _) (Real.rpow_nonneg hI2_nn _),
        ← Real.rpow_mul hI_nn, ← Real.rpow_mul hI2_nn,
        show lam * ((q - 1) / q) = lam * (q - 1) / q by ring,
        show (1 - lam) * ((q - 1) / q) = 1 / d by dsimp [lam]; field_simp; ring] at hrp
      exact hrp
  rcases eq_or_lt_of_le hI_nn with hI0 | hI_pos
  · rw [← hI0]; positivity
  · have hcomb : (∫ x, |u x| ^ p ∂μ) ^ ((d - 1) / d) ≤
        (C₁ * α * (∫ x, ‖fderiv ℝ u x‖ ^ q ∂μ) ^ (1 / q) * (∫ x, |u x| ^ 2 ∂μ) ^ (1 / d)) *
          (∫ x, |u x| ^ p ∂μ) ^ (lam * (q - 1) / q) := by
      calc (∫ x, |u x| ^ p ∂μ) ^ ((d - 1) / d)
          ≤ C₁ * α * ((∫ x, |u x| ^ r ∂μ) ^ ((q - 1) / q) *
              (∫ x, ‖fderiv ℝ u x‖ ^ q ∂μ) ^ (1 / q)) :=
            hmain.trans (mul_le_mul_of_nonneg_left hhold1 (by positivity))
        _ ≤ C₁ * α * (((∫ x, |u x| ^ p ∂μ) ^ (lam * (q - 1) / q) *
              (∫ x, |u x| ^ 2 ∂μ) ^ (1 / d)) *
              (∫ x, ‖fderiv ℝ u x‖ ^ q ∂μ) ^ (1 / q)) := by gcongr
        _ = _ := by ring
    rw [show (d - 1) / d = 1 / q + lam * (q - 1) / q by dsimp [lam]; field_simp; ring,
      Real.rpow_add hI_pos] at hcomb
    have hIq := le_of_mul_le_mul_right hcomb (Real.rpow_pos_of_pos hI_pos _)
    have hfinal := Real.rpow_le_rpow (Real.rpow_nonneg hI_pos.le _) hIq hq0.le
    rw [← Real.rpow_mul hI_pos.le, one_div_mul_cancel hq0.ne', Real.rpow_one,
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hI2_nn _),
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hIg_nn _),
      ← Real.rpow_mul hIg_nn, one_div_mul_cancel hq0.ne', Real.rpow_one,
      ← Real.rpow_mul hI2_nn, one_div_mul_eq_div] at hfinal
    exact hfinal

end DimGeTwo

/-! ### Unified test-function estimate and density transfer to `W^{1,q}_0(Ω, μ)` -/

section SpatialTransfer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

private lemma exists_c1_compactSupport_gagliardoNirenberg (μ : Measure E) [μ.IsAddHaarMeasure]
    {q : ℝ} (hq : 1 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : E → ℝ), ContDiff ℝ 1 u → HasCompactSupport u →
      ∫ x, |u x| ^ (q * (1 + 2 / (Module.finrank ℝ E : ℝ))) ∂μ ≤
        C * (∫ x, ‖fderiv ℝ u x‖ ^ q ∂μ) *
          (∫ x, |u x| ^ 2 ∂μ) ^ (q / (Module.finrank ℝ E : ℝ)) := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Module.finrank_pos (R := ℝ) (M := E))) with h1 | h2
  · exact exists_c1_compactSupport_gagliardoNirenberg_dim_one μ h1.symm hq
  · by_cases hqd : q < (Module.finrank ℝ E : ℝ)
    · exact exists_c1_compactSupport_gagliardoNirenberg_subcritical μ h2 hq hqd
    · exact exists_c1_compactSupport_gagliardoNirenberg_supercritical μ h2 (not_lt.mp hqd)

private lemma w1p_top_value_ae_zero_of_gradient_eq_zero {q : ℝ} (hq : 1 < q)
    [Fact (1 ≤ ENNReal.ofReal q)] (u : TauCeti.W1p μ ⊤ (ENNReal.ofReal q))
    (hg : TauCeti.W1p.gradient u = 0) : (TauCeti.W1p.value u : E → ℝ) =ᵐ[μ] 0 := by
  obtain ⟨c, hc⟩ := TauCeti.W1p.exists_value_ae_eq_const_of_gradient_eq_zero isPreconnected_univ hg
  have hc' : ∀ᵐ x ∂μ, TauCeti.W1p.value u x = c := ae_top hc
  have hmem : MemLp (fun _ : E ↦ c) (ENNReal.ofReal q) μ :=
    (memLp_top (Lp.memLp (TauCeti.W1p.value u))).ae_eq hc'
  have hc0 : c = 0 := by
    by_contra hne
    have hμ0 : μ ≠ 0 := fun h0 ↦ by have := measure_univ_of_isAddLeftInvariant μ; simp [h0] at this
    have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr (by linarith)).ne'
    have hlt := hmem.eLpNorm_lt_top
    rw [eLpNorm_const c hq0 hμ0, measure_univ_of_isAddLeftInvariant μ,
      ENNReal.top_rpow_of_pos (one_div_pos.mpr (ENNReal.toReal_pos hq0 ENNReal.ofReal_ne_top)),
      ENNReal.mul_top (eNorm_ne_zero.mpr hne)] at hlt
    exact lt_irrefl _ hlt
  filter_upwards [hc'] with x hx; simp [hx, hc0]

private lemma w1p_top_compact_gagliardoNirenberg_lintegral {q C : ℝ} (hq : 1 < q)
    [Fact (1 ≤ ENNReal.ofReal q)] (hC : 0 < C)
    (htest : ∀ (u : E → ℝ), ContDiff ℝ 1 u → HasCompactSupport u →
      ∫ x, |u x| ^ (q * (1 + 2 / (Module.finrank ℝ E : ℝ))) ∂μ ≤
        C * (∫ x, ‖fderiv ℝ u x‖ ^ q ∂μ) *
          (∫ x, |u x| ^ 2 ∂μ) ^ (q / (Module.finrank ℝ E : ℝ)))
    (u : TauCeti.W1p μ ⊤ (ENNReal.ofReal q)) {K : Set E} (hK : IsCompact K)
    (huK : ∀ᵐ x ∂(μ.restrict ((⊤ : Opens E) : Set E)), x ∉ K →
      (u : TauCeti.Sobolev1JetLp μ ⊤ (ENNReal.ofReal q)) x = 0)
    (hmem2 : MemLp (TauCeti.W1p.value u : E → ℝ) 2 μ) :
    let d : ℕ := Module.finrank ℝ E
    ∫⁻ x, ENNReal.ofReal (|TauCeti.W1p.value u x| ^ (q * (1 + 2 / (d : ℝ)))) ∂μ ≤
      ENNReal.ofReal C *
        (∫⁻ x, ENNReal.ofReal (‖TauCeti.W1p.gradient u x‖ ^ q) ∂μ) *
        (∫⁻ x, ENNReal.ofReal (|TauCeti.W1p.value u x| ^ 2) ∂μ) ^ (q / (d : ℝ)) := by
  dsimp only
  set d : ℕ := Module.finrank ℝ E
  set p : ℝ := q * (1 + 2 / (d : ℝ))
  have hq0 : 0 < q := by linarith
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Module.finrank_pos (R := ℝ) (M := E))
  have hp_pos : 0 < p := by positivity
  have hpne : ENNReal.ofReal q ≠ ∞ := ENNReal.ofReal_ne_top
  let phi : ℕ → ContDiffBump (0 : E) := fun k ↦
    ⟨1 / ((k : ℝ) + 1) / 2, 1 / ((k : ℝ) + 1), by positivity, half_lt_self (by positivity)⟩
  let vseq : ℕ → TauCeti.W1p μ ⊤ (ENNReal.ofReal q) :=
    fun k ↦ TauCeti.W1p.normedBumpL hpne (phi k) u
  have hv_tendsto :
      Tendsto (fun k ↦ TauCeti.W1p.value (vseq k)) atTop (𝓝 (TauCeti.W1p.value u)) := by
    simpa only [Function.comp_def, TauCeti.W1p.valueL_apply] using
      ((map_continuous (TauCeti.W1p.valueL (mu := μ) (Omega := ⊤) (p := ENNReal.ofReal q))
        ).tendsto u).comp (TauCeti.W1p.tendsto_normedBumpL hpne (phi := phi)
          tendsto_one_div_add_atTop_nhds_zero_nat u)
  obtain ⟨ns, -, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hv_tendsto).exists_seq_tendsto_ae
  have hbound (k : ℕ) :
      ∫⁻ x, ENNReal.ofReal (|TauCeti.W1p.value (vseq k) x| ^ p) ∂μ ≤
        ENNReal.ofReal C *
          (∫⁻ x, ENNReal.ofReal (‖TauCeti.W1p.gradient u x‖ ^ q) ∂μ) *
          (∫⁻ x, ENNReal.ofReal (|TauCeti.W1p.value u x| ^ 2) ∂μ) ^ (q / (d : ℝ)) := by
    obtain ⟨Φ, hΦ⟩ := TauCeti.W1p.normedBumpL_mem_range_of_ae_eq_zero hpne (phi k) hK huK
    have hΦ_val : (TauCeti.W1p.value (vseq k) : E → ℝ) =ᵐ[μ] (Φ : E → ℝ) := by
      dsimp [vseq]; rw [← hΦ]; exact TauCeti.W1p.value_ofTestFunctionₗ_top_ae Φ
    have hΦ_grad : (TauCeti.W1p.gradient (vseq k) : E → E) =ᵐ[μ] ∇ (Φ : E → ℝ) := by
      dsimp [vseq]; rw [← hΦ]; exact TauCeti.W1p.gradient_ofTestFunctionₗ_top_ae Φ
    have hofReal := ENNReal.ofReal_le_ofReal
      (htest Φ (Φ.contDiff.of_le (by simp)) Φ.hasCompactSupport)
    have hΦ_ig : Integrable (fun x ↦ ‖fderiv ℝ (Φ : E → ℝ) x‖ ^ q) μ :=
      (((Φ.contDiff.of_le (by simp)).continuous_fderiv one_ne_zero).norm.rpow_const
        fun _ ↦ Or.inr hq0.le).integrable_of_hasCompactSupport
        (HasCompactSupport.comp_left (g := fun y : ℝ ↦ y ^ q) (Φ.hasCompactSupport.fderiv ℝ).norm
          (by simp [Real.zero_rpow hq0.ne']))
    have hΦ_i2 : Integrable (fun x ↦ |(Φ : E → ℝ) x| ^ 2) μ := by
      simpa only [Real.rpow_two] using
        integrable_abs_rpow_of_hasCompactSupport (μ := μ) Φ.continuous Φ.hasCompactSupport two_pos
    rw [ofReal_integral_eq_lintegral_ofReal (integrable_abs_rpow_of_hasCompactSupport (μ := μ)
          Φ.continuous Φ.hasCompactSupport hp_pos) (Eventually.of_forall fun _ ↦ by positivity),
      ENNReal.ofReal_mul (mul_nonneg hC.le (integral_nonneg fun _ ↦ by positivity)),
      ENNReal.ofReal_mul hC.le,
      ofReal_integral_eq_lintegral_ofReal hΦ_ig (Eventually.of_forall fun _ ↦ by positivity),
      ← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity),
      ofReal_integral_eq_lintegral_ofReal hΦ_i2 (Eventually.of_forall fun _ ↦ sq_nonneg _)]
      at hofReal
    have hΦ_conv : (Φ : E → ℝ) =ᵐ[μ]
        (phi k).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] (TauCeti.W1p.value u : E → ℝ) := by
      have h2 := ae_top (TauCeti.normedBumpLp_ae_eq_convolution
        (mu := μ.restrict ((⊤ : Opens E) : Set E)) hpne (phi k) (Lp.memLp (TauCeti.W1p.value u)))
      rw [Lp.toLp_coeFn, ← TauCeti.W1p.value_normedBumpL hpne (phi k) u] at h2
      have htop : μ.restrict ((⊤ : Opens E) : Set E) = μ := by
        rw [Opens.coe_top, Measure.restrict_univ]
      exact hΦ_val.symm.trans (h2.mono fun x hx ↦ by simpa only [htop] using hx)
    have hL2_le : ∫⁻ x, ENNReal.ofReal (|(Φ : E → ℝ) x| ^ 2) ∂μ ≤
        ∫⁻ x, ENNReal.ofReal (|TauCeti.W1p.value u x| ^ 2) ∂μ := by
      have hpow := ENNReal.rpow_le_rpow ((eLpNorm_congr_ae hΦ_conv).trans_le
        (TauCeti.eLpNorm_normed_convolution_le (mu := μ) (p := 2) ENNReal.ofNat_ne_top (phi k)
          hmem2)) (by positivity : (0 : ℝ) ≤ 2)
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
        ← lintegral_norm_rpow_eq_eLpNorm_rpow two_pos Φ.continuous.aestronglyMeasurable,
        ← lintegral_norm_rpow_eq_eLpNorm_rpow two_pos hmem2.aestronglyMeasurable] at hpow
      simpa only [Real.norm_eq_abs, Real.rpow_two] using hpow
    have hgrad_le : ∫⁻ x, ENNReal.ofReal (‖fderiv ℝ (Φ : E → ℝ) x‖ ^ q) ∂μ ≤
        ∫⁻ x, ENNReal.ofReal (‖TauCeti.W1p.gradient u x‖ ^ q) ∂μ := by
      have hnorm : ‖TauCeti.W1p.gradient (vseq k)‖ ≤ ‖TauCeti.W1p.gradient u‖ := by
        rw [TauCeti.W1p.gradient_normedBumpL]
        simpa using (TauCeti.normedBumpLp (F := E) hpne (phi k)
          (μ.restrict ((⊤ : Opens E) : Set E))).le_of_opNorm_le
            (TauCeti.norm_normedBumpLp_le_one hpne (phi k)) (TauCeti.W1p.gradient u)
      have heLp : eLpNorm (TauCeti.W1p.gradient (vseq k) : E → E) (ENNReal.ofReal q) μ ≤
          eLpNorm (TauCeti.W1p.gradient u : E → E) (ENNReal.ofReal q) μ := by
        have h := ENNReal.ofReal_le_ofReal hnorm
        rw [ofReal_norm, ofReal_norm, MeasureTheory.Lp.eNorm_def, MeasureTheory.Lp.eNorm_def] at h
        simpa only [Opens.coe_top, Measure.restrict_univ] using h
      calc ∫⁻ x, ENNReal.ofReal (‖fderiv ℝ (Φ : E → ℝ) x‖ ^ q) ∂μ
          = ∫⁻ x, ENNReal.ofReal (‖TauCeti.W1p.gradient (vseq k) x‖ ^ q) ∂μ :=
            lintegral_congr_ae (hΦ_grad.mono fun x hx ↦ by
              dsimp only; rw [hx, TauCeti.norm_gradient_eq_norm_fderiv])
        _ = eLpNorm (TauCeti.W1p.gradient (vseq k) : E → E) (ENNReal.ofReal q) μ ^ q :=
            lintegral_norm_rpow_eq_eLpNorm_rpow hq0 (aesm_top (Lp.aestronglyMeasurable _))
        _ ≤ eLpNorm (TauCeti.W1p.gradient u : E → E) (ENNReal.ofReal q) μ ^ q :=
            ENNReal.rpow_le_rpow heLp hq0.le
        _ = ∫⁻ x, ENNReal.ofReal (‖TauCeti.W1p.gradient u x‖ ^ q) ∂μ :=
            (lintegral_norm_rpow_eq_eLpNorm_rpow hq0 (aesm_top (Lp.aestronglyMeasurable _))).symm
    calc ∫⁻ x, ENNReal.ofReal (|TauCeti.W1p.value (vseq k) x| ^ p) ∂μ
        = ∫⁻ x, ENNReal.ofReal (|(Φ : E → ℝ) x| ^ p) ∂μ :=
          lintegral_congr_ae (hΦ_val.mono fun x hx ↦ by dsimp only; rw [hx])
      _ ≤ _ := hofReal.trans (by gcongr)
  exact (lintegral_abs_rpow_le_liminf hp_pos (fun i ↦ aesm_top (Lp.aestronglyMeasurable _))
    (ae_top hae)).trans ((liminf_le_liminf (Eventually.of_forall fun i ↦ hbound (ns i))).trans_eq
      (liminf_const _))

private lemma w1p_top_gagliardoNirenberg_lintegral {q C : ℝ} (hq : 1 < q)
    [Fact (1 ≤ ENNReal.ofReal q)] (hC : 0 < C)
    (htest : ∀ (u : E → ℝ), ContDiff ℝ 1 u → HasCompactSupport u →
      ∫ x, |u x| ^ (q * (1 + 2 / (Module.finrank ℝ E : ℝ))) ∂μ ≤
        C * (∫ x, ‖fderiv ℝ u x‖ ^ q ∂μ) *
          (∫ x, |u x| ^ 2 ∂μ) ^ (q / (Module.finrank ℝ E : ℝ)))
    (u : TauCeti.W1p μ ⊤ (ENNReal.ofReal q)) :
    let d : ℕ := Module.finrank ℝ E
    ∫⁻ x, ENNReal.ofReal (|TauCeti.W1p.value u x| ^ (q * (1 + 2 / (d : ℝ)))) ∂μ ≤
      ENNReal.ofReal C *
        (∫⁻ x, ENNReal.ofReal (‖TauCeti.W1p.gradient u x‖ ^ q) ∂μ) *
        (∫⁻ x, ENNReal.ofReal (|TauCeti.W1p.value u x| ^ 2) ∂μ) ^ (q / (d : ℝ)) := by
  dsimp only
  set d : ℕ := Module.finrank ℝ E
  set p : ℝ := q * (1 + 2 / (d : ℝ))
  have hq0 : 0 < q := by linarith
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Module.finrank_pos (R := ℝ) (M := E))
  have hp_pos : 0 < p := by positivity
  by_cases hg0 : ∫⁻ x, ENNReal.ofReal (‖TauCeti.W1p.gradient u x‖ ^ q) ∂μ = 0
  · have hge : TauCeti.W1p.gradient u = 0 := by
      have h1 : eLpNorm (TauCeti.W1p.gradient u : E → E) (ENNReal.ofReal q) μ ^ q = 0 := by
        rw [← lintegral_norm_rpow_eq_eLpNorm_rpow hq0 (aesm_top (Lp.aestronglyMeasurable _)), hg0]
      have h3 : (TauCeti.W1p.gradient u : E → E) =ᵐ[μ] 0 :=
        (eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.mpr hq0).ne').mp
          ((ENNReal.rpow_eq_zero_iff.mp h1).elim (·.1) (fun h ↦ by linarith [h.2]))
      have h3' : (TauCeti.W1p.gradient u : E → E) =ᵐ[μ.restrict ((⊤ : Opens E) : Set E)] 0 := by
        simpa only [Opens.coe_top, Measure.restrict_univ] using h3
      exact Lp.ext (h3'.trans (Lp.coeFn_zero E _ _).symm)
    have hlhs0 : ∫⁻ x, ENNReal.ofReal (|TauCeti.W1p.value u x| ^ p) ∂μ = 0 := by
      rw [lintegral_eq_zero_iff' (((continuous_abs.rpow_const fun _ ↦ Or.inr hp_pos.le
        ).comp_aestronglyMeasurable (aesm_top (Lp.aestronglyMeasurable _))
        ).aemeasurable.ennreal_ofReal)]
      filter_upwards [w1p_top_value_ae_zero_of_gradient_eq_zero hq u hge] with x hx
      simp [hx, Real.zero_rpow hp_pos.ne']
    rw [hlhs0]; exact bot_le
  by_cases hL2_top : ∫⁻ x, ENNReal.ofReal (|TauCeti.W1p.value u x| ^ 2) ∂μ = ∞
  · rw [hL2_top, ENNReal.top_rpow_of_pos (by positivity),
      ENNReal.mul_top (mul_ne_zero (ENNReal.ofReal_pos.mpr hC).ne' hg0)]
    exact le_top
  have hmem2 : MemLp (TauCeti.W1p.value u : E → ℝ) 2 μ := by
    rw [memLp_iff, lt_top_iff_ne_top]
    intro hinf
    have heq := lintegral_norm_rpow_eq_eLpNorm_rpow two_pos
      (aesm_top (Lp.aestronglyMeasurable (TauCeti.W1p.value u)))
    rw [show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num, hinf,
      ENNReal.top_rpow_of_pos two_pos] at heq
    exact hL2_top (by simpa only [Real.norm_eq_abs, Real.rpow_two] using heq)
  let bump : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨M, hM_bound⟩ := (((bump.contDiff (n := 1)).continuous_fderiv
    one_ne_zero).norm.bddAbove_range_of_hasCompactSupport (bump.hasCompactSupport.fderiv ℝ).norm)
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hM_bound ⟨0, rfl⟩)
  let χ : ℕ → E → ℝ := fun n x ↦ bump (((n : ℝ) + 1)⁻¹ • x)
  have hχ_cd (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (χ n) := bump.contDiff.comp (contDiff_const_smul _)
  have hχ_le (n : ℕ) (x : E) : |χ n x| ≤ 1 + M := by
    rw [abs_of_nonneg bump.nonneg]; linarith [bump.le_one (x := ((n : ℝ) + 1)⁻¹ • x)]
  have hχ_grad (n : ℕ) (x : E) : ‖∇ (χ n) x‖ ≤ 1 + M := by
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [TauCeti.norm_gradient_eq_norm_fderiv]; dsimp [χ]
    rw [fderiv_comp_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn)]
    have h1 : ((n : ℝ) + 1)⁻¹ * ‖fderiv ℝ (bump : E → ℝ) (((n : ℝ) + 1)⁻¹ • x)‖ ≤ 1 * M :=
      mul_le_mul (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]))
        (hM_bound ⟨_, rfl⟩) (norm_nonneg _) zero_le_one
    linarith
  let un : ℕ → TauCeti.W1p μ ⊤ (ENNReal.ofReal q) := fun n ↦
    TauCeti.W1p.contDiffSMul (χ n) (hχ_cd n) (by linarith) (fun x _ ↦ hχ_le n x)
      (fun x _ ↦ hχ_grad n x) u
  have hvT (n : ℕ) := TauCeti.W1p.value_contDiffSMul_ae (psi := χ n) (hχ_cd n) (by linarith)
    (fun x _ ↦ hχ_le n x) (fun x _ ↦ hχ_grad n x) u
  have hgT (n : ℕ) := TauCeti.W1p.gradient_contDiffSMul_ae (psi := χ n) (hχ_cd n) (by linarith)
    (fun x _ ↦ hχ_le n x) (fun x _ ↦ hχ_grad n x) u
  have hχ_one {n : ℕ} {x : E} (hx : ‖x‖ < (n : ℝ) + 1) : χ n =ᶠ[𝓝 x] fun _ ↦ 1 := by
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hx)] with y hy
    apply bump.one_of_mem_closedBall
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn),
      inv_mul_le_iff₀ hn]
    simpa [bump] using (mem_ball_zero_iff.mp hy).le
  have hχ_zero {n : ℕ} {x : E} (hx : 2 * ((n : ℝ) + 1) < ‖x‖) : χ n =ᶠ[𝓝 x] fun _ ↦ 0 := by
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
    apply bump.zero_of_le_dist
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn),
      le_inv_mul_iff₀ hn]
    change ((n : ℝ) + 1) * 2 ≤ ‖y‖; linarith
  have hun_bound (n : ℕ) :
      ∫⁻ x, ENNReal.ofReal (|TauCeti.W1p.value (un n) x| ^ p) ∂μ ≤
        ENNReal.ofReal C *
          (∫⁻ x, ENNReal.ofReal (‖TauCeti.W1p.gradient (un n) x‖ ^ q) ∂μ) *
          (∫⁻ x, ENNReal.ofReal (|TauCeti.W1p.value u x| ^ 2) ∂μ) ^ (q / (d : ℝ)) := by
    have huK : ∀ᵐ x ∂(μ.restrict ((⊤ : Opens E) : Set E)),
        x ∉ closedBall (0 : E) (2 * ((n : ℝ) + 1)) →
        (un n : TauCeti.Sobolev1JetLp μ ⊤ (ENNReal.ofReal q)) x = 0 := by
      filter_upwards [TauCeti.W1p.value_apply_ae (un n), TauCeti.W1p.gradient_apply_ae (un n),
        hvT n, hgT n] with x hv hg hvn hgn hx
      have hψ := hχ_zero (by simpa only [mem_closedBall_zero_iff, not_le] using hx)
      exact (WithLp.ext_iff _).mpr (Prod.ext
        (by change WithLp.fst _ = 0; rw [← hv, hvn, hψ.eq_of_nhds, zero_smul])
        (by change WithLp.snd _ = 0
            rw [← hg, hgn, hψ.eq_of_nhds, hψ.gradient_eq.trans (gradient_fun_const _ _),
              zero_smul, smul_zero, add_zero]))
    have hval_le : ∀ᵐ x ∂μ, |TauCeti.W1p.value (un n) x| ≤ |TauCeti.W1p.value u x| := by
      filter_upwards [ae_top (hvT n)] with x hx
      rw [hx, smul_eq_mul, abs_mul, abs_of_nonneg bump.nonneg]
      exact mul_le_of_le_one_left (abs_nonneg _) bump.le_one
    have hmem2_n : MemLp (TauCeti.W1p.value (un n) : E → ℝ) 2 μ :=
      hmem2.mono (aesm_top (Lp.aestronglyMeasurable _))
        (hval_le.mono fun x hx ↦ by simpa only [Real.norm_eq_abs] using hx)
    refine (w1p_top_compact_gagliardoNirenberg_lintegral hq hC htest (un n)
      (isCompact_closedBall (0 : E) (2 * ((n : ℝ) + 1))) huK hmem2_n).trans
      (mul_le_mul_right (ENNReal.rpow_le_rpow (lintegral_mono_ae (hval_le.mono fun x hx ↦
        ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _) hx 2))) (by positivity)) _)
  have hval_lim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ TauCeti.W1p.value (un n) x) atTop
      (𝓝 (TauCeti.W1p.value u x)) := by
    filter_upwards [ae_all_iff.mpr fun n ↦ ae_top (hvT n)] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop ‖x‖] with n hn
    rw [hx n, (hχ_one (by linarith)).eq_of_nhds, one_smul]
  have hgrad_tendsto :
      Tendsto (fun n ↦ eLpNorm (TauCeti.W1p.gradient (un n) : E → E) (ENNReal.ofReal q) μ)
        atTop (𝓝 (eLpNorm (TauCeti.W1p.gradient u : E → E) (ENNReal.ofReal q) μ)) := by
    have hall := ae_all_iff.mpr fun n ↦ ae_top (hgT n)
    have hsub := TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (l := atTop)
      (g := (TauCeti.W1p.gradient u : E → E)) (C := (1 + M).toNNReal) ENNReal.ofReal_ne_top
      (Eventually.of_forall fun n ↦ aesm_top (Lp.aestronglyMeasurable
        (TauCeti.W1p.gradient (un n))))
      ((memLp_top (Lp.memLp (TauCeti.W1p.gradient u))).norm.add
        (memLp_top (Lp.memLp (TauCeti.W1p.value u))).norm)
      (Eventually.of_forall fun n ↦ ?_) ?_
    · have hLp : Tendsto (fun n ↦ TauCeti.W1p.gradient (un n)) atTop
          (𝓝 (TauCeti.W1p.gradient u)) := by
        rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
        simpa only [Opens.coe_top, Measure.restrict_univ] using hsub
      simpa only [Function.comp_def, MeasureTheory.Lp.eNorm_def, Opens.coe_top,
        Measure.restrict_univ] using
        (continuous_eNorm.tendsto (TauCeti.W1p.gradient u)).comp hLp
    · filter_upwards [hall] with x hx
      have hdiff : TauCeti.W1p.gradient (un n) x - TauCeti.W1p.gradient u x =
          (χ n x - 1) • TauCeti.W1p.gradient u x + TauCeti.W1p.value u x • ∇ (χ n) x := by
        rw [hx n, sub_smul, one_smul]; abel
      have hle : ‖TauCeti.W1p.gradient (un n) x - TauCeti.W1p.gradient u x‖ ≤
          (1 + M) * (‖TauCeti.W1p.gradient u x‖ + ‖TauCeti.W1p.value u x‖) := by
        rw [hdiff]
        have h1 : |χ n x - 1| ≤ 1 := abs_le.mpr
          ⟨by linarith [bump.nonneg (x := ((n : ℝ) + 1)⁻¹ • x)],
            by linarith [bump.le_one (x := ((n : ℝ) + 1)⁻¹ • x)]⟩
        calc ‖(χ n x - 1) • TauCeti.W1p.gradient u x + TauCeti.W1p.value u x • ∇ (χ n) x‖
            ≤ |χ n x - 1| * ‖TauCeti.W1p.gradient u x‖ +
                ‖TauCeti.W1p.value u x‖ * ‖∇ (χ n) x‖ := by
              simpa only [norm_smul, Real.norm_eq_abs] using
                norm_add_le ((χ n x - 1) • TauCeti.W1p.gradient u x)
                  (TauCeti.W1p.value u x • ∇ (χ n) x)
          _ ≤ 1 * ‖TauCeti.W1p.gradient u x‖ + ‖TauCeti.W1p.value u x‖ * (1 + M) :=
              add_le_add (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
                (mul_le_mul_of_nonneg_left (hχ_grad n x) (norm_nonneg _))
          _ ≤ _ := by nlinarith [norm_nonneg (TauCeti.W1p.gradient u x)]
      have h2 := ENNReal.ofReal_le_ofReal hle
      rwa [ofReal_norm, ENNReal.ofReal_mul (by linarith),
        ← Real.norm_of_nonneg (by positivity : 0 ≤ ‖TauCeti.W1p.gradient u x‖ +
          ‖TauCeti.W1p.value u x‖), ofReal_norm,
        ← Real.coe_toNNReal (1 + M) (by linarith), ENNReal.ofReal_coe_nnreal] at h2
    · filter_upwards [hall] with x hx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop ‖x‖] with n hn
      have hψ := hχ_one (n := n) (x := x) (by linarith)
      rw [hx n, hψ.eq_of_nhds, one_smul, hψ.gradient_eq.trans (gradient_fun_const _ _),
        smul_zero, add_zero]
  have hgrad_lint_lim :
      Tendsto (fun n ↦ ∫⁻ x, ENNReal.ofReal (‖TauCeti.W1p.gradient (un n) x‖ ^ q) ∂μ) atTop
        (𝓝 (∫⁻ x, ENNReal.ofReal (‖TauCeti.W1p.gradient u x‖ ^ q) ∂μ)) := by
    have heq (v : TauCeti.W1p μ ⊤ (ENNReal.ofReal q)) :=
      lintegral_norm_rpow_eq_eLpNorm_rpow hq0 (aesm_top (Lp.aestronglyMeasurable
        (TauCeti.W1p.gradient v)))
    simp_rw [heq]; exact hgrad_tendsto.ennrpow_const q
  have hrhs_lim := ENNReal.Tendsto.mul_const
    (ENNReal.Tendsto.const_mul hgrad_lint_lim (Or.inr (ENNReal.ofReal_ne_top (r := C))))
    (Or.inr (ENNReal.rpow_ne_top_of_nonneg (y := q / (d : ℝ)) (by positivity) hL2_top))
  exact (lintegral_abs_rpow_le_liminf hp_pos (fun n ↦ aesm_top (Lp.aestronglyMeasurable _))
    hval_lim).trans ((liminf_le_liminf (Eventually.of_forall hun_bound)).trans_eq
      hrhs_lim.liminf_eq)

end SpatialTransfer

/-! ### Public spatial Gagliardo--Nirenberg inequalities on `W^{1,q}_0(Ω, μ)` -/

section SpatialPublic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **Spatial multiplicative Gagliardo--Nirenberg inequality on `W^{1,q}_0(Ω, μ)` (`ℝ≥0∞` form)**
across all dimensions `d = Module.finrank ℝ E ≥ 1` and all exponents `q > 1`. The constant `C > 0`
depends only on `(E, μ, q)` and is independent of the open domain `Ω`. -/
theorem exists_w1p0_gagliardoNirenberg_lintegral {q : ℝ} (hq : 1 < q) :
    let : Fact (1 ≤ ENNReal.ofReal q) := ⟨by simpa using ENNReal.ofReal_le_ofReal hq.le⟩
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Opens E) (u : TauCeti.W1p0 μ Ω (ENNReal.ofReal q)),
      let d : ℕ := Module.finrank ℝ E
      let v := TauCeti.W1p.value (u : TauCeti.W1p μ Ω (ENNReal.ofReal q))
      let g := TauCeti.W1p.gradient (u : TauCeti.W1p μ Ω (ENNReal.ofReal q))
      ∫⁻ x in (Ω : Set E), ENNReal.ofReal (|v x| ^ (q * (1 + 2 / (d : ℝ)))) ∂μ ≤
        ENNReal.ofReal C *
          (∫⁻ x in (Ω : Set E), ENNReal.ofReal (‖g x‖ ^ q) ∂μ) *
          (∫⁻ x in (Ω : Set E), ENNReal.ofReal (|v x| ^ 2) ∂μ) ^ (q / (d : ℝ)) := by
  let : Fact (1 ≤ ENNReal.ofReal q) := ⟨by simpa using ENNReal.ofReal_le_ofReal hq.le⟩
  obtain ⟨C, hC, htest⟩ := exists_c1_compactSupport_gagliardoNirenberg μ hq
  refine ⟨C, hC, fun Ω u ↦ ?_⟩
  set d : ℕ := Module.finrank ℝ E
  set p : ℝ := q * (1 + 2 / (d : ℝ))
  set v := TauCeti.W1p.value (u : TauCeti.W1p μ Ω (ENNReal.ofReal q))
  set g := TauCeti.W1p.gradient (u : TauCeti.W1p μ Ω (ENNReal.ofReal q))
  have hq0 : 0 < q := by linarith
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Module.finrank_pos (R := ℝ) (M := E))
  let utop : TauCeti.W1p μ ⊤ (ENNReal.ofReal q) :=
    (TauCeti.W1p0.extendByZeroL (le_top : Ω ≤ ⊤) u : TauCeti.W1p μ ⊤ (ENNReal.ofReal q))
  have hval_ae : (TauCeti.W1p.value utop : E → ℝ) =ᵐ[μ] (Ω : Set E).indicator (v : E → ℝ) := by
    rw [TauCeti.W1p0.value_extendByZeroL]
    exact ae_top (TauCeti.coeFn_extendByZeroLpₗᵢ ℝ Ω.isOpen.measurableSet.nullMeasurableSet
      (SetLike.coe_subset_coe.mpr (le_top : Ω ≤ ⊤)) v)
  have hgrad_ae : (TauCeti.W1p.gradient utop : E → E) =ᵐ[μ] (Ω : Set E).indicator (g : E → E) := by
    rw [TauCeti.W1p0.gradient_extendByZeroL]
    exact ae_top (TauCeti.coeFn_extendByZeroLpₗᵢ ℝ Ω.isOpen.measurableSet.nullMeasurableSet
      (SetLike.coe_subset_coe.mpr (le_top : Ω ≤ ⊤)) g)
  have hp_eq : ∫⁻ x, ENNReal.ofReal (|TauCeti.W1p.value utop x| ^ p) ∂μ =
      ∫⁻ x in (Ω : Set E), ENNReal.ofReal (|v x| ^ p) ∂μ :=
    (lintegral_congr_ae (hval_ae.mono fun x hx ↦ by rw [hx])).trans
      (by simpa only [Real.norm_eq_abs] using
        lintegral_indicator_norm_rpow (μ := μ) Ω.isOpen.measurableSet (v : E → ℝ) (by positivity))
  have hg_eq : ∫⁻ x, ENNReal.ofReal (‖TauCeti.W1p.gradient utop x‖ ^ q) ∂μ =
      ∫⁻ x in (Ω : Set E), ENNReal.ofReal (‖g x‖ ^ q) ∂μ :=
    (lintegral_congr_ae (hgrad_ae.mono fun x hx ↦ by rw [hx])).trans
      (lintegral_indicator_norm_rpow (μ := μ) Ω.isOpen.measurableSet (g : E → E) hq0)
  have h2_eq : ∫⁻ x, ENNReal.ofReal (|TauCeti.W1p.value utop x| ^ 2) ∂μ =
      ∫⁻ x in (Ω : Set E), ENNReal.ofReal (|v x| ^ 2) ∂μ :=
    (lintegral_congr_ae (hval_ae.mono fun x hx ↦ by rw [hx])).trans
      (by simpa only [Real.norm_eq_abs, Real.rpow_two] using
        lintegral_indicator_norm_rpow (μ := μ) Ω.isOpen.measurableSet (v : E → ℝ) two_pos)
  dsimp only; change ∫⁻ x in (Ω : Set E), ENNReal.ofReal (|v x| ^ p) ∂μ ≤ _
  rw [← hp_eq, ← hg_eq, ← h2_eq]
  exact w1p_top_gagliardoNirenberg_lintegral hq hC htest utop

/-- **Real-valued spatial multiplicative Gagliardo--Nirenberg inequality on `W^{1,q}_0(Ω, μ)`**
across all dimensions `d = Module.finrank ℝ E ≥ 1` and all exponents `q > 1`. Every
`u ∈ W^{1,q}_0(Ω, μ)` with `u ∈ L^2(Ω, μ)` satisfies `|u|^{q(1 + 2/d)} ∈ L^1(Ω, μ)` and the
DiBenedetto spatial embedding bound with a constant `C > 0` independent of `Ω`. -/
theorem exists_w1p0_gagliardoNirenberg {q : ℝ} (hq : 1 < q) :
    let : Fact (1 ≤ ENNReal.ofReal q) := ⟨by simpa using ENNReal.ofReal_le_ofReal hq.le⟩
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Opens E) (u : TauCeti.W1p0 μ Ω (ENNReal.ofReal q)),
      let d : ℕ := Module.finrank ℝ E
      let v := TauCeti.W1p.value (u : TauCeti.W1p μ Ω (ENNReal.ofReal q))
      let g := TauCeti.W1p.gradient (u : TauCeti.W1p μ Ω (ENNReal.ofReal q))
      MemLp v 2 (μ.restrict Ω) →
      IntegrableOn (fun x ↦ |v x| ^ (q * (1 + 2 / (d : ℝ)))) (Ω : Set E) μ ∧
        ∫ x in (Ω : Set E), |v x| ^ (q * (1 + 2 / (d : ℝ))) ∂μ ≤
          C * (∫ x in (Ω : Set E), ‖g x‖ ^ q ∂μ) *
            (∫ x in (Ω : Set E), |v x| ^ 2 ∂μ) ^ (q / (d : ℝ)) := by
  let : Fact (1 ≤ ENNReal.ofReal q) := ⟨by simpa using ENNReal.ofReal_le_ofReal hq.le⟩
  obtain ⟨C, hC, hlint⟩ := exists_w1p0_gagliardoNirenberg_lintegral (μ := μ) hq
  refine ⟨C, hC, fun Ω u hv2 ↦ ?_⟩
  set d : ℕ := Module.finrank ℝ E
  set p : ℝ := q * (1 + 2 / (d : ℝ))
  set v := TauCeti.W1p.value (u : TauCeti.W1p μ Ω (ENNReal.ofReal q))
  set g := TauCeti.W1p.gradient (u : TauCeti.W1p μ Ω (ENNReal.ofReal q))
  have hq0 : 0 < q := by linarith
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Module.finrank_pos (R := ℝ) (M := E))
  have hp_pos : 0 < p := by positivity
  have hbound : ∫⁻ x in (Ω : Set E), ENNReal.ofReal (|v x| ^ p) ∂μ ≤
      ENNReal.ofReal C * (∫⁻ x in (Ω : Set E), ENNReal.ofReal (‖g x‖ ^ q) ∂μ) *
        (∫⁻ x in (Ω : Set E), ENNReal.ofReal (|v x| ^ 2) ∂μ) ^ (q / (d : ℝ)) := hlint Ω u
  have hg_int := (integral_norm_rpow_eq_toReal_eLpNorm_rpow hq0 (Lp.memLp g)).1
  have hv2_int : Integrable (fun x ↦ |v x| ^ 2) (μ.restrict Ω) := by
    simpa only [sq_abs] using hv2.integrable_sq
  have hrhs_eq :
      ENNReal.ofReal C * (∫⁻ x in (Ω : Set E), ENNReal.ofReal (‖g x‖ ^ q) ∂μ) *
        (∫⁻ x in (Ω : Set E), ENNReal.ofReal (|v x| ^ 2) ∂μ) ^ (q / (d : ℝ)) =
      ENNReal.ofReal (C * (∫ x in (Ω : Set E), ‖g x‖ ^ q ∂μ) *
        (∫ x in (Ω : Set E), |v x| ^ 2 ∂μ) ^ (q / (d : ℝ))) := by
    have hg_nn : 0 ≤ ∫ x in (Ω : Set E), ‖g x‖ ^ q ∂μ := integral_nonneg fun _ ↦ by positivity
    have h2_nn : 0 ≤ ∫ x in (Ω : Set E), |v x| ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    rw [← ofReal_integral_eq_lintegral_ofReal hg_int (Eventually.of_forall fun _ ↦ by positivity),
      ← ofReal_integral_eq_lintegral_ofReal hv2_int (Eventually.of_forall fun _ ↦ sq_nonneg _),
      ENNReal.ofReal_rpow_of_nonneg h2_nn (by positivity),
      ← ENNReal.ofReal_mul hC.le, ← ENNReal.ofReal_mul (mul_nonneg hC.le hg_nn)]
  rw [hrhs_eq] at hbound
  have hp_int : IntegrableOn (fun x ↦ |v x| ^ p) (Ω : Set E) μ :=
    ⟨(continuous_abs.rpow_const fun _ ↦ Or.inr hp_pos.le).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable v), by
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ by positivity)]
      exact hbound.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hp_int, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hp_int (Eventually.of_forall fun _ ↦ by positivity)]
    at hbound
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg hC.le
    (integral_nonneg fun _ ↦ by positivity))
    (Real.rpow_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) _))).mp hbound

end SpatialPublic

/-! ### Active positive spatial non-vacuity witnesses -/

section Witnesses

private lemma exists_nonzero_w1p0_ball {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq : 1 < q)
    [Fact (1 ≤ ENNReal.ofReal q)] :
    let Ω : Opens (EuclideanSpace ℝ (Fin n)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    ∃ u : TauCeti.W1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω (ENNReal.ofReal q),
      let v := TauCeti.W1p.value (u : TauCeti.W1p volume Ω (ENNReal.ofReal q))
      let g := TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω (ENNReal.ofReal q))
      MemLp v 2 (volume.restrict Ω) ∧
        0 < ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
          |v x| ^ (q * (1 + 2 / (n : ℝ))) ∧
        0 < ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, ‖g x‖ ^ q ∧
        0 < ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, |v x| ^ 2 := by
  let Ω : Opens (EuclideanSpace ℝ (Fin n)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  have hq0 : 0 < q := by linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  obtain ⟨f, hfs, hfc, hf, -, hf0⟩ := exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞))
    (Ω.isOpen.mem_nhds (Metric.mem_ball_self zero_lt_one))
  let φ : 𝓓(Ω, ℝ) := ⟨f, hf, hfc, hfs⟩
  let u : TauCeti.W1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω (ENNReal.ofReal q) :=
    ⟨TauCeti.W1p.ofTestFunctionₗ volume Ω (ENNReal.ofReal q) φ,
      TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
  have hval_ae : (TauCeti.W1p.value (u : TauCeti.W1p volume Ω (ENNReal.ofReal q)) :
      EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (Metric.ball 0 1)] f :=
    TauCeti.W1p.value_ofTestFunctionₗ_ae φ
  have hgrad_ae : (TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω (ENNReal.ofReal q)) :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[volume.restrict (Metric.ball 0 1)]
      ∇ f := by
    rw [TauCeti.W1p.gradient_ofTestFunctionₗ]
    exact TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Ω) (ENNReal.ofReal q) φ
  have hpos_rpow {s : ℝ} (hs : 0 < s) :
      0 < ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
        |TauCeti.W1p.value (u : TauCeti.W1p volume Ω (ENNReal.ofReal q)) x| ^ s := by
    have heq : (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
          |TauCeti.W1p.value (u : TauCeti.W1p volume Ω (ENNReal.ofReal q)) x| ^ s) =
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, |f x| ^ s :=
      integral_congr_ae (hval_ae.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx])
    rw [heq]
    have hint := (integrable_abs_rpow_of_hasCompactSupport (μ := volume) hf.continuous hfc hs
      ).integrableOn (s := Metric.ball 0 1)
    refine lt_of_le_of_ne (integral_nonneg fun _ ↦ by positivity) fun h0 ↦ ?_
    have hzero : |f 0| ^ s = 0 := Measure.eqOn_open_of_ae_eq
      ((integral_eq_zero_iff_of_nonneg (fun _ ↦ by positivity) hint).mp h0.symm)
      Metric.isOpen_ball (hf.continuous.abs.rpow_const fun _ ↦ Or.inr hs.le).continuousOn
      continuousOn_const (Metric.mem_ball_self zero_lt_one)
    linarith [abs_eq_zero.mp ((Real.rpow_eq_zero (abs_nonneg _) hs.ne').mp hzero)]
  have hpos_grad :
      0 < ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
        ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω (ENNReal.ofReal q)) x‖ ^ q := by
    have heq : (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
          ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω (ENNReal.ofReal q)) x‖ ^ q) =
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, ‖∇ f x‖ ^ q :=
      integral_congr_ae (hgrad_ae.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx])
    rw [heq]
    have hcont_g : Continuous (∇ f) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
        ((hf.of_le (by simp)).continuous_fderiv one_ne_zero)
    have hsupp_g : HasCompactSupport (∇ f) :=
      hfc.of_isClosed_subset (isClosed_tsupport (∇ f)) (closure_minimal (fun x hx ↦ by
        by_contra hnot
        have hfd0 : fderiv ℝ f x = 0 := by
          rw [(notMem_tsupport_iff_eventuallyEq.mp hnot).fderiv_eq]; exact fderiv_const_apply 0
        exact hx (by
          change (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ f x) = 0
          rw [hfd0, map_zero])) (isClosed_tsupport f))
    have hint : IntegrableOn (fun x ↦ ‖∇ f x‖ ^ q) (Metric.ball 0 1) volume :=
      ((hcont_g.norm.rpow_const fun _ ↦ Or.inr hq0.le).integrable_of_hasCompactSupport
        (HasCompactSupport.comp_left (g := fun y : ℝ ↦ y ^ q) hsupp_g.norm
          (by simp [Real.zero_rpow hq0.ne']))).integrableOn
    refine lt_of_le_of_ne (integral_nonneg fun _ ↦ by positivity) fun h0 ↦ ?_
    have hzero_on : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, ‖∇ f x‖ ^ q = 0 :=
      Measure.eqOn_open_of_ae_eq
        ((integral_eq_zero_iff_of_nonneg (fun _ ↦ by positivity) hint).mp h0.symm)
        Metric.isOpen_ball (hcont_g.norm.rpow_const fun _ ↦ Or.inr hq0.le).continuousOn
        continuousOn_const
    have hfd_zero : ∀ x, fderiv ℝ f x = 0 := fun x ↦ by
      by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1
      · have hg0 : ∇ f x = 0 :=
          norm_eq_zero.mp ((Real.rpow_eq_zero (norm_nonneg _) hq0.ne').mp (hzero_on x hx))
        simpa only [_root_.gradient, LinearIsometryEquiv.apply_symm_apply, map_zero] using
          congrArg (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))) hg0
      · rw [(notMem_tsupport_iff_eventuallyEq.mp fun hm ↦ hx (hfs hm)).fderiv_eq]; simp
    have hconst : ∀ x, f x = f 0 := fun x ↦
      is_const_of_fderiv_eq_zero ((hf.of_le (by simp)).differentiable one_ne_zero) hfd_zero x 0
    have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
      (Module.finrank_pos_iff (R := ℝ)).mp (by rw [finrank_euclideanSpace_fin]; omega)
    obtain ⟨v0, hv0⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin n))
    have hpt_out : (2 / ‖v0‖) • v0 ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      simp [Metric.mem_ball, dist_zero_right, norm_smul,
        div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv0)]
    linarith [hconst ((2 / ‖v0‖) • v0),
      image_eq_zero_of_notMem_tsupport fun hm ↦ hpt_out (hfs hm), hf0]
  exact ⟨u, ((hf.continuous.memLp_of_hasCompactSupport hfc).restrict (s := Metric.ball 0 1)).ae_eq
    hval_ae.symm, hpos_rpow (by positivity), hpos_grad,
    by simpa only [Real.rpow_two] using hpos_rpow two_pos⟩

/-- Active positive non-vacuity witness on the unit ball of `EuclideanSpace ℝ (Fin 2)` for every
exponent `q > 1`: there exists a smooth compactly supported bump function in `W^{1,q}_0(B_1(0))`
with strictly positive `L^{2q}`, gradient `L^q`, and `L^2` integrals satisfying
`exists_w1p0_gagliardoNirenberg`. -/
theorem exists_w1p0_gagliardoNirenberg_ball_euclideanSpace_two {q : ℝ} (hq : 1 < q) :
    let : Fact (1 ≤ ENNReal.ofReal q) := ⟨by simpa using ENNReal.ofReal_le_ofReal hq.le⟩
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    ∃ C : ℝ, 0 < C ∧
      ∃ u : TauCeti.W1p0 (volume : Measure (EuclideanSpace ℝ (Fin 2))) Ω (ENNReal.ofReal q),
        let v := TauCeti.W1p.value (u : TauCeti.W1p volume Ω (ENNReal.ofReal q))
        let g := TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω (ENNReal.ofReal q))
        0 < ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, |v x| ^ (q * (1 + 2 / (2 : ℝ))) ∧
        0 < ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, ‖g x‖ ^ q ∧
        0 < ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, |v x| ^ 2 ∧
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, |v x| ^ (q * (1 + 2 / (2 : ℝ))) ≤
          C * (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, ‖g x‖ ^ q) *
            (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, |v x| ^ 2) ^ (q / (2 : ℝ)) := by
  let : Fact (1 ≤ ENNReal.ofReal q) := ⟨by simpa using ENNReal.ofReal_le_ofReal hq.le⟩
  obtain ⟨C, hC, hgn⟩ :=
    exists_w1p0_gagliardoNirenberg (E := EuclideanSpace ℝ (Fin 2)) (μ := volume) hq
  obtain ⟨u, hmem2, hp_pos, hg_pos, h2_pos⟩ := exists_nonzero_w1p0_ball (n := 2) (by omega) hq
  have hbound := (hgn ⟨Metric.ball 0 1, Metric.isOpen_ball⟩ u hmem2).2
  rw [finrank_euclideanSpace_fin] at hbound
  exact ⟨C, hC, u, by simpa only [Nat.cast_ofNat] using hp_pos, hg_pos, h2_pos,
    by simpa only [Nat.cast_ofNat, Opens.coe_mk] using hbound⟩

/-- Active positive 1D non-vacuity witness on the unit ball of `EuclideanSpace ℝ (Fin 1)` for every
exponent `q > 1`: there exists a smooth compactly supported bump function in `W^{1,q}_0(B_1(0))`
with strictly positive `L^{3q}`, gradient `L^q`, and `L^2` integrals satisfying
`exists_w1p0_gagliardoNirenberg`. -/
theorem exists_w1p0_gagliardoNirenberg_ball_euclideanSpace_one {q : ℝ} (hq : 1 < q) :
    let : Fact (1 ≤ ENNReal.ofReal q) := ⟨by simpa using ENNReal.ofReal_le_ofReal hq.le⟩
    let Ω : Opens (EuclideanSpace ℝ (Fin 1)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    ∃ C : ℝ, 0 < C ∧
      ∃ u : TauCeti.W1p0 (volume : Measure (EuclideanSpace ℝ (Fin 1))) Ω (ENNReal.ofReal q),
        let v := TauCeti.W1p.value (u : TauCeti.W1p volume Ω (ENNReal.ofReal q))
        let g := TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω (ENNReal.ofReal q))
        0 < ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1, |v x| ^ (q * (1 + 2 / (1 : ℝ))) ∧
        0 < ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1, ‖g x‖ ^ q ∧
        0 < ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1, |v x| ^ 2 ∧
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1, |v x| ^ (q * (1 + 2 / (1 : ℝ))) ≤
          C * (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1, ‖g x‖ ^ q) *
            (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1, |v x| ^ 2) ^ (q / (1 : ℝ)) := by
  let : Fact (1 ≤ ENNReal.ofReal q) := ⟨by simpa using ENNReal.ofReal_le_ofReal hq.le⟩
  obtain ⟨C, hC, hgn⟩ :=
    exists_w1p0_gagliardoNirenberg (E := EuclideanSpace ℝ (Fin 1)) (μ := volume) hq
  obtain ⟨u, hmem2, hp_pos, hg_pos, h2_pos⟩ := exists_nonzero_w1p0_ball (n := 1) le_rfl hq
  have hbound := (hgn ⟨Metric.ball 0 1, Metric.isOpen_ball⟩ u hmem2).2
  rw [finrank_euclideanSpace_fin] at hbound
  exact ⟨C, hC, u, by simpa only [Nat.cast_one] using hp_pos, hg_pos, h2_pos,
    by simpa only [Nat.cast_one, Opens.coe_mk] using hbound⟩

end Witnesses

end MeasureTheory
end
