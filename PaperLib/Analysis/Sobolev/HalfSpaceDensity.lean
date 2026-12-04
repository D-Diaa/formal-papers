/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Sobolev.W1p.Restriction
public import TauCeti.Analysis.Sobolev.W1p.Zero
public import TauCeti.Analysis.Sobolev.Wkp.Basic
public import TauCeti.Analysis.Sobolev.Wkp.Restriction
public import TauCeti.Analysis.Sobolev.Wkp.Zero

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Sobolev.W1p.Multiplication
import TauCeti.Analysis.Sobolev.Wkp.Local.Approximation
import TauCeti.Analysis.Sobolev.Wkp.ShiftedMollification
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Half-Space $W^{1,q}$ Density, Divergence Duality, and Zero-Trace Characterization

This module develops first-order Sobolev approximation, integration by parts, divergence duality,
and zero-trace characterization on the $n$-dimensional coordinate upper half-space
`coordHalfSpace i₀ = {x : EuclideanSpace ℝ (Fin n) | 0 < x i₀}` for any `n : ℕ` and
`i₀ : Fin n`, under standard Lean axioms.

## Main declarations

* `PaperLib.Sobolev.coordHalfSpace`, `PaperLib.Sobolev.coordHalfSpaceOpen`: the open upper
  half-space `{x : EuclideanSpace ℝ (Fin n) | 0 < x i₀}` and its basic topological properties.
* `PaperLib.Sobolev.denseRange_restrictL_wkp_coordHalfSpace`,
  `PaperLib.Sobolev.denseRange_restrictL_w1p_coordHalfSpace`: density of restrictions of
  whole-space smooth compactly supported test functions `𝓓(⊤, ℝ)` in `W^{1,p}(H_{i₀})` for
  `1 ≤ p < ∞`.
* `PaperLib.Sobolev.exists_testFunction_tendsto_w1q_coordHalfSpace`: sequential `W^{1,q}(H_{i₀})`
  approximation of weak-gradient pairs `(u, g)` by `𝓓(⊤, ℝ)` for `1 < q < ∞`.
* `PaperLib.Sobolev.coordHalfSpace_ibp`: integration by parts on `H_{i₀}` against `𝓓(⊤, ℝ)` for
  tangential directions `k ≠ i₀` or test functions vanishing on `{x_{i₀} = 0}`.
* `PaperLib.Sobolev.coordHalfSpace_div_duality`: `W^{1,q'}(H_{i₀})` divergence duality pairing
  for `L^q` vector fields with zero normal trace.
* `PaperLib.Sobolev.exists_testFunction_truncBall_tendsto_of_normal_ibp`,
  `PaperLib.Sobolev.ibp_of_exists_testFunction_truncBall_tendsto`: equivalence between zero
  Dirichlet trace on truncated half-balls `H_{i₀} ∩ B(0, R)` and whole-space zero-extension
  integration by parts across `{x_{i₀} = 0}`.
-/

public section

noncomputable section

namespace PaperLib.Sobolev

open _root_.MeasureTheory Filter InnerProductSpace Metric Set TauCeti TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

section HalfSpaceGeometry

/-- The open coordinate upper half-space `{x : EuclideanSpace ℝ (Fin n) | 0 < x i₀}`. -/
@[expose] def coordHalfSpace {n : ℕ} (i₀ : Fin n) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | 0 < x i₀}

/-- Membership characterization for `PaperLib.Sobolev.coordHalfSpace`. -/
@[simp]
theorem mem_coordHalfSpace {n : ℕ} (i₀ : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ coordHalfSpace i₀ ↔ 0 < x i₀ :=
  Iff.rfl

/-- `coordHalfSpace i₀` is open in `EuclideanSpace ℝ (Fin n)`. -/
theorem isOpen_coordHalfSpace {n : ℕ} (i₀ : Fin n) : IsOpen (coordHalfSpace i₀) :=
  isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i₀)

/-- `coordHalfSpace i₀` is Borel measurable in `EuclideanSpace ℝ (Fin n)`. -/
theorem measurableSet_coordHalfSpace {n : ℕ} (i₀ : Fin n) : MeasurableSet (coordHalfSpace i₀) :=
  (isOpen_coordHalfSpace i₀).measurableSet

/-- The open coordinate upper half-space packaged as `Opens (EuclideanSpace ℝ (Fin n))`. -/
@[expose] def coordHalfSpaceOpen {n : ℕ} (i₀ : Fin n) : Opens (EuclideanSpace ℝ (Fin n)) :=
  ⟨coordHalfSpace i₀, isOpen_coordHalfSpace i₀⟩

/-- Underlying set coercion of `PaperLib.Sobolev.coordHalfSpaceOpen`. -/
@[simp]
theorem coe_coordHalfSpaceOpen {n : ℕ} (i₀ : Fin n) :
    (coordHalfSpaceOpen i₀ : Set (EuclideanSpace ℝ (Fin n))) = coordHalfSpace i₀ :=
  rfl

/-- Membership characterization for `PaperLib.Sobolev.coordHalfSpaceOpen`. -/
@[simp]
theorem mem_coordHalfSpaceOpen {n : ℕ} (i₀ : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ coordHalfSpaceOpen i₀ ↔ 0 < x i₀ :=
  Iff.rfl

/-- The closure of `coordHalfSpace i₀` is `{x : EuclideanSpace ℝ (Fin n) | 0 ≤ x i₀}`. -/
theorem closure_coordHalfSpace {n : ℕ} (i₀ : Fin n) :
    closure (coordHalfSpace i₀) = {x : EuclideanSpace ℝ (Fin n) | 0 ≤ x i₀} := by
  refine subset_antisymm ?_ ?_
  · refine closure_minimal (fun x hx ↦ (le_of_lt hx : 0 ≤ x i₀)) ?_
    exact isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i₀)
  · intro x hx
    refine mem_closure_iff_seq_limit.mpr ⟨fun m : ℕ ↦ x + (1 / ((m : ℝ) + 1)) •
        EuclideanSpace.single i₀ 1, fun m ↦ ?_, ?_⟩
    · simp only [mem_coordHalfSpace, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        EuclideanSpace.single, PiLp.single_apply, ite_true, mul_one]
      have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      linarith [show (0 : ℝ) ≤ x i₀ from hx]
    · have h0 : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using (tendsto_const_nhds (x := x)).add
        (h0.smul_const (EuclideanSpace.single i₀ (1 : ℝ)))

end HalfSpaceGeometry

section PrivateHelpers

private lemma holderTriple_ofReal {q : ℝ} (hq : 1 < q) :
    ENNReal.HolderTriple (ENNReal.ofReal q) (ENNReal.ofReal (q / (q - 1))) 1 := by
  constructor
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := by linarith
  have hqp0 : 0 < q / (q - 1) := by positivity
  rw [← ENNReal.ofReal_inv_of_pos hq0, ← ENNReal.ofReal_inv_of_pos hqp0,
    ← ENNReal.ofReal_add (by positivity) (by positivity), inv_one]
  have heq : q⁻¹ + (q / (q - 1))⁻¹ = 1 := by
    field_simp [hq0.ne', hq1.ne']
    ring
  rw [heq, ENNReal.ofReal_one]

private lemma integrable_mul_of_memLp {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : Measure α} {q : ℝ} (hq : 1 < q)
    {f g : α → E} (hf : MemLp f (ENNReal.ofReal q) μ)
    (hg : MemLp g (ENNReal.ofReal (q / (q - 1))) μ) :
    Integrable (fun x ↦ ⟪f x, g x⟫_ℝ) μ ∧
      ‖∫ x, ⟪f x, g x⟫_ℝ ∂μ‖ ≤
        (eLpNorm f (ENNReal.ofReal q) μ).toReal *
          (eLpNorm g (ENNReal.ofReal (q / (q - 1))) μ).toReal := by
  have : ENNReal.HolderTriple (ENNReal.ofReal q) (ENNReal.ofReal (q / (q - 1))) 1 :=
    holderTriple_ofReal hq
  have hle_eLp : eLpNorm (fun x ↦ ‖f x‖ * ‖g x‖) 1 μ ≤
      eLpNorm f (ENNReal.ofReal q) μ * eLpNorm g (ENNReal.ofReal (q / (q - 1))) μ :=
    calc eLpNorm (fun x ↦ ‖f x‖ * ‖g x‖) 1 μ
        ≤ eLpNorm (fun x ↦ ‖f x‖) (ENNReal.ofReal q) μ *
            eLpNorm (fun x ↦ ‖g x‖) (ENNReal.ofReal (q / (q - 1))) μ :=
          eLpNorm_smul_le_mul_eLpNorm hf.norm.aestronglyMeasurable hg.norm.aestronglyMeasurable
      _ = eLpNorm f (ENNReal.ofReal q) μ * eLpNorm g (ENNReal.ofReal (q / (q - 1))) μ := by
          rw [eLpNorm_norm f hf.aestronglyMeasurable, eLpNorm_norm g hg.aestronglyMeasurable]
  have hprod : MemLp (fun x ↦ ‖f x‖ * ‖g x‖) 1 μ :=
    hle_eLp.trans_lt (ENNReal.mul_lt_top hf.eLpNorm_lt_top hg.eLpNorm_lt_top)
  have hnorm_int : Integrable (fun x ↦ ‖f x‖ * ‖g x‖) μ := memLp_one_iff_integrable.mp hprod
  have hint : Integrable (fun x ↦ ⟪f x, g x⟫_ℝ) μ :=
    hnorm_int.mono' (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ abs_real_inner_le_norm (f x) (g x))
  refine ⟨hint, ?_⟩
  have hle : ‖∫ x, ⟪f x, g x⟫_ℝ ∂μ‖ ≤ ∫ x, ‖f x‖ * ‖g x‖ ∂μ :=
    (norm_integral_le_integral_norm _).trans
      (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _) hnorm_int
        (Eventually.of_forall fun x ↦ abs_real_inner_le_norm (f x) (g x)))
  have heq : (∫ x, ‖f x‖ * ‖g x‖ ∂μ) = (eLpNorm (fun x ↦ ‖f x‖ * ‖g x‖) 1 μ).toReal := by
    have hnn : ∀ x, 0 ≤ ‖f x‖ * ‖g x‖ := fun x ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
    rw [eLpNorm_one_eq_lintegral_eNorm hnorm_int.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn)
        hnorm_int.aestronglyMeasurable]
    congr 1
    exact lintegral_congr fun x ↦ (Real.eNorm_of_nonneg (hnn x)).symm
  refine hle.trans (heq ▸ ?_)
  rw [← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top hg.eLpNorm_ne_top) hle_eLp

private lemma integrable_mul_real_of_memLp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {q : ℝ} (hq : 1 < q) {f g : α → ℝ}
    (hf : MemLp f (ENNReal.ofReal q) μ) (hg : MemLp g (ENNReal.ofReal (q / (q - 1))) μ) :
    Integrable (fun x ↦ f x * g x) μ ∧
      ‖∫ x, f x * g x ∂μ‖ ≤
        (eLpNorm f (ENNReal.ofReal q) μ).toReal *
          (eLpNorm g (ENNReal.ofReal (q / (q - 1))) μ).toReal := by
  simpa [RCLike.inner_apply', mul_comm] using integrable_mul_of_memLp hq hf hg

private lemma tendsto_integral_mul_of_eLpNorm_tendsto {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {q : ℝ} (hq : 1 < q) {f : ℕ → α → ℝ} {f₀ g : α → ℝ}
    (hf : ∀ m, MemLp (f m) (ENNReal.ofReal q) μ) (hf₀ : MemLp f₀ (ENNReal.ofReal q) μ)
    (hg : MemLp g (ENNReal.ofReal (q / (q - 1))) μ)
    (ht : Tendsto (fun m ↦ eLpNorm (fun x ↦ f m x - f₀ x) (ENNReal.ofReal q) μ) atTop (𝓝 0)) :
    Tendsto (fun m ↦ ∫ x, f m x * g x ∂μ) atTop (𝓝 (∫ x, f₀ x * g x ∂μ)) := by
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have h0 : Tendsto (fun m ↦ (eLpNorm (fun x ↦ f m x - f₀ x) (ENNReal.ofReal q) μ).toReal *
      (eLpNorm g (ENNReal.ofReal (q / (q - 1))) μ).toReal) atTop (𝓝 0) := by
    have h1 := ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp ht).mul_const
      (eLpNorm g (ENNReal.ofReal (q / (q - 1))) μ).toReal
    simpa using h1
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) h0
  rw [← integral_sub (integrable_mul_real_of_memLp hq (hf m) hg).1
    (integrable_mul_real_of_memLp hq hf₀ hg).1]
  have hsub : (fun x ↦ f m x * g x - f₀ x * g x) = fun x ↦ (f m - f₀) x * g x := by
    ext x; simp [Pi.sub_apply, sub_mul]
  rw [hsub]
  exact (integrable_mul_real_of_memLp hq ((hf m).sub hf₀) hg).2

private lemma contDiff_gradient_of_contDiff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) : ContDiff ℝ (⊤ : ℕ∞) (gradient f) :=
  ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff).comp
    (ContDiff.fderiv_right (m := (⊤ : ℕ∞)) hf (by simp))

private lemma radCut_contDiff {n : ℕ} (R : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin n) ↦
      Real.smoothTransition (2 - ‖x‖ ^ 2 / R ^ 2)) :=
  (Real.smoothTransition.contDiff (n := ⊤)).comp
    ((contDiff_const.sub ((contDiff_norm_sq ℝ).div_const _)).of_le le_top)

private lemma radCut_gradient_eq {n : ℕ} (R : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    gradient (fun y : EuclideanSpace ℝ (Fin n) ↦
        Real.smoothTransition (2 - ‖y‖ ^ 2 / R ^ 2)) x =
      (-(2 / R ^ 2) * deriv Real.smoothTransition (2 - ‖x‖ ^ 2 / R ^ 2)) • x := by
  let χ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
    Real.smoothTransition (2 - (R ^ 2)⁻¹ * ‖y‖ ^ 2)
  have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2)
      ((2 : ℕ) • innerSL ℝ x) x := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have harg : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ 2 - (R ^ 2)⁻¹ * ‖y‖ ^ 2)
      ((0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) - (R ^ 2)⁻¹ • ((2 : ℕ) • innerSL ℝ x)) x :=
    (hasFDerivAt_const (2 : ℝ) x).sub (hsq.const_mul (R ^ 2)⁻¹)
  have hχ : (fun y : EuclideanSpace ℝ (Fin n) ↦
      Real.smoothTransition (2 - ‖y‖ ^ 2 / R ^ 2)) = χ := by ext y; simp [χ, div_eq_inv_mul]
  rw [hχ, gradient]
  have hfd : HasFDerivAt χ
      (deriv Real.smoothTransition (2 - (R ^ 2)⁻¹ * ‖x‖ ^ 2) •
        ((0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) - (R ^ 2)⁻¹ • ((2 : ℕ) • innerSL ℝ x))) x :=
    harg.smoothTransition
  rw [hfd.fderiv]
  apply ext_inner_left ℝ; intro v
  rw [real_inner_comm]
  simp only [InnerProductSpace.toDual_symm_apply, smul_apply, sub_apply, zero_apply,
    nsmul_eq_mul, innerSL_apply_apply, Nat.cast_ofNat, smul_eq_mul, div_eq_inv_mul,
    real_inner_smul_right]; rw [real_inner_comm x v]; ring

private lemma radCut_gradient_bound {n : ℕ} :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {R : ℝ}, 0 < R →
      ∀ x : EuclideanSpace ℝ (Fin n),
        ‖gradient (fun y : EuclideanSpace ℝ (Fin n) ↦
          Real.smoothTransition (2 - ‖y‖ ^ 2 / R ^ 2)) x‖ ≤ K / R := by
  obtain ⟨Ktr, hKtr⟩ := Real.smoothTransition.exists_forall_norm_deriv_le
  have hKtr0 : 0 ≤ Ktr := (norm_nonneg _).trans (hKtr 0)
  refine ⟨4 * Ktr, by positivity, fun {R} hR x ↦ ?_⟩
  rw [radCut_gradient_eq R x, norm_smul, Real.norm_eq_abs, abs_mul]
  by_cases hx : 2 * R < ‖x‖
  · have hle : 2 - ‖x‖ ^ 2 / R ^ 2 < 0 := by
      rw [sub_lt_zero, lt_div_iff₀ (by positivity)]; nlinarith
    rw [Real.smoothTransition.deriv_of_neg hle, abs_zero, mul_zero, zero_mul]; positivity
  · push Not at hx
    have hd : |deriv Real.smoothTransition (2 - ‖x‖ ^ 2 / R ^ 2)| ≤ Ktr := by
      simpa [Real.norm_eq_abs] using hKtr _
    have hcoef : |-(2 / R ^ 2)| = 2 / R ^ 2 := by rw [abs_neg, abs_of_pos (by positivity)]
    rw [hcoef]
    calc (2 / R ^ 2) * |deriv Real.smoothTransition _| * ‖x‖
        ≤ (2 / R ^ 2) * Ktr * (2 * R) := by gcongr
      _ = 4 * Ktr / R := by field_simp [hR.ne']; ring

private lemma memLp_smul_real_bounded {E F : Type*} [MeasurableSpace E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {μ : Measure E} {p : ℝ≥0∞} {a : E → ℝ} {f : E → F} {M : ℝ}
    (ha : AEStronglyMeasurable a μ) (hM : ∀ x, |a x| ≤ M) (hf : MemLp f p μ) :
    MemLp (fun x ↦ a x • f x) p μ := by
  have hm : AEStronglyMeasurable (fun x ↦ a x • f x) μ := ha.smul hf.aestronglyMeasurable
  have hbd : ∀ᵐ x ∂μ, ‖a x • f x‖ ≤ M * ‖f x‖ := Eventually.of_forall fun x ↦ by
    rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _)
  exact (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hm hbd p).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top)

private lemma memLp_scalar_smul_vec_bounded {E F : Type*} [MeasurableSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure E} {p : ℝ≥0∞}
    {u : E → ℝ} {v : E → F} {M : ℝ} (hu : MemLp u p μ) (hv : AEStronglyMeasurable v μ)
    (hM : ∀ x, ‖v x‖ ≤ M) :
    MemLp (fun x ↦ u x • v x) p μ := by
  have hm : AEStronglyMeasurable (fun x ↦ u x • v x) μ := hu.aestronglyMeasurable.smul hv
  have hbd : ∀ᵐ x ∂μ, ‖u x • v x‖ ≤ M * ‖u x‖ := Eventually.of_forall fun x ↦ by
    rw [norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (hM x) (abs_nonneg _)
  exact (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hm hbd p).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu.eLpNorm_lt_top)

private lemma eLpNorm_shifted_smoothField_tendsto_zero {n : ℕ} {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    (hpne : p ≠ ⊤) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : EuclideanSpace ℝ (Fin n) → F} (hf_m : MemLp f p volume)
    (w_val : Lp F p (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set _)))
    (hv_ae : (w_val : EuclideanSpace ℝ (Fin n) → F) =ᵐ[volume.restrict
      ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set _)] f)
    {bump : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin n))}
    (hb_rOut : Tendsto (fun m ↦ (bump m).rOut) atTop (𝓝 0))
    {hsh : ℕ → EuclideanSpace ℝ (Fin n)} (hh_lim : Tendsto hsh atTop (𝓝 0)) :
    Tendsto (fun m ↦ eLpNorm
      (fun x ↦ f x - Wkp.smoothField (bump m) w_val (x + hsh m)) p volume) atTop (𝓝 0) := by
  let E := EuclideanSpace ℝ (Fin n)
  let φ_raw : ℕ → E → F := fun m x ↦ Wkp.smoothField (bump m) w_val (x + hsh m)
  have : Fact (1 ≤ p) := ⟨hp1⟩
  have ht_mol : Tendsto (fun i ↦ eLpNorm (Wkp.smoothField (bump i) w_val - (w_val : E → F))
      p volume) atTop (𝓝 0) := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      Wkp.tendsto_eLpNorm_smoothField_sub (p := p) hpne hb_rOut w_val
  have ht_tr := (hf_m.tendsto_eLpNorm_comp_add_sub hp1 hpne).comp hh_lim
  have h1 : Tendsto (fun m ↦ eLpNorm (fun x ↦ f x - f (x + hsh m)) p volume) atTop (𝓝 0) := by
    refine ht_tr.congr fun m ↦ ?_
    dsimp only [Function.comp_def]
    rw [show (fun x ↦ f x - f (x + hsh m)) = -(fun x ↦ f (x + hsh m) - f x) by ext x; simp,
      eLpNorm_neg]
  have h2 : Tendsto (fun m ↦ eLpNorm (fun x ↦ f (x + hsh m) - φ_raw m x) p volume)
      atTop (𝓝 0) := by
    refine ht_mol.congr fun m ↦ ?_
    have hmp := measurePreserving_add_right (volume : Measure E) (hsh m)
    have hm1 : AEStronglyMeasurable
        (fun y ↦ Wkp.smoothField (bump m) w_val y - w_val y) volume :=
      ((Wkp.contDiff_smoothField _ _).continuous.aestronglyMeasurable).sub
        (by simpa only [Opens.coe_top, Measure.restrict_univ] using
          (Lp.memLp w_val).aestronglyMeasurable)
    have heq1 : eLpNorm (fun x ↦ φ_raw m x - w_val (x + hsh m)) p volume =
        eLpNorm (Wkp.smoothField (bump m) w_val - (w_val : E → F)) p volume :=
      eLpNorm_comp_measurePreserving (f := fun x ↦ x + hsh m) hm1 hmp
    have hv_vol : (w_val : E → F) =ᵐ[volume] f := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using hv_ae
    have hv_shift : (fun x ↦ w_val (x + hsh m)) =ᵐ[volume] fun x ↦ f (x + hsh m) :=
      (measurePreserving_add_right volume (hsh m)).quasiMeasurePreserving.ae hv_vol
    rw [← heq1, show (fun x ↦ f (x + hsh m) - φ_raw m x) =
        -(fun x ↦ φ_raw m x - f (x + hsh m)) by ext x; simp, eLpNorm_neg]
    exact eLpNorm_congr_ae (hv_shift.mono fun x hx ↦ by simp [φ_raw, hx])
  have hsum : Tendsto (fun m ↦ eLpNorm (fun x ↦ f x - f (x + hsh m)) p volume +
      eLpNorm (fun x ↦ f (x + hsh m) - φ_raw m x) p volume) atTop (𝓝 0) := by
    simpa using h1.add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ ↦ zero_le) fun m ↦ ?_
  have hadd : (fun x ↦ f x - φ_raw m x) =
      (fun x ↦ f x - f (x + hsh m)) + (fun x ↦ f (x + hsh m) - φ_raw m x) := by ext x; simp
  rw [hadd]
  exact eLpNorm_add_le hp1

end PrivateHelpers

section HalfSpaceDensity

/-- For `1 ≤ p < ∞`, restrictions of whole-space smooth compactly supported test functions
`𝓓(⊤, ℝ)` have dense range in `Wkp volume (coordHalfSpaceOpen i₀) p 1`. -/
theorem denseRange_restrictL_wkp_coordHalfSpace {n : ℕ} (i₀ : Fin n)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    DenseRange (fun ψ : 𝓓(⊤, ℝ) ↦
      Wkp.restrictL (le_top : coordHalfSpaceOpen i₀ ≤ ⊤) 1
        (Wkp.ofTestFunctionₗ (mu := volume) (p := p) 1 ψ)) := by
  let E := EuclideanSpace ℝ (Fin n)
  let Ω := coordHalfSpaceOpen i₀
  let μ : Measure E := volume.restrict (Ω : Set E)
  have hp1 : 1 ≤ p := Fact.out
  obtain ⟨K, hK0, hKbd⟩ := radCut_gradient_bound (n := n)
  rw [denseRange_iff_closure_range, Set.eq_univ_iff_forall]
  intro u
  let u₁ : ↥(W1p volume Ω p) := u
  let χ : ℝ → E → ℝ := fun R x ↦ Real.smoothTransition (2 - ‖x‖ ^ 2 / R ^ 2)
  have hM : ∀ m : ℕ, 0 ≤ max 1 (K / ((m : ℝ) + 1)) := fun _ ↦ le_max_of_le_left zero_le_one
  have hχ_bd : ∀ m : ℕ, ∀ x ∈ Ω, |χ ((m : ℝ) + 1) x| ≤ max 1 (K / ((m : ℝ) + 1)) :=
    fun m x _ ↦ by
      rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact (Real.smoothTransition.le_one _).trans (le_max_left _ _)
  have hχ_gbd : ∀ m : ℕ, ∀ x ∈ Ω,
      ‖gradient (χ ((m : ℝ) + 1)) x‖ ≤ max 1 (K / ((m : ℝ) + 1)) :=
    fun m x _ ↦ (hKbd (by positivity) x).trans (le_max_right _ _)
  let ucut₁ : ℕ → ↥(W1p volume Ω p) := fun m ↦
    W1p.contDiffSMul (χ ((m : ℝ) + 1)) (radCut_contDiff _) (hM m) (hχ_bd m) (hχ_gbd m) u₁
  let ucut : ℕ → Wkp volume Ω p 1 := fun m ↦ ucut₁ m
  have hucut_mem : ∀ m : ℕ, ucut m ∈
      closure (Set.range fun ψ : 𝓓(⊤, ℝ) ↦
        Wkp.restrictL (le_top : Ω ≤ ⊤) 1 (Wkp.ofTestFunctionₗ (mu := volume) (p := p) 1 ψ)) := by
    intro m
    let R : ℝ := (m : ℝ) + 1
    let C : Set E := closedBall (0 : E) (2 * R)
    have hC : IsCompact C := isCompact_closedBall 0 (2 * R)
    have hvan : ∀ᵐ x ∂μ, x ∉ C → Wkp.value 1 (ucut m) x = 0 := by
      have hv := W1p.value_contDiffSMul_ae (radCut_contDiff R) (hM m) (hχ_bd m) (hχ_gbd m) u₁
      rw [Wkp.value_one]; filter_upwards [hv] with x hx hxC; rw [hx]
      have hgt : 2 * R < ‖x‖ := by simpa [C, mem_closedBall, dist_zero_right] using hxC
      have hR0 : 0 < R := by positivity
      have hle : 2 - ‖x‖ ^ 2 / R ^ 2 ≤ 0 := by
        rw [sub_nonpos, le_div_iff₀ (by positivity)]; nlinarith [hgt, hR0]
      simp only [Real.smoothTransition.zero_of_nonpos hle, zero_smul]
    let φ : ℕ → ContDiffBump (0 : E) := fun j ↦
      ⟨1 / ((j : ℝ) + 1) / 2, 1 / ((j : ℝ) + 1), by positivity, half_lt_self (by positivity)⟩
    let hsh : ℕ → E := fun j ↦ (2 / ((j : ℝ) + 1)) • EuclideanSpace.single i₀ 1
    have hφ : Tendsto (fun j ↦ (φ j).rOut) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hhsh : Tendsto hsh atTop (𝓝 0) := by
      have h2 : Tendsto (fun j : ℕ ↦ (2 : ℝ) / ((j : ℝ) + 1)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 : ℝ)
      simpa [hsh] using h2.smul_const (EuclideanSpace.single i₀ (1 : ℝ))
    have hball : ∀ j : ℕ, ∀ x ∈ Ω,
        closedBall (x + hsh j) (φ j).rOut ⊆ Ω ∨
          Disjoint (closedBall (x + hsh j) (φ j).rOut) C := fun j x hx ↦ Or.inl fun y hy ↦ by
      have hdist : |y i₀ - (x + hsh j) i₀| ≤ (φ j).rOut := by
        have h1 : ‖(y - (x + hsh j)) i₀‖ ≤ ‖y - (x + hsh j)‖ := PiLp.norm_apply_le _ i₀
        simpa [dist_eq_norm, Real.norm_eq_abs] using h1.trans (mem_closedBall.mp hy)
      have hx0 : 0 < x i₀ := hx
      have hsh0 : (hsh j) i₀ = 2 / ((j : ℝ) + 1) := by
        dsimp only [hsh]; rw [PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply]; simp
      have hlo := (abs_le.mp hdist).1
      have hr : (φ j).rOut = 1 / ((j : ℝ) + 1) := rfl
      rw [PiLp.add_apply, hsh0, hr] at hlo
      have hpos : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
      have h2 : 2 / ((j : ℝ) + 1) = 2 * (1 / ((j : ℝ) + 1)) := by ring
      change 0 < y i₀; linarith [hx0, hpos, hlo, h2]
    exact Wkp.mem_closure_range_restrictL_ofTestFunctionₗ_top_of_shift
      hp hC hφ hhsh hball 1 (ucut m) hvan
  have hχ_gt1 (x : E) : ∀ᶠ m : ℕ in atTop, 1 < 2 - ‖x‖ ^ 2 / ((m : ℝ) + 1) ^ 2 := by
    filter_upwards [Filter.eventually_gt_atTop (Nat.ceil ‖x‖)] with m hm
    have hlt : ‖x‖ < (m : ℝ) + 1 :=
      lt_of_le_of_lt (Nat.le_ceil _) (lt_trans (Nat.cast_lt.mpr hm) (by linarith))
    have : ‖x‖ ^ 2 / ((m : ℝ) + 1) ^ 2 < 1 :=
      (div_lt_one (by positivity)).mpr (by nlinarith [norm_nonneg x])
    linarith
  have htend_val : Tendsto (fun m ↦ ‖W1p.value (ucut₁ m - u₁)‖) atTop (𝓝 0) := by
    have ht : Tendsto (fun m : ℕ ↦
        eLpNorm (fun x ↦ χ ((m : ℝ) + 1) x * W1p.value u₁ x - W1p.value u₁ x) p μ)
        atTop (𝓝 0) := by
      refine TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto hp
        (Eventually.of_forall fun m ↦ ((radCut_contDiff _).continuous.aestronglyMeasurable.mul
          (Lp.aestronglyMeasurable (W1p.value u₁))))
        (Lp.memLp (W1p.value u₁)) (C := 2)
        (Eventually.of_forall fun m ↦ Eventually.of_forall fun x ↦ ?_)
        (Eventually.of_forall fun x ↦ ?_)
      · have h1 : |χ ((m : ℝ) + 1) x| ≤ 1 := by
          rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]; exact Real.smoothTransition.le_one _
        have h2 : ‖χ ((m : ℝ) + 1) x * W1p.value u₁ x - W1p.value u₁ x‖ ≤
            2 * ‖W1p.value u₁ x‖ := by
          have h1' : ‖χ ((m : ℝ) + 1) x‖ ≤ 1 := by simpa [Real.norm_eq_abs] using h1
          have htri := norm_sub_le (χ ((m : ℝ) + 1) x * W1p.value u₁ x) (W1p.value u₁ x)
          rw [norm_mul] at htri
          linarith [mul_le_mul_of_nonneg_right h1' (norm_nonneg (W1p.value u₁ x))]
        rw [← ofReal_norm, ← ofReal_norm, ENNReal.coe_two]
        exact (ENNReal.ofReal_le_ofReal h2).trans_eq
          (by rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]; simp)
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [hχ_gt1 x] with m hm; simp [χ, Real.smoothTransition.one_of_one_le hm.le]
    have h0 := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp ht
    rw [ENNReal.toReal_zero] at h0
    refine h0.congr fun m ↦ ?_
    dsimp only [Function.comp_def]; rw [Lp.norm_def]
    refine congrArg ENNReal.toReal (eLpNorm_congr_ae ?_)
    have hsub := Lp.coeFn_sub (W1p.value (ucut₁ m)) (W1p.value u₁)
    have hvm := W1p.value_contDiffSMul_ae (radCut_contDiff _) (hM m) (hχ_bd m) (hχ_gbd m) u₁
    rw [W1p.value_sub]
    filter_upwards [hsub, hvm] with x hx1 hx2; rw [hx1, Pi.sub_apply, hx2, smul_eq_mul]
  have htend_grad : Tendsto (fun m ↦ ‖W1p.gradient (ucut₁ m - u₁)‖) atTop (𝓝 0) := by
    let bnd : E → ℝ := fun x ↦ 2 * ‖W1p.gradient u₁ x‖ + K * ‖W1p.value u₁ x‖
    have hbnd_m : MemLp bnd p μ :=
      ((Lp.memLp (W1p.gradient u₁)).norm.const_mul 2).add
        ((Lp.memLp (W1p.value u₁)).norm.const_mul K)
    have ht : Tendsto (fun m : ℕ ↦ eLpNorm (fun x ↦
        (χ ((m : ℝ) + 1) x • W1p.gradient u₁ x +
          W1p.value u₁ x • gradient (χ ((m : ℝ) + 1)) x) - W1p.gradient u₁ x) p μ)
        atTop (𝓝 0) := by
      refine TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto hp (Eventually.of_forall fun m ↦ ?_)
        hbnd_m (C := 1) (Eventually.of_forall fun m ↦ Eventually.of_forall fun x ↦ ?_)
        (Eventually.of_forall fun x ↦ ?_)
      · exact ((radCut_contDiff _).continuous.aestronglyMeasurable.smul
          (Lp.aestronglyMeasurable (W1p.gradient u₁))).add
          ((Lp.aestronglyMeasurable (W1p.value u₁)).smul
            (contDiff_gradient_of_contDiff (radCut_contDiff _)).continuous.aestronglyMeasurable)
      · have h1 : |χ ((m : ℝ) + 1) x| ≤ 1 := by
          rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]; exact Real.smoothTransition.le_one _
        have h2 : ‖gradient (χ ((m : ℝ) + 1)) x‖ ≤ K :=
          (hKbd (by positivity) x).trans (div_le_self hK0 (by linarith))
        have htri : ‖(χ ((m : ℝ) + 1) x • W1p.gradient u₁ x +
            W1p.value u₁ x • gradient (χ ((m : ℝ) + 1)) x) - W1p.gradient u₁ x‖ ≤ bnd x := by
          have ha := norm_sub_le (χ ((m : ℝ) + 1) x • W1p.gradient u₁ x +
              W1p.value u₁ x • gradient (χ ((m : ℝ) + 1)) x) (W1p.gradient u₁ x)
          have hb := norm_add_le (χ ((m : ℝ) + 1) x • W1p.gradient u₁ x)
            (W1p.value u₁ x • gradient (χ ((m : ℝ) + 1)) x)
          rw [norm_smul, norm_smul, Real.norm_eq_abs] at hb
          have hb1 := mul_le_of_le_one_left (norm_nonneg (W1p.gradient u₁ x)) h1
          have hb2 := mul_le_mul_of_nonneg_left h2 (norm_nonneg (W1p.value u₁ x))
          dsimp only [bnd]; linarith
        have hnn : 0 ≤ bnd x := by dsimp only [bnd]; positivity
        rw [ENNReal.coe_one, one_mul, ← ofReal_norm, ← ofReal_norm, Real.norm_of_nonneg hnn]
        exact ENNReal.ofReal_le_ofReal htri
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [hχ_gt1 x] with m hm
        have hg0 : gradient (χ ((m : ℝ) + 1)) x = 0 := by
          rw [radCut_gradient_eq ((m : ℝ) + 1) x, Real.smoothTransition.deriv_of_one_lt hm,
            mul_zero, zero_smul]
        simp [χ, Real.smoothTransition.one_of_one_le hm.le, hg0]
    have h0 := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp ht
    rw [ENNReal.toReal_zero] at h0
    refine h0.congr fun m ↦ ?_
    dsimp only [Function.comp_def]; rw [Lp.norm_def]
    refine congrArg ENNReal.toReal (eLpNorm_congr_ae ?_)
    have hsub := Lp.coeFn_sub (W1p.gradient (ucut₁ m)) (W1p.gradient u₁)
    have hgm := W1p.gradient_contDiffSMul_ae (radCut_contDiff _) (hM m) (hχ_bd m) (hχ_gbd m) u₁
    rw [W1p.gradient_sub]
    filter_upwards [hsub, hgm] with x hx1 hx2; rw [hx1, Pi.sub_apply, hx2]
  have htend_u : Tendsto ucut atTop (𝓝 u) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun m ↦ W1p.norm_le_norm_value_add_norm_gradient (ucut₁ m - u₁))
      (by simpa using htend_val.add htend_grad)
  exact isClosed_closure.mem_of_tendsto htend_u (Eventually.of_forall hucut_mem)

/-- For `1 ≤ p < ∞`, restrictions of whole-space smooth compactly supported test functions
`𝓓(⊤, ℝ)` have dense range in `W1p volume (coordHalfSpaceOpen i₀) p`. -/
theorem denseRange_restrictL_w1p_coordHalfSpace {n : ℕ} (i₀ : Fin n)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    DenseRange (fun ψ : 𝓓(⊤, ℝ) ↦
      W1p.restrictL (le_top : coordHalfSpaceOpen i₀ ≤ ⊤)
        (W1p.ofTestFunctionₗ volume ⊤ p ψ)) := by
  rw [Metric.denseRange_iff]; intro u r hr
  let u₀ : Wkp volume (coordHalfSpaceOpen i₀) p 1 := u
  obtain ⟨ψ, hψ⟩ := Metric.denseRange_iff.mp
    (denseRange_restrictL_wkp_coordHalfSpace i₀ hp) u₀ (r / 2) (half_pos hr)
  refine ⟨ψ, ?_⟩
  let ψW₁ : ↥(W1p volume (coordHalfSpaceOpen i₀) p) :=
    W1p.restrictL (le_top : coordHalfSpaceOpen i₀ ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ p ψ)
  let ψW₀ : Wkp volume (coordHalfSpaceOpen i₀) p 1 :=
    Wkp.restrictL (le_top : coordHalfSpaceOpen i₀ ≤ ⊤) 1
      (Wkp.ofTestFunctionₗ (mu := volume) (p := p) 1 ψ)
  have hψeq : ψW₁ = ψW₀ := by
    simp only [ψW₁, ψW₀, Wkp.restrictL_one, Wkp.ofTestFunctionₗ_one]; rfl
  have hsub_eq : (u - ψW₁ : ↥(W1p volume (coordHalfSpaceOpen i₀) p)) = u₀ - ψW₀ := by
    rw [← hψeq]; rfl
  have h1 : ‖W1p.value (u - ψW₁)‖ ≤ ‖u₀ - ψW₀‖ := by
    rw [hsub_eq, ← Wkp.value_one (u₀ - ψW₀)]; exact Wkp.norm_value_le 1 (u₀ - ψW₀)
  have h2 : ‖W1p.gradient (u - ψW₁)‖ ≤ ‖u₀ - ψW₀‖ := by
    rw [hsub_eq, ← Wkp.iteratedGradient_zero (u₀ - ψW₀)]
    exact Wkp.norm_iteratedGradient_le 0 (u₀ - ψW₀)
  have hle : dist u ψW₁ ≤ 2 * ‖u₀ - ψW₀‖ := by
    rw [dist_eq_norm]
    exact (W1p.norm_le_norm_value_add_norm_gradient (u - ψW₁)).trans (by linarith)
  have hlt : ‖u₀ - ψW₀‖ < r / 2 := by simpa [ψW₀, dist_eq_norm] using hψ
  linarith

/-- Sequential `W^{1,q}(H_{i₀})` approximation of weak-gradient pairs `(u, g)` by `𝓓(⊤, ℝ)`
for every `1 < q < ∞`. -/
theorem exists_testFunction_tendsto_w1q_coordHalfSpace {n : ℕ} (i₀ : Fin n)
    {q : ℝ} (hq : 1 < q)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hu : MemLp u (ENNReal.ofReal q) (volume.restrict (coordHalfSpace i₀)))
    (hg : MemLp g (ENNReal.ofReal q) (volume.restrict (coordHalfSpace i₀)))
    (hweak : HasWeakFDerivOn volume (coordHalfSpaceOpen i₀) u (fun x ↦ innerSL ℝ (g x))) :
    ∃ φ : ℕ → 𝓓(⊤, ℝ),
      Tendsto (fun m ↦ eLpNorm (fun x ↦ (φ m : EuclideanSpace ℝ (Fin n) → ℝ) x - u x)
        (ENNReal.ofReal q) (volume.restrict (coordHalfSpace i₀))) atTop (𝓝 0) ∧
      Tendsto (fun m ↦ eLpNorm
        (fun x ↦ gradient (φ m : EuclideanSpace ℝ (Fin n) → ℝ) x - g x)
        (ENNReal.ofReal q) (volume.restrict (coordHalfSpace i₀))) atTop (𝓝 0) := by
  let p : ℝ≥0∞ := ENNReal.ofReal q
  have hp1 : Fact (1 ≤ p) := ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq.le⟩
  have hpne : p ≠ ⊤ := ENNReal.ofReal_ne_top
  let Ω := coordHalfSpaceOpen i₀
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := volume.restrict (Ω : Set _)
  have hu' : MemLp u p μ := hu
  have hg' : MemLp g p μ := hg
  have hfd : HasWeakFDerivOn volume Ω (hu'.toLp u) (fun x ↦ innerSL ℝ (hg'.toLp g x)) := by
    refine (hweak.congr_ae hu'.coeFn_toLp.symm).congr_ae_deriv ?_
    filter_upwards [hg'.coeFn_toLp] with x hx; rw [hx]
  let w : ↥(W1p volume Ω p) := W1p.mk (hu'.toLp u) (hg'.toLp g) hfd
  have hex : ∀ m : ℕ, ∃ ψ : 𝓓(⊤, ℝ),
      dist (W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ p ψ)) w <
        1 / ((m : ℝ) + 1) := fun m ↦ by
    obtain ⟨ψ, hψ⟩ := Metric.denseRange_iff.mp
      (denseRange_restrictL_w1p_coordHalfSpace i₀ hpne) w (1 / ((m : ℝ) + 1)) (by positivity)
    exact ⟨ψ, by rw [dist_comm]; exact hψ⟩
  choose ψ hψ using hex
  let ψW : ℕ → ↥(W1p volume Ω p) := fun m ↦
    W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ p (ψ m))
  have htendW : Tendsto (fun m ↦ ‖ψW m - w‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ by simpa only [dist_eq_norm] using (hψ m).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have h0 : Tendsto (fun m ↦ ENNReal.ofReal ‖ψW m - w‖) atTop (𝓝 0) :=
    ENNReal.ofReal_zero ▸ ((ENNReal.continuous_ofReal.tendsto 0).comp htendW)
  refine ⟨ψ, ?_, ?_⟩
  · have ht_val : Tendsto (fun m ↦ ENNReal.ofReal ‖W1p.value (ψW m - w)‖) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
        (fun _ ↦ zero_le) (fun m ↦ ENNReal.ofReal_le_ofReal (W1p.norm_value_le _))
    refine ht_val.congr fun m ↦ ?_
    have hsub_ae : (fun x ↦ (ψ m : EuclideanSpace ℝ (Fin n) → ℝ) x - u x) =ᵐ[μ]
        (W1p.value (ψW m - w) : EuclideanSpace ℝ (Fin n) → ℝ) := by
      have hsub_v := Lp.coeFn_sub (W1p.value (ψW m)) (W1p.value w)
      have hrest := W1p.value_restrictL_ae (le_top : Ω ≤ ⊤)
        (W1p.ofTestFunctionₗ volume ⊤ p (ψ m))
      have htop := (W1p.value_ofTestFunctionₗ_top_ae (mu := volume) (p := p) (ψ m)).filter_mono
        (ae_mono (Measure.restrict_le_self (s := (Ω : Set _))))
      have hw_v : (W1p.value w : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[μ] u := by
        dsimp only [w]; rw [W1p.value_mk]; exact hu'.coeFn_toLp
      filter_upwards [hsub_v, hrest, htop, hw_v] with x hx1 hx2 hx3 hx4
      rw [W1p.value_sub, hx1, Pi.sub_apply]; dsimp only [ψW]; rw [hx2, hx3, hx4]
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.memLp _).eLpNorm_ne_top]
    exact (eLpNorm_congr_ae hsub_ae).symm
  · have ht_grad : Tendsto (fun m ↦ ENNReal.ofReal ‖W1p.gradient (ψW m - w)‖) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
        (fun _ ↦ zero_le) (fun m ↦ ENNReal.ofReal_le_ofReal (W1p.norm_gradient_le _))
    refine ht_grad.congr fun m ↦ ?_
    have hsub_ae : (fun x ↦ gradient (ψ m : EuclideanSpace ℝ (Fin n) → ℝ) x - g x) =ᵐ[μ]
        (W1p.gradient (ψW m - w) : EuclideanSpace ℝ (Fin n) → _) := by
      have hsub_g := Lp.coeFn_sub (W1p.gradient (ψW m)) (W1p.gradient w)
      have hrest := W1p.gradient_restrictL_ae (le_top : Ω ≤ ⊤)
        (W1p.ofTestFunctionₗ volume ⊤ p (ψ m))
      have htop := (W1p.gradient_ofTestFunctionₗ_top_ae (mu := volume) (p := p) (ψ m)).filter_mono
        (ae_mono (Measure.restrict_le_self (s := (Ω : Set _))))
      have hw_g : (W1p.gradient w : EuclideanSpace ℝ (Fin n) → _) =ᵐ[μ] g := by
        dsimp only [w]; rw [W1p.gradient_mk]; exact hg'.coeFn_toLp
      filter_upwards [hsub_g, hrest, htop, hw_g] with x hx1 hx2 hx3 hx4
      rw [W1p.gradient_sub, hx1, Pi.sub_apply]; dsimp only [ψW]; rw [hx2, hx3, hx4]
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.memLp _).eLpNorm_ne_top]
    exact (eLpNorm_congr_ae hsub_ae).symm

end HalfSpaceDensity

section HalfSpaceIBPAndDuality

private lemma testFunction_memLp_q_conj {n : ℕ} {r : ℝ} {S : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_c : Continuous f) (hf_cs : HasCompactSupport f) :
    MemLp f (ENNReal.ofReal r) (volume.restrict S) :=
  (hf_c.memLp_of_hasCompactSupport hf_cs).restrict S

private lemma lineDeriv_testFunction_contDiff_cs {n : ℕ} (φ : 𝓓(⊤, ℝ))
    (v : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x v) ∧
      HasCompactSupport (fun x ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x v) := by
  have heq : (fun x ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x v) =
      fun x ↦ fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x v :=
    funext fun x ↦ ((φ.contDiff.differentiable (by simp)).differentiableAt).lineDeriv_eq_fderiv
  rw [heq]
  exact ⟨(ContDiff.fderiv_right (m := (⊤ : ℕ∞)) φ.contDiff (by simp)).clm_apply contDiff_const,
    (φ.hasCompactSupport.fderiv ℝ).comp_left (g := fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ L v)
      rfl⟩

/-- Integration by parts on `coordHalfSpace i₀` against whole-space test functions `𝓓(⊤, ℝ)` when
either the direction is tangential (`k ≠ i₀`) or `φ` vanishes on `{x | x i₀ = 0}`. -/
theorem coordHalfSpace_ibp {n : ℕ} (i₀ k : Fin n) {q : ℝ} (hq : 1 < q)
    {u w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemLp u (ENNReal.ofReal q) (volume.restrict (coordHalfSpace i₀)))
    (hw : MemLp w (ENNReal.ofReal q) (volume.restrict (coordHalfSpace i₀)))
    (hweak : HasWeakLineDerivOn volume (coordHalfSpaceOpen i₀) u w (EuclideanSpace.single k 1))
    (φ : 𝓓(⊤, ℝ)) (hvan : k ≠ i₀ ∨ ∀ x : EuclideanSpace ℝ (Fin n), x i₀ = 0 → φ x = 0) :
    ∫ x in coordHalfSpace i₀,
        u x * lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (EuclideanSpace.single k 1) =
      -∫ x in coordHalfSpace i₀, w x * φ x := by
  let E := EuclideanSpace ℝ (Fin n)
  let H := coordHalfSpace i₀
  let μ : Measure E := volume.restrict H
  let ek : E := EuclideanSpace.single k 1
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq.le
  have hloc_u : LocallyIntegrableOn u H volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict (hu.locallyIntegrable hp1)
  have hloc_w : LocallyIntegrableOn w H volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict (hw.locallyIntegrable hp1)
  have hwd_iff := (TauCeti.hasWeakLineDerivOn_iff hloc_u hloc_w).mp hweak
  let ζ : ℕ → E → ℝ := fun m x ↦ Real.smoothTransition (((m : ℝ) + 1) * x i₀ - 1)
  have hζ_cd (m : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (ζ m) :=
    (Real.smoothTransition.contDiff (n := ⊤)).comp
      (((contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) i₀).contDiff)).sub contDiff_const)
  have hζ_tsupp (m : ℕ) : tsupport (fun x ↦ ζ m x * φ x) ⊆ H := by
    have hopen : IsOpen {x : E | x i₀ < 1 / ((m : ℝ) + 1)} :=
      isOpen_lt (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i₀) continuous_const
    intro x hx
    have hnot : ¬ (x i₀ < 1 / ((m : ℝ) + 1)) := fun hlt ↦ by
      have hzero : EqOn (fun y ↦ ζ m y * φ y) 0 {y : E | y i₀ < 1 / ((m : ℝ) + 1)} := by
        intro y hy
        have hle : ((m : ℝ) + 1) * y i₀ - 1 ≤ 0 := by
          have : y i₀ < 1 / ((m : ℝ) + 1) := hy
          have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
          nlinarith [(lt_div_iff₀ hpos).mp this]
        simp [ζ, Real.smoothTransition.zero_of_nonpos hle]
      exact notMem_tsupport_iff_eventuallyEq.mpr
        (Filter.Eventually.mono (hopen.mem_nhds hlt) fun y hy ↦ hzero hy) hx
    exact (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 1)).trans_le (not_lt.mp hnot)
  have hstep (m : ℕ) :
      (∫ x in H, u x * (ζ m x * lineDeriv ℝ (φ : E → ℝ) x ek)) +
        ∫ x in H, u x * (lineDeriv ℝ (ζ m) x ek * φ x) =
      -∫ x in H, w x * (ζ m x * φ x) := by
    have hprod_cd : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ ζ m x * φ x) := (hζ_cd m).mul φ.contDiff
    have hprod_cs : HasCompactSupport (fun x ↦ ζ m x * φ x) := φ.hasCompactSupport.mul_left
    have heq_w := hwd_iff (fun x ↦ ζ m x * φ x) hprod_cd hprod_cs (hζ_tsupp m)
    have hL_eq : (∫ x : E, lineDeriv ℝ (fun y ↦ ζ m y * φ y) x ek • u x) =
        ∫ x in H, lineDeriv ℝ (fun y ↦ ζ m y * φ y) x ek * u x := by
      have heq := setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) (s := H)
        (f := fun x : E ↦ lineDeriv ℝ (fun y ↦ ζ m y * φ y) x ek • u x) fun x hx ↦ by
        have hx_not : x ∉ tsupport (fun y ↦ ζ m y * φ y) := fun h ↦ hx (hζ_tsupp m h)
        have hfd0 : fderiv ℝ (fun y ↦ ζ m y * φ y) x = 0 := by
          rw [(notMem_tsupport_iff_eventuallyEq.mp hx_not).fderiv_eq]; simp
        have hld0 : lineDeriv ℝ (fun y ↦ ζ m y * φ y) x ek = 0 := by
          rw [((hprod_cd.differentiable (by simp)).differentiableAt).lineDeriv_eq_fderiv,
            hfd0]; simp
        simp [hld0]
      simpa [smul_eq_mul] using heq.symm
    have hR_eq : (∫ x : E, (ζ m x * φ x) • w x) = ∫ x in H, (ζ m x * φ x) * w x := by
      have heq := setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) (s := H)
        (f := fun x : E ↦ (ζ m x * φ x) • w x) fun x hx ↦ by
        simp [image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hζ_tsupp m h))]
      simpa [smul_eq_mul] using heq.symm
    have hderiv (x : E) :
        lineDeriv ℝ (fun y ↦ ζ m y * φ y) x ek =
          ζ m x * lineDeriv ℝ (φ : E → ℝ) x ek + lineDeriv ℝ (ζ m) x ek * φ x := by
      have d1 := ((hζ_cd m).differentiable (by simp)).differentiableAt (x := x)
      have d2 := (φ.contDiff.differentiable (by simp)).differentiableAt (x := x)
      rw [show (fun y ↦ ζ m y * φ y) = ζ m * (φ : E → ℝ) from rfl,
        (d1.mul d2).lineDeriv_eq_fderiv, d1.lineDeriv_eq_fderiv, d2.lineDeriv_eq_fderiv,
        (d1.hasFDerivAt.mul d2.hasFDerivAt).fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul]; ring
    have hφ_cd_cs := lineDeriv_testFunction_contDiff_cs φ ek
    have hi1 : Integrable (fun x ↦ u x * (ζ m x * lineDeriv ℝ (φ : E → ℝ) x ek)) μ :=
      (integrable_mul_real_of_memLp hq hu
        (memLp_smul_real_bounded (hζ_cd m).continuous.aestronglyMeasurable
          (fun x ↦ by rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]; exact
            Real.smoothTransition.le_one _)
          (testFunction_memLp_q_conj hφ_cd_cs.1.continuous hφ_cd_cs.2))).1
    have hζd_c : Continuous (fun x ↦ lineDeriv ℝ (ζ m) x ek * φ x) := by
      have heq (x : E) : lineDeriv ℝ (ζ m) x ek = fderiv ℝ (ζ m) x ek :=
        ((hζ_cd m).differentiable (by simp)).differentiableAt.lineDeriv_eq_fderiv
      simp_rw [heq]
      exact ((ContDiff.fderiv_right (m := (⊤ : ℕ∞)) (hζ_cd m) (by simp)).clm_apply
        contDiff_const).continuous.mul φ.contDiff.continuous
    have hi2 : Integrable (fun x ↦ u x * (lineDeriv ℝ (ζ m) x ek * φ x)) μ :=
      (integrable_mul_real_of_memLp hq hu
        (testFunction_memLp_q_conj hζd_c φ.hasCompactSupport.mul_left)).1
    rw [hL_eq, hR_eq] at heq_w
    have hL_sum : (∫ x in H, lineDeriv ℝ (fun y ↦ ζ m y * φ y) x ek * u x) =
        (∫ x in H, u x * (ζ m x * lineDeriv ℝ (φ : E → ℝ) x ek)) +
          ∫ x in H, u x * (lineDeriv ℝ (ζ m) x ek * φ x) := by
      rw [← integral_add hi1 hi2]
      exact setIntegral_congr_fun (measurableSet_coordHalfSpace i₀) fun x _ ↦ by
        rw [hderiv x]; ring
    have hR_sum : (∫ x in H, (ζ m x * φ x) * w x) = ∫ x in H, w x * (ζ m x * φ x) :=
      setIntegral_congr_fun (measurableSet_coordHalfSpace i₀) fun x _ ↦ mul_comm _ _
    linarith [heq_w, hL_sum, hR_sum]
  have hζ_tendsto : ∀ x ∈ H, Tendsto (fun m ↦ ζ m x) atTop (𝓝 1) := fun x hx ↦ by
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / x i₀)
    filter_upwards [Filter.eventually_ge_atTop N] with m hm
    have hle : 2 / x i₀ < (m : ℝ) + 1 :=
      hN.trans_le (by exact_mod_cast (Nat.le_succ m).trans' hm)
    have h1 : 1 ≤ ((m : ℝ) + 1) * x i₀ - 1 := by have := (div_lt_iff₀ hx).mp hle; linarith
    simp [ζ, Real.smoothTransition.one_of_one_le h1]
  have hζ_abs (m : ℕ) (x : E) : |ζ m x| ≤ 1 := by
    rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]; exact Real.smoothTransition.le_one _
  have hφ_cd_cs := lineDeriv_testFunction_contDiff_cs φ ek
  have hbound1_int : Integrable (fun x ↦ |u x| * |lineDeriv ℝ (φ : E → ℝ) x ek|) μ :=
    (integrable_mul_real_of_memLp hq hu.norm
      (testFunction_memLp_q_conj hφ_cd_cs.1.continuous hφ_cd_cs.2).norm).1
  have hlim1 : Tendsto (fun m ↦ ∫ x in H, u x * (ζ m x * lineDeriv ℝ (φ : E → ℝ) x ek))
      atTop (𝓝 (∫ x in H, u x * lineDeriv ℝ (φ : E → ℝ) x ek)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ |u x| * |lineDeriv ℝ (φ : E → ℝ) x ek|)
      (fun m ↦ hu.aestronglyMeasurable.mul
        ((hζ_cd m).continuous.aestronglyMeasurable.mul hφ_cd_cs.1.continuous.aestronglyMeasurable))
      hbound1_int (fun m ↦ Eventually.of_forall fun x ↦ ?_) ?_
    · rw [Real.norm_eq_abs, abs_mul, abs_mul]
      calc |u x| * (|ζ m x| * |lineDeriv ℝ (φ : E → ℝ) x ek|)
          ≤ |u x| * (1 * |lineDeriv ℝ (φ : E → ℝ) x ek|) := by gcongr; exact hζ_abs m x
        _ = |u x| * |lineDeriv ℝ (φ : E → ℝ) x ek| := by rw [one_mul]
    · filter_upwards [ae_restrict_mem (measurableSet_coordHalfSpace i₀)] with x hx
      simpa using (tendsto_const_nhds (x := u x)).mul ((hζ_tendsto x hx).mul tendsto_const_nhds)
  have hbound2_int : Integrable (fun x ↦ |w x| * |φ x|) μ :=
    (integrable_mul_real_of_memLp hq hw.norm
      (testFunction_memLp_q_conj φ.contDiff.continuous φ.hasCompactSupport).norm).1
  have hlim2 : Tendsto (fun m ↦ -∫ x in H, w x * (ζ m x * φ x))
      atTop (𝓝 (-∫ x in H, w x * φ x)) := by
    refine Tendsto.neg (tendsto_integral_of_dominated_convergence (fun x ↦ |w x| * |φ x|)
      (fun m ↦ hw.aestronglyMeasurable.mul
        ((hζ_cd m).continuous.aestronglyMeasurable.mul φ.contDiff.continuous.aestronglyMeasurable))
      hbound2_int (fun m ↦ Eventually.of_forall fun x ↦ ?_) ?_)
    · rw [Real.norm_eq_abs, abs_mul, abs_mul]
      calc |w x| * (|ζ m x| * |φ x|) ≤ |w x| * (1 * |φ x|) := by gcongr; exact hζ_abs m x
        _ = |w x| * |φ x| := by rw [one_mul]
    · filter_upwards [ae_restrict_mem (measurableSet_coordHalfSpace i₀)] with x hx
      simpa using (tendsto_const_nhds (x := w x)).mul ((hζ_tendsto x hx).mul tendsto_const_nhds)
  have hζ_deriv (m : ℕ) (x : E) :
      lineDeriv ℝ (ζ m) x ek =
        deriv Real.smoothTransition (((m : ℝ) + 1) * x i₀ - 1) *
          (if k = i₀ then (m : ℝ) + 1 else 0) := by
    let p_i₀ : E →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin n ↦ ℝ) i₀
    have harg : HasFDerivAt (fun y : E ↦ ((m : ℝ) + 1) * p_i₀ y - 1)
        (((m : ℝ) + 1) • p_i₀) x := (p_i₀.hasFDerivAt.const_smul ((m : ℝ) + 1)).sub_const 1
    have hp_apply (y : E) : p_i₀ y = y i₀ := rfl
    rw [((hζ_cd m).differentiable (by simp)).differentiableAt.lineDeriv_eq_fderiv]
    change fderiv ℝ (fun y : E ↦ Real.smoothTransition (((m : ℝ) + 1) * p_i₀ y - 1)) x ek = _
    rw [harg.smoothTransition.fderiv, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      hp_apply, hp_apply]
    dsimp only [ek]; rw [EuclideanSpace.single, PiLp.single_apply]
    by_cases hki : k = i₀
    · subst k; simp [mul_comm]
    · simp [hki, Ne.symm hki]
  have hlim_err : Tendsto (fun m ↦ ∫ x in H, u x * (lineDeriv ℝ (ζ m) x ek * φ x))
      atTop (𝓝 0) := by
    rcases hvan with hne | hzero
    · have h0 : ∀ m, (∫ x in H, u x * (lineDeriv ℝ (ζ m) x ek * φ x)) = 0 := fun m ↦ by
        simp [hζ_deriv m, hne]
      simp [h0]
    · by_cases hki : k = i₀
      · subst k
        obtain ⟨Ktr, hKtr⟩ := Real.smoothTransition.exists_forall_norm_deriv_le
        have hKtr0 : 0 ≤ Ktr := (norm_nonneg _).trans (hKtr 0)
        have hgrad_cs : HasCompactSupport (fun x : E ↦ ‖fderiv ℝ (φ : E → ℝ) x‖) :=
          (φ.hasCompactSupport.fderiv ℝ).norm
        obtain ⟨M, hM⟩ := hgrad_cs.exists_bound_of_continuous
          ((ContDiff.fderiv_right (m := (⊤ : ℕ∞)) φ.contDiff (by simp)).continuous.norm)
        have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
        let χsupp : E → ℝ := (tsupport (φ : E → ℝ)).indicator 1
        have hχ_mem : MemLp χsupp (ENNReal.ofReal (q / (q - 1))) μ :=
          (memLp_indicator_const (ENNReal.ofReal (q / (q - 1)))
            φ.hasCompactSupport.measurableSet.nullMeasurableSet (1 : ℝ)
            (Or.inr φ.hasCompactSupport.measure_lt_top.ne)).restrict H
        have hbound_err_int : Integrable (fun x ↦ |u x| * ((2 * Ktr * M) * χsupp x)) μ := by
          refine (integrable_mul_real_of_memLp hq hu.norm
            (hχ_mem.const_mul (2 * Ktr * M)).norm).1.congr (Filter.Eventually.of_forall fun x ↦ ?_)
          have h_ind_nn : 0 ≤ (tsupport (φ : E → ℝ)).indicator (1 : E → ℝ) x :=
            Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
          dsimp only [χsupp]
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (by positivity : 0 ≤ 2 * Ktr * M), abs_of_nonneg h_ind_nn]
        rw [← (integral_zero E ℝ : (∫ x in H, (0 : ℝ)) = 0)]
        refine tendsto_integral_of_dominated_convergence
          (fun x ↦ |u x| * ((2 * Ktr * M) * χsupp x)) (fun m ↦ ?_) hbound_err_int (fun m ↦ ?_) ?_
        · have heq : (fun x ↦ lineDeriv ℝ (ζ m) x ek) = fun x ↦
              deriv Real.smoothTransition (((m : ℝ) + 1) * x i₀ - 1) * ((m : ℝ) + 1) :=
            funext fun x ↦ by simp [hζ_deriv m]
          have hld_c : Continuous (fun x ↦ lineDeriv ℝ (ζ m) x ek) := by
            rw [heq]
            exact (((Real.smoothTransition.contDiff (n := 1)).continuous_deriv (by simp)).comp
              ((continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i₀)).sub
                continuous_const)).mul continuous_const
          exact hu.aestronglyMeasurable.mul
            (hld_c.aestronglyMeasurable.mul φ.contDiff.continuous.aestronglyMeasurable)
        · filter_upwards [ae_restrict_mem (measurableSet_coordHalfSpace i₀)] with x hx
          have hx0 : 0 < x i₀ := hx
          by_cases hxφ : x ∈ tsupport (φ : E → ℝ)
          · have hχ1 : χsupp x = 1 := Set.indicator_of_mem hxφ 1
            have hφ_bd : |φ x| ≤ M * x i₀ := by
              let x₀ : E := x - x i₀ • ek
              have hx₀ : x₀ i₀ = 0 := by
                dsimp only [x₀, ek]
                rw [PiLp.sub_apply, PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply]; simp
              have hφ0 : φ x₀ = 0 := hzero x₀ hx₀
              have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le
                (fun y _ ↦ (φ.contDiff.differentiable (by simp)).differentiableAt)
                (fun y _ ↦ by simpa [Real.norm_eq_abs] using hM y)
                (convex_segment x₀ x) (left_mem_segment ℝ x₀ x) (right_mem_segment ℝ x₀ x)
              have hnorm_diff : ‖x - x₀‖ = x i₀ := by
                have hsub : x - x₀ = x i₀ • ek := by simp [x₀]
                dsimp only [ek] at hsub
                rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hx0, EuclideanSpace.single,
                  PiLp.norm_single, norm_one, mul_one]
              rw [hφ0, sub_zero, hnorm_diff, Real.norm_eq_abs] at hmvt; exact hmvt
            have hζ_bd : |lineDeriv ℝ (ζ m) x ek * φ x| ≤ 2 * Ktr * M := by
              rw [hζ_deriv m]; simp only [ite_true, abs_mul]
              by_cases hgt : 1 < ((m : ℝ) + 1) * x i₀ - 1
              · rw [Real.smoothTransition.deriv_of_one_lt hgt, abs_zero, zero_mul, zero_mul]
                positivity
              · push Not at hgt
                have hd : |deriv Real.smoothTransition (((m : ℝ) + 1) * x i₀ - 1)| ≤ Ktr := by
                  simpa [Real.norm_eq_abs] using hKtr _
                have hm_pos : 0 < (m : ℝ) + 1 := by positivity
                have hprod_le : ((m : ℝ) + 1) * x i₀ ≤ 2 := by linarith
                rw [abs_of_pos hm_pos]
                calc |deriv Real.smoothTransition (((m : ℝ) + 1) * x i₀ - 1)| *
                        ((m : ℝ) + 1) * |φ x|
                    ≤ Ktr * ((m : ℝ) + 1) * (M * x i₀) := by gcongr
                  _ = Ktr * M * (((m : ℝ) + 1) * x i₀) := by ring
                  _ ≤ Ktr * M * 2 := by gcongr
                  _ = 2 * Ktr * M := by ring
            rw [Real.norm_eq_abs, abs_mul, hχ1, mul_one]
            exact mul_le_mul_of_nonneg_left hζ_bd (abs_nonneg _)
          · simp only [image_eq_zero_of_notMem_tsupport hxφ, mul_zero, norm_zero]
            exact mul_nonneg (abs_nonneg _)
              (mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x))
        · filter_upwards [ae_restrict_mem (measurableSet_coordHalfSpace i₀)] with x hx
          refine tendsto_const_nhds.congr' ?_
          obtain ⟨N, hN⟩ := exists_nat_gt (2 / x i₀)
          filter_upwards [Filter.eventually_ge_atTop N] with m hm
          have hle : 2 / x i₀ < (m : ℝ) + 1 :=
            hN.trans_le (by exact_mod_cast (Nat.le_succ m).trans' hm)
          have h1 : 1 < ((m : ℝ) + 1) * x i₀ - 1 := by have := (div_lt_iff₀ hx).mp hle; linarith
          simp [hζ_deriv m, Real.smoothTransition.deriv_of_one_lt h1]
      · have h0 : ∀ m, (∫ x in H, u x * (lineDeriv ℝ (ζ m) x ek * φ x)) = 0 := fun m ↦ by
          simp [hζ_deriv m, hki]
        simp [h0]
  have hLHS : Tendsto (fun m ↦ (∫ x in H, u x * (ζ m x * lineDeriv ℝ (φ : E → ℝ) x ek)) +
        ∫ x in H, u x * (lineDeriv ℝ (ζ m) x ek * φ x))
      atTop (𝓝 ((∫ x in H, u x * lineDeriv ℝ (φ : E → ℝ) x ek) + 0)) := hlim1.add hlim_err
  simpa using tendsto_nhds_unique (hLHS.congr fun m ↦ hstep m) hlim2

private lemma gradient_contDiff_cs {n : ℕ} (φ : 𝓓(⊤, ℝ)) :
    Continuous (gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ)) ∧
      HasCompactSupport (gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ)) := by
  let L := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
  have hgrad_eq : gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ) =
      fun x ↦ L (fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x) := rfl
  rw [hgrad_eq]
  exact ⟨L.continuous.comp (ContDiff.fderiv_right (m := (⊤ : ℕ∞)) φ.contDiff (by simp)).continuous,
    (φ.hasCompactSupport.fderiv ℝ).comp_left (map_zero L)⟩

/-- `W^{1,q'}` divergence duality on `coordHalfSpace i₀`: if `G ∈ L^q(H_{i₀}; ℝⁿ)` and
`g ∈ L^q(H_{i₀}; ℝ)` satisfy `∫ ⟨G, ∇φ⟩ = -∫ g φ` for all `φ ∈ 𝓓(⊤, ℝ)`, then the same identity
holds for every `(Φ, DΦ) ∈ W^{1,q'}(H_{i₀})`. -/
theorem coordHalfSpace_div_duality {n : ℕ} (i₀ : Fin n) {q : ℝ} (hq : 1 < q)
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hG : MemLp G (ENNReal.ofReal q) (volume.restrict (coordHalfSpace i₀)))
    (hg : MemLp g (ENNReal.ofReal q) (volume.restrict (coordHalfSpace i₀)))
    (hdiv : ∀ φ : 𝓓(⊤, ℝ),
      ∫ x in coordHalfSpace i₀, ⟪G x, gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ =
        -∫ x in coordHalfSpace i₀, g x * φ x)
    {Φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {DΦ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hΦ : MemLp Φ (ENNReal.ofReal (q / (q - 1))) (volume.restrict (coordHalfSpace i₀)))
    (hDΦ : MemLp DΦ (ENNReal.ofReal (q / (q - 1))) (volume.restrict (coordHalfSpace i₀)))
    (hgrad : HasWeakFDerivOn volume (coordHalfSpaceOpen i₀) Φ (fun x ↦ innerSL ℝ (DΦ x))) :
    ∫ x in coordHalfSpace i₀, ⟪G x, DΦ x⟫_ℝ = -∫ x in coordHalfSpace i₀, g x * Φ x := by
  let q' : ℝ := q / (q - 1)
  have hconj : q.HolderConjugate q' := Real.holderConjugate_iff.mpr ⟨hq, by
    dsimp only [q']
    have hq0 : q ≠ 0 := by linarith
    have hq1 : q - 1 ≠ 0 := by linarith
    field_simp [hq0, hq1]; ring⟩
  have hq' : 1 < q' := hconj.symm.lt
  let H := coordHalfSpace i₀
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := volume.restrict H
  obtain ⟨φ, hφ_v, hφ_g⟩ := exists_testFunction_tendsto_w1q_coordHalfSpace i₀ hq' hΦ hDΦ hgrad
  have hφ_m (m : ℕ) : MemLp (φ m : EuclideanSpace ℝ (Fin n) → ℝ) (ENNReal.ofReal q') μ :=
    ((φ m).contDiff.continuous.memLp_of_hasCompactSupport (φ m).hasCompactSupport).restrict H
  have hgrad_m (m : ℕ) :
      MemLp (gradient (φ m : EuclideanSpace ℝ (Fin n) → ℝ)) (ENNReal.ofReal q') μ :=
    let hgc := gradient_contDiff_cs (φ m)
    (hgc.1.memLp_of_hasCompactSupport hgc.2).restrict H
  have hlimR : Tendsto (fun m ↦ -∫ x in H, g x * φ m x) atTop (𝓝 (-∫ x in H, g x * Φ x)) := by
    have hqq' : q' / (q' - 1) = q := by
      dsimp only [q']
      field_simp [show q ≠ 0 by linarith, show q - 1 ≠ 0 by linarith]; ring
    have ht := tendsto_integral_mul_of_eLpNorm_tendsto hq' hφ_m hΦ
      (hqq' ▸ (hg : MemLp g (ENNReal.ofReal q) μ)) hφ_v
    simpa only [mul_comm] using ht.neg
  have hlimL : Tendsto (fun m ↦ ∫ x in H, ⟪G x, gradient (φ m : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ)
      atTop (𝓝 (∫ x in H, ⟪G x, DΦ x⟫_ℝ)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    have h0 : Tendsto (fun m ↦ (eLpNorm G (ENNReal.ofReal q) μ).toReal *
        (eLpNorm (fun x ↦ gradient (φ m : EuclideanSpace ℝ (Fin n) → ℝ) x - DΦ x)
          (ENNReal.ofReal q') μ).toReal) atTop (𝓝 0) := by
      have ht := ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hφ_g).const_mul
        (eLpNorm G (ENNReal.ofReal q) μ).toReal
      simpa using ht
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) h0
    rw [← integral_sub (integrable_mul_of_memLp hq hG (hgrad_m m)).1
      (integrable_mul_of_memLp hq hG hDΦ).1]
    have heq : (fun x ↦ ⟪G x, gradient (φ m : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ -
        ⟪G x, DΦ x⟫_ℝ) =
        fun x ↦ ⟪G x, gradient (φ m : EuclideanSpace ℝ (Fin n) → ℝ) x - DΦ x⟫_ℝ :=
      funext fun x ↦ (inner_sub_right _ _ _).symm
    rw [heq]
    exact (integrable_mul_of_memLp hq hG ((hgrad_m m).sub hDΦ)).2
  exact tendsto_nhds_unique hlimL (hlimR.congr fun m ↦ (hdiv (φ m)).symm)

end HalfSpaceIBPAndDuality

section ZeroTraceEquivalence

private lemma hasWeakLineDerivOn_top_add_smul {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : LocallyIntegrable f volume)
    {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ} (hu₁ : LocallyIntegrable u₁ volume)
    (hu₂ : LocallyIntegrable u₂ volume) {v₁ v₂ : EuclideanSpace ℝ (Fin n)}
    (h₁ : HasWeakLineDerivOn volume ⊤ f u₁ v₁) (h₂ : HasWeakLineDerivOn volume ⊤ f u₂ v₂)
    (c₁ c₂ : ℝ) :
    HasWeakLineDerivOn volume ⊤ f (fun x ↦ c₁ * u₁ x + c₂ * u₂ x) (c₁ • v₁ + c₂ • v₂) := by
  let E := EuclideanSpace ℝ (Fin n)
  have hu_sum : LocallyIntegrable (fun x ↦ c₁ * u₁ x + c₂ * u₂ x) volume :=
    (hu₁.smul c₁).add (hu₂.smul c₂)
  rw [TauCeti.hasWeakLineDerivOn_iff (hf.locallyIntegrableOn (s := (⊤ : Opens E)))
    (hu_sum.locallyIntegrableOn (s := (⊤ : Opens E)))]
  have h1' := (TauCeti.hasWeakLineDerivOn_iff (hf.locallyIntegrableOn (s := (⊤ : Opens E)))
    (hu₁.locallyIntegrableOn (s := (⊤ : Opens E)))).mp h₁
  have h2' := (TauCeti.hasWeakLineDerivOn_iff (hf.locallyIntegrableOn (s := (⊤ : Opens E)))
    (hu₂.locallyIntegrableOn (s := (⊤ : Opens E)))).mp h₂
  intro φ hφ_cd hφ_cs _
  have hfd_add : (fun x : E ↦ lineDeriv ℝ φ x (c₁ • v₁ + c₂ • v₂) • f x) =
      fun x ↦ c₁ • (lineDeriv ℝ φ x v₁ • f x) + c₂ • (lineDeriv ℝ φ x v₂ • f x) := by
    ext x
    have dφ := (hφ_cd.differentiable (by simp)).differentiableAt (x := x)
    rw [dφ.lineDeriv_eq_fderiv, dφ.lineDeriv_eq_fderiv, dφ.lineDeriv_eq_fderiv, map_add,
      map_smul, map_smul]; simp [smul_eq_mul]; ring
  have hint_dir : ∀ v : E, Integrable (fun x ↦ lineDeriv ℝ φ x v • f x) volume := fun v ↦ by
    have heq : (fun x ↦ lineDeriv ℝ φ x v) = fun x ↦ fderiv ℝ φ x v :=
      funext fun x ↦ ((hφ_cd.differentiable (by simp)).differentiableAt).lineDeriv_eq_fderiv
    have hld_c : Continuous (fun x ↦ lineDeriv ℝ φ x v) := by
      rw [heq]
      exact ((ContDiff.fderiv_right (m := (⊤ : ℕ∞)) hφ_cd (by simp)).clm_apply
        contDiff_const).continuous
    have hld_cs : HasCompactSupport (fun x ↦ lineDeriv ℝ φ x v) := by
      rw [heq]; exact (hφ_cs.fderiv ℝ).comp_left (g := fun L : E →L[ℝ] ℝ ↦ L v) rfl
    exact hf.integrable_smul_left_of_hasCompactSupport hld_c hld_cs
  have h1s : Integrable (fun x ↦ c₁ • (lineDeriv ℝ φ x v₁ • f x)) volume := (hint_dir v₁).smul c₁
  have h2s : Integrable (fun x ↦ c₂ • (lineDeriv ℝ φ x v₂ • f x)) volume := (hint_dir v₂).smul c₂
  have h3s : Integrable (fun x ↦ c₁ • (φ x • u₁ x)) volume :=
    (hu₁.integrable_smul_left_of_hasCompactSupport hφ_cd.continuous hφ_cs).smul c₁
  have h4s : Integrable (fun x ↦ c₂ • (φ x • u₂ x)) volume :=
    (hu₂.integrable_smul_left_of_hasCompactSupport hφ_cd.continuous hφ_cs).smul c₂
  rw [hfd_add, integral_add h1s h2s, integral_smul, integral_smul,
    h1' φ hφ_cd hφ_cs (subset_univ _), h2' φ hφ_cd hφ_cs (subset_univ _)]
  have hrhs_eq : (fun x : E ↦ φ x • (c₁ * u₁ x + c₂ * u₂ x)) =
      fun x ↦ c₁ • (φ x • u₁ x) + c₂ • (φ x • u₂ x) := by ext x; simp [smul_eq_mul]; ring
  rw [hrhs_eq, integral_add h3s h4s, integral_smul, integral_smul]; simp only [smul_eq_mul]; ring

/-- Extending `ψ * u` and `u • ∇ψ + ψ • g` by zero outside `H_{i₀}` and applying shifted
mollification yields `𝓓(H_{i₀} ∩ B(0, R))` approximation from the normal zero-extension IBP. -/
theorem exists_testFunction_truncBall_tendsto_of_normal_ibp {n : ℕ} (i₀ : Fin n)
    {q : ℝ} (hq : 1 < q)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hu : MemLp u (ENNReal.ofReal q) (volume.restrict (coordHalfSpace i₀)))
    (hg : MemLp g (ENNReal.ofReal q) (volume.restrict (coordHalfSpace i₀)))
    (hweak : HasWeakFDerivOn volume (coordHalfSpaceOpen i₀) u (fun x ↦ innerSL ℝ (g x)))
    (hnorm : ∀ φ : 𝓓(⊤, ℝ),
      ∫ x in coordHalfSpace i₀,
          u x * lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (EuclideanSpace.single i₀ 1) =
        -∫ x in coordHalfSpace i₀, g x i₀ * φ x)
    {R : ℝ} (hR : 0 < R)
    (ψ : 𝓓(⟨ball (0 : EuclideanSpace ℝ (Fin n)) R, isOpen_ball⟩, ℝ)) :
    ∃ φ : ℕ → 𝓓(coordHalfSpaceOpen i₀ ⊓ ⟨ball (0 : EuclideanSpace ℝ (Fin n)) R, isOpen_ball⟩, ℝ),
      Tendsto (fun m ↦ eLpNorm
        (fun x ↦ ψ x * u x - (φ m : EuclideanSpace ℝ (Fin n) → ℝ) x)
        (ENNReal.ofReal q) (volume.restrict (coordHalfSpace i₀ ∩ ball 0 R))) atTop (𝓝 0) ∧
      Tendsto (fun m ↦ eLpNorm
        (fun x ↦ (u x • gradient (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x + ψ x • g x) -
          gradient (φ m : EuclideanSpace ℝ (Fin n) → ℝ) x)
        (ENNReal.ofReal q) (volume.restrict (coordHalfSpace i₀ ∩ ball 0 R))) atTop (𝓝 0) := by
  let E := EuclideanSpace ℝ (Fin n)
  let H := coordHalfSpace i₀
  let p : ℝ≥0∞ := ENNReal.ofReal q
  have hp1 : Fact (1 ≤ p) := ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq.le⟩
  have hpne : p ≠ ⊤ := ENNReal.ofReal_ne_top
  let f₀ : E → ℝ := H.indicator (fun x ↦ ψ x * u x)
  let g₀ : E → E := H.indicator (fun x ↦ u x • gradient (ψ : E → ℝ) x + ψ x • g x)
  obtain ⟨Mψ, hMψ⟩ := ψ.hasCompactSupport.exists_bound_of_continuous ψ.contDiff.continuous
  let Lgrad := (InnerProductSpace.toDual ℝ E).symm
  have hψg_cd : ContDiff ℝ (⊤ : ℕ∞) (gradient (ψ : E → ℝ)) :=
    contDiff_gradient_of_contDiff ψ.contDiff
  have hψg_cs : HasCompactSupport (gradient (ψ : E → ℝ)) :=
    (ψ.hasCompactSupport.fderiv ℝ).comp_left (map_zero Lgrad)
  obtain ⟨Mg, hMg⟩ := hψg_cs.exists_bound_of_continuous hψg_cd.continuous
  have hf_Hs : MemLp (fun x ↦ ψ x * u x) p (volume.restrict H) :=
    memLp_smul_real_bounded ψ.contDiff.continuous.aestronglyMeasurable
      (fun x ↦ by simpa [Real.norm_eq_abs] using hMψ x) hu
  have hg_Hs : MemLp (fun x ↦ u x • gradient (ψ : E → ℝ) x + ψ x • g x) p (volume.restrict H) :=
    (memLp_scalar_smul_vec_bounded hu hψg_cd.continuous.aestronglyMeasurable hMg).add
      (memLp_smul_real_bounded ψ.contDiff.continuous.aestronglyMeasurable
        (fun x ↦ by simpa [Real.norm_eq_abs] using hMψ x) hg)
  have hf₀_m : MemLp f₀ p volume :=
    (memLp_indicator_iff_restrict (measurableSet_coordHalfSpace i₀).nullMeasurableSet).mpr hf_Hs
  have hg₀_m : MemLp g₀ p volume :=
    (memLp_indicator_iff_restrict (measurableSet_coordHalfSpace i₀).nullMeasurableSet).mpr hg_Hs
  have hf₀_top : MemLp f₀ p (volume.restrict ((⊤ : Opens E) : Set E)) := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using hf₀_m
  have hg₀_top : MemLp g₀ p (volume.restrict ((⊤ : Opens E) : Set E)) := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using hg₀_m
  have hf₀_loc : LocallyIntegrable f₀ volume := hf₀_m.locallyIntegrable hp1.out
  have hweak_ek : ∀ k : Fin n,
      HasWeakLineDerivOn volume ⊤ f₀ (fun x ↦ ⟪g₀ x, EuclideanSpace.single k 1⟫_ℝ)
        (EuclideanSpace.single k 1) := by
    intro k
    let ek : E := EuclideanSpace.single k 1
    have hgk_loc : LocallyIntegrable (fun x ↦ ⟪g₀ x, ek⟫_ℝ) volume :=
      (((innerSL ℝ ek).comp_memLp' hg₀_m).locallyIntegrable hp1.out).congr
        (Eventually.of_forall fun x ↦ by simp [Function.comp_apply, real_inner_comm])
    rw [TauCeti.hasWeakLineDerivOn_iff (hf₀_loc.locallyIntegrableOn (s := (⊤ : Opens E)))
      (hgk_loc.locallyIntegrableOn (s := (⊤ : Opens E)))]
    intro φ hφ_cd hφ_cs _
    let φ_test : 𝓓(⊤, ℝ) := ⟨φ, hφ_cd, hφ_cs, subset_univ _⟩
    let ψφ : 𝓓(⊤, ℝ) := ⟨fun x ↦ ψ x * φ x, ψ.contDiff.mul hφ_cd, hφ_cs.mul_left, subset_univ _⟩
    have hibp_prod : ∫ x in H, u x * lineDeriv ℝ (ψφ : E → ℝ) x ek =
        -∫ x in H, g x k * (ψ x * φ x) := by
      by_cases hki : k = i₀
      · subst k; simpa [ψφ, ek] using hnorm ψφ
      · have hw_k : HasWeakLineDerivOn volume (coordHalfSpaceOpen i₀) u (fun x ↦ g x k) ek := by
          refine ((TauCeti.hasWeakFDerivOn_iff.mp hweak) ek).congr_ae_deriv ?_
          filter_upwards with x; simp [ek, EuclideanSpace.inner_single_right]
        have hg_k : MemLp (fun x ↦ g x k) p (volume.restrict H) :=
          (EuclideanSpace.proj (𝕜 := ℝ) k).comp_memLp' hg
        simpa [ψφ, ek] using coordHalfSpace_ibp i₀ k hq hu hg_k hw_k ψφ (Or.inl hki)
    have hprod_d (x : E) : lineDeriv ℝ (ψφ : E → ℝ) x ek =
        ψ x * lineDeriv ℝ φ x ek + lineDeriv ℝ (ψ : E → ℝ) x ek * φ x := by
      have d1 := (ψ.contDiff.differentiable (by simp)).differentiableAt (x := x)
      have d2 := (hφ_cd.differentiable (by simp)).differentiableAt (x := x)
      rw [show (ψφ : E → ℝ) = (ψ : E → ℝ) * φ from rfl, (d1.mul d2).lineDeriv_eq_fderiv,
        d1.lineDeriv_eq_fderiv, d2.lineDeriv_eq_fderiv, (d1.hasFDerivAt.mul d2.hasFDerivAt).fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul]; ring
    have hL1_cd_cs := lineDeriv_testFunction_contDiff_cs φ_test ek
    have hi_a : Integrable (fun x ↦ u x * (ψ x * lineDeriv ℝ φ x ek)) (volume.restrict H) :=
      (integrable_mul_real_of_memLp hq hu (testFunction_memLp_q_conj
        (ψ.contDiff.continuous.mul hL1_cd_cs.1.continuous) hL1_cd_cs.2.mul_left)).1
    have hψd_c : Continuous (fun x ↦ lineDeriv ℝ (ψ : E → ℝ) x ek) := by
      rw [show (fun x ↦ lineDeriv ℝ (ψ : E → ℝ) x ek) = fun x ↦ fderiv ℝ (ψ : E → ℝ) x ek from
        funext fun x ↦ (ψ.contDiff.differentiable (by simp)).differentiableAt.lineDeriv_eq_fderiv]
      exact ((ContDiff.fderiv_right (m := (⊤ : ℕ∞)) ψ.contDiff (by simp)).clm_apply
        contDiff_const).continuous
    have hi_b : Integrable (fun x ↦ u x * (lineDeriv ℝ (ψ : E → ℝ) x ek * φ x))
        (volume.restrict H) :=
      (integrable_mul_real_of_memLp hq hu
        (testFunction_memLp_q_conj (hψd_c.mul hφ_cd.continuous) hφ_cs.mul_left)).1
    have hi_c : Integrable (fun x ↦ g x k * (ψ x * φ x)) (volume.restrict H) :=
      (integrable_mul_real_of_memLp hq ((EuclideanSpace.proj (𝕜 := ℝ) k).comp_memLp' hg)
        (testFunction_memLp_q_conj (ψ.contDiff.continuous.mul hφ_cd.continuous) hφ_cs.mul_left)).1
    have hL_ind : (∫ x : E, lineDeriv ℝ φ x ek • f₀ x) =
        ∫ x in H, u x * (ψ x * lineDeriv ℝ φ x ek) := by
      rw [show (fun x : E ↦ lineDeriv ℝ φ x ek • f₀ x) =
          H.indicator (fun x ↦ u x * (ψ x * lineDeriv ℝ φ x ek)) by
        ext x; by_cases hx : x ∈ H <;> simp [f₀, hx, smul_eq_mul]; ring]
      exact integral_indicator (measurableSet_coordHalfSpace i₀)
    have hR_ind : (∫ x : E, φ x • ⟪g₀ x, ek⟫_ℝ) =
        ∫ x in H, u x * (lineDeriv ℝ (ψ : E → ℝ) x ek * φ x) + g x k * (ψ x * φ x) := by
      rw [show (fun x : E ↦ φ x • ⟪g₀ x, ek⟫_ℝ) =
          H.indicator (fun x ↦ u x * (lineDeriv ℝ (ψ : E → ℝ) x ek * φ x) +
            g x k * (ψ x * φ x)) by
        ext x; by_cases hx : x ∈ H
        · simp only [g₀, Set.indicator_of_mem hx, smul_eq_mul, inner_add_left,
            real_inner_smul_left]
          have hgrad_ek : ⟪gradient (ψ : E → ℝ) x, ek⟫_ℝ = lineDeriv ℝ (ψ : E → ℝ) x ek := by
            rw [inner_gradient_left,
              (ψ.contDiff.differentiable (by simp)).differentiableAt.lineDeriv_eq_fderiv]
          rw [hgrad_ek, show ⟪g x, ek⟫_ℝ = g x k by simp [ek, EuclideanSpace.inner_single_right]]
          ring
        · simp [g₀, hx]]
      exact integral_indicator (measurableSet_coordHalfSpace i₀)
    have hsplit : (∫ x in H, u x * lineDeriv ℝ (ψφ : E → ℝ) x ek) =
        (∫ x in H, u x * (ψ x * lineDeriv ℝ φ x ek)) +
          ∫ x in H, u x * (lineDeriv ℝ (ψ : E → ℝ) x ek * φ x) := by
      rw [← integral_add hi_a hi_b]
      exact setIntegral_congr_fun (measurableSet_coordHalfSpace i₀) fun x _ ↦ by
        rw [hprod_d x]; ring
    rw [hL_ind, hR_ind, integral_add hi_b hi_c]; linarith [hibp_prod, hsplit]
  have hweak_f₀ : HasWeakFDerivOn volume ⊤ f₀ (fun x ↦ innerSL ℝ (g₀ x)) := by
    rw [TauCeti.hasWeakFDerivOn_iff]; intro v
    have hv_sum : v = ∑ k : Fin n, v k • EuclideanSpace.single k (1 : ℝ) := by
      ext j; simp [Finset.sum_apply, EuclideanSpace.single, Pi.single_apply]
    have hrec : ∀ s : Finset (Fin n), HasWeakLineDerivOn volume ⊤ f₀
        (fun x ↦ ⟪g₀ x, ∑ k ∈ s, v k • EuclideanSpace.single k (1 : ℝ)⟫_ℝ)
        (∑ k ∈ s, v k • EuclideanSpace.single k (1 : ℝ)) := by
      intro s; induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty, inner_zero_right]
        rw [TauCeti.hasWeakLineDerivOn_iff (hf₀_loc.locallyIntegrableOn (s := (⊤ : Opens E)))
          locallyIntegrableOn_zero]
        intro φ hφ_cd _ _
        simp [((hφ_cd.differentiable (by simp)).differentiableAt).lineDeriv_eq_fderiv]
      | @insert k s hks ih =>
        rw [Finset.sum_insert hks]
        have hu_k : LocallyIntegrable (fun x ↦ ⟪g₀ x, EuclideanSpace.single k (1 : ℝ)⟫_ℝ) volume :=
          (((innerSL ℝ (EuclideanSpace.single k (1 : ℝ))).comp_memLp' hg₀_m).locallyIntegrable
            hp1.out).congr (Eventually.of_forall fun x ↦ by
              simp [Function.comp_apply, real_inner_comm])
        have hu_s : LocallyIntegrable
            (fun x ↦ ⟪g₀ x, ∑ j ∈ s, v j • EuclideanSpace.single j (1 : ℝ)⟫_ℝ) volume :=
          (((innerSL ℝ (∑ j ∈ s, v j • EuclideanSpace.single j (1 : ℝ))).comp_memLp'
            hg₀_m).locallyIntegrable hp1.out).congr (Eventually.of_forall fun x ↦ by
              dsimp only [Function.comp_apply]; rw [innerSL_apply_apply, real_inner_comm])
        have hadd := hasWeakLineDerivOn_top_add_smul hf₀_loc hu_k hu_s (hweak_ek k) ih (v k) 1
        simp only [one_smul, one_mul] at hadd
        exact hadd.congr_ae_deriv (Eventually.of_forall fun x ↦ by
          simp [inner_add_right, real_inner_smul_right])
    have hfull := hrec Finset.univ; rw [← hv_sum] at hfull
    exact hfull.congr_ae_deriv (Eventually.of_forall fun x ↦ by
      simp [innerSL_apply_apply, real_inner_comm])
  have hfd_top : HasWeakFDerivOn volume ⊤ (hf₀_top.toLp f₀)
      (fun x ↦ innerSL ℝ (hg₀_top.toLp g₀ x)) := by
    refine (hweak_f₀.congr_ae hf₀_top.coeFn_toLp.symm).congr_ae_deriv ?_
    filter_upwards [hg₀_top.coeFn_toLp] with x hx; rw [hx]
  let w₀ : Wkp volume ⊤ p 1 := W1p.mk (hf₀_top.toLp f₀) (hg₀_top.toLp g₀) hfd_top
  obtain ⟨r, hr0, hrR, hr_sub⟩ :
      ∃ r : ℝ, 0 < r ∧ r < R ∧ tsupport (ψ : E → ℝ) ⊆ closedBall 0 r := by
    by_cases hne : (tsupport (ψ : E → ℝ)).Nonempty
    · obtain ⟨x₀, hx₀_mem, hx₀_max⟩ :=
        ψ.hasCompactSupport.exists_isMaxOn hne continuous_norm.continuousOn
      have hx₀_lt : ‖x₀‖ < R := mem_ball_zero_iff.mp (ψ.tsupport_subset hx₀_mem)
      refine ⟨(max ‖x₀‖ (R / 2) + R) / 2, by positivity,
        by linarith [max_lt hx₀_lt (half_lt_self hR)], fun x hx ↦ ?_⟩
      have hle : ‖x‖ ≤ ‖x₀‖ := hx₀_max hx
      rw [mem_closedBall, dist_zero_right]
      linarith [max_lt hx₀_lt (half_lt_self hR), le_max_left ‖x₀‖ (R / 2)]
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨R / 2, half_pos hR, half_lt_self hR, hne ▸ Set.empty_subset _⟩
  let K : Set E := closure H ∩ closedBall 0 r
  have hv1 : (Wkp.value 1 w₀ : E → ℝ) =ᵐ[volume.restrict ((⊤ : Opens E) : Set E)] f₀ := by
    rw [Wkp.value_one]; dsimp only [w₀]; rw [W1p.value_mk]; exact hf₀_top.coeFn_toLp
  have hvanK : ∀ᵐ x ∂volume.restrict ((⊤ : Opens E) : Set E), x ∉ K → Wkp.value 1 w₀ x = 0 := by
    filter_upwards [hv1] with x hx hxK; rw [hx]
    by_cases hxH : x ∈ H
    · have hx_not : x ∉ closedBall (0 : E) r := fun hc ↦ hxK ⟨subset_closure hxH, hc⟩
      simp [f₀, hxH, image_eq_zero_of_notMem_tsupport (fun hs ↦ hx_not (hr_sub hs))]
    · simp [f₀, hxH]
  let δ : ℝ := (R - r) / 4
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  let ε : ℕ → ℝ := fun m ↦ δ / ((m : ℝ) + 2)
  have hε_pos : ∀ m : ℕ, 0 < ε m := fun m ↦ by positivity
  let bump : ℕ → ContDiffBump (0 : E) := fun m ↦
    ⟨ε m / 2, ε m, half_pos (hε_pos m), half_lt_self (hε_pos m)⟩
  let hsh : ℕ → E := fun m ↦ (-2 * ε m) • EuclideanSpace.single i₀ (1 : ℝ)
  let φ_raw : ℕ → E → ℝ := fun m x ↦ Wkp.smoothField (bump m) (Wkp.value 1 w₀) (x + hsh m)
  have hφ_tsupp : ∀ m : ℕ, tsupport (φ_raw m) ⊆ H ∩ ball 0 R ∧ HasCompactSupport (φ_raw m) := by
    intro m
    let Cm : Set E := {y : E | ε m ≤ y i₀ ∧ ‖y‖ ≤ r + 3 * ε m}
    have hCm_closed : IsClosed Cm :=
      (isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i₀)).inter
        (isClosed_le continuous_norm continuous_const)
    have hCm_sub : Cm ⊆ H ∩ ball 0 R := fun y hy ↦ by
      refine ⟨lt_of_lt_of_le (hε_pos m) hy.1, ?_⟩
      rw [mem_ball_zero_iff]
      have hε_le : ε m ≤ δ := div_le_self hδ.le (by linarith)
      dsimp only [δ] at hε_le; linarith [hy.2]
    have hzero_outside : ∀ x ∉ Cm, φ_raw m x = 0 := fun x hxCm ↦ by
      apply Wkp.smoothField_eq_zero_of_notMem_add_closedBall (bump m) (Wkp.value 1 w₀) hvanK
      rintro ⟨k, hkK, z, hz_ball, hsum⟩
      have hk0 : 0 ≤ k i₀ := by have hcl := hkK.1; rw [closure_coordHalfSpace] at hcl; exact hcl
      have hkr : ‖k‖ ≤ r := by simpa [mem_closedBall, dist_zero_right] using hkK.2
      have hzε : ‖z‖ ≤ ε m := by simpa [mem_closedBall, dist_zero_right, bump] using hz_ball
      have hx_eq : x = k + z - hsh m := by dsimp only at hsum; rw [hsum]; abel
      apply hxCm; refine ⟨?_, ?_⟩
      · have hlo : -ε m ≤ z i₀ := (abs_le.mp ((PiLp.norm_apply_le z i₀).trans hzε)).1
        have hx_i₀ : x i₀ = k i₀ + z i₀ + 2 * ε m := by
          rw [hx_eq, PiLp.sub_apply, PiLp.add_apply]
          simp only [hsh, PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply, ite_true,
            smul_eq_mul, mul_one]; ring
        linarith
      · have hsh_norm : ‖hsh m‖ = 2 * ε m := by
          rw [norm_smul, Real.norm_eq_abs, abs_mul, show |(-2 : ℝ)| = 2 by norm_num,
            abs_of_pos (hε_pos m), EuclideanSpace.single, PiLp.norm_single, norm_one, mul_one]
        calc ‖x‖ = ‖k + z - hsh m‖ := by rw [hx_eq]
            _ ≤ ‖k + z‖ + ‖hsh m‖ := norm_sub_le _ _
            _ ≤ (‖k‖ + ‖z‖) + ‖hsh m‖ := by gcongr; exact norm_add_le _ _
            _ ≤ r + ε m + 2 * ε m := by linarith
            _ = r + 3 * ε m := by ring
    have hts : tsupport (φ_raw m) ⊆ Cm :=
      closure_minimal (fun x hx ↦ by_contra fun hnot ↦ hx (hzero_outside x hnot)) hCm_closed
    exact ⟨hts.trans hCm_sub, HasCompactSupport.of_support_subset_isCompact
      ((isCompact_closedBall (0 : E) (r + 3 * ε m)).of_isClosed_subset hCm_closed
        fun y hy ↦ by simpa [mem_closedBall, dist_zero_right] using hy.2)
      (fun x hx ↦ hts (subset_closure hx))⟩
  let φ : ℕ → 𝓓(coordHalfSpaceOpen i₀ ⊓ ⟨ball (0 : E) R, isOpen_ball⟩, ℝ) := fun m ↦
    ⟨φ_raw m, (Wkp.contDiff_smoothField (bump m) (Wkp.value 1 w₀)).comp
      (contDiff_id.add contDiff_const), (hφ_tsupp m).2, (hφ_tsupp m).1⟩
  have hb_rOut : Tendsto (fun m ↦ (bump m).rOut) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 2)) atTop (𝓝 0) := by
      refine (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr ?_
      intro m; dsimp only [Function.comp_def]; push_cast; ring
    simpa [bump, ε, div_eq_mul_inv] using h1.const_mul δ
  have hh_lim : Tendsto hsh atTop (𝓝 0) := by
    have h2 : Tendsto (fun m : ℕ ↦ -2 * ε m) atTop (𝓝 0) := by
      simpa using hb_rOut.const_mul (-2 : ℝ)
    simpa [hsh] using h2.smul_const (EuclideanSpace.single i₀ (1 : ℝ))
  refine ⟨φ, ?_, ?_⟩
  · have ht_full := eLpNorm_shifted_smoothField_tendsto_zero hp1.out hpne hf₀_m
      (Wkp.value 1 w₀) hv1 hb_rOut hh_lim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht_full
      (fun _ ↦ zero_le) fun m ↦ ?_
    calc eLpNorm (fun x ↦ ψ x * u x - (φ m : E → ℝ) x) p (volume.restrict (H ∩ ball 0 R))
        = eLpNorm (fun x ↦ f₀ x - φ_raw m x) p (volume.restrict (H ∩ ball 0 R)) := by
          refine eLpNorm_congr_ae ?_
          filter_upwards [ae_restrict_mem
            ((measurableSet_coordHalfSpace i₀).inter isOpen_ball.measurableSet)] with x hx
          dsimp only [φ, f₀, H]; rw [Set.indicator_of_mem hx.1]; rfl
      _ ≤ eLpNorm (fun x ↦ f₀ x - φ_raw m x) p volume :=
          eLpNorm_mono_measure _ Measure.restrict_le_self
  · have hg1 : (Wkp.iteratedGradient 0 w₀ : E → E) =ᵐ[volume.restrict ((⊤ : Opens E) : Set E)]
        g₀ := by
      rw [Wkp.iteratedGradient_zero]; dsimp only [w₀]; rw [W1p.gradient_mk]
      exact hg₀_top.coeFn_toLp
    have ht_full := eLpNorm_shifted_smoothField_tendsto_zero hp1.out hpne hg₀_m
      (Wkp.iteratedGradient 0 w₀) hg1 hb_rOut hh_lim
    have hgrad_raw (m : ℕ) (x : E) : gradient (φ_raw m) x =
        Wkp.smoothField (bump m) (Wkp.iteratedGradient 0 w₀) (x + hsh m) := by
      have hfd_shift : fderiv ℝ (φ_raw m) x =
          fderiv ℝ (Wkp.smoothField (bump m) (Wkp.value 1 w₀)) (x + hsh m) := by
        have hd1 : HasFDerivAt (fun y : E ↦ y + hsh m) (.id ℝ E) x := (hasFDerivAt_id x).add_const _
        have hd2 := ((Wkp.contDiff_smoothField (bump m) (Wkp.value 1 w₀)).differentiable
          (by simp) (x + hsh m)).hasFDerivAt
        change fderiv ℝ ((Wkp.smoothField (bump m) (Wkp.value 1 w₀)) ∘ (fun y ↦ y + hsh m)) x = _
        rw [(hd2.comp x hd1).fderiv, ContinuousLinearMap.comp_id]
      rw [gradient, hfd_shift]
      exact Wkp.gradient_smoothField w₀ (bump m) (x + hsh m) (Set.subset_univ _)
    have h_eq_norm (m : ℕ) : eLpNorm (fun x ↦ g₀ x - gradient (φ_raw m) x) p volume =
        eLpNorm (fun x ↦ g₀ x - Wkp.smoothField (bump m) (Wkp.iteratedGradient 0 w₀)
          (x + hsh m)) p volume :=
      eLpNorm_congr_ae (Eventually.of_forall fun x ↦ by dsimp only; rw [hgrad_raw])
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht_full
      (fun _ ↦ zero_le) fun m ↦ ?_
    calc eLpNorm (fun x ↦ (u x • gradient (ψ : E → ℝ) x + ψ x • g x) -
            gradient (φ m : E → ℝ) x) p (volume.restrict (H ∩ ball 0 R))
        = eLpNorm (fun x ↦ g₀ x - gradient (φ_raw m) x) p (volume.restrict (H ∩ ball 0 R)) := by
          refine eLpNorm_congr_ae ?_
          filter_upwards [ae_restrict_mem
            ((measurableSet_coordHalfSpace i₀).inter isOpen_ball.measurableSet)] with x hx
          dsimp only [φ, g₀, H]; rw [Set.indicator_of_mem hx.1]; rfl
      _ ≤ eLpNorm (fun x ↦ g₀ x - gradient (φ_raw m) x) p volume :=
          eLpNorm_mono_measure _ Measure.restrict_le_self
      _ = _ := h_eq_norm m

/-- Converse: zero Dirichlet trace on truncated half-balls `H_{i₀} ∩ B(0, R)` implies the
zero-extension integration-by-parts identity across `{x_{i₀} = 0}` for every direction `k`. -/
theorem ibp_of_exists_testFunction_truncBall_tendsto {n : ℕ} (i₀ k : Fin n) {q : ℝ} (hq : 1 < q)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hu : MemLp u (ENNReal.ofReal q) (volume.restrict (coordHalfSpace i₀)))
    (hg : MemLp g (ENNReal.ofReal q) (volume.restrict (coordHalfSpace i₀)))
    (htrace : ∀ {R : ℝ}, 0 < R →
      ∀ ψ : 𝓓(⟨ball (0 : EuclideanSpace ℝ (Fin n)) R, isOpen_ball⟩, ℝ),
        ∃ φ : ℕ →
          𝓓(coordHalfSpaceOpen i₀ ⊓ ⟨ball (0 : EuclideanSpace ℝ (Fin n)) R, isOpen_ball⟩, ℝ),
          Tendsto (fun m ↦ eLpNorm
            (fun x ↦ ψ x * u x - (φ m : EuclideanSpace ℝ (Fin n) → ℝ) x)
            (ENNReal.ofReal q) (volume.restrict (coordHalfSpace i₀ ∩ ball 0 R))) atTop (𝓝 0) ∧
          Tendsto (fun m ↦ eLpNorm
            (fun x ↦ (u x • gradient (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x + ψ x • g x) -
              gradient (φ m : EuclideanSpace ℝ (Fin n) → ℝ) x)
            (ENNReal.ofReal q) (volume.restrict (coordHalfSpace i₀ ∩ ball 0 R))) atTop (𝓝 0))
    (φ : 𝓓(⊤, ℝ)) :
    ∫ x in coordHalfSpace i₀,
        u x * lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (EuclideanSpace.single k 1) =
      -∫ x in coordHalfSpace i₀, g x k * φ x := by
  let E := EuclideanSpace ℝ (Fin n)
  let H := coordHalfSpace i₀
  let ek : E := EuclideanSpace.single k 1
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq.le
  obtain ⟨r, hr0, hsub_r⟩ : ∃ r : ℝ, 0 < r ∧ tsupport (φ : E → ℝ) ⊆ ball 0 r := by
    obtain ⟨M, hM⟩ := φ.hasCompactSupport.isBounded.subset_ball 0
    exact ⟨max M 1, by positivity, hM.trans (ball_subset_ball (le_max_left _ _))⟩
  let R : ℝ := r + 2
  have hR : 0 < R := by dsimp only [R]; linarith
  let b : ContDiffBump (0 : E) := ⟨r, r + 1, hr0, by linarith⟩
  let ψ : 𝓓(⟨ball (0 : E) R, isOpen_ball⟩, ℝ) :=
    ⟨b, b.contDiff, b.hasCompactSupport,
      b.tsupport_eq.symm ▸ closedBall_subset_ball (by dsimp only [R]; linarith)⟩
  obtain ⟨φm, hφm_v, hφm_g⟩ := htrace hR ψ
  let ΩR : Set E := H ∩ ball 0 R
  have hΩR_meas : MeasurableSet ΩR :=
    (measurableSet_coordHalfSpace i₀).inter isOpen_ball.measurableSet
  let μR : Measure E := volume.restrict ΩR
  have hibp_m (m : ℕ) : ∫ x in ΩR, (φm m : E → ℝ) x * lineDeriv ℝ (φ : E → ℝ) x ek =
      -∫ x in ΩR, gradient (φm m : E → ℝ) x k * φ x := by
    have : Fact (1 ≤ ENNReal.ofReal q) := ⟨hp1⟩
    let φtop : 𝓓(⊤, ℝ) :=
      ⟨(φm m : E → ℝ), (φm m).contDiff, (φm m).hasCompactSupport, subset_univ _⟩
    let w_m := W1p.ofTestFunctionₗ (volume : Measure E) ⊤ (ENNReal.ofReal q) φtop
    have hw_fd : HasWeakFDerivOn volume ⊤ (φtop : E → ℝ)
        (fun x ↦ innerSL ℝ (gradient (φtop : E → ℝ) x)) := by
      have hv_ae : (W1p.value w_m : E → ℝ) =ᵐ[volume.restrict ((⊤ : Opens E) : Set E)] φtop := by
        simpa only [Opens.coe_top, Measure.restrict_univ] using
          W1p.value_ofTestFunctionₗ_top_ae (mu := volume) (p := ENNReal.ofReal q) φtop
      have hg_ae : (W1p.gradient w_m : E → E) =ᵐ[volume.restrict ((⊤ : Opens E) : Set E)]
          gradient (φtop : E → ℝ) := by
        simpa only [Opens.coe_top, Measure.restrict_univ] using
          W1p.gradient_ofTestFunctionₗ_top_ae (mu := volume) (p := ENNReal.ofReal q) φtop
      refine ((W1p.hasWeakFDerivOn w_m).congr_ae hv_ae).congr_ae_deriv ?_
      filter_upwards [hg_ae] with x hx; rw [hx]
    have hg_loc : LocallyIntegrable (fun x ↦ innerSL ℝ (gradient (φtop : E → ℝ) x) ek) volume :=
      ((innerSL ℝ ek).continuous.comp (gradient_contDiff_cs φtop).1).locallyIntegrable.congr
        (Eventually.of_forall fun x ↦ by
          simp [Function.comp_apply, innerSL_apply_apply, real_inner_comm])
    have heq_w := (TauCeti.hasWeakLineDerivOn_iff
      (φtop.contDiff.continuous.locallyIntegrable.locallyIntegrableOn (s := (⊤ : Opens E)))
      (hg_loc.locallyIntegrableOn (s := (⊤ : Opens E)))).mp
      ((TauCeti.hasWeakFDerivOn_iff.mp hw_fd) ek)
      (φ : E → ℝ) φ.contDiff φ.hasCompactSupport (subset_univ _)
    have hts : tsupport (φtop : E → ℝ) ⊆ ΩR := (φm m).tsupport_subset
    have hL : (∫ x : E, lineDeriv ℝ (φ : E → ℝ) x ek • (φtop : E → ℝ) x) =
        ∫ x in ΩR, (φtop : E → ℝ) x * lineDeriv ℝ (φ : E → ℝ) x ek := by
      have h1 := setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) (s := ΩR)
        (f := fun x : E ↦ lineDeriv ℝ (φ : E → ℝ) x ek • (φtop : E → ℝ) x) fun x hx ↦ by
        simp [image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hts h))]
      rw [← h1]; exact setIntegral_congr_fun hΩR_meas fun x _ ↦ by rw [smul_eq_mul, mul_comm]
    have hR : (∫ x : E, φ x • innerSL ℝ (gradient (φtop : E → ℝ) x) ek) =
        ∫ x in ΩR, gradient (φtop : E → ℝ) x k * φ x := by
      have h1 := setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) (s := ΩR)
        (f := fun x : E ↦ φ x • innerSL ℝ (gradient (φtop : E → ℝ) x) ek) fun x hx ↦ by
        have hfd0 : fderiv ℝ (φtop : E → ℝ) x = 0 := by
          rw [(notMem_tsupport_iff_eventuallyEq.mp (fun h ↦ hx (hts h))).fderiv_eq]; simp
        have hg0 : gradient (φtop : E → ℝ) x = 0 := by rw [gradient, hfd0]; simp
        simp [hg0]
      rw [← h1]
      refine setIntegral_congr_fun hΩR_meas fun x _ ↦ ?_
      rw [smul_eq_mul, innerSL_apply_apply]; dsimp only [ek]
      rw [EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, one_mul, mul_comm]
    rw [hL, hR] at heq_w; exact heq_w
  have hb_on_supp : ∀ x ∈ tsupport (φ : E → ℝ), ψ x = 1 ∧ gradient (ψ : E → ℝ) x = 0 := by
    intro x hx; have hxb : x ∈ ball (0 : E) r := hsub_r hx
    refine ⟨b.one_of_mem_closedBall (ball_subset_closedBall hxb), ?_⟩
    have hev : (ψ : E → ℝ) =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
      Filter.Eventually.mono (isOpen_ball.mem_nhds hxb) fun y hy ↦
        b.one_of_mem_closedBall (ball_subset_closedBall hy)
    rw [gradient, hev.fderiv_eq, fderiv_const_apply]; simp
  have hLHS_eq : (∫ x in H, u x * lineDeriv ℝ (φ : E → ℝ) x ek) =
      ∫ x in ΩR, (ψ x * u x) * lineDeriv ℝ (φ : E → ℝ) x ek := by
    rw [← integral_indicator (measurableSet_coordHalfSpace i₀), ← integral_indicator hΩR_meas]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hxφ : x ∈ tsupport (φ : E → ℝ)
    · have hxB : x ∈ ball (0 : E) R := ball_subset_ball (by dsimp only [R]; linarith) (hsub_r hxφ)
      by_cases hxH : x ∈ H
      · rw [Set.indicator_of_mem (show x ∈ coordHalfSpace i₀ from hxH),
          Set.indicator_of_mem (Set.mem_inter hxH hxB), (hb_on_supp x hxφ).1, one_mul]
      · rw [Set.indicator_of_notMem (show x ∉ coordHalfSpace i₀ from hxH),
          Set.indicator_of_notMem (fun h : x ∈ ΩR ↦ hxH h.1)]
    · have hfd0 : fderiv ℝ (φ : E → ℝ) x = 0 := by
        rw [(notMem_tsupport_iff_eventuallyEq.mp hxφ).fderiv_eq]; simp
      have hld0 : lineDeriv ℝ (φ : E → ℝ) x ek = 0 := by
        rw [(φ.contDiff.differentiable (by simp)).differentiableAt.lineDeriv_eq_fderiv, hfd0]; simp
      by_cases hxH : x ∈ H <;> by_cases hxB : x ∈ ball 0 R <;> simp [ΩR, hxH, hxB, hld0]
  have hRHS_eq : (∫ x in H, g x k * φ x) =
      ∫ x in ΩR, (u x • gradient (ψ : E → ℝ) x + ψ x • g x) k * φ x := by
    rw [← integral_indicator (measurableSet_coordHalfSpace i₀), ← integral_indicator hΩR_meas]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hxφ : x ∈ tsupport (φ : E → ℝ)
    · have hxB : x ∈ ball (0 : E) R := ball_subset_ball (by dsimp only [R]; linarith) (hsub_r hxφ)
      by_cases hxH : x ∈ H
      · rw [Set.indicator_of_mem (show x ∈ coordHalfSpace i₀ from hxH),
          Set.indicator_of_mem (Set.mem_inter hxH hxB), (hb_on_supp x hxφ).1,
          (hb_on_supp x hxφ).2]; simp
      · rw [Set.indicator_of_notMem (show x ∉ coordHalfSpace i₀ from hxH),
          Set.indicator_of_notMem (fun h : x ∈ ΩR ↦ hxH h.1)]
    · have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hxφ
      by_cases hxH : x ∈ H <;> by_cases hxB : x ∈ ball 0 R <;> simp [ΩR, hxH, hxB, h0]
  have hres : μR ≤ volume.restrict H := Measure.restrict_mono Set.inter_subset_left le_rfl
  obtain ⟨Mψ, hMψ⟩ := ψ.hasCompactSupport.exists_bound_of_continuous ψ.contDiff.continuous
  let Lgrad := (InnerProductSpace.toDual ℝ E).symm
  have hψg_cd : ContDiff ℝ (⊤ : ℕ∞) (gradient (ψ : E → ℝ)) :=
    contDiff_gradient_of_contDiff ψ.contDiff
  obtain ⟨Mg, hMg⟩ := ((ψ.hasCompactSupport.fderiv ℝ).comp_left
    (map_zero Lgrad)).exists_bound_of_continuous hψg_cd.continuous
  have hψu_m : MemLp (fun x ↦ ψ x * u x) (ENNReal.ofReal q) μR :=
    memLp_smul_real_bounded ψ.contDiff.continuous.aestronglyMeasurable
      (fun x ↦ by simpa [Real.norm_eq_abs] using hMψ x) (hu.mono_measure hres)
  have hψgk_m : MemLp (fun x ↦ (u x • gradient (ψ : E → ℝ) x + ψ x • g x) k)
      (ENNReal.ofReal q) μR :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).comp_memLp'
      ((memLp_scalar_smul_vec_bounded (hu.mono_measure hres)
        hψg_cd.continuous.aestronglyMeasurable hMg).add
        (memLp_smul_real_bounded ψ.contDiff.continuous.aestronglyMeasurable
          (fun x ↦ by simpa [Real.norm_eq_abs] using hMψ x) (hg.mono_measure hres)))
  have hφm_m (m : ℕ) : MemLp (φm m : E → ℝ) (ENNReal.ofReal q) μR :=
    ((φm m).contDiff.continuous.memLp_of_hasCompactSupport (φm m).hasCompactSupport).restrict ΩR
  have hdφm_m (m : ℕ) : MemLp (fun x ↦ gradient (φm m : E → ℝ) x k) (ENNReal.ofReal q) μR :=
    let hgc := gradient_contDiff_cs
      ⟨(φm m : E → ℝ), (φm m).contDiff, (φm m).hasCompactSupport, subset_univ _⟩
    ((EuclideanSpace.proj (𝕜 := ℝ) k).comp_memLp'
      (hgc.1.memLp_of_hasCompactSupport hgc.2 |>.restrict ΩR))
  have hld_φ_cd_cs := lineDeriv_testFunction_contDiff_cs φ ek
  have hld_φ_m : MemLp (fun x ↦ lineDeriv ℝ (φ : E → ℝ) x ek) (ENNReal.ofReal (q / (q - 1))) μR :=
    testFunction_memLp_q_conj hld_φ_cd_cs.1.continuous hld_φ_cd_cs.2
  have hφ_m : MemLp (φ : E → ℝ) (ENNReal.ofReal (q / (q - 1))) μR :=
    testFunction_memLp_q_conj φ.contDiff.continuous φ.hasCompactSupport
  have hlim1 : Tendsto (fun m ↦ ∫ x in ΩR, (φm m : E → ℝ) x * lineDeriv ℝ (φ : E → ℝ) x ek)
      atTop (𝓝 (∫ x in ΩR, (ψ x * u x) * lineDeriv ℝ (φ : E → ℝ) x ek)) := by
    refine tendsto_integral_mul_of_eLpNorm_tendsto hq hφm_m hψu_m hld_φ_m (hφm_v.congr fun m ↦ ?_)
    rw [show (fun x ↦ ψ x * u x - (φm m : E → ℝ) x) =
        -(fun x ↦ (φm m : E → ℝ) x - ψ x * u x) by ext x; simp, eLpNorm_neg]
  have hlim2 : Tendsto (fun m ↦ -∫ x in ΩR, gradient (φm m : E → ℝ) x k * φ x)
      atTop (𝓝 (-∫ x in ΩR, (u x • gradient (ψ : E → ℝ) x + ψ x • g x) k * φ x)) := by
    have hgk_tend : Tendsto (fun m ↦ eLpNorm
        (fun x ↦ gradient (φm m : E → ℝ) x k - (u x • gradient (ψ : E → ℝ) x + ψ x • g x) k)
        (ENNReal.ofReal q) μR) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hφm_g
        (fun _ ↦ zero_le) fun m ↦ ?_
      rw [show (fun x ↦ gradient (φm m : E → ℝ) x k -
            (u x • gradient (ψ : E → ℝ) x + ψ x • g x) k) =
          -(fun x ↦ (u x • gradient (ψ : E → ℝ) x + ψ x • g x) k -
            gradient (φm m : E → ℝ) x k) by ext x; simp, eLpNorm_neg]
      exact eLpNorm_mono_ae ((hψgk_m.sub (hdφm_m m)).aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by rw [← PiLp.sub_apply]; exact PiLp.norm_apply_le _ k)
    exact (tendsto_integral_mul_of_eLpNorm_tendsto hq hdφm_m hψgk_m hφ_m hgk_tend).neg
  rw [hLHS_eq, hRHS_eq]
  exact tendsto_nhds_unique hlim1 (by simpa only [← hibp_m] using hlim2)

end ZeroTraceEquivalence

section NonVacuity

/-- Unconditional non-vacuity witness for `PaperLib.Sobolev.coordHalfSpace_ibp` and
`PaperLib.Sobolev.coordHalfSpace_div_duality`. -/
example : ∃ u : EuclideanSpace ℝ (Fin 1) → ℝ,
    MemLp u (ENNReal.ofReal 2) (volume.restrict (coordHalfSpace (0 : Fin 1))) ∧
    HasWeakFDerivOn volume (coordHalfSpaceOpen (0 : Fin 1)) u (fun _ ↦ 0) :=
  ⟨fun _ ↦ 0, MemLp.zero, by
    rw [TauCeti.hasWeakFDerivOn_iff]
    intro v
    simp only [zero_apply]
    rw [TauCeti.hasWeakLineDerivOn_iff locallyIntegrableOn_zero locallyIntegrableOn_zero]
    intro φ hφ_cd _ _
    simp [((hφ_cd.differentiable (by simp)).differentiableAt).lineDeriv_eq_fderiv]⟩

end NonVacuity

end PaperLib.Sobolev
