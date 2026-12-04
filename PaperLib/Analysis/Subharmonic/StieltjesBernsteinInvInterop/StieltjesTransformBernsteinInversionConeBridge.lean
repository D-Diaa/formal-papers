/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.CompletelyMonotone.Stieltjes.Inversion
public import PaperLib.Analysis.Convex.LogConcave
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Convex Cone Closure, Curvature Subharmonicity, and Inversion Bridge for Stieltjes Transforms

This module establishes the interoperability bridge connecting Stieltjes representations
(`TauCeti.RepresentsStieltjes`), Stieltjes--Bernstein transforms
(`TauCeti.stieltjesBernsteinTransform`), logarithmic convexity and concavity
(`Convex.LogConvexOn`, `Convex.LogConcaveOn`), one-dimensional subharmonicity
(`TauCeti.SubharmonicOn`), and Stieltjes measure inversion
(`MeasureTheory.Measure.stieltjesInversion`).

All results are established in `Mathlib`, `TauCeti`, and `PaperLib` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* **Weight API and convex cone closure**: `stieltjesWeight_zero`, `stieltjesWeight_pos`,
  `stieltjesWeight_nonneg`, `stieltjesWeight_le_one`, `stieltjesWeight_antitone`,
  `representsStieltjes_zero`, `representsStieltjes_convexCone_closure`,
  `representsStieltjes_finset_conicalSum`, `isStieltjesFunction_convexCone_closure`,
  `isCompleteBernsteinFunction_convexCone_closure`,
  `representsStieltjes_eq_stieltjesBernsteinTransform_div`, and
  `representsStieltjes_stieltjesBernsteinTransform_div`.
* **Derivative calculus and Cauchy--Schwarz curvature**: `representsStieltjes_contDiffOn`,
  `representsStieltjes_hasDerivAt`, `representsStieltjes_deriv_eq`,
  `representsStieltjes_hasDerivAt_deriv`, `representsStieltjes_iteratedDeriv_two_eq`,
  `integral_inv_add_sq_le_mul`, `representsStieltjes_two_mul_deriv_sq_le`, and
  `representsStieltjes_deriv_sq_le_mul_iteratedDeriv_two`.
* **Logarithmic convexity and subharmonicity**: `representsStieltjes_logConvexOn` (unconditional via
  an additive shift `f + ε` and `Convex.logConvexOn_of_tendsto`), `isStieltjesFunction_logConvexOn`,
  `representsStieltjes_pos_of_ne_zero`, `representsStieltjes_pos_of_data_ne_zero`,
  `representsStieltjes_convexOn_log`, `representsStieltjes_laplacian_log_nonneg`,
  `representsStieltjes_log_subharmonicOn`, and `isStieltjesFunction_log_subharmonicOn`.
* **Stieltjes--Bernstein transforms**: `stieltjesBernsteinTransform_contDiffOn`,
  `stieltjesBernsteinTransform_iteratedDeriv_two_eq`,
  `stieltjesBernsteinTransform_secondDeriv_nonpos`, `stieltjesBernsteinTransform_logConvex_nonneg`
  (showing that `t ↦ stieltjesBernsteinTransform μ a b t / t` is log-convex on `(0, ∞)` and the
  transform is nonnegative on `[0, ∞)`), `stieltjesBernsteinTransform_logConcaveOn`,
  `stieltjesBernsteinTransform_inv_logConvexOn`,
  `stieltjesBernsteinTransform_laplacian_neg_log_nonneg`, and
  `stieltjesBernsteinTransform_neg_log_subharmonicOn`.
* **Inversion idempotence and reciprocity**: `compl_singleton_zero_eq_Ioi_nnreal`,
  `stieltjesInversion_idempotent_onIoi_simp`, `stieltjesInversion_restrict_Ioi`,
  `representsStieltjes_dualInversion_reciprocity`,
  `stieltjesBernsteinTransform_dualInversion_eq_mul_comp_inv`,
  `stieltjesBernsteinTransform_stieltjesInversion_stieltjesInversion`,
  `stieltjesBernsteinTransform_stieltjesInversion_stieltjesInversion_eq_restrict`,
  `representsCompleteBernstein_dualInversion`, and
  `representsCompleteBernstein_dualInversion_iff`.
* **Non-vacuity and sharpness witnesses**: `stieltjesCone_dirac_subharmonic_witness`,
  `stieltjesInversion_atom_zero_sharpness_witness`, and
  `stieltjesBernsteinTransform_not_logConvexOn_witness`.
-/

public section

noncomputable section

namespace Analysis.StieltjesDaniellInterop

open Filter Laplacian MeasureTheory Set Topology
open scoped ContDiff ENNReal NNReal

/-! ### 1. Stieltjes Weight Bounds and Convex Cone Closure -/

section ConeClosure

/-- The standard Stieltjes weight `(1 + x)⁻¹` evaluates to `1` at `x = 0`. -/
theorem stieltjesWeight_zero : TauCeti.stieltjesWeight 0 = 1 := by
  simp [TauCeti.stieltjesWeight_apply]

/-- The standard Stieltjes weight `(1 + x)⁻¹` is strictly positive for all `x : ℝ≥0`. -/
theorem stieltjesWeight_pos (x : ℝ≥0) : 0 < TauCeti.stieltjesWeight x := by
  rw [TauCeti.stieltjesWeight_apply]
  positivity

/-- The standard Stieltjes weight `(1 + x)⁻¹` is nonnegative for all `x : ℝ≥0`. -/
theorem stieltjesWeight_nonneg (x : ℝ≥0) : 0 ≤ TauCeti.stieltjesWeight x :=
  (stieltjesWeight_pos x).le

/-- The standard Stieltjes weight `(1 + x)⁻¹` is at most `1` on `ℝ≥0`. -/
theorem stieltjesWeight_le_one (x : ℝ≥0) : TauCeti.stieltjesWeight x ≤ 1 := by
  rw [TauCeti.stieltjesWeight_apply]
  exact inv_le_one_of_one_le₀ (by linarith [x.coe_nonneg])

/-- The standard Stieltjes weight is antitone on `ℝ≥0`. -/
theorem stieltjesWeight_antitone : Antitone TauCeti.stieltjesWeight := by
  intro x y hxy
  rw [TauCeti.stieltjesWeight_apply, TauCeti.stieltjesWeight_apply]
  exact (inv_le_inv₀ (by positivity) (by positivity)).mpr (add_le_add_right (mod_cast hxy) 1)

/-- The zero measure and zero coefficients represent the zero Stieltjes function. -/
theorem representsStieltjes_zero :
    TauCeti.RepresentsStieltjes (0 : Measure ℝ≥0) 0 0 (fun _ : ℝ ↦ 0) :=
  TauCeti.representsStieltjes_iff.mpr ⟨by simp, integrable_zero_measure, fun _ _ ↦ by simp⟩

/-- Binary conical combinations preserve Stieltjes representations with explicit scaling and
addition of the representing measures and boundary coefficients. -/
theorem representsStieltjes_convexCone_closure
    {μ ν : Measure ℝ≥0} {a b c d : ℝ≥0} {f g : ℝ → ℝ}
    (hf : TauCeti.RepresentsStieltjes μ a b f)
    (hg : TauCeti.RepresentsStieltjes ν c d g)
    {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    TauCeti.RepresentsStieltjes
      (ENNReal.ofReal r • μ + ENNReal.ofReal s • ν)
      (r.toNNReal * a + s.toNNReal * c)
      (r.toNNReal * b + s.toNNReal * d)
      (r • f + s • g) :=
  (hf.smul hr).add (hg.smul hs)

/-- Finite nonnegative linear combinations preserve Stieltjes representations explicitly on
representing measures and coefficients. -/
theorem representsStieltjes_finset_conicalSum
    {ι : Type*} (s : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (μ : ι → Measure ℝ≥0) (a b : ι → ℝ≥0) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, TauCeti.RepresentsStieltjes (μ i) (a i) (b i) (f i)) :
    TauCeti.RepresentsStieltjes
      (∑ i ∈ s, ENNReal.ofReal (w i) • μ i)
      (∑ i ∈ s, (w i).toNNReal * a i)
      (∑ i ∈ s, (w i).toNNReal * b i)
      (fun t : ℝ ↦ ∑ i ∈ s, w i * f i t) := by
  induction s using Finset.cons_induction with
  | empty =>
      simpa using representsStieltjes_zero
  | cons i s hi ih =>
      have hwi : 0 ≤ w i := hw i (Finset.mem_cons_self i s)
      have hws : ∀ j ∈ s, 0 ≤ w j := fun j hj ↦ hw j (Finset.mem_cons_of_mem hj)
      have hfi : TauCeti.RepresentsStieltjes (μ i) (a i) (b i) (f i) :=
        hf i (Finset.mem_cons_self i s)
      have hfs : ∀ j ∈ s, TauCeti.RepresentsStieltjes (μ j) (a j) (b j) (f j) :=
        fun j hj ↦ hf j (Finset.mem_cons_of_mem hj)
      have hcomb := (hfi.smul hwi).add (ih hws hfs)
      rw [Finset.sum_cons, Finset.sum_cons, Finset.sum_cons]
      refine hcomb.congr ?_
      intro t _
      simp [Finset.sum_cons, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

/-- Binary conical combinations of Stieltjes functions are Stieltjes functions. -/
theorem isStieltjesFunction_convexCone_closure
    {f g : ℝ → ℝ} (hf : TauCeti.IsStieltjesFunction f)
    (hg : TauCeti.IsStieltjesFunction g) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    TauCeti.IsStieltjesFunction (r • f + s • g) :=
  (hf.smul hr).add (hg.smul hs)

/-- Binary conical combinations of complete Bernstein functions are complete Bernstein functions. -/
theorem isCompleteBernsteinFunction_convexCone_closure
    {f g : ℝ → ℝ} (hf : TauCeti.IsCompleteBernsteinFunction f)
    (hg : TauCeti.IsCompleteBernsteinFunction g) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    TauCeti.IsCompleteBernsteinFunction (r • f + s • g) :=
  (hf.smul hr).add (hg.smul hs)

/-- A represented Stieltjes function agrees on `(0, ∞)` with the quotient of its associated
Stieltjes--Bernstein transform by the parameter. -/
theorem representsStieltjes_eq_stieltjesBernsteinTransform_div
    {μ : Measure ℝ≥0} {a b : ℝ≥0} {f : ℝ → ℝ}
    (h : TauCeti.RepresentsStieltjes μ a b f) {t : ℝ} (ht : 0 < t) :
    f t = TauCeti.stieltjesBernsteinTransform μ a b t / t := by
  rw [h.stieltjesBernsteinTransform_eq_mul ht, mul_div_cancel_left₀ _ ht.ne']

/-- Dividing the Stieltjes--Bernstein transform of normalized, weight-integrable data by its
parameter yields a function represented by the same Stieltjes data. -/
theorem representsStieltjes_stieltjesBernsteinTransform_div
    {μ : Measure ℝ≥0} {a b : ℝ≥0} (hzero : μ {0} = 0)
    (hμ : Integrable TauCeti.stieltjesWeight μ) :
    TauCeti.RepresentsStieltjes μ a b
      (fun t : ℝ ↦ TauCeti.stieltjesBernsteinTransform μ a b t / t) :=
  (TauCeti.representsCompleteBernstein_stieltjesBernsteinTransform
    hzero hμ).representsStieltjes_div

end ConeClosure

/-! ### 2. Derivative Calculus, Cauchy--Schwarz Curvature, and Subharmonicity -/

section DerivativeAndSubharmonic

/-- Every represented Stieltjes function is smooth (`C^∞`) on `(0, ∞)`. -/
theorem representsStieltjes_contDiffOn
    {μ : Measure ℝ≥0} {a b : ℝ≥0} {f : ℝ → ℝ}
    (h : TauCeti.RepresentsStieltjes μ a b f) :
    ContDiffOn ℝ ∞ f (Ioi 0) :=
  h.isCompletelyMonotoneOnIoi.contDiffOn

private lemma hasDerivAt_div_const_add {a b : ℝ} {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u : ℝ ↦ a / u + b) (-a / t ^ 2) t := by
  have hinv : HasDerivAt (fun u : ℝ ↦ a * u⁻¹ + b) (a * (-(t ^ 2)⁻¹)) t :=
    ((hasDerivAt_inv ht.ne').const_mul a).add_const b
  refine (hinv.congr_of_eventuallyEq ?_).congr_deriv ?_
  · exact Filter.Eventually.of_forall fun u ↦ by simp [div_eq_mul_inv]
  · ring

private lemma hasDerivAt_neg_div_sq {a : ℝ} {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u : ℝ ↦ -a / u ^ 2) (2 * a / t ^ 3) t := by
  have hpow : HasDerivAt (fun u : ℝ ↦ -a * (u ^ 2)⁻¹)
      (-a * (-(2 * t ^ 1) / (t ^ 2) ^ 2)) t :=
    ((hasDerivAt_pow 2 t).inv (pow_ne_zero 2 ht.ne')).const_mul (-a)
  refine (hpow.congr_of_eventuallyEq ?_).congr_deriv ?_
  · exact Filter.Eventually.of_forall fun u ↦ by simp [div_eq_mul_inv]
  · field_simp [ht.ne']

private lemma representsStieltjes_hasDerivAt_integral
    {μ : Measure ℝ≥0} (hμ : Integrable TauCeti.stieltjesWeight μ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u : ℝ ↦ ∫ x : ℝ≥0, (u + (x : ℝ))⁻¹ ∂μ)
      (-∫ x : ℝ≥0, (t + (x : ℝ)) ^ (-2 : ℤ) ∂μ) t := by
  have hcd : ContDiffOn ℝ ∞ (fun u : ℝ ↦ ∫ x : ℝ≥0, (u + (x : ℝ))⁻¹ ∂μ) (Ioi 0) :=
    (TauCeti.isCompletelyMonotoneOnIoi_integral_inv_add hμ).contDiffOn
  have hdiff : DifferentiableAt ℝ (fun u : ℝ ↦ ∫ x : ℝ≥0, (u + (x : ℝ))⁻¹ ∂μ) t :=
    (hcd.differentiableOn (by simp)).differentiableAt (isOpen_Ioi.mem_nhds ht)
  have hiter := TauCeti.iteratedDeriv_integral_inv_add hμ 1 ht
  rw [iteratedDeriv_one] at hiter
  refine hdiff.hasDerivAt.congr_deriv ?_
  rw [hiter]
  simp

private lemma representsStieltjes_hasDerivAt_deriv_integral
    {μ : Measure ℝ≥0} (hμ : Integrable TauCeti.stieltjesWeight μ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (deriv fun u : ℝ ↦ ∫ x : ℝ≥0, (u + (x : ℝ))⁻¹ ∂μ)
      (2 * ∫ x : ℝ≥0, (t + (x : ℝ)) ^ (-3 : ℤ) ∂μ) t := by
  have hcd : ContDiffOn ℝ ∞ (fun u : ℝ ↦ ∫ x : ℝ≥0, (u + (x : ℝ))⁻¹ ∂μ) (Ioi 0) :=
    (TauCeti.isCompletelyMonotoneOnIoi_integral_inv_add hμ).contDiffOn
  have hcdDeriv :
      ContDiffOn ℝ ∞ (deriv fun u : ℝ ↦ ∫ x : ℝ≥0, (u + (x : ℝ))⁻¹ ∂μ) (Ioi 0) :=
    ((contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi).mp hcd).2
  have hdiff2 : DifferentiableAt ℝ (deriv fun u : ℝ ↦ ∫ x : ℝ≥0, (u + (x : ℝ))⁻¹ ∂μ) t :=
    (hcdDeriv.differentiableOn (by simp)).differentiableAt (isOpen_Ioi.mem_nhds ht)
  have hiter := TauCeti.iteratedDeriv_integral_inv_add hμ 2 ht
  rw [iteratedDeriv_succ, iteratedDeriv_one] at hiter
  refine hdiff2.hasDerivAt.congr_deriv ?_
  rw [hiter]
  norm_num

/-- Explicit first-derivative `HasDerivAt` formula for a represented Stieltjes function on
`(0, ∞)`. -/
theorem representsStieltjes_hasDerivAt
    {μ : Measure ℝ≥0} {a b : ℝ≥0} {f : ℝ → ℝ}
    (h : TauCeti.RepresentsStieltjes μ a b f) {t : ℝ} (ht : 0 < t) :
    HasDerivAt f (-(a : ℝ) / t ^ 2 - ∫ x : ℝ≥0, (t + (x : ℝ)) ^ (-2 : ℤ) ∂μ) t := by
  have hlin := hasDerivAt_div_const_add (a := (a : ℝ)) (b := (b : ℝ)) ht
  have hint := representsStieltjes_hasDerivAt_integral h.integrable_weight ht
  have hsum := hlin.add hint
  refine (hsum.congr_of_eventuallyEq ?_).congr_deriv (by ring)
  filter_upwards [isOpen_Ioi.mem_nhds ht] with u hu
  exact h.eq_div_add_add_integral_inv_add hu

/-- Explicit formula for `deriv f t` at a positive parameter `t`. -/
theorem representsStieltjes_deriv_eq
    {μ : Measure ℝ≥0} {a b : ℝ≥0} {f : ℝ → ℝ}
    (h : TauCeti.RepresentsStieltjes μ a b f) {t : ℝ} (ht : 0 < t) :
    deriv f t = -(a : ℝ) / t ^ 2 - ∫ x : ℝ≥0, (t + (x : ℝ)) ^ (-2 : ℤ) ∂μ :=
  (representsStieltjes_hasDerivAt h ht).deriv

/-- Explicit second-derivative `HasDerivAt (deriv f)` formula for a represented Stieltjes function
on `(0, ∞)`. -/
theorem representsStieltjes_hasDerivAt_deriv
    {μ : Measure ℝ≥0} {a b : ℝ≥0} {f : ℝ → ℝ}
    (h : TauCeti.RepresentsStieltjes μ a b f) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (deriv f)
      (2 * (a : ℝ) / t ^ 3 + 2 * ∫ x : ℝ≥0, (t + (x : ℝ)) ^ (-3 : ℤ) ∂μ) t := by
  have hint2 := representsStieltjes_hasDerivAt_deriv_integral h.integrable_weight ht
  have h1 : HasDerivAt (fun u : ℝ ↦ -(a : ℝ) / u ^ 2) (2 * (a : ℝ) / t ^ 3) t :=
    hasDerivAt_neg_div_sq ht
  have hsum := h1.add hint2
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds ht] with u hu
  rw [representsStieltjes_deriv_eq h hu]
  have huInt := (representsStieltjes_hasDerivAt_integral h.integrable_weight hu).deriv
  simp only [Pi.add_apply]
  linarith

/-- Explicit formula for `iteratedDeriv 2 f t` at a positive parameter `t`. -/
theorem representsStieltjes_iteratedDeriv_two_eq
    {μ : Measure ℝ≥0} {a b : ℝ≥0} {f : ℝ → ℝ}
    (h : TauCeti.RepresentsStieltjes μ a b f) {t : ℝ} (ht : 0 < t) :
    iteratedDeriv 2 f t =
      2 * (a : ℝ) / t ^ 3 + 2 * ∫ x : ℝ≥0, (t + (x : ℝ)) ^ (-3 : ℤ) ∂μ := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (representsStieltjes_hasDerivAt_deriv h ht).deriv

/-- **Cauchy--Schwarz inequality for Stieltjes kernels.** For every measure `μ` satisfying the
Stieltjes weight condition and every `t > 0`,
`(∫ x, (t + x) ^ (-2 : ℤ) ∂μ) ^ 2 ≤ (∫ x, (t + x)⁻¹ ∂μ) * (∫ x, (t + x) ^ (-3 : ℤ) ∂μ)`. -/
theorem integral_inv_add_sq_le_mul {μ : Measure ℝ≥0}
    (hμ : Integrable TauCeti.stieltjesWeight μ) {t : ℝ} (ht : 0 < t) :
    (∫ x : ℝ≥0, (t + (x : ℝ)) ^ (-2 : ℤ) ∂μ) ^ 2 ≤
      (∫ x : ℝ≥0, (t + (x : ℝ))⁻¹ ∂μ) *
        (∫ x : ℝ≥0, (t + (x : ℝ)) ^ (-3 : ℤ) ∂μ) := by
  let I₁ := ∫ x : ℝ≥0, (t + (x : ℝ))⁻¹ ∂μ
  let I₂ := ∫ x : ℝ≥0, (t + (x : ℝ)) ^ (-2 : ℤ) ∂μ
  let I₃ := ∫ x : ℝ≥0, (t + (x : ℝ)) ^ (-3 : ℤ) ∂μ
  have hint1 : Integrable (fun x : ℝ≥0 ↦ (t + (x : ℝ))⁻¹) μ :=
    TauCeti.integrable_inv_add hμ ht
  have hint2 : Integrable (fun x : ℝ≥0 ↦ (t + (x : ℝ)) ^ (-2 : ℤ)) μ := by
    simpa only [show (-1 - (1 : ℕ) : ℤ) = -2 by norm_num] using
      TauCeti.integrable_zpow_neg_one_sub_add hμ 1 ht
  have hint3 : Integrable (fun x : ℝ≥0 ↦ (t + (x : ℝ)) ^ (-3 : ℤ)) μ := by
    simpa only [show (-1 - (2 : ℕ) : ℤ) = -3 by norm_num] using
      TauCeti.integrable_zpow_neg_one_sub_add hμ 2 ht
  have hquad : ∀ c : ℝ, 0 ≤ c ^ 2 * I₁ - 2 * c * I₂ + I₃ := by
    intro c
    have hnonneg : ∀ x : ℝ≥0,
        0 ≤ c ^ 2 * (t + (x : ℝ))⁻¹ - 2 * c * (t + (x : ℝ)) ^ (-2 : ℤ) +
          (t + (x : ℝ)) ^ (-3 : ℤ) := by
      intro x
      have hpos : 0 < t + (x : ℝ) := add_pos_of_pos_of_nonneg ht x.coe_nonneg
      have hid : c ^ 2 * (t + (x : ℝ))⁻¹ - 2 * c * (t + (x : ℝ)) ^ (-2 : ℤ) +
          (t + (x : ℝ)) ^ (-3 : ℤ) =
          (c - (t + (x : ℝ))⁻¹) ^ 2 * (t + (x : ℝ))⁻¹ := by
        have hne : t + (x : ℝ) ≠ 0 := hpos.ne'
        simp only [zpow_neg, show (2 : ℤ) = (2 : ℕ) by rfl,
          show (3 : ℤ) = (3 : ℕ) by rfl, zpow_natCast]
        field_simp [hne]
        ring
      rw [hid]
      exact mul_nonneg (sq_nonneg _) (inv_nonneg.mpr hpos.le)
    have hInt : 0 ≤ ∫ x : ℝ≥0,
        (c ^ 2 * (t + (x : ℝ))⁻¹ - 2 * c * (t + (x : ℝ)) ^ (-2 : ℤ) +
          (t + (x : ℝ)) ^ (-3 : ℤ)) ∂μ :=
      integral_nonneg hnonneg
    have h12 : Integrable
        (fun x : ℝ≥0 ↦ c ^ 2 * (t + (x : ℝ))⁻¹ - 2 * c * (t + (x : ℝ)) ^ (-2 : ℤ)) μ :=
      (hint1.const_mul (c ^ 2)).sub (hint2.const_mul (2 * c))
    rw [integral_add h12 hint3, integral_sub (hint1.const_mul (c ^ 2)) (hint2.const_mul (2 * c)),
      integral_const_mul, integral_const_mul] at hInt
    exact hInt
  have hI1 : 0 ≤ I₁ := integral_nonneg fun x ↦ by positivity
  have hI2 : 0 ≤ I₂ := integral_nonneg fun x ↦ zpow_nonneg (by linarith [x.coe_nonneg]) _
  change I₂ ^ 2 ≤ I₁ * I₃
  rcases hI1.eq_or_lt with hI1_zero | hI1_pos
  · have hI2_zero : I₂ = 0 := by
      by_contra hne
      have hpos2 : 0 < I₂ := lt_of_le_of_ne hI2 (Ne.symm hne)
      have hbad := hquad ((I₃ + 1) / (2 * I₂))
      rw [← hI1_zero, mul_zero, zero_sub] at hbad
      have hcalc : -(2 * ((I₃ + 1) / (2 * I₂)) * I₂) + I₃ = -1 := by
        field_simp [hpos2.ne']
        ring
      linarith
    rw [hI2_zero, ← hI1_zero]
    norm_num
  · have hbest := hquad (I₂ / I₁)
    have hcalc : (I₂ / I₁) ^ 2 * I₁ - 2 * (I₂ / I₁) * I₂ + I₃ = I₃ - I₂ ^ 2 / I₁ := by
      field_simp [hI1_pos.ne']
      ring
    rw [hcalc, sub_nonneg, div_le_iff₀ hI1_pos] at hbest
    linarith

private lemma integral_add_dirac_zero_zpow
    {μ : Measure ℝ≥0} (hμ : Integrable TauCeti.stieltjesWeight μ) (a : ℝ≥0)
    {t : ℝ} (ht : 0 < t) (n : ℕ) :
    ∫ x : ℝ≥0, (t + (x : ℝ)) ^ (-1 - (n : ℤ)) ∂(μ + ENNReal.ofReal (a : ℝ) • Measure.dirac 0) =
      (a : ℝ) * t ^ (-1 - (n : ℤ)) + ∫ x : ℝ≥0, (t + (x : ℝ)) ^ (-1 - (n : ℤ)) ∂μ := by
  have h1 : Integrable (fun x : ℝ≥0 ↦ (t + (x : ℝ)) ^ (-1 - (n : ℤ))) μ :=
    TauCeti.integrable_zpow_neg_one_sub_add hμ n ht
  have h2 : Integrable (fun x : ℝ≥0 ↦ (t + (x : ℝ)) ^ (-1 - (n : ℤ)))
      (ENNReal.ofReal (a : ℝ) • Measure.dirac 0) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [integral_add_measure h1 h2, integral_smul_measure, integral_dirac]
  simp only [ENNReal.toReal_ofReal a.coe_nonneg, smul_eq_mul, NNReal.coe_zero, add_zero]
  ring

/-- **Stronger Stieltjes curvature inequality.** For any Stieltjes representation `(μ, a, b)` of
`f` and any `t > 0`, `2 * (deriv f t) ^ 2 ≤ f t * iteratedDeriv 2 f t`. -/
theorem representsStieltjes_two_mul_deriv_sq_le
    {μ : Measure ℝ≥0} {a b : ℝ≥0} {f : ℝ → ℝ}
    (h : TauCeti.RepresentsStieltjes μ a b f) {t : ℝ} (ht : 0 < t) :
    2 * (deriv f t) ^ 2 ≤ f t * iteratedDeriv 2 f t := by
  let ν : Measure ℝ≥0 := μ + ENNReal.ofReal (a : ℝ) • Measure.dirac 0
  have hν : Integrable TauCeti.stieltjesWeight ν :=
    h.integrable_weight.add_measure
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
  have hcs := integral_inv_add_sq_le_mul hν ht
  have hI1 : ∫ x : ℝ≥0, (t + (x : ℝ))⁻¹ ∂ν =
      (a : ℝ) / t + ∫ x : ℝ≥0, (t + (x : ℝ))⁻¹ ∂μ := by
    have h0 := integral_add_dirac_zero_zpow h.integrable_weight a ht 0
    simpa only [Nat.cast_zero, sub_zero, zpow_neg_one, div_eq_mul_inv] using h0
  have hI2 : ∫ x : ℝ≥0, (t + (x : ℝ)) ^ (-2 : ℤ) ∂ν =
      (a : ℝ) / t ^ 2 + ∫ x : ℝ≥0, (t + (x : ℝ)) ^ (-2 : ℤ) ∂μ := by
    have h1 := integral_add_dirac_zero_zpow h.integrable_weight a ht 1
    simpa only [show (-1 - (1 : ℕ) : ℤ) = -2 by norm_num, zpow_neg,
      show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast, div_eq_mul_inv] using h1
  have hI3 : ∫ x : ℝ≥0, (t + (x : ℝ)) ^ (-3 : ℤ) ∂ν =
      (a : ℝ) / t ^ 3 + ∫ x : ℝ≥0, (t + (x : ℝ)) ^ (-3 : ℤ) ∂μ := by
    have h2 := integral_add_dirac_zero_zpow h.integrable_weight a ht 2
    simpa only [show (-1 - (2 : ℕ) : ℤ) = -3 by norm_num, zpow_neg,
      show (3 : ℤ) = (3 : ℕ) by rfl, zpow_natCast, div_eq_mul_inv] using h2
  rw [hI1, hI2, hI3] at hcs
  rw [h.eq_div_add_add_integral_inv_add ht, representsStieltjes_deriv_eq h ht,
    representsStieltjes_iteratedDeriv_two_eq h ht]
  have hnonneg3 : 0 ≤ (a : ℝ) / t ^ 3 + ∫ x : ℝ≥0, (t + (x : ℝ)) ^ (-3 : ℤ) ∂μ := by
    refine add_nonneg (by positivity) (integral_nonneg fun x ↦ ?_)
    exact zpow_nonneg (by linarith [x.coe_nonneg]) _
  have hmul_b :
      ((a : ℝ) / t + ∫ x : ℝ≥0, (t + (x : ℝ))⁻¹ ∂μ) *
        ((a : ℝ) / t ^ 3 + ∫ x : ℝ≥0, (t + (x : ℝ)) ^ (-3 : ℤ) ∂μ) ≤
      ((a : ℝ) / t + (b : ℝ) + ∫ x : ℝ≥0, (t + (x : ℝ))⁻¹ ∂μ) *
        ((a : ℝ) / t ^ 3 + ∫ x : ℝ≥0, (t + (x : ℝ)) ^ (-3 : ℤ) ∂μ) :=
    mul_le_mul_of_nonneg_right (by linarith [b.coe_nonneg]) hnonneg3
  calc
    2 * (-(a : ℝ) / t ^ 2 - ∫ x : ℝ≥0, (t + (x : ℝ)) ^ (-2 : ℤ) ∂μ) ^ 2
        = 2 * ((a : ℝ) / t ^ 2 + ∫ x : ℝ≥0, (t + (x : ℝ)) ^ (-2 : ℤ) ∂μ) ^ 2 := by ring
    _ ≤ 2 * (((a : ℝ) / t + ∫ x : ℝ≥0, (t + (x : ℝ))⁻¹ ∂μ) *
          ((a : ℝ) / t ^ 3 + ∫ x : ℝ≥0, (t + (x : ℝ)) ^ (-3 : ℤ) ∂μ)) := by linarith
    _ ≤ 2 * (((a : ℝ) / t + (b : ℝ) + ∫ x : ℝ≥0, (t + (x : ℝ))⁻¹ ∂μ) *
          ((a : ℝ) / t ^ 3 + ∫ x : ℝ≥0, (t + (x : ℝ)) ^ (-3 : ℤ) ∂μ)) := by linarith
    _ = ((a : ℝ) / t + (b : ℝ) + ∫ x : ℝ≥0, (t + (x : ℝ))⁻¹ ∂μ) *
          (2 * (a : ℝ) / t ^ 3 + 2 * ∫ x : ℝ≥0, (t + (x : ℝ)) ^ (-3 : ℤ) ∂μ) := by ring

/-- **Log-convexity curvature inequality for represented Stieltjes functions.** -/
theorem representsStieltjes_deriv_sq_le_mul_iteratedDeriv_two
    {μ : Measure ℝ≥0} {a b : ℝ≥0} {f : ℝ → ℝ}
    (h : TauCeti.RepresentsStieltjes μ a b f) {t : ℝ} (ht : 0 < t) :
    (deriv f t) ^ 2 ≤ f t * iteratedDeriv 2 f t := by
  have h2 := representsStieltjes_two_mul_deriv_sq_le h ht
  nlinarith [sq_nonneg (deriv f t)]

/-- Every represented Stieltjes function is logarithmically convex on `(0, ∞)`, unconditionally
without positivity assumptions (obtained by shifting `f + ε` and passing `ε → 0⁺`). -/
theorem representsStieltjes_logConvexOn
    {μ : Measure ℝ≥0} {a b : ℝ≥0} {f : ℝ → ℝ}
    (h : TauCeti.RepresentsStieltjes μ a b f) :
    Convex.LogConvexOn (Ioi 0) f := by
  have hshift : ∀ ε : ℝ, 0 < ε → Convex.LogConvexOn (Ioi 0) (fun t : ℝ ↦ f t + ε) := by
    intro ε hε
    have hεRep : TauCeti.RepresentsStieltjes 0 0 ε.toNNReal (fun _ : ℝ ↦ ε) :=
      TauCeti.representsStieltjes_iff.mpr
        ⟨by simp, integrable_zero_measure, fun _ _ ↦ by simp [Real.coe_toNNReal ε hε.le]⟩
    have hsum : TauCeti.RepresentsStieltjes μ a (b + ε.toNNReal) (fun t : ℝ ↦ f t + ε) := by
      have h0 := h.add hεRep
      simp only [add_zero] at h0
      exact h0.congr fun _ _ ↦ rfl
    have hpos : ∀ t ∈ Ioi (0 : ℝ), 0 < f t + ε := fun t ht ↦
      add_pos_of_nonneg_of_pos (h.nonneg ht) hε
    have hcd : ContDiffOn ℝ ∞ (fun t : ℝ ↦ f t + ε) (Ioi 0) :=
      representsStieltjes_contDiffOn hsum
    have hdiff1 : ∀ t ∈ Ioi (0 : ℝ), DifferentiableAt ℝ (fun u : ℝ ↦ f u + ε) t := fun t ht ↦
      (hcd.differentiableOn (by simp)).differentiableAt (isOpen_Ioi.mem_nhds ht)
    have hdiff2 : ∀ t ∈ Ioi (0 : ℝ), DifferentiableAt ℝ (deriv fun u : ℝ ↦ f u + ε) t :=
      fun t ht ↦ (representsStieltjes_hasDerivAt_deriv hsum ht).differentiableAt
    have hcurv : ∀ t ∈ Ioi (0 : ℝ),
        deriv (fun u : ℝ ↦ f u + ε) t ^ 2 ≤
          deriv^[2] (fun u : ℝ ↦ f u + ε) t * (f t + ε) := by
      intro t ht
      rw [← iteratedDeriv_eq_iterate, mul_comm]
      exact representsStieltjes_deriv_sq_le_mul_iteratedDeriv_two hsum ht
    exact Convex.logConvexOn_of_deriv2_nonneg (convex_Ioi 0) hpos hdiff1 hdiff2 hcurv
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, Convex.LogConvexOn (Ioi 0) (fun t : ℝ ↦ f t + ε) :=
    Filter.Eventually.mono self_mem_nhdsWithin fun ε hε ↦ hshift ε hε
  refine Convex.logConvexOn_of_tendsto (convex_Ioi 0) hev fun t _ ↦ ?_
  have htend : Tendsto (fun ε : ℝ ↦ f t + ε) (𝓝 (0 : ℝ)) (𝓝 (f t + 0)) :=
    tendsto_const_nhds.add tendsto_id
  simpa only [add_zero] using htend.mono_left nhdsWithin_le_nhds

/-- Every Stieltjes function is logarithmically convex on `(0, ∞)`. -/
theorem isStieltjesFunction_logConvexOn
    {f : ℝ → ℝ} (hf : TauCeti.IsStieltjesFunction f) :
    Convex.LogConvexOn (Ioi 0) f := by
  obtain ⟨a, b, μ, hμ⟩ := TauCeti.isStieltjesFunction_iff.mp hf
  exact representsStieltjes_logConvexOn hμ

/-- A represented Stieltjes function that is nonzero at some positive point is strictly positive
on the entire open half-line `(0, ∞)`. -/
theorem representsStieltjes_pos_of_ne_zero
    {μ : Measure ℝ≥0} {a b : ℝ≥0} {f : ℝ → ℝ}
    (h : TauCeti.RepresentsStieltjes μ a b f)
    (hne : ∃ t ∈ Ioi (0 : ℝ), f t ≠ 0) :
    ∀ t ∈ Ioi (0 : ℝ), 0 < f t := by
  rcases (representsStieltjes_logConvexOn h).eq_zero_or_pos_of_isOpen isOpen_Ioi with
      hzero | hpos
  · obtain ⟨t₀, ht₀, hft₀⟩ := hne
    exact absurd (hzero t₀ ht₀) hft₀
  · exact hpos

/-- A represented Stieltjes function with nontrivial representing data `(a ≠ 0 ∨ b ≠ 0 ∨ μ ≠ 0)`
is strictly positive on `(0, ∞)`. -/
theorem representsStieltjes_pos_of_data_ne_zero
    {μ : Measure ℝ≥0} {a b : ℝ≥0} {f : ℝ → ℝ}
    (h : TauCeti.RepresentsStieltjes μ a b f)
    (hne : a ≠ 0 ∨ b ≠ 0 ∨ μ ≠ 0) :
    ∀ t ∈ Ioi (0 : ℝ), 0 < f t := by
  intro t ht
  have ht0 : 0 < t := mem_Ioi.mp ht
  rw [h.eq_div_add_add_integral_inv_add ht0]
  have ha0 : 0 ≤ (a : ℝ) / t := div_nonneg a.coe_nonneg ht0.le
  have hb0 : 0 ≤ (b : ℝ) := b.coe_nonneg
  have hi0 : 0 ≤ ∫ x : ℝ≥0, (t + (x : ℝ))⁻¹ ∂μ := integral_nonneg fun x ↦ by positivity
  rcases hne with ha | hb | hμ
  · have hapos : 0 < (a : ℝ) / t := div_pos (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ha)) ht0
    linarith
  · have hbpos : 0 < (b : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hb)
    linarith
  · have hipos : 0 < ∫ x : ℝ≥0, (t + (x : ℝ))⁻¹ ∂μ := by
      by_contra hle
      have hi_eq : ∫ x : ℝ≥0, (t + (x : ℝ))⁻¹ ∂μ = 0 := le_antisymm (not_lt.mp hle) hi0
      have hint : Integrable (fun x : ℝ≥0 ↦ (t + (x : ℝ))⁻¹) μ :=
        TauCeti.integrable_inv_add h.integrable_weight ht0
      have hae := (integral_eq_zero_iff_of_nonneg_ae
        (Filter.Eventually.of_forall fun x ↦ by positivity) hint).mp hi_eq
      have hzero_set : μ {x : ℝ≥0 | (t + (x : ℝ))⁻¹ ≠ 0} = 0 := ae_iff.mp hae
      have huniv : {x : ℝ≥0 | (t + (x : ℝ))⁻¹ ≠ 0} = Set.univ := by
        ext x
        simp [(add_pos_of_pos_of_nonneg ht0 x.coe_nonneg).ne']
      rw [huniv, Measure.measure_univ_eq_zero] at hzero_set
      exact hμ hzero_set
    linarith

/-- The logarithm of a positive represented Stieltjes function is convex on `(0, ∞)`. -/
theorem representsStieltjes_convexOn_log
    {μ : Measure ℝ≥0} {a b : ℝ≥0} {f : ℝ → ℝ}
    (h : TauCeti.RepresentsStieltjes μ a b f)
    (hpos : ∀ t ∈ Ioi (0 : ℝ), 0 < f t) :
    ConvexOn ℝ (Ioi 0) (fun t : ℝ ↦ Real.log (f t)) :=
  (representsStieltjes_logConvexOn h).convexOn_log hpos

private lemma representsStieltjes_contDiffOn_log
    {μ : Measure ℝ≥0} {a b : ℝ≥0} {f : ℝ → ℝ}
    (h : TauCeti.RepresentsStieltjes μ a b f)
    (hpos : ∀ t ∈ Ioi (0 : ℝ), 0 < f t) :
    ContDiffOn ℝ 2 (fun t : ℝ ↦ Real.log (f t)) (Ioi 0) :=
  ((representsStieltjes_contDiffOn h).of_le (by simp)).log fun t ht ↦ (hpos t ht).ne'

/-- For a positive represented Stieltjes function `f`, the one-dimensional Laplacian of
`t ↦ Real.log (f t)` is nonnegative on `(0, ∞)`. -/
theorem representsStieltjes_laplacian_log_nonneg
    {μ : Measure ℝ≥0} {a b : ℝ≥0} {f : ℝ → ℝ}
    (h : TauCeti.RepresentsStieltjes μ a b f)
    (hpos : ∀ t ∈ Ioi (0 : ℝ), 0 < f t) {t : ℝ} (ht : t ∈ Ioi (0 : ℝ)) :
    0 ≤ Δ (fun u : ℝ ↦ Real.log (f u)) t := by
  rw [InnerProductSpace.laplacian_eq_iteratedDeriv_real]
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hcd := representsStieltjes_contDiffOn h
  have hdiff1 : ∀ u ∈ Ioi (0 : ℝ), DifferentiableAt ℝ f u := fun u hu ↦
    (hcd.differentiableOn (by simp)).differentiableAt (isOpen_Ioi.mem_nhds hu)
  have hderivLog : deriv (fun u : ℝ ↦ Real.log (f u)) =ᶠ[𝓝 t]
      fun u : ℝ ↦ deriv f u / f u := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with u hu
    exact ((hdiff1 u hu).hasDerivAt.log (hpos u hu).ne').deriv
  have hdd : HasDerivAt (fun u : ℝ ↦ deriv f u / f u)
      ((iteratedDeriv 2 f t * f t - deriv f t ^ 2) / f t ^ 2) t := by
    have hf' := (hdiff1 t ht).hasDerivAt
    have hf'' : HasDerivAt (deriv f) (iteratedDeriv 2 f t) t := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact (representsStieltjes_hasDerivAt_deriv h ht).differentiableAt.hasDerivAt
    convert hf''.div hf' (hpos t ht).ne' using 1
    ring
  rw [hderivLog.deriv_eq, hdd.deriv]
  exact div_nonneg
    (sub_nonneg.mpr (by
      rw [mul_comm]
      exact representsStieltjes_deriv_sq_le_mul_iteratedDeriv_two h ht))
    (sq_nonneg _)

/-- The logarithm of a positive represented Stieltjes function is subharmonic on `(0, ∞)` in the
sense of `TauCeti.SubharmonicOn`, proved via `ContDiffOn.subharmonicOn_of_laplacian_nonneg` and
`laplacian_eq_iteratedDeriv_real`. -/
theorem representsStieltjes_log_subharmonicOn
    {μ : Measure ℝ≥0} {a b : ℝ≥0} {f : ℝ → ℝ}
    (h : TauCeti.RepresentsStieltjes μ a b f)
    (hpos : ∀ t ∈ Ioi (0 : ℝ), 0 < f t) :
    TauCeti.SubharmonicOn (fun t : ℝ ↦ Real.log (f t)) (Ioi 0) :=
  (representsStieltjes_contDiffOn_log h hpos).subharmonicOn_of_laplacian_nonneg isOpen_Ioi
    fun _ ht ↦ representsStieltjes_laplacian_log_nonneg h hpos ht

/-- The logarithm of any strictly positive Stieltjes function on `(0, ∞)` is subharmonic on
`(0, ∞)`. -/
theorem isStieltjesFunction_log_subharmonicOn
    {f : ℝ → ℝ} (hf : TauCeti.IsStieltjesFunction f)
    (hpos : ∀ t ∈ Ioi (0 : ℝ), 0 < f t) :
    TauCeti.SubharmonicOn (fun t : ℝ ↦ Real.log (f t)) (Ioi 0) := by
  obtain ⟨a, b, μ, hμ⟩ := TauCeti.isStieltjesFunction_iff.mp hf
  exact representsStieltjes_log_subharmonicOn hμ hpos

end DerivativeAndSubharmonic

/-! ### 3. Stieltjes--Bernstein Transforms: Quotient Log-Convexity and Log-Concavity -/

section StieltjesBernsteinTransform

/-- Under `Integrable TauCeti.stieltjesWeight μ`, the Stieltjes--Bernstein transform is smooth on
`(0, ∞)`. -/
theorem stieltjesBernsteinTransform_contDiffOn
    {μ : Measure ℝ≥0} {a b : ℝ≥0} (hμ : Integrable TauCeti.stieltjesWeight μ) :
    ContDiffOn ℝ ∞ (TauCeti.stieltjesBernsteinTransform μ a b) (Ioi 0) := by
  have hint : ContDiffOn ℝ ∞ (fun t : ℝ ↦ ∫ x : ℝ≥0, t / (t + (x : ℝ)) ∂μ) (Ioi 0) := by
    have hi : ContDiffOn ℝ ∞ (fun t : ℝ ↦ ∫ x : ℝ≥0, (t + (x : ℝ))⁻¹ ∂μ) (Ioi 0) :=
      (TauCeti.isCompletelyMonotoneOnIoi_integral_inv_add hμ).contDiffOn
    refine (contDiffOn_id.mul hi).congr fun t _ ↦ ?_
    simp only [id_eq]
    exact TauCeti.integral_div_add_eq_mul_integral_inv_add μ t
  have haff : ContDiffOn ℝ ∞ (fun t : ℝ ↦ (a : ℝ) + (b : ℝ) * t) (Ioi 0) :=
    contDiffOn_const.add (contDiffOn_const.mul contDiffOn_id)
  refine (haff.add hint).congr fun t _ ↦ ?_
  rw [TauCeti.stieltjesBernsteinTransform_apply]

/-- Explicit second-derivative formula for `TauCeti.stieltjesBernsteinTransform μ a b` on
`(0, ∞)`. -/
theorem stieltjesBernsteinTransform_iteratedDeriv_two_eq
    {μ : Measure ℝ≥0} {a b : ℝ≥0} (hμ : Integrable TauCeti.stieltjesWeight μ)
    {t : ℝ} (ht : 0 < t) :
    iteratedDeriv 2 (TauCeti.stieltjesBernsteinTransform μ a b) t =
      -2 * ∫ x : ℝ≥0, (x : ℝ) * (t + (x : ℝ)) ^ (-3 : ℤ) ∂μ := by
  have hfn : TauCeti.stieltjesBernsteinTransform μ a b =
      (fun u : ℝ ↦ (a : ℝ) + (b : ℝ) * u) +
        (fun u : ℝ ↦ ∫ x : ℝ≥0, u / (u + (x : ℝ)) ∂μ) := by
    funext u
    rw [TauCeti.stieltjesBernsteinTransform_apply]
    simp only [Pi.add_apply]
  have haff : ContDiffAt ℝ 2 (fun u : ℝ ↦ (a : ℝ) + (b : ℝ) * u) t :=
    contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)
  have hint_cd : ContDiffOn ℝ ∞ (fun u : ℝ ↦ ∫ x : ℝ≥0, u / (u + (x : ℝ)) ∂μ) (Ioi 0) := by
    have hi : ContDiffOn ℝ ∞ (fun u : ℝ ↦ ∫ x : ℝ≥0, (u + (x : ℝ))⁻¹ ∂μ) (Ioi 0) :=
      (TauCeti.isCompletelyMonotoneOnIoi_integral_inv_add hμ).contDiffOn
    refine (contDiffOn_id.mul hi).congr fun u _ ↦ ?_
    simp only [id_eq]
    exact TauCeti.integral_div_add_eq_mul_integral_inv_add μ u
  have hint : ContDiffAt ℝ 2 (fun u : ℝ ↦ ∫ x : ℝ≥0, u / (u + (x : ℝ)) ∂μ) t :=
    (hint_cd.contDiffAt (isOpen_Ioi.mem_nhds ht)).of_le (by simp)
  rw [hfn, iteratedDeriv_add haff hint]
  have haff2 : iteratedDeriv 2 (fun u : ℝ ↦ (a : ℝ) + (b : ℝ) * u) t = 0 := by
    have h1 : deriv (fun u : ℝ ↦ (a : ℝ) + (b : ℝ) * u) = fun _ : ℝ ↦ (b : ℝ) := by
      funext u
      simp
    rw [iteratedDeriv_succ, iteratedDeriv_one, h1, deriv_const']
  have hint2 := TauCeti.iteratedDeriv_integral_div_add hμ 1 ht
  rw [haff2, zero_add, hint2]
  simp only [pow_one, Nat.reduceAdd, Nat.factorial_two, Nat.cast_ofNat, neg_mul, one_mul]
  rw [show (-2 - (1 : ℕ) : ℤ) = -3 by norm_num]

/-- The second derivative of `TauCeti.stieltjesBernsteinTransform μ a b` is nonpositive on
`(0, ∞)`. -/
theorem stieltjesBernsteinTransform_secondDeriv_nonpos
    {μ : Measure ℝ≥0} {a b : ℝ≥0} (hμ : Integrable TauCeti.stieltjesWeight μ)
    {t : ℝ} (ht : 0 < t) :
    iteratedDeriv 2 (TauCeti.stieltjesBernsteinTransform μ a b) t ≤ 0 := by
  rw [stieltjesBernsteinTransform_iteratedDeriv_two_eq hμ ht]
  have hint : 0 ≤ ∫ x : ℝ≥0, (x : ℝ) * (t + (x : ℝ)) ^ (-3 : ℤ) ∂μ :=
    integral_nonneg fun x ↦
      mul_nonneg x.coe_nonneg (zpow_nonneg (add_pos_of_pos_of_nonneg ht x.coe_nonneg).le _)
  linarith

private lemma measure_singleton_zero_ne_top_of_integrable
    {μ : Measure ℝ≥0} (hμ : Integrable TauCeti.stieltjesWeight μ) :
    μ ({0} : Set ℝ≥0) ≠ ⊤ := by
  have hres : IntegrableOn (fun _ : ℝ≥0 ↦ (1 : ℝ)) ({0} : Set ℝ≥0) μ := by
    refine hμ.integrableOn.congr_fun (fun x hx ↦ ?_) (measurableSet_singleton 0)
    rcases mem_singleton_iff.mp hx with rfl
    exact stieltjesWeight_zero
  have hiff := (integrableOn_const_iff (C := (1 : ℝ)) (s := ({0} : Set ℝ≥0)) (μ := μ)).mp hres
  rcases hiff with h0 | hlt
  · simp at h0
  · exact hlt.ne

private lemma representsStieltjes_stieltjesBernsteinTransform_div_restrict
    {μ : Measure ℝ≥0} {a b : ℝ≥0} (hμ : Integrable TauCeti.stieltjesWeight μ) :
    TauCeti.RepresentsStieltjes (μ.restrict ({0} : Set ℝ≥0)ᶜ) (a + (μ {0}).toNNReal) b
      (fun t : ℝ ↦ TauCeti.stieltjesBernsteinTransform μ a b t / t) := by
  have hfin : μ ({0} : Set ℝ≥0) ≠ ⊤ := measure_singleton_zero_ne_top_of_integrable hμ
  refine TauCeti.representsStieltjes_iff.mpr ⟨?_, hμ.restrict, fun t ht ↦ ?_⟩
  · rw [Measure.restrict_apply (measurableSet_singleton 0)]
    simp
  · have hint : Integrable (fun x : ℝ≥0 ↦ (t + (x : ℝ))⁻¹) μ := TauCeti.integrable_inv_add hμ ht
    have hsplit : (∫ x : ℝ≥0, (t + (x : ℝ))⁻¹ ∂μ) =
        (∫ x in ({0} : Set ℝ≥0), (t + (x : ℝ))⁻¹ ∂μ) +
          ∫ x in ({0} : Set ℝ≥0)ᶜ, (t + (x : ℝ))⁻¹ ∂μ :=
      (integral_add_compl (measurableSet_singleton 0) hint).symm
    have hsing : (∫ x in ({0} : Set ℝ≥0), (t + (x : ℝ))⁻¹ ∂μ) = (μ {0}).toReal / t := by
      rw [integral_singleton, measureReal_def, smul_eq_mul, NNReal.coe_zero, add_zero,
        div_eq_mul_inv]
    rw [TauCeti.stieltjesBernsteinTransform_apply,
      TauCeti.integral_div_add_eq_mul_integral_inv_add μ t, hsplit, hsing]
    have hcoe : ((μ {0}).toNNReal : ℝ) = (μ {0}).toReal := rfl
    push_cast
    rw [← hcoe]
    field_simp [ht.ne']
    ring

/-- The Stieltjes quotient `t ↦ TauCeti.stieltjesBernsteinTransform μ a b t / t` is
logarithmically convex on `(0, ∞)`, and `TauCeti.stieltjesBernsteinTransform μ a b` is
nonnegative on `[0, ∞)`. -/
theorem stieltjesBernsteinTransform_logConvex_nonneg
    {μ : Measure ℝ≥0} {a b : ℝ≥0} (hμ : Integrable TauCeti.stieltjesWeight μ) :
    Convex.LogConvexOn (Ioi 0) (fun t : ℝ ↦ TauCeti.stieltjesBernsteinTransform μ a b t / t) ∧
      ∀ t : ℝ, 0 ≤ t → 0 ≤ TauCeti.stieltjesBernsteinTransform μ a b t := by
  refine ⟨representsStieltjes_logConvexOn
      (representsStieltjes_stieltjesBernsteinTransform_div_restrict hμ),
    fun t ht ↦ ?_⟩
  rw [TauCeti.stieltjesBernsteinTransform_apply]
  refine add_nonneg (add_nonneg a.coe_nonneg (mul_nonneg b.coe_nonneg ht)) ?_
  exact integral_nonneg fun x ↦ div_nonneg ht (add_nonneg ht x.coe_nonneg)

/-- When strictly positive on `(0, ∞)`, the Stieltjes--Bernstein transform is logarithmically
concave on `(0, ∞)`. -/
theorem stieltjesBernsteinTransform_logConcaveOn
    {μ : Measure ℝ≥0} {a b : ℝ≥0} (hμ : Integrable TauCeti.stieltjesWeight μ)
    (hpos : ∀ t ∈ Ioi (0 : ℝ), 0 < TauCeti.stieltjesBernsteinTransform μ a b t) :
    Convex.LogConcaveOn (Ioi 0) (TauCeti.stieltjesBernsteinTransform μ a b) := by
  have hcd := stieltjesBernsteinTransform_contDiffOn (a := a) (b := b) hμ
  have hcdDeriv :
      ContDiffOn ℝ ∞ (deriv (TauCeti.stieltjesBernsteinTransform μ a b)) (Ioi 0) :=
    ((contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi).mp hcd).2
  have hdiff1 : ∀ t ∈ Ioi (0 : ℝ),
      DifferentiableAt ℝ (TauCeti.stieltjesBernsteinTransform μ a b) t := fun t ht ↦
    (hcd.differentiableOn (by simp)).differentiableAt (isOpen_Ioi.mem_nhds ht)
  have hdiff2 : ∀ t ∈ Ioi (0 : ℝ),
      DifferentiableAt ℝ (deriv (TauCeti.stieltjesBernsteinTransform μ a b)) t := fun t ht ↦
    (hcdDeriv.differentiableOn (by simp)).differentiableAt (isOpen_Ioi.mem_nhds ht)
  refine Convex.logConcaveOn_of_deriv2_nonpos (convex_Ioi 0) hpos hdiff1 hdiff2 fun t ht ↦ ?_
  rw [← iteratedDeriv_eq_iterate]
  have h2 : iteratedDeriv 2 (TauCeti.stieltjesBernsteinTransform μ a b) t ≤ 0 :=
    stieltjesBernsteinTransform_secondDeriv_nonpos hμ ht
  have hmul : iteratedDeriv 2 (TauCeti.stieltjesBernsteinTransform μ a b) t *
      TauCeti.stieltjesBernsteinTransform μ a b t ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg h2 (hpos t ht).le
  exact hmul.trans (sq_nonneg _)

/-- When strictly positive on `(0, ∞)`, the reciprocal of the Stieltjes--Bernstein transform is
logarithmically convex on `(0, ∞)`. -/
theorem stieltjesBernsteinTransform_inv_logConvexOn
    {μ : Measure ℝ≥0} {a b : ℝ≥0} (hμ : Integrable TauCeti.stieltjesWeight μ)
    (hpos : ∀ t ∈ Ioi (0 : ℝ), 0 < TauCeti.stieltjesBernsteinTransform μ a b t) :
    Convex.LogConvexOn (Ioi 0) (fun t : ℝ ↦ (TauCeti.stieltjesBernsteinTransform μ a b t)⁻¹) :=
  (stieltjesBernsteinTransform_logConcaveOn hμ hpos).logConvexOn_inv

/-- For a strictly positive Stieltjes--Bernstein transform on `(0, ∞)`, the one-dimensional
Laplacian of `t ↦ -Real.log (stieltjesBernsteinTransform μ a b t)` is nonnegative on `(0, ∞)`. -/
theorem stieltjesBernsteinTransform_laplacian_neg_log_nonneg
    {μ : Measure ℝ≥0} {a b : ℝ≥0} (hμ : Integrable TauCeti.stieltjesWeight μ)
    (hpos : ∀ t ∈ Ioi (0 : ℝ), 0 < TauCeti.stieltjesBernsteinTransform μ a b t)
    {t : ℝ} (ht : t ∈ Ioi (0 : ℝ)) :
    0 ≤ Δ (fun u : ℝ ↦ -Real.log (TauCeti.stieltjesBernsteinTransform μ a b u)) t := by
  let g := TauCeti.stieltjesBernsteinTransform μ a b
  have hcd := stieltjesBernsteinTransform_contDiffOn (a := a) (b := b) hμ
  have hcdDeriv : ContDiffOn ℝ ∞ (deriv g) (Ioi 0) :=
    ((contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi).mp hcd).2
  have hdiff1 : ∀ u ∈ Ioi (0 : ℝ), DifferentiableAt ℝ g u := fun u hu ↦
    (hcd.differentiableOn (by simp)).differentiableAt (isOpen_Ioi.mem_nhds hu)
  have hdiff2 : DifferentiableAt ℝ (deriv g) t :=
    (hcdDeriv.differentiableOn (by simp)).differentiableAt (isOpen_Ioi.mem_nhds ht)
  rw [InnerProductSpace.laplacian_eq_iteratedDeriv_real, iteratedDeriv_succ, iteratedDeriv_one]
  have hderivNegLog : deriv (fun u : ℝ ↦ -Real.log (g u)) =ᶠ[𝓝 t]
      fun u : ℝ ↦ -(deriv g u / g u) := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with u hu
    exact ((hdiff1 u hu).hasDerivAt.log (hpos u hu).ne').neg.deriv
  have hdd : HasDerivAt (fun u : ℝ ↦ -(deriv g u / g u))
      (-((iteratedDeriv 2 g t * g t - deriv g t ^ 2) / g t ^ 2)) t := by
    have hg' := (hdiff1 t ht).hasDerivAt
    have hg'' : HasDerivAt (deriv g) (iteratedDeriv 2 g t) t := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact hdiff2.hasDerivAt
    convert (hg''.div hg' (hpos t ht).ne').neg using 1
    ring
  rw [hderivNegLog.deriv_eq, hdd.deriv]
  have h2 := stieltjesBernsteinTransform_secondDeriv_nonpos (a := a) (b := b) hμ ht
  have hnum : 0 ≤ -(iteratedDeriv 2 g t * g t - deriv g t ^ 2) := by
    nlinarith [(hpos t ht).le, sq_nonneg (deriv g t)]
  rw [← neg_div]
  exact div_nonneg hnum (sq_nonneg _)

/-- When strictly positive on `(0, ∞)`,
`t ↦ -Real.log (TauCeti.stieltjesBernsteinTransform μ a b t)`
is subharmonic on `(0, ∞)` in the sense of `TauCeti.SubharmonicOn`. -/
theorem stieltjesBernsteinTransform_neg_log_subharmonicOn
    {μ : Measure ℝ≥0} {a b : ℝ≥0} (hμ : Integrable TauCeti.stieltjesWeight μ)
    (hpos : ∀ t ∈ Ioi (0 : ℝ), 0 < TauCeti.stieltjesBernsteinTransform μ a b t) :
    TauCeti.SubharmonicOn
      (fun t : ℝ ↦ -Real.log (TauCeti.stieltjesBernsteinTransform μ a b t)) (Ioi 0) := by
  have hconv : ConvexOn ℝ (Ioi 0)
      (fun t : ℝ ↦ -Real.log (TauCeti.stieltjesBernsteinTransform μ a b t)) :=
    (stieltjesBernsteinTransform_logConcaveOn hμ hpos).concaveOn_log.neg
  exact hconv.subharmonicOn isOpen_Ioi

end StieltjesBernsteinTransform

/-! ### 4. Idempotence of Stieltjes Inversion and Dual Reciprocity -/

section DualInversion

/-- On `ℝ≥0`, the complement of `{0}` is the open positive half-line `Ioi 0`. -/
theorem compl_singleton_zero_eq_Ioi_nnreal : ({0}ᶜ : Set ℝ≥0) = Ioi (0 : ℝ≥0) := by
  ext x
  simp [pos_iff_ne_zero]

/-- Double Stieltjes inversion restricts any measure `μ` on `ℝ≥0` to the positive half-line
`Ioi (0 : ℝ≥0)`. -/
theorem stieltjesInversion_idempotent_onIoi_simp (μ : Measure ℝ≥0) :
    μ.stieltjesInversion.stieltjesInversion = μ.restrict (Ioi (0 : ℝ≥0)) := by
  rw [Measure.stieltjesInversion_stieltjesInversion_eq_restrict,
    compl_singleton_zero_eq_Ioi_nnreal]

/-- Stieltjes inversion ignores the atom at zero, so restricting `μ` to `Ioi 0` beforehand does
not alter `μ.stieltjesInversion`. -/
theorem stieltjesInversion_restrict_Ioi (μ : Measure ℝ≥0) :
    (μ.restrict (Ioi (0 : ℝ≥0))).stieltjesInversion = μ.stieltjesInversion := by
  refine Measure.ext_of_lintegral _ fun g hg ↦ ?_
  rw [Measure.lintegral_stieltjesInversion g hg, Measure.lintegral_stieltjesInversion g hg,
    ← compl_singleton_zero_eq_Ioi_nnreal,
    ← lintegral_indicator (measurableSet_singleton 0).compl]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x = 0
  · subst x
    simp
  · rw [indicator_of_mem (by simp [hx])]

/-- **Dual inversion reciprocity for Stieltjes representations.** For a measure `μ` with no atom
at zero, `(μ, a, b)` represents `f` if and only if `(μ.stieltjesInversion, b, a)` represents
`t ↦ f t⁻¹ / t`. -/
theorem representsStieltjes_dualInversion_reciprocity
    {μ : Measure ℝ≥0} {a b : ℝ≥0} {f : ℝ → ℝ} (hμ : μ {0} = 0) :
    TauCeti.RepresentsStieltjes μ a b f ↔
      TauCeti.RepresentsStieltjes μ.stieltjesInversion b a (fun t : ℝ ↦ f t⁻¹ / t) := by
  constructor
  · exact TauCeti.RepresentsStieltjes.comp_inv_div
  · intro h'
    have hback := h'.comp_inv_div
    rw [Measure.stieltjesInversion_stieltjesInversion hμ] at hback
    refine hback.congr fun t ht ↦ ?_
    have ht0 : t ≠ 0 := (mem_Ioi.mp ht).ne'
    simp [ht0]

/-- **Dual inversion formula for the Stieltjes--Bernstein transform.** When `μ {0} = 0` and
`μ` satisfies the Stieltjes weight condition, the dual transform at `t > 0` equals
`t * stieltjesBernsteinTransform μ a b t⁻¹`. -/
theorem stieltjesBernsteinTransform_dualInversion_eq_mul_comp_inv
    {μ : Measure ℝ≥0} {a b : ℝ≥0} (hzero : μ {0} = 0)
    (hμ : Integrable TauCeti.stieltjesWeight μ) {t : ℝ} (ht : 0 < t) :
    TauCeti.stieltjesBernsteinTransform μ.stieltjesInversion b a t =
      t * TauCeti.stieltjesBernsteinTransform μ a b t⁻¹ := by
  let f : ℝ → ℝ := fun s ↦ (a : ℝ) / s + (b : ℝ) + ∫ x : ℝ≥0, (s + (x : ℝ))⁻¹ ∂μ
  have hf : TauCeti.RepresentsStieltjes μ a b f :=
    TauCeti.representsStieltjes_iff.mpr ⟨hzero, hμ, fun _ _ ↦ rfl⟩
  have hfDual : TauCeti.RepresentsStieltjes μ.stieltjesInversion b a (fun s : ℝ ↦ f s⁻¹ / s) :=
    hf.comp_inv_div
  rw [hfDual.stieltjesBernsteinTransform_eq_mul ht,
    hf.stieltjesBernsteinTransform_eq_mul (inv_pos.mpr ht)]
  field_simp [ht.ne']

/-- Double Stieltjes inversion on a measure without an atom at zero leaves the Stieltjes--Bernstein
transform unchanged. -/
theorem stieltjesBernsteinTransform_stieltjesInversion_stieltjesInversion
    {μ : Measure ℝ≥0} (hμ : μ {0} = 0) (a b : ℝ≥0) :
    TauCeti.stieltjesBernsteinTransform μ.stieltjesInversion.stieltjesInversion a b =
      TauCeti.stieltjesBernsteinTransform μ a b := by
  rw [Measure.stieltjesInversion_stieltjesInversion hμ]

/-- Without assuming `μ {0} = 0`, double Stieltjes inversion replaces `μ` by `μ.restrict (Ioi 0)`
inside `stieltjesBernsteinTransform`. -/
theorem stieltjesBernsteinTransform_stieltjesInversion_stieltjesInversion_eq_restrict
    (μ : Measure ℝ≥0) (a b : ℝ≥0) :
    TauCeti.stieltjesBernsteinTransform μ.stieltjesInversion.stieltjesInversion a b =
      TauCeti.stieltjesBernsteinTransform (μ.restrict (Ioi (0 : ℝ≥0))) a b := by
  rw [stieltjesInversion_idempotent_onIoi_simp]

/-- Forward dual inversion for complete Bernstein representations: if `(μ, a, b)` represents `g`,
then `(μ.stieltjesInversion, b, a)` represents the continuous extension of `t ↦ t * g t⁻¹` with
value `b` at `0`. -/
theorem representsCompleteBernstein_dualInversion
    {μ : Measure ℝ≥0} {a b : ℝ≥0} {g : ℝ → ℝ}
    (h : TauCeti.RepresentsCompleteBernstein μ a b g) :
    TauCeti.RepresentsCompleteBernstein μ.stieltjesInversion b a
      (fun t : ℝ ↦ if t = 0 then (b : ℝ) else t * g t⁻¹) := by
  refine TauCeti.representsCompleteBernstein_iff.mpr
    ⟨Measure.stieltjesInversion_singleton_zero,
      (Measure.integrable_weight_stieltjesInversion_iff h.measure_singleton_zero).mpr
        h.integrable_weight,
      fun t ht ↦ ?_⟩
  rcases (mem_Ici.mp ht).eq_or_lt with rfl | htpos
  · simp
  · dsimp only
    rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 htpos.ne'),
      h.eq_stieltjesBernsteinTransform (inv_pos.mpr htpos).le,
      stieltjesBernsteinTransform_dualInversion_eq_mul_comp_inv
        h.measure_singleton_zero h.integrable_weight htpos]

/-- **Dual inversion equivalence for complete Bernstein representations.** When `μ {0} = 0` and
`g 0 = a`, `(μ, a, b)` represents `g` as a complete Bernstein function if and only if
`(μ.stieltjesInversion, b, a)` represents `t ↦ if t = 0 then b else t * g t⁻¹`. -/
theorem representsCompleteBernstein_dualInversion_iff
    {μ : Measure ℝ≥0} {a b : ℝ≥0} {g : ℝ → ℝ}
    (hzero : μ {0} = 0) (hg0 : g 0 = (a : ℝ)) :
    TauCeti.RepresentsCompleteBernstein μ a b g ↔
      TauCeti.RepresentsCompleteBernstein μ.stieltjesInversion b a
        (fun t : ℝ ↦ if t = 0 then (b : ℝ) else t * g t⁻¹) := by
  constructor
  · exact representsCompleteBernstein_dualInversion
  · intro h'
    refine TauCeti.representsCompleteBernstein_iff.mpr ⟨hzero, ?_, fun t ht ↦ ?_⟩
    · exact (Measure.integrable_weight_stieltjesInversion_iff hzero).mp h'.integrable_weight
    · have hμ : Integrable TauCeti.stieltjesWeight μ :=
        (Measure.integrable_weight_stieltjesInversion_iff hzero).mp h'.integrable_weight
      rcases (mem_Ici.mp ht).eq_or_lt with rfl | htpos
      · simpa using hg0
      · have hinv_pos : 0 < t⁻¹ := inv_pos.mpr htpos
        have heq := h'.eq_stieltjesBernsteinTransform hinv_pos.le
        rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hinv_pos.ne'), inv_inv,
          stieltjesBernsteinTransform_dualInversion_eq_mul_comp_inv hzero hμ hinv_pos,
          inv_inv] at heq
        exact mul_left_cancel₀ hinv_pos.ne' heq

end DualInversion

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- **Non-vacuity witness.** The concrete Stieltjes function `f t = 1 / t + 2 + (t + 3)⁻¹` with
representing data `(Measure.dirac 3, 1, 2)` is represented as a Stieltjes function, log-convex on
`(0, ∞)`, strictly positive on `(0, ∞)`, log-subharmonic on `(0, ∞)`, and satisfies dual
inversion under `stieltjesInversion`. -/
theorem stieltjesCone_dirac_subharmonic_witness :
    let μ : Measure ℝ≥0 := Measure.dirac (3 : ℝ≥0)
    let f : ℝ → ℝ := fun t ↦ (1 : ℝ) / t + 2 + (t + 3)⁻¹
    TauCeti.RepresentsStieltjes μ 1 2 f ∧
      Convex.LogConvexOn (Ioi 0) f ∧
      (∀ t ∈ Ioi (0 : ℝ), 0 < f t) ∧
      TauCeti.SubharmonicOn (fun t : ℝ ↦ Real.log (f t)) (Ioi 0) ∧
      TauCeti.RepresentsStieltjes μ.stieltjesInversion 2 1 (fun t : ℝ ↦ f t⁻¹ / t) := by
  intro μ f
  have hrep : TauCeti.RepresentsStieltjes μ 1 2 f := by
    refine TauCeti.representsStieltjes_iff.mpr ⟨?_, ?_, fun t _ ↦ ?_⟩
    · simp [μ]
    · exact integrable_dirac (by simp)
    · simp only [f, μ, integral_dirac]
      norm_num
  have hpos : ∀ t ∈ Ioi (0 : ℝ), 0 < f t := by
    intro t ht
    have ht0 : 0 < t := mem_Ioi.mp ht
    dsimp [f]
    positivity
  exact ⟨hrep, representsStieltjes_logConvexOn hrep, hpos,
    representsStieltjes_log_subharmonicOn hrep hpos,
    (representsStieltjes_dualInversion_reciprocity hrep.measure_singleton_zero).mp hrep⟩

/-- **Sharpness witness for `stieltjesInversion` idempotence.** For `μ = dirac 0 + dirac 2`,
applying `stieltjesInversion` twice strips the atom at `0`, yielding `dirac 2 ≠ μ`. -/
theorem stieltjesInversion_atom_zero_sharpness_witness :
    let μ : Measure ℝ≥0 := Measure.dirac 0 + Measure.dirac 2
    μ.stieltjesInversion.stieltjesInversion = Measure.dirac (2 : ℝ≥0) ∧
      μ.stieltjesInversion.stieltjesInversion ≠ μ := by
  intro μ
  have hdouble : μ.stieltjesInversion.stieltjesInversion = Measure.dirac (2 : ℝ≥0) := by
    rw [stieltjesInversion_idempotent_onIoi_simp]
    dsimp [μ]
    rw [Measure.restrict_add]
    have h0 : (Measure.dirac (0 : ℝ≥0)).restrict (Ioi (0 : ℝ≥0)) = 0 := by
      rw [restrict_dirac' measurableSet_Ioi]
      simp
    have h2 : (Measure.dirac (2 : ℝ≥0)).restrict (Ioi (0 : ℝ≥0)) = Measure.dirac (2 : ℝ≥0) := by
      rw [restrict_dirac' measurableSet_Ioi]
      simp
    rw [h0, h2, zero_add]
  refine ⟨hdouble, ?_⟩
  intro heq
  rw [hdouble] at heq
  have hval := congrArg (fun m : Measure ℝ≥0 ↦ m ({0} : Set ℝ≥0)) heq
  simp [μ] at hval

/-- **Sharpness witness distinguishing Stieltjes quotients from Stieltjes--Bernstein transforms.**
For `μ = 0, a = 0, b = 1`, `stieltjesBernsteinTransform 0 0 1 = id` is NOT log-convex on `(0, ∞)`
(while it IS log-concave), whereas its Stieltjes quotient
`t ↦ stieltjesBernsteinTransform 0 0 1 t / t` IS log-convex on `(0, ∞)`. -/
theorem stieltjesBernsteinTransform_not_logConvexOn_witness :
    ¬ Convex.LogConvexOn (Ioi 0) (TauCeti.stieltjesBernsteinTransform 0 0 1) ∧
      Convex.LogConvexOn (Ioi 0)
        (fun t : ℝ ↦ TauCeti.stieltjesBernsteinTransform 0 0 1 t / t) ∧
      Convex.LogConcaveOn (Ioi 0) (TauCeti.stieltjesBernsteinTransform 0 0 1) := by
  have heq_id : ∀ t : ℝ, TauCeti.stieltjesBernsteinTransform 0 0 1 t = t := by
    intro t
    simp [TauCeti.stieltjesBernsteinTransform_apply]
  have hnot : ¬ Convex.LogConvexOn (Ioi 0) (TauCeti.stieltjesBernsteinTransform 0 0 1) := by
    intro hlc
    have hle := hlc.apply_le (x := (1 : ℝ)) (y := (9 : ℝ)) (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [smul_eq_mul, heq_id] at hle
    have h9 : (9 : ℝ) ^ (1 / 2 : ℝ) = 3 := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]
      norm_num
    have h1 : (1 : ℝ) ^ (1 / 2 : ℝ) = 1 := by norm_num
    rw [h1, h9] at hle
    norm_num at hle
  have hpos : ∀ t ∈ Ioi (0 : ℝ), 0 < TauCeti.stieltjesBernsteinTransform 0 0 1 t := by
    intro t ht
    rw [heq_id]
    exact mem_Ioi.mp ht
  exact ⟨hnot, (stieltjesBernsteinTransform_logConvex_nonneg integrable_zero_measure).1,
    stieltjesBernsteinTransform_logConcaveOn integrable_zero_measure hpos⟩

end Witnesses

end Analysis.StieltjesDaniellInterop

end

end
