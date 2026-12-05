/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Fourier.DunklMeasure
public import Mathlib.Analysis.Fourier.LpSpace
public import TauCeti.MeasureTheory.Function.Lp.Precomposition

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.MeasureTheory.Function.Lp.Dilation
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-!
# `(k, a)`-Generalized Dunkl–Fourier Transform: Parameters, Normalization, and Euclidean Base Case

Foundations under standard Lean axioms for the `(k, a)`-generalized Dunkl–Fourier transform on a
finite-dimensional real inner product space `E` (Ben Saïd–Kobayashi–Ørsted 2012,
Gorbachev–Ivanov–Tikhonov 2016, Constales–De Bie–Lian 2018, and Johansen 2016): nonzero root-system
scaling `MeasureTheory.RootSystem.scale` and `|c| ^ (-2 ⟨k⟩)` scaling of
`MeasureTheory.dunklNormConst`; admissible and uniform-kernel parameter predicates
(`MeasureTheory.IsAdmissibleDunklParam`, `MeasureTheory.HasUniformDunklKernelParams`) and
normalized measure `MeasureTheory.dunklNormMeasure`; the symmetric continuous kernel predicate
`MeasureTheory.IsDunklTransformKernel`, unitary measure rescaling
`MeasureTheory.dunklMeasureNormEquiv`, and `L¹ → L^∞` bounds on `μ_{k,a}` and `c_{k,a} • μ_{k,a}`;
and the classical Euclidean base case `(MeasureTheory.RootSystem.empty E, 0, 2)` paired with
sharpness witnesses.

## Main declarations

* `MeasureTheory.RootSystem.rootReflection_smul`, `MeasureTheory.RootSystem.scale`,
  `MeasureTheory.RootSystem.scale_roots`, `MeasureTheory.RootSystem.scale_roots_image`,
  `MeasureTheory.RootSystem.IsReflectionInvariant.scale`,
  `MeasureTheory.RootSystem.IsMultiplicity.scale`,
  `MeasureTheory.RootSystem.multiplicityIndex_scale`.
* `MeasureTheory.dunklRootWeight_scale`, `MeasureTheory.dunklDeformedDensity_scale`,
  `MeasureTheory.dunklHomogeneousDim_scale`, `MeasureTheory.IsAdmissibleDunklParam`,
  `MeasureTheory.isAdmissibleDunklParam_iff`,
  `MeasureTheory.IsAdmissibleDunklParam.isMultiplicity`,
  `MeasureTheory.IsAdmissibleDunklParam.a_pos`,
  `MeasureTheory.IsAdmissibleDunklParam.homogeneousDim_pos`,
  `MeasureTheory.IsAdmissibleDunklParam.nonneg_roots`, `MeasureTheory.IsAdmissibleDunklParam.scale`,
  `MeasureTheory.isAdmissibleDunklParam_of_a_eq_two`.
* `MeasureTheory.HasUniformDunklKernelParams`, `MeasureTheory.hasUniformDunklKernelParams_def`,
  `MeasureTheory.hasUniformDunklKernelParams_iff`,
  `MeasureTheory.HasUniformDunklKernelParams.isAdmissible`,
  `MeasureTheory.HasUniformDunklKernelParams.scale`,
  `MeasureTheory.hasUniformDunklKernelParams_of_finrank_one`,
  `MeasureTheory.hasUniformDunklKernelParams_of_a_eq_one`,
  `MeasureTheory.hasUniformDunklKernelParams_of_a_eq_two`,
  `MeasureTheory.hasUniformDunklKernelParams_of_roots_zero_two_div`,
  `MeasureTheory.hasUniformDunklKernelParams_of_k_zero_two_div`.
* `MeasureTheory.dunklNormConst`, `MeasureTheory.dunklNormConst_def`,
  `MeasureTheory.dunklNormMeasure`, `MeasureTheory.dunklNormMeasure_def`,
  `MeasureTheory.dunklNormConst_eq`, `MeasureTheory.dunklNormConst_pos`,
  `MeasureTheory.integral_exp_neg_div_dunklNormMeasure`,
  `MeasureTheory.isLocallyFiniteMeasure_dunklNormMeasure`,
  `MeasureTheory.sigmaFinite_dunklNormMeasure`, `MeasureTheory.dunklNormConst_scale`,
  `MeasureTheory.dunklNormConst_scale_two`, `MeasureTheory.isAdmissibleDunklParam_rankOne`,
  `MeasureTheory.dunklNormConst_rankOne`.
* `MeasureTheory.IsDunklTransformKernel`, `MeasureTheory.isDunklTransformKernel_def`,
  `MeasureTheory.IsDunklTransformKernel.continuous_uncurry`,
  `MeasureTheory.IsDunklTransformKernel.symm`, `MeasureTheory.IsDunklTransformKernel.zero_left`,
  `MeasureTheory.IsDunklTransformKernel.zero_right`,
  `MeasureTheory.IsDunklTransformKernel.ae_eq_integral`,
  `MeasureTheory.IsDunklTransformKernel.ae_eq_integral_of_integrable`,
  `MeasureTheory.IsDunklTransformKernel.ae_eq_integral_of_uniformBound`,
  `MeasureTheory.IsDunklTransformKernel.eLpNorm_top_le`, `MeasureTheory.dunklMeasureNormEquiv`,
  `MeasureTheory.coeFn_dunklMeasureNormEquiv`, `MeasureTheory.coeFn_dunklMeasureNormEquiv_symm`,
  `MeasureTheory.IsDunklTransformKernel.coeFn_conj_dunklMeasureNormEquiv`,
  `MeasureTheory.IsDunklTransformKernel.coeFn_conj_dunklMeasureNormEquiv_of_integrable`,
  `MeasureTheory.IsDunklTransformKernel.coeFn_conj_dunklMeasureNormEquiv_of_uniformBound`,
  `MeasureTheory.dunklNormMeasure_eLpNorm_top_le`.
* `MeasureTheory.euclideanFourierKernel`, `MeasureTheory.euclideanFourierKernel_def`,
  `MeasureTheory.euclideanFourierKernel_zero_left`,
  `MeasureTheory.euclideanFourierKernel_zero_right`, `MeasureTheory.euclideanFourierKernel_symm`,
  `MeasureTheory.norm_euclideanFourierKernel`,
  `MeasureTheory.continuous_uncurry_euclideanFourierKernel`,
  `MeasureTheory.dunklMeasure_empty_zero_two`, `MeasureTheory.dunklNormConst_empty_zero_two`,
  `MeasureTheory.euclideanDilateToDunklL2`, `MeasureTheory.euclideanNormFourierL2`,
  `MeasureTheory.isDunklTransformKernel_euclidean`,
  `MeasureTheory.not_isAdmissibleDunklParam_nonpos_a`,
  `MeasureTheory.not_isAdmissibleDunklParam_of_nonpos_dim`,
  `MeasureTheory.not_integrable_exp_neg_norm_rpow_of_nonpos_dim`,
  `MeasureTheory.dunklNormConst_eq_zero_of_nonpos_dim`,
  `MeasureTheory.not_isAdmissibleDunklParam_empty_fin_one_one`.

tex`,
Ben Saïd–Kobayashi–Ørsted (`Compos. Math.` 148 (2012), Sections 3 and 5), Rösler (`Duke Math. J.`
98 (1999)), Gorbachev–Ivanov–Tikhonov (`Int. Math. Res. Not. IMRN` 2016(23), Section 6), and
Constales–De Bie–Lian (`J. Math. Anal. Appl.` 460 (2018), Theorem 9):
* `\label{def:dt-params-and-norm}` and `\label{prop:dt-scaling-and-norm}`:
  `MeasureTheory.IsAdmissibleDunklParam`, `MeasureTheory.HasUniformDunklKernelParams`,
  `MeasureTheory.dunklNormConst`, `MeasureTheory.dunklNormMeasure`,
  `MeasureTheory.RootSystem.scale`, `MeasureTheory.IsAdmissibleDunklParam.scale`,
  `MeasureTheory.HasUniformDunklKernelParams.scale`, `MeasureTheory.dunklNormConst_scale_two`.
* `\label{def:dt-kernel-transform}` and `\label{prop:dt-endpoint-and-euclidean}`:
  `MeasureTheory.IsDunklTransformKernel`, `MeasureTheory.IsDunklTransformKernel.eLpNorm_top_le`,
  `MeasureTheory.dunklMeasureNormEquiv`, `MeasureTheory.dunklNormMeasure_eLpNorm_top_le`,
  `MeasureTheory.euclideanFourierKernel`, `MeasureTheory.euclideanNormFourierL2`,
  `MeasureTheory.isDunklTransformKernel_euclidean`.
-/

@[expose] public section

noncomputable section

open Filter Finset Function MeasureTheory Metric Module Set Topology
open scoped ENNReal NNReal Real RealInnerProductSpace FourierTransform

namespace MeasureTheory

/-! ### 1. Nonzero Scaling of Finite Euclidean Root Systems -/

namespace RootSystem

section Scale

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Scaling a root `α` by any nonzero real scalar `c ≠ 0` leaves `rootReflection (c • α)`
unchanged. -/
theorem rootReflection_smul {c : ℝ} (hc : c ≠ 0) (α x : E) :
    rootReflection (c • α) x = rootReflection α x := by
  rw [rootReflection_apply, rootReflection_apply, real_inner_smul_left, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs, smul_smul]
  have hscalar : 2 * (c * ⟪α, x⟫ / (c ^ 2 * ‖α‖ ^ 2)) * c = 2 * (⟪α, x⟫ / ‖α‖ ^ 2) := by
    calc 2 * (c * ⟪α, x⟫ / (c ^ 2 * ‖α‖ ^ 2)) * c
        = 2 * ((c ^ 2 * ⟪α, x⟫) / (c ^ 2 * ‖α‖ ^ 2)) := by
          rw [mul_assoc, ← mul_div_right_comm]; ring_nf
      _ = 2 * (⟪α, x⟫ / ‖α‖ ^ 2) := by rw [mul_div_mul_left _ _ (pow_ne_zero 2 hc)]
  rw [hscalar]

/-- Nonzero scalar rescaling `c • R` of a finite Euclidean root system `R` (`c ≠ 0`), mapping each
root `α ∈ R.roots` to `c • α`. -/
def scale (R : RootSystem E) {c : ℝ} (hc : c ≠ 0) : RootSystem E where
  roots := R.roots.map ⟨(c • ·), smul_right_injective E hc⟩
  zero_notMem := by
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, smul_eq_zero, hc, false_or,
      exists_eq_right]
    exact R.zero_notMem
  neg_mem := by
    intro β hβ; rw [Finset.mem_map] at hβ ⊢
    rcases hβ with ⟨α, hα, rfl⟩
    exact ⟨-α, R.neg_mem hα, smul_neg c α⟩
  reflection_mem := by
    intro α' hα' β' hβ'; rw [Finset.mem_map] at hα' hβ' ⊢
    rcases hα' with ⟨α, hα, rfl⟩; rcases hβ' with ⟨β, hβ, rfl⟩
    refine ⟨rootReflection α β, R.reflection_mem hα hβ, ?_⟩
    change c • rootReflection α β = rootReflection (c • α) (c • β)
    rw [rootReflection_smul hc, map_smul]

@[simp, grind =] theorem scale_roots (R : RootSystem E) {c : ℝ} (hc : c ≠ 0) :
    (R.scale hc).roots = R.roots.map ⟨(c • ·), smul_right_injective E hc⟩ := rfl

/-- Over `[DecidableEq E]`, `(R.scale hc).roots` coincides with `R.roots.image (c • ·)`. -/
theorem scale_roots_image [DecidableEq E] (R : RootSystem E) {c : ℝ} (hc : c ≠ 0) :
    (R.scale hc).roots = R.roots.image (c • ·) := by rw [scale_roots, Finset.map_eq_image]; rfl

/-- Transporting an `R`-reflection-invariant function `k` to `R.scale hc` via `α ↦ k (c⁻¹ • α)`
preserves reflection invariance. -/
theorem IsReflectionInvariant.scale {R : RootSystem E} {k : E → ℝ}
    (hk : R.IsReflectionInvariant k) {c : ℝ} (hc : c ≠ 0) :
    (R.scale hc).IsReflectionInvariant (fun α ↦ k (c⁻¹ • α)) := by
  rw [isReflectionInvariant_def]; intro α' hα' β' hβ'; rw [scale_roots, Finset.mem_map] at hα' hβ'
  rcases hα' with ⟨α, hα, rfl⟩; rcases hβ' with ⟨β, hβ, rfl⟩
  dsimp only [Function.Embedding.coeFn_mk]
  rw [rootReflection_smul hc, map_smul, inv_smul_smul₀ hc, inv_smul_smul₀ hc, hk hα hβ]

/-- Transporting a multiplicity function `k` on `R` to `R.scale hc` via `α ↦ k (c⁻¹ • α)` yields a
valid multiplicity function on `R.scale hc`. -/
theorem IsMultiplicity.scale {R : RootSystem E} {k : E → ℝ}
    (hk : R.IsMultiplicity k) {c : ℝ} (hc : c ≠ 0) :
    (R.scale hc).IsMultiplicity (fun α ↦ k (c⁻¹ • α)) where
  nonneg := by
    intro α' hα'; rw [scale_roots, Finset.mem_map] at hα'; rcases hα' with ⟨α, hα, rfl⟩
    dsimp only [Function.Embedding.coeFn_mk]; rw [inv_smul_smul₀ hc]; exact hk.nonneg hα
  reflectionInvariant := hk.reflectionInvariant.scale hc

@[simp] theorem multiplicityIndex_scale (R : RootSystem E) (k : E → ℝ) {c : ℝ} (hc : c ≠ 0) :
    (R.scale hc).multiplicityIndex (fun α ↦ k (c⁻¹ • α)) = R.multiplicityIndex k := by
  rw [multiplicityIndex_def, multiplicityIndex_def, scale_roots, Finset.sum_map]
  congr 1; refine Finset.sum_congr rfl fun α _ ↦ ?_
  dsimp only [Function.Embedding.coeFn_mk]; rw [inv_smul_smul₀ hc]

end Scale

end RootSystem

/-! ### 2. Admissible Parameters, Uniform-Kernel Regimes, and Deformed Gaussian Normalization -/

section ScalingAndParameters

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Under root-system scaling `R.scale hc`, `dunklRootWeight` scales by
`|c| ^ (2 * R.multiplicityIndex k)`. -/
theorem dunklRootWeight_scale (R : RootSystem E) (k : E → ℝ) {c : ℝ} (hc : c ≠ 0) (x : E) :
    dunklRootWeight (R.scale hc) (fun α ↦ k (c⁻¹ • α)) x =
      |c| ^ (2 * R.multiplicityIndex k) * dunklRootWeight R k x := by
  have hc_pos : 0 < |c| := abs_pos.mpr hc
  rw [dunklRootWeight_def, dunklRootWeight_def, R.scale_roots hc, Finset.prod_map,
    R.two_mul_multiplicityIndex k, Real.rpow_sum_of_pos hc_pos, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun α _ ↦ ?_
  dsimp only [Function.Embedding.coeFn_mk]
  rw [inv_smul_smul₀ hc, real_inner_smul_left, abs_mul, Real.mul_rpow hc_pos.le (abs_nonneg _)]

/-- Under root-system scaling `R.scale hc`, `dunklDeformedDensity` scales by
`|c| ^ (2 * R.multiplicityIndex k)`. -/
theorem dunklDeformedDensity_scale (R : RootSystem E) (k : E → ℝ) (a : ℝ) {c : ℝ}
    (hc : c ≠ 0) (x : E) :
    dunklDeformedDensity (R.scale hc) (fun α ↦ k (c⁻¹ • α)) a x =
      |c| ^ (2 * R.multiplicityIndex k) * dunklDeformedDensity R k a x := by
  rw [dunklDeformedDensity_def, dunklDeformedDensity_def, dunklRootWeight_scale R k hc x]; ring

@[simp]
theorem dunklHomogeneousDim_scale (R : RootSystem E) (k : E → ℝ) (a : ℝ) {c : ℝ}
    (hc : c ≠ 0) :
    dunklHomogeneousDim (R.scale hc) (fun α ↦ k (c⁻¹ • α)) a = dunklHomogeneousDim R k a := by
  rw [dunklHomogeneousDim_def, dunklHomogeneousDim_def, R.multiplicityIndex_scale k hc]

/-- Admissible `(k, a)`-Dunkl parameter triple on a real inner product space `E`: `k` is a
nonnegative `R`-reflection-invariant multiplicity function on `R`, `0 < a`, and the
`(k, a)`-homogeneous dimension `d_{k,a} = 2 ⟨k⟩ + finrank ℝ E + a - 2` is strictly positive. -/
def IsAdmissibleDunklParam (R : RootSystem E) (k : E → ℝ) (a : ℝ) : Prop :=
  R.IsMultiplicity k ∧ 0 < a ∧ 0 < dunklHomogeneousDim R k a

@[simp, grind =] theorem isAdmissibleDunklParam_iff (R : RootSystem E) (k : E → ℝ) (a : ℝ) :
    IsAdmissibleDunklParam R k a ↔
      R.IsMultiplicity k ∧ 0 < a ∧ 0 < dunklHomogeneousDim R k a := Iff.rfl

theorem IsAdmissibleDunklParam.isMultiplicity {R : RootSystem E} {k : E → ℝ} {a : ℝ}
    (h : IsAdmissibleDunklParam R k a) : R.IsMultiplicity k := h.1

theorem IsAdmissibleDunklParam.a_pos {R : RootSystem E} {k : E → ℝ} {a : ℝ}
    (h : IsAdmissibleDunklParam R k a) : 0 < a := h.2.1

theorem IsAdmissibleDunklParam.homogeneousDim_pos {R : RootSystem E} {k : E → ℝ} {a : ℝ}
    (h : IsAdmissibleDunklParam R k a) : 0 < dunklHomogeneousDim R k a := h.2.2

theorem IsAdmissibleDunklParam.nonneg_roots {R : RootSystem E} {k : E → ℝ} {a : ℝ}
    (h : IsAdmissibleDunklParam R k a) (α : E) (hα : α ∈ R.roots) : 0 ≤ k α := h.1.nonneg hα

/-- Admissibility of `(R, k, a)` is preserved under nonzero root-system scaling `R.scale hc`. -/
theorem IsAdmissibleDunklParam.scale {R : RootSystem E} {k : E → ℝ} {a : ℝ}
    (h : IsAdmissibleDunklParam R k a) {c : ℝ} (hc : c ≠ 0) :
    IsAdmissibleDunklParam (R.scale hc) (fun α ↦ k (c⁻¹ • α)) a :=
  ⟨h.isMultiplicity.scale hc, h.a_pos, by
    rw [dunklHomogeneousDim_scale]; exact h.homogeneousDim_pos⟩

/-- On any nontrivial finite-dimensional real inner product space `E`, every multiplicity function
`k` on `R` defines an admissible classical Dunkl parameter triple at `a = 2`. -/
theorem isAdmissibleDunklParam_of_a_eq_two [FiniteDimensional ℝ E] [Nontrivial E]
    {R : RootSystem E} {k : E → ℝ} (hk : R.IsMultiplicity k) :
    IsAdmissibleDunklParam R k 2 := by
  refine ⟨hk, zero_lt_two, ?_⟩; rw [dunklHomogeneousDim_def]
  have h1 : 0 ≤ R.multiplicityIndex k := R.multiplicityIndex_nonneg hk
  have h2 : (1 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := Nat.one_le_cast.mpr Module.finrank_pos
  linarith

/-- Sharpness of `0 < a` in `IsAdmissibleDunklParam`: no parameter triple with `a ≤ 0` is
admissible. -/
theorem not_isAdmissibleDunklParam_nonpos_a {R : RootSystem E} {k : E → ℝ} {a : ℝ}
    (ha : a ≤ 0) : ¬ IsAdmissibleDunklParam R k a := fun h ↦ h.a_pos.not_ge ha

/-- Sharpness of `0 < d_{k,a}` in `IsAdmissibleDunklParam`: no parameter triple with
`dunklHomogeneousDim R k a ≤ 0` is admissible. -/
theorem not_isAdmissibleDunklParam_of_nonpos_dim {R : RootSystem E} {k : E → ℝ} {a : ℝ}
    (hd : dunklHomogeneousDim R k a ≤ 0) : ¬ IsAdmissibleDunklParam R k a :=
  fun h ↦ h.homogeneousDim_pos.not_ge hd

/-- Parameter regimes under which the `(k, a)`-generalized Fourier kernel `B_{k,a}` is uniformly
bounded on `E × E` (Ben Saïd–Kobayashi–Ørsted 2012, Theorem 5.11; Rösler 1999, Corollary 5.3;
Gorbachev–Ivanov–Tikhonov 2016, Section 6; Constales–De Bie–Lian 2018, Theorem 9): `(R, k, a)` is
admissible and at least one of the four proved regimes holds:
`finrank ℝ E = 1` with `0 ≤ a + 4 ⟨k⟩ - 2`, or `a = 1` with `0 ≤ 2 ⟨k⟩ + finrank ℝ E - 2`, or
`a = 2`, or `k = 0` on `R.roots` with `a = 2 / m` for some `0 < m`. -/
def HasUniformDunklKernelParams (R : RootSystem E) (k : E → ℝ) (a : ℝ) : Prop :=
  IsAdmissibleDunklParam R k a ∧
    ((Module.finrank ℝ E = 1 ∧ 0 ≤ a + 4 * R.multiplicityIndex k - 2) ∨
      (a = 1 ∧ 0 ≤ 2 * R.multiplicityIndex k + (Module.finrank ℝ E : ℝ) - 2) ∨
      a = 2 ∨
      ((∀ α ∈ R.roots, k α = 0) ∧ ∃ m : ℕ, 0 < m ∧ a = 2 / (m : ℝ)))

theorem hasUniformDunklKernelParams_def (R : RootSystem E) (k : E → ℝ) (a : ℝ) :
    HasUniformDunklKernelParams R k a ↔
      IsAdmissibleDunklParam R k a ∧
        ((Module.finrank ℝ E = 1 ∧ 0 ≤ a + 4 * R.multiplicityIndex k - 2) ∨
          (a = 1 ∧ 0 ≤ 2 * R.multiplicityIndex k + (Module.finrank ℝ E : ℝ) - 2) ∨
          a = 2 ∨
          ((∀ α ∈ R.roots, k α = 0) ∧ ∃ m : ℕ, 0 < m ∧ a = 2 / (m : ℝ))) := Iff.rfl

@[simp, grind =]
theorem hasUniformDunklKernelParams_iff (R : RootSystem E) (k : E → ℝ) (a : ℝ) :
    HasUniformDunklKernelParams R k a ↔
      IsAdmissibleDunklParam R k a ∧
        ((Module.finrank ℝ E = 1 ∧ 0 ≤ a + 4 * R.multiplicityIndex k - 2) ∨
          (a = 1 ∧ 0 ≤ 2 * R.multiplicityIndex k + (Module.finrank ℝ E : ℝ) - 2) ∨
          a = 2 ∨
          ((∀ α ∈ R.roots, k α = 0) ∧ ∃ m : ℕ, 0 < m ∧ a = 2 / (m : ℝ))) := Iff.rfl

theorem HasUniformDunklKernelParams.isAdmissible {R : RootSystem E} {k : E → ℝ} {a : ℝ}
    (h : HasUniformDunklKernelParams R k a) : IsAdmissibleDunklParam R k a := h.1

/-- Uniform-kernel parameter membership is preserved under nonzero root-system scaling
`R.scale hc`. -/
theorem HasUniformDunklKernelParams.scale {R : RootSystem E} {k : E → ℝ} {a : ℝ}
    (h : HasUniformDunklKernelParams R k a) {c : ℝ} (hc : c ≠ 0) :
    HasUniformDunklKernelParams (R.scale hc) (fun α ↦ k (c⁻¹ • α)) a := by
  refine ⟨h.isAdmissible.scale hc, ?_⟩
  rw [RootSystem.multiplicityIndex_scale]
  rcases h.2 with h1 | h2 | h3 | ⟨hk0, hm⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (Or.inl h3))
  · refine Or.inr (Or.inr (Or.inr ⟨fun α' hα' ↦ ?_, hm⟩))
    rw [RootSystem.scale_roots, Finset.mem_map] at hα'
    rcases hα' with ⟨α, hα, rfl⟩
    dsimp only [Function.Embedding.coeFn_mk]
    rw [inv_smul_smul₀ hc]
    exact hk0 α hα

/-- Constructor for `HasUniformDunklKernelParams` when `Module.finrank ℝ E = 1` and
`0 ≤ a + 4 ⟨k⟩ - 2` (Ben Saïd–Kobayashi–Ørsted 2012, Theorem 5.11). -/
theorem hasUniformDunklKernelParams_of_finrank_one {R : RootSystem E} {k : E → ℝ} {a : ℝ}
    (h : IsAdmissibleDunklParam R k a) (hdim : Module.finrank ℝ E = 1)
    (hbound : 0 ≤ a + 4 * R.multiplicityIndex k - 2) :
    HasUniformDunklKernelParams R k a := ⟨h, Or.inl ⟨hdim, hbound⟩⟩

/-- Constructor for `HasUniformDunklKernelParams` when `a = 1` and `0 ≤ 2 ⟨k⟩ + finrank ℝ E - 2`. -/
theorem hasUniformDunklKernelParams_of_a_eq_one {R : RootSystem E} {k : E → ℝ} {a : ℝ}
    (h : IsAdmissibleDunklParam R k a) (ha : a = 1)
    (hd : 0 ≤ 2 * R.multiplicityIndex k + (Module.finrank ℝ E : ℝ) - 2) :
    HasUniformDunklKernelParams R k a := ⟨h, Or.inr (Or.inl ⟨ha, hd⟩)⟩

/-- Constructor for `HasUniformDunklKernelParams` in the classical Dunkl regime `a = 2`. -/
theorem hasUniformDunklKernelParams_of_a_eq_two {R : RootSystem E} {k : E → ℝ} {a : ℝ}
    (h : IsAdmissibleDunklParam R k a) (ha : a = 2) :
    HasUniformDunklKernelParams R k a := ⟨h, Or.inr (Or.inr (Or.inl ha))⟩

/-- Constructor for `HasUniformDunklKernelParams` when `∀ α ∈ R.roots, k α = 0` and `a = 2 / m`
(`0 < m`). -/
theorem hasUniformDunklKernelParams_of_roots_zero_two_div {R : RootSystem E} {k : E → ℝ}
    {a : ℝ} (h : IsAdmissibleDunklParam R k a) (hk : ∀ α ∈ R.roots, k α = 0) {m : ℕ} (hm : 0 < m)
    (ha : a = 2 / (m : ℝ)) :
    HasUniformDunklKernelParams R k a := ⟨h, Or.inr (Or.inr (Or.inr ⟨hk, m, hm, ha⟩))⟩

/-- Constructor for `HasUniformDunklKernelParams` when `k = 0` and `a = 2 / m` (`0 < m`). -/
theorem hasUniformDunklKernelParams_of_k_zero_two_div {R : RootSystem E} {k : E → ℝ} {a : ℝ}
    (h : IsAdmissibleDunklParam R k a) (hk : k = 0) {m : ℕ} (hm : 0 < m) (ha : a = 2 / (m : ℝ)) :
    HasUniformDunklKernelParams R k a :=
  hasUniformDunklKernelParams_of_roots_zero_two_div h (fun α _ ↦ by simp [hk]) hm ha

end ScalingAndParameters

section Normalization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The `(k, a)`-Dunkl deformed Gaussian normalization constant
`c_{k,a} = (∫ x : E, exp (-‖x‖ ^ a / a) ∂(dunklMeasure R k a))⁻¹`. -/
def dunklNormConst (R : RootSystem E) (k : E → ℝ) (a : ℝ) : ℝ :=
  (∫ x : E, Real.exp (-‖x‖ ^ a / a) ∂(dunklMeasure R k a))⁻¹

theorem dunklNormConst_def (R : RootSystem E) (k : E → ℝ) (a : ℝ) :
    dunklNormConst R k a = (∫ x : E, Real.exp (-‖x‖ ^ a / a) ∂(dunklMeasure R k a))⁻¹ := rfl

/-- The normalized `(k, a)`-Dunkl measure `c_{k,a} • μ_{k,a}` on `E`. -/
def dunklNormMeasure (R : RootSystem E) (k : E → ℝ) (a : ℝ) : Measure E :=
  ENNReal.ofReal (dunklNormConst R k a) • dunklMeasure R k a

theorem dunklNormMeasure_def (R : RootSystem E) (k : E → ℝ) (a : ℝ) :
    dunklNormMeasure R k a = ENNReal.ofReal (dunklNormConst R k a) • dunklMeasure R k a := rfl

/-- Closed-form radial Gamma evaluation of `dunklNormConst R k a` on a nontrivial space `E` for
admissible parameters `(R, k, a)`:
`c_{k,a} = ((ω_k.toReal / a) * a ^ (d_{k,a} / a) * Γ(d_{k,a} / a))⁻¹`. -/
theorem dunklNormConst_eq [Nontrivial E] {R : RootSystem E} {k : E → ℝ} {a : ℝ}
    (h : IsAdmissibleDunklParam R k a) :
    dunklNormConst R k a =
      ((dunklAngularMass R k).toReal / a * a ^ (dunklHomogeneousDim R k a / a) *
        Real.Gamma (dunklHomogeneousDim R k a / a))⁻¹ := by
  have ha : 0 < a := h.a_pos
  have hcongr : (fun x : E ↦ Real.exp (-‖x‖ ^ a / a)) = fun x : E ↦ Real.exp (-a⁻¹ * ‖x‖ ^ a) :=
    funext fun x ↦ by ring_nf
  rw [dunklNormConst_def, hcongr,
    integral_exp_neg_norm_rpow_dunklMeasure R h.nonneg_roots ha h.homogeneousDim_pos
      (inv_pos.mpr ha)]
  congr 3
  rw [Real.inv_rpow ha.le, ← Real.rpow_neg ha.le, neg_div, neg_neg]

/-- Strict positivity `0 < dunklNormConst R k a` on any nontrivial space `E` for admissible
parameters `(R, k, a)`. -/
theorem dunklNormConst_pos [Nontrivial E] {R : RootSystem E} {k : E → ℝ} {a : ℝ}
    (h : IsAdmissibleDunklParam R k a) : 0 < dunklNormConst R k a := by
  rw [dunklNormConst_eq h]
  have hω : 0 < (dunklAngularMass R k).toReal :=
    ENNReal.toReal_pos (dunklAngularMass_pos R k).ne' (dunklAngularMass_lt_top R h.nonneg_roots).ne
  have ha : 0 < a := h.a_pos
  have hΓ : 0 < Real.Gamma (dunklHomogeneousDim R k a / a) :=
    Real.Gamma_pos_of_pos (div_pos h.homogeneousDim_pos ha)
  positivity

/-- The deformed Gaussian `x ↦ exp (-‖x‖ ^ a / a)` integrates to `1` against
`dunklNormMeasure R k a` when `[Nontrivial E]` and `IsAdmissibleDunklParam R k a`. -/
theorem integral_exp_neg_div_dunklNormMeasure [Nontrivial E] {R : RootSystem E} {k : E → ℝ}
    {a : ℝ} (h : IsAdmissibleDunklParam R k a) :
    ∫ x : E, Real.exp (-‖x‖ ^ a / a) ∂(dunklNormMeasure R k a) = 1 := by
  have hc : 0 < dunklNormConst R k a := dunklNormConst_pos h
  have hint_pos : 0 < ∫ x : E, Real.exp (-‖x‖ ^ a / a) ∂(dunklMeasure R k a) := inv_pos.mp hc
  rw [dunklNormMeasure_def, integral_smul_measure, ENNReal.toReal_ofReal hc.le, smul_eq_mul,
    dunklNormConst_def, inv_mul_cancel₀ hint_pos.ne']

/-- Local finiteness of `dunklNormMeasure R k a` for admissible parameters. -/
theorem isLocallyFiniteMeasure_dunklNormMeasure {R : RootSystem E} {k : E → ℝ} {a : ℝ}
    (h : IsAdmissibleDunklParam R k a) : IsLocallyFiniteMeasure (dunklNormMeasure R k a) := by
  have hloc := isLocallyFiniteMeasure_dunklMeasure R h.nonneg_roots h.homogeneousDim_pos
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨U, hU_mem, hU_lt⟩ := hloc.finiteAtNhds x
  refine ⟨U, hU_mem, ?_⟩
  rw [dunklNormMeasure_def, smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hU_lt

/-- `σ`-finiteness of `dunklNormMeasure R k a` for admissible parameters. -/
theorem sigmaFinite_dunklNormMeasure {R : RootSystem E} {k : E → ℝ} {a : ℝ}
    (h : IsAdmissibleDunklParam R k a) : SigmaFinite (dunklNormMeasure R k a) := by
  have := isLocallyFiniteMeasure_dunklNormMeasure h
  infer_instance

/-- Under nonzero root-system scaling `R.scale hc`, `dunklNormConst` scales by
`|c| ^ (-2 * R.multiplicityIndex k)` for every `a : ℝ`. -/
theorem dunklNormConst_scale (R : RootSystem E) (k : E → ℝ) (a : ℝ) {c : ℝ} (hc : c ≠ 0) :
    dunklNormConst (R.scale hc) (fun α ↦ k (c⁻¹ • α)) a =
      |c| ^ (-2 * R.multiplicityIndex k) * dunklNormConst R k a := by
  rw [dunklNormConst_def, dunklNormConst_def, integral_dunklMeasure, integral_dunklMeasure]
  simp_rw [dunklDeformedDensity_scale R k a hc, smul_eq_mul, mul_assoc]
  rw [integral_const_mul, mul_inv, ← Real.rpow_neg (abs_nonneg c), neg_mul]

/-- Specialization of `dunklNormConst_scale` to the classical Dunkl case `a = 2`:
`dunklNormConst (R.scale hc) (fun α ↦ k (c⁻¹ • α)) 2 = |c| ^ (-2 ⟨k⟩) * dunklNormConst R k 2`. -/
theorem dunklNormConst_scale_two (R : RootSystem E) (k : E → ℝ) {c : ℝ} (hc : c ≠ 0) :
    dunklNormConst (R.scale hc) (fun α ↦ k (c⁻¹ • α)) 2 =
      |c| ^ (-2 * R.multiplicityIndex k) * dunklNormConst R k 2 :=
  dunklNormConst_scale R k 2 hc

/-- **Sharpness of `0 < d_{k,a}` for deformed Gaussian integrability**: on any nontrivial space `E`,
if `0 < a` and `dunklHomogeneousDim R k a ≤ 0`, then `x ↦ exp (-b * ‖x‖ ^ a)` fails to be
integrable with respect to `dunklMeasure R k a` for every `b : ℝ`. -/
theorem not_integrable_exp_neg_norm_rpow_of_nonpos_dim [Nontrivial E] (R : RootSystem E)
    (k : E → ℝ) {a : ℝ} (ha : 0 < a) (hd : dunklHomogeneousDim R k a ≤ 0) (b : ℝ) :
    ¬ Integrable (fun x : E ↦ Real.exp (-b * ‖x‖ ^ a)) (dunklMeasure R k a) := by
  intro hint
  have hfin : ∫⁻ x in Metric.ball (0 : E) 1,
      ENNReal.ofReal ‖Real.exp (-b * ‖x‖ ^ a)‖ ∂(dunklMeasure R k a) < ⊤ :=
    (hasFiniteIntegral_iff_norm _).mp (hint.integrableOn (s := Metric.ball (0 : E) 1)).2
  have hlow : ∀ x ∈ Metric.ball (0 : E) 1,
      ENNReal.ofReal (Real.exp (-|b|)) ≤ ENNReal.ofReal ‖Real.exp (-b * ‖x‖ ^ a)‖ := by
    intro x hx; rw [mem_ball_zero_iff] at hx; rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have hrpow : ‖x‖ ^ a ≤ 1 := Real.rpow_le_one (norm_nonneg x) hx.le ha.le
    have hmul : b * ‖x‖ ^ a ≤ |b| := calc
      b * ‖x‖ ^ a ≤ |b| * ‖x‖ ^ a :=
        mul_le_mul_of_nonneg_right (le_abs_self b) (Real.rpow_nonneg (norm_nonneg x) a)
      _ ≤ |b| * 1 := mul_le_mul_of_nonneg_left hrpow (abs_nonneg b)
      _ = |b| := mul_one |b|
    linarith
  have htop : ∫⁻ _ in Metric.ball (0 : E) 1,
      ENNReal.ofReal (Real.exp (-|b|)) ∂(dunklMeasure R k a) = ⊤ := by
    rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      dunklMeasure_ball_eq_top_of_nonpos R k a hd zero_lt_one]
    exact ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  exact (htop.symm.trans_le (setLIntegral_mono' measurableSet_ball hlow)).not_gt hfin

/-- When `[Nontrivial E]`, `0 < a`, and `dunklHomogeneousDim R k a ≤ 0`, the unguarded Bochner
integral in `dunklNormConst R k a` vanishes by non-integrability, so `dunklNormConst R k a = 0`. -/
theorem dunklNormConst_eq_zero_of_nonpos_dim [Nontrivial E] (R : RootSystem E) (k : E → ℝ)
    {a : ℝ} (ha : 0 < a) (hd : dunklHomogeneousDim R k a ≤ 0) :
    dunklNormConst R k a = 0 := by
  have hcongr : (fun x : E ↦ Real.exp (-‖x‖ ^ a / a)) = fun x : E ↦ Real.exp (-a⁻¹ * ‖x‖ ^ a) :=
    funext fun x ↦ by ring_nf
  rw [dunklNormConst_def, hcongr,
    integral_undef (not_integrable_exp_neg_norm_rpow_of_nonpos_dim R k ha hd a⁻¹), inv_zero]

end Normalization

section RankOneNorm

/-- Admissibility criterion for `RootSystem.rankOne` on `EuclideanSpace ℝ (Fin 1)` with
constant multiplicity `fun _ ↦ κ`. -/
theorem isAdmissibleDunklParam_rankOne {κ a : ℝ} (hκ : 0 ≤ κ) (ha : 0 < a)
    (hd : 0 < 2 * κ + a - 1) : IsAdmissibleDunklParam RootSystem.rankOne (fun _ ↦ κ) a := by
  refine ⟨RootSystem.isMultiplicity_const RootSystem.rankOne hκ, ha, ?_⟩
  rw [dunklHomogeneousDim_def, RootSystem.multiplicityIndex_rankOne_const,
    finrank_euclideanSpace_fin, Nat.cast_one]; linarith

/-- Explicit Gamma formula for `dunklNormConst` on `EuclideanSpace ℝ (Fin 1)` for
`RootSystem.rankOne` and constant multiplicity `κ` (`0 ≤ κ`, `0 < a`, `0 < 2 * κ + a - 1`). -/
theorem dunklNormConst_rankOne {κ a : ℝ} (hκ : 0 ≤ κ) (ha : 0 < a) (hd : 0 < 2 * κ + a - 1) :
    dunklNormConst RootSystem.rankOne (fun _ ↦ κ) a =
      (2 / a * a ^ ((2 * κ + a - 1) / a) * Real.Gamma ((2 * κ + a - 1) / a))⁻¹ := by
  have hadm := isAdmissibleDunklParam_rankOne hκ ha hd
  have hdim : dunklHomogeneousDim RootSystem.rankOne (fun _ ↦ κ) a = 2 * κ + a - 1 := by
    rw [dunklHomogeneousDim_def, RootSystem.multiplicityIndex_rankOne_const,
      finrank_euclideanSpace_fin, Nat.cast_one]; ring
  rw [dunklNormConst_eq hadm, dunklAngularMass_rankOne, hdim]; norm_num

/-- Concrete boundary failure in dimension `1`: `(empty (EuclideanSpace ℝ (Fin 1)), 0, 1)` has
`d_{0,1} = 0` and is therefore not admissible. -/
theorem not_isAdmissibleDunklParam_empty_fin_one_one :
    ¬ IsAdmissibleDunklParam (RootSystem.empty (EuclideanSpace ℝ (Fin 1))) 0 1 := by
  refine not_isAdmissibleDunklParam_of_nonpos_dim ?_
  rw [dunklHomogeneousDim_def, RootSystem.multiplicityIndex_zero, finrank_euclideanSpace_fin,
    Nat.cast_one]; norm_num

end RankOneNorm

/-! ### 3. Integral-Kernel Transform Predicate and Measure-Rescaled `L²` Transfer -/

section TransformKernel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Predicate asserting that a unitary operator `U` on `L²(dunklMeasure R k a)` has continuous
symmetric integral kernel `B : E × E → ℂ` normalized by `B(0, x) = 1` such that for every
bounded-support function `f ∈ L¹(μ_{k,a}) ∩ L²(μ_{k,a})`, the product `x ↦ B ξ x * f x` is
`μ_{k,a}`-integrable for every `ξ : E` and `(U f) ξ = c_{k,a} * ∫ x, B ξ x * f x ∂μ_{k,a}`
a.e. -/
def IsDunklTransformKernel (R : RootSystem E) (k : E → ℝ) (a : ℝ)
    (U : Lp ℂ 2 (dunklMeasure R k a) ≃ₗᵢ[ℂ] Lp ℂ 2 (dunklMeasure R k a))
    (B : E → E → ℂ) : Prop :=
  Continuous (Function.uncurry B) ∧
    (∀ ξ x : E, B ξ x = B x ξ) ∧
    (∀ x : E, B 0 x = 1) ∧
    (∀ f : Lp ℂ 2 (dunklMeasure R k a), Integrable (f : E → ℂ) (dunklMeasure R k a) →
      (∃ r : ℝ, ∀ᵐ x ∂(dunklMeasure R k a), r < ‖x‖ → f x = 0) →
      (∀ ξ : E, Integrable (fun x ↦ B ξ x * f x) (dunklMeasure R k a)) ∧
      (U f : E → ℂ) =ᵐ[dunklMeasure R k a] fun ξ ↦
        (dunklNormConst R k a : ℂ) * ∫ x, B ξ x * f x ∂(dunklMeasure R k a))

theorem isDunklTransformKernel_def (R : RootSystem E) (k : E → ℝ) (a : ℝ)
    (U : Lp ℂ 2 (dunklMeasure R k a) ≃ₗᵢ[ℂ] Lp ℂ 2 (dunklMeasure R k a)) (B : E → E → ℂ) :
    IsDunklTransformKernel R k a U B ↔
      Continuous (Function.uncurry B) ∧
        (∀ ξ x : E, B ξ x = B x ξ) ∧
        (∀ x : E, B 0 x = 1) ∧
        (∀ f : Lp ℂ 2 (dunklMeasure R k a), Integrable (f : E → ℂ) (dunklMeasure R k a) →
          (∃ r : ℝ, ∀ᵐ x ∂(dunklMeasure R k a), r < ‖x‖ → f x = 0) →
          (∀ ξ : E, Integrable (fun x ↦ B ξ x * f x) (dunklMeasure R k a)) ∧
          (U f : E → ℂ) =ᵐ[dunklMeasure R k a] fun ξ ↦
            (dunklNormConst R k a : ℂ) * ∫ x, B ξ x * f x ∂(dunklMeasure R k a)) := Iff.rfl

theorem IsDunklTransformKernel.continuous_uncurry {R : RootSystem E} {k : E → ℝ} {a : ℝ}
    {U : Lp ℂ 2 (dunklMeasure R k a) ≃ₗᵢ[ℂ] Lp ℂ 2 (dunklMeasure R k a)} {B : E → E → ℂ}
    (h : IsDunklTransformKernel R k a U B) : Continuous (Function.uncurry B) := h.1

theorem IsDunklTransformKernel.symm {R : RootSystem E} {k : E → ℝ} {a : ℝ}
    {U : Lp ℂ 2 (dunklMeasure R k a) ≃ₗᵢ[ℂ] Lp ℂ 2 (dunklMeasure R k a)} {B : E → E → ℂ}
    (h : IsDunklTransformKernel R k a U B) (ξ x : E) : B ξ x = B x ξ := h.2.1 ξ x

theorem IsDunklTransformKernel.zero_left {R : RootSystem E} {k : E → ℝ} {a : ℝ}
    {U : Lp ℂ 2 (dunklMeasure R k a) ≃ₗᵢ[ℂ] Lp ℂ 2 (dunklMeasure R k a)} {B : E → E → ℂ}
    (h : IsDunklTransformKernel R k a U B) (x : E) : B 0 x = 1 := h.2.2.1 x

theorem IsDunklTransformKernel.zero_right {R : RootSystem E} {k : E → ℝ} {a : ℝ}
    {U : Lp ℂ 2 (dunklMeasure R k a) ≃ₗᵢ[ℂ] Lp ℂ 2 (dunklMeasure R k a)} {B : E → E → ℂ}
    (h : IsDunklTransformKernel R k a U B) (ξ : E) : B ξ 0 = 1 := by rw [h.symm, h.zero_left]

theorem IsDunklTransformKernel.ae_eq_integral {R : RootSystem E} {k : E → ℝ} {a : ℝ}
    {U : Lp ℂ 2 (dunklMeasure R k a) ≃ₗᵢ[ℂ] Lp ℂ 2 (dunklMeasure R k a)} {B : E → E → ℂ}
    (h : IsDunklTransformKernel R k a U B) (f : Lp ℂ 2 (dunklMeasure R k a))
    (hf : Integrable (f : E → ℂ) (dunklMeasure R k a))
    (hsupp : ∃ r : ℝ, ∀ᵐ x ∂(dunklMeasure R k a), r < ‖x‖ → f x = 0) :
    (U f : E → ℂ) =ᵐ[dunklMeasure R k a] fun ξ ↦
      (dunklNormConst R k a : ℂ) * ∫ x, B ξ x * f x ∂(dunklMeasure R k a) :=
  (h.2.2.2 f hf hsupp).2

/-- **Extension of the integral representation by dominated convergence**: if
`IsDunklTransformKernel R k a U B`, `f ∈ L¹(μ_{k,a}) ∩ L²(μ_{k,a})`, and
`x ↦ B ξ x * f x` is `μ_{k,a}`-integrable for `μ_{k,a}`-a.e. `ξ`, then `(U f) ξ` agrees a.e.
with `(dunklNormConst R k a : ℂ) * ∫ x, B ξ x * f x ∂μ_{k,a}`. -/
theorem IsDunklTransformKernel.ae_eq_integral_of_integrable {R : RootSystem E} {k : E → ℝ}
    {a : ℝ} {U : Lp ℂ 2 (dunklMeasure R k a) ≃ₗᵢ[ℂ] Lp ℂ 2 (dunklMeasure R k a)} {B : E → E → ℂ}
    (h : IsDunklTransformKernel R k a U B) (f : Lp ℂ 2 (dunklMeasure R k a))
    (hf : Integrable (f : E → ℂ) (dunklMeasure R k a))
    (hBf : ∀ᵐ ξ ∂(dunklMeasure R k a),
      Integrable (fun x ↦ B ξ x * f x) (dunklMeasure R k a)) :
    (U f : E → ℂ) =ᵐ[dunklMeasure R k a] fun ξ ↦
      (dunklNormConst R k a : ℂ) * ∫ x, B ξ x * f x ∂(dunklMeasure R k a) := by
  let μ := dunklMeasure R k a
  let fn_fun : ℕ → E → ℂ := fun n ↦ (Metric.closedBall (0 : E) (n : ℝ)).indicator (f : E → ℂ)
  have hfn_mem (n : ℕ) : MemLp (fn_fun n) 2 μ :=
    (Lp.memLp f).indicator measurableSet_closedBall.nullMeasurableSet
  let fn : ℕ → Lp ℂ 2 μ := fun n ↦ (hfn_mem n).toLp (fn_fun n)
  have hfn_int (n : ℕ) : Integrable (fn n : E → ℂ) μ :=
    (hf.indicator measurableSet_closedBall).congr (hfn_mem n).coeFn_toLp.symm
  have hfn_supp (n : ℕ) : ∃ r : ℝ, ∀ᵐ x ∂μ, r < ‖x‖ → (fn n : E → ℂ) x = 0 := by
    refine ⟨(n : ℝ), ?_⟩
    filter_upwards [(hfn_mem n).coeFn_toLp] with x hx hnx
    rw [hx]
    refine Set.indicator_of_notMem (fun hmem ↦ not_le.mpr hnx ?_) _
    simpa [Metric.mem_closedBall, dist_zero_right] using hmem
  have hfn_eq (n : ℕ) : (U (fn n) : E → ℂ) =ᵐ[μ]
      fun ξ ↦ (dunklNormConst R k a : ℂ) * ∫ x, B ξ x * fn_fun n x ∂μ := by
    refine (h.ae_eq_integral (fn n) (hfn_int n) (hfn_supp n)).trans (ae_of_all _ fun ξ ↦ ?_)
    dsimp only
    congr 1
    exact integral_congr_ae ((hfn_mem n).coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx])
  have hpt_lim (x : E) : Tendsto (fun n : ℕ ↦ fn_fun n x) atTop (𝓝 ((f : E → ℂ) x)) := by
    obtain ⟨N, hN⟩ := exists_nat_ge ‖x‖
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    have hmem : x ∈ Metric.closedBall (0 : E) (n : ℝ) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hN.trans (Nat.cast_le.mpr hn)
    simp [fn_fun, hmem]
  have hLp_tendsto : Tendsto fn atTop (𝓝 f) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    refine (TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (C := 1) ENNReal.ofNat_ne_top
      (Eventually.of_forall fun n ↦ (hfn_mem n).aestronglyMeasurable) (Lp.memLp f)
      (Eventually.of_forall fun n ↦ ae_of_all _ fun x ↦ ?_)
      (ae_of_all _ hpt_lim)).congr fun n ↦ eLpNorm_congr_ae ?_
    · change ‖fn_fun n x - (f : E → ℂ) x‖ₑ ≤ (1 : ℝ≥0) * ‖(f : E → ℂ) x‖ₑ
      by_cases hx : x ∈ Metric.closedBall (0 : E) (n : ℝ) <;> simp [fn_fun, hx]
    · filter_upwards [(hfn_mem n).coeFn_toLp] with x hx
      dsimp only [fn]
      simp [hx]
  obtain ⟨ψ, hψ_mono, hψ_ae⟩ := (tendstoInMeasure_of_tendsto_Lp
    ((U.continuous.tendsto f).comp hLp_tendsto)).exists_seq_tendsto_ae
  have hint_tendsto (ξ : E) (hBξ : Integrable (fun x ↦ B ξ x * (f : E → ℂ) x) μ) :
      Tendsto (fun n : ℕ ↦ (dunklNormConst R k a : ℂ) * ∫ x, B ξ x * fn_fun n x ∂μ) atTop
        (𝓝 ((dunklNormConst R k a : ℂ) * ∫ x, B ξ x * (f : E → ℂ) x ∂μ)) := by
    refine tendsto_const_nhds.mul ?_
    have hBcont : Continuous (B ξ) :=
      h.continuous_uncurry.comp (continuous_const.prodMk continuous_id)
    refine tendsto_integral_of_dominated_convergence (fun x : E ↦ ‖B ξ x * (f : E → ℂ) x‖)
      (fun n ↦ hBcont.aestronglyMeasurable.mul (hfn_mem n).aestronglyMeasurable)
      hBξ.norm (fun n ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ (hpt_lim x).const_mul _)
    rw [norm_mul, norm_mul]
    by_cases hx : x ∈ Metric.closedBall (0 : E) (n : ℝ)
    · simp [fn_fun, hx]
    · simp [fn_fun, hx, mul_nonneg (norm_nonneg _) (norm_nonneg _)]
  filter_upwards [hψ_ae, ae_all_iff.mpr fun m ↦ hfn_eq (ψ m), hBf] with ξ hξ_lp hξ_eq hBξ
  exact tendsto_nhds_unique (hξ_lp.congr fun m ↦ hξ_eq m)
    ((hint_tendsto ξ hBξ).comp hψ_mono.tendsto_atTop)

/-- **Uniform-kernel integral representation on all of `L¹(μ_{k,a}) ∩ L²(μ_{k,a})`**: if
`IsDunklTransformKernel R k a U B` and `‖B ξ x‖ ≤ M` uniformly on `E × E`, then the integral
representation holds for every `f ∈ L¹(μ_{k,a}) ∩ L²(μ_{k,a})` without bounded-support
restrictions. -/
theorem IsDunklTransformKernel.ae_eq_integral_of_uniformBound {R : RootSystem E} {k : E → ℝ}
    {a M : ℝ} {U : Lp ℂ 2 (dunklMeasure R k a) ≃ₗᵢ[ℂ] Lp ℂ 2 (dunklMeasure R k a)}
    {B : E → E → ℂ} (h : IsDunklTransformKernel R k a U B) (hB : ∀ ξ x : E, ‖B ξ x‖ ≤ M)
    (f : Lp ℂ 2 (dunklMeasure R k a)) (hf : Integrable (f : E → ℂ) (dunklMeasure R k a)) :
    (U f : E → ℂ) =ᵐ[dunklMeasure R k a] fun ξ ↦
      (dunklNormConst R k a : ℂ) * ∫ x, B ξ x * f x ∂(dunklMeasure R k a) := by
  refine h.ae_eq_integral_of_integrable f hf (ae_of_all _ fun ξ ↦ ?_)
  have hBcont : Continuous (B ξ) :=
    h.continuous_uncurry.comp (continuous_const.prodMk continuous_id)
  refine (hf.norm.const_mul M).mono' (hBcont.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (ae_of_all _ fun x ↦ ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hB ξ x) (norm_nonneg _)

/-- **`L¹ → L^∞` endpoint bound on `dunklMeasure R k a`**: if `IsDunklTransformKernel R k a U B`
and `‖B ξ x‖ ≤ M` for all `ξ, x : E`, then for every `f ∈ L¹(μ_{k,a}) ∩ L²(μ_{k,a})`,
`eLpNorm (U f) ∞ μ_{k,a} ≤ ENNReal.ofReal (|c_{k,a}| * M) * eLpNorm f 1 μ_{k,a}`. -/
theorem IsDunklTransformKernel.eLpNorm_top_le {R : RootSystem E} {k : E → ℝ} {a M : ℝ}
    {U : Lp ℂ 2 (dunklMeasure R k a) ≃ₗᵢ[ℂ] Lp ℂ 2 (dunklMeasure R k a)} {B : E → E → ℂ}
    (h : IsDunklTransformKernel R k a U B) (hB : ∀ ξ x : E, ‖B ξ x‖ ≤ M)
    (f : Lp ℂ 2 (dunklMeasure R k a)) (hf : Integrable (f : E → ℂ) (dunklMeasure R k a)) :
    eLpNorm (U f : E → ℂ) ∞ (dunklMeasure R k a) ≤
      ENNReal.ofReal (|dunklNormConst R k a| * M) *
        eLpNorm (f : E → ℂ) 1 (dunklMeasure R k a) := by
  let c := dunklNormConst R k a
  rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable (U f)),
    eLpNormEssSup_congr_ae (h.ae_eq_integral_of_uniformBound hB f hf),
    eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable]
  refine eLpNormEssSup_le_of_ae_eNorm_bound (ae_of_all _ fun ξ ↦ ?_)
  calc
    ‖(c : ℂ) * ∫ x, B ξ x * f x ∂(dunklMeasure R k a)‖ₑ
        = ‖(c : ℂ)‖ₑ * ‖∫ x, B ξ x * f x ∂(dunklMeasure R k a)‖ₑ := eNorm_mul _ _
    _ ≤ ENNReal.ofReal |c| * ∫⁻ x, ‖B ξ x * f x‖ₑ ∂(dunklMeasure R k a) := by
          have hc_enorm : ‖(c : ℂ)‖ₑ = ENNReal.ofReal |c| := by
            rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs]
          rw [hc_enorm]; exact mul_le_mul_right (eNorm_integral_le_lintegral_eNorm _) _
    _ ≤ ENNReal.ofReal |c| * ∫⁻ x, ENNReal.ofReal M * ‖(f : E → ℂ) x‖ₑ ∂(dunklMeasure R k a) := by
          refine mul_le_mul_right (lintegral_mono fun x ↦ ?_) _
          rw [eNorm_mul]; refine mul_le_mul_left ?_ _
          rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hB ξ x)
    _ = ENNReal.ofReal (|c| * M) * ∫⁻ x, ‖(f : E → ℂ) x‖ₑ ∂(dunklMeasure R k a) := by
          rw [lintegral_const_mul'' _ hf.aestronglyMeasurable.eNorm, ← mul_assoc,
            ← ENNReal.ofReal_mul (abs_nonneg c)]

/-- Unitary `L²` rescaling equivalence
`Lp ℂ 2 (dunklMeasure R k a) ≃ₗᵢ[ℂ] Lp ℂ 2 (dunklNormMeasure R k a)` when
`0 < dunklNormConst R k a`, multiplying pointwise by `(dunklNormConst R k a) ^ (-(1 / 2 : ℝ))`. -/
def dunklMeasureNormEquiv (R : RootSystem E) (k : E → ℝ) (a : ℝ)
    (hc : 0 < dunklNormConst R k a) :
    Lp ℂ 2 (dunklMeasure R k a) ≃ₗᵢ[ℂ] Lp ℂ 2 (dunklNormMeasure R k a) :=
  have hs : (((dunklNormConst R k a ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hc _).ne'
  have hmap₁ : (dunklNormMeasure R k a).map id ≤
      ENNReal.ofReal (dunklNormConst R k a) • dunklMeasure R k a := by
    rw [Measure.map_id, dunklNormMeasure_def]
  have hmap₂ : (dunklMeasure R k a).map id ≤
      ENNReal.ofReal (dunklNormConst R k a)⁻¹ • dunklNormMeasure R k a := by
    rw [Measure.map_id, dunklNormMeasure_def, smul_smul,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le), inv_mul_cancel₀ hc.ne', ENNReal.ofReal_one,
      one_smul]
  let P : Lp ℂ 2 (dunklMeasure R k a) ≃L[ℂ] Lp ℂ 2 (dunklNormMeasure R k a) :=
    Lp.compEquivOfMapLeSmul ℂ measurable_id ENNReal.ofReal_ne_top hmap₁
      measurable_id ENNReal.ofReal_ne_top hmap₂ (fun _ ↦ rfl) (fun _ ↦ rfl)
  { (P.toLinearEquiv.trans (LinearEquiv.smulOfNeZero ℂ _
      (((dunklNormConst R k a ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) hs)) with
    norm_map' f := by
      have hae : (P f : E → ℂ) =ᵐ[dunklNormMeasure R k a] (f : E → ℂ) := by
        rw [Lp.compEquivOfMapLeSmul_apply]
        exact Lp.coeFn_compOfMapLeSmul measurable_id ENNReal.ofReal_ne_top hmap₁ f
      have hPf : ‖P f‖ = dunklNormConst R k a ^ (1 / 2 : ℝ) * ‖f‖ := by
        have htwo : (1 / (2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) := by norm_num
        rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hae, dunklNormMeasure_def,
          eLpNorm_smul_measure_of_ne_zero (ENNReal.ofReal_pos.mpr hc).ne', smul_eq_mul,
          ENNReal.toReal_mul, htwo, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hc.le]
      change ‖(((dunklNormConst R k a ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) • P f‖ = ‖f‖
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.rpow_pos_of_pos hc _), hPf, ← mul_assoc, ← Real.rpow_add hc,
        neg_add_cancel, Real.rpow_zero, one_mul] }

/-- Pointwise a.e. formula for `dunklMeasureNormEquiv R k a hc`. -/
theorem coeFn_dunklMeasureNormEquiv (R : RootSystem E) (k : E → ℝ) (a : ℝ)
    (hc : 0 < dunklNormConst R k a) (f : Lp ℂ 2 (dunklMeasure R k a)) :
    (dunklMeasureNormEquiv R k a hc f : E → ℂ) =ᵐ[dunklNormMeasure R k a]
      fun x ↦ (((dunklNormConst R k a) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * f x := by
  have hmap₁ : (dunklNormMeasure R k a).map id ≤
      ENNReal.ofReal (dunklNormConst R k a) • dunklMeasure R k a := by
    rw [Measure.map_id, dunklNormMeasure_def]
  have heq : dunklMeasureNormEquiv R k a hc f =
      (((dunklNormConst R k a) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) •
        Lp.compOfMapLeSmul ℂ measurable_id ENNReal.ofReal_ne_top hmap₁ f := by
    simp only [dunklMeasureNormEquiv, LinearIsometryEquiv.coe_mk, LinearEquiv.trans_apply,
      ContinuousLinearEquiv.coe_toLinearEquiv, Lp.compEquivOfMapLeSmul_apply,
      LinearEquiv.smulOfNeZero_apply]
  rw [heq]
  filter_upwards [Lp.coeFn_smul (((dunklNormConst R k a) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
      (Lp.compOfMapLeSmul ℂ measurable_id ENNReal.ofReal_ne_top hmap₁ f),
    Lp.coeFn_compOfMapLeSmul (𝕜 := ℂ) measurable_id ENNReal.ofReal_ne_top hmap₁ f] with x hx hy
  rw [hx, Pi.smul_apply, smul_eq_mul, hy, Function.comp_apply, id_eq]

/-- Pointwise a.e. formula for `(dunklMeasureNormEquiv R k a hc).symm`. -/
theorem coeFn_dunklMeasureNormEquiv_symm (R : RootSystem E) (k : E → ℝ) (a : ℝ)
    (hc : 0 < dunklNormConst R k a) (g : Lp ℂ 2 (dunklNormMeasure R k a)) :
    ((dunklMeasureNormEquiv R k a hc).symm g : E → ℂ) =ᵐ[dunklMeasure R k a]
      fun x ↦ (((dunklNormConst R k a) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * g x := by
  have hsymm := coeFn_dunklMeasureNormEquiv R k a hc ((dunklMeasureNormEquiv R k a hc).symm g)
  rw [(dunklMeasureNormEquiv R k a hc).apply_symm_apply g] at hsymm
  have hae_eq : MeasureTheory.ae (dunklNormMeasure R k a) =
      MeasureTheory.ae (dunklMeasure R k a) := by
    rw [dunklNormMeasure_def, Measure.ae_ennreal_smul_measure_eq (ENNReal.ofReal_pos.mpr hc).ne']
  have hsymm' : (g : E → ℂ) =ᵐ[dunklMeasure R k a]
      fun x ↦ (((dunklNormConst R k a) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        ((dunklMeasureNormEquiv R k a hc).symm g : E → ℂ) x := by
    simpa [EventuallyEq, hae_eq] using hsymm
  filter_upwards [hsymm'] with x hx
  rw [hx, ← mul_assoc]; norm_cast
  rw [← Real.rpow_add hc, add_neg_cancel, Real.rpow_zero, Complex.ofReal_one, one_mul]

/-- Conjugating `U` by `dunklMeasureNormEquiv R k a hc` yields a unitary operator on
`L²(dunklNormMeasure R k a)` whose integral representation on bounded-support functions in
`L¹ ∩ L²` is `ξ ↦ ∫ x, B ξ x * f x ∂(dunklNormMeasure R k a)` with no extraneous `c_{k,a}`
prefactor. -/
theorem IsDunklTransformKernel.coeFn_conj_dunklMeasureNormEquiv
    {R : RootSystem E} {k : E → ℝ} {a : ℝ}
    {U : Lp ℂ 2 (dunklMeasure R k a) ≃ₗᵢ[ℂ] Lp ℂ 2 (dunklMeasure R k a)} {B : E → E → ℂ}
    (h : IsDunklTransformKernel R k a U B) (hc : 0 < dunklNormConst R k a)
    (f : Lp ℂ 2 (dunklNormMeasure R k a))
    (hf : Integrable (f : E → ℂ) (dunklNormMeasure R k a))
    (hsupp : ∃ r : ℝ, ∀ᵐ x ∂(dunklNormMeasure R k a), r < ‖x‖ → f x = 0) :
    (((dunklMeasureNormEquiv R k a hc).symm.trans
        (U.trans (dunklMeasureNormEquiv R k a hc))) f : E → ℂ) =ᵐ[dunklNormMeasure R k a]
      fun ξ ↦ ∫ x, B ξ x * f x ∂(dunklNormMeasure R k a) := by
  let c := dunklNormConst R k a
  let Φ := dunklMeasureNormEquiv R k a hc
  let f₀ : E → ℂ := f
  have hc_ne0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
  have hf_μ : Integrable f₀ (dunklMeasure R k a) := by
    have hf' : Integrable f₀ (dunklNormMeasure R k a) := hf
    rwa [dunklNormMeasure_def, integrable_smul_measure hc_ne0 ENNReal.ofReal_ne_top] at hf'
  have hsymm_ae : (Φ.symm f : E → ℂ) =ᵐ[dunklMeasure R k a]
      fun x ↦ ((c ^ (1 / 2 : ℝ) : ℝ) : ℂ) * f₀ x :=
    coeFn_dunklMeasureNormEquiv_symm R k a hc f
  have hint_symm : Integrable (Φ.symm f : E → ℂ) (dunklMeasure R k a) :=
    (hf_μ.const_mul (((c ^ (1 / 2 : ℝ) : ℝ) : ℂ))).congr hsymm_ae.symm
  have hae_eq : MeasureTheory.ae (dunklNormMeasure R k a) =
      MeasureTheory.ae (dunklMeasure R k a) := by
    rw [dunklNormMeasure_def, Measure.ae_ennreal_smul_measure_eq hc_ne0]
  have hsupp_symm : ∃ r : ℝ, ∀ᵐ x ∂(dunklMeasure R k a), r < ‖x‖ → (Φ.symm f : E → ℂ) x = 0 := by
    obtain ⟨r, hr⟩ := hsupp
    refine ⟨r, ?_⟩
    have hr' : ∀ᵐ x ∂(dunklMeasure R k a), r < ‖x‖ → f₀ x = 0 := by
      simpa [EventuallyEq, hae_eq] using hr
    filter_upwards [hsymm_ae, hr'] with x hxs hxr hx
    rw [hxs, hxr hx, mul_zero]
  have hU_ae : (U (Φ.symm f) : E → ℂ) =ᵐ[dunklNormMeasure R k a]
      fun ξ ↦ (c : ℂ) * ∫ x, B ξ x * (Φ.symm f) x ∂(dunklMeasure R k a) := by
    simpa [EventuallyEq, hae_eq] using h.ae_eq_integral (Φ.symm f) hint_symm hsupp_symm
  filter_upwards [coeFn_dunklMeasureNormEquiv R k a hc (U (Φ.symm f)), hU_ae] with ξ hΦ hUξ
  change (Φ (U (Φ.symm f)) : E → ℂ) ξ = ∫ x, B ξ x * f₀ x ∂(dunklNormMeasure R k a)
  rw [hΦ, hUξ]
  have hint_eq : ∫ x, B ξ x * (Φ.symm f) x ∂(dunklMeasure R k a) =
      ((c ^ (1 / 2 : ℝ) : ℝ) : ℂ) * ∫ x, B ξ x * f₀ x ∂(dunklMeasure R k a) := by
    rw [← integral_const_mul]; refine integral_congr_ae ?_
    filter_upwards [hsymm_ae] with x hx; rw [hx]; ring
  rw [hint_eq, dunklNormMeasure_def, integral_smul_measure, ENNReal.toReal_ofReal hc.le,
    Complex.real_smul]
  have hcancel : (((c ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (c : ℂ) * ((c ^ (1 / 2 : ℝ) : ℝ) : ℂ)) =
      (c : ℂ) := by
    calc (((c ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (c : ℂ) * ((c ^ (1 / 2 : ℝ) : ℝ) : ℂ))
        = (((c ^ (-(1 / 2 : ℝ)) * c ^ (1 / 2 : ℝ)) * c : ℝ) : ℂ) := by push_cast; ring
      _ = (c : ℂ) := by rw [← Real.rpow_add hc, neg_add_cancel, Real.rpow_zero, one_mul]
  calc
    ((c ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ((c : ℂ) * (((c ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
        ∫ x, B ξ x * f₀ x ∂(dunklMeasure R k a)))
        = (((c ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (c : ℂ) * ((c ^ (1 / 2 : ℝ) : ℝ) : ℂ)) *
            ∫ x, B ξ x * f₀ x ∂(dunklMeasure R k a) := by ring
    _ = (c : ℂ) * ∫ x, B ξ x * f₀ x ∂(dunklMeasure R k a) := by rw [hcancel]

/-- Conjugated integral representation on `L¹(dunklNormMeasure R k a) ∩ L²(dunklNormMeasure R k a)`
whenever `x ↦ B ξ x * f x` is integrable for `dunklNormMeasure R k a`-a.e. `ξ`. -/
theorem IsDunklTransformKernel.coeFn_conj_dunklMeasureNormEquiv_of_integrable
    {R : RootSystem E} {k : E → ℝ} {a : ℝ}
    {U : Lp ℂ 2 (dunklMeasure R k a) ≃ₗᵢ[ℂ] Lp ℂ 2 (dunklMeasure R k a)} {B : E → E → ℂ}
    (h : IsDunklTransformKernel R k a U B) (hc : 0 < dunklNormConst R k a)
    (f : Lp ℂ 2 (dunklNormMeasure R k a))
    (hf : Integrable (f : E → ℂ) (dunklNormMeasure R k a))
    (hBf : ∀ᵐ ξ ∂(dunklNormMeasure R k a),
      Integrable (fun x ↦ B ξ x * f x) (dunklNormMeasure R k a)) :
    (((dunklMeasureNormEquiv R k a hc).symm.trans
        (U.trans (dunklMeasureNormEquiv R k a hc))) f : E → ℂ) =ᵐ[dunklNormMeasure R k a]
      fun ξ ↦ ∫ x, B ξ x * f x ∂(dunklNormMeasure R k a) := by
  let c := dunklNormConst R k a
  let Φ := dunklMeasureNormEquiv R k a hc
  let f₀ : E → ℂ := f
  have hc_ne0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
  have hf_μ : Integrable f₀ (dunklMeasure R k a) := by
    have hf' : Integrable f₀ (dunklNormMeasure R k a) := hf
    rwa [dunklNormMeasure_def, integrable_smul_measure hc_ne0 ENNReal.ofReal_ne_top] at hf'
  have hsymm_ae : (Φ.symm f : E → ℂ) =ᵐ[dunklMeasure R k a]
      fun x ↦ ((c ^ (1 / 2 : ℝ) : ℝ) : ℂ) * f₀ x :=
    coeFn_dunklMeasureNormEquiv_symm R k a hc f
  have hint_symm : Integrable (Φ.symm f : E → ℂ) (dunklMeasure R k a) :=
    (hf_μ.const_mul (((c ^ (1 / 2 : ℝ) : ℝ) : ℂ))).congr hsymm_ae.symm
  have hae_eq : MeasureTheory.ae (dunklNormMeasure R k a) =
      MeasureTheory.ae (dunklMeasure R k a) := by
    rw [dunklNormMeasure_def, Measure.ae_ennreal_smul_measure_eq hc_ne0]
  have hBf_symm : ∀ᵐ ξ ∂(dunklMeasure R k a),
      Integrable (fun x ↦ B ξ x * (Φ.symm f : E → ℂ) x) (dunklMeasure R k a) := by
    have hBf' : ∀ᵐ ξ ∂(dunklMeasure R k a),
        Integrable (fun x ↦ B ξ x * f₀ x) (dunklNormMeasure R k a) := by
      simpa [EventuallyEq, hae_eq] using hBf
    filter_upwards [hBf'] with ξ hBξ
    have hBξ_μ : Integrable (fun x ↦ B ξ x * f₀ x) (dunklMeasure R k a) := by
      rwa [dunklNormMeasure_def, integrable_smul_measure hc_ne0 ENNReal.ofReal_ne_top] at hBξ
    refine (hBξ_μ.const_mul (((c ^ (1 / 2 : ℝ) : ℝ) : ℂ))).congr ?_
    filter_upwards [hsymm_ae] with x hx
    rw [hx]; ring
  have hU_ae : (U (Φ.symm f) : E → ℂ) =ᵐ[dunklNormMeasure R k a]
      fun ξ ↦ (c : ℂ) * ∫ x, B ξ x * (Φ.symm f) x ∂(dunklMeasure R k a) := by
    simpa [EventuallyEq, hae_eq] using h.ae_eq_integral_of_integrable (Φ.symm f) hint_symm hBf_symm
  filter_upwards [coeFn_dunklMeasureNormEquiv R k a hc (U (Φ.symm f)), hU_ae] with ξ hΦ hUξ
  change (Φ (U (Φ.symm f)) : E → ℂ) ξ = ∫ x, B ξ x * f₀ x ∂(dunklNormMeasure R k a)
  rw [hΦ, hUξ]
  have hint_eq : ∫ x, B ξ x * (Φ.symm f) x ∂(dunklMeasure R k a) =
      ((c ^ (1 / 2 : ℝ) : ℝ) : ℂ) * ∫ x, B ξ x * f₀ x ∂(dunklMeasure R k a) := by
    rw [← integral_const_mul]; refine integral_congr_ae ?_
    filter_upwards [hsymm_ae] with x hx; rw [hx]; ring
  rw [hint_eq, dunklNormMeasure_def, integral_smul_measure, ENNReal.toReal_ofReal hc.le,
    Complex.real_smul]
  have hcancel : (((c ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (c : ℂ) * ((c ^ (1 / 2 : ℝ) : ℝ) : ℂ)) =
      (c : ℂ) := by
    calc (((c ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (c : ℂ) * ((c ^ (1 / 2 : ℝ) : ℝ) : ℂ))
        = (((c ^ (-(1 / 2 : ℝ)) * c ^ (1 / 2 : ℝ)) * c : ℝ) : ℂ) := by push_cast; ring
      _ = (c : ℂ) := by rw [← Real.rpow_add hc, neg_add_cancel, Real.rpow_zero, one_mul]
  calc
    ((c ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ((c : ℂ) * (((c ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
        ∫ x, B ξ x * f₀ x ∂(dunklMeasure R k a)))
        = (((c ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (c : ℂ) * ((c ^ (1 / 2 : ℝ) : ℝ) : ℂ)) *
            ∫ x, B ξ x * f₀ x ∂(dunklMeasure R k a) := by ring
    _ = (c : ℂ) * ∫ x, B ξ x * f₀ x ∂(dunklMeasure R k a) := by rw [hcancel]

/-- Uniform-kernel conjugated integral representation on all of
`L¹(dunklNormMeasure R k a) ∩ L²(dunklNormMeasure R k a)`. -/
theorem IsDunklTransformKernel.coeFn_conj_dunklMeasureNormEquiv_of_uniformBound
    {R : RootSystem E} {k : E → ℝ} {a M : ℝ}
    {U : Lp ℂ 2 (dunklMeasure R k a) ≃ₗᵢ[ℂ] Lp ℂ 2 (dunklMeasure R k a)} {B : E → E → ℂ}
    (h : IsDunklTransformKernel R k a U B) (hc : 0 < dunklNormConst R k a)
    (hB : ∀ ξ x : E, ‖B ξ x‖ ≤ M) (f : Lp ℂ 2 (dunklNormMeasure R k a))
    (hf : Integrable (f : E → ℂ) (dunklNormMeasure R k a)) :
    (((dunklMeasureNormEquiv R k a hc).symm.trans
        (U.trans (dunklMeasureNormEquiv R k a hc))) f : E → ℂ) =ᵐ[dunklNormMeasure R k a]
      fun ξ ↦ ∫ x, B ξ x * f x ∂(dunklNormMeasure R k a) := by
  refine h.coeFn_conj_dunklMeasureNormEquiv_of_integrable hc f hf (ae_of_all _ fun ξ ↦ ?_)
  have hBcont : Continuous (B ξ) :=
    h.continuous_uncurry.comp (continuous_const.prodMk continuous_id)
  refine (hf.norm.const_mul M).mono' (hBcont.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (ae_of_all _ fun x ↦ ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hB ξ x) (norm_nonneg _)

/-- **`L¹ → L^∞` endpoint bound on `dunklNormMeasure R k a` without `c_{k,a}`**: the conjugated
unitary `U_norm` on `L²(dunklNormMeasure R k a)` satisfies
`eLpNorm (U_norm f) ∞ μ_norm ≤ ENNReal.ofReal M * eLpNorm f 1 μ_norm` for every integrable
`f : Lp ℂ 2 (dunklNormMeasure R k a)` whenever `‖B ξ x‖ ≤ M`. -/
theorem dunklNormMeasure_eLpNorm_top_le {R : RootSystem E} {k : E → ℝ} {a M : ℝ}
    {U : Lp ℂ 2 (dunklMeasure R k a) ≃ₗᵢ[ℂ] Lp ℂ 2 (dunklMeasure R k a)} {B : E → E → ℂ}
    (h : IsDunklTransformKernel R k a U B) (hc : 0 < dunklNormConst R k a)
    (hB : ∀ ξ x : E, ‖B ξ x‖ ≤ M) (f : Lp ℂ 2 (dunklNormMeasure R k a))
    (hf : Integrable (f : E → ℂ) (dunklNormMeasure R k a)) :
    eLpNorm ((((dunklMeasureNormEquiv R k a hc).symm.trans
        (U.trans (dunklMeasureNormEquiv R k a hc))) f) : E → ℂ) ∞ (dunklNormMeasure R k a) ≤
      ENNReal.ofReal M * eLpNorm (f : E → ℂ) 1 (dunklNormMeasure R k a) := by
  rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable _),
    eLpNormEssSup_congr_ae (h.coeFn_conj_dunklMeasureNormEquiv_of_uniformBound hc hB f hf),
    eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable]
  refine eLpNormEssSup_le_of_ae_eNorm_bound (ae_of_all _ fun ξ ↦ ?_)
  calc
    ‖∫ x, B ξ x * f x ∂(dunklNormMeasure R k a)‖ₑ
        ≤ ∫⁻ x, ‖B ξ x * f x‖ₑ ∂(dunklNormMeasure R k a) := eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ x, ENNReal.ofReal M * ‖(f : E → ℂ) x‖ₑ ∂(dunklNormMeasure R k a) := by
          refine lintegral_mono fun x ↦ ?_
          rw [eNorm_mul]; refine mul_le_mul_left ?_ _
          rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hB ξ x)
    _ = ENNReal.ofReal M * ∫⁻ x, ‖(f : E → ℂ) x‖ₑ ∂(dunklNormMeasure R k a) :=
          lintegral_const_mul'' _ hf.aestronglyMeasurable.eNorm

end TransformKernel

/-! ### 4. Classical Euclidean Base Case (`R = empty E`, `k = 0`, `a = 2`) -/

section EuclideanKernel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The classical Euclidean Fourier kernel `(ξ, x) ↦ exp (-i ⟪x, ξ⟫)` on a real inner product
space `E`. -/
def euclideanFourierKernel (ξ x : E) : ℂ := Complex.exp (-Complex.I * ((⟪x, ξ⟫ : ℝ) : ℂ))

theorem euclideanFourierKernel_def (ξ x : E) :
    euclideanFourierKernel ξ x = Complex.exp (-Complex.I * ((⟪x, ξ⟫ : ℝ) : ℂ)) := rfl

@[simp, grind =] theorem euclideanFourierKernel_zero_left (x : E) :
    euclideanFourierKernel 0 x = 1 := by simp [euclideanFourierKernel_def]

@[simp, grind =] theorem euclideanFourierKernel_zero_right (ξ : E) :
    euclideanFourierKernel ξ 0 = 1 := by simp [euclideanFourierKernel_def]

/-- Symmetry `euclideanFourierKernel ξ x = euclideanFourierKernel x ξ`. -/
theorem euclideanFourierKernel_symm (ξ x : E) :
    euclideanFourierKernel ξ x = euclideanFourierKernel x ξ := by
  rw [euclideanFourierKernel_def, euclideanFourierKernel_def, real_inner_comm]

@[simp, grind =] theorem norm_euclideanFourierKernel (ξ x : E) :
    ‖euclideanFourierKernel ξ x‖ = 1 := by
  rw [euclideanFourierKernel_def]
  have heq : -Complex.I * ((⟪x, ξ⟫ : ℝ) : ℂ) = ((-⟪x, ξ⟫ : ℝ) : ℂ) * Complex.I := by
    rw [Complex.ofReal_neg]; ring
  rw [heq]; exact Complex.norm_exp_ofReal_mul_I (-⟪x, ξ⟫)

/-- Joint continuity of `Function.uncurry euclideanFourierKernel` on `E × E`. -/
theorem continuous_uncurry_euclideanFourierKernel :
    Continuous (Function.uncurry (euclideanFourierKernel (E := E))) := by
  have hfun : Function.uncurry (euclideanFourierKernel (E := E)) =
      fun p : E × E ↦ Complex.exp (-Complex.I * ((⟪p.2, p.1⟫ : ℝ) : ℂ)) := funext fun _ ↦ rfl
  rw [hfun]; exact Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_snd.inner continuous_fst)))

end EuclideanKernel

section EuclideanBaseCase

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- At `R = RootSystem.empty E`, `k = 0`, and `a = 2`, `dunklMeasure` coincides with
`volume`. -/
theorem dunklMeasure_empty_zero_two :
    dunklMeasure (RootSystem.empty E) 0 2 = (volume : Measure E) :=
  dunklMeasure_zero_two (RootSystem.empty E)

/-- At `R = RootSystem.empty E`, `k = 0`, and `a = 2`, `dunklNormConst` equals
`(2 * π) ^ (-(finrank ℝ E : ℝ) / 2)`. -/
@[simp] theorem dunklNormConst_empty_zero_two :
    dunklNormConst (RootSystem.empty E) 0 2 =
      (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) := by
  rw [dunklNormConst_def, dunklMeasure_empty_zero_two]
  have hcongr : (fun x : E ↦ Real.exp (-‖x‖ ^ (2 : ℝ) / 2)) =
      fun x : E ↦ Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2) :=
    funext fun x ↦ by rw [Real.rpow_two]; ring_nf
  rw [hcongr, GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity : (0 : ℝ) < 1 / 2)]
  have hpi : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
  rw [hpi, ← Real.rpow_neg (by positivity : 0 ≤ 2 * Real.pi), neg_div]

/-- Unitary `ℂ`-linear dilation `Lp ℂ 2 volume ≃ₗᵢ[ℂ] Lp ℂ 2 (dunklMeasure (empty E) 0 2)` sending
`g` a.e. to `x ↦ r ^ (-finrank ℝ E / 2) * g (r⁻¹ • x)` for `0 < r`. -/
def euclideanDilateToDunklL2 {r : ℝ} (hr : 0 < r) :
    Lp ℂ 2 (volume : Measure E) ≃ₗᵢ[ℂ] Lp ℂ 2 (dunklMeasure (RootSystem.empty E) 0 2) :=
  have hs : (((r ^ (-((Module.finrank ℝ E : ℝ) / 2)) : ℝ) : ℂ)) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hr _).ne'
  have hmap₁ : (dunklMeasure (RootSystem.empty E) 0 2).map (r⁻¹ • ·) ≤
      ENNReal.ofReal (|r| ^ Module.finrank ℝ E) • (volume : Measure E) := by
    rw [dunklMeasure_empty_zero_two, Measure.map_addHaar_smul volume (inv_ne_zero hr.ne'),
      inv_pow, inv_inv, abs_pow]
  have hmap₂ : (volume : Measure E).map (r • ·) ≤
      ENNReal.ofReal (|r⁻¹| ^ Module.finrank ℝ E) •
        dunklMeasure (RootSystem.empty E) 0 2 := by
    rw [dunklMeasure_empty_zero_two, Measure.map_addHaar_smul volume hr.ne', ← inv_pow, abs_pow]
  let P : Lp ℂ 2 (volume : Measure E) ≃L[ℂ] Lp ℂ 2 (dunklMeasure (RootSystem.empty E) 0 2) :=
    Lp.compEquivOfMapLeSmul ℂ (measurable_const_smul r⁻¹) ENNReal.ofReal_ne_top hmap₁
      (measurable_const_smul r) ENNReal.ofReal_ne_top hmap₂
      (fun x ↦ smul_inv_smul₀ hr.ne' x) (fun x ↦ inv_smul_smul₀ hr.ne' x)
  { (P.toLinearEquiv.trans (LinearEquiv.smulOfNeZero ℂ _
      (((r ^ (-((Module.finrank ℝ E : ℝ) / 2)) : ℝ) : ℂ)) hs)) with
    norm_map' g := by
      have hae : (P g : E → ℂ) =ᵐ[dunklMeasure (RootSystem.empty E) 0 2]
          fun x ↦ g (r⁻¹ • x) := by
        rw [Lp.compEquivOfMapLeSmul_apply]
        exact Lp.coeFn_compOfMapLeSmul (measurable_const_smul r⁻¹) ENNReal.ofReal_ne_top hmap₁ g
      have hPg : ‖P g‖ = r ^ ((Module.finrank ℝ E : ℝ) / 2) * ‖g‖ := by
        have htwo : (2 : ℝ≥0∞).toReal = 2 := by norm_num
        rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hae, dunklMeasure_empty_zero_two,
          Measure.eLpNorm_comp_inv_smul volume _ hr.ne', abs_of_pos hr, ENNReal.toReal_mul, htwo,
          ENNReal.toReal_ofReal (Real.rpow_nonneg hr.le _)]
      change ‖(((r ^ (-((Module.finrank ℝ E : ℝ) / 2)) : ℝ) : ℂ)) • P g‖ = ‖g‖
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.rpow_pos_of_pos hr _), hPg, ← mul_assoc, ← Real.rpow_add hr,
        neg_add_cancel, Real.rpow_zero, one_mul] }

private lemma coeFn_euclideanDilateToDunklL2 {r : ℝ} (hr : 0 < r)
    (g : Lp ℂ 2 (volume : Measure E)) :
    (euclideanDilateToDunklL2 hr g : E → ℂ) =ᵐ[volume]
      fun x ↦ ((r ^ (-((Module.finrank ℝ E : ℝ) / 2)) : ℝ) : ℂ) * g (r⁻¹ • x) := by
  have hmap₁ : (dunklMeasure (RootSystem.empty E) 0 2).map (r⁻¹ • ·) ≤
      ENNReal.ofReal (|r| ^ Module.finrank ℝ E) • (volume : Measure E) := by
    rw [dunklMeasure_empty_zero_two, Measure.map_addHaar_smul volume (inv_ne_zero hr.ne'),
      inv_pow, inv_inv, abs_pow]
  have heq : euclideanDilateToDunklL2 hr g =
      ((r ^ (-((Module.finrank ℝ E : ℝ) / 2)) : ℝ) : ℂ) •
        Lp.compOfMapLeSmul ℂ (measurable_const_smul r⁻¹) ENNReal.ofReal_ne_top hmap₁ g := by
    simp only [euclideanDilateToDunklL2, LinearIsometryEquiv.coe_mk, LinearEquiv.trans_apply,
      ContinuousLinearEquiv.coe_toLinearEquiv, Lp.compEquivOfMapLeSmul_apply,
      LinearEquiv.smulOfNeZero_apply]
  have hae_dunkl :
      (euclideanDilateToDunklL2 hr g : E → ℂ) =ᵐ[dunklMeasure (RootSystem.empty E) 0 2]
        fun x ↦ ((r ^ (-((Module.finrank ℝ E : ℝ) / 2)) : ℝ) : ℂ) * g (r⁻¹ • x) := by
    rw [heq]
    filter_upwards [Lp.coeFn_smul ((r ^ (-((Module.finrank ℝ E : ℝ) / 2)) : ℝ) : ℂ)
        (Lp.compOfMapLeSmul ℂ (measurable_const_smul r⁻¹) ENNReal.ofReal_ne_top hmap₁ g),
      Lp.coeFn_compOfMapLeSmul (𝕜 := ℂ) (measurable_const_smul r⁻¹) ENNReal.ofReal_ne_top
        hmap₁ g] with x hx hy
    rw [hx, Pi.smul_apply, smul_eq_mul, hy, Function.comp_apply]
  have hae_eq : MeasureTheory.ae (dunklMeasure (RootSystem.empty E) 0 2) =
      MeasureTheory.ae (volume : Measure E) := by rw [dunklMeasure_empty_zero_two]
  simpa [EventuallyEq, hae_eq] using hae_dunkl

private lemma coeFn_euclideanDilateToDunklL2_symm {r : ℝ} (hr : 0 < r)
    (f : Lp ℂ 2 (dunklMeasure (RootSystem.empty E) 0 2)) :
    ((euclideanDilateToDunklL2 hr).symm f : E → ℂ) =ᵐ[volume]
      fun x ↦ ((r ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) * f (r • x) := by
  let D := euclideanDilateToDunklL2 (E := E) hr
  have h1 := coeFn_euclideanDilateToDunklL2 hr (D.symm f)
  rw [D.apply_symm_apply] at h1
  have hcomp := (Measure.quasiMeasurePreserving_smul volume hr.ne').ae_eq_comp h1
  filter_upwards [hcomp] with x hx
  simp only [Function.comp_apply, inv_smul_smul₀ hr.ne'] at hx
  rw [hx, ← mul_assoc]; norm_cast
  rw [← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero, Complex.ofReal_one, one_mul]

variable (E) in
/-- The `(2π)^{-d/2}`-normalized Euclidean `L²` Fourier transform on
`Lp ℂ 2 (dunklMeasure (RootSystem.empty E) 0 2)`, obtained by conjugating
`MeasureTheory.Lp.fourierTransformₗᵢ E ℂ` by the unitary dilation `x ↦ √(2π) • x`. -/
def euclideanNormFourierL2 :
    Lp ℂ 2 (dunklMeasure (RootSystem.empty E) 0 2) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (dunklMeasure (RootSystem.empty E) 0 2) :=
  let hs : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr Real.two_pi_pos
  (euclideanDilateToDunklL2 hs).symm.trans
    ((Lp.fourierTransformₗᵢ E ℂ).trans (euclideanDilateToDunklL2 hs))

private lemma fourier_two_pi_inv_smul_eq_integral_euclideanFourierKernel (f : E → ℂ) (ξ : E) :
    𝓕 f ((2 * Real.pi)⁻¹ • ξ) = ∫ x : E, euclideanFourierKernel ξ x * f x := by
  rw [Real.fourier_eq]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  have hexp : euclideanFourierKernel ξ x = (𝐞 (-⟪x, (2 * Real.pi)⁻¹ • ξ⟫) : ℂ) := by
    rw [euclideanFourierKernel_def,
      show -Complex.I * ((⟪x, ξ⟫ : ℝ) : ℂ) = ((⟪x, -ξ⟫ : ℝ) : ℂ) * Complex.I by
        rw [inner_neg_right, Complex.ofReal_neg]; ring,
      TauCeti.exp_inner_mul_I_eq_fourierChar x (-ξ), smul_neg, inner_neg_right]
  rw [hexp, Circle.smul_def, smul_eq_mul]

/-- **Euclidean base case**: at `R = RootSystem.empty E`, `k = 0`, and `a = 2`,
`euclideanNormFourierL2 E` and `euclideanFourierKernel` satisfy `IsDunklTransformKernel`. -/
theorem isDunklTransformKernel_euclidean :
    IsDunklTransformKernel (RootSystem.empty E) 0 2 (euclideanNormFourierL2 E)
      euclideanFourierKernel := by
  refine ⟨continuous_uncurry_euclideanFourierKernel, euclideanFourierKernel_symm,
    euclideanFourierKernel_zero_left, ?_⟩
  intro f hf _
  refine ⟨fun ξ ↦ ?_, ?_⟩
  · exact hf.norm.mono'
      ((continuous_uncurry_euclideanFourierKernel.comp
        (continuous_const.prodMk continuous_id)).aestronglyMeasurable.mul hf.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by rw [norm_mul, norm_euclideanFourierKernel, one_mul])
  · let f₀ : E → ℂ := f
    have hf_vol : Integrable f₀ volume := by
      have hf' : Integrable f₀ (dunklMeasure (RootSystem.empty E) 0 2) := hf
      rwa [dunklMeasure_empty_zero_two] at hf'
    let n : ℝ := (Module.finrank ℝ E : ℝ)
    let s : ℝ := Real.sqrt (2 * Real.pi)
    have hs : 0 < s := Real.sqrt_pos.mpr Real.two_pi_pos
    let D := euclideanDilateToDunklL2 (E := E) hs
    let g : E → ℂ := fun x ↦ ((s ^ (n / 2) : ℝ) : ℂ) * f₀ (s • x)
    have hDsymm : (D.symm f : E → ℂ) =ᵐ[volume] g := coeFn_euclideanDilateToDunklL2_symm hs f
    have hg_int : Integrable g volume := (hf_vol.comp_smul hs.ne').const_mul _
    have hg_memLp : MemLp g 2 volume := (Lp.memLp (D.symm f)).ae_eq hDsymm
    have htoLp : D.symm f = hg_memLp.toLp g := Lp.ext (hDsymm.trans hg_memLp.coeFn_toLp.symm)
    have hfour_ae : (Lp.fourierTransformₗᵢ E ℂ (D.symm f) : E → ℂ) =ᵐ[volume] 𝓕 g := by
      change ((𝓕 (D.symm f) : Lp ℂ 2 (volume : Measure E)) : E → ℂ) =ᵐ[volume] 𝓕 g
      rw [htoLp]; exact hg_int.coeFn_fourier_toLp hg_memLp
    have hcomp_ae :=
      (Measure.quasiMeasurePreserving_smul volume (inv_ne_zero hs.ne')).ae_eq_comp hfour_ae
    have hD_ae := coeFn_euclideanDilateToDunklL2 hs (Lp.fourierTransformₗᵢ E ℂ (D.symm f))
    have hae_vol : (euclideanNormFourierL2 E f : E → ℂ) =ᵐ[volume] fun ξ ↦
        (dunklNormConst (RootSystem.empty E) 0 2 : ℂ) *
          ∫ x, euclideanFourierKernel ξ x * f₀ x ∂(dunklMeasure (RootSystem.empty E) 0 2) := by
      filter_upwards [hD_ae, hcomp_ae] with ξ h1 h2
      simp only [Function.comp_apply] at h2
      change (D (Lp.fourierTransformₗᵢ E ℂ (D.symm f)) : E → ℂ) ξ =
        (dunklNormConst (RootSystem.empty E) 0 2 : ℂ) *
          ∫ x, euclideanFourierKernel ξ x * f₀ x ∂(dunklMeasure (RootSystem.empty E) 0 2)
      rw [h1, h2, dunklNormConst_empty_zero_two, dunklMeasure_empty_zero_two]
      have hfg : 𝓕 g (s⁻¹ • ξ) =
          ((s ^ (n / 2) : ℝ) : ℂ) * (((s ^ Module.finrank ℝ E)⁻¹ : ℝ) : ℂ) *
            𝓕 f₀ ((2 * Real.pi)⁻¹ • ξ) := by
        have hg_smul : g = ((s ^ (n / 2) : ℝ) : ℂ) • fun x : E ↦ f₀ (s • x) := funext fun _ ↦ rfl
        have hs_inv_sq : s⁻¹ • (s⁻¹ • ξ) = (2 * Real.pi)⁻¹ • ξ := by
          rw [smul_smul, ← mul_inv, ← sq, Real.sq_sqrt Real.two_pi_pos.le]
        rw [hg_smul, Real.fourier_const_smul, Pi.smul_apply, smul_eq_mul,
          TauCeti.fourier_comp_smul f₀ s (s⁻¹ • ξ), abs_of_pos (pow_pos hs _), hs_inv_sq,
          Complex.real_smul, ← mul_assoc]
      rw [hfg, fourier_two_pi_inv_smul_eq_integral_euclideanFourierKernel, ← mul_assoc]
      congr 1
      have hscalar : s ^ (-(n / 2)) * (s ^ (n / 2) * (s ^ Module.finrank ℝ E)⁻¹) =
          (2 * Real.pi) ^ (-n / 2) := by
        rw [← mul_assoc, ← Real.rpow_add hs, neg_add_cancel, Real.rpow_zero, one_mul,
          ← Real.rpow_natCast, ← Real.rpow_neg hs.le]
        have hs_rpow : s = (2 * Real.pi) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow (2 * Real.pi)
        rw [hs_rpow, ← Real.rpow_mul Real.two_pi_pos.le]; congr 1; dsimp only [n]; ring
      calc ((s ^ (-(n / 2)) : ℝ) : ℂ) *
              (((s ^ (n / 2) : ℝ) : ℂ) * (((s ^ Module.finrank ℝ E)⁻¹ : ℝ) : ℂ))
          = ((s ^ (-(n / 2)) * (s ^ (n / 2) * (s ^ Module.finrank ℝ E)⁻¹) : ℝ) : ℂ) := by
            push_cast; ring
        _ = (((2 * Real.pi) ^ (-n / 2) : ℝ) : ℂ) := by rw [hscalar]
    have hae_eq : MeasureTheory.ae (dunklMeasure (RootSystem.empty E) 0 2) =
        MeasureTheory.ae (volume : Measure E) := by rw [dunklMeasure_empty_zero_two]
    simpa [EventuallyEq, hae_eq] using hae_vol

end EuclideanBaseCase

end MeasureTheory
