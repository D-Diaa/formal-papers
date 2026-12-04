/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.Katyusha
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import PaperLib.Optimization.FirstOrder.PolyakStepsize
import PaperLib.Optimization.FirstOrder.ProximalGradient
import PaperLib.Optimization.FirstOrder.StrongSmooth
import PaperLib.Probability.StochasticApproximation.VarianceReduction
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Finset.Powerset
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.Analysis.Calculus.FDeriv.Norm

/-!
# Expected Residual Condition and Arbitrary Sampling Bounds

The Expected Residual condition (`Optimization.ExpectedResidual`) for stochastic first-order
gradient estimators on real normed and Hilbert spaces, together with classical sufficient
conditions (bounded gradients, bounded variance, expected smoothness, and relaxed strong growth),
exact arbitrary finite-sum sampling bounds using `TauCeti.HasLipschitzGrad`,
`TauCeti.finiteSumObj`, and `TauCeti.finiteSumGrad`, single-element and `τ`-nice mini-batch
sampling specializations (including `xStar`-convex `τ`-nice sampling via
`ProbabilityTheory.inv_choose_mul_sum_powersetCard_norm_miniBatchAvg_sub_sq_eq`), and a nontrivial
witness on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- **Expected Residual condition**:
  `Optimization.ExpectedResidual`, `Optimization.expectedResidual_def`,
  `Optimization.expectedResidual_iff`, `Optimization.ExpectedResidual.nonneg_A`,
  `Optimization.ExpectedResidual.nonneg_B`, `Optimization.ExpectedResidual.nonneg_C`,
  `Optimization.ExpectedResidual.integrable`, `Optimization.ExpectedResidual.bound`,
  `Optimization.ExpectedResidual.bound_of_isMinOn`, `Optimization.ExpectedResidual.mono`.
- **Classical sufficient conditions**:
  `Optimization.expectedResidual_of_bounded_gradients`,
  `Optimization.expectedResidual_of_bounded_variance`,
  `Optimization.expectedResidual_of_expected_smoothness`,
  `Optimization.expectedResidual_of_relaxed_strong_growth_grad`,
  `Optimization.expectedResidual_of_relaxed_strong_growth_func`.
- **Arbitrary, single-element, and `τ`-nice sampling**:
  `Optimization.samplingGrad`, `Optimization.samplingGrad_def`,
  `Optimization.samplingGrad_apply`, `Optimization.expectedResidual_of_arbitrary_sampling`,
  `Optimization.expectedResidual_of_arbitrary_sampling_interpolation`,
  `Optimization.singleElemPMF`, `Optimization.singleElemPMF_def`,
  `Optimization.singleElemWeight`, `Optimization.singleElemWeight_def`,
  `Optimization.expectedResidual_of_singleElem`,
  `Optimization.tauNicePMF`, `Optimization.tauNicePMF_def`,
  `Optimization.tauNiceWeight`, `Optimization.tauNiceWeight_def`,
  `Optimization.expectedResidual_of_tauNice`,
  `Optimization.expectedResidual_of_tauNice_convex`,
  `Optimization.expectedResidual_of_tauNice_full`,
  `Optimization.exists_expectedResidual_witness`.

## Formalization notes

None.
-/

public section

open Set BigOperators MeasureTheory NNReal ENNReal
open scoped RealInnerProductSpace

namespace Optimization

section ExpectedResidual

variable {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]

/-- The Expected Residual `(A, B, C)` condition (`A, B, C ≥ 0`) for a stochastic gradient estimator
`g : Ω → H → H` of `gradF : H → H` on objective `f : H → ℝ` under measure `ℙ`:
`∫ ω, ‖g ω x‖ ^ 2 ∂ℙ ≤ 2 * A * (f x - sInf (Set.range f)) + B * ‖gradF x‖ ^ 2 + C` for all `x`. -/
def ExpectedResidual (ℙ : Measure Ω) (f : H → ℝ) (gradF : H → H)
    (g : Ω → H → H) (A B C : ℝ) : Prop :=
  0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C ∧
  ∀ x, Integrable (fun ω ↦ ‖g ω x‖ ^ 2) ℙ ∧
    ∫ ω, ‖g ω x‖ ^ 2 ∂ℙ ≤ 2 * A * (f x - sInf (Set.range f)) + B * ‖gradF x‖ ^ 2 + C

/-- Definitional unfolding of `Optimization.ExpectedResidual`. -/
theorem expectedResidual_def (ℙ : Measure Ω) (f : H → ℝ) (gradF : H → H)
    (g : Ω → H → H) (A B C : ℝ) :
    ExpectedResidual ℙ f gradF g A B C =
      (0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C ∧
      ∀ x, Integrable (fun ω ↦ ‖g ω x‖ ^ 2) ℙ ∧
        ∫ ω, ‖g ω x‖ ^ 2 ∂ℙ ≤ 2 * A * (f x - sInf (Set.range f)) + B * ‖gradF x‖ ^ 2 + C) := by
  unfold ExpectedResidual; rfl

/-- Characterization of `Optimization.ExpectedResidual`. -/
@[simp, grind =]
theorem expectedResidual_iff {ℙ : Measure Ω} {f : H → ℝ} {gradF : H → H}
    {g : Ω → H → H} {A B C : ℝ} :
    ExpectedResidual ℙ f gradF g A B C ↔
      0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C ∧
      ∀ x, Integrable (fun ω ↦ ‖g ω x‖ ^ 2) ℙ ∧
        ∫ ω, ‖g ω x‖ ^ 2 ∂ℙ ≤ 2 * A * (f x - sInf (Set.range f)) + B * ‖gradF x‖ ^ 2 + C :=
  Iff.rfl

/-- First parameter `A` in `Optimization.ExpectedResidual` is nonnegative. -/
theorem ExpectedResidual.nonneg_A {ℙ : Measure Ω} {f : H → ℝ} {gradF : H → H}
    {g : Ω → H → H} {A B C : ℝ} (h : ExpectedResidual ℙ f gradF g A B C) : 0 ≤ A :=
  h.1

/-- Second parameter `B` in `Optimization.ExpectedResidual` is nonnegative. -/
theorem ExpectedResidual.nonneg_B {ℙ : Measure Ω} {f : H → ℝ} {gradF : H → H}
    {g : Ω → H → H} {A B C : ℝ} (h : ExpectedResidual ℙ f gradF g A B C) : 0 ≤ B :=
  h.2.1

/-- Third parameter `C` in `Optimization.ExpectedResidual` is nonnegative. -/
theorem ExpectedResidual.nonneg_C {ℙ : Measure Ω} {f : H → ℝ} {gradF : H → H}
    {g : Ω → H → H} {A B C : ℝ} (h : ExpectedResidual ℙ f gradF g A B C) : 0 ≤ C :=
  h.2.2.1

/-- Second-moment integrability of the stochastic gradient norm squared at each point `x`. -/
theorem ExpectedResidual.integrable {ℙ : Measure Ω} {f : H → ℝ} {gradF : H → H}
    {g : Ω → H → H} {A B C : ℝ} (h : ExpectedResidual ℙ f gradF g A B C) (x : H) :
    Integrable (fun ω ↦ ‖g ω x‖ ^ 2) ℙ :=
  (h.2.2.2 x).1

/-- Pointwise Expected Residual inequality at `x`. -/
theorem ExpectedResidual.bound {ℙ : Measure Ω} {f : H → ℝ} {gradF : H → H}
    {g : Ω → H → H} {A B C : ℝ} (h : ExpectedResidual ℙ f gradF g A B C) (x : H) :
    ∫ ω, ‖g ω x‖ ^ 2 ∂ℙ ≤ 2 * A * (f x - sInf (Set.range f)) + B * ‖gradF x‖ ^ 2 + C :=
  (h.2.2.2 x).2

/-- At any global minimizer `xStar`, `sInf (Set.range f) = f xStar`, yielding the Expected Residual
bound in terms of `f x - f xStar`. -/
theorem ExpectedResidual.bound_of_isMinOn {ℙ : Measure Ω} {f : H → ℝ} {gradF : H → H}
    {g : Ω → H → H} {A B C : ℝ} (h : ExpectedResidual ℙ f gradF g A B C)
    {xStar : H} (hmin : IsMinOn f univ xStar) (x : H) :
    ∫ ω, ‖g ω x‖ ^ 2 ∂ℙ ≤ 2 * A * (f x - f xStar) + B * ‖gradF x‖ ^ 2 + C := by
  have hinf : sInf (Set.range f) = f xStar :=
    le_antisymm (csInf_le ⟨f xStar, by rintro _ ⟨y, rfl⟩; exact hmin (mem_univ y)⟩
      (mem_range_self xStar))
      (le_csInf (range_nonempty f) (by rintro _ ⟨y, rfl⟩; exact hmin (mem_univ y)))
  simpa [hinf] using h.bound x

/-- Monotonicity of `Optimization.ExpectedResidual` in `(A, B, C)` when `f` is bounded below. -/
theorem ExpectedResidual.mono {ℙ : Measure Ω} {f : H → ℝ} {gradF : H → H}
    {g : Ω → H → H} {A B C A' B' C' : ℝ} (h : ExpectedResidual ℙ f gradF g A B C)
    (hbdd : BddBelow (Set.range f)) (hA : A ≤ A') (hB : B ≤ B') (hC : C ≤ C') :
    ExpectedResidual ℙ f gradF g A' B' C' := by
  refine ⟨h.nonneg_A.trans hA, h.nonneg_B.trans hB, h.nonneg_C.trans hC, fun x ↦ ?_⟩
  refine ⟨h.integrable x, (h.bound x).trans ?_⟩
  have hgap : 0 ≤ f x - sInf (Set.range f) :=
    sub_nonneg.mpr (csInf_le hbdd (mem_range_self x))
  gcongr

/-- Bounded second moment (`∫ ‖g ω x‖ ^ 2 ∂ℙ ≤ σ ^ 2`) implies `Optimization.ExpectedResidual`
with `A = 0, B = 0, C = σ ^ 2`. -/
theorem expectedResidual_of_bounded_gradients {ℙ : Measure Ω} {f : H → ℝ} {gradF : H → H}
    {g : Ω → H → H} {σ : ℝ} (hint : ∀ x, Integrable (fun ω ↦ ‖g ω x‖ ^ 2) ℙ)
    (hbdd : ∀ x, ∫ ω, ‖g ω x‖ ^ 2 ∂ℙ ≤ σ ^ 2) :
    ExpectedResidual ℙ f gradF g 0 0 (σ ^ 2) := by
  refine ⟨le_rfl, le_rfl, sq_nonneg σ, fun x ↦ ⟨hint x, ?_⟩⟩
  simpa using hbdd x

private lemma integral_sub_const_norm_sq_eq [InnerProductSpace ℝ H] [CompleteSpace H]
    {ℙ : Measure Ω} [IsProbabilityMeasure ℙ] (v : H) {u : Ω → H}
    (hint1 : Integrable u ℙ) (hint2 : Integrable (fun ω ↦ ‖u ω‖ ^ 2) ℙ)
    (hmean : ∫ ω, u ω ∂ℙ = v) :
    ∫ ω, ‖u ω - v‖ ^ 2 ∂ℙ = ∫ ω, ‖u ω‖ ^ 2 ∂ℙ - ‖v‖ ^ 2 := by
  have hlin : Integrable (fun ω ↦ 2 * ⟪u ω, v⟫) ℙ := (hint1.inner_const v).const_mul 2
  have hconst : Integrable (fun _ : Ω ↦ ‖v‖ ^ 2) ℙ := integrable_const _
  have hpt : ∀ ω, ‖u ω - v‖ ^ 2 = (‖u ω‖ ^ 2 - 2 * ⟪u ω, v⟫) + ‖v‖ ^ 2 := fun ω ↦ by
    rw [norm_sub_sq_real]
  simp_rw [hpt]
  have h1 : ∫ ω, (‖u ω‖ ^ 2 - 2 * ⟪u ω, v⟫ + ‖v‖ ^ 2) ∂ℙ =
      (∫ ω, (‖u ω‖ ^ 2 - 2 * ⟪u ω, v⟫) ∂ℙ) + ∫ _ : Ω, ‖v‖ ^ 2 ∂ℙ :=
    integral_add (f := fun ω ↦ ‖u ω‖ ^ 2 - 2 * ⟪u ω, v⟫) (g := fun _ ↦ ‖v‖ ^ 2)
      (hint2.sub hlin) hconst
  have h2 : ∫ ω, (‖u ω‖ ^ 2 - 2 * ⟪u ω, v⟫) ∂ℙ =
      (∫ ω, ‖u ω‖ ^ 2 ∂ℙ) - ∫ ω, 2 * ⟪u ω, v⟫ ∂ℙ :=
    integral_sub (f := fun ω ↦ ‖u ω‖ ^ 2) (g := fun ω ↦ 2 * ⟪u ω, v⟫) hint2 hlin
  have h3 : ∫ a, ⟪u a, v⟫ ∂ℙ = ⟪v, v⟫ := by
    have hcomm : ∫ a, (innerSL ℝ v) (u a) ∂ℙ = (innerSL ℝ v) (∫ a, u a ∂ℙ) :=
      ContinuousLinearMap.integral_comp_comm (innerSL ℝ v) hint1
    simp only [innerSL_apply_apply] at hcomm
    have hswap : ∫ a, ⟪u a, v⟫ ∂ℙ = ∫ a, ⟪v, u a⟫ ∂ℙ :=
      integral_congr_ae (Filter.Eventually.of_forall fun a ↦ real_inner_comm v (u a))
    rw [hswap, hcomm, hmean]
  rw [h1, h2, integral_const_mul, h3, real_inner_self_eq_norm_sq, integral_const]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  ring

/-- Bounded variance (`∫ ‖g ω x - gradF x‖ ^ 2 ∂ℙ ≤ σ ^ 2` with unbiasedness
`∫ g ω x ∂ℙ = gradF x`) implies `Optimization.ExpectedResidual` with `A = 0, B = 1, C = σ ^ 2`. -/
theorem expectedResidual_of_bounded_variance [InnerProductSpace ℝ H] [CompleteSpace H]
    {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    {f : H → ℝ} {gradF : H → H} {g : Ω → H → H} {σ : ℝ}
    (hint1 : ∀ x, Integrable (fun ω ↦ g ω x) ℙ)
    (hint2 : ∀ x, Integrable (fun ω ↦ ‖g ω x‖ ^ 2) ℙ)
    (hunbiased : ∀ x, ∫ ω, g ω x ∂ℙ = gradF x)
    (hvar : ∀ x, ∫ ω, ‖g ω x - gradF x‖ ^ 2 ∂ℙ ≤ σ ^ 2) :
    ExpectedResidual ℙ f gradF g 0 1 (σ ^ 2) := by
  refine ⟨le_rfl, zero_le_one, sq_nonneg σ, fun x ↦ ⟨hint2 x, ?_⟩⟩
  have hid := integral_sub_const_norm_sq_eq (gradF x) (hint1 x) (hint2 x) (hunbiased x)
  have hle := hvar x
  rw [hid] at hle
  linarith

/-- Expected smoothness (`∫ ‖g ω x - gradF x‖ ^ 2 ∂ℙ ≤ 4 * ℒ * (f x - sInf (Set.range f))`)
with unbiasedness implies `Optimization.ExpectedResidual` with `A = 2 * ℒ, B = 1, C = 0`. -/
theorem expectedResidual_of_expected_smoothness [InnerProductSpace ℝ H] [CompleteSpace H]
    {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    {f : H → ℝ} {gradF : H → H} {g : Ω → H → H} {ℒ : ℝ} (hℒ : 0 ≤ ℒ)
    (hint1 : ∀ x, Integrable (fun ω ↦ g ω x) ℙ)
    (hint2 : ∀ x, Integrable (fun ω ↦ ‖g ω x‖ ^ 2) ℙ)
    (hunbiased : ∀ x, ∫ ω, g ω x ∂ℙ = gradF x)
    (hes : ∀ x, ∫ ω, ‖g ω x - gradF x‖ ^ 2 ∂ℙ ≤ 4 * ℒ * (f x - sInf (Set.range f))) :
    ExpectedResidual ℙ f gradF g (2 * ℒ) 1 0 := by
  refine ⟨by positivity, zero_le_one, le_rfl, fun x ↦ ⟨hint2 x, ?_⟩⟩
  have hid := integral_sub_const_norm_sq_eq (gradF x) (hint1 x) (hint2 x) (hunbiased x)
  have hle := hes x
  rw [hid] at hle
  linarith

/-- Relaxed strong growth in gradient norm (`∫ ‖g ω x‖ ^ 2 ∂ℙ ≤ ρ * ‖gradF x‖ ^ 2 + σ ^ 2`)
implies `Optimization.ExpectedResidual` with `A = 0, B = ρ, C = σ ^ 2`. -/
theorem expectedResidual_of_relaxed_strong_growth_grad {ℙ : Measure Ω} {f : H → ℝ}
    {gradF : H → H} {g : Ω → H → H} {ρ σ : ℝ} (hρ : 0 ≤ ρ)
    (hint : ∀ x, Integrable (fun ω ↦ ‖g ω x‖ ^ 2) ℙ)
    (hrsg : ∀ x, ∫ ω, ‖g ω x‖ ^ 2 ∂ℙ ≤ ρ * ‖gradF x‖ ^ 2 + σ ^ 2) :
    ExpectedResidual ℙ f gradF g 0 ρ (σ ^ 2) := by
  refine ⟨le_rfl, hρ, sq_nonneg σ, fun x ↦ ⟨hint x, ?_⟩⟩
  simpa using hrsg x

/-- Relaxed strong growth in objective gap
(`∫ ‖g ω x‖ ^ 2 ∂ℙ ≤ α * (f x - sInf (Set.range f)) + σ ^ 2`) implies
`Optimization.ExpectedResidual` with `A = α / 2, B = 0, C = σ ^ 2`. -/
theorem expectedResidual_of_relaxed_strong_growth_func {ℙ : Measure Ω} {f : H → ℝ}
    {gradF : H → H} {g : Ω → H → H} {α σ : ℝ} (hα : 0 ≤ α)
    (hint : ∀ x, Integrable (fun ω ↦ ‖g ω x‖ ^ 2) ℙ)
    (hrsg : ∀ x, ∫ ω, ‖g ω x‖ ^ 2 ∂ℙ ≤ α * (f x - sInf (Set.range f)) + σ ^ 2) :
    ExpectedResidual ℙ f gradF g (α / 2) 0 (σ ^ 2) := by
  refine ⟨by positivity, le_rfl, sq_nonneg σ, fun x ↦ ⟨hint x, ?_⟩⟩
  have h2 : 2 * (α / 2) = α := by ring
  simpa [h2] using hrsg x

section ArbitrarySampling

variable [InnerProductSpace ℝ H]

/-- Stochastic gradient `(1 / n) ∑ i, v i • grad i x` induced by a sampling vector
`v : Fin n → ℝ`. -/
noncomputable def samplingGrad {n : ℕ} (grad : Fin n → H → H) (v : Fin n → ℝ) (x : H) : H :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, v i • grad i x

/-- Definitional unfolding of `Optimization.samplingGrad`. -/
theorem samplingGrad_def {n : ℕ} (grad : Fin n → H → H) (v : Fin n → ℝ) (x : H) :
    samplingGrad grad v x = (n : ℝ)⁻¹ • ∑ i : Fin n, v i • grad i x := by
  unfold samplingGrad; rfl

/-- Evaluation formula for `Optimization.samplingGrad`. -/
@[simp, grind =]
theorem samplingGrad_apply {n : ℕ} (grad : Fin n → H → H) (v : Fin n → ℝ) (x : H) :
    samplingGrad grad v x = (n : ℝ)⁻¹ • ∑ i : Fin n, v i • grad i x := by
  unfold samplingGrad; rfl

private lemma norm_inv_nat_sum_sq_le {n : ℕ} [NeZero n] (u : Fin n → H) :
    ‖(n : ℝ)⁻¹ • ∑ i : Fin n, u i‖ ^ 2 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖u i‖ ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn_pos), mul_pow]
  have hnorm : ‖∑ i : Fin n, u i‖ ^ 2 ≤ (∑ i : Fin n, ‖u i‖) ^ 2 :=
    sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _),
      abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]; exact norm_sum_le _ _)
  have hcs : (∑ i : Fin n, (1 : ℝ) * ‖u i‖) ^ 2 ≤
      (∑ _i : Fin n, (1 : ℝ) ^ 2) * ∑ i : Fin n, ‖u i‖ ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ ↦ (1 : ℝ)) (fun i ↦ ‖u i‖)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hcs
  calc
    ((n : ℝ)⁻¹) ^ 2 * ‖∑ i : Fin n, u i‖ ^ 2
      ≤ ((n : ℝ)⁻¹) ^ 2 * ((n : ℝ) * ∑ i : Fin n, ‖u i‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hnorm.trans hcs) (sq_nonneg _)
    _ = (n : ℝ)⁻¹ * ∑ i : Fin n, ‖u i‖ ^ 2 := by field_simp [hn_pos.ne']

omit [InnerProductSpace ℝ H] in
private lemma sInf_range_finiteSumObj_eq {n : ℕ} {f : Fin n → H → ℝ} {xStar : H}
    (hmin : IsMinOn (TauCeti.finiteSumObj f) univ xStar) :
    sInf (Set.range (TauCeti.finiteSumObj f)) = TauCeti.finiteSumObj f xStar :=
  le_antisymm (csInf_le ⟨TauCeti.finiteSumObj f xStar,
    by rintro _ ⟨y, rfl⟩; exact hmin (mem_univ y)⟩ (mem_range_self xStar))
    (le_csInf (range_nonempty _) (by rintro _ ⟨y, rfl⟩; exact hmin (mem_univ y)))

private lemma norm_grad_sq_le_two_mul_sub {L fStar : ℝ} {f : H → ℝ} {g : H → H}
    (h : TauCeti.HasLipschitzGrad L f g) (hf : ∀ y : H, fStar ≤ f y) (x : H) :
    ‖g x‖ ^ 2 ≤ 2 * L * (f x - fStar) := by
  rcases h.nonneg.eq_or_lt with hL0 | hLpos
  · have hgx0 : ‖g x‖ ^ 2 = 0 := by
      by_contra hne
      have hpos : 0 < ‖g x‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)
      set t : ℝ := (f x - fStar + 1) / ‖g x‖ ^ 2
      have hquad := h.apply_le_add_inner_add_div_norm_sq x (x - t • g x)
      have hl := hf (x - t • g x)
      rw [← hL0, zero_div, zero_mul, add_zero, sub_sub_cancel_left, inner_neg_right,
        inner_smul_right, real_inner_self_eq_norm_sq] at hquad
      have ht : t * ‖g x‖ ^ 2 = f x - fStar + 1 := div_mul_cancel₀ _ hpos.ne'
      linarith
    simp [hgx0, ← hL0]
  · exact TauCeti.norm_sq_le_two_mul_sub_of_quad_upper_bound hLpos
      (h.apply_le_add_inner_add_div_norm_sq x) hf

/-- Arbitrary sampling Expected Residual bound (Khaled–Richtárik 2020, Prop. 2):
if each `f i` satisfies `TauCeti.HasLipschitzGrad (L i) (f i) (grad i)` and is bounded below,
`xStar` minimizes `TauCeti.finiteSumObj f`, and `L i * ∫ ω, (v ω i) ^ 2 ∂ℙ ≤ A`, then
`Optimization.ExpectedResidual` holds for `TauCeti.finiteSumGrad grad` with parameters
`(A, 0, 2 * A * σStar)` where `σStar = (1 / n) ∑ i, (f i xStar - sInf (Set.range (f i)))`. -/
theorem expectedResidual_of_arbitrary_sampling {n : ℕ} [NeZero n]
    {ℙ : Measure Ω} {L : Fin n → ℝ} {f : Fin n → H → ℝ} {grad : Fin n → H → H}
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad (L i) (f i) (grad i))
    (hbdd : ∀ i, BddBelow (Set.range (f i)))
    {xStar : H} (hmin : IsMinOn (TauCeti.finiteSumObj f) univ xStar)
    {v : Ω → Fin n → ℝ} (hint_v : ∀ i, Integrable (fun ω ↦ (v ω i) ^ 2) ℙ)
    (hint_g : ∀ x, Integrable (fun ω ↦ ‖samplingGrad grad (v ω) x‖ ^ 2) ℙ)
    {A : ℝ} (hA_nonneg : 0 ≤ A) (hA : ∀ i, L i * ∫ ω, (v ω i) ^ 2 ∂ℙ ≤ A) :
    ExpectedResidual ℙ (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad grad)
      (fun ω x ↦ samplingGrad grad (v ω) x) A 0
      (2 * A * ((n : ℝ)⁻¹ * ∑ i : Fin n, (f i xStar - sInf (Set.range (f i))))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  set σStar : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, (f i xStar - sInf (Set.range (f i)))
  have hσ_nonneg : 0 ≤ σStar := by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ ?_)
    exact sub_nonneg.mpr (csInf_le (hbdd i) (mem_range_self xStar))
  refine ⟨hA_nonneg, le_rfl, by positivity, fun x ↦ ⟨hint_g x, ?_⟩⟩
  have hpt : ∀ ω, ‖samplingGrad grad (v ω) x‖ ^ 2 ≤
      (n : ℝ)⁻¹ * ∑ i : Fin n, (v ω i) ^ 2 * ‖grad i x‖ ^ 2 := by
    intro ω
    rw [samplingGrad_apply]
    have h := norm_inv_nat_sum_sq_le (fun i ↦ v ω i • grad i x)
    simpa [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] using h
  have hint_sum : Integrable (fun ω ↦ ∑ i : Fin n, (v ω i) ^ 2 * ‖grad i x‖ ^ 2) ℙ :=
    integrable_finsetSum Finset.univ fun i _ ↦ (hint_v i).mul_const _
  have hint_rhs : Integrable
      (fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, (v ω i) ^ 2 * ‖grad i x‖ ^ 2) ℙ :=
    hint_sum.const_mul _
  have hint_eq : ∫ ω, ((n : ℝ)⁻¹ * ∑ i : Fin n, (v ω i) ^ 2 * ‖grad i x‖ ^ 2) ∂ℙ =
      (n : ℝ)⁻¹ * ∑ i : Fin n, (∫ ω, (v ω i) ^ 2 ∂ℙ) * ‖grad i x‖ ^ 2 := by
    rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ (hint_v i).mul_const _]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ integral_mul_const _ _
  have hinf_eq := sInf_range_finiteSumObj_eq hmin
  have hlow : ∀ i (y : H), sInf (Set.range (f i)) ≤ f i y :=
    fun i y ↦ csInf_le (hbdd i) (mem_range_self y)
  calc
    ∫ ω, ‖samplingGrad grad (v ω) x‖ ^ 2 ∂ℙ
      ≤ ∫ ω, ((n : ℝ)⁻¹ * ∑ i : Fin n, (v ω i) ^ 2 * ‖grad i x‖ ^ 2) ∂ℙ :=
        integral_mono (hint_g x) hint_rhs hpt
    _ = (n : ℝ)⁻¹ * ∑ i : Fin n, (∫ ω, (v ω i) ^ 2 ∂ℙ) * ‖grad i x‖ ^ 2 := hint_eq
    _ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n,
          (∫ ω, (v ω i) ^ 2 ∂ℙ) * (2 * L i * (f i x - sInf (Set.range (f i)))) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
        exact mul_le_mul_of_nonneg_left (norm_grad_sq_le_two_mul_sub (hsmooth i) (hlow i) x)
          (integral_nonneg fun _ ↦ sq_nonneg _)
    _ = 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n,
          (L i * ∫ ω, (v ω i) ^ 2 ∂ℙ) * (f i x - sInf (Set.range (f i)))) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ ≤ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, A * (f i x - sInf (Set.range (f i)))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)) zero_le_two
        exact mul_le_mul_of_nonneg_right (hA i) (sub_nonneg.mpr (hlow i x))
    _ = 2 * A * (TauCeti.finiteSumObj f x - sInf (Set.range (TauCeti.finiteSumObj f))) +
          0 * ‖TauCeti.finiteSumGrad grad x‖ ^ 2 + 2 * A * σStar := by
        rw [hinf_eq]
        simp only [TauCeti.finiteSumObj_def, σStar, zero_mul, add_zero, ← Finset.mul_sum,
          Finset.sum_sub_distrib]
        ring

/-- Under the interpolation condition `∀ i, f i xStar = sInf (Set.range (f i))`, the additive noise
constant `C = 2 * A * σStar` in `Optimization.expectedResidual_of_arbitrary_sampling` vanishes. -/
theorem expectedResidual_of_arbitrary_sampling_interpolation {n : ℕ} [NeZero n]
    {ℙ : Measure Ω} {L : Fin n → ℝ} {f : Fin n → H → ℝ} {grad : Fin n → H → H}
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad (L i) (f i) (grad i))
    (hbdd : ∀ i, BddBelow (Set.range (f i)))
    {xStar : H} (hmin : IsMinOn (TauCeti.finiteSumObj f) univ xStar)
    (hinterp : ∀ i, f i xStar = sInf (Set.range (f i)))
    {v : Ω → Fin n → ℝ} (hint_v : ∀ i, Integrable (fun ω ↦ (v ω i) ^ 2) ℙ)
    (hint_g : ∀ x, Integrable (fun ω ↦ ‖samplingGrad grad (v ω) x‖ ^ 2) ℙ)
    {A : ℝ} (hA_nonneg : 0 ≤ A) (hA : ∀ i, L i * ∫ ω, (v ω i) ^ 2 ∂ℙ ≤ A) :
    ExpectedResidual ℙ (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad grad)
      (fun ω x ↦ samplingGrad grad (v ω) x) A 0 0 := by
  have h := expectedResidual_of_arbitrary_sampling hsmooth hbdd hmin hint_v hint_g hA_nonneg hA
  have hσ : (n : ℝ)⁻¹ * ∑ i : Fin n, (f i xStar - sInf (Set.range (f i))) = 0 := by
    simp [hinterp]
  rw [hσ, mul_zero] at h
  exact h

end ArbitrarySampling

section SpecialSamplings

variable [InnerProductSpace ℝ H]

/-- Probability mass function for single-element sampling on `Fin n` with weights `p`. -/
noncomputable def singleElemPMF {n : ℕ} (p : Fin n → ℝ≥0) (hp : ∑ i : Fin n, p i = 1) :
    PMF (Fin n) :=
  PMF.ofFintype (fun i ↦ (p i : ℝ≥0∞)) (by exact_mod_cast hp)

/-- Definitional unfolding of `Optimization.singleElemPMF`. -/
theorem singleElemPMF_def {n : ℕ} (p : Fin n → ℝ≥0) (hp : ∑ i : Fin n, p i = 1) :
    singleElemPMF p hp = PMF.ofFintype (fun i ↦ (p i : ℝ≥0∞)) (by exact_mod_cast hp) := by
  unfold singleElemPMF; rfl

/-- Sampling vector `v(i) = (1 / p_i) e_i` for single-element sampling. -/
noncomputable def singleElemWeight {n : ℕ} (p : Fin n → ℝ) (i j : Fin n) : ℝ :=
  if j = i then (p i)⁻¹ else 0

/-- Definitional unfolding of `Optimization.singleElemWeight`. -/
theorem singleElemWeight_def {n : ℕ} (p : Fin n → ℝ) (i j : Fin n) :
    singleElemWeight p i j = if j = i then (p i)⁻¹ else 0 := by
  unfold singleElemWeight; rfl

/-- Single-element sampling Expected Residual constants (Khaled–Richtárik 2020, Prop. 3(1)):
`A = (1 / n) * max_i (L i / p i)`, `B = 0`, and `C = 2 * A * σStar`. -/
theorem expectedResidual_of_singleElem {n : ℕ} [NeZero n]
    {L : Fin n → ℝ} {f : Fin n → H → ℝ} {grad : Fin n → H → H}
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad (L i) (f i) (grad i))
    (hbdd : ∀ i, BddBelow (Set.range (f i)))
    {xStar : H} (hmin : IsMinOn (TauCeti.finiteSumObj f) univ xStar)
    {p : Fin n → ℝ≥0} (hp_pos : ∀ i, 0 < p i) (hp_sum : ∑ i : Fin n, p i = 1) :
    let A := (n : ℝ)⁻¹ * Finset.univ.sup' Finset.univ_nonempty (fun i ↦ L i / (p i : ℝ))
    let σStar := (n : ℝ)⁻¹ * ∑ i : Fin n, (f i xStar - sInf (Set.range (f i)))
    ExpectedResidual (singleElemPMF p hp_sum).toMeasure
      (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad grad)
      (fun i x ↦ samplingGrad grad (fun j ↦ singleElemWeight (fun k ↦ (p k : ℝ)) i j) x)
      A 0 (2 * A * σStar) := by
  intro A σStar
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  set ℙ := (singleElemPMF p hp_sum).toMeasure
  have hA_nonneg : 0 ≤ A := by
    obtain ⟨i₀⟩ := (inferInstance : Nonempty (Fin n))
    have h0 : 0 ≤ L i₀ / (p i₀ : ℝ) :=
      div_nonneg (hsmooth i₀).nonneg (NNReal.coe_nonneg _)
    exact mul_nonneg (by positivity)
      (h0.trans (Finset.le_sup' (fun i ↦ L i / (p i : ℝ)) (Finset.mem_univ i₀)))
  have hσ_nonneg : 0 ≤ σStar := by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ ?_)
    exact sub_nonneg.mpr (csInf_le (hbdd i) (mem_range_self xStar))
  refine ⟨hA_nonneg, le_rfl, by positivity, fun x ↦ ⟨Integrable.of_finite, ?_⟩⟩
  have hpmf_int : ∀ φ : Fin n → ℝ, ∫ i, φ i ∂ℙ = ∑ i : Fin n, (p i : ℝ) * φ i := by
    intro φ
    rw [MeasureTheory.integral_fintype Integrable.of_finite]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [ℙ, singleElemPMF_def, Measure.real, smul_eq_mul]
  rw [hpmf_int]
  have hlow : ∀ i (y : H), sInf (Set.range (f i)) ≤ f i y :=
    fun i y ↦ csInf_le (hbdd i) (mem_range_self y)
  have hterm : ∀ i : Fin n,
      (p i : ℝ) * ‖samplingGrad grad (fun j ↦ singleElemWeight (fun k ↦ (p k : ℝ)) i j) x‖ ^ 2 ≤
        2 * A * ((n : ℝ)⁻¹ * (f i x - sInf (Set.range (f i)))) := by
    intro i
    have hpi : (0 : ℝ) < p i := hp_pos i
    have hsum_i : ∑ j : Fin n, singleElemWeight (fun k ↦ (p k : ℝ)) i j • grad j x =
        ((p i : ℝ))⁻¹ • grad i x := by
      simp [singleElemWeight_def]
    rw [samplingGrad_apply, hsum_i, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hn_pos), abs_of_pos (inv_pos.mpr hpi), mul_pow, mul_pow]
    have hLi : L i / (p i : ℝ) ≤
        Finset.univ.sup' Finset.univ_nonempty (fun j ↦ L j / (p j : ℝ)) :=
      Finset.le_sup' (fun j ↦ L j / (p j : ℝ)) (Finset.mem_univ i)
    calc
      (p i : ℝ) * (((n : ℝ)⁻¹) ^ 2 * (((p i : ℝ)⁻¹) ^ 2 * ‖grad i x‖ ^ 2))
        = ((n : ℝ)⁻¹) ^ 2 * (p i : ℝ)⁻¹ * ‖grad i x‖ ^ 2 := by field_simp [hpi.ne']
      _ ≤ ((n : ℝ)⁻¹) ^ 2 * (p i : ℝ)⁻¹ * (2 * L i * (f i x - sInf (Set.range (f i)))) :=
          mul_le_mul_of_nonneg_left (norm_grad_sq_le_two_mul_sub (hsmooth i) (hlow i) x)
            (by positivity)
      _ = 2 * ((n : ℝ)⁻¹ * (L i / (p i : ℝ))) * ((n : ℝ)⁻¹ * (f i x - sInf (Set.range (f i)))) := by
          field_simp [hn_pos.ne', hpi.ne']
      _ ≤ 2 * A * ((n : ℝ)⁻¹ * (f i x - sInf (Set.range (f i)))) := by
          have hgap : 0 ≤ (n : ℝ)⁻¹ * (f i x - sInf (Set.range (f i))) :=
            mul_nonneg (by positivity) (sub_nonneg.mpr (hlow i x))
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLi (by positivity)) zero_le_two)
            hgap
  have hinf_eq := sInf_range_finiteSumObj_eq hmin
  calc
    ∑ i : Fin n,
        (p i : ℝ) * ‖samplingGrad grad (fun j ↦ singleElemWeight (fun k ↦ (p k : ℝ)) i j) x‖ ^ 2
      ≤ ∑ i : Fin n, 2 * A * ((n : ℝ)⁻¹ * (f i x - sInf (Set.range (f i)))) :=
        Finset.sum_le_sum fun i _ ↦ hterm i
    _ = 2 * A * (TauCeti.finiteSumObj f x - sInf (Set.range (TauCeti.finiteSumObj f))) +
          0 * ‖TauCeti.finiteSumGrad grad x‖ ^ 2 + 2 * A * σStar := by
        rw [hinf_eq]
        simp only [TauCeti.finiteSumObj_def, σStar, zero_mul, add_zero, ← Finset.mul_sum,
          Finset.sum_sub_distrib]
        ring

/-- Uniform probability mass function on subsets of `Fin n` of cardinality `τ`. -/
noncomputable def tauNicePMF (n τ : ℕ) (_hτ1 : 1 ≤ τ) (hτn : τ ≤ n) :
    PMF (Finset.univ.powersetCard τ : Finset (Finset (Fin n))) :=
  PMF.ofFintype (fun _ ↦ ((Fintype.card
      (Finset.univ.powersetCard τ : Finset (Finset (Fin n))) : ℝ≥0∞))⁻¹) (by
    have hne : Nonempty (Finset.univ.powersetCard τ : Finset (Finset (Fin n))) :=
      Finset.Nonempty.to_subtype (Finset.powersetCard_nonempty.mpr (by simpa using hτn))
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.mul_inv_cancel]
    · exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    · exact ENNReal.natCast_ne_top _)

/-- Definitional unfolding of `Optimization.tauNicePMF`. -/
theorem tauNicePMF_def (n τ : ℕ) (hτ1 : 1 ≤ τ) (hτn : τ ≤ n) :
    tauNicePMF n τ hτ1 hτn = PMF.ofFintype (fun _ ↦ ((Fintype.card
      (Finset.univ.powersetCard τ : Finset (Finset (Fin n))) : ℝ≥0∞))⁻¹) (by
      have hne : Nonempty (Finset.univ.powersetCard τ : Finset (Finset (Fin n))) :=
        Finset.Nonempty.to_subtype (Finset.powersetCard_nonempty.mpr (by simpa using hτn))
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.mul_inv_cancel]
      · exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      · exact ENNReal.natCast_ne_top _) := by
  unfold tauNicePMF; rfl

/-- Sampling vector `v(S) = (n / τ) ∑_{i ∈ S} e_i` for `τ`-nice sampling. -/
noncomputable def tauNiceWeight (n τ : ℕ) (S : Finset (Fin n)) (i : Fin n) : ℝ :=
  if i ∈ S then (n : ℝ) / (τ : ℝ) else 0

/-- Definitional unfolding of `Optimization.tauNiceWeight`. -/
theorem tauNiceWeight_def (n τ : ℕ) (S : Finset (Fin n)) (i : Fin n) :
    tauNiceWeight n τ S i = if i ∈ S then (n : ℝ) / (τ : ℝ) else 0 := by
  unfold tauNiceWeight; rfl

private lemma tauNice_integral_eq {n τ : ℕ} (hτ1 : 1 ≤ τ) (hτn : τ ≤ n)
    (u : Fin n → H) :
    let P := (Finset.univ : Finset (Fin n)).powersetCard τ
    ∫ S, ‖samplingGrad (fun i _ ↦ u i) (tauNiceWeight n τ S.1) 0‖ ^ 2
        ∂(tauNicePMF n τ hτ1 hτn).toMeasure =
      (Nat.choose n τ : ℝ)⁻¹ * ∑ S ∈ P, ‖ProbabilityTheory.miniBatchAvg u S‖ ^ 2 := by
  intro P
  have hn_pos : (0 : ℝ) < n := by
    have : 1 ≤ n := hτ1.trans hτn
    exact Nat.cast_pos.mpr this
  have hτ_pos : (0 : ℝ) < τ := Nat.cast_pos.mpr hτ1
  rw [MeasureTheory.integral_fintype Integrable.of_finite]
  have hsum : ∑ S : P,
      ((tauNicePMF n τ hτ1 hτn).toMeasure).real {S} •
        ‖samplingGrad (fun i _ ↦ u i) (tauNiceWeight n τ S.1) 0‖ ^ 2 =
      ∑ S ∈ P, (Nat.choose n τ : ℝ)⁻¹ * ‖ProbabilityTheory.miniBatchAvg u S‖ ^ 2 := by
    have hcoe : ∑ S : P,
        ((tauNicePMF n τ hτ1 hτn).toMeasure).real {S} •
          ‖samplingGrad (fun i _ ↦ u i) (tauNiceWeight n τ S.1) 0‖ ^ 2 =
        ∑ S ∈ P.attach,
          ((tauNicePMF n τ hτ1 hτn).toMeasure).real {S} •
            ‖samplingGrad (fun i _ ↦ u i) (tauNiceWeight n τ S.1) 0‖ ^ 2 := rfl
    rw [hcoe]
    calc
      ∑ S ∈ P.attach,
          ((tauNicePMF n τ hτ1 hτn).toMeasure).real {S} •
            ‖samplingGrad (fun i _ ↦ u i) (tauNiceWeight n τ S.1) 0‖ ^ 2
        = ∑ S ∈ P.attach,
            (Nat.choose n τ : ℝ)⁻¹ * ‖ProbabilityTheory.miniBatchAvg u S.1‖ ^ 2 := by
          refine Finset.sum_congr rfl fun S _ ↦ ?_
          have hS : S.1 ∈ P := S.2
          have hpmf : ((tauNicePMF n τ hτ1 hτn).toMeasure).real {S} =
              (Nat.choose n τ : ℝ)⁻¹ := by
            simp [tauNicePMF_def, Measure.real, PMF.ofFintype_apply, P]
          have hS_card : S.1.card = τ := (Finset.mem_powersetCard.mp hS).2
          have hgS : samplingGrad (fun i _ ↦ u i) (tauNiceWeight n τ S.1) 0 =
              ProbabilityTheory.miniBatchAvg u S.1 := by
            rw [samplingGrad_apply, ProbabilityTheory.miniBatchAvg_def, hS_card,
              ← Finset.sum_subset (Finset.subset_univ S.1)
                (fun i _ hiS ↦ by simp [tauNiceWeight_def, hiS])]
            have hcongr : ∑ i ∈ S.1, tauNiceWeight n τ S.1 i • u i =
                ((n : ℝ) / (τ : ℝ)) • ∑ i ∈ S.1, u i := by
              rw [Finset.smul_sum]
              refine Finset.sum_congr rfl fun i hi ↦ by simp [tauNiceWeight_def, hi]
            rw [hcongr, smul_smul]
            congr 1
            field_simp [hn_pos.ne', hτ_pos.ne']
          rw [hpmf, hgS, smul_eq_mul]
      _ = ∑ S ∈ P, (Nat.choose n τ : ℝ)⁻¹ * ‖ProbabilityTheory.miniBatchAvg u S‖ ^ 2 := by
          exact Finset.sum_attach P
            (fun S ↦ (Nat.choose n τ : ℝ)⁻¹ * ‖ProbabilityTheory.miniBatchAvg u S‖ ^ 2)
  rw [hsum, ← Finset.mul_sum]

private lemma tauNice_second_moment_identity {n τ : ℕ} (hn2 : 2 ≤ n) (hτ1 : 1 ≤ τ) (hτn : τ ≤ n)
    (u : Fin n → H) :
    let P := (Finset.univ : Finset (Fin n)).powersetCard τ
    (Nat.choose n τ : ℝ)⁻¹ * ∑ S ∈ P, ‖ProbabilityTheory.miniBatchAvg u S‖ ^ 2 =
      ((n : ℝ) * ((τ : ℝ) - 1) / ((τ : ℝ) * ((n : ℝ) - 1))) *
        ‖(n : ℝ)⁻¹ • ∑ i : Fin n, u i‖ ^ 2 +
      (((n : ℝ) - (τ : ℝ)) / ((τ : ℝ) * ((n : ℝ) - 1))) *
        ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖u i‖ ^ 2) := by
  intro P
  have hn_pos : (0 : ℝ) < n := by positivity
  have hτ_pos : (0 : ℝ) < τ := by positivity
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn2; linarith
  have hchoose_pos : (0 : ℝ) < Nat.choose n τ := Nat.cast_pos.mpr (Nat.choose_pos hτn)
  set ubar : H := ProbabilityTheory.miniBatchAvg u Finset.univ
  have hubar : ubar = (n : ℝ)⁻¹ • ∑ i : Fin n, u i := by
    simp [ubar, ProbabilityTheory.miniBatchAvg_def]
  have hmean : (Nat.choose n τ : ℝ)⁻¹ • ∑ S ∈ P, ProbabilityTheory.miniBatchAvg u S = ubar := by
    have hmb := ProbabilityTheory.miniBatchAvg_powersetCard_eq
      (S := (Finset.univ : Finset (Fin n))) hτ1 (by simpa using hτn) u
    simpa [P, Finset.card_univ, Fintype.card_fin] using hmb
  have hmean_sum : ∑ S ∈ P, ProbabilityTheory.miniBatchAvg u S =
      (Nat.choose n τ : ℝ) • ubar := by
    have h := congrArg ((Nat.choose n τ : ℝ) • ·) hmean
    simpa [smul_smul, mul_inv_cancel₀ hchoose_pos.ne'] using h
  have hvar_split : (Nat.choose n τ : ℝ)⁻¹ * ∑ S ∈ P, ‖ProbabilityTheory.miniBatchAvg u S‖ ^ 2 =
      ‖ubar‖ ^ 2 + (Nat.choose n τ : ℝ)⁻¹ *
        ∑ S ∈ P, ‖ProbabilityTheory.miniBatchAvg u S - ubar‖ ^ 2 := by
    have hexp : ∑ S ∈ P, ‖ProbabilityTheory.miniBatchAvg u S - ubar‖ ^ 2 =
        (∑ S ∈ P, ‖ProbabilityTheory.miniBatchAvg u S‖ ^ 2) -
          (Nat.choose n τ : ℝ) * ‖ubar‖ ^ 2 := by
      have hs : ∑ S ∈ P, ‖ProbabilityTheory.miniBatchAvg u S - ubar‖ ^ 2 =
          ∑ S ∈ P, (‖ProbabilityTheory.miniBatchAvg u S‖ ^ 2 -
            2 * inner ℝ (ProbabilityTheory.miniBatchAvg u S) ubar + ‖ubar‖ ^ 2) :=
        Finset.sum_congr rfl fun S _ ↦ norm_sub_sq_real _ _
      rw [hs, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← sum_inner,
        hmean_sum, real_inner_smul_left, real_inner_self_eq_norm_sq, Finset.sum_const]
      have hP : (P.card : ℝ) = (Nat.choose n τ : ℝ) := by simp [P]
      rw [nsmul_eq_mul, hP]
      ring
    rw [hexp]
    field_simp [hchoose_pos.ne']
    ring
  have hmb := ProbabilityTheory.inv_choose_mul_sum_powersetCard_norm_miniBatchAvg_sub_sq_eq
    (S := (Finset.univ : Finset (Fin n))) hτ1 (by simpa using hτn) (by simpa using hn2) u
  have hpop := ProbabilityTheory.sum_norm_sub_miniBatchAvg_sq_eq (Finset.univ : Finset (Fin n)) u
  simp only [Finset.card_univ, Fintype.card_fin] at hmb hpop
  change (Nat.choose n τ : ℝ)⁻¹ * ∑ S ∈ P, ‖ProbabilityTheory.miniBatchAvg u S - ubar‖ ^ 2 = _
    at hmb
  rw [hvar_split, hmb, hpop, ← hubar]
  field_simp [hn_pos.ne', hτ_pos.ne', hn1_ne]
  ring

/-- `τ`-nice sampling Expected Residual constants (Khaled–Richtárik 2020, Prop. 3(2)):
for `2 ≤ n` and `1 ≤ τ ≤ n`, `A = ((n - τ) / (τ * (n - 1))) * Lmax`,
`B = (n * (τ - 1)) / (τ * (n - 1))`, and `C = 2 * A * σStar`. -/
theorem expectedResidual_of_tauNice {n τ : ℕ} (hn2 : 2 ≤ n) (hτ1 : 1 ≤ τ) (hτn : τ ≤ n)
    {L : Fin n → ℝ} {Lmax : ℝ} (hLmax : 0 < Lmax) (hLe : ∀ i, L i ≤ Lmax)
    {f : Fin n → H → ℝ} {grad : Fin n → H → H}
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad (L i) (f i) (grad i))
    (hbdd : ∀ i, BddBelow (Set.range (f i)))
    {xStar : H} (hmin : IsMinOn (TauCeti.finiteSumObj f) univ xStar) :
    let A := ((n : ℝ) - (τ : ℝ)) / ((τ : ℝ) * ((n : ℝ) - 1)) * Lmax
    let B := (n : ℝ) * ((τ : ℝ) - 1) / ((τ : ℝ) * ((n : ℝ) - 1))
    let σStar := (n : ℝ)⁻¹ * ∑ i : Fin n, (f i xStar - sInf (Set.range (f i)))
    ExpectedResidual (tauNicePMF n τ hτ1 hτn).toMeasure
      (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad grad)
      (fun S x ↦ samplingGrad grad (tauNiceWeight n τ S.1) x) A B (2 * A * σStar) := by
  intro A B σStar
  have hn_pos : (0 : ℝ) < n := by positivity
  have hτ_pos : (0 : ℝ) < τ := by positivity
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn2; linarith
  have hτn_le : (τ : ℝ) ≤ n := Nat.cast_le.mpr hτn
  have hτ1_ge : (1 : ℝ) ≤ τ := by exact_mod_cast hτ1
  have hA_nonneg : 0 ≤ A := by
    dsimp only [A]; exact mul_nonneg (div_nonneg (by linarith) (by positivity)) hLmax.le
  have hB_nonneg : 0 ≤ B := by
    dsimp only [B]; exact div_nonneg (mul_nonneg hn_pos.le (by linarith)) (by positivity)
  have hσ_nonneg : 0 ≤ σStar := by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ ?_)
    exact sub_nonneg.mpr (csInf_le (hbdd i) (mem_range_self xStar))
  refine ⟨hA_nonneg, hB_nonneg, by positivity, fun x ↦ ⟨Integrable.of_finite, ?_⟩⟩
  have hint_eq := tauNice_integral_eq (H := H) hτ1 hτn (fun i ↦ grad i x)
  have hmom := tauNice_second_moment_identity (H := H) hn2 hτ1 hτn (fun i ↦ grad i x)
  change ∫ S, ‖samplingGrad grad (tauNiceWeight n τ S.1) x‖ ^ 2
      ∂(tauNicePMF n τ hτ1 hτn).toMeasure = _ at hint_eq
  rw [hint_eq, hmom]
  have hinf_eq := sInf_range_finiteSumObj_eq hmin
  have hlow : ∀ i (y : H), sInf (Set.range (f i)) ≤ f i y :=
    fun i y ↦ csInf_le (hbdd i) (mem_range_self y)
  have hdiag_le : (n : ℝ)⁻¹ * ∑ i : Fin n, ‖grad i x‖ ^ 2 ≤
      2 * Lmax *
        (TauCeti.finiteSumObj f x - sInf (Set.range (TauCeti.finiteSumObj f)) + σStar) := by
    rw [hinf_eq]
    calc
      (n : ℝ)⁻¹ * ∑ i : Fin n, ‖grad i x‖ ^ 2
        ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, 2 * L i * (f i x - sInf (Set.range (f i))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
            norm_grad_sq_le_two_mul_sub (hsmooth i) (hlow i) x) (by positivity)
      _ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, 2 * Lmax * (f i x - sInf (Set.range (f i))) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hLe i) zero_le_two) (sub_nonneg.mpr (hlow i x))
      _ = 2 * Lmax *
            (TauCeti.finiteSumObj f x - TauCeti.finiteSumObj f xStar + σStar) := by
          simp only [TauCeti.finiteSumObj_def, σStar, ← Finset.mul_sum, Finset.sum_sub_distrib]
          ring
  have hcoeffA : 0 ≤ ((n : ℝ) - (τ : ℝ)) / ((τ : ℝ) * ((n : ℝ) - 1)) :=
    div_nonneg (by linarith) (by positivity)
  have hboundA := mul_le_mul_of_nonneg_left hdiag_le hcoeffA
  have hA_rewrite : ((n : ℝ) - (τ : ℝ)) / ((τ : ℝ) * ((n : ℝ) - 1)) *
      (2 * Lmax *
        (TauCeti.finiteSumObj f x - sInf (Set.range (TauCeti.finiteSumObj f)) + σStar)) =
      2 * A * (TauCeti.finiteSumObj f x - sInf (Set.range (TauCeti.finiteSumObj f))) +
        2 * A * σStar := by
    dsimp only [A]; ring
  rw [hA_rewrite] at hboundA
  rw [TauCeti.finiteSumGrad_def]
  dsimp only [B]
  linarith

/-- `xStar`-convex `τ`-nice sampling Expected Residual constants (sharpened Gower et al. 2021,
Prop. 3.3): when each `f i` is `(L i)`-smooth (`L i ≤ Lmax`) and convex at a stationary minimizer
`xStar` (`TauCeti.finiteSumGrad grad xStar = 0`), `Optimization.ExpectedResidual` holds with
`A = 2 * ((n - τ) / (τ * (n - 1))) * Lmax`, `B = 1`, and
`C = 2 * ((n - τ) / (τ * (n - 1))) * ((1 / n) ∑ i, ‖grad i xStar‖ ^ 2)`. -/
theorem expectedResidual_of_tauNice_convex {n τ : ℕ} (hn2 : 2 ≤ n) (hτ1 : 1 ≤ τ) (hτn : τ ≤ n)
    {L : Fin n → ℝ} {Lmax : ℝ} (hLmax : 0 < Lmax) (hLe : ∀ i, L i ≤ Lmax)
    {f : Fin n → H → ℝ} {grad : Fin n → H → H}
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad (L i) (f i) (grad i))
    {xStar : H} (hmin : IsMinOn (TauCeti.finiteSumObj f) univ xStar)
    (hgrad0 : TauCeti.finiteSumGrad grad xStar = 0)
    (hconv : ∀ i x, f i xStar + inner ℝ (grad i xStar) (x - xStar) ≤ f i x) :
    let A := 2 * (((n : ℝ) - (τ : ℝ)) / ((τ : ℝ) * ((n : ℝ) - 1))) * Lmax
    let C := 2 * (((n : ℝ) - (τ : ℝ)) / ((τ : ℝ) * ((n : ℝ) - 1))) *
      ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖grad i xStar‖ ^ 2)
    ExpectedResidual (tauNicePMF n τ hτ1 hτn).toMeasure
      (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad grad)
      (fun S x ↦ samplingGrad grad (tauNiceWeight n τ S.1) x) A 1 C := by
  intro A C
  have hn_pos : (0 : ℝ) < n := by positivity
  have hτ_pos : (0 : ℝ) < τ := by positivity
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn2; linarith
  have hτn_le : (τ : ℝ) ≤ n := Nat.cast_le.mpr hτn
  have hcoeff_nonneg : 0 ≤ ((n : ℝ) - (τ : ℝ)) / ((τ : ℝ) * ((n : ℝ) - 1)) :=
    div_nonneg (by linarith) (by positivity)
  have hA_nonneg : 0 ≤ A := mul_nonneg (mul_nonneg zero_le_two hcoeff_nonneg) hLmax.le
  have hC_nonneg : 0 ≤ C := by
    dsimp only [C]
    exact mul_nonneg (mul_nonneg zero_le_two hcoeff_nonneg)
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  refine ⟨hA_nonneg, zero_le_one, hC_nonneg, fun x ↦ ⟨Integrable.of_finite, ?_⟩⟩
  have hint_eq := tauNice_integral_eq (H := H) hτ1 hτn (fun i ↦ grad i x)
  change ∫ S, ‖samplingGrad grad (tauNiceWeight n τ S.1) x‖ ^ 2
      ∂(tauNicePMF n τ hτ1 hτn).toMeasure = _ at hint_eq
  rw [hint_eq]
  have hvar := ProbabilityTheory.inv_choose_mul_sum_powersetCard_norm_miniBatchAvg_sub_sq_eq
    (S := (Finset.univ : Finset (Fin n))) hτ1 (by simpa using hτn) (by simpa using hn2)
    (fun i ↦ grad i x)
  have hpop := ProbabilityTheory.sum_norm_sub_miniBatchAvg_sq_le
    (Finset.univ : Finset (Fin n)) (fun i ↦ grad i x)
  have hchoose_pos : (0 : ℝ) < Nat.choose n τ := Nat.cast_pos.mpr (Nat.choose_pos hτn)
  set P := (Finset.univ : Finset (Fin n)).powersetCard τ
  set gbar : H := TauCeti.finiteSumGrad grad x
  have hgbar : ProbabilityTheory.miniBatchAvg (fun i ↦ grad i x) Finset.univ = gbar := by
    simp [gbar, TauCeti.finiteSumGrad_def, ProbabilityTheory.miniBatchAvg_def]
  rw [hgbar] at hpop
  have hmean : (Nat.choose n τ : ℝ)⁻¹ • ∑ S ∈ P,
      ProbabilityTheory.miniBatchAvg (fun i ↦ grad i x) S = gbar := by
    rw [← hgbar]
    have hmb := ProbabilityTheory.miniBatchAvg_powersetCard_eq
      (S := (Finset.univ : Finset (Fin n))) hτ1 (by simpa using hτn) (fun i ↦ grad i x)
    simpa [P, Finset.card_univ, Fintype.card_fin] using hmb
  have hmean_sum : ∑ S ∈ P, ProbabilityTheory.miniBatchAvg (fun i ↦ grad i x) S =
      (Nat.choose n τ : ℝ) • gbar := by
    have h := congrArg ((Nat.choose n τ : ℝ) • ·) hmean
    simpa [smul_smul, mul_inv_cancel₀ hchoose_pos.ne'] using h
  have hsplit_eq : (Nat.choose n τ : ℝ)⁻¹ *
      ∑ S ∈ P, ‖ProbabilityTheory.miniBatchAvg (fun i ↦ grad i x) S‖ ^ 2 =
      ‖gbar‖ ^ 2 + (Nat.choose n τ : ℝ)⁻¹ *
        ∑ S ∈ P, ‖ProbabilityTheory.miniBatchAvg (fun i ↦ grad i x) S - gbar‖ ^ 2 := by
    have hexp : ∑ S ∈ P, ‖ProbabilityTheory.miniBatchAvg (fun i ↦ grad i x) S - gbar‖ ^ 2 =
        (∑ S ∈ P, ‖ProbabilityTheory.miniBatchAvg (fun i ↦ grad i x) S‖ ^ 2) -
          (Nat.choose n τ : ℝ) * ‖gbar‖ ^ 2 := by
      have hs : ∑ S ∈ P, ‖ProbabilityTheory.miniBatchAvg (fun i ↦ grad i x) S - gbar‖ ^ 2 =
          ∑ S ∈ P, (‖ProbabilityTheory.miniBatchAvg (fun i ↦ grad i x) S‖ ^ 2 -
            2 * inner ℝ (ProbabilityTheory.miniBatchAvg (fun i ↦ grad i x) S) gbar +
            ‖gbar‖ ^ 2) :=
        Finset.sum_congr rfl fun S _ ↦ norm_sub_sq_real _ _
      rw [hs, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← sum_inner,
        hmean_sum, real_inner_smul_left, real_inner_self_eq_norm_sq, Finset.sum_const]
      have hP : (P.card : ℝ) = (Nat.choose n τ : ℝ) := by simp [P]
      rw [nsmul_eq_mul, hP]
      ring
    rw [hexp]
    field_simp [hchoose_pos.ne']
    ring
  simp only [Finset.card_univ, Fintype.card_fin, hgbar] at hvar
  have hvar_le : (Nat.choose n τ : ℝ)⁻¹ *
      ∑ S ∈ P, ‖ProbabilityTheory.miniBatchAvg (fun i ↦ grad i x) S - gbar‖ ^ 2 ≤
      (((n : ℝ) - (τ : ℝ)) / ((τ : ℝ) * ((n : ℝ) - 1))) *
        ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖grad i x‖ ^ 2) := by
    change (Nat.choose n τ : ℝ)⁻¹ *
      ∑ S ∈ P, ‖ProbabilityTheory.miniBatchAvg (fun i ↦ grad i x) S - gbar‖ ^ 2 = _ at hvar
    rw [hvar]
    have hcoeff_inv : ((n : ℝ) - (τ : ℝ)) / (((n : ℝ) - 1) * (τ : ℝ)) =
        ((n : ℝ) - (τ : ℝ)) / ((τ : ℝ) * ((n : ℝ) - 1)) := by ring
    rw [hcoeff_inv]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hpop (inv_nonneg.mpr hn_pos.le)) hcoeff_nonneg
  have hbreg : ∀ i : Fin n, ‖grad i x - grad i xStar‖ ^ 2 ≤
      2 * Lmax * (f i x - f i xStar - inner ℝ (grad i xStar) (x - xStar)) := by
    intro i
    let φ : H → ℝ := fun z ↦ f i z - f i xStar - inner ℝ (grad i xStar) (z - xStar)
    let gφ : H → H := fun z ↦ grad i z - grad i xStar
    have hφ_smooth : TauCeti.HasLipschitzGrad Lmax φ gφ := by
      refine ⟨hLmax.le, fun z ↦ ?_, fun u v ↦ ?_⟩
      · have h1 : HasFDerivAt (fun w ↦ f i w - f i xStar) (innerSL ℝ (grad i z)) z :=
          ((hsmooth i).hasFDerivAt z).sub_const (f i xStar)
        have h2 : HasFDerivAt (fun w ↦ inner ℝ (grad i xStar) (w - xStar))
            (innerSL ℝ (grad i xStar)) z := by
          have hlin : (fun w ↦ inner ℝ (grad i xStar) (w - xStar)) =
              fun w ↦ (innerSL ℝ (grad i xStar)) w - inner ℝ (grad i xStar) xStar := by
            ext w; simp [inner_sub_right]
          rw [hlin]
          exact (innerSL ℝ (grad i xStar)).hasFDerivAt.sub_const _
        have hsub : HasFDerivAt φ (innerSL ℝ (gφ z)) z := by
          convert h1.sub h2 using 1
          ext v; simp [gφ]
        exact hsub
      · have hsub : gφ u - gφ v = grad i u - grad i v := by simp [gφ, sub_sub_sub_cancel_right]
        rw [hsub]
        exact ((hsmooth i).lipschitz u v).trans (mul_le_mul_of_nonneg_right (hLe i) (norm_nonneg _))
    have hφ_low : ∀ z, 0 ≤ φ z := fun z ↦ by
      have hc := hconv i z
      dsimp only [φ]; linarith
    have hres := norm_grad_sq_le_two_mul_sub hφ_smooth hφ_low x
    simpa [φ, gφ, sub_zero] using hres
  have hsum_grad_star : ∑ i : Fin n, inner ℝ (grad i xStar) (x - xStar) = 0 := by
    have h0 : inner ℝ (TauCeti.finiteSumGrad grad xStar) (x - xStar) = 0 := by
      rw [hgrad0, inner_zero_left]
    rw [TauCeti.finiteSumGrad_def, inner_smul_left, RCLike.conj_to_real, sum_inner] at h0
    rcases mul_eq_zero.mp h0 with hinv | hsum
    · exfalso; exact (inv_ne_zero hn_pos.ne') hinv
    · exact hsum
  have hgrad_split : (n : ℝ)⁻¹ * ∑ i : Fin n, ‖grad i x‖ ^ 2 ≤
      4 * Lmax * (TauCeti.finiteSumObj f x - sInf (Set.range (TauCeti.finiteSumObj f))) +
        2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖grad i xStar‖ ^ 2) := by
    have hpt : ∀ i : Fin n, ‖grad i x‖ ^ 2 ≤
        2 * ‖grad i x - grad i xStar‖ ^ 2 + 2 * ‖grad i xStar‖ ^ 2 := by
      intro i
      have htri : ‖grad i x‖ ≤ ‖grad i x - grad i xStar‖ + ‖grad i xStar‖ := by
        simpa [sub_add_cancel] using norm_add_le (grad i x - grad i xStar) (grad i xStar)
      have hsq : ‖grad i x‖ ^ 2 ≤ (‖grad i x - grad i xStar‖ + ‖grad i xStar‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖grad i x - grad i xStar‖ - ‖grad i xStar‖)]
    have hinf_eq := sInf_range_finiteSumObj_eq hmin
    rw [hinf_eq]
    have hsum_breg : ∑ i : Fin n, ‖grad i x - grad i xStar‖ ^ 2 ≤
        ∑ i : Fin n, 2 * Lmax * (f i x - f i xStar - inner ℝ (grad i xStar) (x - xStar)) :=
      Finset.sum_le_sum fun i _ ↦ hbreg i
    have hsum_scaled :
        2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖grad i x - grad i xStar‖ ^ 2) ≤
          2 * ((n : ℝ)⁻¹ * ∑ i : Fin n,
            2 * Lmax * (f i x - f i xStar - inner ℝ (grad i xStar) (x - xStar))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hsum_breg (inv_nonneg.mpr hn_pos.le)) zero_le_two
    calc
      (n : ℝ)⁻¹ * ∑ i : Fin n, ‖grad i x‖ ^ 2
        ≤ (n : ℝ)⁻¹ * ∑ i : Fin n,
            (2 * ‖grad i x - grad i xStar‖ ^ 2 + 2 * ‖grad i xStar‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hpt i) (inv_nonneg.mpr hn_pos.le)
      _ = 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖grad i x - grad i xStar‖ ^ 2) +
            2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖grad i xStar‖ ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
      _ ≤ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n,
              2 * Lmax * (f i x - f i xStar - inner ℝ (grad i xStar) (x - xStar))) +
            2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖grad i xStar‖ ^ 2) :=
          add_le_add hsum_scaled le_rfl
      _ = 4 * Lmax * (TauCeti.finiteSumObj f x - TauCeti.finiteSumObj f xStar) +
            2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖grad i xStar‖ ^ 2) := by
          simp only [TauCeti.finiteSumObj_def, ← Finset.mul_sum, Finset.sum_sub_distrib,
            hsum_grad_star]
          ring
  have hscaled := mul_le_mul_of_nonneg_left hgrad_split hcoeff_nonneg
  have halg : ((n : ℝ) - (τ : ℝ)) / ((τ : ℝ) * ((n : ℝ) - 1)) *
      (4 * Lmax * (TauCeti.finiteSumObj f x - sInf (Set.range (TauCeti.finiteSumObj f))) +
        2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖grad i xStar‖ ^ 2)) =
      2 * A * (TauCeti.finiteSumObj f x - sInf (Set.range (TauCeti.finiteSumObj f))) + C := by
    dsimp only [A, C]; ring
  rw [halg] at hscaled
  rw [hsplit_eq]
  dsimp only [gbar] at hvar_le
  linarith

/-- Full-batch (`τ = n`) specialization of `Optimization.expectedResidual_of_tauNice`:
`A = 0`, `B = 1`, `C = 0`. -/
theorem expectedResidual_of_tauNice_full {n : ℕ} (hn2 : 2 ≤ n)
    {L : Fin n → ℝ} {Lmax : ℝ} (hLmax : 0 < Lmax) (hLe : ∀ i, L i ≤ Lmax)
    {f : Fin n → H → ℝ} {grad : Fin n → H → H}
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad (L i) (f i) (grad i))
    (hbdd : ∀ i, BddBelow (Set.range (f i)))
    {xStar : H} (hmin : IsMinOn (TauCeti.finiteSumObj f) univ xStar) :
    ExpectedResidual (tauNicePMF n n (by omega) le_rfl).toMeasure
      (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad grad)
      (fun S x ↦ samplingGrad grad (tauNiceWeight n n S.1) x) 0 1 0 := by
  have h := expectedResidual_of_tauNice hn2 (by omega : 1 ≤ n) le_rfl hLmax hLe hsmooth hbdd hmin
  have hA : ((n : ℝ) - (n : ℝ)) / ((n : ℝ) * ((n : ℝ) - 1)) * Lmax = 0 := by simp
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn2; linarith
  have hB : (n : ℝ) * ((n : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) - 1)) = 1 := by
    field_simp [hn_ne, hn1_ne]
  simpa [hA, hB] using h

end SpecialSamplings

section Witness

/-- Non-trivial witness on `EuclideanSpace ℝ (Fin 2)` showing that `TauCeti.HasLipschitzGrad` and
`Optimization.ExpectedResidual` are jointly inhabited on a genuine two-component quadratic finite
sum with distinct minimizers (`σStar > 0`) under uniform single-element sampling. -/
theorem exists_expectedResidual_witness :
    ∃ (L : Fin 2 → ℝ) (f : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (grad : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (xStar : EuclideanSpace ℝ (Fin 2)) (A B C : ℝ),
      (∀ i, TauCeti.HasLipschitzGrad (L i) (f i) (grad i)) ∧
      IsMinOn (TauCeti.finiteSumObj f) univ xStar ∧
      0 < C ∧
      ExpectedResidual
        (singleElemPMF (fun _ : Fin 2 ↦ (1 / 2 : ℝ≥0)) (by norm_num)).toMeasure
        (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad grad)
        (fun i x ↦
          samplingGrad grad (fun j ↦ singleElemWeight (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) i j) x)
        A B C := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let f : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun i x ↦
    if i = 0 then (1 / 2 : ℝ) * ‖x - e0‖ ^ 2 else (1 / 2 : ℝ) * ‖x + e0‖ ^ 2
  let grad : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun i x ↦
    if i = 0 then x - e0 else x + e0
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  have hsmooth : ∀ i : Fin 2, TauCeti.HasLipschitzGrad 1 (f i) (grad i) := by
    intro i
    refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩
    · fin_cases i
      · have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z - e0‖ ^ 2)
            (2 • innerSL ℝ (x - e0)) x := TauCeti.hasFDerivAt_norm_sq_sub e0 x
        have h2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖z - e0‖ ^ 2)
            ((1 / 2 : ℝ) • (2 • innerSL ℝ (x - e0))) x := h1.const_smul (1 / 2 : ℝ)
        convert h2 using 1
        · ext z; simp [f]
        · ext v; simp [grad]
      · have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z - (-e0)‖ ^ 2)
            (2 • innerSL ℝ (x - (-e0))) x := TauCeti.hasFDerivAt_norm_sq_sub (-e0) x
        have h2 : HasFDerivAt
            (fun z : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖z - (-e0)‖ ^ 2)
            ((1 / 2 : ℝ) • (2 • innerSL ℝ (x - (-e0)))) x := h1.const_smul (1 / 2 : ℝ)
        convert h2 using 1
        · ext z; simp [f, sub_neg_eq_add]
        · ext v; simp [grad, sub_neg_eq_add]
    · fin_cases i <;> simp [grad]
  have hbdd : ∀ i : Fin 2, BddBelow (Set.range (f i)) := by
    intro i
    refine ⟨0, ?_⟩
    rintro _ ⟨x, rfl⟩
    fin_cases i <;> dsimp [f] <;> positivity
  have hpar : ∀ x : EuclideanSpace ℝ (Fin 2),
      TauCeti.finiteSumObj f x = (1 / 2 : ℝ) * (‖x‖ ^ 2 + 1) := by
    intro x
    rw [TauCeti.finiteSumObj_def, Fin.sum_univ_two]
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero, f]
    have hnorm : ‖x - e0‖ ^ 2 + ‖x + e0‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖e0‖ ^ 2) := by
      have h1 := norm_add_sq_real x e0
      have h2 := norm_sub_sq_real x e0
      linarith
    rw [he0_norm] at hnorm
    change (↑2 : ℝ)⁻¹ * (1 / 2 * ‖x - e0‖ ^ 2 + 1 / 2 * ‖x + e0‖ ^ 2) = 1 / 2 * (‖x‖ ^ 2 + 1)
    linarith
  have hmin : IsMinOn (TauCeti.finiteSumObj f) univ 0 := by
    intro x _
    change TauCeti.finiteSumObj f 0 ≤ TauCeti.finiteSumObj f x
    rw [hpar x, hpar 0]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
      mul_one]
    nlinarith [sq_nonneg ‖x‖]
  have hp_pos : ∀ _ : Fin 2, (0 : ℝ≥0) < (1 / 2 : ℝ≥0) := fun _ ↦ by norm_num
  have hp_sum : ∑ _ : Fin 2, (1 / 2 : ℝ≥0) = 1 := by norm_num
  have her := expectedResidual_of_singleElem hsmooth hbdd hmin hp_pos hp_sum
  dsimp only at her
  have hsup : (Finset.univ : Finset (Fin 2)).sup' Finset.univ_nonempty
      (fun _ ↦ (1 : ℝ) / ((1 / 2 : ℝ≥0) : ℝ)) = 2 := by
    simp
  have hinf0 : sInf (Set.range (f 0)) = 0 := by
    refine le_antisymm (csInf_le (hbdd 0) ⟨e0, by simp [f]⟩) ?_
    refine le_csInf (range_nonempty _) ?_
    rintro _ ⟨x, rfl⟩; simp [f]
  have hinf1 : sInf (Set.range (f 1)) = 0 := by
    refine le_antisymm (csInf_le (hbdd 1) ⟨-e0, by simp [f]⟩) ?_
    refine le_csInf (range_nonempty _) ?_
    rintro _ ⟨x, rfl⟩; simp [f]
  have hf0 : f 0 0 = 1 / 2 := by simp [f, he0_norm]
  have hf1 : f 1 0 = 1 / 2 := by simp [f, he0_norm]
  refine ⟨fun _ ↦ 1, f, grad, 0,
    (↑2 : ℝ)⁻¹ * (Finset.univ : Finset (Fin 2)).sup' Finset.univ_nonempty
      (fun _ ↦ (1 : ℝ) / ((1 / 2 : ℝ≥0) : ℝ)),
    0,
    2 * ((↑2 : ℝ)⁻¹ * (Finset.univ : Finset (Fin 2)).sup' Finset.univ_nonempty
      (fun _ ↦ (1 : ℝ) / ((1 / 2 : ℝ≥0) : ℝ))) *
      ((↑2 : ℝ)⁻¹ * ∑ i : Fin 2, (f i 0 - sInf (Set.range (f i)))),
    hsmooth, hmin, ?_, her⟩
  rw [hsup]
  simp only [Fin.sum_univ_two, Fin.isValue, hf0, hf1, hinf0, hinf1]
  norm_num

end Witness

end ExpectedResidual

end Optimization
