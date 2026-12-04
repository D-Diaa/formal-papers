/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.DifferentialInclusion
public import PaperLib.Analysis.ODE.HyperbolicLinear

import PaperLib.Analysis.ODE.Caratheodory
import PaperLib.Analysis.ODE.PlanarStability
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp

/-!
# Carathéodory Linear ODEs, Input-to-State Stability, CICS, and Block Damped Oscillators

This module develops Carathéodory linear inhomogeneous ODE theory on half-lines `[t₀, ∞)`,
exponential Input-to-State Stability (ISS), the Converging-Input Converging-State (CICS) theorem
for Hurwitz-stable operators, and the exact Hurwitz stability criterion for `2 × 2` block damped
oscillator matrices:

1. **Carathéodory linear solutions on `[t₀, ∞)`** (`ODE.IsLinearCaratheodorySolFrom`): integral
   solution predicate on `[t₀, ∞)` with locally integrable forcing `g`, complete definitional API,
   linear combinations, basepoint shifting (`shift`), absolute continuity on compact subintervals
   (reusing `ODE.IsAbsolutelyContinuousOn`), classical-to-Carathéodory lift (`of_hasDerivAt`,
   `of_isLinearSol`), and almost-everywhere differentiability on `[t₀, ∞)` (`ae_hasDerivAt`,
   reusing `ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral`).
2. **Carathéodory variation-of-constants formula**
   (`ODE.IsLinearCaratheodorySolFrom.eq_variationOfConstants`): every Carathéodory solution on a
   Banach space satisfies
   `x t = exp ((t - t₀) • A) (x t₀) + ∫ s in t₀..t, exp ((t - s) • A) (g s)` for all `t ≥ t₀`,
   proved via the smooth integrating factor `s ↦ exp ((-s) • A) (x s)`.
3. **Input-to-State Stability (ISS) and Converging-Input Converging-State (CICS)**:
   Banach-space exponential ISS bound under operator-norm decay (`ODE.norm_le_iss_of_exp_decay`),
   Hurwitz ISS bounds on finite intervals and global rays
   (`ODE.exists_iss_bound_of_isHurwitzStable`, `ODE.exists_iss_bound_Ici_of_isHurwitzStable`), and
   CICS convergence for both a.e.-vanishing and pointwise-vanishing inputs
   (`ODE.tendsto_zero_of_isLinearCaratheodorySolFrom_of_ae_vanishing`,
   `ODE.tendsto_zero_of_isLinearCaratheodorySolFrom_of_tendsto_zero`).
4. **`2 × 2` block damped-oscillator Hurwitz criterion** (`Matrix.dampedOscillatorMatrix`):
   explicit block matrix `fromBlocks 0 1 (-a • 1) (-b • 1)`, exact characteristic polynomial
   `(X ^ 2 + C b * X + C a) ^ Fintype.card ι` via unimodular block-elementary elimination,
   exact Hurwitz equivalence `0 < a ∧ 0 < b` (reusing `ODE.forall_re_neg_of_quadratic_iff`), and
   `[Nontrivial]` positive, discontinuous-Carathéodory, and sharpness witnesses.

## Main declarations

* `ODE.IsLinearCaratheodorySolFrom`, `ODE.isLinearCaratheodorySolFrom_def`,
  `ODE.isLinearCaratheodorySolFrom_iff`, `ODE.IsLinearCaratheodorySolFrom.continuousOn`,
  `ODE.IsLinearCaratheodorySolFrom.intervalIntegrable`,
  `ODE.IsLinearCaratheodorySolFrom.eq_add_intervalIntegral`,
  `ODE.IsLinearCaratheodorySolFrom.isAbsolutelyContinuousOn`,
  `ODE.IsLinearCaratheodorySolFrom.ae_hasDerivAt`, `ODE.IsLinearCaratheodorySolFrom.of_hasDerivAt`,
  `ODE.IsLinearCaratheodorySolFrom.of_isLinearSol`, `ODE.isLinearCaratheodorySolFrom_zero`,
  `ODE.IsLinearCaratheodorySolFrom.add`, `ODE.IsLinearCaratheodorySolFrom.neg`,
  `ODE.IsLinearCaratheodorySolFrom.sub`, `ODE.IsLinearCaratheodorySolFrom.smul`,
  `ODE.IsLinearCaratheodorySolFrom.shift`.
* `ODE.IsLinearCaratheodorySolFrom.eq_variationOfConstants`.
* `ODE.norm_le_iss_of_exp_decay`, `ODE.exists_iss_bound_of_isHurwitzStable`,
  `ODE.exists_iss_bound_Ici_of_isHurwitzStable`.
* `ODE.tendsto_zero_of_isLinearCaratheodorySolFrom_of_ae_vanishing`,
  `ODE.tendsto_zero_of_isLinearCaratheodorySolFrom_of_tendsto_zero`.
* `Matrix.dampedOscillatorMatrix`, `Matrix.dampedOscillatorMatrix_def`,
  `Matrix.dampedOscillatorMatrix_toBlocks₁₁`, `Matrix.dampedOscillatorMatrix_toBlocks₁₂`,
  `Matrix.dampedOscillatorMatrix_toBlocks₂₁`, `Matrix.dampedOscillatorMatrix_toBlocks₂₂`,
  `Matrix.charpoly_dampedOscillatorMatrix`, `Matrix.isHurwitzStable_dampedOscillatorMatrix_of_pos`,
  `Matrix.isHurwitzStable_dampedOscillatorMatrix_iff`,
  `Matrix.isHurwitzStable_toEuclideanCLM_dampedOscillatorMatrix_iff`.
* `Matrix.isHurwitzStable_dampedOscillatorMatrix_fin_two`,
  `Matrix.not_isHurwitzStable_dampedOscillatorMatrix_fin_two_undamped`,
  `Matrix.not_isHurwitzStable_dampedOscillatorMatrix_fin_two_zero_stiffness`,
  `ODE.exists_isLinearCaratheodorySolFrom_cics_witness_and_counterexamples`.
-/

public section

open Filter MeasureTheory NormedSpace Polynomial Set Topology

/-! ### 1. Carathéodory Linear Inhomogeneous ODEs on `[t₀, ∞)` -/

namespace ODE

section LinearCaratheodory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A curve `x : ℝ → E` is a **Carathéodory solution** of `x'(t) = A (x t) + g t` on `[t₀, ∞)` if
`x` is continuous on `[t₀, ∞)`, `g` is interval-integrable on `[t₀, T]` for every `T > t₀`, and
`x t = x t₀ + ∫ s in t₀..t, (A (x s) + g s)` for all `t ∈ [t₀, T]`. -/
def IsLinearCaratheodorySolFrom (A : E →L[ℝ] E) (g : ℝ → E) (t₀ : ℝ) (x : ℝ → E) : Prop :=
  ContinuousOn x (Ici t₀) ∧
    ∀ T > t₀, IntervalIntegrable g volume t₀ T ∧
      ∀ t ∈ Icc t₀ T, x t = x t₀ + ∫ s in t₀..t, (A (x s) + g s)

/-- Definitional unfolding of `ODE.IsLinearCaratheodorySolFrom`. -/
theorem isLinearCaratheodorySolFrom_def (A : E →L[ℝ] E) (g : ℝ → E) (t₀ : ℝ) (x : ℝ → E) :
    IsLinearCaratheodorySolFrom A g t₀ x =
      (ContinuousOn x (Ici t₀) ∧
        ∀ T > t₀, IntervalIntegrable g volume t₀ T ∧
          ∀ t ∈ Icc t₀ T, x t = x t₀ + ∫ s in t₀..t, (A (x s) + g s)) := by rfl

/-- Characterization of `ODE.IsLinearCaratheodorySolFrom`. -/
@[simp, grind =]
theorem isLinearCaratheodorySolFrom_iff {A : E →L[ℝ] E} {g : ℝ → E} {t₀ : ℝ} {x : ℝ → E} :
    IsLinearCaratheodorySolFrom A g t₀ x ↔
      ContinuousOn x (Ici t₀) ∧
        ∀ T > t₀, IntervalIntegrable g volume t₀ T ∧
          ∀ t ∈ Icc t₀ T, x t = x t₀ + ∫ s in t₀..t, (A (x s) + g s) := by rfl

section Accessors

variable {A : E →L[ℝ] E} {g g₁ g₂ : ℝ → E} {t₀ : ℝ} {x y : ℝ → E}

/-- Continuity of a Carathéodory linear solution on `[t₀, ∞)`. -/
theorem IsLinearCaratheodorySolFrom.continuousOn (hx : IsLinearCaratheodorySolFrom A g t₀ x) :
    ContinuousOn x (Ici t₀) := hx.1

/-- Interval integrability of the forcing `g` on `[t₀, T]` for any `T ≥ t₀`. -/
theorem IsLinearCaratheodorySolFrom.intervalIntegrable (hx : IsLinearCaratheodorySolFrom A g t₀ x)
    {T : ℝ} (hT : t₀ ≤ T) : IntervalIntegrable g volume t₀ T := by
  rcases hT.eq_or_lt with rfl | hlt
  · exact IntervalIntegrable.refl
  · exact (hx.2 T hlt).1

/-- Interval integrability of the right-hand side `s ↦ A (x s) + g s` on `[t₀, T]` for `T ≥ t₀`. -/
theorem IsLinearCaratheodorySolFrom.intervalIntegrable_rhs
    (hx : IsLinearCaratheodorySolFrom A g t₀ x) {T : ℝ} (hT : t₀ ≤ T) :
    IntervalIntegrable (fun s ↦ A (x s) + g s) volume t₀ T :=
  ((A.continuous.comp_continuousOn
    (hx.continuousOn.mono Icc_subset_Ici_self)).intervalIntegrable_of_Icc hT).add
    (hx.intervalIntegrable hT)

/-- Pointwise integral identity `x t = x t₀ + ∫ s in t₀..t, (A (x s) + g s)` for every `t ≥ t₀`. -/
theorem IsLinearCaratheodorySolFrom.eq_add_intervalIntegral
    (hx : IsLinearCaratheodorySolFrom A g t₀ x) {t : ℝ} (ht : t₀ ≤ t) :
    x t = x t₀ + ∫ s in t₀..t, (A (x s) + g s) := by
  rcases ht.eq_or_lt with rfl | hlt
  · simp
  · exact (hx.2 t hlt).2 t ⟨hlt.le, le_rfl⟩

/-- Shifting the basepoint of a Carathéodory linear solution forward from `t₀` to any `t₁ ≥ t₀`. -/
theorem IsLinearCaratheodorySolFrom.shift (hx : IsLinearCaratheodorySolFrom A g t₀ x)
    {t₁ : ℝ} (ht₁ : t₀ ≤ t₁) : IsLinearCaratheodorySolFrom A g t₁ x := by
  refine ⟨hx.continuousOn.mono (Ici_subset_Ici.mpr ht₁), fun T hT ↦ ?_⟩
  have ht₀T : t₀ < T := ht₁.trans_lt hT
  have hgT : IntervalIntegrable g volume t₀ T := (hx.2 T ht₀T).1
  refine ⟨hgT.mono_set (uIcc_subset_uIcc (mem_uIcc_of_le ht₁ hT.le) right_mem_uIcc),
    fun t ht ↦ ?_⟩
  have h1 : x t₁ = x t₀ + ∫ s in t₀..t₁, (A (x s) + g s) := hx.eq_add_intervalIntegral ht₁
  have h2 : x t = x t₀ + ∫ s in t₀..t, (A (x s) + g s) :=
    hx.eq_add_intervalIntegral (ht₁.trans ht.1)
  have h_rhs : IntervalIntegrable (fun s ↦ A (x s) + g s) volume t₀ t :=
    hx.intervalIntegrable_rhs (ht₁.trans ht.1)
  have hsplit : (∫ s in t₀..t₁, (A (x s) + g s)) + (∫ s in t₁..t, (A (x s) + g s)) =
      ∫ s in t₀..t, (A (x s) + g s) :=
    intervalIntegral.integral_add_adjacent_intervals
      (h_rhs.mono_set (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le ht₁ ht.1)))
      (h_rhs.mono_set (uIcc_subset_uIcc (mem_uIcc_of_le ht₁ ht.1) right_mem_uIcc))
  rw [h2, h1, ← hsplit, add_assoc]

/-- Every Carathéodory linear solution is absolutely continuous on every compact subinterval
`[a, b] ⊆ [t₀, ∞)` in the sense of `ODE.IsAbsolutelyContinuousOn`. -/
theorem IsLinearCaratheodorySolFrom.isAbsolutelyContinuousOn
    (hx : IsLinearCaratheodorySolFrom A g t₀ x) {a b : ℝ} (ha : t₀ ≤ a) (hab : a ≤ b) :
    IsAbsolutelyContinuousOn x a b := by
  have hxa : IsLinearCaratheodorySolFrom A g a x := hx.shift ha
  exact ⟨fun s ↦ A (x s) + g s, hxa.intervalIntegrable_rhs hab,
    fun t ht ↦ hxa.eq_add_intervalIntegral ht.1⟩

/-- The zero curve is a Carathéodory solution of the homogeneous equation `x' = A x`
on `[t₀, ∞)`. -/
theorem isLinearCaratheodorySolFrom_zero (A : E →L[ℝ] E) (t₀ : ℝ) :
    IsLinearCaratheodorySolFrom A 0 t₀ 0 := by
  refine ⟨continuousOn_const, fun T _ ↦ ⟨intervalIntegrable_const, fun t _ ↦ ?_⟩⟩
  simp

/-- Sum of two Carathéodory solutions with the same operator `A` and basepoint `t₀`. -/
theorem IsLinearCaratheodorySolFrom.add (hx : IsLinearCaratheodorySolFrom A g₁ t₀ x)
    (hy : IsLinearCaratheodorySolFrom A g₂ t₀ y) :
    IsLinearCaratheodorySolFrom A (g₁ + g₂) t₀ (x + y) := by
  refine ⟨hx.continuousOn.add hy.continuousOn, fun T hT ↦
    ⟨(hx.intervalIntegrable hT.le).add (hy.intervalIntegrable hT.le), fun t ht ↦ ?_⟩⟩
  have h1 := hx.eq_add_intervalIntegral ht.1
  have h2 := hy.eq_add_intervalIntegral ht.1
  have hint := intervalIntegral.integral_add (hx.intervalIntegrable_rhs ht.1)
    (hy.intervalIntegrable_rhs ht.1)
  have hfun : (fun s ↦ A ((x + y) s) + (g₁ + g₂) s) =
      fun s ↦ (A (x s) + g₁ s) + (A (y s) + g₂ s) := by
    ext s; simp only [Pi.add_apply, map_add]; abel
  rw [Pi.add_apply, Pi.add_apply, hfun, hint, h1, h2]; abel

/-- Negation of a Carathéodory linear solution. -/
theorem IsLinearCaratheodorySolFrom.neg (hx : IsLinearCaratheodorySolFrom A g t₀ x) :
    IsLinearCaratheodorySolFrom A (-g) t₀ (-x) := by
  refine ⟨hx.continuousOn.neg, fun T hT ↦ ⟨(hx.intervalIntegrable hT.le).neg, fun t ht ↦ ?_⟩⟩
  have hfun : (fun s ↦ A ((-x) s) + (-g) s) = fun s ↦ -(A (x s) + g s) := by
    ext s; simp only [Pi.neg_apply, map_neg]; abel
  rw [Pi.neg_apply, Pi.neg_apply, hfun, intervalIntegral.integral_neg,
    hx.eq_add_intervalIntegral ht.1]
  abel

/-- Difference of two Carathéodory solutions with the same operator `A` and basepoint `t₀`. -/
theorem IsLinearCaratheodorySolFrom.sub (hx : IsLinearCaratheodorySolFrom A g₁ t₀ x)
    (hy : IsLinearCaratheodorySolFrom A g₂ t₀ y) :
    IsLinearCaratheodorySolFrom A (g₁ - g₂) t₀ (x - y) := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg

/-- Scalar multiple of a Carathéodory linear solution. -/
theorem IsLinearCaratheodorySolFrom.smul (c : ℝ) (hx : IsLinearCaratheodorySolFrom A g t₀ x) :
    IsLinearCaratheodorySolFrom A (c • g) t₀ (c • x) := by
  refine ⟨hx.continuousOn.const_smul c, fun T hT ↦
    ⟨(hx.intervalIntegrable hT.le).smul c, fun t ht ↦ ?_⟩⟩
  have hfun : (fun s ↦ A ((c • x) s) + (c • g) s) = fun s ↦ c • (A (x s) + g s) := by
    ext s; simp only [Pi.smul_apply, map_smul, smul_add]
  rw [Pi.smul_apply, Pi.smul_apply, hfun, intervalIntegral.integral_smul,
    hx.eq_add_intervalIntegral ht.1, smul_add]

/-- A curve that is differentiable at every `t ≥ t₀` with `x'(t) = A (x t) + g t` and locally
integrable forcing `g` is a Carathéodory solution on `[t₀, ∞)`. -/
theorem IsLinearCaratheodorySolFrom.of_hasDerivAt [CompleteSpace E]
    (hx : ∀ t ≥ t₀, HasDerivAt x (A (x t) + g t) t)
    (hg : ∀ T > t₀, IntervalIntegrable g volume t₀ T) :
    IsLinearCaratheodorySolFrom A g t₀ x := by
  have hcont : ContinuousOn x (Ici t₀) := fun t ht ↦ (hx t ht).continuousAt.continuousWithinAt
  refine ⟨hcont, fun T hT ↦ ⟨hg T hT, fun t ht ↦ ?_⟩⟩
  have hAx_int : IntervalIntegrable (fun s ↦ A (x s)) volume t₀ t :=
    (A.continuous.comp_continuousOn (hcont.mono Icc_subset_Ici_self)).intervalIntegrable_of_Icc ht.1
  have hg_int : IntervalIntegrable g volume t₀ t :=
    (hg T hT).mono_set (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le ht.1 ht.2))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs ↦ hx s (Icc_subset_Ici_self (uIcc_of_le ht.1 ▸ hs))) (hAx_int.add hg_int)
  rw [hftc, add_sub_cancel]

/-- Every classical global linear ODE solution `ODE.IsLinearSol A g x` with locally integrable
forcing `g` is a Carathéodory solution from any basepoint `t₀`. -/
theorem IsLinearCaratheodorySolFrom.of_isLinearSol [CompleteSpace E] (hx : IsLinearSol A g x)
    (t₀ : ℝ) (hg : ∀ T > t₀, IntervalIntegrable g volume t₀ T) :
    IsLinearCaratheodorySolFrom A g t₀ x :=
  IsLinearCaratheodorySolFrom.of_hasDerivAt (fun t _ ↦ isLinearSol_iff.mp hx t) hg

/-- On a Banach space, every Carathéodory linear solution satisfies `HasDerivAt x (A (x t) + g t) t`
for Lebesgue-almost every `t ∈ [t₀, ∞)`. -/
theorem IsLinearCaratheodorySolFrom.ae_hasDerivAt [CompleteSpace E]
    (hx : IsLinearCaratheodorySolFrom A g t₀ x) :
    ∀ᵐ t ∂volume.restrict (Ici t₀), HasDerivAt x (A (x t) + g t) t := by
  have hunion : Ici t₀ = ⋃ n : ℕ, Icc t₀ (t₀ + (n : ℝ) + 1) := by
    ext t; simp only [mem_Ici, mem_iUnion, mem_Icc]
    refine ⟨fun ht ↦ ?_, fun ⟨_, h, _⟩ ↦ h⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (t - t₀)
    exact ⟨n, ht, by linarith⟩
  rw [hunion, ae_restrict_iUnion_iff]
  intro n
  have hle : t₀ ≤ t₀ + (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hint : IntegrableOn (fun s ↦ A (x s) + g s) (Icc t₀ (t₀ + (n : ℝ) + 1)) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hle).mp (hx.intervalIntegrable_rhs hle)
  exact ((absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral hle hint).mpr
    fun t ht ↦ hx.eq_add_intervalIntegral ht.1).2

end Accessors

end LinearCaratheodory

/-! ### 2. Carathéodory Variation-of-Constants Formula -/

section VariationOfConstants

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private lemma integrableOn_exp_neg_smul_apply (A : E →L[ℝ] E) {g : ℝ → E} {a b : ℝ}
    (hg : IntegrableOn g (Icc a b)) :
    IntegrableOn (fun s ↦ exp ((-s) • A) (g s)) (Icc a b) := by
  have hF_cont : Continuous (fun s : ℝ ↦ exp ((-s) • A)) :=
    (differentiable_exp_smul_const ℝ A).continuous.comp continuous_neg
  have hmeas : AEStronglyMeasurable (fun s ↦ exp ((-s) • A) (g s)) (volume.restrict (Icc a b)) :=
    isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      (hF_cont.aestronglyMeasurable.prodMk hg.aestronglyMeasurable)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hF_cont.continuousOn
  refine (hg.norm.const_mul (max C 0)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  calc ‖exp ((-s) • A) (g s)‖
    _ ≤ ‖exp ((-s) • A)‖ * ‖g s‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ max C 0 * ‖g s‖ :=
        mul_le_mul_of_nonneg_right ((hC s hs).trans (le_max_left C 0)) (norm_nonneg _)

/-- **Carathéodory variation-of-constants formula.**
Every Carathéodory solution `x` of `x' = A x + g` on `[t₀, ∞)` in a Banach space satisfies
`x t = exp ((t - t₀) • A) (x t₀) + ∫ s in t₀..t, exp ((t - s) • A) (g s)` for all `t ≥ t₀`. -/
theorem IsLinearCaratheodorySolFrom.eq_variationOfConstants {A : E →L[ℝ] E} {g x : ℝ → E}
    {t₀ t : ℝ} (hx : IsLinearCaratheodorySolFrom A g t₀ x) (ht : t₀ ≤ t) :
    x t = exp ((t - t₀) • A) (x t₀) + ∫ s in t₀..t, exp ((t - s) • A) (g s) := by
  have hrhs_int : IntegrableOn (fun s ↦ A (x s) + g s) (Icc t₀ t) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mp (hx.intervalIntegrable_rhs ht)
  have hg_int : IntegrableOn g (Icc t₀ t) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mp (hx.intervalIntegrable ht)
  have hx_ac_deriv :=
    (absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral ht hrhs_int).mpr
      fun s hs ↦ hx.eq_add_intervalIntegral hs.1
  let φ : ℝ × E → E := fun p ↦ exp ((-p.1) • A) p.2
  have hφ_cd : ContDiff ℝ 1 φ :=
    ((NormedSpace.contDiff_exp (𝕂 := ℝ)).comp
      (contDiff_fst.neg.smul contDiff_const)).clm_apply contDiff_snd
  have hz_ac : AbsolutelyContinuousOnInterval (fun s ↦ exp ((-s) • A) (x s)) t₀ t :=
    ((LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval).prodMk
      hx_ac_deriv.1).comp_of_contDiffAt (φ := φ) fun _ _ ↦ hφ_cd.contDiffAt
  have hz_deriv : ∀ᵐ s ∂volume.restrict (Icc t₀ t),
      HasDerivAt (fun r ↦ exp ((-r) • A) (x r)) (exp ((-s) • A) (g s)) s := by
    filter_upwards [hx_ac_deriv.2] with s hxs
    have hexp_d : HasDerivAt (fun r : ℝ ↦ exp ((-r) • A)) (-(exp ((-s) • A) * A)) s := by
      simpa only [Function.comp_def, neg_one_smul] using
        (hasDerivAt_exp_smul_const A (-s)).scomp s (hasDerivAt_neg s)
    refine (hexp_d.clm_apply hxs).congr_deriv ?_
    simp only [neg_apply, mul_apply_eq_comp, map_add]
    abel
  have hh_int : IntegrableOn (fun s ↦ exp ((-s) • A) (g s)) (Icc t₀ t) :=
    integrableOn_exp_neg_smul_apply A hg_int
  have hz_eq :=
    ((absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral ht hh_int).mp
      ⟨hz_ac, hz_deriv⟩) t ⟨ht, le_rfl⟩
  have happly := congrArg (fun v : E ↦ exp (t • A) v) hz_eq
  have hlhs : exp (t • A) (exp ((-t) • A) (x t)) = x t := by
    rw [← ContinuousLinearMap.exp_add_smul_apply, add_neg_cancel, zero_smul, exp_zero]
    rfl
  rw [hlhs, map_add, ← ContinuousLinearMap.exp_add_smul_apply, ← sub_eq_add_neg,
    ← (exp (t • A)).intervalIntegral_comp_comm
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr hh_int)] at happly
  simpa only [← ContinuousLinearMap.exp_add_smul_apply, ← sub_eq_add_neg] using happly

end VariationOfConstants

/-! ### 3. Input-to-State Stability (ISS) and Converging-Input Converging-State (CICS) -/

section ISSAndCICS

private lemma integral_exp_decay_le {K α M t₀ t : ℝ} (hK : 0 ≤ K) (hα : 0 < α) (hM : 0 ≤ M) :
    (∫ s in t₀..t, K * Real.exp (-α * (t - s)) * M) ≤ (K / α) * M := by
  let F : ℝ → ℝ := fun s ↦ (K / α) * Real.exp (-α * (t - s)) * M
  have hF_deriv : ∀ s ∈ uIcc t₀ t, HasDerivAt F (K * Real.exp (-α * (t - s)) * M) s := by
    intro s _
    have hlin : HasDerivAt (fun r : ℝ ↦ -α * (t - r)) α s := by
      simpa using ((hasDerivAt_const s t).sub (hasDerivAt_id s)).const_mul (-α)
    refine ((hlin.exp.const_mul (K / α)).mul_const M).congr_deriv ?_
    field_simp [hα.ne']
  have hcont : Continuous (fun s : ℝ ↦ K * Real.exp (-α * (t - s)) * M) :=
    (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id)))).mul
      continuous_const
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv (hcont.intervalIntegrable t₀ t)]
  dsimp only [F]
  rw [sub_self, mul_zero, Real.exp_zero, mul_one]
  have hpos : 0 ≤ (K / α) * Real.exp (-α * (t - t₀)) * M := by positivity
  linarith

/-- **Banach-space exponential Input-to-State Stability (ISS) bound.**
If `‖exp (r • A)‖ ≤ K * exp (-α * r)` for all `r ≥ 0` with `0 ≤ K` and `0 < α`, then any
Carathéodory solution `x` of `x' = A x + g` on `[t₀, ∞)` with `‖g s‖ ≤ M` a.e. on `[t₀, t]`
satisfies `‖x t‖ ≤ K * exp (-α * (t - t₀)) * ‖x t₀‖ + (K / α) * M`. -/
theorem norm_le_iss_of_exp_decay {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {A : E →L[ℝ] E} {x g : ℝ → E} {t₀ t K α M : ℝ}
    (hK : 0 ≤ K) (hα : 0 < α)
    (hdecay : ∀ r : ℝ, 0 ≤ r → ‖exp (r • A)‖ ≤ K * Real.exp (-α * r))
    (hx : IsLinearCaratheodorySolFrom A g t₀ x) (ht : t₀ ≤ t) (hM : 0 ≤ M)
    (hgM : ∀ᵐ s ∂volume.restrict (Icc t₀ t), ‖g s‖ ≤ M) :
    ‖x t‖ ≤ K * Real.exp (-α * (t - t₀)) * ‖x t₀‖ + (K / α) * M := by
  rw [hx.eq_variationOfConstants ht]
  have h1 : ‖exp ((t - t₀) • A) (x t₀)‖ ≤ K * Real.exp (-α * (t - t₀)) * ‖x t₀‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hdecay (t - t₀) (sub_nonneg.mpr ht)) (norm_nonneg _))
  have hpt : ∀ᵐ s, s ∈ Ioc t₀ t →
      ‖exp ((t - s) • A) (g s)‖ ≤ K * Real.exp (-α * (t - s)) * M := by
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hgM] with s hgs hs
    calc ‖exp ((t - s) • A) (g s)‖
      _ ≤ ‖exp ((t - s) • A)‖ * ‖g s‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ K * Real.exp (-α * (t - s)) * M :=
          mul_le_mul (hdecay (t - s) (sub_nonneg.mpr hs.2))
            (hgs ⟨hs.1.le, hs.2⟩) (norm_nonneg _) (by positivity)
  have hdom_int : IntervalIntegrable (fun s ↦ K * Real.exp (-α * (t - s)) * M) volume t₀ t :=
    ((continuous_const.mul
      (Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub continuous_id)))).mul
      continuous_const).intervalIntegrable t₀ t
  have h2 : ‖∫ s in t₀..t, exp ((t - s) • A) (g s)‖ ≤ (K / α) * M :=
    (intervalIntegral.norm_integral_le_of_norm_le ht hpt hdom_int).trans
      (integral_exp_decay_le hK hα hM)
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

section HurwitzISS

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Exponential Input-to-State Stability (ISS) for Hurwitz-stable operators.**
For any Hurwitz-stable operator `A` on a finite-dimensional real normed space `E`, there exist
`K > 0` and `α > 0` such that every Carathéodory solution `x` of `x' = A x + g` from `t₀` with
`‖g‖ ≤ M` a.e. on `[t₀, t]` satisfies
`‖x t‖ ≤ K * exp (-α * (t - t₀)) * ‖x t₀‖ + (K / α) * M`. -/
theorem exists_iss_bound_of_isHurwitzStable {A : E →L[ℝ] E} (hA : A.IsHurwitzStable) :
    ∃ K α : ℝ, 0 < K ∧ 0 < α ∧
      ∀ (x g : ℝ → E) (t₀ t M : ℝ),
        IsLinearCaratheodorySolFrom A g t₀ x → t₀ ≤ t → 0 ≤ M →
        (∀ᵐ s ∂volume.restrict (Icc t₀ t), ‖g s‖ ≤ M) →
        ‖x t‖ ≤ K * Real.exp (-α * (t - t₀)) * ‖x t₀‖ + (K / α) * M := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨K, α, hK, hα, hdecay⟩ := hA.exists_exp_decay
  exact ⟨K, α, hK, hα, fun x g t₀ t M hx ht hM hgM ↦
    norm_le_iss_of_exp_decay hK.le hα hdecay hx ht hM hgM⟩

/-- **Global-ray ISS corollary for Hurwitz-stable operators.**
Under `A.IsHurwitzStable`, if `‖g s‖ ≤ M` for a.e. `s ≥ t₀`, then the exponential ISS estimate
holds uniformly for every `t ≥ t₀`. -/
theorem exists_iss_bound_Ici_of_isHurwitzStable {A : E →L[ℝ] E} (hA : A.IsHurwitzStable) :
    ∃ K α : ℝ, 0 < K ∧ 0 < α ∧
      ∀ (x g : ℝ → E) (t₀ M : ℝ),
        IsLinearCaratheodorySolFrom A g t₀ x → 0 ≤ M →
        (∀ᵐ s ∂volume.restrict (Ici t₀), ‖g s‖ ≤ M) →
        ∀ t ≥ t₀, ‖x t‖ ≤ K * Real.exp (-α * (t - t₀)) * ‖x t₀‖ + (K / α) * M := by
  obtain ⟨K, α, hK, hα, hiss⟩ := exists_iss_bound_of_isHurwitzStable hA
  exact ⟨K, α, hK, hα, fun x g t₀ M hx hM hgM t ht ↦
    hiss x g t₀ t M hx ht hM (ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self hgM)⟩

/-- **Converging-Input Converging-State (CICS) theorem (a.e.-vanishing input).**
If `A` is Hurwitz stable, `x` is a Carathéodory solution of `x' = A x + g` on `[t₀, ∞)`, and the
essential supremum of `‖g‖` on `[T, ∞)` tends to `0` as `T → ∞`, then `x(t) → 0` as `t → ∞`. -/
theorem tendsto_zero_of_isLinearCaratheodorySolFrom_of_ae_vanishing {A : E →L[ℝ] E}
    {g x : ℝ → E} {t₀ : ℝ} (hA : A.IsHurwitzStable) (hx : IsLinearCaratheodorySolFrom A g t₀ x)
    (hg : ∀ ε > 0, ∃ T ≥ t₀, ∀ᵐ s ∂volume.restrict (Ici T), ‖g s‖ ≤ ε) :
    Tendsto x atTop (𝓝 0) := by
  obtain ⟨K, α, hK, hα, hiss⟩ := exists_iss_bound_Ici_of_isHurwitzStable hA
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ : ℝ := ε * α / (2 * K)
  have hδ : 0 < δ := by positivity
  obtain ⟨T, hT, hgT⟩ := hg δ hδ
  have hbound : ∀ t ≥ T, ‖x t‖ ≤ K * Real.exp (-α * (t - T)) * ‖x T‖ + ε / 2 := by
    intro t ht
    have hcalc : (K / α) * δ = ε / 2 := by dsimp only [δ]; field_simp [hK.ne', hα.ne']
    simpa only [hcalc] using hiss x g T δ (hx.shift hT) hδ.le hgT t ht
  have htend_exp : Tendsto (fun t : ℝ ↦ K * Real.exp (-α * (t - T)) * ‖x T‖) atTop (𝓝 0) := by
    have harg : Tendsto (fun t : ℝ ↦ -(α * (t - T))) atTop atBot :=
      tendsto_neg_atTop_atBot.comp
        ((tendsto_atTop_add_const_right atTop (-T) tendsto_id).const_mul_atTop hα)
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-α * (t - T))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, neg_mul] using Real.tendsto_exp_atBot.comp harg
    simpa only [mul_zero, zero_mul] using (hexp.const_mul K).mul_const ‖x T‖
  obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp htend_exp (ε / 2) (half_pos hε)
  refine ⟨max T T₁, fun t ht ↦ ?_⟩
  have hsmall : K * Real.exp (-α * (t - T)) * ‖x T‖ < ε / 2 := by
    have hnn : 0 ≤ K * Real.exp (-α * (t - T)) * ‖x T‖ := by positivity
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hnn] using
      hT₁ t ((le_max_right T T₁).trans ht)
  rw [dist_zero_right]
  linarith [hbound t ((le_max_left T T₁).trans ht)]

/-- **Converging-Input Converging-State (CICS) theorem (pointwise-vanishing input).**
If `A` is Hurwitz stable, `x` is a Carathéodory solution of `x' = A x + g` on `[t₀, ∞)`, and
`g(t) → 0` as `t → ∞`, then `x(t) → 0` as `t → ∞`. -/
theorem tendsto_zero_of_isLinearCaratheodorySolFrom_of_tendsto_zero {A : E →L[ℝ] E}
    {g x : ℝ → E} {t₀ : ℝ} (hA : A.IsHurwitzStable) (hx : IsLinearCaratheodorySolFrom A g t₀ x)
    (hg : Tendsto g atTop (𝓝 0)) :
    Tendsto x atTop (𝓝 0) := by
  refine tendsto_zero_of_isLinearCaratheodorySolFrom_of_ae_vanishing hA hx fun ε hε ↦ ?_
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hg ε hε
  refine ⟨max t₀ T₀, le_max_left _ _, ae_restrict_of_forall_mem measurableSet_Ici fun s hs ↦ ?_⟩
  simpa only [dist_zero_right] using (hT₀ s ((le_max_right t₀ T₀).trans hs)).le

end HurwitzISS

end ISSAndCICS

end ODE

/-! ### 4. `2 × 2` Block Damped-Oscillator Hurwitz Criterion -/

namespace Matrix

section DampedOscillator

/-- The `2 × 2` block **damped-oscillator matrix**
`[[0, I], [-a I, -b I]]` on `ι ⊕ ι`, representing the first-order system equivalent to
`q'' + b q' + a q = 0`. -/
def dampedOscillatorMatrix (ι : Type*) [DecidableEq ι] (a b : ℝ) :
    Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  Matrix.fromBlocks 0 1 (-a • 1) (-b • 1)

/-- Definitional unfolding of `Matrix.dampedOscillatorMatrix`. -/
theorem dampedOscillatorMatrix_def (ι : Type*) [DecidableEq ι] (a b : ℝ) :
    dampedOscillatorMatrix ι a b = Matrix.fromBlocks 0 1 (-a • 1) (-b • 1) := by rfl

@[simp, grind =]
theorem dampedOscillatorMatrix_toBlocks₁₁ (ι : Type*) [DecidableEq ι] (a b : ℝ) :
    (dampedOscillatorMatrix ι a b).toBlocks₁₁ = 0 :=
  Matrix.toBlocks_fromBlocks₁₁ 0 1 (-a • 1) (-b • 1)

@[simp, grind =]
theorem dampedOscillatorMatrix_toBlocks₁₂ (ι : Type*) [DecidableEq ι] (a b : ℝ) :
    (dampedOscillatorMatrix ι a b).toBlocks₁₂ = 1 :=
  Matrix.toBlocks_fromBlocks₁₂ 0 1 (-a • 1) (-b • 1)

@[simp, grind =]
theorem dampedOscillatorMatrix_toBlocks₂₁ (ι : Type*) [DecidableEq ι] (a b : ℝ) :
    (dampedOscillatorMatrix ι a b).toBlocks₂₁ = -a • 1 :=
  Matrix.toBlocks_fromBlocks₂₁ 0 1 (-a • 1) (-b • 1)

@[simp, grind =]
theorem dampedOscillatorMatrix_toBlocks₂₂ (ι : Type*) [DecidableEq ι] (a b : ℝ) :
    (dampedOscillatorMatrix ι a b).toBlocks₂₂ = -b • 1 :=
  Matrix.toBlocks_fromBlocks₂₂ 0 1 (-a • 1) (-b • 1)

@[simp]
theorem dampedOscillatorMatrix_apply_inl_inl {ι : Type*} [DecidableEq ι] (a b : ℝ) (i j : ι) :
    dampedOscillatorMatrix ι a b (Sum.inl i) (Sum.inl j) = 0 := by rfl

@[simp]
theorem dampedOscillatorMatrix_apply_inl_inr {ι : Type*} [DecidableEq ι] (a b : ℝ) (i j : ι) :
    dampedOscillatorMatrix ι a b (Sum.inl i) (Sum.inr j) = if i = j then 1 else 0 := by
  simp [dampedOscillatorMatrix_def, Matrix.one_apply]

@[simp]
theorem dampedOscillatorMatrix_apply_inr_inl {ι : Type*} [DecidableEq ι] (a b : ℝ) (i j : ι) :
    dampedOscillatorMatrix ι a b (Sum.inr i) (Sum.inl j) = if i = j then -a else 0 := by
  by_cases h : i = j <;> simp [dampedOscillatorMatrix_def, h]

@[simp]
theorem dampedOscillatorMatrix_apply_inr_inr {ι : Type*} [DecidableEq ι] (a b : ℝ) (i j : ι) :
    dampedOscillatorMatrix ι a b (Sum.inr i) (Sum.inr j) = if i = j then -b else 0 := by
  by_cases h : i = j <;> simp [dampedOscillatorMatrix_def, h]

/-- **Exact characteristic polynomial of the `2 × 2` block damped-oscillator matrix.**
For every finite index type `ι`,
`(dampedOscillatorMatrix ι a b).charpoly = (X ^ 2 + C b * X + C a) ^ Fintype.card ι`. -/
theorem charpoly_dampedOscillatorMatrix (ι : Type*) [Fintype ι] [DecidableEq ι] (a b : ℝ) :
    (dampedOscillatorMatrix ι a b).charpoly =
      (Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C a) ^ Fintype.card ι := by
  let Xₚ : ℝ[X] := Polynomial.X
  let P : ℝ[X] := Xₚ ^ 2 + Polynomial.C b * Xₚ + Polynomial.C a
  let I : Matrix ι ι ℝ[X] := 1
  let N : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ[X] :=
    Matrix.fromBlocks (Xₚ • I) (-I) (Polynomial.C a • I) ((Xₚ + Polynomial.C b) • I)
  have hchar : (dampedOscillatorMatrix ι a b).charmatrix = N := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        by_cases h : i = j <;>
          simp [Matrix.charmatrix, Matrix.scalar_apply, dampedOscillatorMatrix_def, N, I, Xₚ, h]
      | inr j =>
        by_cases h : i = j <;>
          simp [Matrix.charmatrix, Matrix.scalar_apply, dampedOscillatorMatrix_def, N, I, Xₚ, h]
    | inr i =>
      cases j with
      | inl j =>
        by_cases h : i = j <;>
          simp [Matrix.charmatrix, Matrix.scalar_apply, dampedOscillatorMatrix_def, N, I, Xₚ, h]
      | inr j =>
        by_cases h : i = j <;>
          simp [Matrix.charmatrix, Matrix.scalar_apply, dampedOscillatorMatrix_def, N, I, Xₚ, h]
  let U : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ[X] :=
    Matrix.fromBlocks I 0 ((Xₚ + Polynomial.C b) • I) I
  let W : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ[X] := Matrix.fromBlocks 0 I (-I) 0
  have hU_det : U.det = 1 := by
    simp [U, I]
  have hW_fac : W =
      Matrix.fromBlocks I I 0 I *
        Matrix.fromBlocks I 0 (-I) I *
        Matrix.fromBlocks I I 0 I := by
    simp [W, I, Matrix.fromBlocks_multiply]
  have hW_det : W.det = 1 := by
    rw [hW_fac, Matrix.det_mul, Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁,
      Matrix.det_fromBlocks_zero₁₂]
    simp [I]
  have hUN : U * N = Matrix.fromBlocks (Xₚ • I) (-I) (P • I) 0 := by
    rw [Matrix.fromBlocks_multiply]
    congr 1
    · simp [I]
    · simp [I]
    · rw [Matrix.smul_mul, Matrix.mul_smul, show I * I = I from Matrix.one_mul I,
        smul_smul, show I * (Polynomial.C a • I) = Polynomial.C a • I by simp [I], ← add_smul]
      congr 1
      dsimp only [P]
      ring
    · simp [I]
  have hUNW : U * N * W = Matrix.fromBlocks I (Xₚ • I) 0 (P • I) := by
    rw [hUN, Matrix.fromBlocks_multiply]
    simp [I]
  rw [Matrix.charpoly, hchar]
  have hdet := congrArg Matrix.det hUNW
  rw [Matrix.det_mul, Matrix.det_mul, hU_det, hW_det, one_mul, mul_one,
    Matrix.det_fromBlocks_zero₂₁] at hdet
  simpa [I, Matrix.det_smul] using hdet

/-- If `0 < a` and `0 < b`, then `dampedOscillatorMatrix ι a b` is Hurwitz stable (for any finite
index type `ι`, including empty `ι`). -/
theorem isHurwitzStable_dampedOscillatorMatrix_of_pos (ι : Type*) [Fintype ι] [DecidableEq ι]
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (dampedOscillatorMatrix ι a b).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff]
  intro z hz
  rw [charpoly_dampedOscillatorMatrix, map_pow] at hz
  have hquad : z ^ 2 + (b : ℂ) * z + (a : ℂ) = 0 := by
    simpa only [map_add, map_pow, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one, Complex.real_smul, mul_one] using eq_zero_of_pow_eq_zero hz
  exact (ODE.forall_re_neg_of_quadratic_iff b a).mpr ⟨hb, ha⟩ z hquad

/-- **Exact Hurwitz stability criterion for `2 × 2` block damped-oscillator matrices.**
For any nonempty finite index type `ι`, `dampedOscillatorMatrix ι a b` is Hurwitz stable if and
only if both stiffness `a` and damping `b` are strictly positive. -/
theorem isHurwitzStable_dampedOscillatorMatrix_iff (ι : Type*) [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {a b : ℝ} :
    (dampedOscillatorMatrix ι a b).IsHurwitzStable ↔ 0 < a ∧ 0 < b := by
  rw [Matrix.isHurwitzStable_iff]
  have hroot : ∀ z : ℂ, aeval z (dampedOscillatorMatrix ι a b).charpoly = 0 ↔
      z ^ 2 + (b : ℂ) * z + (a : ℂ) = 0 := fun z ↦ by
    rw [charpoly_dampedOscillatorMatrix, map_pow, pow_eq_zero_iff Fintype.card_ne_zero]
    simp only [map_add, map_pow, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one, Complex.real_smul, mul_one]
  simp_rw [hroot]
  rw [ODE.forall_re_neg_of_quadratic_iff b a, and_comm]

/-- The Euclidean operator of `dampedOscillatorMatrix ι a b` is Hurwitz stable if and only if
`0 < a ∧ 0 < b`. -/
theorem isHurwitzStable_toEuclideanCLM_dampedOscillatorMatrix_iff (ι : Type*) [Fintype ι]
    [DecidableEq ι] [Nonempty ι] {a b : ℝ} :
    (toEuclideanCLM (𝕜 := ℝ) (dampedOscillatorMatrix ι a b)).IsHurwitzStable ↔
      0 < a ∧ 0 < b := by
  rw [isHurwitzStable_toEuclideanCLM_iff, isHurwitzStable_dampedOscillatorMatrix_iff]

end DampedOscillator

/-! ### 5. `[Nontrivial]` Positive and Negative Witnesses -/

section MatrixWitnesses

/-- Positive `[Nontrivial]` witness: `dampedOscillatorMatrix (Fin 2) 2 2` is Hurwitz stable. -/
theorem isHurwitzStable_dampedOscillatorMatrix_fin_two :
    (dampedOscillatorMatrix (Fin 2) 2 2).IsHurwitzStable :=
  isHurwitzStable_dampedOscillatorMatrix_of_pos (Fin 2) (by norm_num) (by norm_num)

/-- Negative `[Nontrivial]` witness (undamped `b = 0`): `dampedOscillatorMatrix (Fin 2) 1 0` is
not Hurwitz stable. -/
theorem not_isHurwitzStable_dampedOscillatorMatrix_fin_two_undamped :
    ¬ (dampedOscillatorMatrix (Fin 2) 1 0).IsHurwitzStable := by
  rw [isHurwitzStable_dampedOscillatorMatrix_iff]
  norm_num

/-- Negative `[Nontrivial]` witness (zero stiffness `a = 0`): `dampedOscillatorMatrix (Fin 2) 0 1`
is not Hurwitz stable. -/
theorem not_isHurwitzStable_dampedOscillatorMatrix_fin_two_zero_stiffness :
    ¬ (dampedOscillatorMatrix (Fin 2) 0 1).IsHurwitzStable := by
  rw [isHurwitzStable_dampedOscillatorMatrix_iff]
  norm_num

end MatrixWitnesses

end Matrix

namespace ODE

section CICSWitnesses

/-- `[Nontrivial]` active CICS witnesses and sharpness counterexamples on
`EuclideanSpace ℝ (Fin 2)`:
1. Smooth active CICS trajectory with Hurwitz-stable `A = -id`, nonzero vanishing forcing `g`,
   `IsLinearCaratheodorySolFrom A g 0 x`, and `Tendsto x atTop (𝓝 0)`.
2. Genuinely discontinuous Carathéodory forcing `g₂` (jump at `t = 1`) with
   `IsLinearCaratheodorySolFrom (-id) g₂ 0 x₂` and `Tendsto x₂ atTop (𝓝 0)`.
3. Non-solution witness showing `IsLinearCaratheodorySolFrom` is non-tautological.
4. Sharpness counterexample for CICS when `A` is not Hurwitz stable (`A = 0`, `g = 0`, constant
   nonzero `x ↛ 0`). -/
theorem exists_isLinearCaratheodorySolFrom_cics_witness_and_counterexamples :
    (∃ (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (g x : ℝ → EuclideanSpace ℝ (Fin 2)),
      A.IsHurwitzStable ∧ (∀ t, g t ≠ 0) ∧ Tendsto g atTop (𝓝 0) ∧
      IsLinearCaratheodorySolFrom A g 0 x ∧ Tendsto x atTop (𝓝 0)) ∧
    (∃ (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (g x : ℝ → EuclideanSpace ℝ (Fin 2)),
      A.IsHurwitzStable ∧ ¬ ContinuousAt g 1 ∧
      IsLinearCaratheodorySolFrom A g 0 x ∧ Tendsto x atTop (𝓝 0)) ∧
    (∃ (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (g x : ℝ → EuclideanSpace ℝ (Fin 2)),
      ¬ IsLinearCaratheodorySolFrom A g 0 x) ∧
    (∃ (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (g x : ℝ → EuclideanSpace ℝ (Fin 2)),
      ¬ A.IsHurwitzStable ∧ Tendsto g atTop (𝓝 0) ∧
      IsLinearCaratheodorySolFrom A g 0 x ∧ ¬ Tendsto x atTop (𝓝 0)) := by
  let E := EuclideanSpace ℝ (Fin 2)
  let v : E := EuclideanSpace.single 0 (1 : ℝ)
  have hv : v ≠ 0 := by
    intro h
    have h0 := congrArg (fun u : E ↦ u 0) h
    simp [v] at h0
  let A : E →L[ℝ] E := -(ContinuousLinearMap.id ℝ E)
  have hA : A.IsHurwitzStable := ContinuousLinearMap.isHurwitzStable_neg_id
  -- Witness 1: smooth active CICS trajectory x(t) = (e^{-t} + e^{-2t}) v, g(t) = -e^{-2t} v.
  let g₁ : ℝ → E := fun t ↦ (-Real.exp (-2 * t)) • v
  let x₁ : ℝ → E := fun t ↦ (Real.exp (-t) + Real.exp (-2 * t)) • v
  have hg₁_ne : ∀ t, g₁ t ≠ 0 := fun t ↦
    smul_ne_zero (neg_ne_zero.mpr (Real.exp_pos _).ne') hv
  have hg₁_lim : Tendsto g₁ atTop (𝓝 0) := by
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-2 * t)) atTop (𝓝 0) := by
      have harg : Tendsto (fun t : ℝ ↦ -(2 * t)) atTop atBot :=
        tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
      simpa only [Function.comp_def, neg_mul] using Real.tendsto_exp_atBot.comp harg
    simpa only [g₁, neg_zero, zero_smul] using hexp.neg.smul_const v
  have hg₁_cont : Continuous g₁ :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).neg.smul continuous_const
  have hx₁_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt x₁ (A (x₁ t) + g₁ t) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_neg t).exp
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s)) (-2 * Real.exp (-2 * t)) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ -2 * s) (-2) t := by
        simpa using (hasDerivAt_id t).const_mul (-2 : ℝ)
      simpa [mul_comm] using hlin.exp
    refine ((h1.add h2).smul_const v).congr_deriv ?_
    simp only [A, x₁, g₁, neg_apply, ContinuousLinearMap.id_apply, ← neg_smul, ← add_smul]
    congr 1; ring
  have hx₁_sol : IsLinearCaratheodorySolFrom A g₁ 0 x₁ :=
    IsLinearCaratheodorySolFrom.of_hasDerivAt hx₁_deriv
      fun T _ ↦ hg₁_cont.intervalIntegrable 0 T
  -- Witness 2: discontinuous Carathéodory forcing g₂(t) = 1_{[0, 1]}(t) • v.
  let g₂ : ℝ → E := (Icc (0 : ℝ) 1).indicator (fun _ ↦ v)
  let x₂ : ℝ → E := fun t ↦
    (if t ≤ 1 then 1 - Real.exp (-t) else (Real.exp 1 - 1) * Real.exp (-t)) • v
  have hg₂_ncont : ¬ ContinuousAt g₂ 1 := by
    intro hc
    have hseq : Tendsto (fun n : ℕ ↦ (1 : ℝ) + ((n : ℝ) + 1)⁻¹) atTop (𝓝 1) := by
      have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hinv
    have hval : Tendsto (fun n : ℕ ↦ g₂ (1 + ((n : ℝ) + 1)⁻¹)) atTop (𝓝 (g₂ 1)) :=
      hc.tendsto.comp hseq
    have hzero : (fun n : ℕ ↦ g₂ (1 + ((n : ℝ) + 1)⁻¹)) = fun _ ↦ (0 : E) := by
      funext n
      have hnot : (1 : ℝ) + ((n : ℝ) + 1)⁻¹ ∉ Icc (0 : ℝ) 1 := by
        intro h
        have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
        linarith [h.2]
      simp only [g₂, Set.indicator_of_notMem hnot]
    rw [hzero] at hval
    have hv0 : (0 : E) = v := by
      have hg1 : g₂ 1 = v := by simp [g₂]
      rw [← hg1]
      exact tendsto_nhds_unique tendsto_const_nhds hval
    exact hv hv0.symm
  have hx₂_sol : IsLinearCaratheodorySolFrom A g₂ 0 x₂ := by
    let φ : ℝ → ℝ := fun t ↦ if t ≤ 1 then 1 - Real.exp (-t) else (Real.exp 1 - 1) * Real.exp (-t)
    have hφ_join : 1 - Real.exp (-1 : ℝ) = (Real.exp 1 - 1) * Real.exp (-1 : ℝ) := by
      rw [sub_mul, one_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hφ_cont : Continuous φ :=
      continuous_if_le continuous_id continuous_const
        (continuous_const.sub (Real.continuous_exp.comp continuous_neg)).continuousOn
        (continuous_const.mul (Real.continuous_exp.comp continuous_neg)).continuousOn
        (fun t ht ↦ by rw [ht]; exact hφ_join)
    have hx₂_cont : Continuous x₂ := hφ_cont.smul continuous_const
    have hg₂_int : ∀ T > (0 : ℝ), IntervalIntegrable g₂ volume 0 T := fun T hT ↦
      (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr
        ((integrableOn_const (hs := measure_Icc_lt_top.ne)).indicator measurableSet_Icc)
    refine ⟨hx₂_cont.continuousOn, fun T hT ↦ ⟨hg₂_int T hT, fun t ht ↦ ?_⟩⟩
    have hx₂0 : x₂ 0 = 0 := by simp [x₂]
    have hcongr_le1 : ∀ r ∈ Icc (0 : ℝ) 1,
        x₂ r = x₂ 0 + ∫ s in (0 : ℝ)..r, (A (x₂ s) + g₂ s) := by
      intro r hr
      have hcon : EqOn (fun s ↦ A (x₂ s) + g₂ s) (fun s ↦ Real.exp (-s) • v) (uIcc 0 r) := by
        intro s hs
        rw [uIcc_of_le hr.1] at hs
        have hs1 : s ≤ 1 := hs.2.trans hr.2
        simp only [A, x₂, g₂, hs1, ↓reduceIte, neg_apply, ContinuousLinearMap.id_apply,
          Set.indicator_of_mem (show s ∈ Icc (0 : ℝ) 1 from ⟨hs.1, hs1⟩)]
        module
      rw [intervalIntegral.integral_congr hcon, intervalIntegral.integral_smul_const, hx₂0,
        zero_add]
      have hftc : (∫ s in (0 : ℝ)..r, Real.exp (-s)) = 1 - Real.exp (-r) := by
        have hd : ∀ s ∈ uIcc (0 : ℝ) r,
            HasDerivAt (fun u : ℝ ↦ -Real.exp (-u)) (Real.exp (-s)) s := fun s _ ↦ by
          simpa using (hasDerivAt_neg s).exp.fun_neg
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((Real.continuous_exp.comp continuous_neg).intervalIntegrable 0 r)]
        simp; ring
      rw [hftc]; simp [x₂, hr.2]
    by_cases ht1 : t ≤ 1
    · exact hcongr_le1 t ⟨ht.1, ht1⟩
    · have h1lt : (1 : ℝ) < t := not_le.mp ht1
      have h_rhs_int : IntervalIntegrable (fun s ↦ A (x₂ s) + g₂ s) volume 0 t :=
        ((A.continuous.comp hx₂_cont).intervalIntegrable 0 t).add
          ((hg₂_int T hT).mono_set (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le ht.1 ht.2)))
      have hsplit : (∫ s in (0 : ℝ)..t, (A (x₂ s) + g₂ s)) =
          (∫ s in (0 : ℝ)..1, (A (x₂ s) + g₂ s)) + ∫ s in (1 : ℝ)..t, (A (x₂ s) + g₂ s) :=
        (intervalIntegral.integral_add_adjacent_intervals
          (h_rhs_int.mono_set
            (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le zero_le_one h1lt.le)))
          (h_rhs_int.mono_set
            (uIcc_subset_uIcc (mem_uIcc_of_le zero_le_one h1lt.le) right_mem_uIcc))).symm
      have hseg2 : (∫ s in (1 : ℝ)..t, (A (x₂ s) + g₂ s)) =
          ((Real.exp 1 - 1) * Real.exp (-t) - (1 - Real.exp (-1))) • v := by
        have hcon : ∀ᵐ s, s ∈ uIoc (1 : ℝ) t →
            A (x₂ s) + g₂ s = (-(Real.exp 1 - 1) * Real.exp (-s)) • v := by
          filter_upwards with s hs
          rw [uIoc_of_le h1lt.le] at hs
          have hnot1 : ¬ s ≤ 1 := not_le.mpr hs.1
          have hnotIcc : s ∉ Icc (0 : ℝ) 1 := fun h ↦ hnot1 h.2
          simp only [A, x₂, g₂, hnot1, ↓reduceIte, neg_apply, ContinuousLinearMap.id_apply,
            Set.indicator_of_notMem hnotIcc, add_zero, ← neg_smul]
          congr 1; ring
        rw [intervalIntegral.integral_congr_ae hcon, intervalIntegral.integral_smul_const]
        congr 1
        have hd : ∀ s ∈ uIcc (1 : ℝ) t,
            HasDerivAt (fun u : ℝ ↦ (Real.exp 1 - 1) * Real.exp (-u))
              (-(Real.exp 1 - 1) * Real.exp (-s)) s := fun s _ ↦ by
          refine ((hasDerivAt_neg s).exp.const_mul (Real.exp 1 - 1)).congr_deriv ?_; ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((continuous_const.mul (Real.continuous_exp.comp continuous_neg)).intervalIntegrable 1 t),
          ← hφ_join]
      have hseg1 := hcongr_le1 1 ⟨zero_le_one, le_rfl⟩
      rw [hx₂0, zero_add] at hseg1
      rw [hx₂0, zero_add, hsplit, ← hseg1, hseg2]
      simp only [x₂, le_rfl, ↓reduceIte, ht1, ← add_smul]
      congr 1; ring
  have hx₂_lim : Tendsto x₂ atTop (𝓝 0) :=
    tendsto_zero_of_isLinearCaratheodorySolFrom_of_ae_vanishing hA hx₂_sol fun ε hε ↦ by
      refine ⟨2, by norm_num, ae_restrict_of_forall_mem measurableSet_Ici fun s hs ↦ ?_⟩
      have hnot : s ∉ Icc (0 : ℝ) 1 := fun h ↦ by linarith [h.2, (show (2 : ℝ) ≤ s from hs)]
      simp only [g₂, Set.indicator_of_notMem hnot, norm_zero, hε.le]
  -- Witness 3: non-solution (constant v for A = -id, g = 0).
  have hnot_sol : ¬ IsLinearCaratheodorySolFrom A 0 0 (fun _ ↦ v) := by
    intro h
    have h1 := h.eq_add_intervalIntegral (t := 1) zero_le_one
    simp only [A, Pi.zero_apply, neg_apply, ContinuousLinearMap.id_apply,
      add_zero, intervalIntegral.integral_const, sub_zero, one_smul, add_neg_cancel] at h1
    exact hv h1
  -- Witness 4: sharpness counterexample (A = 0 is not Hurwitz, g = 0, x ≡ v ↛ 0).
  have h0_not_hurwitz : ¬ (0 : E →L[ℝ] E).IsHurwitzStable := fun h ↦
    ContinuousLinearMap.not_isSpectrallyHyperbolic_zero h.isSpectrallyHyperbolic
  have h0_sol : IsLinearCaratheodorySolFrom (0 : E →L[ℝ] E) 0 0 (fun _ ↦ v) := by
    refine ⟨continuousOn_const, fun T _ ↦ ⟨intervalIntegrable_const, fun t _ ↦ ?_⟩⟩
    simp
  have hv_nlim : ¬ Tendsto (fun _ : ℝ ↦ v) atTop (𝓝 0) := fun h ↦
    hv (tendsto_nhds_unique tendsto_const_nhds h)
  exact ⟨⟨A, g₁, x₁, hA, hg₁_ne, hg₁_lim, hx₁_sol,
      tendsto_zero_of_isLinearCaratheodorySolFrom_of_tendsto_zero hA hx₁_sol hg₁_lim⟩,
    ⟨A, g₂, x₂, hA, hg₂_ncont, hx₂_sol, hx₂_lim⟩,
    ⟨A, 0, fun _ ↦ v, hnot_sol⟩,
    ⟨0, 0, fun _ ↦ v, h0_not_hurwitz, tendsto_const_nhds, h0_sol, hv_nlim⟩⟩

end CICSWitnesses

end ODE

end
