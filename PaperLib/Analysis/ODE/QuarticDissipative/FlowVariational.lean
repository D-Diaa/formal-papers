/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.QuarticDissipative.Flow
public import PaperLib.Analysis.ODE.ParametricFlow
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Quartic Dissipative Scalar ODE: Smooth Parametric Flow and Variational Bounds

Smooth dependence on time, initial state, and parameters, first and second variational ODEs,
integrating-factor state/input sensitivity bounds, and single-period Hessian operator-norm
bounds for the affine-input quartic dissipative flow `ODE.quarticDissipativeFlow`, proved under
standard Lean axioms.

## Main declarations

* `ODE.quarticParamField`, `ODE.quarticParamOpenDomain`, `ODE.isOpen_quarticParamOpenDomain`,
  `ODE.mem_quarticParamOpenDomain_iff`, `ODE.contDiff_quarticParamField`,
  `ODE.parametricFlow_quarticParamField_eq`, `ODE.contDiffOn_quarticDissipativeFlow`,
  `ODE.isOpen_quarticStateInputDomain`, `ODE.contDiffOn_quarticDissipativeFlow_stateInput`

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace ODE

/-! ### 1. Smooth Parametric Flow Regularity -/

section ParametricSmoothness

/-- Polynomial parametric vector field `(T, (K₄, K₁, K₀', r, ι)) ↦ -K₄ T^4 - K₁ T + K₀' + r ι`.
-/
def quarticParamField (z : ℝ × (ℝ × ℝ × ℝ × ℝ × ℝ)) : ℝ :=
  -z.2.1 * z.1 ^ 4 - z.2.2.1 * z.1 + (z.2.2.2.1 + z.2.2.2.2.1 * z.2.2.2.2.2)

/-- Defining equality for `ODE.quarticParamField`. -/
theorem quarticParamField_def :
    quarticParamField = fun z : ℝ × (ℝ × ℝ × ℝ × ℝ × ℝ) ↦
      -z.2.1 * z.1 ^ 4 - z.2.2.1 * z.1 + (z.2.2.2.1 + z.2.2.2.2.1 * z.2.2.2.2.2) := by
  rfl

/-- Pointwise evaluation of `ODE.quarticParamField`. -/
@[simp, grind =]
theorem quarticParamField_apply (z : ℝ × (ℝ × ℝ × ℝ × ℝ × ℝ)) :
    quarticParamField z =
      -z.2.1 * z.1 ^ 4 - z.2.2.1 * z.1 + (z.2.2.2.1 + z.2.2.2.2.1 * z.2.2.2.2.2) := by
  rfl

/-- Open polynomial admissibility domain `0 < K₄`, `0 < K₀' + r ι`, and
`0 < T₀ ∨ K₄ T₀^4 + K₁ T₀ < K₀' + r ι` (equivalently `-s₂ < T₀`). -/
def quarticParamOpenDomain : Set (ℝ × (ℝ × ℝ × ℝ × ℝ × ℝ)) :=
  {z | 0 < z.2.1 ∧ 0 < z.2.2.2.1 + z.2.2.2.2.1 * z.2.2.2.2.2 ∧
    (0 < z.1 ∨ z.2.1 * z.1 ^ 4 + z.2.2.1 * z.1 < z.2.2.2.1 + z.2.2.2.2.1 * z.2.2.2.2.2)}

/-- Defining equality for `ODE.quarticParamOpenDomain`. -/
theorem quarticParamOpenDomain_def :
    quarticParamOpenDomain = {z : ℝ × (ℝ × ℝ × ℝ × ℝ × ℝ) |
      0 < z.2.1 ∧ 0 < z.2.2.2.1 + z.2.2.2.2.1 * z.2.2.2.2.2 ∧
        (0 < z.1 ∨
          z.2.1 * z.1 ^ 4 + z.2.2.1 * z.1 < z.2.2.2.1 + z.2.2.2.2.1 * z.2.2.2.2.2)} := by
  rfl

/-- `ODE.quarticParamOpenDomain` is open in `ℝ × ℝ^5`. -/
theorem isOpen_quarticParamOpenDomain : IsOpen quarticParamOpenDomain := by
  have h1 : IsOpen {z : ℝ × (ℝ × ℝ × ℝ × ℝ × ℝ) | 0 < z.2.1} :=
    isOpen_lt continuous_const (continuous_fst.comp continuous_snd)
  have h2 : IsOpen {z : ℝ × (ℝ × ℝ × ℝ × ℝ × ℝ) |
      0 < z.2.2.2.1 + z.2.2.2.2.1 * z.2.2.2.2.2} :=
    isOpen_lt continuous_const (by fun_prop)
  have h3a : IsOpen {z : ℝ × (ℝ × ℝ × ℝ × ℝ × ℝ) | 0 < z.1} :=
    isOpen_lt continuous_const continuous_fst
  have h3b : IsOpen {z : ℝ × (ℝ × ℝ × ℝ × ℝ × ℝ) |
      z.2.1 * z.1 ^ 4 + z.2.2.1 * z.1 < z.2.2.2.1 + z.2.2.2.2.1 * z.2.2.2.2.2} :=
    isOpen_lt (by fun_prop) (by fun_prop)
  have heq : quarticParamOpenDomain =
      {z : ℝ × (ℝ × ℝ × ℝ × ℝ × ℝ) | 0 < z.2.1} ∩
        ({z : ℝ × (ℝ × ℝ × ℝ × ℝ × ℝ) | 0 < z.2.2.2.1 + z.2.2.2.2.1 * z.2.2.2.2.2} ∩
          ({z : ℝ × (ℝ × ℝ × ℝ × ℝ × ℝ) | 0 < z.1} ∪
            {z : ℝ × (ℝ × ℝ × ℝ × ℝ × ℝ) |
              z.2.1 * z.1 ^ 4 + z.2.2.1 * z.1 <
                z.2.2.2.1 + z.2.2.2.2.1 * z.2.2.2.2.2})) := by
    ext z
    rw [quarticParamOpenDomain_def]
    simp only [mem_inter_iff, mem_union, mem_ofPred_eq]
  rw [heq]
  exact h1.inter (h2.inter (h3a.union h3b))

/-- Root-threshold equivalence for membership in `ODE.quarticParamOpenDomain`. -/
theorem mem_quarticParamOpenDomain_iff {z : ℝ × (ℝ × ℝ × ℝ × ℝ × ℝ)} :
    z ∈ quarticParamOpenDomain ↔
      0 < z.2.1 ∧ 0 < z.2.2.2.1 + z.2.2.2.2.1 * z.2.2.2.2.2 ∧
        quarticDissipativeNegRoot z.2.1 z.2.2.1
          (z.2.2.2.1 + z.2.2.2.2.1 * z.2.2.2.2.2) < z.1 := by
  rw [quarticParamOpenDomain_def]
  constructor
  · rintro ⟨hK₄, hK₀, hT⟩
    exact ⟨hK₄, hK₀, (quarticDissipativeNegRoot_lt_iff hK₄ hK₀ z.2.2.1 z.1).mpr hT⟩
  · rintro ⟨hK₄, hK₀, hT⟩
    exact ⟨hK₄, hK₀, (quarticDissipativeNegRoot_lt_iff hK₄ hK₀ z.2.2.1 z.1).mp hT⟩

/-- Analytic (`C^ω`, hence `C^∞`) regularity of `ODE.quarticParamField`. -/
theorem contDiff_quarticParamField : ContDiff ℝ ⊤ quarticParamField := by
  rw [quarticParamField_def]
  fun_prop

private lemma quarticParamField_eq_rhs (T K₄ K₁ K₀' r ι : ℝ) :
    quarticParamField (T, K₄, K₁, K₀', r, ι) =
      quarticDissipativeRHS K₄ K₁ (K₀' + r * ι) T := by
  rw [quarticParamField_apply, quarticDissipativeRHS_def]

/-- Forward coincidence of `ODE.parametricFlow quarticParamField` with `ODE.quarticDissipativeFlow`
for all `Δ ≥ 0` on `ODE.quarticParamOpenDomain`. -/
theorem parametricFlow_quarticParamField_eq {K₄ K₁ K₀' r Δ T₀ ι : ℝ} (hΔ : 0 ≤ Δ)
    (hdom : (T₀, (K₄, K₁, K₀', r, ι)) ∈ quarticParamOpenDomain) :
    (Δ, T₀, (K₄, K₁, K₀', r, ι)) ∈
        parametricFlowDomain quarticParamField isOpen_quarticParamOpenDomain ∧
      parametricFlow quarticParamField isOpen_quarticParamOpenDomain Δ T₀
          (K₄, K₁, K₀', r, ι) =
        quarticDissipativeFlow K₄ K₁ K₀' r Δ T₀ ι := by
  obtain ⟨hK₄, hK₀, hT₀⟩ := mem_quarticParamOpenDomain_iff.mp hdom
  let p : ℝ × ℝ × ℝ × ℝ × ℝ := (K₄, K₁, K₀', r, ι)
  let γ : ℝ → ℝ := fun s ↦ quarticDissipativeFlow K₄ K₁ K₀' r s T₀ ι
  have hF₁ : ContDiffOn ℝ 1 quarticParamField quarticParamOpenDomain :=
    (contDiff_quarticParamField.of_le (by simp)).contDiffOn
  have hγ0 : γ 0 = T₀ := quarticDissipativeFlow_zero hK₄ hK₀ K₁ hT₀
  have hγ : ∀ s ∈ Icc 0 Δ,
      (γ s, p) ∈ quarticParamOpenDomain ∧
        HasDerivWithinAt γ (quarticParamField (γ s, p)) (Icc 0 Δ) s := by
    intro s hs
    refine ⟨mem_quarticParamOpenDomain_iff.mpr
      ⟨hK₄, hK₀, quarticDissipativeFlow_gt_negRoot hK₄ hK₀ K₁ hT₀ hs.1⟩, ?_⟩
    have hd := hasDerivAt_quarticDissipativeFlow hK₄ hK₀ K₁ hT₀ hs.1
    rw [← quarticParamField_eq_rhs] at hd
    exact hd.hasDerivWithinAt
  obtain ⟨hmem, heq⟩ := eq_parametricFlow_of_hasDerivWithinAt hF₁ hΔ hγ0 hγ
  exact ⟨hmem, (heq Δ ⟨hΔ, le_rfl⟩).symm⟩

private lemma quarticDissipativeSol_eq_of_neg_gt {K₄ K₁ K₀ T₀ s y : ℝ} (hK₄ : 0 < K₄)
    (hK₀ : 0 < K₀) (hT₀_neg : quarticDissipativeNegRoot K₄ K₁ K₀ < T₀)
    (hT₀_hi : quarticDissipativePosRoot K₄ K₁ K₀ < T₀)
    (hy_hi : quarticDissipativePosRoot K₄ K₁ K₀ < y)
    (hy_lt : y < T₀ + 1) (hy_time : quarticDissipativeTime K₄ K₁ K₀ T₀ y = s) :
    quarticDissipativeSol K₄ K₁ K₀ T₀ s = y := by
  have hτ : quarticDissipativeTime K₄ K₁ K₀ T₀ (T₀ + 1) < s := by
    rw [← hy_time]
    exact strictAntiOn_quarticDissipativeTime_Ioi hK₄ hK₀ K₁ hT₀_hi.ne' hT₀_neg
      hy_hi (mem_Ioi.mpr (hy_hi.trans hy_lt)) hy_lt
  rw [quarticDissipativeSol_def, dite_eq_left_of_eq_true (eq_true ⟨hK₄, hK₀, hT₀_neg⟩),
    dite_eq_left_of_eq_true (eq_true hT₀_hi), dite_eq_left_of_eq_true (eq_true hτ)]
  have hspec := Classical.epsilon_spec (⟨y, hy_hi, hy_time⟩ :
    ∃ T : ℝ, quarticDissipativePosRoot K₄ K₁ K₀ < T ∧
      quarticDissipativeTime K₄ K₁ K₀ T₀ T = s)
  exact (strictAntiOn_quarticDissipativeTime_Ioi hK₄ hK₀ K₁ hT₀_hi.ne' hT₀_neg).injOn
    hspec.1 hy_hi (hspec.2.trans hy_time.symm)

private lemma quarticDissipativeSol_eq_of_neg_lt {K₄ K₁ K₀ T₀ s y : ℝ} (hK₄ : 0 < K₄)
    (hK₀ : 0 < K₀) (hT₀_lo : quarticDissipativeNegRoot K₄ K₁ K₀ < T₀)
    (hT₀_hi : T₀ < quarticDissipativePosRoot K₄ K₁ K₀)
    (hy_lo : quarticDissipativeNegRoot K₄ K₁ K₀ < y)
    (hy_hi : y < quarticDissipativePosRoot K₄ K₁ K₀)
    (hy_gt : (quarticDissipativeNegRoot K₄ K₁ K₀ + T₀) / 2 < y)
    (hy_time : quarticDissipativeTime K₄ K₁ K₀ T₀ y = s) :
    quarticDissipativeSol K₄ K₁ K₀ T₀ s = y := by
  have hmid_lo : quarticDissipativeNegRoot K₄ K₁ K₀ <
      (quarticDissipativeNegRoot K₄ K₁ K₀ + T₀) / 2 := by linarith
  have hmid_hi : (quarticDissipativeNegRoot K₄ K₁ K₀ + T₀) / 2 <
      quarticDissipativePosRoot K₄ K₁ K₀ := by linarith
  have hτ : quarticDissipativeTime K₄ K₁ K₀ T₀
      ((quarticDissipativeNegRoot K₄ K₁ K₀ + T₀) / 2) < s := by
    rw [← hy_time]
    exact strictMonoOn_quarticDissipativeTime_Ioo hK₄ hK₀ K₁ hT₀_hi.ne hT₀_lo
      ⟨hmid_lo, hmid_hi⟩ ⟨hy_lo, hy_hi⟩ hy_gt
  rw [quarticDissipativeSol_def, dite_eq_left_of_eq_true (eq_true ⟨hK₄, hK₀, hT₀_lo⟩),
    dite_eq_right_of_eq_false (eq_false (not_lt.mpr hT₀_hi.le)),
    dite_eq_left_of_eq_true (eq_true hT₀_hi), dite_eq_left_of_eq_true (eq_true hτ)]
  have hspec := Classical.epsilon_spec (⟨y, hy_lo, hy_hi, hy_time⟩ :
    ∃ T : ℝ, quarticDissipativeNegRoot K₄ K₁ K₀ < T ∧
      T < quarticDissipativePosRoot K₄ K₁ K₀ ∧
      quarticDissipativeTime K₄ K₁ K₀ T₀ T = s)
  exact (strictMonoOn_quarticDissipativeTime_Ioo hK₄ hK₀ K₁ hT₀_hi.ne hT₀_lo).injOn
    ⟨hspec.1, hspec.2.1⟩ ⟨hy_lo, hy_hi⟩ (hspec.2.2.trans hy_time.symm)

private lemma parametricFlow_eq_quarticFlow_of_neg_near {K₄ K₁ K₀' r s T₀ ι : ℝ}
    (hmem : (s, T₀, (K₄, K₁, K₀', r, ι)) ∈
      parametricFlowDomain quarticParamField isOpen_quarticParamOpenDomain)
    (hs : s < 0)
    (hy_lt : parametricFlow quarticParamField isOpen_quarticParamOpenDomain
      s T₀ (K₄, K₁, K₀', r, ι) < T₀ + 1)
    (hy_gt : (quarticDissipativeNegRoot K₄ K₁ (K₀' + r * ι) + T₀) / 2 <
      parametricFlow quarticParamField isOpen_quarticParamOpenDomain s T₀ (K₄, K₁, K₀', r, ι)) :
    parametricFlow quarticParamField isOpen_quarticParamOpenDomain s T₀ (K₄, K₁, K₀', r, ι) =
      quarticDissipativeFlow K₄ K₁ K₀' r s T₀ ι := by
  let p : ℝ × ℝ × ℝ × ℝ × ℝ := (K₄, K₁, K₀', r, ι)
  let y : ℝ := parametricFlow quarticParamField isOpen_quarticParamOpenDomain s T₀ p
  have hF₁ : ContDiffOn ℝ 1 quarticParamField quarticParamOpenDomain :=
    (contDiff_quarticParamField.of_le (by simp)).contDiffOn
  have hy_dom : (y, p) ∈ quarticParamOpenDomain :=
    mem_domain_of_mem_parametricFlowDomain hmem
  obtain ⟨hK₄, hK₀, hy_neg⟩ := mem_quarticParamOpenDomain_iff.mp hy_dom
  have hT₀_neg : quarticDissipativeNegRoot K₄ K₁ (K₀' + r * ι) < T₀ :=
    (mem_quarticParamOpenDomain_iff.mp hmem.1).2.2
  have hneg_eq : parametricFlow quarticParamField isOpen_quarticParamOpenDomain (-s) y p = T₀ :=
    parametricFlow_neg_parametricFlow hF₁ hmem
  have hfwd : quarticDissipativeSol K₄ K₁ (K₀' + r * ι) y (-s) = T₀ := by
    rw [← quarticDissipativeFlow_def,
      ← (parametricFlow_quarticParamField_eq (by linarith : 0 ≤ -s) hy_dom).2]
    exact hneg_eq
  rw [quarticDissipativeFlow_def]
  let s₁ := quarticDissipativePosRoot K₄ K₁ (K₀' + r * ι)
  rcases lt_trichotomy y s₁ with hy_lt_s₁ | hy_eq_s₁ | hy_gt_s₁
  · have hT₀_mem := quarticDissipativeSol_mem_Ico_of_lt hK₄ hK₀ K₁ hy_neg hy_lt_s₁
      (by linarith : 0 ≤ -s)
    rw [hfwd] at hT₀_mem
    have htime_rev := quarticDissipativeTime_quarticDissipativeSol hK₄ hK₀ K₁ hy_neg hy_lt_s₁.ne
      (by linarith : 0 ≤ -s)
    rw [hfwd] at htime_rev
    have htime_add := quarticDissipativeTime_add hK₄ hK₀ K₁ hy_lt_s₁.ne hT₀_mem.2.ne hy_lt_s₁.ne
      hy_neg hT₀_neg hy_neg
    rw [htime_rev, quarticDissipativeTime_self] at htime_add
    have htime : quarticDissipativeTime K₄ K₁ (K₀' + r * ι) T₀ y = s := by linarith
    exact (quarticDissipativeSol_eq_of_neg_lt hK₄ hK₀ hT₀_neg hT₀_mem.2 hy_neg hy_lt_s₁ hy_gt
      htime).symm
  · have hT₀_eq : T₀ = s₁ := by
      rw [← hfwd]
      rw [hy_eq_s₁]
      exact quarticDissipativeSol_posRoot hK₄ hK₀ K₁ (-s)
    have hy' : parametricFlow quarticParamField isOpen_quarticParamOpenDomain s T₀
        (K₄, K₁, K₀', r, ι) = s₁ := hy_eq_s₁
    rw [hy', hT₀_eq]
    exact (quarticDissipativeSol_posRoot hK₄ hK₀ K₁ s).symm
  · have hT₀_mem := quarticDissipativeSol_mem_Ioc_of_gt hK₄ hK₀ K₁ hy_gt_s₁
      (by linarith : 0 ≤ -s)
    rw [hfwd] at hT₀_mem
    have htime_rev := quarticDissipativeTime_quarticDissipativeSol hK₄ hK₀ K₁ hy_neg
      hy_gt_s₁.ne' (by linarith : 0 ≤ -s)
    rw [hfwd] at htime_rev
    have htime_add := quarticDissipativeTime_add hK₄ hK₀ K₁ hy_gt_s₁.ne' hT₀_mem.1.ne'
      hy_gt_s₁.ne' hy_neg hT₀_neg hy_neg
    rw [htime_rev, quarticDissipativeTime_self] at htime_add
    have htime : quarticDissipativeTime K₄ K₁ (K₀' + r * ι) T₀ y = s := by linarith
    exact (quarticDissipativeSol_eq_of_neg_gt hK₄ hK₀ hT₀_neg hT₀_mem.1 hy_gt_s₁ hy_lt
      htime).symm

/-- Local coincidence of `ODE.quarticDissipativeFlow` and `ODE.parametricFlow quarticParamField`
on a full ambient neighborhood of any `(s₀, T₀, p₀)` with `s₀ ≥ 0` and
`(T₀, p₀) ∈ ODE.quarticParamOpenDomain`. -/
theorem eventuallyEq_quarticDissipativeFlow_parametricFlow {s₀ T₀ : ℝ}
    {p₀ : ℝ × ℝ × ℝ × ℝ × ℝ} (hs₀ : 0 ≤ s₀) (hdom : (T₀, p₀) ∈ quarticParamOpenDomain) :
    ∀ᶠ q : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ in 𝓝 (s₀, T₀, p₀),
      q ∈ parametricFlowDomain quarticParamField isOpen_quarticParamOpenDomain ∧
        quarticDissipativeFlow q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2.1
            q.1 q.2.1 q.2.2.2.2.2.2 =
          parametricFlow quarticParamField isOpen_quarticParamOpenDomain q.1 q.2.1 q.2.2 := by
  rcases p₀ with ⟨K₄₀, K₁₀, K₀'₀, r₀, ι₀⟩
  have hF₁ : ContDiffOn ℝ 1 quarticParamField quarticParamOpenDomain :=
    (contDiff_quarticParamField.of_le (by simp)).contDiffOn
  have hopen_dom : IsOpen (parametricFlowDomain quarticParamField isOpen_quarticParamOpenDomain) :=
    isOpen_parametricFlowDomain hF₁
  have hmem₀ : (s₀, T₀, (K₄₀, K₁₀, K₀'₀, r₀, ι₀)) ∈
      parametricFlowDomain quarticParamField isOpen_quarticParamOpenDomain :=
    (parametricFlow_quarticParamField_eq hs₀ hdom).1
  rcases eq_or_lt_of_le hs₀ with rfl | hs₀_pos
  · obtain ⟨hK₄₀, hK₀₀, hT₀_neg₀⟩ := mem_quarticParamOpenDomain_iff.mp hdom
    let r₂₀ := quarticDissipativeNegRoot K₄₀ K₁₀ (K₀'₀ + r₀ * ι₀)
    have hr₂₀_neg : r₂₀ < 0 := quarticDissipativeNegRoot_neg hK₄₀ hK₀₀ K₁₀
    let m : ℝ := (r₂₀ + min 0 T₀) / 2
    have hm_gt : r₂₀ < m := by
      have hr₂₀_lt : r₂₀ < min 0 T₀ := lt_min hr₂₀_neg hT₀_neg₀
      dsimp [m]; linarith
    have hm_lt : m < T₀ := lt_of_lt_of_le (by
      have hr₂₀_lt : r₂₀ < min 0 T₀ := lt_min hr₂₀_neg hT₀_neg₀
      dsimp [m]; linarith) (min_le_right 0 T₀)
    have hm_dom : (m, (K₄₀, K₁₀, K₀'₀, r₀, ι₀)) ∈ quarticParamOpenDomain :=
      mem_quarticParamOpenDomain_iff.mpr ⟨hK₄₀, hK₀₀, hm_gt⟩
    let δ : ℝ := (T₀ - m) / 4
    have hδ : 0 < δ := by dsimp [δ]; linarith
    let η : ℝ := min (1 / 2) δ
    have hη : 0 < η := lt_min (by norm_num) hδ
    have hcont : ContinuousAt (fun q : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ↦
        parametricFlow quarticParamField isOpen_quarticParamOpenDomain q.1 q.2.1 q.2.2)
        (0, T₀, (K₄₀, K₁₀, K₀'₀, r₀, ι₀)) :=
      ((contDiffOn_parametricFlow (r := (⊤ : ℕ∞)) le_top
        (contDiff_quarticParamField.of_le (by simp)).contDiffOn).continuousOn.continuousAt
        (hopen_dom.mem_nhds hmem₀))
    have hev_flow : ∀ᶠ q : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ in
        𝓝 (0, T₀, (K₄₀, K₁₀, K₀'₀, r₀, ι₀)),
        dist (parametricFlow quarticParamField isOpen_quarticParamOpenDomain q.1 q.2.1 q.2.2)
          T₀ < η := by
      have h0 : parametricFlow quarticParamField isOpen_quarticParamOpenDomain
          0 T₀ (K₄₀, K₁₀, K₀'₀, r₀, ι₀) = T₀ :=
        parametricFlow_zero _ _ _ _
      simpa only [h0] using hcont.eventually (Metric.ball_mem_nhds _ hη)
    have hev_T : ∀ᶠ q : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ in
        𝓝 (0, T₀, (K₄₀, K₁₀, K₀'₀, r₀, ι₀)),
        dist q.2.1 T₀ < η :=
      (continuous_fst.comp continuous_snd).continuousAt.eventually (Metric.ball_mem_nhds _ hη)
    have hev_m : ∀ᶠ q : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ in
        𝓝 (0, T₀, (K₄₀, K₁₀, K₀'₀, r₀, ι₀)),
        (m, q.2.2) ∈ quarticParamOpenDomain :=
      (continuous_const.prodMk (continuous_snd.comp continuous_snd)).continuousAt.eventually
        (isOpen_quarticParamOpenDomain.mem_nhds hm_dom)
    have hev_dom : ∀ᶠ q : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ in
        𝓝 (0, T₀, (K₄₀, K₁₀, K₀'₀, r₀, ι₀)),
        q ∈ parametricFlowDomain quarticParamField isOpen_quarticParamOpenDomain :=
      hopen_dom.mem_nhds hmem₀
    filter_upwards [hev_dom, hev_m, hev_T, hev_flow] with q hq_dom hqm hqT hqy
    refine ⟨hq_dom, ?_⟩
    rcases le_or_gt 0 q.1 with hq1_nonneg | hq1_neg
    · exact (parametricFlow_quarticParamField_eq hq1_nonneg hq_dom.1).2.symm
    · rw [Real.dist_eq, abs_lt] at hqT hqy
      have hη1 : η ≤ 1 / 2 := min_le_left _ _
      have hηδ : η ≤ δ := min_le_right _ _
      have hm_neg : quarticDissipativeNegRoot q.2.2.1 q.2.2.2.1
          (q.2.2.2.2.1 + q.2.2.2.2.2.1 * q.2.2.2.2.2.2) < m :=
        (mem_quarticParamOpenDomain_iff.mp hqm).2.2
      have hy_lt : parametricFlow quarticParamField isOpen_quarticParamOpenDomain
          q.1 q.2.1 q.2.2 < q.2.1 + 1 := by linarith
      have hy_gt : (quarticDissipativeNegRoot q.2.2.1 q.2.2.2.1
          (q.2.2.2.2.1 + q.2.2.2.2.2.1 * q.2.2.2.2.2.2) + q.2.1) / 2 <
          parametricFlow quarticParamField isOpen_quarticParamOpenDomain q.1 q.2.1 q.2.2 := by
        dsimp [δ] at hηδ
        linarith
      exact (parametricFlow_eq_quarticFlow_of_neg_near hq_dom hq1_neg hy_lt hy_gt).symm
  · have hev_pos : ∀ᶠ q : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ in
        𝓝 (s₀, T₀, (K₄₀, K₁₀, K₀'₀, r₀, ι₀)), 0 < q.1 :=
      continuousAt_fst.eventually (Ioi_mem_nhds hs₀_pos)
    have hev_dom : ∀ᶠ q : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ in
        𝓝 (s₀, T₀, (K₄₀, K₁₀, K₀'₀, r₀, ι₀)),
        q ∈ parametricFlowDomain quarticParamField isOpen_quarticParamOpenDomain :=
      hopen_dom.mem_nhds hmem₀
    filter_upwards [hev_dom, hev_pos] with q hq_dom hq1_pos
    exact ⟨hq_dom, (parametricFlow_quarticParamField_eq hq1_pos.le hq_dom.1).2.symm⟩

/-- Full joint `C^∞` smoothness of `ODE.quarticDissipativeFlow` at every admissible `(Δ, T₀, p)`
with `Δ ≥ 0` and `(T₀, p) ∈ ODE.quarticParamOpenDomain`. -/
theorem contDiffAt_quarticDissipativeFlow {Δ T₀ : ℝ} {p : ℝ × ℝ × ℝ × ℝ × ℝ}
    (hΔ : 0 ≤ Δ) (hdom : (T₀, p) ∈ quarticParamOpenDomain) :
    ContDiffAt ℝ ∞
      (fun q : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ↦
        quarticDissipativeFlow q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2.1
          q.1 q.2.1 q.2.2.2.2.2.2)
      (Δ, T₀, p) := by
  have hF₁ : ContDiffOn ℝ 1 quarticParamField quarticParamOpenDomain :=
    (contDiff_quarticParamField.of_le (by simp)).contDiffOn
  have hF_inf : ContDiffOn ℝ (⊤ : ℕ∞) quarticParamField quarticParamOpenDomain :=
    (contDiff_quarticParamField.of_le (by simp)).contDiffOn
  have hparam : ContDiffAt ℝ ∞
      (fun q : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ↦
        parametricFlow quarticParamField isOpen_quarticParamOpenDomain q.1 q.2.1 q.2.2)
      (Δ, T₀, p) :=
    (contDiffOn_parametricFlow (r := (⊤ : ℕ∞)) le_top hF_inf).contDiffAt
      ((isOpen_parametricFlowDomain hF₁).mem_nhds (parametricFlow_quarticParamField_eq hΔ hdom).1)
  exact hparam.congr_of_eventuallyEq
    ((eventuallyEq_quarticDissipativeFlow_parametricFlow hΔ hdom).mono fun _ h ↦ h.2)

/-- Joint `C^∞` smoothness of `ODE.quarticDissipativeFlow` on `[0, ∞) × ODE.quarticParamOpenDomain`
in `(Δ, T₀, K₄, K₁, K₀', r, ι)`. -/
theorem contDiffOn_quarticDissipativeFlow :
    ContDiffOn ℝ ∞
      (fun q : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ↦
        quarticDissipativeFlow q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2.1
          q.1 q.2.1 q.2.2.2.2.2.2)
      (Ici (0 : ℝ) ×ˢ quarticParamOpenDomain) := fun _ hq ↦
  (contDiffAt_quarticDissipativeFlow hq.1 hq.2).contDiffWithinAt

/-- The admissible `(T₀, ι)` state-input domain `{z | 0 < K₀' + r z₁ ∧ -s₂(z₁) < z₀}` is open
in `EuclideanSpace ℝ (Fin 2)` when `0 < K₄`. -/
theorem isOpen_quarticStateInputDomain {K₄ K₁ K₀' r : ℝ} (hK₄ : 0 < K₄) :
    IsOpen {z : EuclideanSpace ℝ (Fin 2) |
      0 < K₀' + r * z 1 ∧ quarticDissipativeNegRoot K₄ K₁ (K₀' + r * z 1) < z 0} := by
  let θ : EuclideanSpace ℝ (Fin 2) → ℝ × (ℝ × ℝ × ℝ × ℝ × ℝ) :=
    fun z ↦ (z 0, (K₄, K₁, K₀', r, z 1))
  have hθ_cont : Continuous θ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.prodMk
      (continuous_const.prodMk (continuous_const.prodMk (continuous_const.prodMk
        (continuous_const.prodMk (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous))))
  have hset : {z : EuclideanSpace ℝ (Fin 2) |
      0 < K₀' + r * z 1 ∧ quarticDissipativeNegRoot K₄ K₁ (K₀' + r * z 1) < z 0} =
      θ ⁻¹' quarticParamOpenDomain := by
    ext z
    simp only [mem_ofPred_eq, mem_preimage, mem_quarticParamOpenDomain_iff, θ]
    exact ⟨fun ⟨hK₀, hT₀⟩ ↦ ⟨hK₄, hK₀, hT₀⟩, fun ⟨_, hK₀, hT₀⟩ ↦ ⟨hK₀, hT₀⟩⟩
  rw [hset]
  exact isOpen_quarticParamOpenDomain.preimage hθ_cont

/-- Smooth `C^∞` dependence of `z ↦ ODE.quarticDissipativeFlow K₄ K₁ K₀' r Δ (z 0) (z 1)` on the
open admissible `(T₀, ι)` domain in `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiffOn_quarticDissipativeFlow_stateInput {K₄ K₁ K₀' r Δ : ℝ}
    (hK₄ : 0 < K₄) (hΔ : 0 ≤ Δ) :
    ContDiffOn ℝ ∞
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ quarticDissipativeFlow K₄ K₁ K₀' r Δ (z 0) (z 1))
      {z : EuclideanSpace ℝ (Fin 2) |
        0 < K₀' + r * z 1 ∧ quarticDissipativeNegRoot K₄ K₁ (K₀' + r * z 1) < z 0} := by
  intro x₀ hx₀
  let ψ : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ :=
    fun z ↦ (Δ, z 0, (K₄, K₁, K₀', r, z 1))
  have hψ_diff : ContDiff ℝ ∞ ψ :=
    contDiff_const.prodMk
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.prodMk
        (contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.prodMk
          (contDiff_const.prodMk (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff)))))
  have hdom : (x₀ 0, (K₄, K₁, K₀', r, x₀ 1)) ∈ quarticParamOpenDomain :=
    mem_quarticParamOpenDomain_iff.mpr ⟨hK₄, hx₀.1, hx₀.2⟩
  exact ((contDiffAt_quarticDissipativeFlow hΔ hdom).comp x₀ hψ_diff.contDiffAt).contDiffWithinAt

end ParametricSmoothness

/-! ### 2. First and Second Variational Equations -/

section VariationalEquations

private def flowProdMap (K₄ K₁ K₀' r : ℝ) (q : ℝ × EuclideanSpace ℝ (Fin 2)) : ℝ :=
  quarticDissipativeFlow K₄ K₁ K₀' r q.1 (q.2 0) (q.2 1)

private def compInrCLM :
    ((ℝ × EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :=
  (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin 2))
    (ℝ × EuclideanSpace ℝ (Fin 2)) ℝ).flip
    (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin 2)))

private lemma compInrCLM_apply (L : (ℝ × EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    compInrCLM L v = L (0, v) := rfl

private lemma eventuallyEq_flowProdMap_parametric {K₄ K₁ K₀' r s₀ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hK₄ : 0 < K₄) (hK₀ : 0 < K₀' + r * x₀ 1)
    (hT₀ : quarticDissipativeNegRoot K₄ K₁ (K₀' + r * x₀ 1) < x₀ 0) (hs₀ : 0 ≤ s₀) :
    ∀ᶠ q : ℝ × EuclideanSpace ℝ (Fin 2) in 𝓝 (s₀, x₀),
      (q.1, q.2 0, (K₄, K₁, K₀', r, q.2 1)) ∈
          parametricFlowDomain quarticParamField isOpen_quarticParamOpenDomain ∧
        flowProdMap K₄ K₁ K₀' r q =
          parametricFlow quarticParamField isOpen_quarticParamOpenDomain
            q.1 (q.2 0) (K₄, K₁, K₀', r, q.2 1) := by
  let ψ : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ :=
    fun q ↦ (q.1, q.2 0, (K₄, K₁, K₀', r, q.2 1))
  have hψ_cont : Continuous ψ :=
    continuous_fst.prodMk
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_snd).prodMk
        (continuous_const.prodMk (continuous_const.prodMk (continuous_const.prodMk
          (continuous_const.prodMk
            ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_snd))))))
  have hdom : (x₀ 0, (K₄, K₁, K₀', r, x₀ 1)) ∈ quarticParamOpenDomain :=
    mem_quarticParamOpenDomain_iff.mpr ⟨hK₄, hK₀, hT₀⟩
  exact hψ_cont.continuousAt.eventually
    (eventuallyEq_quarticDissipativeFlow_parametricFlow hs₀ hdom)

private lemma contDiffAt_flowProdMap {K₄ K₁ K₀' r s₀ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hK₄ : 0 < K₄) (hK₀ : 0 < K₀' + r * x₀ 1)
    (hT₀ : quarticDissipativeNegRoot K₄ K₁ (K₀' + r * x₀ 1) < x₀ 0) (hs₀ : 0 ≤ s₀) :
    ContDiffAt ℝ ∞ (flowProdMap K₄ K₁ K₀' r) (s₀, x₀) := by
  let ψ : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ :=
    fun q ↦ (q.1, q.2 0, (K₄, K₁, K₀', r, q.2 1))
  have hψ_diff : ContDiff ℝ ∞ ψ :=
    contDiff_fst.prodMk
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_snd).prodMk
        (contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.prodMk
          (contDiff_const.prodMk
            ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_snd))))))
  have hdom : (x₀ 0, (K₄, K₁, K₀', r, x₀ 1)) ∈ quarticParamOpenDomain :=
    mem_quarticParamOpenDomain_iff.mpr ⟨hK₄, hK₀, hT₀⟩
  exact (contDiffAt_quarticDissipativeFlow hs₀ hdom).comp (s₀, x₀) hψ_diff.contDiffAt

private lemma fderiv_flowProdMap_fst_eventuallyEq {K₄ K₁ K₀' r s₀ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hK₄ : 0 < K₄) (hK₀ : 0 < K₀' + r * x₀ 1)
    (hT₀ : quarticDissipativeNegRoot K₄ K₁ (K₀' + r * x₀ 1) < x₀ 0) (hs₀ : 0 ≤ s₀) :
    ∀ᶠ y : EuclideanSpace ℝ (Fin 2) in 𝓝 x₀,
      fderiv ℝ (flowProdMap K₄ K₁ K₀' r) (s₀, y) (1, 0) =
        -K₄ * flowProdMap K₄ K₁ K₀' r (s₀, y) ^ 4 -
          K₁ * flowProdMap K₄ K₁ K₀' r (s₀, y) + (K₀' + r * y 1) := by
  have hF₁ : ContDiffOn ℝ 1 quarticParamField quarticParamOpenDomain :=
    (contDiff_quarticParamField.of_le (by simp)).contDiffOn
  have hev_dom := eventuallyEq_flowProdMap_parametric hK₄ hK₀ hT₀ hs₀
  have hφ4 : ContDiffAt ℝ 4 (flowProdMap K₄ K₁ K₀' r) (s₀, x₀) :=
    (contDiffAt_flowProdMap hK₄ hK₀ hT₀ hs₀).of_le (by simp)
  have hev_diff : ∀ᶠ q in 𝓝 (s₀, x₀), DifferentiableAt ℝ (flowProdMap K₄ K₁ K₀' r) q :=
    (hφ4.eventually (by norm_num)).mono fun _ hq ↦ hq.differentiableAt (by norm_num)
  have hev_near_dom : ∀ᶠ p in 𝓝 (s₀, x₀), ∀ᶠ q : ℝ × EuclideanSpace ℝ (Fin 2) in 𝓝 p,
      (q.1, q.2 0, (K₄, K₁, K₀', r, q.2 1)) ∈
          parametricFlowDomain quarticParamField isOpen_quarticParamOpenDomain ∧
        flowProdMap K₄ K₁ K₀' r q =
          parametricFlow quarticParamField isOpen_quarticParamOpenDomain
            q.1 (q.2 0) (K₄, K₁, K₀', r, q.2 1) :=
    eventually_eventually_nhds.mpr hev_dom
  have hev_y : ∀ᶠ y : EuclideanSpace ℝ (Fin 2) in 𝓝 x₀,
      ((s₀, y 0, (K₄, K₁, K₀', r, y 1)) ∈
          parametricFlowDomain quarticParamField isOpen_quarticParamOpenDomain ∧
        flowProdMap K₄ K₁ K₀' r (s₀, y) =
          parametricFlow quarticParamField isOpen_quarticParamOpenDomain
            s₀ (y 0) (K₄, K₁, K₀', r, y 1)) ∧
      (∀ᶠ q : ℝ × EuclideanSpace ℝ (Fin 2) in 𝓝 (s₀, y),
        (q.1, q.2 0, (K₄, K₁, K₀', r, q.2 1)) ∈
            parametricFlowDomain quarticParamField isOpen_quarticParamOpenDomain ∧
          flowProdMap K₄ K₁ K₀' r q =
            parametricFlow quarticParamField isOpen_quarticParamOpenDomain
              q.1 (q.2 0) (K₄, K₁, K₀', r, q.2 1)) ∧
      DifferentiableAt ℝ (flowProdMap K₄ K₁ K₀' r) (s₀, y) :=
    (continuousAt_const.prodMk continuousAt_id).eventually
      (hev_dom.and (hev_near_dom.and hev_diff))
  filter_upwards [hev_y] with y ⟨⟨hy_mem, hy_eq⟩, hy_near, hy_diff⟩
  have hslice_eq : (fun t : ℝ ↦ flowProdMap K₄ K₁ K₀' r (t, y)) =ᶠ[𝓝 s₀]
      (fun t : ℝ ↦ parametricFlow quarticParamField isOpen_quarticParamOpenDomain
        t (y 0) (K₄, K₁, K₀', r, y 1)) := by
    have hcont_t : Continuous (fun t : ℝ ↦ (t, y)) := continuous_id.prodMk continuous_const
    exact ((hcont_t.continuousAt (x := s₀)).eventually hy_near).mono fun _ ht ↦ ht.2
  have hd_param : HasDerivAt
      (fun t : ℝ ↦ parametricFlow quarticParamField isOpen_quarticParamOpenDomain
        t (y 0) (K₄, K₁, K₀', r, y 1))
      (quarticParamField (parametricFlow quarticParamField isOpen_quarticParamOpenDomain
        s₀ (y 0) (K₄, K₁, K₀', r, y 1), (K₄, K₁, K₀', r, y 1))) s₀ :=
    hasDerivAt_parametricFlow hF₁ hy_mem
  have hd_flow : HasDerivAt (fun t : ℝ ↦ flowProdMap K₄ K₁ K₀' r (t, y))
      (quarticParamField (flowProdMap K₄ K₁ K₀' r (s₀, y), (K₄, K₁, K₀', r, y 1))) s₀ := by
    rw [hy_eq]
    exact hd_param.congr_of_eventuallyEq hslice_eq
  have hd_chain : HasDerivAt (fun t : ℝ ↦ flowProdMap K₄ K₁ K₀' r (t, y))
      (fderiv ℝ (flowProdMap K₄ K₁ K₀' r) (s₀, y) (1, 0)) s₀ := by
    have hmk : HasDerivAt (fun t : ℝ ↦ (t, y)) (1, (0 : EuclideanSpace ℝ (Fin 2))) s₀ :=
      (hasDerivAt_id s₀).prodMk (hasDerivAt_const s₀ y)
    exact hy_diff.hasFDerivAt.comp_hasDerivAt s₀ hmk
  rw [hd_chain.unique hd_flow, quarticParamField_apply]

/-- Initial condition `J(0) = EuclideanSpace.proj 0` for the first state-input Jacobian of
`ODE.quarticDissipativeFlow`. -/
theorem fderiv_quarticDissipativeFlow_zero {K₄ K₁ K₀' r : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hK₄ : 0 < K₄) (hK₀ : 0 < K₀' + r * x₀ 1)
    (hT₀ : quarticDissipativeNegRoot K₄ K₁ (K₀' + r * x₀ 1) < x₀ 0) :
    fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦
        quarticDissipativeFlow K₄ K₁ K₀' r 0 (z 0) (z 1)) x₀ =
      EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) := by
  have hev : (fun z : EuclideanSpace ℝ (Fin 2) ↦
      quarticDissipativeFlow K₄ K₁ K₀' r 0 (z 0) (z 1)) =ᶠ[𝓝 x₀]
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) := by
    filter_upwards [(isOpen_quarticStateInputDomain hK₄).mem_nhds ⟨hK₀, hT₀⟩] with z hz
    exact quarticDissipativeFlow_zero hK₄ hz.1 K₁ hz.2
  rw [hev.fderiv_eq]
  exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.fderiv

/-- Initial condition `H(0) = 0` for the second state-input derivative of
`ODE.quarticDissipativeFlow`. -/
theorem fderiv_fderiv_quarticDissipativeFlow_zero {K₄ K₁ K₀' r : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hK₄ : 0 < K₄) (hK₀ : 0 < K₀' + r * x₀ 1)
    (hT₀ : quarticDissipativeNegRoot K₄ K₁ (K₀' + r * x₀ 1) < x₀ 0) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦
        fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦
          quarticDissipativeFlow K₄ K₁ K₀' r 0 (z 0) (z 1)) y) x₀ = 0 := by
  have hev : (fun y : EuclideanSpace ℝ (Fin 2) ↦
      fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦
        quarticDissipativeFlow K₄ K₁ K₀' r 0 (z 0) (z 1)) y) =ᶠ[𝓝 x₀]
      fun _ ↦ EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) := by
    filter_upwards [(isOpen_quarticStateInputDomain hK₄).mem_nhds ⟨hK₀, hT₀⟩] with y hy
    exact fderiv_quarticDissipativeFlow_zero hK₄ hy.1 hy.2
  rw [hev.fderiv_eq, fderiv_const_apply]

/-- **First variational ODE**: along `s ≥ 0`, the state-input Jacobian `J(s)` satisfies
`J'(s) = -(K₁ + 4 K₄ T(s)^3) • J(s) + r • proj₁`. -/
theorem hasDerivAt_fderiv_quarticDissipativeFlow {K₄ K₁ K₀' r s : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hK₄ : 0 < K₄) (hK₀ : 0 < K₀' + r * x₀ 1)
    (hT₀ : quarticDissipativeNegRoot K₄ K₁ (K₀' + r * x₀ 1) < x₀ 0) (hs : 0 ≤ s) :
    HasDerivAt
      (fun t : ℝ ↦ fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦
        quarticDissipativeFlow K₄ K₁ K₀' r t (z 0) (z 1)) x₀)
      (-(K₁ + 4 * K₄ * quarticDissipativeFlow K₄ K₁ K₀' r s (x₀ 0) (x₀ 1) ^ 3) •
          fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦
            quarticDissipativeFlow K₄ K₁ K₀' r s (z 0) (z 1)) x₀ +
        r • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) s := by
  let φ := flowProdMap K₄ K₁ K₀' r
  let J : ℝ → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := fun t ↦
    fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ φ (t, z)) x₀
  have hφ4 : ContDiffAt ℝ 4 φ (s, x₀) :=
    (contDiffAt_flowProdMap hK₄ hK₀ hT₀ hs).of_le (by simp)
  have hev_φ3 : ∀ᶠ q in 𝓝 (s, x₀), ContDiffAt ℝ 3 φ q :=
    (hφ4.of_le (by norm_num) : ContDiffAt ℝ 3 φ (s, x₀)).eventually (by norm_num)
  have hev_slice : ∀ᶠ q : ℝ × EuclideanSpace ℝ (Fin 2) in 𝓝 (s, x₀),
      fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ φ (q.1, z)) q.2 =
        compInrCLM (fderiv ℝ φ q) := by
    filter_upwards [hev_φ3] with q hq
    have hq3 : ContDiffAt ℝ 3 φ q := hq
    have hd : DifferentiableAt ℝ φ q := hq3.differentiableAt (by norm_num)
    exact (hd.hasFDerivAt.comp q.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) q.1 q.2)).fderiv
  have hev_J : J =ᶠ[𝓝 s] fun t : ℝ ↦ compInrCLM (fderiv ℝ φ (t, x₀)) :=
    (continuous_id.prodMk continuous_const : Continuous fun t : ℝ ↦ (t, x₀)).continuousAt.eventually
      hev_slice
  have hJ_comp : HasDerivAt (fun t : ℝ ↦ compInrCLM (fderiv ℝ φ (t, x₀)))
      (compInrCLM (fderiv ℝ (fderiv ℝ φ) (s, x₀) (1, 0))) s := by
    have hD1 : HasDerivAt (fun t : ℝ ↦ fderiv ℝ φ (t, x₀))
        (fderiv ℝ (fderiv ℝ φ) (s, x₀) (1, 0)) s :=
      (hφ4.hasFDerivAt_fderiv (by norm_num)).comp_hasDerivAt s
        ((hasDerivAt_id s).prodMk (hasDerivAt_const s x₀))
    exact compInrCLM.hasFDerivAt.comp_hasDerivAt s hD1
  have hJ_deriv : HasDerivAt J (compInrCLM (fderiv ℝ (fderiv ℝ φ) (s, x₀) (1, 0))) s :=
    hJ_comp.congr_of_eventuallyEq hev_J
  refine hJ_deriv.congr_deriv (ContinuousLinearMap.ext fun v ↦ ?_)
  have hsymm : fderiv ℝ (fderiv ℝ φ) (s, x₀) (1, 0) (0, v) =
      fderiv ℝ (fderiv ℝ φ) (s, x₀) (0, v) (1, 0) :=
    (hφ4.isSymmSndFDerivAt (by norm_num)).eq (1, 0) (0, v)
  have hrhs_eq : (fun y : EuclideanSpace ℝ (Fin 2) ↦ fderiv ℝ φ (s, y) (1, 0)) =ᶠ[𝓝 x₀]
      fun y : EuclideanSpace ℝ (Fin 2) ↦
        -K₄ * φ (s, y) ^ 4 - K₁ * φ (s, y) + (K₀' + r * y 1) :=
    fderiv_flowProdMap_fst_eventuallyEq hK₄ hK₀ hT₀ hs
  have hLHS : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ fderiv ℝ φ (s, y) (1, 0)) x₀ v =
      fderiv ℝ (fderiv ℝ φ) (s, x₀) (0, v) (1, 0) := by
    have hd1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ fderiv ℝ φ (s, y))
        ((fderiv ℝ (fderiv ℝ φ) (s, x₀)).comp
          (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin 2)))) x₀ :=
      (hφ4.hasFDerivAt_fderiv (by norm_num)).comp x₀ (hasFDerivAt_prodMk_right s x₀)
    have hd2 := ((ContinuousLinearMap.apply ℝ ℝ
      ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2)))).hasFDerivAt).comp x₀ hd1
    exact congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ ↦ L v) hd2.fderiv
  have hu : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ φ (s, y)) (J s) x₀ := by
    have hdiff : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ φ (s, z)) x₀ :=
      ((hφ4.differentiableAt (by norm_num)).comp x₀
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) s x₀).differentiableAt)
    exact hdiff.hasFDerivAt
  have hrhs_deriv : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 2) ↦
        -K₄ * φ (s, y) ^ 4 - K₁ * φ (s, y) + (K₀' + r * y 1))
      (-(K₁ + 4 * K₄ * φ (s, x₀) ^ 3) • J s +
        r • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x₀ := by
    have h4 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ -K₄ * φ (s, y) ^ 4)
        ((-4 * K₄ * φ (s, x₀) ^ 3) • J s) x₀ := by
      have hp := (hu.pow 4).const_mul (-K₄)
      refine hp.congr_fderiv ?_
      ext w
      simp only [smul_apply, smul_eq_mul]
      ring
    have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ K₁ * φ (s, y)) (K₁ • J s) x₀ :=
      hu.const_mul K₁
    have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ K₀' + r * y 1)
        (r • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x₀ :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.const_mul r).const_add K₀'
    refine ((h4.sub h1).add h0).congr_fderiv ?_
    ext w
    simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, EuclideanSpace.proj]
    change -4 * K₄ * φ (s, x₀) ^ 3 * J s w - K₁ * J s w + r * w.ofLp 1 =
      -(K₁ + 4 * K₄ * φ (s, x₀) ^ 3) * J s w + r * w.ofLp 1
    ring
  have hcomb : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ fderiv ℝ φ (s, y) (1, 0)) x₀ =
      -(K₁ + 4 * K₄ * φ (s, x₀) ^ 3) • J s + r • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) := by
    rw [hrhs_eq.fderiv_eq, hrhs_deriv.fderiv]
  change compInrCLM (fderiv ℝ (fderiv ℝ φ) (s, x₀) (1, 0)) v = _
  rw [compInrCLM_apply, hsymm, ← hLHS, hcomb]
  rfl

/-- **Second variational ODE**: along `s ≥ 0`, the state-input Hessian `H(s)` satisfies
`H'(s) = -(K₁ + 4 K₄ T(s)^3) • H(s) + (-12 K₄ T(s)^2) • (J s).smulRight (J s)`. -/
theorem hasDerivAt_fderiv_fderiv_quarticDissipativeFlow {K₄ K₁ K₀' r s : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hK₄ : 0 < K₄) (hK₀ : 0 < K₀' + r * x₀ 1)
    (hT₀ : quarticDissipativeNegRoot K₄ K₁ (K₀' + r * x₀ 1) < x₀ 0) (hs : 0 ≤ s) :
    HasDerivAt
      (fun t : ℝ ↦ fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦
        fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦
          quarticDissipativeFlow K₄ K₁ K₀' r t (z 0) (z 1)) y) x₀)
      (-(K₁ + 4 * K₄ * quarticDissipativeFlow K₄ K₁ K₀' r s (x₀ 0) (x₀ 1) ^ 3) •
          fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦
            fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦
              quarticDissipativeFlow K₄ K₁ K₀' r s (z 0) (z 1)) y) x₀ +
        (-12 * K₄ * quarticDissipativeFlow K₄ K₁ K₀' r s (x₀ 0) (x₀ 1) ^ 2) •
          (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦
            quarticDissipativeFlow K₄ K₁ K₀' r s (z 0) (z 1)) x₀).smulRight
            (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦
              quarticDissipativeFlow K₄ K₁ K₀' r s (z 0) (z 1)) x₀)) s := by
  let E := EuclideanSpace ℝ (Fin 2)
  let φ := flowProdMap K₄ K₁ K₀' r
  let G : ℝ × E → E →L[ℝ] ℝ := fun q ↦ fderiv ℝ (fun z : E ↦ φ (q.1, z)) q.2
  let H : ℝ → E →L[ℝ] E →L[ℝ] ℝ := fun t ↦ fderiv ℝ (fun y : E ↦ G (t, y)) x₀
  let J : E → E →L[ℝ] ℝ := fun y ↦ G (s, y)
  have hφ4 : ContDiffAt ℝ 4 φ (s, x₀) :=
    (contDiffAt_flowProdMap hK₄ hK₀ hT₀ hs).of_le (by simp)
  have hev_φ3 : ∀ᶠ q in 𝓝 (s, x₀), ContDiffAt ℝ 3 φ q :=
    (hφ4.of_le (by norm_num) : ContDiffAt ℝ 3 φ (s, x₀)).eventually (by norm_num)
  have hev_slice : ∀ᶠ q : ℝ × E in 𝓝 (s, x₀), G q = compInrCLM (fderiv ℝ φ q) := by
    filter_upwards [hev_φ3] with q hq
    have hq3 : ContDiffAt ℝ 3 φ q := hq
    have hd : DifferentiableAt ℝ φ q := hq3.differentiableAt (by norm_num)
    exact (hd.hasFDerivAt.comp q.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) q.1 q.2)).fderiv
  have hev_Dφ2 : ∀ᶠ q in 𝓝 (s, x₀), ContDiffAt ℝ 2 (fderiv ℝ φ) q :=
    ((hφ4.fderiv_right (m := 3) (by norm_num)).of_le (by norm_num) :
      ContDiffAt ℝ 2 (fderiv ℝ φ) (s, x₀)).eventually (by norm_num)
  have hev_H_val : ∀ᶠ q : ℝ × E in 𝓝 (s, x₀),
      fderiv ℝ (fun y : E ↦ G (q.1, y)) q.2 =
        compInrCLM.comp ((fderiv ℝ (fderiv ℝ φ) q).comp
          (ContinuousLinearMap.inr ℝ ℝ E)) := by
    have hev_near : ∀ᶠ q in 𝓝 (s, x₀), ∀ᶠ p in 𝓝 q, G p = compInrCLM (fderiv ℝ φ p) :=
      eventually_eventually_nhds.mpr hev_slice
    filter_upwards [hev_near, hev_Dφ2] with q hq_eq hq_D2
    have hslice_y : (fun y : E ↦ G (q.1, y)) =ᶠ[𝓝 q.2]
        fun y : E ↦ compInrCLM (fderiv ℝ φ (q.1, y)) :=
      (continuousAt_const.prodMk continuousAt_id).eventually hq_eq
    have hq2 : ContDiffAt ℝ 2 (fderiv ℝ φ) q := hq_D2
    have hd : HasFDerivAt (fun y : E ↦ compInrCLM (fderiv ℝ φ (q.1, y)))
        (compInrCLM.comp ((fderiv ℝ (fderiv ℝ φ) q).comp
          (ContinuousLinearMap.inr ℝ ℝ E))) q.2 :=
      compInrCLM.hasFDerivAt.comp q.2
        ((hq2.differentiableAt (by norm_num)).hasFDerivAt.comp q.2
          (hasFDerivAt_prodMk_right (𝕜 := ℝ) q.1 q.2))
    rw [hslice_y.fderiv_eq, hd.fderiv]
  have hev_H : H =ᶠ[𝓝 s] fun t : ℝ ↦
      compInrCLM.comp ((fderiv ℝ (fderiv ℝ φ) (t, x₀)).comp
        (ContinuousLinearMap.inr ℝ ℝ E)) :=
    (continuous_id.prodMk continuous_const : Continuous fun t : ℝ ↦ (t, x₀)).continuousAt.eventually
      hev_H_val
  let postInr : ((ℝ × E) →L[ℝ] (ℝ × E) →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ E ((ℝ × E) →L[ℝ] ℝ) (E →L[ℝ] ℝ) compInrCLM).comp
      ((ContinuousLinearMap.compL ℝ E (ℝ × E) ((ℝ × E) →L[ℝ] ℝ)).flip
        (ContinuousLinearMap.inr ℝ ℝ E))
  have hD2_cd : ContDiffAt ℝ 2 (fderiv ℝ φ) (s, x₀) :=
    (hφ4.fderiv_right (m := 3) (by norm_num)).of_le (by norm_num)
  have hD2_diff : HasDerivAt (fun t : ℝ ↦ fderiv ℝ (fderiv ℝ φ) (t, x₀))
      (fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) (s, x₀) (1, 0)) s :=
    (hD2_cd.hasFDerivAt_fderiv (by norm_num)).comp_hasDerivAt s
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s x₀))
  have hH_deriv : HasDerivAt H
      (postInr (fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) (s, x₀) (1, 0))) s :=
    (postInr.hasFDerivAt.comp_hasDerivAt s hD2_diff).congr_of_eventuallyEq hev_H
  refine hH_deriv.congr_deriv (ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ ?_)
  have hsymm_top : fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) (s, x₀) (1, 0) (0, v) (0, w) =
      fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) (s, x₀) (0, v) (1, 0) (0, w) :=
    congrArg (fun L ↦ L (0, w)) (hD2_cd.isSymmSndFDerivAt (by norm_num) (1, 0) (0, v))
  have hpost_val : postInr (fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) (s, x₀) (1, 0)) v w =
      fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) (s, x₀) (1, 0) (0, v) (0, w) := rfl
  have hev_g := fderiv_flowProdMap_fst_eventuallyEq hK₄ hK₀ hT₀ hs
  have hev_y_φ3 : ∀ᶠ y : E in 𝓝 x₀, ContDiffAt ℝ 3 φ (s, y) :=
    (continuousAt_const.prodMk continuousAt_id).eventually hev_φ3
  have hev_deriv_comm : (fun y : E ↦ fderiv ℝ (fderiv ℝ φ) (s, y) (1, 0) (0, w)) =ᶠ[𝓝 x₀]
      fun y : E ↦
        -(K₁ + 4 * K₄ * φ (s, y) ^ 3) * (G (s, y) w) + r * w 1 := by
    have hev_near_g : ∀ᶠ y in 𝓝 x₀, ∀ᶠ z in 𝓝 y,
        fderiv ℝ φ (s, z) (1, 0) =
          -K₄ * φ (s, z) ^ 4 - K₁ * φ (s, z) + (K₀' + r * z 1) :=
      eventually_eventually_nhds.mpr hev_g
    filter_upwards [hev_near_g, hev_y_φ3] with y hy_g hy_φ3
    have hy3 : ContDiffAt ℝ 3 φ (s, y) := hy_φ3
    have hsymm_y : fderiv ℝ (fderiv ℝ φ) (s, y) (1, 0) (0, w) =
        fderiv ℝ (fderiv ℝ φ) (s, y) (0, w) (1, 0) :=
      (hy3.isSymmSndFDerivAt (by norm_num)).eq (1, 0) (0, w)
    have hDφ_y : ContDiffAt ℝ 2 (fderiv ℝ φ) (s, y) := hy3.fderiv_right (m := 2) (by norm_num)
    have hd_y_step : HasFDerivAt (fun z : E ↦ fderiv ℝ φ (s, z))
        ((fderiv ℝ (fderiv ℝ φ) (s, y)).comp (ContinuousLinearMap.inr ℝ ℝ E)) y :=
      (hy3.hasFDerivAt_fderiv (by norm_num)).comp y (hasFDerivAt_prodMk_right (𝕜 := ℝ) s y)
    have hd_y : HasFDerivAt (fun z : E ↦ fderiv ℝ φ (s, z) (1, 0))
        ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : E))).comp
          ((fderiv ℝ (fderiv ℝ φ) (s, y)).comp (ContinuousLinearMap.inr ℝ ℝ E))) y :=
      (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : E))).hasFDerivAt.comp y hd_y_step
    have hLHS_y : fderiv ℝ (fderiv ℝ φ) (s, y) (1, 0) (0, w) =
        fderiv ℝ (fun z : E ↦ fderiv ℝ φ (s, z) (1, 0)) y w := by
      rw [hsymm_y]
      exact (congrArg (fun L : E →L[ℝ] ℝ ↦ L w) hd_y.fderiv).symm
    have hu_y : HasFDerivAt (fun z : E ↦ φ (s, z)) (G (s, y)) y :=
      ((hy3.differentiableAt (by norm_num)).comp y
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) s y).differentiableAt).hasFDerivAt
    have hrhs_y : HasFDerivAt
        (fun z : E ↦ -K₄ * φ (s, z) ^ 4 - K₁ * φ (s, z) + (K₀' + r * z 1))
        (-(K₁ + 4 * K₄ * φ (s, y) ^ 3) • G (s, y) +
          r • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) y := by
      have h4 : HasFDerivAt (fun z : E ↦ -K₄ * φ (s, z) ^ 4)
          ((-4 * K₄ * φ (s, y) ^ 3) • G (s, y)) y := by
        refine ((hu_y.pow 4).const_mul (-K₄)).congr_fderiv ?_
        ext u
        simp only [smul_apply, smul_eq_mul]
        ring
      have h1 : HasFDerivAt (fun z : E ↦ K₁ * φ (s, z)) (K₁ • G (s, y)) y :=
        hu_y.const_mul K₁
      have h0 : HasFDerivAt (fun z : E ↦ K₀' + r * z 1)
          (r • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) y :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.const_mul r).const_add K₀'
      refine ((h4.sub h1).add h0).congr_fderiv ?_
      ext u
      simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, EuclideanSpace.proj]
      change -4 * K₄ * φ (s, y) ^ 3 * G (s, y) u - K₁ * G (s, y) u + r * u.ofLp 1 =
        -(K₁ + 4 * K₄ * φ (s, y) ^ 3) * G (s, y) u + r * u.ofLp 1
      ring
    have hy_g_eq : (fun z : E ↦ fderiv ℝ φ (s, z) (1, 0)) =ᶠ[𝓝 y]
        fun z : E ↦ -K₄ * φ (s, z) ^ 4 - K₁ * φ (s, z) + (K₀' + r * z 1) := hy_g
    rw [hLHS_y, hy_g_eq.fderiv_eq, hrhs_y.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, EuclideanSpace.proj]
    rfl
  have hLHS_fderiv : HasFDerivAt
      (fun y : E ↦ fderiv ℝ (fderiv ℝ φ) (s, y) (1, 0) (0, w))
      ((((ContinuousLinearMap.apply ℝ ℝ (0, w)).comp
        (ContinuousLinearMap.apply ℝ ((ℝ × E) →L[ℝ] ℝ) ((1 : ℝ), (0 : E)))).comp
          (fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) (s, x₀))).comp
            (ContinuousLinearMap.inr ℝ ℝ E)) x₀ :=
    ((ContinuousLinearMap.apply ℝ ℝ (0, w)).comp
      (ContinuousLinearMap.apply ℝ ((ℝ × E) →L[ℝ] ℝ) ((1 : ℝ), (0 : E)))).hasFDerivAt.comp x₀
        ((hD2_cd.hasFDerivAt_fderiv (by norm_num)).comp x₀
          (hasFDerivAt_prodMk_right (𝕜 := ℝ) s x₀))
  have hslice_cd : ContDiffAt ℝ 4 (fun z : E ↦ φ (s, z)) x₀ :=
    hφ4.comp x₀ (contDiffAt_const.prodMk contDiffAt_id)
  have hu0 : HasFDerivAt (fun y : E ↦ φ (s, y)) (J x₀) x₀ :=
    (hslice_cd.differentiableAt (by norm_num)).hasFDerivAt
  have hG0 : HasFDerivAt (fun y : E ↦ G (s, y)) (H s) x₀ :=
    hslice_cd.hasFDerivAt_fderiv (by norm_num)
  have hGw : HasFDerivAt (fun y : E ↦ G (s, y) w)
      ((ContinuousLinearMap.apply ℝ ℝ w).comp (H s)) x₀ :=
    (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp x₀ hG0
  have ha_deriv : HasFDerivAt (fun y : E ↦ -(K₁ + 4 * K₄ * φ (s, y) ^ 3))
      ((-12 * K₄ * φ (s, x₀) ^ 2) • J x₀) x₀ := by
    have hp := (((hu0.pow 3).const_mul (4 * K₄)).const_add K₁).neg
    refine hp.congr_fderiv ?_
    ext u
    simp only [neg_apply, smul_apply, smul_eq_mul]
    ring
  have hRHS_fderiv : HasFDerivAt
      (fun y : E ↦ -(K₁ + 4 * K₄ * φ (s, y) ^ 3) * (G (s, y) w) + r * w 1)
      (((-(K₁ + 4 * K₄ * φ (s, x₀) ^ 3)) • ((ContinuousLinearMap.apply ℝ ℝ w).comp (H s))) +
        (J x₀ w) • ((-12 * K₄ * φ (s, x₀) ^ 2) • J x₀)) x₀ :=
    (ha_deriv.mul hGw).add_const (r * w 1)
  have heq_fderiv := (hLHS_fderiv.congr_of_eventuallyEq hev_deriv_comm.symm).unique hRHS_fderiv
  have hv_eq := congrArg (fun L : E →L[ℝ] ℝ ↦ L v) heq_fderiv
  rw [hpost_val, hsymm_top]
  change fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) (s, x₀) (0, v) (1, 0) (0, w) = _
  have hLHS_v : (((((ContinuousLinearMap.apply ℝ ℝ (0, w)).comp
      (ContinuousLinearMap.apply ℝ ((ℝ × E) →L[ℝ] ℝ) ((1 : ℝ), (0 : E)))).comp
        (fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) (s, x₀))).comp
          (ContinuousLinearMap.inr ℝ ℝ E)) v) =
      fderiv ℝ (fderiv ℝ (fderiv ℝ φ)) (s, x₀) (0, v) (1, 0) (0, w) := rfl
  rw [← hLHS_v, hv_eq]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  change -(K₁ + 4 * K₄ * φ (s, x₀) ^ 3) * H s v w +
      J x₀ w * (-12 * K₄ * φ (s, x₀) ^ 2 * J x₀ v) =
    -(K₁ + 4 * K₄ * φ (s, x₀) ^ 3) * H s v w +
      (-12 * K₄ * φ (s, x₀) ^ 2) * (J x₀ v * J x₀ w)
  ring

/-- Initial state derivative `J₁(0) = 1`. -/
theorem fderiv_quarticDissipativeFlow_zero_single_zero {K₄ K₁ K₀' r : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hK₄ : 0 < K₄) (hK₀ : 0 < K₀' + r * x₀ 1)
    (hT₀ : quarticDissipativeNegRoot K₄ K₁ (K₀' + r * x₀ 1) < x₀ 0) :
    fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦
        quarticDissipativeFlow K₄ K₁ K₀' r 0 (z 0) (z 1)) x₀
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = 1 := by
  rw [fderiv_quarticDissipativeFlow_zero hK₄ hK₀ hT₀]
  simp

/-- Initial input derivative `J₂(0) = 0`. -/
theorem fderiv_quarticDissipativeFlow_zero_single_one {K₄ K₁ K₀' r : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hK₄ : 0 < K₄) (hK₀ : 0 < K₀' + r * x₀ 1)
    (hT₀ : quarticDissipativeNegRoot K₄ K₁ (K₀' + r * x₀ 1) < x₀ 0) :
    fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦
        quarticDissipativeFlow K₄ K₁ K₀' r 0 (z 0) (z 1)) x₀
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) = 0 := by
  rw [fderiv_quarticDissipativeFlow_zero hK₄ hK₀ hT₀]
  simp

/-- Scalar variational ODE for the state sensitivity `J₁(s) = ∂_{T₀} T(s)`. -/
theorem hasDerivAt_fderiv_quarticDissipativeFlow_single_zero {K₄ K₁ K₀' r s : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hK₄ : 0 < K₄) (hK₀ : 0 < K₀' + r * x₀ 1)
    (hT₀ : quarticDissipativeNegRoot K₄ K₁ (K₀' + r * x₀ 1) < x₀ 0) (hs : 0 ≤ s) :
    HasDerivAt
      (fun t : ℝ ↦ fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦
        quarticDissipativeFlow K₄ K₁ K₀' r t (z 0) (z 1)) x₀
          (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)))
      (-(K₁ + 4 * K₄ * quarticDissipativeFlow K₄ K₁ K₀' r s (x₀ 0) (x₀ 1) ^ 3) *
        fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦
          quarticDissipativeFlow K₄ K₁ K₀' r s (z 0) (z 1)) x₀
            (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) s := by
  have h := (ContinuousLinearMap.apply ℝ ℝ
    (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).hasFDerivAt.comp_hasDerivAt s
    (hasDerivAt_fderiv_quarticDissipativeFlow hK₄ hK₀ hT₀ hs)
  refine h.congr_deriv ?_
  simp [smul_eq_mul]

/-- Scalar variational ODE for the input sensitivity `J₂(s) = ∂_{ι} T(s)`. -/
theorem hasDerivAt_fderiv_quarticDissipativeFlow_single_one {K₄ K₁ K₀' r s : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hK₄ : 0 < K₄) (hK₀ : 0 < K₀' + r * x₀ 1)
    (hT₀ : quarticDissipativeNegRoot K₄ K₁ (K₀' + r * x₀ 1) < x₀ 0) (hs : 0 ≤ s) :
    HasDerivAt
      (fun t : ℝ ↦ fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦
        quarticDissipativeFlow K₄ K₁ K₀' r t (z 0) (z 1)) x₀
          (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
      (-(K₁ + 4 * K₄ * quarticDissipativeFlow K₄ K₁ K₀' r s (x₀ 0) (x₀ 1) ^ 3) *
        fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦
          quarticDissipativeFlow K₄ K₁ K₀' r s (z 0) (z 1)) x₀
            (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) + r) s := by
  have h := (ContinuousLinearMap.apply ℝ ℝ
    (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).hasFDerivAt.comp_hasDerivAt s
    (hasDerivAt_fderiv_quarticDissipativeFlow hK₄ hK₀ hT₀ hs)
  refine h.congr_deriv ?_
  simp [smul_eq_mul]

end VariationalEquations

end ODE

end
