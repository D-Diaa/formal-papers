module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Count
public import TauCeti.MeasureTheory.Function.L1Space.Integrable
public import TauCeti.MeasureTheory.Function.Lp.AbsolutelyContinuous

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear Fisher Markets and Eisenberg–Gale Convex Duality

This module develops foundational theory for both continuum (limit) and finite linear Fisher
markets alongside the Eisenberg–Gale convex dual program and Nash social welfare under standard
Lean axioms.

## Main declarations

- **Eisenberg–Gale dual & Nash social welfare**: `GameTheory.egBidMax`,
  `GameTheory.nashSocialWelfare`, `GameTheory.egDualIntegrand`, `GameTheory.egDualObj`,
  `GameTheory.egFiniteDualObj`, convexity and strict convexity on `{β | ∀ i, 0 < β i}`.
- **Continuum (limit) & finite Fisher markets**: `GameTheory.fisherUtility`,
  `GameTheory.fisherCost`, `GameTheory.InFisherDemandSet`, `GameTheory.IsLimitFisherEquilibrium`,
  `GameTheory.finiteFisherUtility`, `GameTheory.finiteFisherCost`,
  `GameTheory.InFiniteFisherDemand`, `GameTheory.IsFiniteFisherEquilibrium`, welfare, fairness,
  scaling, KKT/dual optimality, box bounds, and `Fin 2` witnesses.
-/

public section

open MeasureTheory

namespace GameTheory

/-! ### 1. Eisenberg–Gale Dual Objective and Nash Social Welfare -/

section EisenbergGale

private lemma convex_posOrthant (ι : Type*) :
    Convex ℝ {β : ι → ℝ | ∀ i, 0 < β i} := by
  intro x hx y hy a b ha hb hab i
  rcases eq_or_lt_of_le ha with rfl | ha'
  · rw [zero_add] at hab; subst hab; simpa using hy i
  · simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
      add_pos_of_pos_of_nonneg (mul_pos ha' (hx i)) (mul_nonneg hb (hy i).le)

/-- Pointwise Eisenberg–Gale maximum scaled bid `max_{i ∈ ι} β i * v i`. -/
noncomputable def egBidMax {ι : Type*} [Fintype ι] [Nonempty ι] (β v : ι → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ β i * v i)

/-- Unapplied definitional equality for `GameTheory.egBidMax`. -/
theorem egBidMax_def {ι : Type*} [Fintype ι] [Nonempty ι] : (egBidMax (ι := ι)) =
    fun β v ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ β i * v i) := by rfl

/-- Evaluation formula for `GameTheory.egBidMax`. -/
@[simp] theorem egBidMax_apply {ι : Type*} [Fintype ι] [Nonempty ι] (β v : ι → ℝ) :
    egBidMax β v = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ β i * v i) := by rfl

/-- Every buyer's weighted valuation `β i * v i` is bounded above by `egBidMax β v`. -/
theorem le_egBidMax {ι : Type*} [Fintype ι] [Nonempty ι] (β v : ι → ℝ) (i : ι) :
    β i * v i ≤ egBidMax β v :=
  Finset.le_sup' (fun j ↦ β j * v j) (Finset.mem_univ i)

/-- Upper-bound characterization of `egBidMax β v`. -/
theorem egBidMax_le_iff {ι : Type*} [Fintype ι] [Nonempty ι] {β v : ι → ℝ} {r : ℝ} :
    egBidMax β v ≤ r ↔ ∀ i, β i * v i ≤ r := by
  simp only [egBidMax_apply, Finset.sup'_le_iff, Finset.mem_univ, forall_const]

/-- Some buyer attains `egBidMax β v`. -/
theorem exists_eq_egBidMax {ι : Type*} [Fintype ι] [Nonempty ι] (β v : ι → ℝ) :
    ∃ i, β i * v i = egBidMax β v := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j ↦ β j * v j)
  exact ⟨i, hi.symm⟩

/-- Nonnegativity of `egBidMax β v` when all `β i` and `v i` are nonnegative. -/
theorem egBidMax_nonneg {ι : Type*} [Fintype ι] [Nonempty ι] {β v : ι → ℝ}
    (hβ : ∀ i, 0 ≤ β i) (hv : ∀ i, 0 ≤ v i) : 0 ≤ egBidMax β v := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact (mul_nonneg (hβ i) (hv i)).trans (le_egBidMax β v i)

/-- Positive homogeneity of `egBidMax` in `β` for nonnegative scalars `c ≥ 0`. -/
theorem egBidMax_smul_of_nonneg {ι : Type*} [Fintype ι] [Nonempty ι] {c : ℝ} (hc : 0 ≤ c)
    (β v : ι → ℝ) : egBidMax (c • β) v = c * egBidMax β v := by
  apply le_antisymm
  · rw [egBidMax_le_iff]; intro i
    simpa [Pi.smul_apply, smul_eq_mul, mul_assoc] using
      mul_le_mul_of_nonneg_left (le_egBidMax β v i) hc
  · obtain ⟨i, hi⟩ := exists_eq_egBidMax β v
    rw [← hi, ← mul_assoc]; exact le_egBidMax (c • β) v i

/-- Subadditivity of `egBidMax` in `β`. -/
theorem egBidMax_add_le {ι : Type*} [Fintype ι] [Nonempty ι] (β₁ β₂ v : ι → ℝ) :
    egBidMax (β₁ + β₂) v ≤ egBidMax β₁ v + egBidMax β₂ v := by
  rw [egBidMax_le_iff]; intro i
  calc (β₁ + β₂) i * v i = β₁ i * v i + β₂ i * v i := by rw [Pi.add_apply, add_mul]
    _ ≤ egBidMax β₁ v + egBidMax β₂ v := add_le_add (le_egBidMax β₁ v i) (le_egBidMax β₂ v i)

/-- Convexity of `β ↦ egBidMax β v` on `Set.univ`. -/
theorem convexOn_egBidMax {ι : Type*} [Fintype ι] [Nonempty ι] (v : ι → ℝ) :
    ConvexOn ℝ Set.univ (fun β ↦ egBidMax β v) := by
  refine ⟨convex_univ, fun β₁ _ β₂ _ a b ha hb _ ↦ ?_⟩
  calc egBidMax (a • β₁ + b • β₂) v ≤ egBidMax (a • β₁) v + egBidMax (b • β₂) v :=
        egBidMax_add_le _ _ _
    _ = a * egBidMax β₁ v + b * egBidMax β₂ v := by
        rw [egBidMax_smul_of_nonneg ha, egBidMax_smul_of_nonneg hb]

/-- Weighted Nash social welfare `∑ i, b i * Real.log (u i)`. -/
noncomputable def nashSocialWelfare {ι : Type*} [Fintype ι] (b u : ι → ℝ) : ℝ :=
  ∑ i, b i * Real.log (u i)

/-- Unapplied definitional equality for `GameTheory.nashSocialWelfare`. -/
theorem nashSocialWelfare_def {ι : Type*} [Fintype ι] :
    (nashSocialWelfare (ι := ι)) = fun b u ↦ ∑ i, b i * Real.log (u i) := by rfl

/-- Evaluation formula for `GameTheory.nashSocialWelfare`. -/
@[simp] theorem nashSocialWelfare_apply {ι : Type*} [Fintype ι] (b u : ι → ℝ) :
    nashSocialWelfare b u = ∑ i, b i * Real.log (u i) := by rfl

private lemma sum_mul_log_combo {ι : Type*} [Fintype ι] (b x y : ι → ℝ) (a c : ℝ) :
    ∑ i, b i * (a * Real.log (x i) + c * Real.log (y i)) =
      a * ∑ i, b i * Real.log (x i) + c * ∑ i, b i * Real.log (y i) := by
  simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Convexity of `-nashSocialWelfare b` on `{β | ∀ i, 0 < β i}` when `∀ i, 0 ≤ b i`. -/
theorem convexOn_neg_nashSocialWelfare {ι : Type*} [Fintype ι] {b : ι → ℝ}
    (hb : ∀ i, 0 ≤ b i) :
    ConvexOn ℝ {β : ι → ℝ | ∀ i, 0 < β i} (fun β ↦ -nashSocialWelfare b β) := by
  refine ⟨convex_posOrthant ι, fun β₁ h₁ β₂ h₂ a c ha hc hac ↦ ?_⟩
  have hsum : ∑ i, b i * (a * Real.log (β₁ i) + c * Real.log (β₂ i)) ≤
      ∑ i, b i * Real.log (a * β₁ i + c * β₂ i) :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
      (strictConcaveOn_log_Ioi.concaveOn.2 (h₁ i) (h₂ i) ha hc hac) (hb i)
  simp only [nashSocialWelfare_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linarith [sum_mul_log_combo b β₁ β₂ a c]

/-- Strict convexity of `-nashSocialWelfare b` on `{β | ∀ i, 0 < β i}` when `∀ i, 0 < b i`. -/
theorem strictConvexOn_neg_nashSocialWelfare {ι : Type*} [Fintype ι] {b : ι → ℝ}
    (hb : ∀ i, 0 < b i) :
    StrictConvexOn ℝ {β : ι → ℝ | ∀ i, 0 < β i} (fun β ↦ -nashSocialWelfare b β) := by
  refine ⟨convex_posOrthant ι, fun β₁ h₁ β₂ h₂ hne a c ha hc hac ↦ ?_⟩
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne
  have hsum : ∑ i, b i * (a * Real.log (β₁ i) + c * Real.log (β₂ i)) <
      ∑ i, b i * Real.log (a * β₁ i + c * β₂ i) :=
    Finset.sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_left
      (strictConcaveOn_log_Ioi.concaveOn.2 (h₁ i) (h₂ i) ha.le hc.le hac) (hb i).le)
      ⟨i₀, Finset.mem_univ i₀, mul_lt_mul_of_pos_left
        (strictConcaveOn_log_Ioi.2 (h₁ i₀) (h₂ i₀) hi₀ ha hc hac) (hb i₀)⟩
  simp only [nashSocialWelfare_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linarith [sum_mul_log_combo b β₁ β₂ a c]

/-- Pointwise Eisenberg–Gale dual integrand `egBidMax β v - ∑ i, b i * Real.log (β i)`. -/
noncomputable def egDualIntegrand {ι : Type*} [Fintype ι] [Nonempty ι]
    (b v β : ι → ℝ) : ℝ :=
  egBidMax β v - ∑ i, b i * Real.log (β i)

/-- Unapplied definitional equality for `GameTheory.egDualIntegrand`. -/
theorem egDualIntegrand_def {ι : Type*} [Fintype ι] [Nonempty ι] :
    (egDualIntegrand (ι := ι)) =
      fun b v β ↦ egBidMax β v - ∑ i, b i * Real.log (β i) := by rfl

/-- Evaluation formula for `GameTheory.egDualIntegrand`. -/
@[simp] theorem egDualIntegrand_apply {ι : Type*} [Fintype ι] [Nonempty ι] (b v β : ι → ℝ) :
    egDualIntegrand b v β = egBidMax β v - ∑ i, b i * Real.log (β i) := by rfl

/-- Convexity of `egDualIntegrand b v` on `{β | ∀ i, 0 < β i}` when `∀ i, 0 ≤ b i`. -/
theorem convexOn_egDualIntegrand {ι : Type*} [Fintype ι] [Nonempty ι] {b : ι → ℝ}
    (hb : ∀ i, 0 ≤ b i) (v : ι → ℝ) :
    ConvexOn ℝ {β : ι → ℝ | ∀ i, 0 < β i} (egDualIntegrand b v) := by
  rw [show egDualIntegrand b v = (fun β ↦ egBidMax β v) + (fun β ↦ -nashSocialWelfare b β) from
    funext fun _ ↦ sub_eq_add_neg ..]
  exact ((convexOn_egBidMax v).subset (Set.subset_univ _) (convex_posOrthant ι)).add
    (convexOn_neg_nashSocialWelfare hb)

/-- Strict convexity of `egDualIntegrand b v` on `{β | ∀ i, 0 < β i}` when `∀ i, 0 < b i`. -/
theorem strictConvexOn_egDualIntegrand {ι : Type*} [Fintype ι] [Nonempty ι] {b : ι → ℝ}
    (hb : ∀ i, 0 < b i) (v : ι → ℝ) :
    StrictConvexOn ℝ {β : ι → ℝ | ∀ i, 0 < β i} (egDualIntegrand b v) := by
  rw [show egDualIntegrand b v = (fun β ↦ egBidMax β v) + (fun β ↦ -nashSocialWelfare b β) from
    funext fun _ ↦ sub_eq_add_neg ..]
  exact ((convexOn_egBidMax v).subset (Set.subset_univ _)
    (convex_posOrthant ι)).add_strictConvexOn (strictConvexOn_neg_nashSocialWelfare hb)

/-- Continuum Eisenberg–Gale dual objective
`(∫ θ, egBidMax β (fun i ↦ v i θ) ∂μ) - ∑ i, b i * Real.log (β i)`. -/
noncomputable def egDualObj {ι Θ : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Θ]
    (μ : Measure Θ) (b : ι → ℝ) (v : ι → Θ → ℝ) (β : ι → ℝ) : ℝ :=
  (∫ θ, egBidMax β (fun i ↦ v i θ) ∂μ) - ∑ i, b i * Real.log (β i)

/-- Unapplied definitional equality for `GameTheory.egDualObj`. -/
theorem egDualObj_def {ι Θ : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Θ]
    (μ : Measure Θ) : (egDualObj (ι := ι) μ) =
      fun b v β ↦ (∫ θ, egBidMax β (fun i ↦ v i θ) ∂μ) - ∑ i, b i * Real.log (β i) := by rfl

/-- Evaluation formula for `GameTheory.egDualObj`. -/
@[simp] theorem egDualObj_apply {ι Θ : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Θ]
    (μ : Measure Θ) (b : ι → ℝ) (v : ι → Θ → ℝ) (β : ι → ℝ) :
    egDualObj μ b v β = (∫ θ, egBidMax β (fun i ↦ v i θ) ∂μ) - ∑ i, b i * Real.log (β i) := by
  rfl

/-- Integrability of `θ ↦ egBidMax β (fun i ↦ v i θ)` whenever each `v i` is integrable. -/
theorem integrable_egBidMax {ι Θ : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Θ]
    {μ : Measure Θ} {v : ι → Θ → ℝ} (hv : ∀ i, Integrable (v i) μ) (β : ι → ℝ) :
    Integrable (fun θ ↦ egBidMax β (fun i ↦ v i θ)) μ := by
  simpa only [egBidMax_apply] using
    MeasureTheory.integrable_finset_sup' Finset.univ_nonempty fun i _ ↦ (hv i).const_mul (β i)

/-- Convexity of `β ↦ ∫ θ, egBidMax β (fun i ↦ v i θ) ∂μ` for integrable valuations. -/
theorem convexOn_integral_egBidMax {ι Θ : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Θ]
    {μ : Measure Θ} {v : ι → Θ → ℝ} (hv : ∀ i, Integrable (v i) μ) :
    ConvexOn ℝ Set.univ (fun β ↦ ∫ θ, egBidMax β (fun i ↦ v i θ) ∂μ) := by
  refine ⟨convex_univ, fun β₁ _ β₂ _ a b ha hb hab ↦ ?_⟩
  have hpt : ∀ θ, egBidMax (a • β₁ + b • β₂) (fun i ↦ v i θ) ≤
      a * egBidMax β₁ (fun i ↦ v i θ) + b * egBidMax β₂ (fun i ↦ v i θ) := fun θ ↦
    (convexOn_egBidMax (fun i ↦ v i θ)).2 (Set.mem_univ β₁) (Set.mem_univ β₂) ha hb hab
  calc ∫ θ, egBidMax (a • β₁ + b • β₂) (fun i ↦ v i θ) ∂μ
      ≤ ∫ θ, (a * egBidMax β₁ (fun i ↦ v i θ) + b * egBidMax β₂ (fun i ↦ v i θ)) ∂μ :=
        integral_mono (integrable_egBidMax hv _)
          (((integrable_egBidMax hv β₁).const_mul a).fun_add
            ((integrable_egBidMax hv β₂).const_mul b)) hpt
    _ = a * (∫ θ, egBidMax β₁ (fun i ↦ v i θ) ∂μ) +
          b * (∫ θ, egBidMax β₂ (fun i ↦ v i θ) ∂μ) := by
        rw [integral_add ((integrable_egBidMax hv β₁).const_mul a)
          ((integrable_egBidMax hv β₂).const_mul b), integral_const_mul, integral_const_mul]

/-- Convexity of `egDualObj μ b v` on `{β | ∀ i, 0 < β i}` for nonnegative budgets and
integrable valuations. -/
theorem convexOn_egDualObj {ι Θ : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Θ]
    {μ : Measure Θ} {b : ι → ℝ} (hb : ∀ i, 0 ≤ b i) {v : ι → Θ → ℝ}
    (hv : ∀ i, Integrable (v i) μ) :
    ConvexOn ℝ {β : ι → ℝ | ∀ i, 0 < β i} (egDualObj μ b v) := by
  rw [show egDualObj μ b v =
      (fun β ↦ ∫ θ, egBidMax β (fun i ↦ v i θ) ∂μ) + (fun β ↦ -nashSocialWelfare b β) from
    funext fun _ ↦ sub_eq_add_neg ..]
  exact ((convexOn_integral_egBidMax hv).subset (Set.subset_univ _) (convex_posOrthant ι)).add
    (convexOn_neg_nashSocialWelfare hb)

/-- Strict convexity of `egDualObj μ b v` on `{β | ∀ i, 0 < β i}` for strictly positive budgets
and integrable valuations. -/
theorem strictConvexOn_egDualObj {ι Θ : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Θ]
    {μ : Measure Θ} {b : ι → ℝ} (hb : ∀ i, 0 < b i) {v : ι → Θ → ℝ}
    (hv : ∀ i, Integrable (v i) μ) :
    StrictConvexOn ℝ {β : ι → ℝ | ∀ i, 0 < β i} (egDualObj μ b v) := by
  rw [show egDualObj μ b v =
      (fun β ↦ ∫ θ, egBidMax β (fun i ↦ v i θ) ∂μ) + (fun β ↦ -nashSocialWelfare b β) from
    funext fun _ ↦ sub_eq_add_neg ..]
  exact ((convexOn_integral_egBidMax hv).subset (Set.subset_univ _)
    (convex_posOrthant ι)).add_strictConvexOn (strictConvexOn_neg_nashSocialWelfare hb)

/-- Finite Eisenberg–Gale dual objective
`σ * (∑ τ, egBidMax β (fun i ↦ v i τ)) - ∑ i, b i * Real.log (β i)`. -/
noncomputable def egFiniteDualObj {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ] (σ : ℝ)
    (b : ι → ℝ) (v : ι → κ → ℝ) (β : ι → ℝ) : ℝ :=
  σ * (∑ τ, egBidMax β (fun i ↦ v i τ)) - ∑ i, b i * Real.log (β i)

/-- Unapplied definitional equality for `GameTheory.egFiniteDualObj`. -/
theorem egFiniteDualObj_def {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ] (σ : ℝ) :
    (egFiniteDualObj (ι := ι) (κ := κ) σ) =
      fun b v β ↦ σ * (∑ τ, egBidMax β (fun i ↦ v i τ)) - ∑ i, b i * Real.log (β i) := by rfl

/-- Evaluation formula for `GameTheory.egFiniteDualObj`. -/
@[simp] theorem egFiniteDualObj_apply {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ] (σ : ℝ)
    (b : ι → ℝ) (v : ι → κ → ℝ) (β : ι → ℝ) : egFiniteDualObj σ b v β =
      σ * (∑ τ, egBidMax β (fun i ↦ v i τ)) - ∑ i, b i * Real.log (β i) := by rfl

private theorem convexOn_smul_sum_egBidMax {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    {σ : ℝ} (hσ : 0 ≤ σ) (v : ι → κ → ℝ) :
    ConvexOn ℝ Set.univ (fun β ↦ σ * ∑ τ, egBidMax β (fun i ↦ v i τ)) := by
  refine ⟨convex_univ, fun β₁ _ β₂ _ a b ha hb hab ↦ ?_⟩
  have hsum : ∑ τ, egBidMax (a • β₁ + b • β₂) (fun i ↦ v i τ) ≤
      a * ∑ τ, egBidMax β₁ (fun i ↦ v i τ) + b * ∑ τ, egBidMax β₂ (fun i ↦ v i τ) := by
    calc ∑ τ, egBidMax (a • β₁ + b • β₂) (fun i ↦ v i τ)
        ≤ ∑ τ, (a * egBidMax β₁ (fun i ↦ v i τ) + b * egBidMax β₂ (fun i ↦ v i τ)) :=
          Finset.sum_le_sum fun τ _ ↦ (convexOn_egBidMax (fun i ↦ v i τ)).2
            (Set.mem_univ β₁) (Set.mem_univ β₂) ha hb hab
      _ = a * ∑ τ, egBidMax β₁ (fun i ↦ v i τ) + b * ∑ τ, egBidMax β₂ (fun i ↦ v i τ) := by
          simp_rw [Finset.sum_add_distrib, Finset.mul_sum]
  calc σ * ∑ τ, egBidMax (a • β₁ + b • β₂) (fun i ↦ v i τ)
      ≤ σ * (a * ∑ τ, egBidMax β₁ (fun i ↦ v i τ) +
          b * ∑ τ, egBidMax β₂ (fun i ↦ v i τ)) := mul_le_mul_of_nonneg_left hsum hσ
    _ = a * (σ * ∑ τ, egBidMax β₁ (fun i ↦ v i τ)) +
          b * (σ * ∑ τ, egBidMax β₂ (fun i ↦ v i τ)) := by ring

/-- Convexity of `egFiniteDualObj σ b v` on `{β | ∀ i, 0 < β i}` for `0 ≤ σ` and nonnegative
budgets. -/
theorem convexOn_egFiniteDualObj {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    {σ : ℝ} (hσ : 0 ≤ σ) {b : ι → ℝ} (hb : ∀ i, 0 ≤ b i) (v : ι → κ → ℝ) :
    ConvexOn ℝ {β : ι → ℝ | ∀ i, 0 < β i} (egFiniteDualObj σ b v) := by
  rw [show egFiniteDualObj σ b v =
      (fun β ↦ σ * ∑ τ, egBidMax β (fun i ↦ v i τ)) + (fun β ↦ -nashSocialWelfare b β) from
    funext fun _ ↦ sub_eq_add_neg ..]
  exact ((convexOn_smul_sum_egBidMax hσ v).subset (Set.subset_univ _)
    (convex_posOrthant ι)).add (convexOn_neg_nashSocialWelfare hb)

/-- Strict convexity of `egFiniteDualObj σ b v` on `{β | ∀ i, 0 < β i}` for `0 ≤ σ` and
strictly positive budgets. -/
theorem strictConvexOn_egFiniteDualObj {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    {σ : ℝ} (hσ : 0 ≤ σ) {b : ι → ℝ} (hb : ∀ i, 0 < b i) (v : ι → κ → ℝ) :
    StrictConvexOn ℝ {β : ι → ℝ | ∀ i, 0 < β i} (egFiniteDualObj σ b v) := by
  rw [show egFiniteDualObj σ b v =
      (fun β ↦ σ * ∑ τ, egBidMax β (fun i ↦ v i τ)) + (fun β ↦ -nashSocialWelfare b β) from
    funext fun _ ↦ sub_eq_add_neg ..]
  exact ((convexOn_smul_sum_egBidMax hσ v).subset (Set.subset_univ _)
    (convex_posOrthant ι)).add_strictConvexOn (strictConvexOn_neg_nashSocialWelfare hb)

end EisenbergGale

/-! ### 2. Continuum (Limit) Linear Fisher Market -/

section LimitFisherMarket

/-- Continuum linear buyer utility `∫ θ, v_i θ * x_i θ ∂μ`. -/
noncomputable def fisherUtility {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (v_i x_i : Θ → ℝ) : ℝ :=
  ∫ θ, v_i θ * x_i θ ∂μ

/-- Unapplied definitional equality for `GameTheory.fisherUtility`. -/
theorem fisherUtility_def {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ) :
    fisherUtility μ = fun v_i x_i ↦ ∫ θ, v_i θ * x_i θ ∂μ := by rfl

/-- Evaluation formula for `GameTheory.fisherUtility`. -/
@[simp] theorem fisherUtility_apply {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (v_i x_i : Θ → ℝ) : fisherUtility μ v_i x_i = ∫ θ, v_i θ * x_i θ ∂μ := by rfl

/-- Continuum linear bundle cost `∫ θ, p θ * x_i θ ∂μ`. -/
noncomputable def fisherCost {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (p x_i : Θ → ℝ) : ℝ :=
  ∫ θ, p θ * x_i θ ∂μ

/-- Unapplied definitional equality for `GameTheory.fisherCost`. -/
theorem fisherCost_def {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ) :
    fisherCost μ = fun p x_i ↦ ∫ θ, p θ * x_i θ ∂μ := by rfl

/-- Evaluation formula for `GameTheory.fisherCost`. -/
@[simp] theorem fisherCost_apply {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (p x_i : Θ → ℝ) : fisherCost μ p x_i = ∫ θ, p θ * x_i θ ∂μ := by rfl

/-- Buyer demand-set membership in a continuum linear Fisher market over `(μ, ν_ref)`. -/
def InFisherDemandSet {Θ : Type*} [MeasurableSpace Θ] (μ ν_ref : Measure Θ) (b_i : ℝ)
    (v_i p x_i : Θ → ℝ) : Prop :=
  0 ≤ᵐ[ν_ref] x_i ∧ MemLp x_i ⊤ ν_ref ∧
    Integrable (fun θ ↦ p θ * x_i θ) μ ∧ Integrable (fun θ ↦ v_i θ * x_i θ) μ ∧
    fisherCost μ p x_i ≤ b_i ∧
    ∀ y : Θ → ℝ, 0 ≤ᵐ[ν_ref] y → MemLp y ⊤ ν_ref →
      Integrable (fun θ ↦ p θ * y θ) μ → Integrable (fun θ ↦ v_i θ * y θ) μ →
      fisherCost μ p y ≤ b_i → fisherUtility μ v_i y ≤ fisherUtility μ v_i x_i

/-- Definitional equality for `GameTheory.InFisherDemandSet`. -/
theorem inFisherDemandSet_def {Θ : Type*} [MeasurableSpace Θ] (μ ν_ref : Measure Θ)
    (b_i : ℝ) (v_i p x_i : Θ → ℝ) :
    InFisherDemandSet μ ν_ref b_i v_i p x_i =
      (0 ≤ᵐ[ν_ref] x_i ∧ MemLp x_i ⊤ ν_ref ∧
        Integrable (fun θ ↦ p θ * x_i θ) μ ∧ Integrable (fun θ ↦ v_i θ * x_i θ) μ ∧
        fisherCost μ p x_i ≤ b_i ∧
        ∀ y : Θ → ℝ, 0 ≤ᵐ[ν_ref] y → MemLp y ⊤ ν_ref →
          Integrable (fun θ ↦ p θ * y θ) μ → Integrable (fun θ ↦ v_i θ * y θ) μ →
          fisherCost μ p y ≤ b_i → fisherUtility μ v_i y ≤ fisherUtility μ v_i x_i) := by rfl

/-- Logical characterization of `GameTheory.InFisherDemandSet`. -/
@[simp] theorem inFisherDemandSet_iff {Θ : Type*} [MeasurableSpace Θ] {μ ν_ref : Measure Θ}
    {b_i : ℝ} {v_i p x_i : Θ → ℝ} :
    InFisherDemandSet μ ν_ref b_i v_i p x_i ↔
      0 ≤ᵐ[ν_ref] x_i ∧ MemLp x_i ⊤ ν_ref ∧
        Integrable (fun θ ↦ p θ * x_i θ) μ ∧ Integrable (fun θ ↦ v_i θ * x_i θ) μ ∧
        fisherCost μ p x_i ≤ b_i ∧
        ∀ y : Θ → ℝ, 0 ≤ᵐ[ν_ref] y → MemLp y ⊤ ν_ref →
          Integrable (fun θ ↦ p θ * y θ) μ → Integrable (fun θ ↦ v_i θ * y θ) μ →
          fisherCost μ p y ≤ b_i → fisherUtility μ v_i y ≤ fisherUtility μ v_i x_i := by rfl

/-- Nonnegativity of a demanded bundle `ν_ref`-almost everywhere. -/
theorem InFisherDemandSet.nonneg {Θ : Type*} [MeasurableSpace Θ] {μ ν_ref : Measure Θ}
    {b_i : ℝ} {v_i p x_i : Θ → ℝ} (h : InFisherDemandSet μ ν_ref b_i v_i p x_i) :
    0 ≤ᵐ[ν_ref] x_i := h.1

/-- `L^∞(ν_ref)` membership of a demanded bundle. -/
theorem InFisherDemandSet.memLp {Θ : Type*} [MeasurableSpace Θ] {μ ν_ref : Measure Θ}
    {b_i : ℝ} {v_i p x_i : Θ → ℝ} (h : InFisherDemandSet μ ν_ref b_i v_i p x_i) :
    MemLp x_i ⊤ ν_ref := h.2.1

/-- Integrability of expenditure `θ ↦ p θ * x_i θ` under `μ`. -/
theorem InFisherDemandSet.integrable_cost {Θ : Type*} [MeasurableSpace Θ] {μ ν_ref : Measure Θ}
    {b_i : ℝ} {v_i p x_i : Θ → ℝ} (h : InFisherDemandSet μ ν_ref b_i v_i p x_i) :
    Integrable (fun θ ↦ p θ * x_i θ) μ := h.2.2.1

/-- Integrability of utility density `θ ↦ v_i θ * x_i θ` under `μ`. -/
theorem InFisherDemandSet.integrable_utility {Θ : Type*} [MeasurableSpace Θ]
    {μ ν_ref : Measure Θ} {b_i : ℝ} {v_i p x_i : Θ → ℝ}
    (h : InFisherDemandSet μ ν_ref b_i v_i p x_i) :
    Integrable (fun θ ↦ v_i θ * x_i θ) μ := h.2.2.2.1

/-- Budget constraint `fisherCost μ p x_i ≤ b_i` for a demanded bundle. -/
theorem InFisherDemandSet.cost_le {Θ : Type*} [MeasurableSpace Θ] {μ ν_ref : Measure Θ}
    {b_i : ℝ} {v_i p x_i : Θ → ℝ} (h : InFisherDemandSet μ ν_ref b_i v_i p x_i) :
    fisherCost μ p x_i ≤ b_i := h.2.2.2.2.1

/-- Utility optimality of `x_i` over all budget-feasible nonnegative `L^∞(ν_ref)` bundles. -/
theorem InFisherDemandSet.utility_le {Θ : Type*} [MeasurableSpace Θ] {μ ν_ref : Measure Θ}
    {b_i : ℝ} {v_i p x_i : Θ → ℝ} (h : InFisherDemandSet μ ν_ref b_i v_i p x_i)
    {y : Θ → ℝ} (hy_nn : 0 ≤ᵐ[ν_ref] y) (hy_mem : MemLp y ⊤ ν_ref)
    (hy_p : Integrable (fun θ ↦ p θ * y θ) μ) (hy_v : Integrable (fun θ ↦ v_i θ * y θ) μ)
    (hy_cost : fisherCost μ p y ≤ b_i) :
    fisherUtility μ v_i y ≤ fisherUtility μ v_i x_i := h.2.2.2.2.2 y hy_nn hy_mem hy_p hy_v hy_cost

/-- Equilibrium predicate for a continuum (limit) linear Fisher market `(μ, ν_ref, b, v)`. -/
def IsLimitFisherEquilibrium {ι Θ : Type*} [Fintype ι] [MeasurableSpace Θ]
    (μ ν_ref : Measure Θ) (b : ι → ℝ) (v : ι → Θ → ℝ) (x : ι → Θ → ℝ) (p : Θ → ℝ) : Prop :=
  (∀ i, InFisherDemandSet μ ν_ref (b i) (v i) p (x i)) ∧
    (∀ᵐ θ ∂ν_ref, ∑ i, x i θ ≤ 1) ∧ (∀ᵐ θ ∂μ, 0 ≤ p θ) ∧
    Integrable p μ ∧ ∫ θ, p θ * (1 - ∑ i, x i θ) ∂μ = 0

/-- Definitional equality for `GameTheory.IsLimitFisherEquilibrium`. -/
theorem isLimitFisherEquilibrium_def {ι Θ : Type*} [Fintype ι] [MeasurableSpace Θ]
    (μ ν_ref : Measure Θ) (b : ι → ℝ) (v : ι → Θ → ℝ) (x : ι → Θ → ℝ) (p : Θ → ℝ) :
    IsLimitFisherEquilibrium μ ν_ref b v x p =
      ((∀ i, InFisherDemandSet μ ν_ref (b i) (v i) p (x i)) ∧
        (∀ᵐ θ ∂ν_ref, ∑ i, x i θ ≤ 1) ∧ (∀ᵐ θ ∂μ, 0 ≤ p θ) ∧
        Integrable p μ ∧ ∫ θ, p θ * (1 - ∑ i, x i θ) ∂μ = 0) := by rfl

/-- Logical characterization of `GameTheory.IsLimitFisherEquilibrium`. -/
@[simp] theorem isLimitFisherEquilibrium_iff {ι Θ : Type*} [Fintype ι] [MeasurableSpace Θ]
    {μ ν_ref : Measure Θ} {b : ι → ℝ} {v : ι → Θ → ℝ} {x : ι → Θ → ℝ} {p : Θ → ℝ} :
    IsLimitFisherEquilibrium μ ν_ref b v x p ↔
      (∀ i, InFisherDemandSet μ ν_ref (b i) (v i) p (x i)) ∧
        (∀ᵐ θ ∂ν_ref, ∑ i, x i θ ≤ 1) ∧ (∀ᵐ θ ∂μ, 0 ≤ p θ) ∧
        Integrable p μ ∧ ∫ θ, p θ * (1 - ∑ i, x i θ) ∂μ = 0 := by rfl

/-- Pointwise constructor for `IsLimitFisherEquilibrium` (convenient on compact domains). -/
theorem IsLimitFisherEquilibrium.of_pointwise {ι Θ : Type*} [Fintype ι] [MeasurableSpace Θ]
    {μ ν_ref : Measure Θ} {b : ι → ℝ} {v : ι → Θ → ℝ} {x : ι → Θ → ℝ} {p : Θ → ℝ}
    (hdem : ∀ i, InFisherDemandSet μ ν_ref (b i) (v i) p (x i))
    (hsum : ∀ θ, ∑ i, x i θ ≤ 1) (hp_nn : ∀ θ, 0 ≤ p θ) (hp_int : Integrable p μ)
    (hslack : ∀ θ, p θ * (1 - ∑ i, x i θ) = 0) :
    IsLimitFisherEquilibrium μ ν_ref b v x p :=
  ⟨hdem, Filter.Eventually.of_forall hsum, Filter.Eventually.of_forall hp_nn, hp_int,
    by simp only [hslack, integral_zero]⟩

/-- Demand-set membership of buyer `i` in a limit Fisher equilibrium. -/
theorem IsLimitFisherEquilibrium.demand {ι Θ : Type*} [Fintype ι] [MeasurableSpace Θ]
    {μ ν_ref : Measure Θ} {b : ι → ℝ} {v : ι → Θ → ℝ} {x : ι → Θ → ℝ} {p : Θ → ℝ}
    (h : IsLimitFisherEquilibrium μ ν_ref b v x p) (i : ι) :
    InFisherDemandSet μ ν_ref (b i) (v i) p (x i) := h.1 i

/-- Market-clearing supply bound `∑ i, x i θ ≤ 1` `ν_ref`-almost everywhere. -/
theorem IsLimitFisherEquilibrium.sum_le_one {ι Θ : Type*} [Fintype ι] [MeasurableSpace Θ]
    {μ ν_ref : Measure Θ} {b : ι → ℝ} {v : ι → Θ → ℝ} {x : ι → Θ → ℝ} {p : Θ → ℝ}
    (h : IsLimitFisherEquilibrium μ ν_ref b v x p) : ∀ᵐ θ ∂ν_ref, ∑ i, x i θ ≤ 1 := h.2.1

/-- Price nonnegativity `0 ≤ p θ` `μ`-almost everywhere. -/
theorem IsLimitFisherEquilibrium.price_nonneg {ι Θ : Type*} [Fintype ι] [MeasurableSpace Θ]
    {μ ν_ref : Measure Θ} {b : ι → ℝ} {v : ι → Θ → ℝ} {x : ι → Θ → ℝ} {p : Θ → ℝ}
    (h : IsLimitFisherEquilibrium μ ν_ref b v x p) : ∀ᵐ θ ∂μ, 0 ≤ p θ := h.2.2.1

/-- Integrability of equilibrium price function `p` under `μ`. -/
theorem IsLimitFisherEquilibrium.integrable_price {ι Θ : Type*} [Fintype ι] [MeasurableSpace Θ]
    {μ ν_ref : Measure Θ} {b : ι → ℝ} {v : ι → Θ → ℝ} {x : ι → Θ → ℝ} {p : Θ → ℝ}
    (h : IsLimitFisherEquilibrium μ ν_ref b v x p) : Integrable p μ := h.2.2.2.1

/-- Integrated complementary slackness `∫ θ, p θ * (1 - ∑ i, x i θ) ∂μ = 0`. -/
theorem IsLimitFisherEquilibrium.complementary_slackness_integral {ι Θ : Type*} [Fintype ι]
    [MeasurableSpace Θ] {μ ν_ref : Measure Θ} {b : ι → ℝ} {v : ι → Θ → ℝ} {x : ι → Θ → ℝ}
    {p : Θ → ℝ} (h : IsLimitFisherEquilibrium μ ν_ref b v x p) :
    ∫ θ, p θ * (1 - ∑ i, x i θ) ∂μ = 0 := h.2.2.2.2

private lemma integrable_mul_memLp_top {Θ : Type*} [MeasurableSpace Θ] {μ ν_ref : Measure Θ}
    (hμν : μ ≪ ν_ref) {f x : Θ → ℝ} (hf : Integrable f μ) (hx : MemLp x ⊤ ν_ref) :
    Integrable (fun θ ↦ f θ * x θ) μ := by
  have hxμ : MemLp x ⊤ μ := hx.mono_ac_top hμν
  have hbdd : ∀ᵐ θ ∂μ, ‖x θ‖ ≤ (eLpNormEssSup x μ).toReal := by
    have hne : eLpNormEssSup x μ ≠ ⊤ :=
      (eLpNorm_exponent_top hxμ.aestronglyMeasurable).symm ▸ hxμ.eLpNorm_ne_top
    filter_upwards [ae_le_eLpNormEssSup (f := x) (μ := μ)] with θ hθ
    rw [← ENNReal.toReal_le_toReal eNorm_ne_top hne] at hθ
    simpa [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg (x θ))] using hθ
  simpa only [mul_comm] using hf.bdd_mul hxμ.aestronglyMeasurable hbdd

/-- Integrability of the slackness integrand `θ ↦ p θ * (1 - ∑ i, x i θ)`. -/
theorem IsLimitFisherEquilibrium.integrable_price_mul_one_sub_sum {ι Θ : Type*} [Fintype ι]
    [MeasurableSpace Θ] {μ ν_ref : Measure Θ} {b : ι → ℝ} {v : ι → Θ → ℝ} {x : ι → Θ → ℝ}
    {p : Θ → ℝ} (h : IsLimitFisherEquilibrium μ ν_ref b v x p) :
    Integrable (fun θ ↦ p θ * (1 - ∑ i, x i θ)) μ := by
  have hsum : Integrable (fun θ ↦ ∑ i, p θ * x i θ) μ :=
    integrable_finsetSum Finset.univ fun i _ ↦ (h.demand i).integrable_cost
  simpa [mul_sub, Finset.mul_sum] using h.integrable_price.sub' hsum

/-- Total equilibrium price integral equals the sum of equilibrium buyer costs. -/
theorem IsLimitFisherEquilibrium.integral_price_eq_sum_cost {ι Θ : Type*} [Fintype ι]
    [MeasurableSpace Θ] {μ ν_ref : Measure Θ} {b : ι → ℝ} {v : ι → Θ → ℝ} {x : ι → Θ → ℝ}
    {p : Θ → ℝ} (h : IsLimitFisherEquilibrium μ ν_ref b v x p) :
    ∫ θ, p θ ∂μ = ∑ i, fisherCost μ p (x i) := by
  have hsum : Integrable (fun θ ↦ ∑ i, p θ * x i θ) μ :=
    integrable_finsetSum Finset.univ fun i _ ↦ (h.demand i).integrable_cost
  have hzero := h.complementary_slackness_integral
  have heq : (fun θ ↦ p θ * (1 - ∑ i, x i θ)) = fun θ ↦ p θ - ∑ i, p θ * x i θ := by
    ext θ; simp [mul_sub, Finset.mul_sum]
  rw [heq, integral_sub h.integrable_price hsum,
    integral_finsetSum Finset.univ fun i _ ↦ (h.demand i).integrable_cost] at hzero
  exact sub_eq_zero.mp hzero

/-- Almost-everywhere complementary slackness `p θ * (1 - ∑ i, x i θ) = 0` when `μ ≪ ν_ref`. -/
theorem IsLimitFisherEquilibrium.complementary_slackness_ae {ι Θ : Type*} [Fintype ι]
    [MeasurableSpace Θ] {μ ν_ref : Measure Θ} {b : ι → ℝ} {v : ι → Θ → ℝ} {x : ι → Θ → ℝ}
    {p : Θ → ℝ} (h : IsLimitFisherEquilibrium μ ν_ref b v x p) (hμν : μ ≪ ν_ref) :
    ∀ᵐ θ ∂μ, p θ * (1 - ∑ i, x i θ) = 0 := by
  have hnn : 0 ≤ᵐ[μ] fun θ ↦ p θ * (1 - ∑ i, x i θ) := by
    filter_upwards [h.price_nonneg, hμν.ae_le h.sum_le_one] with θ hp hsum
    exact mul_nonneg hp (sub_nonneg.mpr hsum)
  exact (integral_eq_zero_iff_of_nonneg_ae hnn h.integrable_price_mul_one_sub_sum).mp
    h.complementary_slackness_integral

private lemma limit_cost_ge_of_utility_ge {Θ : Type*} [MeasurableSpace Θ]
    {μ ν_ref : Measure Θ} {b_i : ℝ} {v_i p x_i z : Θ → ℝ}
    (hdem : InFisherDemandSet μ ν_ref b_i v_i p x_i) (hp_nn : ∀ᵐ θ ∂μ, 0 ≤ p θ)
    (hp_int : Integrable p μ) (hv_int : Integrable v_i μ) (hv_pos : 0 < ∫ θ, v_i θ ∂μ)
    (hz_nn : 0 ≤ᵐ[ν_ref] z) (hz_mem : MemLp z ⊤ ν_ref)
    (hz_p : Integrable (fun θ ↦ p θ * z θ) μ) (hz_v : Integrable (fun θ ↦ v_i θ * z θ) μ)
    (hutil : fisherUtility μ v_i x_i ≤ fisherUtility μ v_i z) : b_i ≤ fisherCost μ p z := by
  by_contra hlt; push Not at hlt
  have hp_int_nn : 0 ≤ ∫ θ, p θ ∂μ := integral_nonneg_of_ae hp_nn
  let c : ℝ := (b_i - fisherCost μ p z) / (∫ θ, p θ ∂μ + 1)
  have hc_pos : 0 < c := div_pos (sub_pos.mpr hlt) (by linarith)
  let y : Θ → ℝ := fun θ ↦ z θ + c
  have hpy : (fun θ ↦ p θ * y θ) = fun θ ↦ p θ * z θ + p θ * c := by ext θ; simp [y, mul_add]
  have hvy : (fun θ ↦ v_i θ * y θ) = fun θ ↦ v_i θ * z θ + v_i θ * c := by ext θ; simp [y, mul_add]
  have hy_cost : fisherCost μ p y ≤ b_i := by
    rw [fisherCost_apply, hpy, integral_add hz_p (hp_int.mul_const c), integral_mul_const]
    have hdiv : (∫ θ, p θ ∂μ) / (∫ θ, p θ ∂μ + 1) ≤ 1 :=
      (div_le_one (by linarith)).mpr (by linarith)
    have hmul : (b_i - fisherCost μ p z) * ((∫ θ, p θ ∂μ) / (∫ θ, p θ ∂μ + 1)) ≤
        b_i - fisherCost μ p z := by simpa using mul_le_mul_of_nonneg_left hdiv (sub_pos.mpr hlt).le
    have hce : (∫ θ, p θ ∂μ) * c =
        (b_i - fisherCost μ p z) * ((∫ θ, p θ ∂μ) / (∫ θ, p θ ∂μ + 1)) := by dsimp [c]; ring
    rw [← fisherCost_apply, hce]; linarith
  have hle := hdem.utility_le (hz_nn.mono fun _ hθ ↦ add_nonneg hθ hc_pos.le)
    (by simpa [y, Pi.add_def] using hz_mem.add (memLp_top_const c))
    (hpy ▸ hz_p.fun_add (hp_int.mul_const c)) (hvy ▸ hz_v.fun_add (hv_int.mul_const c)) hy_cost
  rw [fisherUtility_apply, fisherUtility_apply] at hutil
  rw [fisherUtility_apply, fisherUtility_apply, hvy,
    integral_add hz_v (hv_int.mul_const c), integral_mul_const] at hle
  linarith [mul_pos hv_pos hc_pos]

/-- Strict positivity of equilibrium utility for any buyer with `0 < b i`, integrable `v i`,
and `0 < ∫ θ, v i θ ∂μ`. -/
theorem IsLimitFisherEquilibrium.utility_pos {ι Θ : Type*} [Fintype ι] [MeasurableSpace Θ]
    {μ ν_ref : Measure Θ} {b : ι → ℝ} {v : ι → Θ → ℝ} {x : ι → Θ → ℝ} {p : Θ → ℝ}
    (h : IsLimitFisherEquilibrium μ ν_ref b v x p) {i : ι} (hb : 0 < b i)
    (hv_int : Integrable (v i) μ) (hv_pos : 0 < ∫ θ, v i θ ∂μ) :
    0 < fisherUtility μ (v i) (x i) := by
  have hp_int_nn : 0 ≤ ∫ θ, p θ ∂μ := integral_nonneg_of_ae h.price_nonneg
  let c : ℝ := b i / (∫ θ, p θ ∂μ + 1)
  have hc_pos : 0 < c := div_pos hb (by linarith)
  have hcost : fisherCost μ p (fun _ ↦ c) ≤ b i := by
    rw [fisherCost_apply, integral_mul_const]
    have hdiv : (∫ θ, p θ ∂μ) / (∫ θ, p θ ∂μ + 1) ≤ 1 :=
      (div_le_one (by linarith)).mpr (by linarith)
    calc (∫ θ, p θ ∂μ) * c = b i * ((∫ θ, p θ ∂μ) / (∫ θ, p θ ∂μ + 1)) := by dsimp [c]; ring
      _ ≤ b i * 1 := mul_le_mul_of_nonneg_left hdiv hb.le
      _ = b i := mul_one _
  have hle := (h.demand i).utility_le (Filter.Eventually.of_forall fun _ ↦ hc_pos.le)
    (memLp_top_const c) (h.integrable_price.mul_const c) (hv_int.mul_const c) hcost
  rw [fisherUtility_apply, integral_mul_const] at hle
  exact (mul_pos hv_pos hc_pos).trans_le hle

/-- Budget exhaustion: in equilibrium, any buyer with integrable `v i` and
`0 < ∫ θ, v i θ ∂μ` spends its entire budget `fisherCost μ p (x i) = b i`. -/
theorem IsLimitFisherEquilibrium.budget_exhausted {ι Θ : Type*} [Fintype ι] [MeasurableSpace Θ]
    {μ ν_ref : Measure Θ} {b : ι → ℝ} {v : ι → Θ → ℝ} {x : ι → Θ → ℝ} {p : Θ → ℝ}
    (h : IsLimitFisherEquilibrium μ ν_ref b v x p) {i : ι}
    (hv_int : Integrable (v i) μ) (hv_pos : 0 < ∫ θ, v i θ ∂μ) :
    fisherCost μ p (x i) = b i :=
  le_antisymm (h.demand i).cost_le <|
    limit_cost_ge_of_utility_ge (h.demand i) h.price_nonneg h.integrable_price hv_int hv_pos
      (h.demand i).nonneg (h.demand i).memLp (h.demand i).integrable_cost
      (h.demand i).integrable_utility le_rfl

/-- Aggregate equilibrium price equals the sum of buyer budgets: `∫ θ, p θ ∂μ = ∑ i, b i`. -/
theorem IsLimitFisherEquilibrium.integral_price_eq_sum_budget {ι Θ : Type*} [Fintype ι]
    [MeasurableSpace Θ] {μ ν_ref : Measure Θ} {b : ι → ℝ} {v : ι → Θ → ℝ} {x : ι → Θ → ℝ}
    {p : Θ → ℝ} (h : IsLimitFisherEquilibrium μ ν_ref b v x p)
    (hv_int : ∀ i, Integrable (v i) μ) (hv_pos : ∀ i, 0 < ∫ θ, v i θ ∂μ) :
    ∫ θ, p θ ∂μ = ∑ i, b i := by
  rw [h.integral_price_eq_sum_cost]
  exact Finset.sum_congr rfl fun i _ ↦ h.budget_exhausted (hv_int i) (hv_pos i)

/-- First Welfare Theorem (Pareto optimality) for continuum linear Fisher equilibria. -/
theorem IsLimitFisherEquilibrium.pareto_optimal {ι Θ : Type*} [Fintype ι] [MeasurableSpace Θ]
    {μ ν_ref : Measure Θ} {b : ι → ℝ} {v : ι → Θ → ℝ} {x : ι → Θ → ℝ} {p : Θ → ℝ}
    (h : IsLimitFisherEquilibrium μ ν_ref b v x p) (hμν : μ ≪ ν_ref)
    (hv_int : ∀ i, Integrable (v i) μ) (hv_pos : ∀ i, 0 < ∫ θ, v i θ ∂μ)
    {x' : ι → Θ → ℝ} (hx'_nn : ∀ i, 0 ≤ᵐ[ν_ref] x' i)
    (hx'_mem : ∀ i, MemLp (x' i) ⊤ ν_ref) (hx'_sum : ∀ᵐ θ ∂ν_ref, ∑ i, x' i θ ≤ 1)
    (hge : ∀ i, fisherUtility μ (v i) (x i) ≤ fisherUtility μ (v i) (x' i)) :
    ¬ ∃ i₀, fisherUtility μ (v i₀) (x i₀) < fisherUtility μ (v i₀) (x' i₀) := by
  rintro ⟨i₀, hi₀⟩
  have hpx' : ∀ i, Integrable (fun θ ↦ p θ * x' i θ) μ := fun i ↦
    integrable_mul_memLp_top hμν h.integrable_price (hx'_mem i)
  have hvx' : ∀ i, Integrable (fun θ ↦ v i θ * x' i θ) μ := fun i ↦
    integrable_mul_memLp_top hμν (hv_int i) (hx'_mem i)
  have hcost_ge : ∀ i, b i ≤ fisherCost μ p (x' i) := fun i ↦
    limit_cost_ge_of_utility_ge (h.demand i) h.price_nonneg h.integrable_price (hv_int i)
      (hv_pos i) (hx'_nn i) (hx'_mem i) (hpx' i) (hvx' i) (hge i)
  have hcost_gt : b i₀ < fisherCost μ p (x' i₀) := by
    by_contra hle; push Not at hle
    exact absurd ((h.demand i₀).utility_le (hx'_nn i₀) (hx'_mem i₀) (hpx' i₀) (hvx' i₀) hle)
      (not_le_of_gt hi₀)
  have hsum_lt : ∑ i, b i < ∑ i, fisherCost μ p (x' i) :=
    Finset.sum_lt_sum (fun i _ ↦ hcost_ge i) ⟨i₀, Finset.mem_univ i₀, hcost_gt⟩
  have hsum_eq : ∑ i, fisherCost μ p (x' i) = ∫ θ, p θ * (∑ i, x' i θ) ∂μ := by
    simp_rw [fisherCost_apply, ← integral_finsetSum Finset.univ fun i _ ↦ hpx' i, Finset.mul_sum]
  have hsum_le : ∫ θ, p θ * (∑ i, x' i θ) ∂μ ≤ ∫ θ, p θ ∂μ := by
    refine integral_mono_ae
      (by simpa only [Finset.mul_sum] using integrable_finsetSum Finset.univ fun i _ ↦ hpx' i)
      h.integrable_price ?_
    filter_upwards [h.price_nonneg, hμν.ae_le hx'_sum] with θ hp hle
    exact mul_le_of_le_one_right hp hle
  linarith [h.integral_price_eq_sum_budget hv_int hv_pos]

/-- Envy-freeness in budget-normalized utility:
`fisherUtility μ (v i) (x j) / b j ≤ fisherUtility μ (v i) (x i) / b i`. -/
theorem IsLimitFisherEquilibrium.envy_free {ι Θ : Type*} [Fintype ι] [MeasurableSpace Θ]
    {μ ν_ref : Measure Θ} {b : ι → ℝ} {v : ι → Θ → ℝ} {x : ι → Θ → ℝ} {p : Θ → ℝ}
    (h : IsLimitFisherEquilibrium μ ν_ref b v x p) (hμν : μ ≪ ν_ref) {i j : ι}
    (hbi : 0 < b i) (hbj : 0 < b j) (hvi : Integrable (v i) μ) :
    fisherUtility μ (v i) (x j) / b j ≤ fisherUtility μ (v i) (x i) / b i := by
  let c : ℝ := b i / b j
  have hc_nn : 0 ≤ c := div_nonneg hbi.le hbj.le
  have hpy : (fun θ ↦ p θ * (c * x j θ)) = fun θ ↦ c * (p θ * x j θ) := by ext θ; ring
  have hvy : (fun θ ↦ v i θ * (c * x j θ)) = fun θ ↦ c * (v i θ * x j θ) := by ext θ; ring
  have hvx := integrable_mul_memLp_top hμν hvi (h.demand j).memLp
  have hy_cost : fisherCost μ p (fun θ ↦ c * x j θ) ≤ b i := by
    rw [fisherCost_apply, hpy, integral_const_mul, ← fisherCost_apply]
    calc c * fisherCost μ p (x j) ≤ c * b j := mul_le_mul_of_nonneg_left (h.demand j).cost_le hc_nn
      _ = b i := by dsimp [c]; field_simp
  have hle := (h.demand i).utility_le ((h.demand j).nonneg.mono fun _ hθ ↦ mul_nonneg hc_nn hθ)
    ((h.demand j).memLp.const_mul c) (hpy ▸ (h.demand j).integrable_cost.const_mul c)
    (hvy ▸ hvx.const_mul c) hy_cost
  rw [fisherUtility_apply, hvy, integral_const_mul, ← fisherUtility_apply] at hle
  have hdiv := div_le_div_of_nonneg_right hle hbi.le
  have hsimp : c * fisherUtility μ (v i) (x j) / b i = fisherUtility μ (v i) (x j) / b j := by
    dsimp [c]; field_simp
  rwa [← hsimp]

/-- Proportionality in continuum linear Fisher equilibria:
`(b i / ∑ k, b k) * ∫ θ, v i θ ∂μ ≤ fisherUtility μ (v i) (x i)`. -/
theorem IsLimitFisherEquilibrium.proportional {ι Θ : Type*} [Fintype ι] [MeasurableSpace Θ]
    {μ ν_ref : Measure Θ} {b : ι → ℝ} {v : ι → Θ → ℝ} {x : ι → Θ → ℝ} {p : Θ → ℝ}
    (h : IsLimitFisherEquilibrium μ ν_ref b v x p) (hb : ∀ k, 0 ≤ b k)
    {i : ι} (hvi : Integrable (v i) μ) :
    (b i / ∑ k, b k) * (∫ θ, v i θ ∂μ) ≤ fisherUtility μ (v i) (x i) := by
  by_cases hsum_pos : 0 < ∑ k, b k
  · let c : ℝ := b i / ∑ k, b k
    have hc_nn : 0 ≤ c := div_nonneg (hb i) hsum_pos.le
    have hp_le : ∫ θ, p θ ∂μ ≤ ∑ k, b k :=
      h.integral_price_eq_sum_cost.symm ▸ Finset.sum_le_sum fun k _ ↦ (h.demand k).cost_le
    have hcost : fisherCost μ p (fun _ ↦ c) ≤ b i := by
      rw [fisherCost_apply, integral_mul_const]
      calc (∫ θ, p θ ∂μ) * c ≤ (∑ k, b k) * c := mul_le_mul_of_nonneg_right hp_le hc_nn
        _ = b i := by dsimp [c]; field_simp
    have hle := (h.demand i).utility_le (Filter.Eventually.of_forall fun _ ↦ hc_nn)
      (memLp_top_const c) (h.integrable_price.mul_const c) (hvi.mul_const c) hcost
    simpa [fisherUtility_apply, integral_mul_const, mul_comm] using hle
  · have hbi_zero : b i = 0 := by
      linarith [Finset.single_le_sum (fun k _ ↦ hb k) (Finset.mem_univ i), hb i]
    simpa [hbi_zero, fisherUtility_apply] using
      (h.demand i).utility_le (Filter.Eventually.of_forall fun _ ↦ le_rfl)
        (memLp_top_const 0) (by simp) (by simp) (by simp [fisherCost_apply, hbi_zero])

/-- Valuation scale invariance: rescaling each buyer's valuation by `α i > 0` preserves
equilibrium `(x, p)`. -/
theorem IsLimitFisherEquilibrium.scale_valuations {ι Θ : Type*} [Fintype ι] [MeasurableSpace Θ]
    {μ ν_ref : Measure Θ} {b : ι → ℝ} {v : ι → Θ → ℝ} {x : ι → Θ → ℝ} {p : Θ → ℝ}
    (h : IsLimitFisherEquilibrium μ ν_ref b v x p) {α : ι → ℝ} (hα : ∀ i, 0 < α i) :
    IsLimitFisherEquilibrium μ ν_ref b (fun i θ ↦ α i * v i θ) x p := by
  refine ⟨fun i ↦ ?_, h.sum_le_one, h.price_nonneg, h.integrable_price,
    h.complementary_slackness_integral⟩
  have hd := h.demand i
  have hvx : (fun θ ↦ (α i * v i θ) * x i θ) = fun θ ↦ α i * (v i θ * x i θ) := by ext θ; ring
  refine ⟨hd.nonneg, hd.memLp, hd.integrable_cost, hvx ▸ hd.integrable_utility.const_mul (α i),
    hd.cost_le, fun y hy_nn hy_mem hy_p hy_v hy_cost ↦ ?_⟩
  have hvy : (fun θ ↦ v i θ * y θ) = fun θ ↦ (α i)⁻¹ * ((α i * v i θ) * y θ) := by
    ext θ; have hne := (hα i).ne'; field_simp
  have hle := hd.utility_le hy_nn hy_mem hy_p (hvy ▸ hy_v.const_mul (α i)⁻¹) hy_cost
  have hu : ∀ z : Θ → ℝ,
      fisherUtility μ (fun θ ↦ α i * v i θ) z = α i * fisherUtility μ (v i) z := fun z ↦ by
    rw [fisherUtility_apply, fisherUtility_apply, ← integral_const_mul]
    congr 1 with θ; ring
  rw [hu y, hu (x i)]
  exact mul_le_mul_of_nonneg_left hle (hα i).le

/-- Budget and supply scale invariance: scaling all budgets by `α₁ > 0` and the supply measure
by `α₂ > 0` preserves `x` and rescales prices to `(α₁ / α₂) * p`. -/
theorem IsLimitFisherEquilibrium.scale_budget_supply {ι Θ : Type*} [Fintype ι] [MeasurableSpace Θ]
    {μ ν_ref : Measure Θ} {b : ι → ℝ} {v : ι → Θ → ℝ} {x : ι → Θ → ℝ} {p : Θ → ℝ}
    (h : IsLimitFisherEquilibrium μ ν_ref b v x p) {α₁ α₂ : ℝ} (hα₁ : 0 < α₁)
    (hα₂ : 0 < α₂) :
    IsLimitFisherEquilibrium (ENNReal.ofReal α₂ • μ) ν_ref (fun i ↦ α₁ * b i) v x
      (fun θ ↦ (α₁ / α₂) * p θ) := by
  have hc0 : ENNReal.ofReal α₂ ≠ 0 := (ENNReal.ofReal_pos.mpr hα₂).ne'
  have hc_top : ENNReal.ofReal α₂ ≠ ⊤ := ENNReal.ofReal_ne_top
  have hc_real : (ENNReal.ofReal α₂).toReal = α₂ := ENNReal.toReal_ofReal hα₂.le
  let p' : Θ → ℝ := fun θ ↦ (α₁ / α₂) * p θ
  have hcost_eq : ∀ z : Θ → ℝ,
      fisherCost (ENNReal.ofReal α₂ • μ) p' z = α₁ * fisherCost μ p z := fun z ↦ by
    rw [fisherCost_apply, fisherCost_apply, integral_smul_measure, smul_eq_mul, hc_real]
    have heq : (fun θ ↦ p' θ * z θ) = fun θ ↦ (α₁ / α₂) * (p θ * z θ) := by
      ext θ; simp [p']; ring
    rw [heq, integral_const_mul]; have hne := hα₂.ne'; field_simp
  have hutil_eq : ∀ i (z : Θ → ℝ),
      fisherUtility (ENNReal.ofReal α₂ • μ) (v i) z = α₂ * fisherUtility μ (v i) z := fun i z ↦ by
    rw [fisherUtility_apply, fisherUtility_apply, integral_smul_measure, smul_eq_mul, hc_real]
  refine ⟨fun i ↦ ?_, h.sum_le_one, ?_,
    (integrable_smul_measure hc0 hc_top).mpr (h.integrable_price.const_mul (α₁ / α₂)), ?_⟩
  · have hd := h.demand i
    have hpx : (fun θ ↦ p' θ * x i θ) = fun θ ↦ (α₁ / α₂) * (p θ * x i θ) := by
      ext θ; simp [p']; ring
    refine ⟨hd.nonneg, hd.memLp,
      (integrable_smul_measure hc0 hc_top).mpr (hpx ▸ hd.integrable_cost.const_mul _),
      (integrable_smul_measure hc0 hc_top).mpr hd.integrable_utility,
      by rw [hcost_eq]; exact mul_le_mul_of_nonneg_left hd.cost_le hα₁.le,
      fun y hy_nn hy_mem hy_p hy_v hy_cost ↦ ?_⟩
    rw [integrable_smul_measure hc0 hc_top] at hy_p hy_v
    have hpy0 : (fun θ ↦ p θ * y θ) = fun θ ↦ (α₂ / α₁) * (p' θ * y θ) := by
      ext θ; dsimp [p']; have h1 := hα₁.ne'; have h2 := hα₂.ne'; field_simp
    rw [hcost_eq] at hy_cost
    have hle := hd.utility_le hy_nn hy_mem (hpy0 ▸ hy_p.const_mul (α₂ / α₁)) hy_v
      ((mul_le_mul_iff_right₀ hα₁).mp hy_cost)
    rw [hutil_eq, hutil_eq]
    exact mul_le_mul_of_nonneg_left hle hα₂.le
  · rw [ae_iff, smul_apply, smul_eq_mul, mul_eq_zero, or_iff_right hc0, ← ae_iff]
    exact h.price_nonneg.mono fun _ hθ ↦ mul_nonneg (div_nonneg hα₁.le hα₂.le) hθ
  · rw [integral_smul_measure, smul_eq_mul, hc_real]
    have heq : (fun θ ↦ p' θ * (1 - ∑ i, x i θ)) =
        fun θ ↦ (α₁ / α₂) * (p θ * (1 - ∑ i, x i θ)) := by ext θ; simp [p']; ring
    rw [heq, integral_const_mul, h.complementary_slackness_integral, mul_zero, mul_zero]

/-- Equilibrium KKT valuation-to-price upper bound: for `β* i = b i / fisherUtility μ (v i) (x i)`,
`∀ᵐ θ ∂μ, β* i * v i θ ≤ p θ`. -/
theorem IsLimitFisherEquilibrium.mul_val_le_price_ae {ι Θ : Type*} [Fintype ι]
    [MeasurableSpace Θ] {μ ν_ref : Measure Θ} {b : ι → ℝ} {v : ι → Θ → ℝ} {x : ι → Θ → ℝ}
    {p : Θ → ℝ} (h : IsLimitFisherEquilibrium μ ν_ref b v x p) {i : ι} (hb : 0 < b i)
    (hv_int : Integrable (v i) μ) (hv_pos : 0 < ∫ θ, v i θ ∂μ) :
    ∀ᵐ θ ∂μ, (b i / fisherUtility μ (v i) (x i)) * v i θ ≤ p θ := by
  have hu_pos := h.utility_pos hb hv_int hv_pos
  let βstar : ℝ := b i / fisherUtility μ (v i) (x i)
  have hβ_pos : 0 < βstar := div_pos hb hu_pos
  let p₀ := h.integrable_price.aestronglyMeasurable.mk p
  let v₀ := hv_int.aestronglyMeasurable.mk (v i)
  have hp_ae := h.integrable_price.aestronglyMeasurable.ae_eq_mk
  have hv_ae := hv_int.aestronglyMeasurable.ae_eq_mk
  let A : Set Θ := {θ | 0 ≤ p₀ θ ∧ p₀ θ < βstar * v₀ θ}
  have hA_meas : MeasurableSet A :=
    (measurableSet_le measurable_const
      h.integrable_price.aestronglyMeasurable.stronglyMeasurable_mk.measurable).inter
      (measurableSet_lt h.integrable_price.aestronglyMeasurable.stronglyMeasurable_mk.measurable
        (measurable_const.mul hv_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable))
  by_contra hnot
  have hA_pos : 0 < μ A := by
    by_contra hA0; apply hnot
    have hA_ae : ∀ᵐ θ ∂μ, θ ∉ A := ae_iff.mpr (by simpa using le_zero_iff.mp (not_lt.mp hA0))
    filter_upwards [hp_ae, hv_ae, h.price_nonneg, hA_ae] with θ hp0 hv0 hp_nn hnA
    by_contra hlt; push Not at hlt
    exact hnA (by dsimp [A, p₀, v₀]; rw [← hp0, ← hv0]; exact ⟨hp_nn, hlt⟩)
  let C_A : ℝ := ∫ θ in A, p θ ∂μ
  let V_A : ℝ := ∫ θ in A, v i θ ∂μ
  have hC_eq : C_A = ∫ θ in A, p₀ θ ∂μ := setIntegral_congr_ae hA_meas (hp_ae.mono fun _ h _ ↦ h)
  have hV_eq : V_A = ∫ θ in A, v₀ θ ∂μ := setIntegral_congr_ae hA_meas (hv_ae.mono fun _ h _ ↦ h)
  have hC_nn : 0 ≤ C_A := hC_eq ▸ setIntegral_nonneg hA_meas fun _ hθ ↦ hθ.1
  have hlt_CV : C_A < βstar * V_A := by
    have hp₀_int : Integrable p₀ μ := h.integrable_price.congr hp_ae
    have hv₀_int : Integrable v₀ μ := hv_int.congr hv_ae
    have hg_nn : 0 ≤ᵐ[μ.restrict A] fun θ ↦ βstar * v₀ θ - p₀ θ :=
      (ae_restrict_iff' hA_meas).mpr (Filter.Eventually.of_forall fun _ hθ ↦ sub_nonneg.mpr hθ.2.le)
    have hdiff_pos : 0 < ∫ θ in A, (βstar * v₀ θ - p₀ θ) ∂μ := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae hg_nn
        ((hv₀_int.const_mul βstar).sub' hp₀_int).integrableOn]
      exact hA_pos.trans_le (measure_mono fun θ hθ ↦
        ⟨Function.mem_support.mpr (sub_ne_zero.mpr hθ.2.ne'), hθ⟩)
    rw [integral_sub (hv₀_int.integrableOn.const_mul βstar) hp₀_int.integrableOn,
      integral_const_mul, ← hV_eq, ← hC_eq] at hdiff_pos
    exact sub_pos.mp hdiff_pos
  rcases eq_or_lt_of_le hC_nn with hC0 | hC_pos
  · have hV_pos : 0 < V_A := (mul_pos_iff_of_pos_left hβ_pos).mp (by linarith)
    let ind : Θ → ℝ := A.indicator (fun _ ↦ (1 : ℝ))
    have hind_mem : MemLp ind ⊤ ν_ref :=
      memLp_top_of_bound (measurable_const.indicator hA_meas).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun θ ↦ by by_cases hθ : θ ∈ A <;> simp [ind, hθ])
    have hmul_ind : ∀ f : Θ → ℝ, (fun θ ↦ f θ * ind θ) = A.indicator f := fun f ↦
      funext fun θ ↦ by by_cases hθ : θ ∈ A <;> simp [ind, hθ]
    have hpy : (fun θ ↦ p θ * (x i θ + ind θ)) = fun θ ↦ p θ * x i θ + p θ * ind θ :=
      funext fun _ ↦ mul_add ..
    have hvy : (fun θ ↦ v i θ * (x i θ + ind θ)) = fun θ ↦ v i θ * x i θ + v i θ * ind θ :=
      funext fun _ ↦ mul_add ..
    have hy_cost : fisherCost μ p (fun θ ↦ x i θ + ind θ) ≤ b i := by
      rw [fisherCost_apply, hpy, integral_add (h.demand i).integrable_cost
        (hmul_ind p ▸ h.integrable_price.indicator hA_meas), hmul_ind p, integral_indicator hA_meas]
      change fisherCost μ p (x i) + C_A ≤ b i
      rw [← hC0, add_zero]; exact (h.demand i).cost_le
    have hle := (h.demand i).utility_le
      ((h.demand i).nonneg.mono fun θ hθ ↦
        add_nonneg hθ (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) θ))
      (by simpa [Pi.add_def] using (h.demand i).memLp.add hind_mem)
      (hpy ▸ (h.demand i).integrable_cost.fun_add
        (hmul_ind p ▸ h.integrable_price.indicator hA_meas))
      (hvy ▸ (h.demand i).integrable_utility.fun_add
        (hmul_ind (v i) ▸ hv_int.indicator hA_meas)) hy_cost
    rw [fisherUtility_apply, fisherUtility_apply, hvy, integral_add
      (h.demand i).integrable_utility (hmul_ind (v i) ▸ hv_int.indicator hA_meas),
      hmul_ind (v i), integral_indicator hA_meas] at hle
    change ∫ θ, v i θ * x i θ ∂μ + V_A ≤ ∫ θ, v i θ * x i θ ∂μ at hle; linarith
  · let c : ℝ := b i / C_A
    have hc_pos : 0 < c := div_pos hb hC_pos
    let y : Θ → ℝ := A.indicator (fun _ ↦ c)
    have hy_mem : MemLp y ⊤ ν_ref :=
      memLp_top_of_bound (measurable_const.indicator hA_meas).aestronglyMeasurable c
        (Filter.Eventually.of_forall fun θ ↦ by
          by_cases hθ : θ ∈ A <;> simp [y, hθ, abs_of_pos hc_pos, hc_pos.le])
    have hmul_y : ∀ f : Θ → ℝ, (fun θ ↦ f θ * y θ) = A.indicator (fun θ ↦ c * f θ) := fun f ↦
      funext fun θ ↦ by by_cases hθ : θ ∈ A <;> simp [y, hθ, mul_comm]
    have hy_cost : fisherCost μ p y ≤ b i := by
      rw [fisherCost_apply, hmul_y p, integral_indicator hA_meas, integral_const_mul]
      change c * C_A ≤ b i; rw [div_mul_cancel₀ _ hC_pos.ne']
    have hle := (h.demand i).utility_le
      (Filter.Eventually.of_forall fun θ ↦ Set.indicator_nonneg (fun _ _ ↦ hc_pos.le) θ) hy_mem
      (hmul_y p ▸ (h.integrable_price.const_mul c).indicator hA_meas)
      (hmul_y (v i) ▸ (hv_int.const_mul c).indicator hA_meas) hy_cost
    rw [fisherUtility_apply, hmul_y (v i), integral_indicator hA_meas, integral_const_mul] at hle
    change (b i / C_A) * V_A ≤ fisherUtility μ (v i) (x i) at hle
    have h1 := mul_lt_mul_of_pos_right hlt_CV hu_pos
    have h2 : βstar * V_A * fisherUtility μ (v i) (x i) = b i * V_A := by
      dsimp [βstar]; field_simp
    rw [div_mul_eq_mul_div, div_le_iff₀ hC_pos] at hle; linarith

/-- Equilibrium complementary slackness for each buyer `i`. -/
theorem IsLimitFisherEquilibrium.ae_mul_price_sub_mul_val_eq_zero {ι Θ : Type*} [Fintype ι]
    [MeasurableSpace Θ] {μ ν_ref : Measure Θ} {b : ι → ℝ} {v : ι → Θ → ℝ} {x : ι → Θ → ℝ}
    {p : Θ → ℝ} (h : IsLimitFisherEquilibrium μ ν_ref b v x p) (hμν : μ ≪ ν_ref) {i : ι}
    (hb : 0 < b i) (hv_int : Integrable (v i) μ) (hv_pos : 0 < ∫ θ, v i θ ∂μ) :
    ∀ᵐ θ ∂μ, x i θ * (p θ - (b i / fisherUtility μ (v i) (x i)) * v i θ) = 0 := by
  let βi : ℝ := b i / fisherUtility μ (v i) (x i)
  have hu_pos := h.utility_pos hb hv_int hv_pos
  have heq : (fun θ ↦ x i θ * (p θ - βi * v i θ)) =
      fun θ ↦ p θ * x i θ - βi * (v i θ * x i θ) := funext fun _ ↦ by ring
  have hint : Integrable (fun θ ↦ x i θ * (p θ - βi * v i θ)) μ :=
    heq ▸ (h.demand i).integrable_cost.sub' ((h.demand i).integrable_utility.const_mul βi)
  have hnn : 0 ≤ᵐ[μ] fun θ ↦ x i θ * (p θ - βi * v i θ) := by
    filter_upwards [hμν.ae_le (h.demand i).nonneg, h.mul_val_le_price_ae hb hv_int hv_pos] with
      θ hx hle
    exact mul_nonneg hx (sub_nonneg.mpr hle)
  have hzero : ∫ θ, x i θ * (p θ - βi * v i θ) ∂μ = 0 := by
    rw [heq, integral_sub (h.demand i).integrable_cost
        ((h.demand i).integrable_utility.const_mul βi),
      integral_const_mul, ← fisherCost_apply, ← fisherUtility_apply,
      h.budget_exhausted hv_int hv_pos]
    dsimp [βi]; field_simp; ring
  exact (integral_eq_zero_iff_of_nonneg_ae hnn hint).mp hzero

/-- Equilibrium price equals the Eisenberg–Gale maximum bid `μ`-almost everywhere. -/
theorem IsLimitFisherEquilibrium.price_ae_eq_egBidMax {ι Θ : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace Θ] {μ ν_ref : Measure Θ} {b : ι → ℝ} {v : ι → Θ → ℝ} {x : ι → Θ → ℝ}
    {p : Θ → ℝ} (h : IsLimitFisherEquilibrium μ ν_ref b v x p) (hμν : μ ≪ ν_ref)
    (hb : ∀ i, 0 < b i) (hv_nn : ∀ i, 0 ≤ᵐ[μ] v i) (hv_int : ∀ i, Integrable (v i) μ)
    (hv_pos : ∀ i, 0 < ∫ θ, v i θ ∂μ) :
    p =ᵐ[μ] fun θ ↦ egBidMax (fun i ↦ b i / fisherUtility μ (v i) (x i)) (fun i ↦ v i θ) := by
  let βstar : ι → ℝ := fun i ↦ b i / fisherUtility μ (v i) (x i)
  have hβ_pos : ∀ i, 0 < βstar i := fun i ↦
    div_pos (hb i) (h.utility_pos (hb i) (hv_int i) (hv_pos i))
  filter_upwards [ae_all_iff.mpr fun i ↦ h.mul_val_le_price_ae (hb i) (hv_int i) (hv_pos i),
    ae_all_iff.mpr fun i ↦ h.ae_mul_price_sub_mul_val_eq_zero hμν (hb i) (hv_int i) (hv_pos i),
    h.complementary_slackness_ae hμν, h.price_nonneg, ae_all_iff.mpr hv_nn] with
    θ hle hcs hslack hp_nn hvθ
  apply le_antisymm
  · rcases eq_or_lt_of_le hp_nn with hp0 | hp_pos
    · rw [← hp0]; exact egBidMax_nonneg (fun i ↦ (hβ_pos i).le) hvθ
    · have hsum1 : ∑ i, x i θ = 1 :=
        by linarith [(mul_eq_zero.mp hslack).resolve_left hp_pos.ne']
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [hsum1]; exact one_ne_zero)
      rw [sub_eq_zero.mp ((mul_eq_zero.mp (hcs i₀)).resolve_left hi₀)]
      exact le_egBidMax βstar (fun i ↦ v i θ) i₀
  · exact egBidMax_le_iff.mpr hle

/-- Value of `egDualObj μ b v` at `β* i = b i / fisherUtility μ (v i) (x i)`. -/
theorem IsLimitFisherEquilibrium.egDualObj_eq {ι Θ : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace Θ] {μ ν_ref : Measure Θ} {b : ι → ℝ} {v : ι → Θ → ℝ} {x : ι → Θ → ℝ}
    {p : Θ → ℝ} (h : IsLimitFisherEquilibrium μ ν_ref b v x p) (hμν : μ ≪ ν_ref)
    (hb : ∀ i, 0 < b i) (hv_nn : ∀ i, 0 ≤ᵐ[μ] v i) (hv_int : ∀ i, Integrable (v i) μ)
    (hv_pos : ∀ i, 0 < ∫ θ, v i θ ∂μ) :
    egDualObj μ b v (fun i ↦ b i / fisherUtility μ (v i) (x i)) =
      (∑ i, b i) - ∑ i, b i * Real.log (b i / fisherUtility μ (v i) (x i)) := by
  rw [egDualObj_apply, integral_congr_ae (h.price_ae_eq_egBidMax hμν hb hv_nn hv_int hv_pos).symm,
    h.integral_price_eq_sum_budget hv_int hv_pos]

private lemma limit_eg_sum_ineq {ι Θ : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Θ]
    {μ ν_ref : Measure Θ} {b : ι → ℝ} {v : ι → Θ → ℝ} {x : ι → Θ → ℝ} {p : Θ → ℝ}
    (h : IsLimitFisherEquilibrium μ ν_ref b v x p) (hμν : μ ≪ ν_ref) (hb : ∀ i, 0 < b i)
    (hv_nn : ∀ i, 0 ≤ᵐ[μ] v i) (hv_int : ∀ i, Integrable (v i) μ)
    (hv_pos : ∀ i, 0 < ∫ θ, v i θ ∂μ) {β : ι → ℝ} (hβ : ∀ i, 0 < β i) :
    ∑ i, b i * (β i / (b i / fisherUtility μ (v i) (x i))) ≤
      ∫ θ, egBidMax β (fun j ↦ v j θ) ∂μ := by
  have hu_pos : ∀ i, 0 < fisherUtility μ (v i) (x i) := fun i ↦
    h.utility_pos (hb i) (hv_int i) (hv_pos i)
  have hint_x_eg : ∀ i, Integrable (fun θ ↦ x i θ * egBidMax β (fun j ↦ v j θ)) μ := fun i ↦
    (funext fun _ ↦ mul_comm _ _ : (fun θ ↦ x i θ * _) = _) ▸
      integrable_mul_memLp_top hμν (integrable_egBidMax hv_int β) (h.demand i).memLp
  have hterm_le : ∀ i, ∫ θ, x i θ * (β i * v i θ) ∂μ ≤
      ∫ θ, x i θ * egBidMax β (fun j ↦ v j θ) ∂μ := fun i ↦ by
    refine integral_mono_ae ((funext fun _ ↦ by ring :
        (fun θ ↦ x i θ * (β i * v i θ)) = fun θ ↦ β i * (v i θ * x i θ)) ▸
      (h.demand i).integrable_utility.const_mul (β i)) (hint_x_eg i) ?_
    filter_upwards [hμν.ae_le (h.demand i).nonneg] with θ hx
    exact mul_le_mul_of_nonneg_left (le_egBidMax β (fun j ↦ v j θ) i) hx
  have hL : ∑ i, b i * (β i / (b i / fisherUtility μ (v i) (x i))) =
      ∑ i, ∫ θ, x i θ * (β i * v i θ) ∂μ := Finset.sum_congr rfl fun i _ ↦ by
    rw [show (fun θ ↦ x i θ * (β i * v i θ)) = fun θ ↦ β i * (v i θ * x i θ) from
      funext fun _ ↦ by ring, integral_const_mul, ← fisherUtility_apply]
    have h1 := (hu_pos i).ne'; have h2 := (hb i).ne'; field_simp
  have hR : ∑ i, ∫ θ, x i θ * egBidMax β (fun j ↦ v j θ) ∂μ ≤
      ∫ θ, egBidMax β (fun j ↦ v j θ) ∂μ := by
    rw [← integral_finsetSum Finset.univ fun i _ ↦ hint_x_eg i, show
      (fun θ ↦ ∑ i, x i θ * egBidMax β (fun j ↦ v j θ)) =
        fun θ ↦ (∑ i, x i θ) * egBidMax β (fun j ↦ v j θ) from
      funext fun _ ↦ by rw [Finset.sum_mul]]
    refine integral_mono_ae
      (by simpa only [Finset.sum_mul] using integrable_finsetSum Finset.univ fun i _ ↦ hint_x_eg i)
      (integrable_egBidMax hv_int β) ?_
    filter_upwards [hμν.ae_le h.sum_le_one, ae_all_iff.mpr hv_nn] with θ hsum hvθ
    exact mul_le_of_le_one_left (egBidMax_nonneg (fun j ↦ (hβ j).le) hvθ) hsum
  exact hL ▸ (Finset.sum_le_sum fun i _ ↦ hterm_le i).trans hR

private lemma eg_log_strict_ineq {ι : Type*} [Fintype ι] {b β βstar : ι → ℝ}
    (hb : ∀ i, 0 < b i) (hβ : ∀ i, 0 < β i) (hβs : ∀ i, 0 < βstar i) (hne : β ≠ βstar) :
    ∑ i, b i * (Real.log (β i) - Real.log (βstar i)) < ∑ i, b i * (β i / βstar i - 1) := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne
  refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · rw [← Real.log_div (hβ i).ne' (hβs i).ne']
    exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos (hβ i) (hβs i))) (hb i).le
  · have hdiv_ne : β i₀ / βstar i₀ ≠ 1 := fun heq ↦ hi₀ ((div_eq_one_iff_eq (hβs i₀).ne').mp heq)
    rw [← Real.log_div (hβ i₀).ne' (hβs i₀).ne']
    exact mul_lt_mul_of_pos_left
      (Real.log_lt_sub_one_of_pos (div_pos (hβ i₀) (hβs i₀)) hdiv_ne) (hb i₀)

/-- Strict uniqueness of the Eisenberg–Gale dual minimizer over `{β | ∀ i, 0 < β i}`. -/
theorem IsLimitFisherEquilibrium.egDualObj_lt {ι Θ : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace Θ] {μ ν_ref : Measure Θ} {b : ι → ℝ} {v : ι → Θ → ℝ} {x : ι → Θ → ℝ}
    {p : Θ → ℝ} (h : IsLimitFisherEquilibrium μ ν_ref b v x p) (hμν : μ ≪ ν_ref)
    (hb : ∀ i, 0 < b i) (hv_nn : ∀ i, 0 ≤ᵐ[μ] v i) (hv_int : ∀ i, Integrable (v i) μ)
    (hv_pos : ∀ i, 0 < ∫ θ, v i θ ∂μ) {β : ι → ℝ} (hβ : ∀ i, 0 < β i)
    (hne : β ≠ fun i ↦ b i / fisherUtility μ (v i) (x i)) :
    egDualObj μ b v (fun i ↦ b i / fisherUtility μ (v i) (x i)) < egDualObj μ b v β := by
  let βstar : ι → ℝ := fun i ↦ b i / fisherUtility μ (v i) (x i)
  have hβs_pos : ∀ i, 0 < βstar i := fun i ↦
    div_pos (hb i) (h.utility_pos (hb i) (hv_int i) (hv_pos i))
  have hsum_ineq := limit_eg_sum_ineq h hμν hb hv_nn hv_int hv_pos hβ
  have hlog_sum := eg_log_strict_ineq hb hβ hβs_pos hne
  simp_rw [mul_sub, Finset.sum_sub_distrib, mul_one] at hlog_sum
  rw [h.egDualObj_eq hμν hb hv_nn hv_int hv_pos, egDualObj_apply]
  dsimp only [βstar] at *; linarith

/-- Global Eisenberg–Gale dual optimality: `β* i = b i / fisherUtility μ (v i) (x i)` globally
minimizes `egDualObj μ b v` over `{β | ∀ i, 0 < β i}`. -/
theorem IsLimitFisherEquilibrium.egDualObj_le {ι Θ : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace Θ] {μ ν_ref : Measure Θ} {b : ι → ℝ} {v : ι → Θ → ℝ} {x : ι → Θ → ℝ}
    {p : Θ → ℝ} (h : IsLimitFisherEquilibrium μ ν_ref b v x p) (hμν : μ ≪ ν_ref)
    (hb : ∀ i, 0 < b i) (hv_nn : ∀ i, 0 ≤ᵐ[μ] v i) (hv_int : ∀ i, Integrable (v i) μ)
    (hv_pos : ∀ i, 0 < ∫ θ, v i θ ∂μ) {β : ι → ℝ} (hβ : ∀ i, 0 < β i) :
    egDualObj μ b v (fun i ↦ b i / fisherUtility μ (v i) (x i)) ≤ egDualObj μ b v β := by
  by_cases hne : β = fun i ↦ b i / fisherUtility μ (v i) (x i)
  · rw [hne]
  · exact (h.egDualObj_lt hμν hb hv_nn hv_int hv_pos hβ hne).le

/-- Natural box bounds on equilibrium inverse bang-per-buck multipliers whenever
`0 < ν_min ≤ ∫ θ, v i θ ∂μ`. -/
theorem IsLimitFisherEquilibrium.invBangPerBuck_bounds {ι Θ : Type*} [Fintype ι]
    [MeasurableSpace Θ] {μ ν_ref : Measure Θ} {b : ι → ℝ} {v : ι → Θ → ℝ} {x : ι → Θ → ℝ}
    {p : Θ → ℝ} (h : IsLimitFisherEquilibrium μ ν_ref b v x p) (hμν : μ ≪ ν_ref)
    (hb : ∀ k, 0 < b k) (hv_nn : ∀ k, 0 ≤ᵐ[μ] v k) (hv_int : ∀ k, Integrable (v k) μ)
    (hv_pos : ∀ k, 0 < ∫ θ, v k θ ∂μ) {i : ι} {ν_min : ℝ} (hν_pos : 0 < ν_min)
    (hν_le : ν_min ≤ ∫ θ, v i θ ∂μ) :
    b i / (∫ θ, v i θ ∂μ) ≤ b i / fisherUtility μ (v i) (x i) ∧
      b i / fisherUtility μ (v i) (x i) ≤ (∑ k, b k) / ν_min := by
  have hu_pos := h.utility_pos (hb i) (hv_int i) (hv_pos i)
  have hx_le_one : ∀ᵐ θ ∂μ, x i θ ≤ 1 := by
    filter_upwards [ae_all_iff.mpr fun k ↦ hμν.ae_le (h.demand k).nonneg,
      hμν.ae_le h.sum_le_one] with θ hnn hsum
    exact (Finset.single_le_sum (fun k _ ↦ hnn k) (Finset.mem_univ i)).trans hsum
  have hu_le : fisherUtility μ (v i) (x i) ≤ ∫ θ, v i θ ∂μ := by
    rw [fisherUtility_apply]
    refine integral_mono_ae (h.demand i).integrable_utility (hv_int i) ?_
    filter_upwards [hv_nn i, hx_le_one] with θ hvθ hx1
    exact mul_le_of_le_one_right hvθ hx1
  have hmul_le : (b i / fisherUtility μ (v i) (x i)) * (∫ θ, v i θ ∂μ) ≤ ∑ k, b k := by
    rw [← integral_const_mul, ← h.integral_price_eq_sum_budget hv_int hv_pos]
    exact integral_mono_ae ((hv_int i).const_mul _) h.integrable_price
      (h.mul_val_le_price_ae (hb i) (hv_int i) (hv_pos i))
  exact ⟨div_le_div_of_nonneg_left (hb i).le hu_pos hu_le,
    ((le_div_iff₀ (hv_pos i)).mpr hmul_le).trans
      (div_le_div_of_nonneg_left (Finset.sum_nonneg fun k _ ↦ (hb k).le) hν_pos hν_le)⟩

/-- Natural box bounds using
`ν_min = Finset.univ.inf' Finset.univ_nonempty (fun k ↦ ∫ θ, v k θ ∂μ)`. -/
theorem IsLimitFisherEquilibrium.invBangPerBuck_bounds_inf {ι Θ : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace Θ] {μ ν_ref : Measure Θ} {b : ι → ℝ} {v : ι → Θ → ℝ} {x : ι → Θ → ℝ}
    {p : Θ → ℝ} (h : IsLimitFisherEquilibrium μ ν_ref b v x p) (hμν : μ ≪ ν_ref)
    (hb : ∀ k, 0 < b k) (hv_nn : ∀ k, 0 ≤ᵐ[μ] v k) (hv_int : ∀ k, Integrable (v k) μ)
    (hv_pos : ∀ k, 0 < ∫ θ, v k θ ∂μ) (i : ι) :
    b i / (∫ θ, v i θ ∂μ) ≤ b i / fisherUtility μ (v i) (x i) ∧
      b i / fisherUtility μ (v i) (x i) ≤
        (∑ k, b k) / (Finset.univ.inf' Finset.univ_nonempty fun k ↦ ∫ θ, v k θ ∂μ) := by
  have hν_pos : 0 < Finset.univ.inf' Finset.univ_nonempty fun k ↦ ∫ θ, v k θ ∂μ := by
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun k ↦ ∫ θ, v k θ ∂μ)
    simpa [← hk] using hv_pos k
  exact h.invBangPerBuck_bounds hμν hb hv_nn hv_int hv_pos hν_pos
    (Finset.inf'_le (fun k ↦ ∫ θ, v k θ ∂μ) (Finset.mem_univ i))

end LimitFisherMarket

/-! ### 3. Finite Linear Fisher Market and Non-Vacuity Witnesses -/

section FiniteFisherMarket

/-- Finite-market linear buyer utility `σ * ∑ τ, v_i τ * x_i τ`. -/
def finiteFisherUtility {κ : Type*} [Fintype κ] (σ : ℝ) (v_i x_i : κ → ℝ) : ℝ :=
  σ * ∑ τ, v_i τ * x_i τ

/-- Unapplied definitional equality for `GameTheory.finiteFisherUtility`. -/
theorem finiteFisherUtility_def {κ : Type*} [Fintype κ] (σ : ℝ) :
    finiteFisherUtility (κ := κ) σ = fun v_i x_i ↦ σ * ∑ τ, v_i τ * x_i τ := by rfl

/-- Evaluation formula for `GameTheory.finiteFisherUtility`. -/
@[simp] theorem finiteFisherUtility_apply {κ : Type*} [Fintype κ] (σ : ℝ)
    (v_i x_i : κ → ℝ) : finiteFisherUtility σ v_i x_i = σ * ∑ τ, v_i τ * x_i τ := by rfl

/-- Finite-market linear bundle cost `σ * ∑ τ, p τ * x_i τ`. -/
def finiteFisherCost {κ : Type*} [Fintype κ] (σ : ℝ) (p x_i : κ → ℝ) : ℝ :=
  σ * ∑ τ, p τ * x_i τ

/-- Unapplied definitional equality for `GameTheory.finiteFisherCost`. -/
theorem finiteFisherCost_def {κ : Type*} [Fintype κ] (σ : ℝ) :
    finiteFisherCost (κ := κ) σ = fun p x_i ↦ σ * ∑ τ, p τ * x_i τ := by rfl

/-- Evaluation formula for `GameTheory.finiteFisherCost`. -/
@[simp] theorem finiteFisherCost_apply {κ : Type*} [Fintype κ] (σ : ℝ) (p x_i : κ → ℝ) :
    finiteFisherCost σ p x_i = σ * ∑ τ, p τ * x_i τ := by rfl

/-- Buyer demand-set membership in a finite linear Fisher market with weight `σ`. -/
def InFiniteFisherDemand {κ : Type*} [Fintype κ] (σ b_i : ℝ) (v_i p x_i : κ → ℝ) : Prop :=
  (∀ τ, 0 ≤ x_i τ) ∧ finiteFisherCost σ p x_i ≤ b_i ∧
    ∀ y : κ → ℝ, (∀ τ, 0 ≤ y τ) → finiteFisherCost σ p y ≤ b_i →
      finiteFisherUtility σ v_i y ≤ finiteFisherUtility σ v_i x_i

/-- Definitional equality for `GameTheory.InFiniteFisherDemand`. -/
theorem inFiniteFisherDemand_def {κ : Type*} [Fintype κ] (σ b_i : ℝ) (v_i p x_i : κ → ℝ) :
    InFiniteFisherDemand σ b_i v_i p x_i =
      ((∀ τ, 0 ≤ x_i τ) ∧ finiteFisherCost σ p x_i ≤ b_i ∧
        ∀ y : κ → ℝ, (∀ τ, 0 ≤ y τ) → finiteFisherCost σ p y ≤ b_i →
          finiteFisherUtility σ v_i y ≤ finiteFisherUtility σ v_i x_i) := by rfl

/-- Logical characterization of `GameTheory.InFiniteFisherDemand`. -/
@[simp] theorem inFiniteFisherDemand_iff {κ : Type*} [Fintype κ] {σ b_i : ℝ}
    {v_i p x_i : κ → ℝ} :
    InFiniteFisherDemand σ b_i v_i p x_i ↔
      (∀ τ, 0 ≤ x_i τ) ∧ finiteFisherCost σ p x_i ≤ b_i ∧
        ∀ y : κ → ℝ, (∀ τ, 0 ≤ y τ) → finiteFisherCost σ p y ≤ b_i →
          finiteFisherUtility σ v_i y ≤ finiteFisherUtility σ v_i x_i := by rfl

/-- Coordinate nonnegativity of a demanded finite bundle. -/
theorem InFiniteFisherDemand.nonneg {κ : Type*} [Fintype κ] {σ b_i : ℝ} {v_i p x_i : κ → ℝ}
    (h : InFiniteFisherDemand σ b_i v_i p x_i) (τ : κ) : 0 ≤ x_i τ := h.1 τ

/-- Budget constraint `finiteFisherCost σ p x_i ≤ b_i` of a demanded finite bundle. -/
theorem InFiniteFisherDemand.cost_le {κ : Type*} [Fintype κ] {σ b_i : ℝ} {v_i p x_i : κ → ℝ}
    (h : InFiniteFisherDemand σ b_i v_i p x_i) : finiteFisherCost σ p x_i ≤ b_i := h.2.1

/-- Utility optimality of `x_i` over budget-feasible nonnegative finite bundles. -/
theorem InFiniteFisherDemand.utility_le {κ : Type*} [Fintype κ] {σ b_i : ℝ} {v_i p x_i : κ → ℝ}
    (h : InFiniteFisherDemand σ b_i v_i p x_i) {y : κ → ℝ} (hy_nn : ∀ τ, 0 ≤ y τ)
    (hy_cost : finiteFisherCost σ p y ≤ b_i) :
    finiteFisherUtility σ v_i y ≤ finiteFisherUtility σ v_i x_i := h.2.2 y hy_nn hy_cost

/-- Equilibrium predicate for a finite linear Fisher market with good weight `σ`. -/
def IsFiniteFisherEquilibrium {ι κ : Type*} [Fintype ι] [Fintype κ] (σ : ℝ)
    (b : ι → ℝ) (v : ι → κ → ℝ) (x : ι → κ → ℝ) (p : κ → ℝ) : Prop :=
  (∀ i, InFiniteFisherDemand σ (b i) (v i) p (x i)) ∧
    (∀ τ, ∑ i, x i τ ≤ 1) ∧ (∀ τ, 0 ≤ p τ) ∧ ∀ τ, p τ * (1 - ∑ i, x i τ) = 0

/-- Definitional equality for `GameTheory.IsFiniteFisherEquilibrium`. -/
theorem isFiniteFisherEquilibrium_def {ι κ : Type*} [Fintype ι] [Fintype κ] (σ : ℝ)
    (b : ι → ℝ) (v : ι → κ → ℝ) (x : ι → κ → ℝ) (p : κ → ℝ) :
    IsFiniteFisherEquilibrium σ b v x p =
      ((∀ i, InFiniteFisherDemand σ (b i) (v i) p (x i)) ∧
        (∀ τ, ∑ i, x i τ ≤ 1) ∧ (∀ τ, 0 ≤ p τ) ∧ ∀ τ, p τ * (1 - ∑ i, x i τ) = 0) := by rfl

/-- Logical characterization of `GameTheory.IsFiniteFisherEquilibrium`. -/
@[simp] theorem isFiniteFisherEquilibrium_iff {ι κ : Type*} [Fintype ι] [Fintype κ] {σ : ℝ}
    {b : ι → ℝ} {v : ι → κ → ℝ} {x : ι → κ → ℝ} {p : κ → ℝ} :
    IsFiniteFisherEquilibrium σ b v x p ↔
      (∀ i, InFiniteFisherDemand σ (b i) (v i) p (x i)) ∧
        (∀ τ, ∑ i, x i τ ≤ 1) ∧ (∀ τ, 0 ≤ p τ) ∧ ∀ τ, p τ * (1 - ∑ i, x i τ) = 0 := by rfl

/-- Demand-set membership of buyer `i` in a finite Fisher equilibrium. -/
theorem IsFiniteFisherEquilibrium.demand {ι κ : Type*} [Fintype ι] [Fintype κ] {σ : ℝ}
    {b : ι → ℝ} {v : ι → κ → ℝ} {x : ι → κ → ℝ} {p : κ → ℝ}
    (h : IsFiniteFisherEquilibrium σ b v x p) (i : ι) :
    InFiniteFisherDemand σ (b i) (v i) p (x i) := h.1 i

/-- Supply constraint `∑ i, x i τ ≤ 1` for every good `τ`. -/
theorem IsFiniteFisherEquilibrium.sum_le_one {ι κ : Type*} [Fintype ι] [Fintype κ] {σ : ℝ}
    {b : ι → ℝ} {v : ι → κ → ℝ} {x : ι → κ → ℝ} {p : κ → ℝ}
    (h : IsFiniteFisherEquilibrium σ b v x p) (τ : κ) : ∑ i, x i τ ≤ 1 := h.2.1 τ

/-- Nonnegativity of equilibrium price `p τ`. -/
theorem IsFiniteFisherEquilibrium.price_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ] {σ : ℝ}
    {b : ι → ℝ} {v : ι → κ → ℝ} {x : ι → κ → ℝ} {p : κ → ℝ}
    (h : IsFiniteFisherEquilibrium σ b v x p) (τ : κ) : 0 ≤ p τ := h.2.2.1 τ

/-- Pointwise complementary slackness `p τ * (1 - ∑ i, x i τ) = 0`. -/
theorem IsFiniteFisherEquilibrium.complementary_slackness {ι κ : Type*} [Fintype ι] [Fintype κ]
    {σ : ℝ} {b : ι → ℝ} {v : ι → κ → ℝ} {x : ι → κ → ℝ} {p : κ → ℝ}
    (h : IsFiniteFisherEquilibrium σ b v x p) (τ : κ) :
    p τ * (1 - ∑ i, x i τ) = 0 := h.2.2.2 τ

private lemma forall_of_ae_smul_count {κ : Type*} [MeasurableSpace κ] [MeasurableSingletonClass κ]
    {σ : ℝ} (hσ : 0 < σ) {P : κ → Prop}
    (hP : ∀ᵐ τ ∂(ENNReal.ofReal σ • (Measure.count : Measure κ)), P τ) (τ : κ) : P τ := by
  by_contra hnot
  have hle : ENNReal.ofReal σ ≤ 0 := by
    calc ENNReal.ofReal σ = (ENNReal.ofReal σ • (Measure.count : Measure κ)) {τ} := by
          simp [smul_apply]
      _ ≤ (ENNReal.ofReal σ • (Measure.count : Measure κ)) {a | ¬ P a} :=
          measure_mono (Set.singleton_subset_iff.mpr hnot)
      _ = 0 := ae_iff.mp hP
  exact (ENNReal.ofReal_pos.mpr hσ).not_ge hle

private lemma fisherUtility_smul_count {κ : Type*} [Fintype κ] [MeasurableSpace κ]
    [MeasurableSingletonClass κ] {σ : ℝ} (hσ : 0 ≤ σ) (v_i x_i : κ → ℝ) :
    fisherUtility (ENNReal.ofReal σ • Measure.count) v_i x_i = finiteFisherUtility σ v_i x_i := by
  rw [fisherUtility_apply, finiteFisherUtility_apply, integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_ofReal hσ, integral_count]

private lemma fisherCost_smul_count {κ : Type*} [Fintype κ] [MeasurableSpace κ]
    [MeasurableSingletonClass κ] {σ : ℝ} (hσ : 0 ≤ σ) (p x_i : κ → ℝ) :
    fisherCost (ENNReal.ofReal σ • Measure.count) p x_i = finiteFisherCost σ p x_i := by
  rw [fisherCost_apply, finiteFisherCost_apply, integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_ofReal hσ, integral_count]

private lemma egDualObj_smul_count {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ] {σ : ℝ} (hσ : 0 ≤ σ) (b : ι → ℝ)
    (v : ι → κ → ℝ) (β : ι → ℝ) :
    egDualObj (ENNReal.ofReal σ • Measure.count) b v β = egFiniteDualObj σ b v β := by
  rw [egDualObj_apply, egFiniteDualObj_apply, integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_ofReal hσ, integral_count]

private lemma memLp_top_count {κ : Type*} [Finite κ] [MeasurableSpace κ]
    [MeasurableSingletonClass κ] (y : κ → ℝ) : MemLp y ⊤ Measure.count := by
  let _ := Fintype.ofFinite κ
  have : DiscreteMeasurableSpace κ := ⟨fun s ↦ s.toFinite.measurableSet⟩
  exact memLp_top_of_bound (Measurable.aestronglyMeasurable .of_discrete) (∑ τ, ‖y τ‖)
    (Filter.Eventually.of_forall fun τ ↦
      Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ τ))

private lemma integrable_smul_count {κ : Type*} [Finite κ] [MeasurableSpace κ]
    [MeasurableSingletonClass κ] {σ : ℝ} (f : κ → ℝ) :
    Integrable f (ENNReal.ofReal σ • Measure.count) :=
  Integrable.of_finite.smul_measure ENNReal.ofReal_ne_top

private lemma integral_smul_count_eq {κ : Type*} [Fintype κ] [MeasurableSpace κ]
    [MeasurableSingletonClass κ] {σ : ℝ} (hσ : 0 ≤ σ) (f : κ → ℝ) :
    ∫ τ, f τ ∂(ENNReal.ofReal σ • Measure.count) = σ * ∑ τ, f τ := by
  rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal hσ, integral_count]

private lemma integral_smul_count_pos {κ : Type*} [Fintype κ] [MeasurableSpace κ]
    [MeasurableSingletonClass κ] {σ : ℝ} (hσ : 0 < σ) {f : κ → ℝ} (hf : 0 < ∑ τ, f τ) :
    0 < ∫ τ, f τ ∂(ENNReal.ofReal σ • Measure.count) := by
  rw [integral_smul_count_eq hσ.le]; exact mul_pos hσ hf

private lemma smul_count_ac_count {κ : Type*} [MeasurableSpace κ] (σ : ℝ) :
    ENNReal.ofReal σ • (Measure.count : Measure κ) ≪ Measure.count :=
  fun _ hs ↦ by simp [smul_apply, hs]

private lemma IsFiniteFisherEquilibrium.toLimit {ι κ : Type*} [Fintype ι] [Fintype κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ] {σ : ℝ} (hσ : 0 < σ) {b : ι → ℝ}
    {v : ι → κ → ℝ} {x : ι → κ → ℝ} {p : κ → ℝ} (h : IsFiniteFisherEquilibrium σ b v x p) :
    IsLimitFisherEquilibrium (ENNReal.ofReal σ • Measure.count) Measure.count b v x p := by
  refine IsLimitFisherEquilibrium.of_pointwise (fun i ↦ ?_) h.sum_le_one h.price_nonneg
    (integrable_smul_count p) h.complementary_slackness
  have hd := h.demand i
  refine ⟨Filter.Eventually.of_forall hd.nonneg, memLp_top_count (x i),
    integrable_smul_count _, integrable_smul_count _,
    (fisherCost_smul_count hσ.le p (x i)).symm ▸ hd.cost_le,
    fun y hy_nn _ _ _ hy_cost ↦ ?_⟩
  rw [fisherCost_smul_count hσ.le] at hy_cost
  rw [fisherUtility_smul_count hσ.le, fisherUtility_smul_count hσ.le]
  have hy' : ∀ᵐ τ ∂(ENNReal.ofReal 1 • (Measure.count : Measure κ)), 0 ≤ y τ := by
    simpa [Filter.EventuallyLE] using hy_nn
  exact hd.utility_le (forall_of_ae_smul_count zero_lt_one hy') hy_cost

/-- Strict positivity of finite-market equilibrium utility. -/
theorem IsFiniteFisherEquilibrium.utility_pos {ι κ : Type*} [Fintype ι] [Fintype κ] {σ : ℝ}
    {b : ι → ℝ} {v : ι → κ → ℝ} {x : ι → κ → ℝ} {p : κ → ℝ}
    (h : IsFiniteFisherEquilibrium σ b v x p) (hσ : 0 < σ) {i : ι} (hb : 0 < b i)
    (hv_pos : 0 < ∑ τ, v i τ) : 0 < finiteFisherUtility σ (v i) (x i) := by
  let _ : MeasurableSpace κ := ⊤; let _ : MeasurableSingletonClass κ := ⟨fun _ ↦ trivial⟩
  rw [← fisherUtility_smul_count hσ.le]
  exact (h.toLimit hσ).utility_pos hb (integrable_smul_count _) (integral_smul_count_pos hσ hv_pos)

/-- Budget exhaustion in finite linear Fisher equilibria: `finiteFisherCost σ p (x i) = b i`. -/
theorem IsFiniteFisherEquilibrium.budget_exhausted {ι κ : Type*} [Fintype ι] [Fintype κ] {σ : ℝ}
    {b : ι → ℝ} {v : ι → κ → ℝ} {x : ι → κ → ℝ} {p : κ → ℝ}
    (h : IsFiniteFisherEquilibrium σ b v x p) (hσ : 0 < σ) {i : ι}
    (hv_pos : 0 < ∑ τ, v i τ) : finiteFisherCost σ p (x i) = b i := by
  let _ : MeasurableSpace κ := ⊤; let _ : MeasurableSingletonClass κ := ⟨fun _ ↦ trivial⟩
  rw [← fisherCost_smul_count hσ.le]
  exact (h.toLimit hσ).budget_exhausted (integrable_smul_count _)
    (integral_smul_count_pos hσ hv_pos)

/-- Aggregate price equals the sum of buyer budgets in finite linear Fisher equilibria:
`σ * ∑ τ, p τ = ∑ i, b i`. -/
theorem IsFiniteFisherEquilibrium.sum_price_eq_sum_budget {ι κ : Type*} [Fintype ι] [Fintype κ]
    {σ : ℝ} {b : ι → ℝ} {v : ι → κ → ℝ} {x : ι → κ → ℝ} {p : κ → ℝ}
    (h : IsFiniteFisherEquilibrium σ b v x p) (hσ : 0 < σ)
    (hv_pos : ∀ i, 0 < ∑ τ, v i τ) : σ * ∑ τ, p τ = ∑ i, b i := by
  let _ : MeasurableSpace κ := ⊤; let _ : MeasurableSingletonClass κ := ⟨fun _ ↦ trivial⟩
  rw [← integral_smul_count_eq hσ.le p]
  exact (h.toLimit hσ).integral_price_eq_sum_budget (fun _ ↦ integrable_smul_count _)
    (fun i ↦ integral_smul_count_pos hσ (hv_pos i))

/-- First Welfare Theorem (Pareto optimality) for finite linear Fisher equilibria. -/
theorem IsFiniteFisherEquilibrium.pareto_optimal {ι κ : Type*} [Fintype ι] [Fintype κ] {σ : ℝ}
    {b : ι → ℝ} {v : ι → κ → ℝ} {x : ι → κ → ℝ} {p : κ → ℝ}
    (h : IsFiniteFisherEquilibrium σ b v x p) (hσ : 0 < σ)
    (hv_pos : ∀ i, 0 < ∑ τ, v i τ) {x' : ι → κ → ℝ} (hx'_nn : ∀ i τ, 0 ≤ x' i τ)
    (hx'_sum : ∀ τ, ∑ i, x' i τ ≤ 1)
    (hge : ∀ i, finiteFisherUtility σ (v i) (x i) ≤ finiteFisherUtility σ (v i) (x' i)) :
    ¬ ∃ i₀, finiteFisherUtility σ (v i₀) (x i₀) < finiteFisherUtility σ (v i₀) (x' i₀) := by
  let _ : MeasurableSpace κ := ⊤; let _ : MeasurableSingletonClass κ := ⟨fun _ ↦ trivial⟩
  simp_rw [← fisherUtility_smul_count hσ.le] at hge ⊢
  exact (h.toLimit hσ).pareto_optimal (smul_count_ac_count σ) (fun _ ↦ integrable_smul_count _)
    (fun i ↦ integral_smul_count_pos hσ (hv_pos i))
    (fun i ↦ Filter.Eventually.of_forall (hx'_nn i)) (fun i ↦ memLp_top_count (x' i))
    (Filter.Eventually.of_forall hx'_sum) hge

/-- Envy-freeness in finite linear Fisher equilibria. -/
theorem IsFiniteFisherEquilibrium.envy_free {ι κ : Type*} [Fintype ι] [Fintype κ] {σ : ℝ}
    {b : ι → ℝ} {v : ι → κ → ℝ} {x : ι → κ → ℝ} {p : κ → ℝ}
    (h : IsFiniteFisherEquilibrium σ b v x p) {i j : ι} (hbi : 0 < b i) (hbj : 0 < b j) :
    finiteFisherUtility σ (v i) (x j) / b j ≤ finiteFisherUtility σ (v i) (x i) / b i := by
  let c : ℝ := b i / b j
  have hc_nn : 0 ≤ c := div_nonneg hbi.le hbj.le
  have hcmul : ∀ f : κ → ℝ, σ * ∑ τ, f τ * (c * x j τ) = c * (σ * ∑ τ, f τ * x j τ) :=
    fun f ↦ by simp_rw [← mul_assoc, mul_comm (f _) c, mul_assoc, ← Finset.mul_sum]; ring
  have hy_cost : finiteFisherCost σ p (fun τ ↦ c * x j τ) ≤ b i := by
    rw [finiteFisherCost_apply, hcmul]
    exact (mul_le_mul_of_nonneg_left (h.demand j).cost_le hc_nn).trans_eq
      (by dsimp [c]; field_simp)
  have hle := (h.demand i).utility_le (fun τ ↦ mul_nonneg hc_nn ((h.demand j).nonneg τ)) hy_cost
  rw [finiteFisherUtility_apply, hcmul, ← finiteFisherUtility_apply] at hle
  have hdiv := div_le_div_of_nonneg_right hle hbi.le
  rwa [show c * finiteFisherUtility σ (v i) (x j) / b i =
    finiteFisherUtility σ (v i) (x j) / b j by dsimp [c]; field_simp] at hdiv

/-- Proportionality in finite linear Fisher equilibria. -/
theorem IsFiniteFisherEquilibrium.proportional {ι κ : Type*} [Fintype ι] [Fintype κ] {σ : ℝ}
    {b : ι → ℝ} {v : ι → κ → ℝ} {x : ι → κ → ℝ} {p : κ → ℝ}
    (h : IsFiniteFisherEquilibrium σ b v x p) (hb : ∀ k, 0 ≤ b k) (i : ι) :
    (b i / ∑ k, b k) * (σ * ∑ τ, v i τ) ≤ finiteFisherUtility σ (v i) (x i) := by
  by_cases hsum_pos : 0 < ∑ k, b k
  · let c : ℝ := b i / ∑ k, b k
    have hc_nn : 0 ≤ c := div_nonneg (hb i) hsum_pos.le
    have hp_le : σ * ∑ τ, p τ ≤ ∑ k, b k := by
      have hslack : ∑ τ, p τ = ∑ τ, ∑ k, p τ * x k τ := Finset.sum_congr rfl fun τ _ ↦
        (sub_eq_zero.mp (by simpa [mul_sub] using h.complementary_slackness τ)).trans
          (Finset.mul_sum ..)
      calc σ * ∑ τ, p τ = ∑ k, finiteFisherCost σ p (x k) := by
            rw [hslack, Finset.sum_comm, Finset.mul_sum]; rfl
        _ ≤ ∑ k, b k := Finset.sum_le_sum fun k _ ↦ (h.demand k).cost_le
    have hcost : finiteFisherCost σ p (fun _ ↦ c) ≤ b i := by
      rw [finiteFisherCost_apply, ← Finset.sum_mul, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_right hp_le hc_nn).trans_eq (by dsimp [c]; field_simp)
    have hle := (h.demand i).utility_le (fun _ ↦ hc_nn) hcost
    rw [finiteFisherUtility_apply, ← Finset.sum_mul] at hle
    exact le_trans (le_of_eq (by dsimp [c]; ring)) hle
  · have hbi_zero : b i = 0 := by
      linarith [Finset.single_le_sum (fun k _ ↦ hb k) (Finset.mem_univ i), hb i]
    simpa [hbi_zero, finiteFisherUtility_apply] using
      (h.demand i).utility_le (fun _ ↦ le_rfl) (by simp [finiteFisherCost_apply, hbi_zero])

/-- Valuation scale invariance for finite linear Fisher equilibria. -/
theorem IsFiniteFisherEquilibrium.scale_valuations {ι κ : Type*} [Fintype ι] [Fintype κ] {σ : ℝ}
    {b : ι → ℝ} {v : ι → κ → ℝ} {x : ι → κ → ℝ} {p : κ → ℝ}
    (h : IsFiniteFisherEquilibrium σ b v x p) {α : ι → ℝ} (hα : ∀ i, 0 < α i) :
    IsFiniteFisherEquilibrium σ b (fun i τ ↦ α i * v i τ) x p := by
  refine ⟨fun i ↦ ?_, h.sum_le_one, h.price_nonneg, h.complementary_slackness⟩
  have hd := h.demand i
  refine ⟨hd.nonneg, hd.cost_le, fun y hy_nn hy_cost ↦ ?_⟩
  have hu : ∀ z : κ → ℝ, finiteFisherUtility σ (fun τ ↦ α i * v i τ) z =
      α i * finiteFisherUtility σ (v i) z := fun z ↦ by
    simp_rw [finiteFisherUtility_apply, mul_assoc, ← Finset.mul_sum]; ring
  rw [hu y, hu (x i)]
  exact mul_le_mul_of_nonneg_left (hd.utility_le hy_nn hy_cost) (hα i).le

/-- Budget and supply scale invariance for finite linear Fisher equilibria. -/
theorem IsFiniteFisherEquilibrium.scale_budget_supply {ι κ : Type*} [Fintype ι] [Fintype κ]
    {σ : ℝ} {b : ι → ℝ} {v : ι → κ → ℝ} {x : ι → κ → ℝ} {p : κ → ℝ}
    (h : IsFiniteFisherEquilibrium σ b v x p) {α₁ α₂ : ℝ} (hα₁ : 0 < α₁)
    (hα₂ : 0 < α₂) :
    IsFiniteFisherEquilibrium (α₂ * σ) (fun i ↦ α₁ * b i) v x (fun τ ↦ (α₁ / α₂) * p τ) := by
  let p' : κ → ℝ := fun τ ↦ (α₁ / α₂) * p τ
  have hcost_eq : ∀ z : κ → ℝ, finiteFisherCost (α₂ * σ) p' z = α₁ * finiteFisherCost σ p z :=
    fun z ↦ by
      simp_rw [finiteFisherCost_apply, p', mul_assoc, ← Finset.mul_sum]
      have hne := hα₂.ne'; field_simp
  refine ⟨fun i ↦ ?_, h.sum_le_one,
    fun τ ↦ mul_nonneg (div_nonneg hα₁.le hα₂.le) (h.price_nonneg τ),
    fun τ ↦ by dsimp [p']; rw [mul_assoc, h.complementary_slackness τ, mul_zero]⟩
  have hd := h.demand i
  refine ⟨hd.nonneg, by rw [hcost_eq]; exact mul_le_mul_of_nonneg_left hd.cost_le hα₁.le,
    fun y hy_nn hy_cost ↦ ?_⟩
  rw [hcost_eq] at hy_cost
  rw [finiteFisherUtility_apply, finiteFisherUtility_apply, mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (by simpa [finiteFisherUtility_apply] using
      hd.utility_le hy_nn ((mul_le_mul_iff_right₀ hα₁).mp hy_cost)) hα₂.le

/-- Equilibrium KKT valuation-to-price upper bound in finite linear Fisher markets. -/
theorem IsFiniteFisherEquilibrium.mul_val_le_price {ι κ : Type*} [Fintype ι] [Fintype κ]
    {σ : ℝ} {b : ι → ℝ} {v : ι → κ → ℝ} {x : ι → κ → ℝ} {p : κ → ℝ}
    (h : IsFiniteFisherEquilibrium σ b v x p) (hσ : 0 < σ) {i : ι} (hb : 0 < b i)
    (hv_pos : 0 < ∑ τ, v i τ) (τ₀ : κ) :
    (b i / finiteFisherUtility σ (v i) (x i)) * v i τ₀ ≤ p τ₀ := by
  let _ : MeasurableSpace κ := ⊤; let _ : MeasurableSingletonClass κ := ⟨fun _ ↦ trivial⟩
  rw [← fisherUtility_smul_count hσ.le]
  exact forall_of_ae_smul_count hσ ((h.toLimit hσ).mul_val_le_price_ae hb
    (integrable_smul_count _) (integral_smul_count_pos hσ hv_pos)) τ₀

/-- Finite equilibrium price equals the Eisenberg–Gale maximum bid at every good `τ : κ`. -/
theorem IsFiniteFisherEquilibrium.price_eq_egBidMax {ι κ : Type*} [Fintype ι] [Nonempty ι]
    [Fintype κ] {σ : ℝ} {b : ι → ℝ} {v : ι → κ → ℝ} {x : ι → κ → ℝ} {p : κ → ℝ}
    (h : IsFiniteFisherEquilibrium σ b v x p) (hσ : 0 < σ) (hb : ∀ i, 0 < b i)
    (hv_nn : ∀ i τ, 0 ≤ v i τ) (hv_pos : ∀ i, 0 < ∑ τ, v i τ) (τ : κ) :
    p τ = egBidMax (fun i ↦ b i / finiteFisherUtility σ (v i) (x i)) (fun i ↦ v i τ) := by
  let _ : MeasurableSpace κ := ⊤; let _ : MeasurableSingletonClass κ := ⟨fun _ ↦ trivial⟩
  simp_rw [← fisherUtility_smul_count hσ.le]
  exact forall_of_ae_smul_count hσ ((h.toLimit hσ).price_ae_eq_egBidMax (smul_count_ac_count σ)
    hb (fun i ↦ Filter.Eventually.of_forall (hv_nn i)) (fun _ ↦ integrable_smul_count _)
    (fun i ↦ integral_smul_count_pos hσ (hv_pos i))) τ

/-- Value of `egFiniteDualObj σ b v` at `β* i = b i / finiteFisherUtility σ (v i) (x i)`. -/
theorem IsFiniteFisherEquilibrium.egFiniteDualObj_eq {ι κ : Type*} [Fintype ι] [Nonempty ι]
    [Fintype κ] {σ : ℝ} {b : ι → ℝ} {v : ι → κ → ℝ} {x : ι → κ → ℝ} {p : κ → ℝ}
    (h : IsFiniteFisherEquilibrium σ b v x p) (hσ : 0 < σ) (hb : ∀ i, 0 < b i)
    (hv_nn : ∀ i τ, 0 ≤ v i τ) (hv_pos : ∀ i, 0 < ∑ τ, v i τ) :
    egFiniteDualObj σ b v (fun i ↦ b i / finiteFisherUtility σ (v i) (x i)) =
      (∑ i, b i) - ∑ i, b i * Real.log (b i / finiteFisherUtility σ (v i) (x i)) := by
  let _ : MeasurableSpace κ := ⊤; let _ : MeasurableSingletonClass κ := ⟨fun _ ↦ trivial⟩
  simp_rw [← fisherUtility_smul_count hσ.le, ← egDualObj_smul_count hσ.le]
  exact (h.toLimit hσ).egDualObj_eq (smul_count_ac_count σ) hb
    (fun i ↦ Filter.Eventually.of_forall (hv_nn i)) (fun _ ↦ integrable_smul_count _)
    (fun i ↦ integral_smul_count_pos hσ (hv_pos i))

/-- Strict uniqueness of the finite Eisenberg–Gale dual minimizer over `{β | ∀ i, 0 < β i}`. -/
theorem IsFiniteFisherEquilibrium.egFiniteDualObj_lt {ι κ : Type*} [Fintype ι] [Nonempty ι]
    [Fintype κ] {σ : ℝ} {b : ι → ℝ} {v : ι → κ → ℝ} {x : ι → κ → ℝ} {p : κ → ℝ}
    (h : IsFiniteFisherEquilibrium σ b v x p) (hσ : 0 < σ) (hb : ∀ i, 0 < b i)
    (hv_nn : ∀ i τ, 0 ≤ v i τ) (hv_pos : ∀ i, 0 < ∑ τ, v i τ)
    {β : ι → ℝ} (hβ : ∀ i, 0 < β i)
    (hne : β ≠ fun i ↦ b i / finiteFisherUtility σ (v i) (x i)) :
    egFiniteDualObj σ b v (fun i ↦ b i / finiteFisherUtility σ (v i) (x i)) <
      egFiniteDualObj σ b v β := by
  let _ : MeasurableSpace κ := ⊤; let _ : MeasurableSingletonClass κ := ⟨fun _ ↦ trivial⟩
  simp_rw [← fisherUtility_smul_count hσ.le, ← egDualObj_smul_count hσ.le] at hne ⊢
  exact (h.toLimit hσ).egDualObj_lt (smul_count_ac_count σ) hb
    (fun i ↦ Filter.Eventually.of_forall (hv_nn i)) (fun _ ↦ integrable_smul_count _)
    (fun i ↦ integral_smul_count_pos hσ (hv_pos i)) hβ hne

/-- Global optimality of `β*` for `egFiniteDualObj σ b v` over `{β | ∀ i, 0 < β i}`. -/
theorem IsFiniteFisherEquilibrium.egFiniteDualObj_le {ι κ : Type*} [Fintype ι] [Nonempty ι]
    [Fintype κ] {σ : ℝ} {b : ι → ℝ} {v : ι → κ → ℝ} {x : ι → κ → ℝ} {p : κ → ℝ}
    (h : IsFiniteFisherEquilibrium σ b v x p) (hσ : 0 < σ) (hb : ∀ i, 0 < b i)
    (hv_nn : ∀ i τ, 0 ≤ v i τ) (hv_pos : ∀ i, 0 < ∑ τ, v i τ)
    {β : ι → ℝ} (hβ : ∀ i, 0 < β i) :
    egFiniteDualObj σ b v (fun i ↦ b i / finiteFisherUtility σ (v i) (x i)) ≤
      egFiniteDualObj σ b v β := by
  by_cases hne : β = fun i ↦ b i / finiteFisherUtility σ (v i) (x i)
  · rw [hne]
  · exact (h.egFiniteDualObj_lt hσ hb hv_nn hv_pos hβ hne).le

/-- Natural box bounds on finite-market inverse bang-per-buck multipliers. -/
theorem IsFiniteFisherEquilibrium.invBangPerBuck_bounds {ι κ : Type*} [Fintype ι] [Fintype κ]
    {σ : ℝ} {b : ι → ℝ} {v : ι → κ → ℝ} {x : ι → κ → ℝ} {p : κ → ℝ}
    (h : IsFiniteFisherEquilibrium σ b v x p) (hσ : 0 < σ) (hb : ∀ k, 0 < b k)
    (hv_nn : ∀ k τ, 0 ≤ v k τ) (hv_pos : ∀ k, 0 < ∑ τ, v k τ) {i : ι} {ν_min : ℝ}
    (hν_pos : 0 < ν_min) (hν_le : ν_min ≤ σ * ∑ τ, v i τ) :
    b i / (σ * ∑ τ, v i τ) ≤ b i / finiteFisherUtility σ (v i) (x i) ∧
      b i / finiteFisherUtility σ (v i) (x i) ≤ (∑ k, b k) / ν_min := by
  let _ : MeasurableSpace κ := ⊤; let _ : MeasurableSingletonClass κ := ⟨fun _ ↦ trivial⟩
  simp_rw [← integral_smul_count_eq hσ.le, ← fisherUtility_smul_count hσ.le] at hν_le ⊢
  exact (h.toLimit hσ).invBangPerBuck_bounds (smul_count_ac_count σ) hb
    (fun k ↦ Filter.Eventually.of_forall (hv_nn k)) (fun _ ↦ integrable_smul_count _)
    (fun k ↦ integral_smul_count_pos hσ (hv_pos k)) hν_pos hν_le

/-- Natural box bounds for finite markets using
`ν_min = Finset.univ.inf' Finset.univ_nonempty (fun k ↦ σ * ∑ τ, v k τ)`. -/
theorem IsFiniteFisherEquilibrium.invBangPerBuck_bounds_inf {ι κ : Type*} [Fintype ι] [Nonempty ι]
    [Fintype κ] {σ : ℝ} {b : ι → ℝ} {v : ι → κ → ℝ} {x : ι → κ → ℝ} {p : κ → ℝ}
    (h : IsFiniteFisherEquilibrium σ b v x p) (hσ : 0 < σ) (hb : ∀ k, 0 < b k)
    (hv_nn : ∀ k τ, 0 ≤ v k τ) (hv_pos : ∀ k, 0 < ∑ τ, v k τ) (i : ι) :
    b i / (σ * ∑ τ, v i τ) ≤ b i / finiteFisherUtility σ (v i) (x i) ∧
      b i / finiteFisherUtility σ (v i) (x i) ≤
        (∑ k, b k) / (Finset.univ.inf' Finset.univ_nonempty fun k ↦ σ * ∑ τ, v k τ) := by
  have hν_pos : 0 < Finset.univ.inf' Finset.univ_nonempty fun k ↦ σ * ∑ τ, v k τ := by
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun k ↦ σ * ∑ τ, v k τ)
    simpa [← hk] using mul_pos hσ (hv_pos k)
  exact h.invBangPerBuck_bounds hσ hb hv_nn hv_pos hν_pos
    (Finset.inf'_le (fun k ↦ σ * ∑ τ, v k τ) (Finset.mem_univ i))

/-- Explicit asymmetric `Fin 2` finite Fisher equilibrium non-vacuity witness with budgets
`![1, 2]`, valuations `![![2, 1], ![1, 2]]`, allocations `![![1, 0], ![0, 1]]`, and prices
`![1, 2]`. -/
theorem isFiniteFisherEquilibrium_finTwo_witness :
    IsFiniteFisherEquilibrium (ι := Fin 2) (κ := Fin 2) 1 ![1, 2]
      ![![2, 1], ![1, 2]] ![![1, 0], ![0, 1]] ![1, 2] := by
  refine ⟨fun i ↦ ?_, fun τ ↦ by fin_cases τ <;> simp [Fin.sum_univ_two],
    fun τ ↦ by fin_cases τ <;> norm_num, fun τ ↦ by fin_cases τ <;> simp [Fin.sum_univ_two]⟩
  fin_cases i <;>
    refine ⟨fun τ ↦ by fin_cases τ <;> norm_num,
      by simp [finiteFisherCost_apply, Fin.sum_univ_two], fun y hy_nn hy_cost ↦ ?_⟩
  · simp only [finiteFisherCost_apply, finiteFisherUtility_apply, Fin.sum_univ_two,
      one_mul] at hy_cost ⊢
    norm_num at hy_cost ⊢; linarith [hy_nn 1]
  · simp only [finiteFisherCost_apply, finiteFisherUtility_apply, Fin.sum_univ_two,
      one_mul] at hy_cost ⊢
    norm_num at hy_cost ⊢; linarith

/-- Explicit asymmetric `Fin 2` continuum (limit) Fisher equilibrium non-vacuity witness over
`Measure.count` on `Fin 2`. -/
theorem isLimitFisherEquilibrium_finTwo_witness :
    IsLimitFisherEquilibrium (ι := Fin 2) (Θ := Fin 2) Measure.count Measure.count
      ![1, 2] ![![2, 1], ![1, 2]] ![![1, 0], ![0, 1]] ![1, 2] := by
  simpa using isFiniteFisherEquilibrium_finTwo_witness.toLimit zero_lt_one

end FiniteFisherMarket

end GameTheory
