/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Process.Filtration

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Essential Infimum Sublevels and the Solis–Wets Random Search Convergence Theorem

Reusable probability-one convergence theory for monotone random search optimization on arbitrary
measurable spaces (`Optimization.RandomSearch`), following Solis and Wets (1981):

1. **Essential infimum and optimality regions**: `Optimization.RandomSearch.essentialInfOn`
   (wrapping `essInf` over the restricted measure `ν.restrict S`),
   `Optimization.RandomSearch.essentialInfSublevel` ($R_{\varepsilon, M}$), and positivity of the
   reference measure $\nu(R_{\varepsilon, M}) > 0$ whenever $\nu(S) > 0$.
2. **Probability-one Solis–Wets convergence**: filtered conditional-expectation hitting bounds
   (`Optimization.RandomSearch.solisWets_tendsto_prob_one`) and unconditional deterministic-schedule
   descent (`Optimization.RandomSearch.solisWets_tendsto_prob_one_of_uncond`), together with the
   divergent-series criterion via $1 - p \le \exp(-p)$.
3. **Exact evaluations and sharpness counterexamples**: exact evaluation of the essential infimum
   and optimality-sublevel volume on `[0, 1]` under Lebesgue volume (`f x = x`), failure of
   probability-one convergence to the null global-minimizer singleton `{0}`, and failure of
   $\prod (1 - p_k) = 0$ for summable $p_k = (k + 2)^{-2}$.

## Main declarations

- `Optimization.RandomSearch.essentialInfOn`,
  `Optimization.RandomSearch.essentialInfOn_def`,
  `Optimization.RandomSearch.essentialInfSublevel`,
  `Optimization.RandomSearch.essentialInfSublevel_def`,
  `Optimization.RandomSearch.mem_essentialInfSublevel_iff`,
  `Optimization.RandomSearch.essentialInfSublevel_subset`,
  `Optimization.RandomSearch.essentialInfOn_ne_top`,
  `Optimization.RandomSearch.measure_essentialInfSublevel_pos`.
- `Optimization.RandomSearch.SolisWetsIncumbent`,
  `Optimization.RandomSearch.solisWetsIncumbent_def`,
  `Optimization.RandomSearch.solisWetsIncumbent_iff`,
  `Optimization.RandomSearch.solisWetsIncumbent_essentialInfSublevel`,
  `Optimization.RandomSearch.SolisWetsConditionH2`,
  `Optimization.RandomSearch.solisWetsConditionH2_def`,
  `Optimization.RandomSearch.solisWetsConditionH2_iff`,
  `Optimization.RandomSearch.tendsto_prod_one_sub_zero_of_not_summable`,
  `Optimization.RandomSearch.solisWets_tendsto_prob_one`,
  `Optimization.RandomSearch.solisWets_tendsto_prob_one_of_uncond`.
- `Optimization.RandomSearch.essInf_id_unitInterval`,
  `Optimization.RandomSearch.volume_essentialInfSublevel_id_unitInterval`,
  `Optimization.RandomSearch.zero_measure_argmin_counterexample`,
  `Optimization.RandomSearch.summable_one_sub_prod_ge_half`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace Optimization.RandomSearch

/-! ### 1. Essential Infimum and Optimality Sublevels $R_{\varepsilon, M}$ -/

section EssentialInfSublevel

variable {E : Type*} [MeasurableSpace E]

/-- Essential infimum $\alpha = \mathrm{ess\,inf}_{x \in S} f(x)$ in $\overline{\mathbb{R}}$ with
respect to the restricted measure `ν.restrict S`. -/
@[expose] noncomputable def essentialInfOn (ν : Measure E) (S : Set E) (f : E → ℝ) : EReal :=
  essInf (fun x ↦ (f x : EReal)) (ν.restrict S)

/-- Definitional unfolding of `Optimization.RandomSearch.essentialInfOn`. -/
theorem essentialInfOn_def (ν : Measure E) (S : Set E) (f : E → ℝ) :
    essentialInfOn ν S f = essInf (fun x ↦ (f x : EReal)) (ν.restrict S) :=
  rfl

/-- Optimality region $R_{\varepsilon, M}$ associated with `essentialInfOn ν S f`:
`{x ∈ S | (f x : EReal) < essentialInfOn ν S f + ε}` when `essentialInfOn ν S f ≠ ⊥`, and
`{x ∈ S | f x < M}` when `essentialInfOn ν S f = ⊥`. -/
@[expose] noncomputable def essentialInfSublevel (ν : Measure E) (S : Set E) (f : E → ℝ)
    (ε M : ℝ) : Set E :=
  if essentialInfOn ν S f = ⊥ then {x ∈ S | f x < M}
  else {x ∈ S | (f x : EReal) < essentialInfOn ν S f + (ε : EReal)}

/-- Definitional unfolding of `Optimization.RandomSearch.essentialInfSublevel`. -/
theorem essentialInfSublevel_def (ν : Measure E) (S : Set E) (f : E → ℝ) (ε M : ℝ) :
    essentialInfSublevel ν S f ε M =
      if essentialInfOn ν S f = ⊥ then {x ∈ S | f x < M}
      else {x ∈ S | (f x : EReal) < essentialInfOn ν S f + (ε : EReal)} :=
  rfl

/-- Membership characterization of `Optimization.RandomSearch.essentialInfSublevel`. -/
@[simp, grind =]
theorem mem_essentialInfSublevel_iff {ν : Measure E} {S : Set E} {f : E → ℝ} {ε M : ℝ}
    {x : E} :
    x ∈ essentialInfSublevel ν S f ε M ↔
      x ∈ S ∧
        (if essentialInfOn ν S f = ⊥ then f x < M
        else (f x : EReal) < essentialInfOn ν S f + (ε : EReal)) := by
  by_cases hbot : essentialInfOn ν S f = ⊥ <;> simp [essentialInfSublevel_def, hbot]

/-- A point belongs to `essentialInfSublevel` only if it belongs to the feasible set `S`. -/
theorem essentialInfSublevel_subset (ν : Measure E) (S : Set E) (f : E → ℝ) (ε M : ℝ) :
    essentialInfSublevel ν S f ε M ⊆ S := fun _ hx ↦ (mem_essentialInfSublevel_iff.mp hx).1

/-- When `ν S ≠ 0`, the essential infimum of any real-valued function on `S` cannot equal `⊤`. -/
theorem essentialInfOn_ne_top {ν : Measure E} {S : Set E} (hS : ν S ≠ 0) (f : E → ℝ) :
    essentialInfOn ν S f ≠ ⊤ := by
  rw [essentialInfOn_def, essInf_eq_sSup]
  intro htop
  have hmem_s :
      (⊤ : EReal) ≤ sSup {a : EReal | (ν.restrict S) {x | (f x : EReal) < a} = 0} :=
    le_of_eq htop.symm
  have hnull_n : ∀ n : ℕ, (ν.restrict S) {x | (f x : EReal) < ((n : ℝ) : EReal)} = 0 := by
    intro n
    have hlt_top : ((n : ℝ) : EReal) < ⊤ := EReal.coe_lt_top (n : ℝ)
    obtain ⟨a, ha, hna⟩ := lt_sSup_iff.mp (hlt_top.trans_le hmem_s)
    have hsub : {x | (f x : EReal) < ((n : ℝ) : EReal)} ⊆ {x | (f x : EReal) < a} :=
      fun x hx ↦ lt_trans hx hna
    exact measure_mono_null hsub ha
  have huniv_eq : (Set.univ : Set E) = ⋃ n : ℕ, {x | (f x : EReal) < ((n : ℝ) : EReal)} := by
    ext x
    simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_ofPred_eq, true_iff]
    obtain ⟨n, hn⟩ := exists_nat_gt (f x)
    exact ⟨n, EReal.coe_lt_coe_iff.mpr hn⟩
  have hzero_univ : (ν.restrict S) Set.univ = 0 := by
    rw [huniv_eq]
    exact measure_iUnion_null hnull_n
  rw [Measure.restrict_apply_univ] at hzero_univ
  exact hS hzero_univ

private lemma measure_restrict_lt_pos_of_essInf_lt {μ : Measure E} {f : E → ℝ} {t : EReal}
    (ht : essInf (fun x ↦ (f x : EReal)) μ < t) :
    0 < μ {x | (f x : EReal) < t} := by
  by_contra hle
  have hzero : μ {x | (f x : EReal) < t} = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hle)
  have ht_le : t ≤ essInf (fun x ↦ (f x : EReal)) μ := by
    rw [essInf_eq_sSup]
    exact le_sSup hzero
  exact (not_le_of_gt ht) ht_le

/-- Positivity of `ν (essentialInfSublevel ν S f ε M)` whenever `NullMeasurableSet S ν`, `ν S ≠ 0`,
`0 < ε`, and `M : ℝ`. -/
theorem measure_essentialInfSublevel_pos {ν : Measure E} {S : Set E}
    (hSm : NullMeasurableSet S ν) (hS : ν S ≠ 0)
    (f : E → ℝ) {ε : ℝ} (hε : 0 < ε) (M : ℝ) :
    0 < ν (essentialInfSublevel ν S f ε M) := by
  have hne_top : essentialInfOn ν S f ≠ ⊤ := essentialInfOn_ne_top hS f
  by_cases hbot : essentialInfOn ν S f = ⊥
  · have hlt : essInf (fun x ↦ (f x : EReal)) (ν.restrict S) < (M : EReal) := by
      rw [← essentialInfOn_def, hbot]
      exact EReal.bot_lt_coe M
    have hpos := measure_restrict_lt_pos_of_essInf_lt hlt
    have heq : {x ∈ S | f x < M} = {x | (f x : EReal) < (M : EReal)} ∩ S := by
      ext x; simp [EReal.coe_lt_coe_iff, and_comm]
    rw [essentialInfSublevel_def]
    simp only [hbot, ↓reduceIte]
    rw [heq, ← Measure.restrict_apply₀' hSm]
    exact hpos
  · have hlt_real : essentialInfOn ν S f < essentialInfOn ν S f + (ε : EReal) := by
      cases hα : essentialInfOn ν S f using EReal.rec with
      | bot => exact absurd hα hbot
      | top => exact absurd hα hne_top
      | coe r =>
        simpa only [← EReal.coe_add, EReal.coe_lt_coe_iff] using lt_add_of_pos_right r hε
    have hpos := measure_restrict_lt_pos_of_essInf_lt
      (by simpa [essentialInfOn_def] using hlt_real)
    have heq : {x ∈ S | (f x : EReal) < essentialInfOn ν S f + (ε : EReal)} =
        {x | (f x : EReal) < essentialInfOn ν S f + (ε : EReal)} ∩ S := by
      ext x; simp [and_comm]
    rw [essentialInfSublevel_def]
    simp only [hbot, ↓reduceIte]
    rw [heq, ← Measure.restrict_apply₀' hSm]
    exact hpos

end EssentialInfSublevel

/-! ### 2. Solis–Wets Monotone Random Search Convergence Theorem -/

section SolisWetsConvergence

variable {Ω E : Type*}

/-- Solis–Wets monotone incumbent condition (H1): the trajectory stays in `S`, objective values are
monotonically nonincreasing, `A` is absorbing for `X`, and hitting `A` with the candidate sample
`ξ k` transfers the incumbent `X (k + 1)` into `A`. -/
@[expose] def SolisWetsIncumbent (S : Set E) (f : E → ℝ) (A : Set E)
    (X ξ : ℕ → Ω → E) : Prop :=
  (∀ k ω, X k ω ∈ S) ∧
    (∀ k ω, f (X (k + 1) ω) ≤ f (X k ω)) ∧
    (∀ k ω, X k ω ∈ A → X (k + 1) ω ∈ A) ∧
    (∀ k ω, ξ k ω ∈ A → X (k + 1) ω ∈ A)

/-- Definitional unfolding of `Optimization.RandomSearch.SolisWetsIncumbent`. -/
theorem solisWetsIncumbent_def (S : Set E) (f : E → ℝ) (A : Set E)
    (X ξ : ℕ → Ω → E) :
    SolisWetsIncumbent S f A X ξ =
      ((∀ k ω, X k ω ∈ S) ∧
        (∀ k ω, f (X (k + 1) ω) ≤ f (X k ω)) ∧
        (∀ k ω, X k ω ∈ A → X (k + 1) ω ∈ A) ∧
        (∀ k ω, ξ k ω ∈ A → X (k + 1) ω ∈ A)) :=
  rfl

/-- Logical equivalence for `Optimization.RandomSearch.SolisWetsIncumbent`. -/
theorem solisWetsIncumbent_iff {S : Set E} {f : E → ℝ} {A : Set E}
    {X ξ : ℕ → Ω → E} :
    SolisWetsIncumbent S f A X ξ ↔
      (∀ k ω, X k ω ∈ S) ∧
        (∀ k ω, f (X (k + 1) ω) ≤ f (X k ω)) ∧
        (∀ k ω, X k ω ∈ A → X (k + 1) ω ∈ A) ∧
        (∀ k ω, ξ k ω ∈ A → X (k + 1) ω ∈ A) :=
  Iff.rfl

/-- Bridge from feasibility and best-of-two monotone updates
`f (X (k + 1) ω) ≤ min (f (X k ω)) (f (ξ k ω))` to `SolisWetsIncumbent` for the
essential-infimum sublevel `essentialInfSublevel ν S f ε M`. -/
theorem solisWetsIncumbent_essentialInfSublevel [MeasurableSpace E]
    {ν : Measure E} {S : Set E} {f : E → ℝ} {ε M : ℝ} {X ξ : ℕ → Ω → E}
    (hfeas : ∀ k ω, X k ω ∈ S)
    (hmin : ∀ k ω, f (X (k + 1) ω) ≤ min (f (X k ω)) (f (ξ k ω))) :
    SolisWetsIncumbent S f (essentialInfSublevel ν S f ε M) X ξ := by
  have hstep (k : ℕ) (ω : Ω) {y : E} (hle : f (X (k + 1) ω) ≤ f y)
      (hy : y ∈ essentialInfSublevel ν S f ε M) :
      X (k + 1) ω ∈ essentialInfSublevel ν S f ε M := by
    rw [mem_essentialInfSublevel_iff] at hy ⊢
    refine ⟨hfeas (k + 1) ω, ?_⟩
    by_cases hbot : essentialInfOn ν S f = ⊥
    · simp only [hbot, ↓reduceIte] at hy ⊢
      exact lt_of_le_of_lt hle hy.2
    · simp only [hbot, ↓reduceIte] at hy ⊢
      exact lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr hle) hy.2
  refine ⟨hfeas, fun k ω ↦ (hmin k ω).trans (min_le_left _ _),
    fun k ω hx ↦ hstep k ω ((hmin k ω).trans (min_le_left _ _)) hx,
    fun k ω hξ ↦ hstep k ω ((hmin k ω).trans (min_le_right _ _)) hξ⟩

/-- Solis–Wets sufficient-exploration condition (H2) along a filtration `ℱ`: on the failure event
`{ω | X k ω ∉ A}`, the conditional probability `ℙ[{ω | ξ k ω ∈ A} | ℱ k]` is almost surely at
least `p k ∈ [0, 1]`, and `∏_{j < N} (1 - p j) → 0`. -/
@[expose] def SolisWetsConditionH2 {mΩ : MeasurableSpace Ω}
    (ℙ : Measure Ω) (ℱ : Filtration ℕ mΩ) (A : Set E)
    (X ξ : ℕ → Ω → E) (p : ℕ → ℝ) : Prop :=
  (∀ k, p k ∈ Set.Icc (0 : ℝ) 1) ∧
    Tendsto (fun N : ℕ ↦ ∏ k ∈ Finset.range N, (1 - p k)) atTop (𝓝 0) ∧
    (∀ k, ∀ᵐ ω ∂(ℙ.restrict (X k ⁻¹' Aᶜ)),
      p k ≤ ℙ[(ξ k ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) | ℱ k] ω)

/-- Definitional unfolding of `Optimization.RandomSearch.SolisWetsConditionH2`. -/
theorem solisWetsConditionH2_def {mΩ : MeasurableSpace Ω}
    (ℙ : Measure Ω) (ℱ : Filtration ℕ mΩ) (A : Set E)
    (X ξ : ℕ → Ω → E) (p : ℕ → ℝ) :
    SolisWetsConditionH2 ℙ ℱ A X ξ p =
      ((∀ k, p k ∈ Set.Icc (0 : ℝ) 1) ∧
        Tendsto (fun N : ℕ ↦ ∏ k ∈ Finset.range N, (1 - p k)) atTop (𝓝 0) ∧
        (∀ k, ∀ᵐ ω ∂(ℙ.restrict (X k ⁻¹' Aᶜ)),
          p k ≤ ℙ[(ξ k ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) | ℱ k] ω)) :=
  rfl

/-- Logical equivalence for `Optimization.RandomSearch.SolisWetsConditionH2`. -/
theorem solisWetsConditionH2_iff {mΩ : MeasurableSpace Ω}
    {ℙ : Measure Ω} {ℱ : Filtration ℕ mΩ} {A : Set E}
    {X ξ : ℕ → Ω → E} {p : ℕ → ℝ} :
    SolisWetsConditionH2 ℙ ℱ A X ξ p ↔
      (∀ k, p k ∈ Set.Icc (0 : ℝ) 1) ∧
        Tendsto (fun N : ℕ ↦ ∏ k ∈ Finset.range N, (1 - p k)) atTop (𝓝 0) ∧
        (∀ k, ∀ᵐ ω ∂(ℙ.restrict (X k ⁻¹' Aᶜ)),
          p k ≤ ℙ[(ξ k ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) | ℱ k] ω) :=
  Iff.rfl

/-- Divergent series criterion for Solis–Wets (H2): if `p k ∈ [0, 1]` and `¬ Summable p`, then
`∏_{k < N} (1 - p k) → 0`. -/
theorem tendsto_prod_one_sub_zero_of_not_summable {p : ℕ → ℝ}
    (hp : ∀ k, p k ∈ Set.Icc (0 : ℝ) 1) (hdiv : ¬ Summable p) :
    Tendsto (fun N : ℕ ↦ ∏ k ∈ Finset.range N, (1 - p k)) atTop (𝓝 0) := by
  have hle : ∀ N : ℕ, ∏ k ∈ Finset.range N, (1 - p k) ≤
      Real.exp (- ∑ k ∈ Finset.range N, p k) := by
    intro N
    induction N with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, Finset.sum_range_succ, neg_add, Real.exp_add]
      exact mul_le_mul ih (by linarith [Real.add_one_le_exp (-p k)])
        (sub_nonneg.mpr (hp k).2) (Real.exp_nonneg _)
  have hsum_top : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, p k) atTop atTop := by
    by_contra hnt
    exact hdiv ((summable_iff_not_tendsto_nat_atTop_of_nonneg fun k ↦ (hp k).1).mpr hnt)
  exact squeeze_zero (fun N ↦ Finset.prod_nonneg fun k _ ↦ sub_nonneg.mpr (hp k).2) hle
    (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hsum_top))

/-- **Solis–Wets Probability-One Convergence Theorem** under adapted filtered sampling: if `(X, ξ)`
satisfies (H1) and (H2) with `X k` measurable w.r.t. `ℱ k`, `ξ k` measurable w.r.t. `mΩ`, and
`A` measurable, then `ℙ.real (X k ⁻¹' A) → 1` as `k → ∞`. -/
theorem solisWets_tendsto_prob_one {mΩ : MeasurableSpace Ω} [MeasurableSpace E]
    {ℙ : Measure Ω} [IsProbabilityMeasure ℙ] (ℱ : Filtration ℕ mΩ)
    {S A : Set E} (hA : MeasurableSet A) {f : E → ℝ} {X ξ : ℕ → Ω → E} {p : ℕ → ℝ}
    (hX_meas : ∀ k, Measurable[ℱ k] (X k)) (hξ_meas : ∀ k, Measurable (ξ k))
    (hH1 : SolisWetsIncumbent S f A X ξ) (hH2 : SolisWetsConditionH2 ℙ ℱ A X ξ p) :
    Tendsto (fun k ↦ ℙ.real (X k ⁻¹' A)) atTop (𝓝 1) := by
  let B : ℕ → Set Ω := fun k ↦ X k ⁻¹' Aᶜ
  have hB_meas : ∀ k, MeasurableSet[ℱ k] (B k) := fun k ↦ hA.compl.preimage (hX_meas k)
  have hB_meas0 : ∀ k, MeasurableSet (B k) := fun k ↦ ℱ.le k _ (hB_meas k)
  have hB_sub : ∀ k, B (k + 1) ⊆ B k ∩ (ξ k ⁻¹' A)ᶜ := fun k ω hω ↦
    ⟨fun hx ↦ hω (hH1.2.2.1 k ω hx), fun hξ ↦ hω (hH1.2.2.2 k ω hξ)⟩
  have hB_step : ∀ k, ℙ.real (B (k + 1)) ≤ (1 - p k) * ℙ.real (B k) := by
    intro k
    let g : Ω → ℝ := (ξ k ⁻¹' A).indicator (fun _ ↦ (1 : ℝ))
    have hξA_meas : MeasurableSet (ξ k ⁻¹' A) := hA.preimage (hξ_meas k)
    have hg_int : Integrable g ℙ :=
      (integrable_const (1 : ℝ)).indicator hξA_meas
    have hmono : ℙ.real (B (k + 1)) ≤ ℙ.real (B k ∩ (ξ k ⁻¹' A)ᶜ) :=
      measureReal_mono (hB_sub k)
    have hint_compl : ℙ.real (B k ∩ (ξ k ⁻¹' A)ᶜ) = ∫ ω in B k, (1 - g ω) ∂ℙ := by
      have hint1 : ∫ ω in B k, (1 : ℝ) ∂ℙ = ℙ.real (B k) := by
        simp [Measure.real_def]
      have hint_g : ∫ ω in B k, g ω ∂ℙ = ℙ.real (B k ∩ (ξ k ⁻¹' A)) := by
        dsimp [g]
        rw [setIntegral_indicator hξA_meas, setIntegral_const, smul_eq_mul, mul_one,
          Measure.real_def]
      rw [integral_sub (integrableOn_const (hs := measure_ne_top ℙ (B k)))
        hg_int.integrableOn, hint1, hint_g]
      have hpart : ℙ.real (B k) = ℙ.real (B k ∩ (ξ k ⁻¹' A)) + ℙ.real (B k ∩ (ξ k ⁻¹' A)ᶜ) := by
        rw [← measureReal_union (disjoint_compl_right.mono_left Set.inter_subset_right
            |>.mono_right Set.inter_subset_right) ((hB_meas0 k).inter hξA_meas.compl)
            (measure_ne_top ℙ _) (measure_ne_top ℙ _),
          ← Set.inter_union_distrib_left, Set.union_compl_self, Set.inter_univ]
      linarith
    have hcond_bound : ∫ ω in B k, (1 - g ω) ∂ℙ ≤ (1 - p k) * ℙ.real (B k) := by
      have hce : ∫ ω in B k, g ω ∂ℙ = ∫ ω in B k, ℙ[g | ℱ k] ω ∂ℙ :=
        (setIntegral_condExp (ℱ.le k) hg_int (hB_meas k)).symm
      have hp_int : ∫ ω in B k, p k ∂ℙ ≤ ∫ ω in B k, ℙ[g | ℱ k] ω ∂ℙ :=
        setIntegral_mono_ae_restrict (integrableOn_const (hs := measure_ne_top ℙ (B k)))
          integrable_condExp.integrableOn (hH2.2.2 k)
      have hp_eval : ∫ ω in B k, p k ∂ℙ = p k * ℙ.real (B k) := by
        rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real_def]
      have hint1 : ∫ ω in B k, (1 : ℝ) ∂ℙ = ℙ.real (B k) := by
        simp [Measure.real_def]
      rw [integral_sub (integrableOn_const (hs := measure_ne_top ℙ (B k)))
        hg_int.integrableOn, hint1, hce]
      linarith
    exact hmono.trans (hint_compl.symm ▸ hcond_bound)
  have hprod_le : ∀ N : ℕ, ℙ.real (B N) ≤ ∏ k ∈ Finset.range N, (1 - p k) := by
    intro N
    induction N with
    | zero =>
      simpa [Measure.real_def] using
        measureReal_mono (μ := ℙ) (Set.subset_univ (B 0)) (measure_ne_top ℙ Set.univ)
    | succ k ih =>
      rw [Finset.prod_range_succ, mul_comm]
      exact (hB_step k).trans (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (hH2.1 k).2))
  have hB_lim : Tendsto (fun k ↦ ℙ.real (B k)) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ measureReal_nonneg) hprod_le hH2.2.1
  have hcompl : ∀ k, ℙ.real (X k ⁻¹' A) = 1 - ℙ.real (B k) := fun k ↦ by
    have hXAk_meas : MeasurableSet (X k ⁻¹' A) := hA.preimage ((hX_meas k).mono (ℱ.le k) le_rfl)
    have hsum := measureReal_add_measureReal_compl (μ := ℙ) hXAk_meas
    have hcompl_eq : (X k ⁻¹' A)ᶜ = B k := rfl
    have huniv_real : ℙ.real Set.univ = 1 := by simp [Measure.real_def]
    rw [hcompl_eq, huniv_real] at hsum
    linarith
  simpa [hcompl] using tendsto_const_nhds.sub hB_lim

/-- Unconditional form of Solis–Wets convergence when the step-wise non-hitting probabilities
satisfy `ℙ.real (X (k + 1) ⁻¹' Aᶜ) ≤ (1 - p k) * ℙ.real (X k ⁻¹' Aᶜ)` directly. -/
theorem solisWets_tendsto_prob_one_of_uncond {mΩ : MeasurableSpace Ω}
    {ℙ : Measure Ω} [IsProbabilityMeasure ℙ] {A : Set E} {X : ℕ → Ω → E}
    {p : ℕ → ℝ} (hp : ∀ k, p k ∈ Set.Icc (0 : ℝ) 1)
    (hdiv : Tendsto (fun N : ℕ ↦ ∏ k ∈ Finset.range N, (1 - p k)) atTop (𝓝 0))
    (hA_meas : ∀ k, MeasurableSet (X k ⁻¹' A))
    (hstep : ∀ k, ℙ.real (X (k + 1) ⁻¹' Aᶜ) ≤ (1 - p k) * ℙ.real (X k ⁻¹' Aᶜ)) :
    Tendsto (fun k ↦ ℙ.real (X k ⁻¹' A)) atTop (𝓝 1) := by
  have hprod_le : ∀ N : ℕ, ℙ.real (X N ⁻¹' Aᶜ) ≤ ∏ k ∈ Finset.range N, (1 - p k) := by
    intro N
    induction N with
    | zero =>
      simpa [Measure.real_def] using
        measureReal_mono (μ := ℙ) (Set.subset_univ (X 0 ⁻¹' Aᶜ)) (measure_ne_top ℙ Set.univ)
    | succ k ih =>
      rw [Finset.prod_range_succ, mul_comm]
      exact (hstep k).trans (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (hp k).2))
  have hlim : Tendsto (fun k ↦ ℙ.real (X k ⁻¹' Aᶜ)) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ measureReal_nonneg) hprod_le hdiv
  have hcompl : ∀ k, ℙ.real (X k ⁻¹' A) = 1 - ℙ.real (X k ⁻¹' Aᶜ) := fun k ↦ by
    have hsum := measureReal_add_measureReal_compl (μ := ℙ) (hA_meas k)
    have hcompl_eq : (X k ⁻¹' A)ᶜ = X k ⁻¹' Aᶜ := rfl
    have huniv_real : ℙ.real Set.univ = 1 := by simp [Measure.real_def]
    rw [hcompl_eq, huniv_real] at hsum
    linarith
  simpa [hcompl] using tendsto_const_nhds.sub hlim

end SolisWetsConvergence

/-! ### 3. Exact Sublevel Evaluations and Sharpness Counterexamples -/

section Witnesses

/-- On `[0, 1]` with Lebesgue measure `volume`, `essentialInfOn volume (Set.Icc 0 1) id = 0`. -/
theorem essInf_id_unitInterval :
    essentialInfOn volume (Set.Icc (0 : ℝ) 1) id = 0 := by
  rw [essentialInfOn_def, essInf_eq_sSup]
  refine le_antisymm (sSup_le fun a ha ↦ ?_) (le_sSup ?_)
  · by_contra hgt
    push Not at hgt
    have ha_pos : (0 : EReal) < a := hgt
    have ha_le : (0 : ℝ) < min 1 (a.toReal) ∨ a = ⊤ := by
      cases a using EReal.rec with
      | bot => exact absurd ha_pos (by simp)
      | top => exact Or.inr rfl
      | coe r =>
        have hr : 0 < r := EReal.coe_lt_coe_iff.mp ha_pos
        exact Or.inl (lt_min one_pos hr)
    let c : ℝ := if a = ⊤ then 1 else min 1 (a.toReal)
    have hc_pos : 0 < c := by
      by_cases hat : a = ⊤
      · simp [c, hat]
      · simp [c, hat, ha_le.resolve_right hat]
    have hc_le_one : c ≤ 1 := by
      by_cases hat : a = ⊤
      · simp [c, hat]
      · simp [c, hat]
    have hc_lt_a : (c : EReal) ≤ a := by
      by_cases hat : a = ⊤
      · simp [hat]
      · cases a using EReal.rec with
        | bot => exact absurd ha_pos (by simp)
        | top => exact absurd rfl hat
        | coe r =>
          simp only [c, hat, ↓reduceIte, EReal.toReal_coe, EReal.coe_le_coe_iff]
          exact min_le_right 1 r
    have hsub : Set.Ico (0 : ℝ) c ⊆ {x | (id x : EReal) < a} ∩ Set.Icc (0 : ℝ) 1 := by
      intro x hx
      refine ⟨?_, hx.1, hx.2.le.trans hc_le_one⟩
      exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hx.2) hc_lt_a
    have hvol_pos : (0 : ℝ≥0∞) < volume (Set.Ico (0 : ℝ) c) := by
      rw [Real.volume_Ico]
      simpa using hc_pos
    simp only [Set.mem_ofPred_eq] at ha
    rw [Measure.restrict_apply' measurableSet_Icc] at ha
    exact (measure_mono_null hsub ha).not_gt hvol_pos
  · simp only [Set.mem_ofPred_eq]
    have hempty : {x : ℝ | (id x : EReal) < (0 : EReal)} ∩ Set.Icc (0 : ℝ) 1 = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, id_eq, Set.mem_Icc,
        Set.mem_empty_iff_false, iff_false, not_and]
      intro hx h0 _
      exact (not_lt_of_ge h0) (EReal.coe_lt_coe_iff.mp hx)
    rw [Measure.restrict_apply' measurableSet_Icc]
    have hempty' : {x : ℝ | ((id x : ℝ) : EReal) < 0} ∩ Set.Icc (0 : ℝ) 1 = ∅ := hempty
    rw [hempty', measure_empty]

/-- Exact Lebesgue volume of the optimality region `essentialInfSublevel volume [0, 1] id ε M`
for any `ε M : ℝ`. -/
theorem volume_essentialInfSublevel_id_unitInterval (ε M : ℝ) :
    volume (essentialInfSublevel volume (Set.Icc (0 : ℝ) 1) id ε M) =
      ENNReal.ofReal (min ε 1) := by
  have h0_ne : (0 : EReal) ≠ ⊥ := by simp
  by_cases hle : ε ≤ 1
  · have heq : essentialInfSublevel volume (Set.Icc (0 : ℝ) 1) id ε M = Set.Ico (0 : ℝ) ε := by
      ext x
      rw [mem_essentialInfSublevel_iff, essInf_id_unitInterval]
      simp only [h0_ne, ↓reduceIte, zero_add, id_eq, EReal.coe_lt_coe_iff, Set.mem_Icc,
        Set.mem_Ico]
      exact ⟨fun ⟨⟨hx0, _⟩, hxε⟩ ↦ ⟨hx0, hxε⟩, fun ⟨hx0, hxε⟩ ↦ ⟨⟨hx0, hxε.le.trans hle⟩, hxε⟩⟩
    rw [heq, Real.volume_Ico, sub_zero, min_eq_left hle]
  · have hlt : 1 < ε := lt_of_not_ge hle
    have heq : essentialInfSublevel volume (Set.Icc (0 : ℝ) 1) id ε M = Set.Icc (0 : ℝ) 1 := by
      ext x
      rw [mem_essentialInfSublevel_iff, essInf_id_unitInterval]
      simp only [h0_ne, ↓reduceIte, zero_add, id_eq, EReal.coe_lt_coe_iff, Set.mem_Icc]
      exact ⟨fun ⟨hx, _⟩ ↦ hx, fun ⟨hx0, hx1⟩ ↦ ⟨⟨hx0, hx1⟩, hx1.trans_lt hlt⟩⟩
    rw [heq, Real.volume_Icc, sub_zero, min_eq_right hlt.le]

/-- Sharpness counterexample: on `[0, 1]` with `f = id`, the global minimizer set `{0}` has
Lebesgue volume `0`; thus if each `X k` is distributed as `volume.restrict [0, 1]`, every iterate
hits `{0}` with probability `0` and convergence in probability to `{0}` fails. -/
theorem zero_measure_argmin_counterexample :
    volume ({0} : Set ℝ) = 0 ∧
      (∀ {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω} (X : ℕ → Ω → ℝ),
        (∀ k, ℙ (X k ⁻¹' ({0} : Set ℝ)) = volume.restrict (Set.Icc (0 : ℝ) 1) ({0} : Set ℝ)) →
          ∀ k, ℙ.real (X k ⁻¹' ({0} : Set ℝ)) = 0) := by
  refine ⟨Real.volume_singleton, ?_⟩
  intro Ω _mΩ ℙ X hdist k
  have hzero : ℙ (X k ⁻¹' ({0} : Set ℝ)) = 0 := by
    rw [hdist k, Measure.restrict_apply (measurableSet_singleton (0 : ℝ))]
    exact measure_mono_null Set.inter_subset_left Real.volume_singleton
  simp [Measure.real_def, hzero]

/-- Sharpness counterexample for (H2): when `p k = 1 / (k + 2)^2` (summable), every finite
product satisfies `∏_{k < N} (1 - p k) = (N + 2) / (2 * (N + 1)) ≥ 1 / 2`, so `∏ (1 - p k)` cannot
tend to `0`. -/
theorem summable_one_sub_prod_ge_half (N : ℕ) :
    (1 / 2 : ℝ) ≤ ∏ k ∈ Finset.range N, (1 - (1 : ℝ) / ((k : ℝ) + 2) ^ 2) := by
  have hprod : ∏ k ∈ Finset.range N, (1 - (1 : ℝ) / ((k : ℝ) + 2) ^ 2) =
      ((N : ℝ) + 2) / (2 * ((N : ℝ) + 1)) := by
    induction N with
    | zero => norm_num
    | succ k ih =>
      rw [Finset.prod_range_succ, ih]
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
      field_simp
      push_cast
      ring
  rw [hprod]
  have hk1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  rw [le_div_iff₀ (mul_pos two_pos hk1)]
  linarith

end Witnesses

end Optimization.RandomSearch
