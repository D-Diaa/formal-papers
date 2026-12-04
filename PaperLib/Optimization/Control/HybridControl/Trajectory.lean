/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.Caratheodory
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Hybrid Optimal Control Trajectories and Switching Schedules

Foundational control, Carathéodory mode-flow, switching-schedule, and hybrid-trajectory
infrastructure for deterministic continuous-time hybrid optimal control in Banach spaces, built
on `ODE.IsCaratheodoryLipschitzOn` from `PaperLib.Analysis.ODE.Caratheodory`.

## Main declarations

* `PaperLib.Dynamics.IsAdmissibleControl`, `PaperLib.Dynamics.isAdmissibleControl_def`,
  `PaperLib.Dynamics.isAdmissibleControl_iff`, `PaperLib.Dynamics.isAdmissibleControl_const`,
  `PaperLib.Dynamics.IsAdmissibleControl.shift`, `PaperLib.Dynamics.IsAdmissibleControl.splice`:
  measurable open-loop controls valuing in `U : Set A`.
* `PaperLib.Dynamics.isCaratheodoryLipschitzOn_hybrid`, `PaperLib.Dynamics.flowSegment`,
  `PaperLib.Dynamics.flowSegment_def`, `PaperLib.Dynamics.flowSegment_self`,
  `PaperLib.Dynamics.continuousOn_flowSegment`,
  `PaperLib.Dynamics.flowSegment_eq_add_intervalIntegral`,
  `PaperLib.Dynamics.ae_hasDerivAt_flowSegment`, `PaperLib.Dynamics.flowSegment_congr_ae`,
  `PaperLib.Dynamics.flowSegment_add`, `PaperLib.Dynamics.flowSegment_shift`,
  `PaperLib.Dynamics.dist_flowSegment_le`, `PaperLib.Dynamics.norm_flowSegment_sub_le`:
  Carathéodory mode flows with cocycle, time-shift, speed, and Grönwall stability estimates.
* `PaperLib.Dynamics.IsPermittedSchedule`, `PaperLib.Dynamics.finalMode`,
  `PaperLib.Dynamics.activeMode`, `PaperLib.Dynamics.prefixSchedule`,
  `PaperLib.Dynamics.suffixSchedule`: discrete switching schedules, right-continuous active-mode
  tracking, and schedule splitting.
* `PaperLib.Dynamics.hybridTrajFrom`, `PaperLib.Dynamics.continuousOn_hybridTrajFrom`,
  `PaperLib.Dynamics.hybridTrajFrom_split`, `PaperLib.Dynamics.hybridTrajFrom_splice_le`,
  `PaperLib.Dynamics.hybridTrajFrom_splice_ge`, `PaperLib.Dynamics.dist_hybridTrajFrom_le`,
  `PaperLib.Dynamics.norm_hybridTrajFrom_sub_le`: inductive hybrid trajectories, continuity,
  splitting, splicing, and Grönwall bounds.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace PaperLib.Dynamics

/-! ### Admissible open-loop controls -/

section AdmissibleControl

variable {A : Type*} [MeasurableSpace A]

/-- An open-loop control `α : ℝ → A` is admissible for `U : Set A` if it is Borel measurable and
takes values in `U` everywhere on `ℝ`. -/
def IsAdmissibleControl (U : Set A) (α : ℝ → A) : Prop :=
  Measurable α ∧ ∀ t : ℝ, α t ∈ U

/-- Definitional unfolding of `PaperLib.Dynamics.IsAdmissibleControl`. -/
theorem isAdmissibleControl_def (U : Set A) (α : ℝ → A) :
    IsAdmissibleControl U α = (Measurable α ∧ ∀ t : ℝ, α t ∈ U) := by
  rw [IsAdmissibleControl]

@[grind =]
theorem isAdmissibleControl_iff {U : Set A} {α : ℝ → A} :
    IsAdmissibleControl U α ↔ Measurable α ∧ ∀ t : ℝ, α t ∈ U := by
  rw [isAdmissibleControl_def]

/-- Constant controls taking values in `U` are admissible. -/
theorem isAdmissibleControl_const {U : Set A} {a : A} (ha : a ∈ U) :
    IsAdmissibleControl U (fun _ ↦ a) :=
  ⟨measurable_const, fun _ ↦ ha⟩

/-- Shifting time by `t` preserves `PaperLib.Dynamics.IsAdmissibleControl`. -/
theorem IsAdmissibleControl.shift {U : Set A} {α : ℝ → A} (hα : IsAdmissibleControl U α)
    (t : ℝ) : IsAdmissibleControl U (fun s ↦ α (t + s)) :=
  ⟨hα.1.comp (measurable_const.add measurable_id), fun s ↦ hα.2 (t + s)⟩

/-- Splicing two admissible controls at `t` preserves `PaperLib.Dynamics.IsAdmissibleControl`. -/
theorem IsAdmissibleControl.splice {U : Set A} {α₁ α₂ : ℝ → A}
    (h₁ : IsAdmissibleControl U α₁) (h₂ : IsAdmissibleControl U α₂) (t : ℝ) :
    IsAdmissibleControl U (fun s ↦ if s < t then α₁ s else α₂ (s - t)) := by
  refine ⟨Measurable.ite measurableSet_Iio h₁.1 (h₂.1.comp (measurable_id.sub measurable_const)),
    fun s ↦ ?_⟩
  by_cases hs : s < t
  · simp [hs, h₁.2 s]
  · simp [hs, h₂.2 (s - t)]

end AdmissibleControl

/-! ### Carathéodory mode flow segments -/

section CaratheodoryPredicate

variable {E A Q : Type*}
  [NormedAddCommGroup E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A]

/-- **Hybrid mode Carathéodory–Lipschitz property**: if `f : E → A → Q → E` is jointly continuous
in `(x, a)`, uniformly bounded by `M_f`, and uniformly `L_f`-Lipschitz in `x` (`0 ≤ L_f`), and
`α : ℝ → A` is measurable, then `(t, x) ↦ f x (α t) q` is $L^1$-Carathéodory–Lipschitz on any
compact interval `[t₀, t₁]`. -/
theorem isCaratheodoryLipschitzOn_hybrid
    {f : E → A → Q → E} {M_f L_f : ℝ} (hL₀ : 0 ≤ L_f)
    (hf_cont : ∀ q, Continuous (fun p : E × A ↦ f p.1 p.2 q))
    (hf_bound : ∀ x a q, ‖f x a q‖ ≤ M_f)
    (hf_lip : ∀ x y a q, ‖f x a q - f y a q‖ ≤ L_f * ‖x - y‖)
    {α : ℝ → A} (hα : Measurable α) (q : Q) {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) :
    ODE.IsCaratheodoryLipschitzOn (fun t x ↦ f x (α t) q) t₀ t₁ (fun _ ↦ L_f) := by
  have hmeas_x : ∀ x : E, Measurable (fun t ↦ f x (α t) q) := fun x ↦ by
    have hc : Continuous (fun a : A ↦ f x a q) :=
      (hf_cont q).comp (continuous_const.prodMk continuous_id)
    exact hc.measurable.comp hα
  refine ⟨ht, integrableOn_const (hs := measure_Icc_lt_top.ne),
    Eventually.of_forall (fun _ ↦ hL₀), fun x ↦ (hmeas_x x).aestronglyMeasurable, ?_,
    Eventually.of_forall (fun t x y ↦ hf_lip x y (α t) q)⟩
  exact (integrableOn_const (C := M_f) (hs := measure_Icc_lt_top.ne)).mono'
    (hmeas_x 0).aestronglyMeasurable (Eventually.of_forall fun t ↦ hf_bound 0 (α t) q)

end CaratheodoryPredicate

section ModeFlow

variable {E A Q : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A]

/-- Uniquely defined Carathéodory flow segment `t ↦ flowSegment f α q x₀ t₀ t` starting from `x₀`
at `t₀` in mode `q` under measurable control `α`. Evaluates to `x₀` when `t < t₀` or when the
Carathéodory hypotheses fail. -/
noncomputable def flowSegment (f : E → A → Q → E) (α : ℝ → A) (q : Q) (x₀ : E)
    (t₀ t : ℝ) : E :=
  let _ := Classical.propDecidable
  if h : t₀ ≤ t ∧ Measurable α ∧ Continuous (fun p : E × A ↦ f p.1 p.2 q) ∧
      (∃ M : ℝ, ∀ x a, ‖f x a q‖ ≤ M) ∧
      (∃ L : ℝ, 0 ≤ L ∧ ∀ x y a, ‖f x a q - f y a q‖ ≤ L * ‖x - y‖) then
    (isCaratheodoryLipschitzOn_hybrid (Q := Unit) h.2.2.2.2.choose_spec.1 (fun _ ↦ h.2.2.1)
      (fun x a _ ↦ h.2.2.2.1.choose_spec x a) (fun x y a _ ↦ h.2.2.2.2.choose_spec.2 x y a)
      h.2.1 () h.1).forwardSol x₀ t
  else x₀

/-- Definitional unfolding of `PaperLib.Dynamics.flowSegment`. -/
theorem flowSegment_def (f : E → A → Q → E) (α : ℝ → A) (q : Q) (x₀ : E) (t₀ : ℝ) :
    flowSegment f α q x₀ t₀ = fun t ↦
      let _ := Classical.propDecidable
      if h : t₀ ≤ t ∧ Measurable α ∧ Continuous (fun p : E × A ↦ f p.1 p.2 q) ∧
          (∃ M : ℝ, ∀ x a, ‖f x a q‖ ≤ M) ∧
          (∃ L : ℝ, 0 ≤ L ∧ ∀ x y a, ‖f x a q - f y a q‖ ≤ L * ‖x - y‖) then
        (isCaratheodoryLipschitzOn_hybrid (Q := Unit) h.2.2.2.2.choose_spec.1 (fun _ ↦ h.2.2.1)
          (fun x a _ ↦ h.2.2.2.1.choose_spec x a) (fun x y a _ ↦ h.2.2.2.2.choose_spec.2 x y a)
          h.2.1 () h.1).forwardSol x₀ t
      else x₀ := by
  ext t; rw [flowSegment]

/-- When `t ≤ t₀`, `PaperLib.Dynamics.flowSegment` returns `x₀`. -/
theorem flowSegment_of_le {f : E → A → Q → E} {α : ℝ → A} {q : Q} {x₀ : E} {t₀ t : ℝ}
    (ht : t ≤ t₀) : flowSegment f α q x₀ t₀ t = x₀ := by
  classical
  rw [flowSegment_def]; dsimp only
  split_ifs with h
  · obtain rfl : t₀ = t := le_antisymm h.1 ht
    exact (isCaratheodoryLipschitzOn_hybrid (Q := Unit) h.2.2.2.2.choose_spec.1 (fun _ ↦ h.2.2.1)
      (fun x a _ ↦ h.2.2.2.1.choose_spec x a) (fun x y a _ ↦ h.2.2.2.2.choose_spec.2 x y a)
      h.2.1 () h.1).forwardSol_initial x₀
  · rfl

@[simp, grind =]
theorem flowSegment_self (f : E → A → Q → E) (α : ℝ → A) (q : Q) (x₀ : E) (t₀ : ℝ) :
    flowSegment f α q x₀ t₀ t₀ = x₀ :=
  flowSegment_of_le le_rfl

/-- On `[t₀, T]`, `flowSegment f α q x₀ t₀` coincides with the `forwardSol` of any
Carathéodory–Lipschitz witness on `[t₀, T]`. -/
theorem flowSegment_eq_forwardSol {f : E → A → Q → E} {M_f L_f : ℝ} (hL₀ : 0 ≤ L_f)
    (hf_cont : ∀ q, Continuous (fun p : E × A ↦ f p.1 p.2 q))
    (hf_bound : ∀ x a q, ‖f x a q‖ ≤ M_f)
    (hf_lip : ∀ x y a q, ‖f x a q - f y a q‖ ≤ L_f * ‖x - y‖)
    {α : ℝ → A} (hα : Measurable α) (q : Q) (x₀ : E) {t₀ T : ℝ} (hT : t₀ ≤ T) :
    EqOn (flowSegment f α q x₀ t₀)
      ((isCaratheodoryLipschitzOn_hybrid hL₀ hf_cont hf_bound hf_lip hα q hT).forwardSol x₀)
      (Icc t₀ T) := by
  classical
  intro t ht
  have hfT := isCaratheodoryLipschitzOn_hybrid hL₀ hf_cont hf_bound hf_lip hα q hT
  have hcond : t₀ ≤ t ∧ Measurable α ∧ Continuous (fun p : E × A ↦ f p.1 p.2 q) ∧
      (∃ M : ℝ, ∀ x a, ‖f x a q‖ ≤ M) ∧
      (∃ L : ℝ, 0 ≤ L ∧ ∀ x y a, ‖f x a q - f y a q‖ ≤ L * ‖x - y‖) :=
    ⟨ht.1, hα, hf_cont q, ⟨M_f, fun x a ↦ hf_bound x a q⟩, ⟨L_f, hL₀, fun x y a ↦ hf_lip x y a q⟩⟩
  rw [flowSegment_def]; dsimp only; simp only [hcond]
  have hf_t := isCaratheodoryLipschitzOn_hybrid (Q := Unit) hcond.2.2.2.2.choose_spec.1
    (fun _ ↦ hcond.2.2.1) (fun x a _ ↦ hcond.2.2.2.1.choose_spec x a)
    (fun x y a _ ↦ hcond.2.2.2.2.choose_spec.2 x y a) hcond.2.1 () hcond.1
  have hsub : Icc t₀ t ⊆ Icc t₀ T := Icc_subset_Icc_right ht.2
  have heq := hf_t.eqOn_forwardSol_of_eq_add_intervalIntegral
    ((hfT.continuousOn_forwardSol x₀).mono hsub)
    (fun s hs ↦ hfT.forwardSol_eq_add_intervalIntegral x₀ s (hsub hs))
  exact (heq ⟨ht.1, le_rfl⟩).symm

/-- Continuity of `t ↦ flowSegment f α q x₀ t₀ t` on `[t₀, ∞)`. -/
theorem continuousOn_flowSegment {f : E → A → Q → E} {M_f L_f : ℝ} (hL₀ : 0 ≤ L_f)
    (hf_cont : ∀ q, Continuous (fun p : E × A ↦ f p.1 p.2 q))
    (hf_bound : ∀ x a q, ‖f x a q‖ ≤ M_f)
    (hf_lip : ∀ x y a q, ‖f x a q - f y a q‖ ≤ L_f * ‖x - y‖)
    {α : ℝ → A} (hα : Measurable α) (q : Q) (x₀ : E) (t₀ : ℝ) :
    ContinuousOn (flowSegment f α q x₀ t₀) (Ici t₀) := by
  intro t ht
  have hT : t₀ ≤ t + 1 := le_trans ht (by linarith)
  have hfT := isCaratheodoryLipschitzOn_hybrid hL₀ hf_cont hf_bound hf_lip hα q hT
  have heq := flowSegment_eq_forwardSol hL₀ hf_cont hf_bound hf_lip hα q x₀ hT
  have hcont := (hfT.continuousOn_forwardSol x₀).congr (fun s hs ↦ heq hs)
  have hsub : Ico t₀ (t + 1) ⊆ Icc t₀ (t + 1) := Ico_subset_Icc_self
  have hnhds : Ico t₀ (t + 1) ∈ 𝓝[Ici t₀] t :=
    mem_nhdsWithin.mpr ⟨Iio (t + 1), isOpen_Iio, lt_add_one t, fun s hs ↦ ⟨hs.2, hs.1⟩⟩
  exact ((hcont.mono hsub) t ⟨ht, lt_add_one t⟩).mono_of_mem_nhdsWithin hnhds

/-- Integral equation satisfied by `flowSegment f α q x₀ t₀` on `[t₀, t]`. -/
theorem flowSegment_eq_add_intervalIntegral {f : E → A → Q → E} {M_f L_f : ℝ} (hL₀ : 0 ≤ L_f)
    (hf_cont : ∀ q, Continuous (fun p : E × A ↦ f p.1 p.2 q))
    (hf_bound : ∀ x a q, ‖f x a q‖ ≤ M_f)
    (hf_lip : ∀ x y a q, ‖f x a q - f y a q‖ ≤ L_f * ‖x - y‖)
    {α : ℝ → A} (hα : Measurable α) (q : Q) (x₀ : E) {t₀ t : ℝ} (ht : t₀ ≤ t) :
    flowSegment f α q x₀ t₀ t =
      x₀ + ∫ s in t₀..t, f (flowSegment f α q x₀ t₀ s) (α s) q := by
  have hf := isCaratheodoryLipschitzOn_hybrid hL₀ hf_cont hf_bound hf_lip hα q ht
  have heq := flowSegment_eq_forwardSol hL₀ hf_cont hf_bound hf_lip hα q x₀ ht
  rw [heq ⟨ht, le_rfl⟩, hf.forwardSol_eq_add_intervalIntegral x₀ t ⟨ht, le_rfl⟩]
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards with s hs
  rw [uIoc_of_le ht] at hs
  rw [heq ⟨hs.1.le, hs.2⟩]

/-- Integrability of `s ↦ f (flowSegment f α q x₀ t₀ s) (α s) q` on `[t₀, T]`. -/
theorem integrableOn_flowSegment_rhs {f : E → A → Q → E} {M_f L_f : ℝ} (hL₀ : 0 ≤ L_f)
    (hf_cont : ∀ q, Continuous (fun p : E × A ↦ f p.1 p.2 q))
    (hf_bound : ∀ x a q, ‖f x a q‖ ≤ M_f)
    (hf_lip : ∀ x y a q, ‖f x a q - f y a q‖ ≤ L_f * ‖x - y‖)
    {α : ℝ → A} (hα : Measurable α) (q : Q) (x₀ : E) {t₀ T : ℝ} (hT : t₀ ≤ T) :
    IntegrableOn (fun s ↦ f (flowSegment f α q x₀ t₀ s) (α s) q) (Icc t₀ T) := by
  have hf := isCaratheodoryLipschitzOn_hybrid hL₀ hf_cont hf_bound hf_lip hα q hT
  have hcont := (continuousOn_flowSegment hL₀ hf_cont hf_bound hf_lip hα q x₀ t₀).mono
    (Icc_subset_Ici_self : Icc t₀ T ⊆ Ici t₀)
  exact hf.integrableOn_comp hcont

/-- Almost-everywhere differential equation satisfied by `flowSegment f α q x₀ t₀` on `[t₀, T]`. -/
theorem ae_hasDerivAt_flowSegment {f : E → A → Q → E} {M_f L_f : ℝ} (hL₀ : 0 ≤ L_f)
    (hf_cont : ∀ q, Continuous (fun p : E × A ↦ f p.1 p.2 q))
    (hf_bound : ∀ x a q, ‖f x a q‖ ≤ M_f)
    (hf_lip : ∀ x y a q, ‖f x a q - f y a q‖ ≤ L_f * ‖x - y‖)
    {α : ℝ → A} (hα : Measurable α) (q : Q) (x₀ : E) {t₀ T : ℝ} (hT : t₀ ≤ T) :
    ∀ᵐ t ∂volume.restrict (Icc t₀ T),
      HasDerivAt (flowSegment f α q x₀ t₀) (f (flowSegment f α q x₀ t₀ t) (α t) q) t := by
  rcases hT.eq_or_lt with rfl | _
  · simp [Icc_self]
  have hf := isCaratheodoryLipschitzOn_hybrid hL₀ hf_cont hf_bound hf_lip hα q hT
  have heq := flowSegment_eq_forwardSol hL₀ hf_cont hf_bound hf_lip hα q x₀ hT
  have hderiv := hf.ae_hasDerivAt_forwardSol x₀
  rw [ae_restrict_iff' measurableSet_Icc]
  have hne1 : ∀ᵐ t : ℝ, t ≠ t₀ := by simp [ae_iff, measure_singleton]
  have hne2 : ∀ᵐ t : ℝ, t ≠ T := by simp [ae_iff, measure_singleton]
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hderiv, hne1, hne2] with
    t ht_d ht1 ht2 ht
  have hioo : t ∈ Ioo t₀ T := ⟨ht.1.lt_of_ne' ht1, ht.2.lt_of_ne ht2⟩
  rw [heq ht]
  refine (ht_d ht).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hioo.1 hioo.2] with s hs
  exact heq (Ioo_subset_Icc_self hs)

/-- **Almost-everywhere control congruence**: if `α₁` and `α₂` agree almost everywhere on
`[t₀, T]`, then `flowSegment` coincides identically on `[t₀, T]`. -/
theorem flowSegment_congr_ae {f : E → A → Q → E} {M_f L_f : ℝ} (hL₀ : 0 ≤ L_f)
    (hf_cont : ∀ q, Continuous (fun p : E × A ↦ f p.1 p.2 q))
    (hf_bound : ∀ x a q, ‖f x a q‖ ≤ M_f)
    (hf_lip : ∀ x y a q, ‖f x a q - f y a q‖ ≤ L_f * ‖x - y‖)
    {α₁ α₂ : ℝ → A} (hα₁ : Measurable α₁) (hα₂ : Measurable α₂)
    (q : Q) (x₀ : E) {t₀ T : ℝ} (hT : t₀ ≤ T)
    (hae : α₁ =ᵐ[volume.restrict (Icc t₀ T)] α₂) :
    EqOn (flowSegment f α₁ q x₀ t₀) (flowSegment f α₂ q x₀ t₀) (Icc t₀ T) := by
  let x₂ := flowSegment f α₂ q x₀ t₀
  have hf₁ := isCaratheodoryLipschitzOn_hybrid hL₀ hf_cont hf_bound hf_lip hα₁ q hT
  have hc₁ := (continuousOn_flowSegment hL₀ hf_cont hf_bound hf_lip hα₁ q x₀ t₀).mono
    (Icc_subset_Ici_self : Icc t₀ T ⊆ Ici t₀)
  have hc₂ := (continuousOn_flowSegment hL₀ hf_cont hf_bound hf_lip hα₂ q x₀ t₀).mono
    (Icc_subset_Ici_self : Icc t₀ T ⊆ Ici t₀)
  have hi₂ := integrableOn_flowSegment_rhs hL₀ hf_cont hf_bound hf_lip hα₂ q x₀ hT
  intro t ht
  have hbound := ODE.norm_sub_le_of_eq_add_intervalIntegral hf₁ hc₁ hc₂
    (f₂ := fun s x ↦ f x (α₂ s) q) hi₂
    (fun s hs ↦ by
      rw [flowSegment_self]
      exact flowSegment_eq_add_intervalIntegral hL₀ hf_cont hf_bound hf_lip hα₁ q x₀ hs.1)
    (fun s hs ↦ by
      rw [flowSegment_self]
      exact flowSegment_eq_add_intervalIntegral hL₀ hf_cont hf_bound hf_lip hα₂ q x₀ hs.1)
    t ht
  have hint0 : ∫ s in t₀..t, ‖f (x₂ s) (α₁ s) q - f (x₂ s) (α₂ s) q‖ = 0 := by
    rw [intervalIntegral.integral_of_le ht.1]
    refine integral_eq_zero_of_ae ?_
    have hae' : ∀ᵐ s ∂volume.restrict (Ioc t₀ t), α₁ s = α₂ s :=
      ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))
        hae
    filter_upwards [hae'] with s hs
    simp [hs]
  dsimp only [x₂] at hint0
  rw [flowSegment_self, flowSegment_self, sub_self, norm_zero, hint0, add_zero, zero_mul] at hbound
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hbound)

/-- **Cocycle / semigroup splitting** of `flowSegment`: for `t₀ ≤ t₁ ≤ t₂`, flowing from `t₀` to
`t₂` equals flowing from `t₀` to `t₁` and then from `t₁` to `t₂`. -/
theorem flowSegment_add {f : E → A → Q → E} {M_f L_f : ℝ} (hL₀ : 0 ≤ L_f)
    (hf_cont : ∀ q, Continuous (fun p : E × A ↦ f p.1 p.2 q))
    (hf_bound : ∀ x a q, ‖f x a q‖ ≤ M_f)
    (hf_lip : ∀ x y a q, ‖f x a q - f y a q‖ ≤ L_f * ‖x - y‖)
    {α : ℝ → A} (hα : Measurable α) (q : Q) (x₀ : E) {t₀ t₁ t₂ : ℝ}
    (ht₀₁ : t₀ ≤ t₁) (ht₁₂ : t₁ ≤ t₂) :
    flowSegment f α q x₀ t₀ t₂ =
      flowSegment f α q (flowSegment f α q x₀ t₀ t₁) t₁ t₂ := by
  have ht₀₂ : t₀ ≤ t₂ := ht₀₁.trans ht₁₂
  let y := flowSegment f α q x₀ t₀
  have hy_cont : ContinuousOn y (Icc t₁ t₂) :=
    (continuousOn_flowSegment hL₀ hf_cont hf_bound hf_lip hα q x₀ t₀).mono
      (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ht₀₁))
  have hint_full : IntegrableOn (fun s ↦ f (y s) (α s) q) (Icc t₀ t₂) :=
    integrableOn_flowSegment_rhs hL₀ hf_cont hf_bound hf_lip hα q x₀ ht₀₂
  have hy_eq : ∀ s ∈ Icc t₁ t₂, y s = y t₁ + ∫ u in t₁..s, f (y u) (α u) q := by
    intro s hs
    have hs₀ : t₀ ≤ s := ht₀₁.trans hs.1
    have hys : y s = x₀ + ∫ u in t₀..s, f (y u) (α u) q :=
      flowSegment_eq_add_intervalIntegral hL₀ hf_cont hf_bound hf_lip hα q x₀ hs₀
    have hyt₁ : y t₁ = x₀ + ∫ u in t₀..t₁, f (y u) (α u) q :=
      flowSegment_eq_add_intervalIntegral hL₀ hf_cont hf_bound hf_lip hα q x₀ ht₀₁
    have h1 : IntervalIntegrable (fun u ↦ f (y u) (α u) q) volume t₀ t₁ :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht₀₁).mpr
        (hint_full.mono_set (Icc_subset_Icc_right ht₁₂))
    have h2 : IntervalIntegrable (fun u ↦ f (y u) (α u) q) volume t₁ s :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
        (hint_full.mono_set (Icc_subset_Icc ht₀₁ hs.2))
    rw [hys, hyt₁, ← intervalIntegral.integral_add_adjacent_intervals h1 h2, add_assoc]
  have hf₁₂ := isCaratheodoryLipschitzOn_hybrid hL₀ hf_cont hf_bound hf_lip hα q ht₁₂
  have heq_f := flowSegment_eq_forwardSol hL₀ hf_cont hf_bound hf_lip hα q (y t₁) ht₁₂
  have heq := hf₁₂.eqOn_forwardSol_of_eq_add_intervalIntegral hy_cont hy_eq
  rw [heq_f ⟨ht₁₂, le_rfl⟩]
  exact heq ⟨ht₁₂, le_rfl⟩

/-- **Time-shift invariance** of autonomous hybrid mode flows: flowing under `s ↦ α (h + s)` on
`[t₀, t]` coincides with flowing under `α` on `[h + t₀, h + t]`. -/
theorem flowSegment_shift {f : E → A → Q → E} {M_f L_f : ℝ} (hL₀ : 0 ≤ L_f)
    (hf_cont : ∀ q, Continuous (fun p : E × A ↦ f p.1 p.2 q))
    (hf_bound : ∀ x a q, ‖f x a q‖ ≤ M_f)
    (hf_lip : ∀ x y a q, ‖f x a q - f y a q‖ ≤ L_f * ‖x - y‖)
    {α : ℝ → A} (hα : Measurable α) (q : Q) (x₀ : E) (h : ℝ) {t₀ t : ℝ} (ht : t₀ ≤ t) :
    flowSegment f (fun s ↦ α (h + s)) q x₀ t₀ t =
      flowSegment f α q x₀ (h + t₀) (h + t) := by
  let z : ℝ → E := fun s ↦ flowSegment f α q x₀ (h + t₀) (h + s)
  have hz_cont : ContinuousOn z (Icc t₀ t) := by
    have hcont := continuousOn_flowSegment hL₀ hf_cont hf_bound hf_lip hα q x₀ (h + t₀)
    exact hcont.comp (continuous_const.add continuous_id).continuousOn
      (fun s hs ↦ by simpa [add_le_add_iff_left] using hs.1)
  have hz_eq : ∀ r ∈ Icc t₀ t,
      z r = x₀ + ∫ s in t₀..r, f (z s) (α (h + s)) q := by
    intro r hr
    have hhr : h + t₀ ≤ h + r := add_le_add_right hr.1 h
    have heq := flowSegment_eq_add_intervalIntegral hL₀ hf_cont hf_bound hf_lip hα q x₀ hhr
    dsimp only [z]
    rw [heq]
    congr 1
    exact (intervalIntegral.integral_comp_add_left
      (fun u ↦ f (flowSegment f α q x₀ (h + t₀) u) (α u) q) h).symm
  have hα_s : Measurable (fun s ↦ α (h + s)) := hα.comp (measurable_const.add measurable_id)
  have hf := isCaratheodoryLipschitzOn_hybrid hL₀ hf_cont hf_bound hf_lip hα_s q ht
  have heq_f := flowSegment_eq_forwardSol hL₀ hf_cont hf_bound hf_lip hα_s q x₀ ht
  have heq := hf.eqOn_forwardSol_of_eq_add_intervalIntegral hz_cont hz_eq
  rw [heq_f ⟨ht, le_rfl⟩]
  exact (heq ⟨ht, le_rfl⟩).symm

/-- **Speed / displacement bound** on `flowSegment`: `dist (flowSegment ... t) x₀ ≤ M_f * (t - t₀)`
for `t₀ ≤ t`. -/
theorem dist_flowSegment_le {f : E → A → Q → E} {M_f L_f : ℝ} (hL₀ : 0 ≤ L_f)
    (hf_cont : ∀ q, Continuous (fun p : E × A ↦ f p.1 p.2 q))
    (hf_bound : ∀ x a q, ‖f x a q‖ ≤ M_f)
    (hf_lip : ∀ x y a q, ‖f x a q - f y a q‖ ≤ L_f * ‖x - y‖)
    {α : ℝ → A} (hα : Measurable α) (q : Q) (x₀ : E) {t₀ t : ℝ} (ht : t₀ ≤ t) :
    dist (flowSegment f α q x₀ t₀ t) x₀ ≤ M_f * (t - t₀) := by
  rw [dist_eq_norm, flowSegment_eq_add_intervalIntegral hL₀ hf_cont hf_bound hf_lip hα q x₀ ht,
    add_sub_cancel_left]
  have hint := integrableOn_flowSegment_rhs hL₀ hf_cont hf_bound hf_lip hα q x₀ ht
  have hii : IntervalIntegrable (fun _ : ℝ ↦ M_f) volume t₀ t := intervalIntegrable_const
  calc ‖∫ s in t₀..t, f (flowSegment f α q x₀ t₀ s) (α s) q‖
      ≤ ∫ s in t₀..t, ‖f (flowSegment f α q x₀ t₀ s) (α s) q‖ :=
        intervalIntegral.norm_integral_le_integral_norm ht
    _ ≤ ∫ _ in t₀..t, M_f := by
        refine intervalIntegral.integral_mono_on ht ?_ hii
          (fun s _ ↦ hf_bound _ (α s) q)
        exact ((intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr hint).norm
    _ = M_f * (t - t₀) := by simp [smul_eq_mul, mul_comm]

/-- **Grönwall state stability** on `flowSegment`:
`‖flowSegment ... x₀ t₀ t - flowSegment ... y₀ t₀ t‖ ≤ ‖x₀ - y₀‖ * exp (L_f * (t - t₀))`. -/
theorem norm_flowSegment_sub_le {f : E → A → Q → E} {M_f L_f : ℝ} (hL₀ : 0 ≤ L_f)
    (hf_cont : ∀ q, Continuous (fun p : E × A ↦ f p.1 p.2 q))
    (hf_bound : ∀ x a q, ‖f x a q‖ ≤ M_f)
    (hf_lip : ∀ x y a q, ‖f x a q - f y a q‖ ≤ L_f * ‖x - y‖)
    {α : ℝ → A} (hα : Measurable α) (q : Q) (x₀ y₀ : E) {t₀ t : ℝ} (ht : t₀ ≤ t) :
    ‖flowSegment f α q x₀ t₀ t - flowSegment f α q y₀ t₀ t‖ ≤
      ‖x₀ - y₀‖ * Real.exp (L_f * (t - t₀)) := by
  have hf := isCaratheodoryLipschitzOn_hybrid hL₀ hf_cont hf_bound hf_lip hα q ht
  have hc₁ := (continuousOn_flowSegment hL₀ hf_cont hf_bound hf_lip hα q x₀ t₀).mono
    (Icc_subset_Ici_self : Icc t₀ t ⊆ Ici t₀)
  have hc₂ := (continuousOn_flowSegment hL₀ hf_cont hf_bound hf_lip hα q y₀ t₀).mono
    (Icc_subset_Ici_self : Icc t₀ t ⊆ Ici t₀)
  have hi₂ := integrableOn_flowSegment_rhs hL₀ hf_cont hf_bound hf_lip hα q y₀ ht
  have hbound := ODE.norm_sub_le_of_eq_add_intervalIntegral hf hc₁ hc₂
    (f₂ := fun s x ↦ f x (α s) q) hi₂
    (fun s hs ↦ by
      rw [flowSegment_self]
      exact flowSegment_eq_add_intervalIntegral hL₀ hf_cont hf_bound hf_lip hα q x₀ hs.1)
    (fun s hs ↦ by
      rw [flowSegment_self]
      exact flowSegment_eq_add_intervalIntegral hL₀ hf_cont hf_bound hf_lip hα q y₀ hs.1)
    t ⟨ht, le_rfl⟩
  simpa [sub_self, norm_zero, intervalIntegral.integral_zero, add_zero, smul_eq_mul,
    mul_comm] using hbound

end ModeFlow

/-! ### Discrete switching schedules and active mode tracking -/

section SwitchingSchedules

variable {Q : Type*}

/-- A finite switching schedule `σ : List (ℝ × Q)` is permitted from initial time `t₀` and mode
`q₀` under transition relation `P : Q → Set Q` if the switching times are consecutive nondecreasing
starting from `t₀` and every mode transition lies in `P`. -/
def IsPermittedSchedule (P : Q → Set Q) (t₀ : ℝ) (q₀ : Q) : List (ℝ × Q) → Prop
  | [] => True
  | (s, q') :: σ => t₀ ≤ s ∧ q' ∈ P q₀ ∧ IsPermittedSchedule P s q' σ

/-- Definitional unfolding of `PaperLib.Dynamics.IsPermittedSchedule`. -/
theorem isPermittedSchedule_def (P : Q → Set Q) (t₀ : ℝ) (q₀ : Q) :
    IsPermittedSchedule P t₀ q₀ = fun σ ↦ match σ with
      | [] => True
      | (s, q') :: σ' => t₀ ≤ s ∧ q' ∈ P q₀ ∧ IsPermittedSchedule P s q' σ' := by
  funext σ; cases σ <;> rfl

@[simp, grind =]
theorem isPermittedSchedule_nil (P : Q → Set Q) (t₀ : ℝ) (q₀ : Q) :
    IsPermittedSchedule P t₀ q₀ [] ↔ True := by
  rw [isPermittedSchedule_def]

@[simp, grind =]
theorem isPermittedSchedule_cons (P : Q → Set Q) (t₀ : ℝ) (q₀ : Q) (s : ℝ) (q' : Q)
    (σ : List (ℝ × Q)) :
    IsPermittedSchedule P t₀ q₀ ((s, q') :: σ) ↔
      t₀ ≤ s ∧ q' ∈ P q₀ ∧ IsPermittedSchedule P s q' σ := by
  rw [isPermittedSchedule_def]

/-- Monotonicity of initial time in `PaperLib.Dynamics.IsPermittedSchedule`. -/
theorem IsPermittedSchedule.mono_time {P : Q → Set Q} {t₀ t₁ : ℝ} {q₀ : Q} {σ : List (ℝ × Q)}
    (h : IsPermittedSchedule P t₀ q₀ σ) (hle : t₁ ≤ t₀) : IsPermittedSchedule P t₁ q₀ σ := by
  cases σ with
  | nil => simp
  | cons p σ' =>
      rw [isPermittedSchedule_cons] at h ⊢
      exact ⟨hle.trans h.1, h.2.1, h.2.2⟩

/-- Every switching time appearing in a permitted schedule starting from `t₀` is at least `t₀`. -/
theorem IsPermittedSchedule.le_of_mem {P : Q → Set Q} {t₀ : ℝ} {q₀ : Q} {σ : List (ℝ × Q)}
    (h : IsPermittedSchedule P t₀ q₀ σ) {p : ℝ × Q} (hp : p ∈ σ) : t₀ ≤ p.1 := by
  induction σ generalizing t₀ q₀ with
  | nil => cases hp
  | cons a σ' ih =>
      rw [isPermittedSchedule_cons] at h
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact h.1
      · exact h.1.trans (ih h.2.2 hp')

/-- Final discrete mode reached after applying all switches in `σ` starting from `q₀`. -/
def finalMode (q₀ : Q) : List (ℝ × Q) → Q
  | [] => q₀
  | (_, q') :: σ => finalMode q' σ

/-- Definitional unfolding of `PaperLib.Dynamics.finalMode`. -/
theorem finalMode_def (q₀ : Q) :
    finalMode q₀ = fun σ ↦ match σ with
      | [] => q₀
      | (_, q') :: σ' => finalMode q' σ' := by
  funext σ; cases σ <;> rfl

@[simp, grind =]
theorem finalMode_nil (q₀ : Q) : finalMode q₀ [] = q₀ := by
  rw [finalMode_def]

@[simp, grind =]
theorem finalMode_cons (q₀ : Q) (s : ℝ) (q' : Q) (σ : List (ℝ × Q)) :
    finalMode q₀ ((s, q') :: σ) = finalMode q' σ := by
  rw [finalMode_def]

/-- `PaperLib.Dynamics.finalMode` over list concatenation. -/
theorem finalMode_append (q₀ : Q) (σ₁ σ₂ : List (ℝ × Q)) :
    finalMode q₀ (σ₁ ++ σ₂) = finalMode (finalMode q₀ σ₁) σ₂ := by
  induction σ₁ generalizing q₀ with
  | nil => simp
  | cons p σ₁' ih => rcases p with ⟨s, q'⟩; simp [ih]

/-- Right-continuous active discrete mode at time `t` along switching schedule `σ` starting from
`q₀`: instantaneous switches `(s, q')` update on `s ≤ t`. -/
noncomputable def activeMode (q₀ : Q) (σ : List (ℝ × Q)) (t : ℝ) : Q :=
  match σ with
  | [] => q₀
  | (s, q') :: σ' =>
      let _ := Classical.propDecidable
      if s ≤ t then activeMode q' σ' t else q₀

/-- Definitional unfolding of `PaperLib.Dynamics.activeMode`. -/
theorem activeMode_def (q₀ : Q) (σ : List (ℝ × Q)) (t : ℝ) :
    activeMode q₀ σ t = match σ with
      | [] => q₀
      | (s, q') :: σ' =>
          let _ := Classical.propDecidable
          if s ≤ t then activeMode q' σ' t else q₀ := by
  cases σ <;> rfl

@[simp, grind =]
theorem activeMode_nil (q₀ : Q) (t : ℝ) : activeMode q₀ [] t = q₀ := by
  rw [activeMode_def]

@[simp, grind =]
theorem activeMode_cons (q₀ : Q) (s : ℝ) (q' : Q) (σ : List (ℝ × Q)) (t : ℝ) :
    activeMode q₀ ((s, q') :: σ) t =
      let _ := Classical.propDecidable
      if s ≤ t then activeMode q' σ t else q₀ := by
  rw [activeMode_def]

/-- If `t` precedes every time in `σ`, then `activeMode q₀ σ t = q₀`. -/
theorem activeMode_of_forall_lt {q₀ : Q} {σ : List (ℝ × Q)} {t : ℝ}
    (hlt : ∀ p ∈ σ, t < p.1) : activeMode q₀ σ t = q₀ := by
  cases σ with
  | nil => simp
  | cons p σ' =>
      classical
      rw [activeMode_cons]
      have hp : t < p.1 := hlt p List.mem_cons_self
      simp [not_le.mpr hp]

/-- **Local right-constancy** of `PaperLib.Dynamics.activeMode`: for every schedule `σ` and
time `t`, there exists `δ > 0` such that `activeMode q₀ σ` is constant on `[t, t + δ)`. -/
theorem activeMode_local_right_const (q₀ : Q) (σ : List (ℝ × Q)) (t : ℝ) :
    ∃ δ > 0, ∀ u ∈ Ico t (t + δ), activeMode q₀ σ u = activeMode q₀ σ t := by
  induction σ generalizing q₀ with
  | nil => exact ⟨1, one_pos, fun _ _ ↦ rfl⟩
  | cons p σ' ih =>
      classical
      rcases p with ⟨s, q'⟩
      by_cases hst : s ≤ t
      · obtain ⟨δ, hδ, hconst⟩ := ih q'
        refine ⟨δ, hδ, fun u hu ↦ ?_⟩
        have hsu : s ≤ u := hst.trans hu.1
        simp only [activeMode_cons, hsu, ↓reduceIte, hst]
        exact hconst u hu
      · have hts : t < s := lt_of_not_ge hst
        refine ⟨s - t, sub_pos.mpr hts, fun u hu ↦ ?_⟩
        have hus : ¬ s ≤ u := not_le.mpr (by linarith [hu.2])
        simp [activeMode_cons, hst, hus]

/-- Shifting a permitted schedule by `-t` preserves `IsPermittedSchedule`. -/
theorem IsPermittedSchedule.map_sub {P : Q → Set Q} {t₀ t : ℝ} {q₀ : Q} {σ : List (ℝ × Q)}
    (h : IsPermittedSchedule P t₀ q₀ σ) :
    IsPermittedSchedule P (t₀ - t) q₀ (σ.map fun p ↦ (p.1 - t, p.2)) := by
  induction σ generalizing t₀ q₀ with
  | nil => simp
  | cons p σ' ih =>
      rw [isPermittedSchedule_cons] at h
      simp only [List.map_cons, isPermittedSchedule_cons]
      exact ⟨sub_le_sub_right h.1 t, h.2.1, ih h.2.2⟩

/-- Shifting a permitted schedule by `+t` preserves `IsPermittedSchedule`. -/
theorem IsPermittedSchedule.map_add {P : Q → Set Q} {t₀ t : ℝ} {q₀ : Q} {σ : List (ℝ × Q)}
    (h : IsPermittedSchedule P t₀ q₀ σ) :
    IsPermittedSchedule P (t + t₀) q₀ (σ.map fun p ↦ (t + p.1, p.2)) := by
  induction σ generalizing t₀ q₀ with
  | nil => simp
  | cons p σ' ih =>
      rw [isPermittedSchedule_cons] at h
      simp only [List.map_cons, isPermittedSchedule_cons]
      exact ⟨add_le_add_right h.1 t, h.2.1, ih h.2.2⟩

/-- Concatenating permitted schedules when `σ₂` starts at `t ≥ t₀` after all times in `σ₁` from
`finalMode q₀ σ₁`. -/
theorem IsPermittedSchedule.append {P : Q → Set Q} {t₀ t : ℝ} (ht₀t : t₀ ≤ t) {q₀ : Q}
    {σ₁ σ₂ : List (ℝ × Q)} (h₁ : IsPermittedSchedule P t₀ q₀ σ₁) (h₁_le : ∀ p ∈ σ₁, p.1 ≤ t)
    (h₂ : IsPermittedSchedule P t (finalMode q₀ σ₁) σ₂) :
    IsPermittedSchedule P t₀ q₀ (σ₁ ++ σ₂) := by
  induction σ₁ generalizing t₀ q₀ with
  | nil => simpa using h₂.mono_time ht₀t
  | cons p σ₁' ih =>
      rw [isPermittedSchedule_cons] at h₁
      simp only [List.cons_append]
      have hp_le : p.1 ≤ t := h₁_le p List.mem_cons_self
      rw [finalMode_cons] at h₂
      refine ⟨h₁.1, h₁.2.1,
        ih hp_le h₁.2.2 (fun r hr ↦ h₁_le r (List.mem_cons_of_mem _ hr)) h₂⟩

/-- Active mode of a time-shifted schedule. -/
theorem activeMode_map_sub (q₀ : Q) (σ : List (ℝ × Q)) (t u : ℝ) :
    activeMode q₀ (σ.map fun p ↦ (p.1 - t, p.2)) u = activeMode q₀ σ (t + u) := by
  induction σ generalizing q₀ with
  | nil => simp
  | cons p σ' ih =>
      classical
      rcases p with ⟨s, q'⟩
      simp only [List.map_cons, activeMode_cons, sub_le_iff_le_add']
      split_ifs <;> simp [ih]

/-- Active mode of a forward-shifted schedule `σ.map (fun p ↦ (t + p.1, p.2))`. -/
theorem activeMode_map_add (q₀ : Q) (σ : List (ℝ × Q)) (t u : ℝ) :
    activeMode q₀ (σ.map fun p ↦ (t + p.1, p.2)) (t + u) = activeMode q₀ σ u := by
  induction σ generalizing q₀ with
  | nil => simp
  | cons p σ' ih =>
      classical
      rcases p with ⟨s, q'⟩
      simp only [List.map_cons, activeMode_cons, add_le_add_iff_left]
      split_ifs <;> simp [ih]

/-- Prefix of a schedule collecting switches at times `≤ t`. -/
noncomputable def prefixSchedule (t : ℝ) (σ : List (ℝ × Q)) : List (ℝ × Q) :=
  match σ with
  | [] => []
  | p :: σ' =>
      let _ := Classical.propDecidable
      if p.1 ≤ t then p :: prefixSchedule t σ' else []

/-- Definitional unfolding of `PaperLib.Dynamics.prefixSchedule`. -/
theorem prefixSchedule_def (t : ℝ) (σ : List (ℝ × Q)) :
    prefixSchedule (Q := Q) t σ = match σ with
      | [] => []
      | p :: σ' =>
          let _ := Classical.propDecidable
          if p.1 ≤ t then p :: prefixSchedule t σ' else [] := by
  cases σ <;> rfl

@[simp, grind =]
theorem prefixSchedule_nil (t : ℝ) : prefixSchedule (Q := Q) t [] = [] := by
  rw [prefixSchedule_def]

@[simp, grind =]
theorem prefixSchedule_cons (t : ℝ) (p : ℝ × Q) (σ : List (ℝ × Q)) :
    prefixSchedule t (p :: σ) =
      let _ := Classical.propDecidable
      if p.1 ≤ t then p :: prefixSchedule t σ else [] := by
  rw [prefixSchedule_def]

/-- Time-shifted suffix of a schedule collecting switches strictly after `t` (shifted by `-t`). -/
noncomputable def suffixSchedule (t : ℝ) (σ : List (ℝ × Q)) : List (ℝ × Q) :=
  match σ with
  | [] => []
  | p :: σ' =>
      let _ := Classical.propDecidable
      if p.1 ≤ t then suffixSchedule t σ' else (p.1 - t, p.2) :: suffixSchedule t σ'

/-- Definitional unfolding of `PaperLib.Dynamics.suffixSchedule`. -/
theorem suffixSchedule_def (t : ℝ) (σ : List (ℝ × Q)) :
    suffixSchedule (Q := Q) t σ = match σ with
      | [] => []
      | p :: σ' =>
          let _ := Classical.propDecidable
          if p.1 ≤ t then suffixSchedule t σ' else (p.1 - t, p.2) :: suffixSchedule t σ' := by
  cases σ <;> rfl

@[simp, grind =]
theorem suffixSchedule_nil (t : ℝ) : suffixSchedule (Q := Q) t [] = [] := by
  rw [suffixSchedule_def]

@[simp, grind =]
theorem suffixSchedule_cons (t : ℝ) (p : ℝ × Q) (σ : List (ℝ × Q)) :
    suffixSchedule t (p :: σ) =
      let _ := Classical.propDecidable
      if p.1 ≤ t then suffixSchedule t σ else (p.1 - t, p.2) :: suffixSchedule t σ := by
  rw [suffixSchedule_def]

/-- Every element of `prefixSchedule t σ` has time at most `t`. -/
theorem mem_prefixSchedule_le {t : ℝ} {σ : List (ℝ × Q)} {p : ℝ × Q}
    (hp : p ∈ prefixSchedule t σ) : p.1 ≤ t := by
  induction σ with
  | nil => simp at hp
  | cons a σ' ih =>
      classical
      rw [prefixSchedule_cons] at hp
      split_ifs at hp with h
      · rcases List.mem_cons.mp hp with rfl | hp'
        · exact h
        · exact ih hp'
      · simp at hp

/-- Every element of `suffixSchedule t σ` has strictly positive time. -/
theorem mem_suffixSchedule_pos {t : ℝ} {σ : List (ℝ × Q)} {p : ℝ × Q}
    (hp : p ∈ suffixSchedule t σ) : 0 < p.1 := by
  induction σ with
  | nil => simp at hp
  | cons a σ' ih =>
      classical
      rw [suffixSchedule_cons] at hp
      split_ifs at hp with h
      · exact ih hp
      · rcases List.mem_cons.mp hp with rfl | hp'
        · exact sub_pos.mpr (lt_of_not_ge h)
        · exact ih hp'

/-- `prefixSchedule t σ` preserves `IsPermittedSchedule`. -/
theorem IsPermittedSchedule.prefixSchedule {P : Q → Set Q} {t₀ t : ℝ} {q₀ : Q}
    {σ : List (ℝ × Q)} (h : IsPermittedSchedule P t₀ q₀ σ) :
    IsPermittedSchedule P t₀ q₀ (prefixSchedule t σ) := by
  induction σ generalizing t₀ q₀ with
  | nil => simp
  | cons p σ' ih =>
      classical
      rcases p with ⟨s, q'⟩
      rw [isPermittedSchedule_cons] at h
      rw [prefixSchedule_cons]
      split_ifs
      · rw [isPermittedSchedule_cons]
        exact ⟨h.1, h.2.1, ih h.2.2⟩
      · simp

/-- When `t < t₀` and `IsPermittedSchedule P t₀ q₀ σ`, `suffixSchedule t σ` coincides with
`σ.map (fun p ↦ (p.1 - t, p.2))`. -/
theorem suffixSchedule_eq_map_sub_of_lt {P : Q → Set Q} {t₀ t : ℝ} {q₀ : Q}
    {σ : List (ℝ × Q)} (h : IsPermittedSchedule P t₀ q₀ σ) (ht : t < t₀) :
    suffixSchedule t σ = σ.map (fun p ↦ (p.1 - t, p.2)) := by
  induction σ generalizing t₀ q₀ with
  | nil => simp
  | cons p σ' ih =>
      classical
      rcases p with ⟨s, q'⟩
      rw [isPermittedSchedule_cons] at h
      have hts : t < s := ht.trans_le h.1
      rw [suffixSchedule_cons, List.map_cons]
      split_ifs with hle
      · exact False.elim (not_le_of_gt hts hle)
      · congr 1; exact ih h.2.2 hts

/-- `suffixSchedule t σ` is permitted from time `0` and mode `activeMode q₀ σ t`. -/
theorem IsPermittedSchedule.suffixSchedule {P : Q → Set Q} {t₀ t : ℝ} {q₀ : Q}
    {σ : List (ℝ × Q)} (h : IsPermittedSchedule P t₀ q₀ σ) :
    IsPermittedSchedule P 0 (activeMode q₀ σ t) (suffixSchedule t σ) := by
  induction σ generalizing t₀ q₀ with
  | nil => simp
  | cons p σ' ih =>
      classical
      rcases p with ⟨s, q'⟩
      rw [isPermittedSchedule_cons] at h
      rw [activeMode_cons, suffixSchedule_cons]
      split_ifs with hst
      · exact ih h.2.2
      · have hts : t < s := lt_of_not_ge hst
        rw [isPermittedSchedule_cons]
        refine ⟨sub_nonneg.mpr hts.le, h.2.1, ?_⟩
        rw [suffixSchedule_eq_map_sub_of_lt h.2.2 hts]
        exact h.2.2.map_sub

/-- `finalMode q₀ (prefixSchedule t σ) = activeMode q₀ σ t` unconditionally. -/
theorem finalMode_prefixSchedule (q₀ : Q) (t : ℝ) (σ : List (ℝ × Q)) :
    finalMode q₀ (prefixSchedule t σ) = activeMode q₀ σ t := by
  induction σ generalizing q₀ with
  | nil => simp
  | cons p σ' ih =>
      classical
      rcases p with ⟨s, q'⟩
      rw [prefixSchedule_cons, activeMode_cons]
      split_ifs <;> simp [ih]

/-- Active mode of `prefixSchedule t σ` agrees with `activeMode q₀ σ` for all `u ≤ t`. -/
theorem activeMode_prefixSchedule {q₀ : Q} {σ : List (ℝ × Q)} {t u : ℝ} (hut : u ≤ t) :
    activeMode q₀ (prefixSchedule t σ) u = activeMode q₀ σ u := by
  induction σ generalizing q₀ with
  | nil => simp
  | cons p σ' ih =>
      classical
      rcases p with ⟨s, q'⟩
      rw [prefixSchedule_cons, activeMode_cons]
      by_cases hst : s ≤ t
      · dsimp only; simp only [hst, ↓reduceIte, activeMode_cons]
        split_ifs
        · exact ih
        · rfl
      · dsimp only; simp only [hst, ↓reduceIte, activeMode_nil]
        have hus : ¬ s ≤ u := not_le.mpr (hut.trans_lt (lt_of_not_ge hst))
        simp [hus]

/-- Active mode of `suffixSchedule t σ` from `activeMode q₀ σ t` matches `activeMode q₀ σ (t + u)`
for all `0 ≤ u` along a permitted schedule. -/
theorem activeMode_suffixSchedule {P : Q → Set Q} {t₀ : ℝ} {q₀ : Q} {σ : List (ℝ × Q)}
    (h : IsPermittedSchedule P t₀ q₀ σ) (t : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    activeMode (activeMode q₀ σ t) (suffixSchedule t σ) u = activeMode q₀ σ (t + u) := by
  induction σ generalizing t₀ q₀ with
  | nil => simp
  | cons p σ' ih =>
      classical
      rcases p with ⟨s, q'⟩
      rw [isPermittedSchedule_cons] at h
      rw [activeMode_cons, suffixSchedule_cons, activeMode_cons]
      dsimp only
      by_cases hst : s ≤ t
      · have hstu : s ≤ t + u := hst.trans (le_add_of_nonneg_right hu)
        simp only [hst, hstu, ↓reduceIte]
        exact ih h.2.2
      · have hts : t < s := lt_of_not_ge hst
        simp only [hst, ↓reduceIte, activeMode_cons]
        by_cases hstu : s ≤ t + u
        · have hsub : s - t ≤ u := sub_le_iff_le_add'.mpr hstu
          simp only [hsub, hstu, ↓reduceIte,
            suffixSchedule_eq_map_sub_of_lt h.2.2 hts, activeMode_map_sub]
        · have hsub : ¬ s - t ≤ u := fun h' ↦ hstu (sub_le_iff_le_add'.mp h')
          simp [hsub, hstu]

/-- Active mode of spliced schedules `σ₁ ++ σ₂.map (fun p ↦ (t + p.1, p.2))` for `u < t`. -/
theorem activeMode_splice_lt {q₀ : Q} {σ₁ σ₂ : List (ℝ × Q)} {t u : ℝ}
    (h₂ : ∀ p ∈ σ₂, 0 ≤ p.1) (hut : u < t) :
    activeMode q₀ (σ₁ ++ σ₂.map (fun p ↦ (t + p.1, p.2))) u = activeMode q₀ σ₁ u := by
  induction σ₁ generalizing q₀ with
  | nil =>
      rw [List.nil_append, activeMode_nil]
      exact activeMode_of_forall_lt fun p hp ↦ by
        rcases List.mem_map.mp hp with ⟨r, hr, rfl⟩
        linarith [h₂ r hr]
  | cons p σ₁' ih =>
      classical
      rcases p with ⟨s, q'⟩
      simp only [List.cons_append, activeMode_cons]
      split_ifs
      · exact ih
      · rfl

/-- Active mode of spliced schedules for `t + u` with `0 ≤ u`. -/
theorem activeMode_splice_ge {q₀ : Q} {σ₁ σ₂ : List (ℝ × Q)} {t u : ℝ}
    (h₁ : ∀ p ∈ σ₁, p.1 ≤ t) (hu : 0 ≤ u) :
    activeMode q₀ (σ₁ ++ σ₂.map (fun p ↦ (t + p.1, p.2))) (t + u) =
      activeMode (finalMode q₀ σ₁) σ₂ u := by
  induction σ₁ generalizing q₀ with
  | nil => simp [activeMode_map_add]
  | cons p σ₁' ih =>
      classical
      rcases p with ⟨s, q'⟩
      have hst : s ≤ t + u := (h₁ (s, q') List.mem_cons_self).trans (le_add_of_nonneg_right hu)
      simp only [List.cons_append, activeMode_cons, hst, ↓reduceIte, finalMode_cons]
      exact ih fun r hr ↦ h₁ r (List.mem_cons_of_mem _ hr)

end SwitchingSchedules

/-! ### Hybrid trajectories -/

section HybridTrajectory

variable {E A Q : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A]

/-- Hybrid state trajectory starting from `(q₀, x₀)` at time `t₀` under control `α` and switching
schedule `σ : List (ℝ × Q)`. -/
noncomputable def hybridTrajFrom (f : E → A → Q → E) (α : ℝ → A)
    (q₀ : Q) (x₀ : E) (t₀ : ℝ) : List (ℝ × Q) → ℝ → E
  | [], t => flowSegment f α q₀ x₀ t₀ t
  | (s, q') :: σ', t =>
      let _ := Classical.propDecidable
      if t ≤ s then flowSegment f α q₀ x₀ t₀ t
      else hybridTrajFrom f α q' (flowSegment f α q₀ x₀ t₀ s) s σ' t

/-- Definitional unfolding of `PaperLib.Dynamics.hybridTrajFrom`. -/
theorem hybridTrajFrom_def (f : E → A → Q → E) (α : ℝ → A)
    (q₀ : Q) (x₀ : E) (t₀ : ℝ) :
    hybridTrajFrom f α q₀ x₀ t₀ = fun σ t ↦ match σ with
      | [] => flowSegment f α q₀ x₀ t₀ t
      | (s, q') :: σ' =>
          let _ := Classical.propDecidable
          if t ≤ s then flowSegment f α q₀ x₀ t₀ t
          else hybridTrajFrom f α q' (flowSegment f α q₀ x₀ t₀ s) s σ' t := by
  funext σ t; cases σ <;> rfl

@[simp, grind =]
theorem hybridTrajFrom_nil (f : E → A → Q → E) (α : ℝ → A) (q₀ : Q) (x₀ : E) (t₀ t : ℝ) :
    hybridTrajFrom f α q₀ x₀ t₀ [] t = flowSegment f α q₀ x₀ t₀ t := by
  rw [hybridTrajFrom_def]

@[simp, grind =]
theorem hybridTrajFrom_cons (f : E → A → Q → E) (α : ℝ → A) (q₀ : Q) (x₀ : E) (t₀ s : ℝ)
    (q' : Q) (σ' : List (ℝ × Q)) (t : ℝ) :
    hybridTrajFrom f α q₀ x₀ t₀ ((s, q') :: σ') t =
      let _ := Classical.propDecidable
      if t ≤ s then flowSegment f α q₀ x₀ t₀ t
      else hybridTrajFrom f α q' (flowSegment f α q₀ x₀ t₀ s) s σ' t := by
  rw [hybridTrajFrom_def]

/-- When `t ≤ t₀` along a permitted schedule from `t₀`, `hybridTrajFrom` returns `x₀`. -/
theorem hybridTrajFrom_of_le {P : Q → Set Q} {f : E → A → Q → E} {α : ℝ → A}
    {q₀ : Q} {x₀ : E} {t₀ t : ℝ} {σ : List (ℝ × Q)}
    (hσ : IsPermittedSchedule P t₀ q₀ σ) (ht : t ≤ t₀) :
    hybridTrajFrom f α q₀ x₀ t₀ σ t = x₀ := by
  cases σ with
  | nil => exact flowSegment_of_le ht
  | cons p σ' =>
      classical
      rcases p with ⟨s, q'⟩
      rw [isPermittedSchedule_cons] at hσ
      simp only [hybridTrajFrom_cons]
      split_ifs with hle
      · exact flowSegment_of_le ht
      · exact False.elim (hle (ht.trans hσ.1))

/-- At `t = t₀` along a permitted schedule from `t₀`, `hybridTrajFrom` equals `x₀`. -/
theorem hybridTrajFrom_self {P : Q → Set Q} {f : E → A → Q → E} {α : ℝ → A}
    {q₀ : Q} {x₀ : E} {t₀ : ℝ} {σ : List (ℝ × Q)}
    (hσ : IsPermittedSchedule P t₀ q₀ σ) :
    hybridTrajFrom f α q₀ x₀ t₀ σ t₀ = x₀ :=
  hybridTrajFrom_of_le hσ le_rfl

/-- On `[t₀, t]`, `hybridTrajFrom` agrees with the trajectory along `prefixSchedule t σ`. -/
theorem hybridTrajFrom_eq_prefixSchedule {f : E → A → Q → E} {α : ℝ → A}
    {q₀ : Q} {x₀ : E} {t₀ : ℝ} {σ : List (ℝ × Q)} {t u : ℝ} (hut : u ≤ t) :
    hybridTrajFrom f α q₀ x₀ t₀ (prefixSchedule t σ) u =
      hybridTrajFrom f α q₀ x₀ t₀ σ u := by
  induction σ generalizing q₀ x₀ t₀ with
  | nil => simp
  | cons p σ' ih =>
      classical
      rcases p with ⟨s, q'⟩
      rw [prefixSchedule_cons]
      split_ifs with hst
      · simp only [hybridTrajFrom_cons]
        split_ifs
        · rfl
        · exact ih
      · have hus : u ≤ s := hut.trans (le_of_not_ge hst)
        simp [hybridTrajFrom_nil, hybridTrajFrom_cons, hus]

private lemma ae_splice_eqOn_Icc {A : Type*} (α₁ α₂ : ℝ → A) {a b t : ℝ} (hbt : b ≤ t) :
    (fun r ↦ if r < t then α₁ r else α₂ (r - t)) =ᵐ[volume.restrict (Icc a b)] α₁ := by
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Icc]
  have hne : ∀ᵐ r : ℝ, r ≠ t := by simp [ae_iff, measure_singleton]
  filter_upwards [hne] with r hr_ne hr
  have hrlt : r < t := lt_of_le_of_ne (hr.2.trans hbt) hr_ne
  simp [hrlt]

private lemma ae_splice_shift_eqOn_Icc {A : Type*} (α₁ α₂ : ℝ → A) {a b t : ℝ} (ha : 0 ≤ a) :
    (fun r ↦ (fun s ↦ if s < t then α₁ s else α₂ (s - t)) (t + r)) =ᵐ[volume.restrict (Icc a b)]
      α₂ := by
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Icc]
  filter_upwards with r hr
  have hr0 : ¬ t + r < t := not_lt.mpr (le_add_of_nonneg_right (ha.trans hr.1))
  simp [hr0]

section FlowProps

variable {f : E → A → Q → E} {M_f L_f : ℝ} (hL₀ : 0 ≤ L_f)
  (hf_cont : ∀ q, Continuous (fun p : E × A ↦ f p.1 p.2 q))
  (hf_bound : ∀ x a q, ‖f x a q‖ ≤ M_f)
  (hf_lip : ∀ x y a q, ‖f x a q - f y a q‖ ≤ L_f * ‖x - y‖)

include hL₀ hf_cont hf_bound hf_lip

/-- **Continuity of hybrid trajectories** on `[t₀, ∞)` for any permitted switching schedule. -/
theorem continuousOn_hybridTrajFrom {P : Q → Set Q} {α : ℝ → A} (hα : Measurable α)
    {q₀ : Q} {t₀ : ℝ} {σ : List (ℝ × Q)} (hσ : IsPermittedSchedule P t₀ q₀ σ) (x₀ : E) :
    ContinuousOn (hybridTrajFrom f α q₀ x₀ t₀ σ) (Ici t₀) := by
  induction σ generalizing q₀ x₀ t₀ with
  | nil =>
      intro u hu
      refine ((continuousOn_flowSegment hL₀ hf_cont hf_bound hf_lip hα q₀ x₀ t₀) u hu).congr
        (fun s _ ↦ ?_) (by simp [hybridTrajFrom_nil])
      simp [hybridTrajFrom_nil]
  | cons p σ' ih =>
      classical
      rcases p with ⟨s, q'⟩
      rw [isPermittedSchedule_cons] at hσ
      let g₁ := flowSegment f α q₀ x₀ t₀
      let g₂ := hybridTrajFrom f α q' (g₁ s) s σ'
      have hg₁ : ContinuousOn g₁ (Icc t₀ s) :=
        (continuousOn_flowSegment hL₀ hf_cont hf_bound hf_lip hα q₀ x₀ t₀).mono
          Icc_subset_Ici_self
      have hg₂ : ContinuousOn g₂ (Ici s) := ih hσ.2.2 (g₁ s)
      have hagree : EqOn (hybridTrajFrom f α q₀ x₀ t₀ ((s, q') :: σ')) g₁ (Icc t₀ s) :=
        fun r hr ↦ by simp [g₁, hybridTrajFrom_cons, hr.2]
      have hagree₂ : EqOn (hybridTrajFrom f α q₀ x₀ t₀ ((s, q') :: σ')) g₂ (Ici s) := by
        intro r hr
        rcases eq_or_lt_of_le hr with rfl | hlt
        · simp only [hybridTrajFrom_cons, le_rfl, ↓reduceIte]
          exact (hybridTrajFrom_self hσ.2.2 (f := f) (α := α) (x₀ := g₁ s)).symm
        · simp [g₂, hybridTrajFrom_cons, not_le.mpr hlt, g₁]
      rw [← Icc_union_Ici_eq_Ici hσ.1]
      exact (hg₁.congr hagree).union_of_isClosed (hg₂.congr hagree₂) isClosed_Icc isClosed_Ici

private lemma hybridTrajFrom_map_sub {α : ℝ → A} (hα : Measurable α) {P : Q → Set Q} {q₀ : Q}
    {x₀ : E} {t₀ t u : ℝ} {σ : List (ℝ × Q)} (hσ : IsPermittedSchedule P t₀ q₀ σ)
    (h_le : t₀ ≤ t + u) :
    hybridTrajFrom f (fun r ↦ α (t + r)) q₀ x₀ (t₀ - t) (σ.map fun p ↦ (p.1 - t, p.2)) u =
      hybridTrajFrom f α q₀ x₀ t₀ σ (t + u) := by
  induction σ generalizing q₀ x₀ t₀ with
  | nil =>
      simp only [List.map_nil, hybridTrajFrom_nil]
      have hs := flowSegment_shift hL₀ hf_cont hf_bound hf_lip hα q₀ x₀ t (t₀ := t₀ - t) (t := u)
        (sub_le_iff_le_add'.mpr h_le)
      simpa [add_sub_cancel] using hs
  | cons p σ' ih =>
      classical
      rcases p with ⟨s, q'⟩
      rw [isPermittedSchedule_cons] at hσ
      simp only [List.map_cons, hybridTrajFrom_cons]
      by_cases htu : t + u ≤ s
      · have hus : u ≤ s - t := le_sub_iff_add_le'.mpr htu
        simp only [hus, htu, ↓reduceIte]
        have hs := flowSegment_shift hL₀ hf_cont hf_bound hf_lip hα q₀ x₀ t (t₀ := t₀ - t)
          (t := u) (sub_le_iff_le_add'.mpr h_le)
        simpa [add_sub_cancel] using hs
      · have hus : ¬ u ≤ s - t := fun h' ↦ htu (le_sub_iff_add_le'.mp h')
        simp only [hus, htu, ↓reduceIte]
        have h_shift : flowSegment f (fun r ↦ α (t + r)) q₀ x₀ (t₀ - t) (s - t) =
            flowSegment f α q₀ x₀ t₀ s := by
          have hs := flowSegment_shift hL₀ hf_cont hf_bound hf_lip hα q₀ x₀ t (t₀ := t₀ - t)
            (t := s - t) (sub_le_sub_right hσ.1 t)
          simpa [add_sub_cancel] using hs
        rw [h_shift]
        exact ih hσ.2.2 (lt_of_not_ge htu).le

/-- **Schedule/time splitting identity** for `hybridTrajFrom`: for `t₀ ≤ t` and `0 ≤ u`,
advancing to `t + u` equals running from `t₀` to `t` and restarting at `0` from
`(activeMode q₀ σ t, hybridTrajFrom ... t)` under `fun r ↦ α (t + r)` and `suffixSchedule t σ`. -/
theorem hybridTrajFrom_split {P : Q → Set Q} {α : ℝ → A} (hα : Measurable α) {q₀ : Q} {x₀ : E}
    {t₀ t u : ℝ} {σ : List (ℝ × Q)} (hσ : IsPermittedSchedule P t₀ q₀ σ) (ht : t₀ ≤ t)
    (hu : 0 ≤ u) :
    hybridTrajFrom f α q₀ x₀ t₀ σ (t + u) =
      hybridTrajFrom f (fun r ↦ α (t + r)) (activeMode q₀ σ t)
        (hybridTrajFrom f α q₀ x₀ t₀ σ t) 0 (suffixSchedule t σ) u := by
  induction σ generalizing q₀ x₀ t₀ with
  | nil =>
      simp only [hybridTrajFrom_nil, activeMode_nil, suffixSchedule_nil]
      rw [flowSegment_shift hL₀ hf_cont hf_bound hf_lip hα q₀ _ t hu, add_zero]
      exact flowSegment_add hL₀ hf_cont hf_bound hf_lip hα q₀ x₀ ht (le_add_of_nonneg_right hu)
  | cons p σ' ih =>
      classical
      rcases p with ⟨s, q'⟩
      rw [isPermittedSchedule_cons] at hσ
      rw [activeMode_cons, suffixSchedule_cons]
      dsimp only
      by_cases hst : s ≤ t
      · simp only [hst, ↓reduceIte]
        rcases eq_or_lt_of_le hst with rfl | hlt
        · rcases eq_or_lt_of_le hu with rfl | hu_pos
          · simp only [add_zero, hybridTrajFrom_cons, le_rfl, ↓reduceIte]
            exact (hybridTrajFrom_self hσ.2.2.suffixSchedule (f := f)
              (α := fun r ↦ α (s + r)) (x₀ := flowSegment f α q₀ x₀ t₀ s)).symm
          · have hnot : ¬ s + u ≤ s := not_le.mpr (by linarith)
            simp only [hybridTrajFrom_cons, hnot, ↓reduceIte, le_rfl]
            have hih := ih hσ.2.2 le_rfl (x₀ := flowSegment f α q₀ x₀ t₀ s)
            simpa [hybridTrajFrom_self hσ.2.2, activeMode_cons, suffixSchedule_cons] using hih
        · have hnot₁ : ¬ t ≤ s := not_le.mpr hlt
          have hnot₂ : ¬ t + u ≤ s := not_le.mpr (by linarith)
          simp only [hybridTrajFrom_cons, hnot₁, hnot₂, ↓reduceIte]
          exact ih hσ.2.2 hlt.le
      · have hts : t < s := lt_of_not_ge hst
        simp only [hst, ↓reduceIte, hybridTrajFrom_cons, hts.le]
        by_cases htu : t + u ≤ s
        · have hus : u ≤ s - t := le_sub_iff_add_le'.mpr htu
          simp only [htu, hus, ↓reduceIte,
            flowSegment_shift hL₀ hf_cont hf_bound hf_lip hα q₀ _ t hu, add_zero]
          exact flowSegment_add hL₀ hf_cont hf_bound hf_lip hα q₀ x₀ ht
            (le_add_of_nonneg_right hu)
        · have hus : ¬ u ≤ s - t := fun h' ↦ htu (le_sub_iff_add_le'.mp h')
          simp only [htu, hus, ↓reduceIte]
          have hmid : flowSegment f (fun r ↦ α (t + r)) q₀ (flowSegment f α q₀ x₀ t₀ t) 0 (s - t) =
              flowSegment f α q₀ x₀ t₀ s := by
            rw [flowSegment_shift hL₀ hf_cont hf_bound hf_lip hα q₀ _ t (sub_nonneg.mpr hts.le),
              add_zero, add_sub_cancel]
            exact (flowSegment_add hL₀ hf_cont hf_bound hf_lip hα q₀ x₀ ht hts.le).symm
          rw [hmid, suffixSchedule_eq_map_sub_of_lt hσ.2.2 hts]
          exact (hybridTrajFrom_map_sub hL₀ hf_cont hf_bound hf_lip hα hσ.2.2
            (lt_of_not_ge htu).le).symm

/-- Congruence of `hybridTrajFrom` under controls agreeing almost everywhere on `[t₀, T]`. -/
theorem hybridTrajFrom_congr_ae {P : Q → Set Q} {α₁ α₂ : ℝ → A} (hα₁ : Measurable α₁)
    (hα₂ : Measurable α₂) {q₀ : Q} {x₀ : E} {t₀ T : ℝ} {σ : List (ℝ × Q)}
    (hσ : IsPermittedSchedule P t₀ q₀ σ) (hae : α₁ =ᵐ[volume.restrict (Icc t₀ T)] α₂) :
    EqOn (hybridTrajFrom f α₁ q₀ x₀ t₀ σ) (hybridTrajFrom f α₂ q₀ x₀ t₀ σ) (Icc t₀ T) := by
  induction σ generalizing q₀ x₀ t₀ with
  | nil =>
      intro t ht
      exact flowSegment_congr_ae hL₀ hf_cont hf_bound hf_lip hα₁ hα₂ q₀ x₀
        ((ht.1.trans ht.2)) hae ht
  | cons p σ' ih =>
      classical
      rcases p with ⟨s, q'⟩
      rw [isPermittedSchedule_cons] at hσ
      intro t ht
      simp only [hybridTrajFrom_cons]
      split_ifs with hts
      · exact flowSegment_congr_ae hL₀ hf_cont hf_bound hf_lip hα₁ hα₂ q₀ x₀
          ((ht.1.trans ht.2)) hae ht
      · have hst : s < t := lt_of_not_ge hts
        have hx_s := flowSegment_congr_ae hL₀ hf_cont hf_bound hf_lip hα₁ hα₂ q₀ x₀
          (hσ.1.trans (hst.le.trans ht.2)) hae ⟨hσ.1, hst.le.trans ht.2⟩
        rw [hx_s]
        have hae_tail : α₁ =ᵐ[volume.restrict (Icc s T)] α₂ :=
          hae.filter_mono (ae_mono (volume.restrict_mono_set (Icc_subset_Icc_left hσ.1)))
        exact ih hσ.2.2 hae_tail ⟨hst.le, ht.2⟩

private lemma hybridTrajFrom_map_add_tail {P : Q → Set Q} {α₁ α₂ : ℝ → A} (hα₁ : Measurable α₁)
    (hα₂ : Measurable α₂) {q' : Q} {y₀ : E} {r t u : ℝ} {σ₂' : List (ℝ × Q)}
    (htail : IsPermittedSchedule P r q' σ₂') (hr0 : 0 ≤ r) (hru : r ≤ u) :
    let α : ℝ → A := fun s ↦ if s < t then α₁ s else α₂ (s - t)
    hybridTrajFrom f α q' y₀ (t + r) (σ₂'.map fun p ↦ (t + p.1, p.2)) (t + u) =
      hybridTrajFrom f α₂ q' y₀ r σ₂' u := by
  intro α
  have hα : Measurable α :=
    Measurable.ite measurableSet_Iio hα₁ (hα₂.comp (measurable_id.sub measurable_const))
  have hαs : Measurable (fun s ↦ α (t + s)) := hα.comp (measurable_const.add measurable_id)
  have hae_ge : ∀ {q₁ : Q} {y₁ : E} {a b : ℝ}, 0 ≤ a → a ≤ b →
      flowSegment f α q₁ y₁ (t + a) (t + b) = flowSegment f α₂ q₁ y₁ a b := by
    intro q₁ y₁ a b ha hab
    rw [← flowSegment_shift hL₀ hf_cont hf_bound hf_lip hα q₁ y₁ t hab]
    exact flowSegment_congr_ae hL₀ hf_cont hf_bound hf_lip hαs hα₂ q₁ y₁ hab
      (ae_splice_shift_eqOn_Icc α₁ α₂ ha) ⟨hab, le_rfl⟩
  induction σ₂' generalizing q' y₀ r with
  | nil =>
      simpa only [List.map_nil, hybridTrajFrom_nil] using hae_ge hr0 hru
  | cons p' σ'' ih =>
      classical
      rcases p' with ⟨r', q''⟩
      rw [isPermittedSchedule_cons] at htail
      simp only [List.map_cons, hybridTrajFrom_cons]
      by_cases hur' : u ≤ r'
      · have htur : t + u ≤ t + r' := add_le_add_right hur' t
        simp only [htur, hur', ↓reduceIte]
        exact hae_ge hr0 hru
      · have htur : ¬ t + u ≤ t + r' := fun h' ↦ hur' (le_of_add_le_add_left h')
        simp only [htur, hur', ↓reduceIte]
        have hr'0 : 0 ≤ r' := hr0.trans htail.1
        rw [hae_ge hr0 htail.1]
        exact ih htail.2.2 hr'0 (lt_of_not_ge hur').le

private lemma hybridTrajFrom_map_add {P : Q → Set Q} {α₁ α₂ : ℝ → A} (hα₁ : Measurable α₁)
    (hα₂ : Measurable α₂) {q₀ : Q} {x₀ : E} {t₀ t u : ℝ} {σ₂ : List (ℝ × Q)}
    (hσ₂ : IsPermittedSchedule P 0 q₀ σ₂) (ht₀ : t₀ ≤ t) (hu : 0 ≤ u) :
    let α : ℝ → A := fun s ↦ if s < t then α₁ s else α₂ (s - t)
    hybridTrajFrom f α q₀ x₀ t₀ (σ₂.map fun p ↦ (t + p.1, p.2)) (t + u) =
      hybridTrajFrom f α₂ q₀ (flowSegment f α₁ q₀ x₀ t₀ t) 0 σ₂ u := by
  intro α
  have hα : Measurable α :=
    Measurable.ite measurableSet_Iio hα₁ (hα₂.comp (measurable_id.sub measurable_const))
  have hαs : Measurable (fun s ↦ α (t + s)) := hα.comp (measurable_const.add measurable_id)
  have hshift_seg : ∀ {r : ℝ}, 0 ≤ r →
      flowSegment f α q₀ x₀ t₀ (t + r) =
        flowSegment f α₂ q₀ (flowSegment f α₁ q₀ x₀ t₀ t) 0 r := fun {r} hr ↦ by
    have h1 := flowSegment_add hL₀ hf_cont hf_bound hf_lip hα q₀ x₀ ht₀
      (le_add_of_nonneg_right hr)
    have h2 := flowSegment_congr_ae hL₀ hf_cont hf_bound hf_lip hα hα₁ q₀ x₀ ht₀
      (ae_splice_eqOn_Icc α₁ α₂ le_rfl) ⟨ht₀, le_rfl⟩
    have h3 := flowSegment_shift hL₀ hf_cont hf_bound hf_lip hα q₀ (flowSegment f α₁ q₀ x₀ t₀ t)
      t (t₀ := 0) (t := r) hr
    rw [add_zero] at h3
    have h4 := flowSegment_congr_ae hL₀ hf_cont hf_bound hf_lip hαs hα₂ q₀
      (flowSegment f α₁ q₀ x₀ t₀ t) hr (ae_splice_shift_eqOn_Icc α₁ α₂ le_rfl) ⟨hr, le_rfl⟩
    rw [h1, h2, ← h3, h4]
  cases σ₂ with
  | nil => simpa only [List.map_nil, hybridTrajFrom_nil] using hshift_seg hu
  | cons p σ₂' =>
      classical
      rcases p with ⟨r, q'⟩
      rw [isPermittedSchedule_cons] at hσ₂
      simp only [List.map_cons, hybridTrajFrom_cons]
      by_cases hur : u ≤ r
      · have htur : t + u ≤ t + r := add_le_add_right hur t
        simp only [htur, hur, ↓reduceIte]
        exact hshift_seg hu
      · have htur : ¬ t + u ≤ t + r := fun h' ↦ hur (le_of_add_le_add_left h')
        simp only [htur, hur, ↓reduceIte, hshift_seg hσ₂.1]
        exact hybridTrajFrom_map_add_tail hL₀ hf_cont hf_bound hf_lip hα₁ hα₂ hσ₂.2.2 hσ₂.1
          (lt_of_not_ge hur).le

/-- **Splicing identity on `[0, t]`**: the spliced trajectory agrees with `(α₁, σ₁)` on `[0, t]`.
-/
theorem hybridTrajFrom_splice_le {P : Q → Set Q} {α₁ α₂ : ℝ → A} (hα₁ : Measurable α₁)
    (hα₂ : Measurable α₂) {q₀ : Q} {x₀ : E} {t s : ℝ} {σ₁ σ₂ : List (ℝ × Q)}
    (hσ₁ : IsPermittedSchedule P 0 q₀ σ₁) (hσ₂ : IsPermittedSchedule P 0 (finalMode q₀ σ₁) σ₂)
    (h₁_le : ∀ p ∈ σ₁, p.1 ≤ t) (hs : s ∈ Icc 0 t) :
    let α : ℝ → A := fun r ↦ if r < t then α₁ r else α₂ (r - t)
    hybridTrajFrom f α q₀ x₀ 0 (σ₁ ++ σ₂.map fun p ↦ (t + p.1, p.2)) s =
      hybridTrajFrom f α₁ q₀ x₀ 0 σ₁ s := by
  intro α
  have hα : Measurable α :=
    Measurable.ite measurableSet_Iio hα₁ (hα₂.comp (measurable_id.sub measurable_const))
  have h_le : ∀ {t₀ : ℝ} {q : Q} {y : E}, t₀ ≤ s →
      hybridTrajFrom f α q y t₀ (σ₂.map fun p ↦ (t + p.1, p.2)) s =
        flowSegment f α q y t₀ s := fun _ ↦ by
    cases σ₂ with
    | nil => simp [hybridTrajFrom_nil]
    | cons p _ =>
        classical
        rcases p with ⟨r, q'⟩
        rw [isPermittedSchedule_cons] at hσ₂
        have hsr : s ≤ t + r := hs.2.trans (le_add_of_nonneg_right hσ₂.1)
        simp [hybridTrajFrom_cons, hsr]
  have hs_le : ∀ (q : Q) (y : E) (t₀ : ℝ) (σ : List (ℝ × Q)),
      IsPermittedSchedule P t₀ q σ → t₀ ≤ s → (∀ p ∈ σ, p.1 ≤ t) →
      hybridTrajFrom f α q y t₀ (σ ++ σ₂.map fun p ↦ (t + p.1, p.2)) s =
        hybridTrajFrom f α₁ q y t₀ σ s := by
    intro q y t₀ σ hσ ht₀s hσ_le
    induction σ generalizing q y t₀ with
    | nil =>
        rw [List.nil_append, hybridTrajFrom_nil, h_le ht₀s]
        exact flowSegment_congr_ae hL₀ hf_cont hf_bound hf_lip hα hα₁ q y ht₀s
          (ae_splice_eqOn_Icc α₁ α₂ hs.2) ⟨ht₀s, le_rfl⟩
    | cons p σ' ih =>
        classical
        rcases p with ⟨u, q'⟩
        rw [isPermittedSchedule_cons] at hσ
        simp only [List.cons_append, hybridTrajFrom_cons]
        split_ifs with hsu
        · exact flowSegment_congr_ae hL₀ hf_cont hf_bound hf_lip hα hα₁ q y ht₀s
            (ae_splice_eqOn_Icc α₁ α₂ hs.2) ⟨ht₀s, le_rfl⟩
        · have hseg := flowSegment_congr_ae hL₀ hf_cont hf_bound hf_lip hα hα₁ q y hσ.1
            (ae_splice_eqOn_Icc α₁ α₂ (hσ_le (u, q') List.mem_cons_self)) ⟨hσ.1, le_rfl⟩
          rw [hseg]
          exact ih q' (flowSegment f α₁ q y t₀ u) u hσ.2.2 (lt_of_not_ge hsu).le
            (fun r hr ↦ hσ_le r (List.mem_cons_of_mem _ hr))
  exact hs_le q₀ x₀ 0 σ₁ hσ₁ hs.1 h₁_le

/-- **Splicing identity on `[t, ∞)`**: for `0 ≤ t` and `0 ≤ u`, the spliced trajectory at `t + u`
agrees with `(α₂, σ₂)` started from `(finalMode q₀ σ₁, hybridTrajFrom ... σ₁ t)`. -/
theorem hybridTrajFrom_splice_ge {P : Q → Set Q} {α₁ α₂ : ℝ → A} (hα₁ : Measurable α₁)
    (hα₂ : Measurable α₂) {q₀ : Q} {x₀ : E} {t u : ℝ} {σ₁ σ₂ : List (ℝ × Q)}
    (hσ₁ : IsPermittedSchedule P 0 q₀ σ₁) (hσ₂ : IsPermittedSchedule P 0 (finalMode q₀ σ₁) σ₂)
    (h₁_le : ∀ p ∈ σ₁, p.1 ≤ t) (ht : 0 ≤ t) (hu : 0 ≤ u) :
    let α : ℝ → A := fun r ↦ if r < t then α₁ r else α₂ (r - t)
    hybridTrajFrom f α q₀ x₀ 0 (σ₁ ++ σ₂.map fun p ↦ (t + p.1, p.2)) (t + u) =
      hybridTrajFrom f α₂ (finalMode q₀ σ₁) (hybridTrajFrom f α₁ q₀ x₀ 0 σ₁ t) 0 σ₂ u := by
  intro α
  have hα : Measurable α :=
    Measurable.ite measurableSet_Iio hα₁ (hα₂.comp (measurable_id.sub measurable_const))
  have hgo : ∀ (q : Q) (y : E) (t₀ : ℝ) (σ : List (ℝ × Q)),
      IsPermittedSchedule P t₀ q σ → t₀ ≤ t → (∀ p ∈ σ, p.1 ≤ t) →
      IsPermittedSchedule P 0 (finalMode q σ) σ₂ →
      hybridTrajFrom f α q y t₀ (σ ++ σ₂.map fun p ↦ (t + p.1, p.2)) (t + u) =
        hybridTrajFrom f α₂ (finalMode q σ) (hybridTrajFrom f α₁ q y t₀ σ t) 0 σ₂ u := by
    intro q y t₀ σ hσ ht₀t hσ_le hσ₂'
    induction σ generalizing q y t₀ with
    | nil =>
        simp only [List.nil_append, finalMode_nil, hybridTrajFrom_nil]
        exact hybridTrajFrom_map_add hL₀ hf_cont hf_bound hf_lip hα₁ hα₂ hσ₂' ht₀t hu
    | cons p σ' ih =>
        classical
        rcases p with ⟨s, q'⟩
        rw [isPermittedSchedule_cons] at hσ
        have hst : s ≤ t := hσ_le (s, q') List.mem_cons_self
        have hseg : flowSegment f α q y t₀ s = flowSegment f α₁ q y t₀ s :=
          flowSegment_congr_ae hL₀ hf_cont hf_bound hf_lip hα hα₁ q y hσ.1
            (ae_splice_eqOn_Icc α₁ α₂ hst) ⟨hσ.1, le_rfl⟩
        rcases eq_or_lt_of_le hst with rfl | hlt
        · simp only [List.cons_append, hybridTrajFrom_cons, le_rfl, ↓reduceIte, finalMode_cons]
          rcases eq_or_lt_of_le hu with rfl | hu_pos
          · simp only [add_zero]
            have h0 : hybridTrajFrom f α₂ (finalMode q' σ') (flowSegment f α₁ q y t₀ s) 0 σ₂ 0 =
                flowSegment f α₁ q y t₀ s := by
              simpa [finalMode_cons] using hybridTrajFrom_self (f := f) (α := α₂)
                (x₀ := flowSegment f α₁ q y t₀ s) hσ₂'
            rw [h0]
            split_ifs
            exact hseg
          · have hnot : ¬ s + u ≤ s := not_le.mpr (by linarith)
            simp only [hnot, ↓reduceIte, hseg]
            have hih := ih q' (flowSegment f α₁ q y t₀ s) s hσ.2.2 le_rfl
              (fun r hr ↦ hσ_le r (List.mem_cons_of_mem _ hr)) hσ₂'
            rw [hybridTrajFrom_self hσ.2.2] at hih
            exact hih
        · have hnot₁ : ¬ t ≤ s := not_le.mpr hlt
          have hnot₂ : ¬ t + u ≤ s := not_le.mpr (by linarith)
          simp only [List.cons_append, hybridTrajFrom_cons, hnot₁, hnot₂, ↓reduceIte,
            finalMode_cons, hseg]
          exact ih q' (flowSegment f α₁ q y t₀ s) s hσ.2.2 hlt.le
            (fun r hr ↦ hσ_le r (List.mem_cons_of_mem _ hr)) hσ₂'
  exact hgo q₀ x₀ 0 σ₁ hσ₁ ht h₁_le hσ₂

/-- **Speed / displacement bound** on `hybridTrajFrom`:
`dist (hybridTrajFrom f α q₀ x₀ t₀ σ t) x₀ ≤ M_f * (t - t₀)` for `t₀ ≤ t`. -/
theorem dist_hybridTrajFrom_le {P : Q → Set Q} {α : ℝ → A} (hα : Measurable α)
    {q₀ : Q} {x₀ : E} {t₀ t : ℝ} {σ : List (ℝ × Q)}
    (hσ : IsPermittedSchedule P t₀ q₀ σ) (ht : t₀ ≤ t) :
    dist (hybridTrajFrom f α q₀ x₀ t₀ σ t) x₀ ≤ M_f * (t - t₀) := by
  induction σ generalizing q₀ x₀ t₀ with
  | nil => exact dist_flowSegment_le hL₀ hf_cont hf_bound hf_lip hα q₀ x₀ ht
  | cons p σ' ih =>
      classical
      rcases p with ⟨s, q'⟩
      rw [isPermittedSchedule_cons] at hσ
      rw [hybridTrajFrom_cons]
      split_ifs with hts
      · exact dist_flowSegment_le hL₀ hf_cont hf_bound hf_lip hα q₀ x₀ ht
      · have hst : s < t := lt_of_not_ge hts
        have d1 := dist_flowSegment_le hL₀ hf_cont hf_bound hf_lip hα q₀ x₀ hσ.1
        have d2 := ih hσ.2.2 hst.le (x₀ := flowSegment f α q₀ x₀ t₀ s)
        calc dist (hybridTrajFrom f α q' (flowSegment f α q₀ x₀ t₀ s) s σ' t) x₀
            ≤ dist (hybridTrajFrom f α q' (flowSegment f α q₀ x₀ t₀ s) s σ' t)
                (flowSegment f α q₀ x₀ t₀ s) +
              dist (flowSegment f α q₀ x₀ t₀ s) x₀ := dist_triangle _ _ _
          _ ≤ M_f * (t - s) + M_f * (s - t₀) := add_le_add d2 d1
          _ = M_f * (t - t₀) := by ring

/-- **Grönwall state comparison** on `hybridTrajFrom` across shared `(α, σ)` from two initial
states `x₀, y₀`:
`‖hybridTrajFrom ... x₀ t₀ σ t - hybridTrajFrom ... y₀ t₀ σ t‖ ≤ ‖x₀ - y₀‖ * exp (L_f * (t - t₀))`.
-/
theorem norm_hybridTrajFrom_sub_le {P : Q → Set Q} {α : ℝ → A} (hα : Measurable α)
    {q₀ : Q} {t₀ t : ℝ} {σ : List (ℝ × Q)}
    (hσ : IsPermittedSchedule P t₀ q₀ σ) (x₀ y₀ : E) (ht : t₀ ≤ t) :
    ‖hybridTrajFrom f α q₀ x₀ t₀ σ t - hybridTrajFrom f α q₀ y₀ t₀ σ t‖ ≤
      ‖x₀ - y₀‖ * Real.exp (L_f * (t - t₀)) := by
  induction σ generalizing q₀ x₀ y₀ t₀ with
  | nil => exact norm_flowSegment_sub_le hL₀ hf_cont hf_bound hf_lip hα q₀ x₀ y₀ ht
  | cons p σ' ih =>
      classical
      rcases p with ⟨s, q'⟩
      rw [isPermittedSchedule_cons] at hσ
      simp only [hybridTrajFrom_cons]
      split_ifs with hts
      · exact norm_flowSegment_sub_le hL₀ hf_cont hf_bound hf_lip hα q₀ x₀ y₀ ht
      · have hst : s < t := lt_of_not_ge hts
        have h1 := norm_flowSegment_sub_le hL₀ hf_cont hf_bound hf_lip hα q₀ x₀ y₀ hσ.1
        have h2 := ih hσ.2.2 (flowSegment f α q₀ x₀ t₀ s) (flowSegment f α q₀ y₀ t₀ s) hst.le
        calc ‖hybridTrajFrom f α q' (flowSegment f α q₀ x₀ t₀ s) s σ' t -
                hybridTrajFrom f α q' (flowSegment f α q₀ y₀ t₀ s) s σ' t‖
            ≤ ‖flowSegment f α q₀ x₀ t₀ s - flowSegment f α q₀ y₀ t₀ s‖ *
                Real.exp (L_f * (t - s)) := h2
          _ ≤ (‖x₀ - y₀‖ * Real.exp (L_f * (s - t₀))) * Real.exp (L_f * (t - s)) :=
              mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
          _ = ‖x₀ - y₀‖ * Real.exp (L_f * (t - t₀)) := by
              rw [mul_assoc, ← Real.exp_add]; congr 2; ring

end FlowProps
end HybridTrajectory
end PaperLib.Dynamics
