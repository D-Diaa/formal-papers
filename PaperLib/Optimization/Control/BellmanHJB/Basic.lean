/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.Caratheodory
public import PaperLib.Analysis.Viscosity.HamiltonJacobi

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Controlled Carathéodory Flows, Bolza Value Function, and Dynamic Programming

Foundational theory of continuous-time deterministic optimal control on a finite horizon in Banach
spaces:

1. Admissible measurable controls on `[0, ∞)` (`Dynamics.admissibleControls`) and causal control
   switching (`Dynamics.switchControl`) with `_def`, `@[simp, grind =]` membership/branch APIs,
   and closure under switching.
2. Global controlled Carathéodory flows on `[t₀, ∞)` (`Dynamics.controlledSol`) built on
   `ODE.IsCaratheodoryLipschitzOn`, proving global continuity, Bochner integral and a.e. derivative
   characterizations, uniqueness, almost-everywhere control congruence, semigroup cocycle flow, and
   $L^1$-Grönwall state-Lipschitz, radius, and uniform increment bounds.
3. Finite-horizon Bolza cost (`Dynamics.bolzaObjective`) and value function
   (`Dynamics.valueFunction`), running-cost integrability, boundedness, terminal value identity,
   concatenation identity, Bellman's Dynamic Programming Principle (`Dynamics.valueFunction_dpp`),
   space-time continuity under uniform continuity, and explicit spatial and temporal Lipschitz
   estimates.

## Main declarations

* `Dynamics.admissibleControls`, `Dynamics.mem_admissibleControls_iff`,
  `Dynamics.const_mem_admissibleControls`, `Dynamics.nonempty_admissibleControls`,
  `Dynamics.switchControl`, `Dynamics.switchControl_mem_admissibleControls`.
* `Dynamics.isCaratheodoryLipschitzOn_controlled`, `Dynamics.controlledSol`,
  `Dynamics.controlledSol_initial`, `Dynamics.continuousOn_controlledSol_Icc`,
  `Dynamics.continuousOn_controlledSol_Ici`, `Dynamics.controlledSol_eq_add_intervalIntegral`,
  `Dynamics.absolutelyContinuousOnInterval_controlledSol`, `Dynamics.ae_hasDerivAt_controlledSol`,
  `Dynamics.ae_hasDerivAt_controlledSol_Ici`,
  `Dynamics.eqOn_controlledSol_of_eq_add_intervalIntegral_Icc`,
  `Dynamics.eqOn_controlledSol_of_eq_add_intervalIntegral`,
  `Dynamics.eqOn_controlledSol_of_ae_hasDerivAt`, `Dynamics.controlledSol_congr_control`,
  `Dynamics.controlledSol_flow`, `Dynamics.norm_controlledSol_sub_le`,
  `Dynamics.norm_controlledSol_le`, `Dynamics.norm_controlledSol_sub_initial_le`.
* `Dynamics.bolzaObjective`, `Dynamics.valueFunction`, `Dynamics.integrableOn_runningCost`,
  `Dynamics.bddBelow_bolzaObjective_image`, `Dynamics.valueFunction_le_bolzaObjective`,
  `Dynamics.le_valueFunction_iff`, `Dynamics.valueFunction_terminal`,
  `Dynamics.abs_valueFunction_le`, `Dynamics.bolzaObjective_switchControl`,
  `Dynamics.valueFunction_dpp`, `Dynamics.continuousOn_valueFunction`,
  `Dynamics.abs_valueFunction_sub_space_le`, `Dynamics.abs_valueFunction_sub_time_le`.
-/

public section

open Filter Function MeasureTheory Metric Set
open scoped NNReal Topology Uniformity

namespace Dynamics

/-! ### Section 1: Admissible Measurable Controls on `[0, ∞)` -/

section SwitchControl

variable {U : Type*}

/-- Causal switching (concatenation) of two control signals `α` and `β` at time `τ`:
follows `α` strictly before `τ` and `β` from `τ` onward. -/
@[expose]
noncomputable def switchControl (α β : ℝ → U) (τ : ℝ) (s : ℝ) : U :=
  if s < τ then α s else β s

/-- Definitional unfolding of `Dynamics.switchControl`. -/
theorem switchControl_def (α β : ℝ → U) (τ s : ℝ) :
    switchControl α β τ s = if s < τ then α s else β s := rfl

@[simp, grind =]
theorem switchControl_of_lt (α β : ℝ → U) {τ s : ℝ} (h : s < τ) :
    switchControl α β τ s = α s := by
  dsimp only [switchControl]; split_ifs; rfl

@[simp, grind =]
theorem switchControl_of_ge (α β : ℝ → U) {τ s : ℝ} (h : τ ≤ s) :
    switchControl α β τ s = β s := by
  dsimp only [switchControl]; split_ifs with hlt
  · exact absurd hlt (not_lt.mpr h)
  · rfl

private lemma switchControl_self (α : ℝ → U) (τ : ℝ) : switchControl α α τ = α := by
  ext s; by_cases h : s < τ
  · exact switchControl_of_lt α α h
  · exact switchControl_of_ge α α (not_lt.mp h)

private lemma switchControl_ae_eq_left (α β : ℝ → U) {t τ : ℝ} :
    switchControl α β τ =ᵐ[volume.restrict (Icc t τ)] α := by
  have hne : ∀ᵐ s ∂volume.restrict (Icc t τ), s ≠ τ :=
    ae_restrict_of_ae (by simp [ae_iff, measure_singleton])
  filter_upwards [ae_restrict_mem measurableSet_Icc, hne] with s hs hsne
  exact switchControl_of_lt α β (lt_of_le_of_ne hs.2 hsne)

end SwitchControl

section AdmissibleControls

variable {U : Type*} [MeasurableSpace U] {A : Set U}

/-- The set of Borel-measurable control signals `α : ℝ → U` taking values in `A` on `[0, ∞)`. -/
@[expose]
def admissibleControls (A : Set U) : Set (ℝ → U) :=
  {α | Measurable α ∧ ∀ t ≥ 0, α t ∈ A}

/-- Definitional unfolding of `Dynamics.admissibleControls`. -/
theorem admissibleControls_def (A : Set U) :
    admissibleControls A = {α | Measurable α ∧ ∀ t ≥ 0, α t ∈ A} := rfl

@[simp, grind =]
theorem mem_admissibleControls_iff {α : ℝ → U} :
    α ∈ admissibleControls A ↔ Measurable α ∧ ∀ t ≥ 0, α t ∈ A := Iff.rfl

/-- Constant control signals taking a value in `A` belong to `admissibleControls A`. -/
theorem const_mem_admissibleControls {a : U} (ha : a ∈ A) : (fun _ ↦ a) ∈ admissibleControls A :=
  ⟨measurable_const, fun _ _ ↦ ha⟩

/-- Whenever `A` is nonempty, `admissibleControls A` is nonempty. -/
theorem nonempty_admissibleControls (hA : A.Nonempty) : (admissibleControls A).Nonempty :=
  let ⟨a, ha⟩ := hA; ⟨fun _ ↦ a, const_mem_admissibleControls ha⟩

/-- `admissibleControls A` is closed under causal switching at any time `τ : ℝ`. -/
theorem switchControl_mem_admissibleControls {α β : ℝ → U}
    (hα : α ∈ admissibleControls A) (hβ : β ∈ admissibleControls A) (τ : ℝ) :
    switchControl α β τ ∈ admissibleControls A := by
  refine ⟨Measurable.ite measurableSet_Iio hα.1 hβ.1, fun t ht ↦ ?_⟩
  by_cases hlt : t < τ
  · rw [switchControl_of_lt α β hlt]; exact hα.2 t ht
  · rw [switchControl_of_ge α β (not_lt.mp hlt)]; exact hβ.2 t ht

end AdmissibleControls

/-! ### Section 2: Global Controlled Carathéodory Flow on `[t₀, ∞)` -/

section ControlledCaratheodory

section CompactZeroBound

variable {E : Type*} [NormedAddCommGroup E] {U : Type*} [TopologicalSpace U]

/-- Uniform bound on `‖F 0 a‖` over a compact control set `A`. -/
theorem exists_norm_zero_le_of_isCompact {F : E → U → E} {A : Set U}
    (hA : IsCompact A) (hF_cont : ContinuousOn (Function.uncurry F) (univ ×ˢ A)) :
    ∃ C₀ ≥ 0, ∀ a ∈ A, ‖F 0 a‖ ≤ C₀ := by
  obtain ⟨M, hM⟩ := hA.exists_bound_of_continuousOn
    (hF_cont.comp (continuousOn_const.prodMk continuousOn_id) fun a ha ↦ ⟨mem_univ 0, ha⟩)
  exact ⟨max M 0, le_max_right M 0, fun a ha ↦ (hM a ha).trans (le_max_left M 0)⟩

end CompactZeroBound

section CaratheodoryRegularity

variable {E : Type*} [NormedAddCommGroup E]
  {U : Type*} [TopologicalSpace U] [MeasurableSpace U] [OpensMeasurableSpace U]
  {F : E → U → E} {A : Set U} {K : ℝ≥0}

private lemma aestronglyMeasurable_controlled_slice {α : ℝ → U} {t₀ T : ℝ} (hA : IsCompact A)
    (hF_cont : ContinuousOn (Function.uncurry F) (univ ×ˢ A))
    (hα : α ∈ admissibleControls A) (ht₀ : 0 ≤ t₀) (x : E) :
    AEStronglyMeasurable (fun s ↦ F x (α s)) (volume.restrict (Icc t₀ T)) := by
  borelize E
  have hβ_meas : Measurable (fun s : ℝ ↦ (⟨α (max 0 s), hα.2 _ (le_max_left 0 s)⟩ : A)) :=
    (hα.1.comp (measurable_const.max measurable_id)).subtype_mk
  have hg_cont : Continuous (fun a : A ↦ F x a.1) :=
    hF_cont.comp_continuous (continuous_const.prodMk continuous_subtype_val)
      fun a ↦ ⟨mem_univ x, a.2⟩
  have h_img_compact : IsCompact ((fun a ↦ F x a) '' A) := hA.image_of_continuousOn
    (hF_cont.comp (continuousOn_const.prodMk continuousOn_id) fun a ha ↦ ⟨mem_univ x, ha⟩)
  have hsm : StronglyMeasurable (fun s : ℝ ↦ F x (α (max 0 s))) := by
    rw [stronglyMeasurable_iff_measurable_separable]
    refine ⟨hg_cont.measurable.comp hβ_meas, h_img_compact.isSeparable.mono ?_⟩
    rintro _ ⟨s, rfl⟩; exact ⟨α (max 0 s), hα.2 _ (le_max_left 0 s), rfl⟩
  refine hsm.aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [max_eq_right (ht₀.trans hs.1)]

/-- **Controlled Carathéodory-Lipschitz regularity.** If `A` is compact, `F` is continuous on
`univ ×ˢ A` and uniformly `K`-Lipschitz in the state over `a ∈ A`, and `α ∈ admissibleControls A`,
then `(s, x) ↦ F x (α s)` satisfies `ODE.IsCaratheodoryLipschitzOn` on `[t₀, T]` for every
`0 ≤ t₀ ≤ T` with constant Lipschitz weight `K`. -/
theorem isCaratheodoryLipschitzOn_controlled {α : ℝ → U} {t₀ T : ℝ} (hA : IsCompact A)
    (hF_cont : ContinuousOn (Function.uncurry F) (univ ×ˢ A))
    (hF_lip : ∀ a ∈ A, LipschitzWith K (fun x ↦ F x a))
    (hα : α ∈ admissibleControls A) (ht₀ : 0 ≤ t₀) (htT : t₀ ≤ T) :
    ODE.IsCaratheodoryLipschitzOn (fun s x ↦ F x (α s)) t₀ T (fun _ ↦ (K : ℝ)) := by
  rw [ODE.isCaratheodoryLipschitzOn_iff]
  obtain ⟨C₀, _, hC₀⟩ := exists_norm_zero_le_of_isCompact hA hF_cont
  have h0_int : IntegrableOn (fun s ↦ F 0 (α s)) (Icc t₀ T) := by
    refine (integrableOn_const (C := C₀) (hs := measure_Icc_lt_top.ne)).mono'
      (aestronglyMeasurable_controlled_slice hA hF_cont hα ht₀ 0) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact hC₀ (α s) (hα.2 s (ht₀.trans hs.1))
  refine ⟨htT, integrableOn_const (hs := measure_Icc_lt_top.ne),
    Eventually.of_forall fun _ ↦ K.coe_nonneg,
    aestronglyMeasurable_controlled_slice hA hF_cont hα ht₀, h0_int, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs x y
  simpa only [dist_eq_norm] using (hF_lip (α s) (hα.2 s (ht₀.trans hs.1))).dist_le_mul x y

end CaratheodoryRegularity

section GlobalFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Global controlled Carathéodory trajectory starting from `x₀` at initial time `t₀` under
control signal `α : ℝ → U`. When `0 ≤ t₀` and `(s, x) ↦ F x (α s)` is Carathéodory-Lipschitz on
`[t₀, max t (t₀ + 1)]` with some constant Lipschitz weight, evaluates the unique forward
Carathéodory solution at `t`; otherwise returns `x₀`. -/
noncomputable def controlledSol {U : Type*} (F : E → U → E) (α : ℝ → U)
    (t₀ : ℝ) (x₀ : E) (t : ℝ) : E := by
  classical
  exact if h : 0 ≤ t₀ ∧ ∃ K : ℝ≥0,
      ODE.IsCaratheodoryLipschitzOn (fun s x ↦ F x (α s)) t₀ (max t (t₀ + 1)) (fun _ ↦ (K : ℝ))
    then (Classical.choose_spec h.2).forwardSol x₀ t
    else x₀

@[simp, grind =]
theorem controlledSol_initial {U : Type*} (F : E → U → E) (α : ℝ → U) (t₀ : ℝ) (x₀ : E) :
    controlledSol F α t₀ x₀ t₀ = x₀ := by
  classical
  dsimp only [controlledSol]
  split_ifs with h
  · exact (Classical.choose_spec h.2).forwardSol_initial x₀
  · rfl

variable {U : Type*} [TopologicalSpace U] [MeasurableSpace U] [OpensMeasurableSpace U]
  {F : E → U → E} {A : Set U} {K : ℝ≥0}

/-- Compatibility between the global `controlledSol` and any compact-horizon `forwardSol` on
`[t₀, T]`. -/
theorem controlledSol_eq_forwardSol {α : ℝ → U} {t₀ T : ℝ} (hA : IsCompact A)
    (hF_cont : ContinuousOn (Function.uncurry F) (univ ×ˢ A))
    (hF_lip : ∀ a ∈ A, LipschitzWith K (fun x ↦ F x a))
    (hα : α ∈ admissibleControls A) (ht₀ : 0 ≤ t₀)
    {k : ℝ → ℝ} (hfT : ODE.IsCaratheodoryLipschitzOn (fun s x ↦ F x (α s)) t₀ T k)
    (x₀ : E) {t : ℝ} (ht : t ∈ Icc t₀ T) :
    controlledSol F α t₀ x₀ t = hfT.forwardSol x₀ t := by
  classical
  have hfT₁ := isCaratheodoryLipschitzOn_controlled hA hF_cont hF_lip hα ht₀
    (ht.1.trans (le_max_left t (t₀ + 1)))
  have hex : 0 ≤ t₀ ∧ ∃ K' : ℝ≥0,
      ODE.IsCaratheodoryLipschitzOn (fun s x ↦ F x (α s)) t₀ (max t (t₀ + 1)) (fun _ ↦ (K' : ℝ)) :=
    ⟨ht₀, K, hfT₁⟩
  have hval : controlledSol F α t₀ x₀ t = (Classical.choose_spec hex.2).forwardSol x₀ t := by
    dsimp only [controlledSol]; split_ifs; rfl
  rw [hval]
  set hf_c := Classical.choose_spec hex.2; set S : ℝ := min T (max t (t₀ + 1))
  have htS : t ∈ Icc t₀ S := ⟨ht.1, le_min ht.2 (le_max_left t (t₀ + 1))⟩
  have hfS := isCaratheodoryLipschitzOn_controlled hA hF_cont hF_lip hα ht₀ (htS.1.trans htS.2)
  have hsub₁ : Icc t₀ S ⊆ Icc t₀ (max t (t₀ + 1)) := Icc_subset_Icc_right (min_le_right _ _)
  have hsub₂ : Icc t₀ S ⊆ Icc t₀ T := Icc_subset_Icc_right (min_le_left _ _)
  have heq₁ := hfS.eqOn_forwardSol_of_eq_add_intervalIntegral
    ((hf_c.continuousOn_forwardSol x₀).mono hsub₁)
    fun r hr ↦ hf_c.forwardSol_eq_add_intervalIntegral x₀ r (hsub₁ hr)
  have heq₂ := hfS.eqOn_forwardSol_of_eq_add_intervalIntegral
    ((hfT.continuousOn_forwardSol x₀).mono hsub₂)
    fun r hr ↦ hfT.forwardSol_eq_add_intervalIntegral x₀ r (hsub₂ hr)
  exact (heq₁ htS).trans (heq₂ htS).symm

/-- Continuity of `controlledSol F α t₀ x₀` on every compact interval `[t₀, T]` (`t₀ ≤ T`). -/
theorem continuousOn_controlledSol_Icc {α : ℝ → U} {t₀ T : ℝ} (hA : IsCompact A)
    (hF_cont : ContinuousOn (Function.uncurry F) (univ ×ˢ A))
    (hF_lip : ∀ a ∈ A, LipschitzWith K (fun x ↦ F x a))
    (hα : α ∈ admissibleControls A) (ht₀ : 0 ≤ t₀) (htT : t₀ ≤ T) (x₀ : E) :
    ContinuousOn (controlledSol F α t₀ x₀) (Icc t₀ T) := by
  have hfT := isCaratheodoryLipschitzOn_controlled hA hF_cont hF_lip hα ht₀ htT
  exact (hfT.continuousOn_forwardSol x₀).congr fun t ht ↦
    controlledSol_eq_forwardSol hA hF_cont hF_lip hα ht₀ hfT x₀ ht

/-- Global continuity of `controlledSol F α t₀ x₀` on `[t₀, ∞)`. -/
theorem continuousOn_controlledSol_Ici {α : ℝ → U} {t₀ : ℝ} (hA : IsCompact A)
    (hF_cont : ContinuousOn (Function.uncurry F) (univ ×ˢ A))
    (hF_lip : ∀ a ∈ A, LipschitzWith K (fun x ↦ F x a))
    (hα : α ∈ admissibleControls A) (ht₀ : 0 ≤ t₀) (x₀ : E) :
    ContinuousOn (controlledSol F α t₀ x₀) (Ici t₀) := fun t ht ↦ by
  have hcont := continuousOn_controlledSol_Icc hA hF_cont hF_lip hα ht₀
    (show t₀ ≤ t + 1 by linarith [mem_Ici.mp ht]) x₀ t ⟨ht, by linarith⟩
  refine hcont.mono_of_mem_nhdsWithin ?_
  rw [mem_nhdsWithin]
  exact ⟨Iio (t + 1), isOpen_Iio, mem_Iio.mpr (by linarith), fun s hs ↦ ⟨hs.2, hs.1.le⟩⟩

/-- Global Bochner integral equation satisfied by `controlledSol F α t₀ x₀` for all `t ≥ t₀`. -/
theorem controlledSol_eq_add_intervalIntegral {α : ℝ → U} {t₀ t : ℝ} (hA : IsCompact A)
    (hF_cont : ContinuousOn (Function.uncurry F) (univ ×ˢ A))
    (hF_lip : ∀ a ∈ A, LipschitzWith K (fun x ↦ F x a))
    (hα : α ∈ admissibleControls A) (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ t) (x₀ : E) :
    controlledSol F α t₀ x₀ t =
      x₀ + ∫ s in t₀..t, F (controlledSol F α t₀ x₀ s) (α s) := by
  have hft := isCaratheodoryLipschitzOn_controlled hA hF_cont hF_lip hα ht₀ ht
  have heq : EqOn (controlledSol F α t₀ x₀) (hft.forwardSol x₀) (Icc t₀ t) :=
    fun s hs ↦ controlledSol_eq_forwardSol hA hF_cont hF_lip hα ht₀ hft x₀ hs
  rw [heq ⟨ht, le_rfl⟩, hft.forwardSol_eq_add_intervalIntegral x₀ t ⟨ht, le_rfl⟩]
  congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le ht] at hs; rw [heq hs]

/-- Absolute continuity of `controlledSol F α t₀ x₀` on every `[t₀, T]` (`t₀ ≤ T`). -/
theorem absolutelyContinuousOnInterval_controlledSol {α : ℝ → U} {t₀ T : ℝ} (hA : IsCompact A)
    (hF_cont : ContinuousOn (Function.uncurry F) (univ ×ˢ A))
    (hF_lip : ∀ a ∈ A, LipschitzWith K (fun x ↦ F x a))
    (hα : α ∈ admissibleControls A) (ht₀ : 0 ≤ t₀) (htT : t₀ ≤ T) (x₀ : E) :
    AbsolutelyContinuousOnInterval (controlledSol F α t₀ x₀) t₀ T := by
  have hfT := isCaratheodoryLipschitzOn_controlled hA hF_cont hF_lip hα ht₀ htT
  refine (hfT.absolutelyContinuousOnInterval_forwardSol x₀).congr fun s hs ↦ ?_
  rw [uIcc_of_le htT] at hs
  exact (controlledSol_eq_forwardSol hA hF_cont hF_lip hα ht₀ hfT x₀ hs).symm

/-- Almost-everywhere differential equation satisfied by `controlledSol F α t₀ x₀` on `[t₀, T]`. -/
theorem ae_hasDerivAt_controlledSol {α : ℝ → U} {t₀ T : ℝ} (hA : IsCompact A)
    (hF_cont : ContinuousOn (Function.uncurry F) (univ ×ˢ A))
    (hF_lip : ∀ a ∈ A, LipschitzWith K (fun x ↦ F x a))
    (hα : α ∈ admissibleControls A) (ht₀ : 0 ≤ t₀) (htT : t₀ ≤ T) (x₀ : E) :
    ∀ᵐ s ∂volume.restrict (Icc t₀ T),
      HasDerivAt (controlledSol F α t₀ x₀) (F (controlledSol F α t₀ x₀ s) (α s)) s := by
  have hfT := isCaratheodoryLipschitzOn_controlled hA hF_cont hF_lip hα ht₀ htT
  have hcomp_int := hfT.integrableOn_comp
    (continuousOn_controlledSol_Icc hA hF_cont hF_lip hα ht₀ htT x₀)
  exact ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral htT
    hcomp_int).mpr fun s hs ↦ by
      rw [controlledSol_initial]
      exact controlledSol_eq_add_intervalIntegral hA hF_cont hF_lip hα ht₀ hs.1 x₀).2

/-- Almost-everywhere differential equation satisfied by `controlledSol F α t₀ x₀` on `[t₀, ∞)`. -/
theorem ae_hasDerivAt_controlledSol_Ici {α : ℝ → U} {t₀ : ℝ} (hA : IsCompact A)
    (hF_cont : ContinuousOn (Function.uncurry F) (univ ×ˢ A))
    (hF_lip : ∀ a ∈ A, LipschitzWith K (fun x ↦ F x a))
    (hα : α ∈ admissibleControls A) (ht₀ : 0 ≤ t₀) (x₀ : E) :
    ∀ᵐ s ∂volume.restrict (Ici t₀),
      HasDerivAt (controlledSol F α t₀ x₀) (F (controlledSol F α t₀ x₀ s) (α s)) s := by
  have hcov : Ici t₀ = ⋃ n : ℕ, Icc t₀ (t₀ + (n : ℝ)) := by
    ext s; simp only [mem_Ici, mem_iUnion, mem_Icc]
    refine ⟨fun hs ↦ ?_, fun ⟨_, hs, _⟩ ↦ hs⟩
    obtain ⟨n, hn⟩ := exists_nat_ge (s - t₀); exact ⟨n, hs, by linarith⟩
  rw [hcov, ae_restrict_iUnion_iff]
  exact fun n ↦ ae_hasDerivAt_controlledSol hA hF_cont hF_lip hα ht₀
    (le_add_of_nonneg_right (Nat.cast_nonneg n)) x₀

/-- **Uniqueness of controlled Carathéodory trajectories on `[t₀, T]`.** -/
theorem eqOn_controlledSol_of_eq_add_intervalIntegral_Icc {α : ℝ → U} {y : ℝ → E} {t₀ T : ℝ}
    {x₀ : E} (hA : IsCompact A) (hF_cont : ContinuousOn (Function.uncurry F) (univ ×ˢ A))
    (hF_lip : ∀ a ∈ A, LipschitzWith K (fun x ↦ F x a))
    (hα : α ∈ admissibleControls A) (ht₀ : 0 ≤ t₀) (htT : t₀ ≤ T)
    (hy : ContinuousOn y (Icc t₀ T))
    (hsol : ∀ t ∈ Icc t₀ T, y t = x₀ + ∫ s in t₀..t, F (y s) (α s)) :
    EqOn y (controlledSol F α t₀ x₀) (Icc t₀ T) := by
  have hfT := isCaratheodoryLipschitzOn_controlled hA hF_cont hF_lip hα ht₀ htT
  have heq := hfT.eqOn_forwardSol_of_eq_add_intervalIntegral hy hsol
  exact fun t ht ↦ (heq ht).trans
    (controlledSol_eq_forwardSol hA hF_cont hF_lip hα ht₀ hfT x₀ ht).symm

/-- **Global uniqueness of controlled Carathéodory trajectories on `[t₀, ∞)`.** -/
theorem eqOn_controlledSol_of_eq_add_intervalIntegral {α : ℝ → U} {y : ℝ → E} {t₀ : ℝ} {x₀ : E}
    (hA : IsCompact A) (hF_cont : ContinuousOn (Function.uncurry F) (univ ×ˢ A))
    (hF_lip : ∀ a ∈ A, LipschitzWith K (fun x ↦ F x a))
    (hα : α ∈ admissibleControls A) (ht₀ : 0 ≤ t₀) (hy : ContinuousOn y (Ici t₀))
    (hsol : ∀ t, t₀ ≤ t → y t = x₀ + ∫ s in t₀..t, F (y s) (α s)) :
    EqOn y (controlledSol F α t₀ x₀) (Ici t₀) := fun t ht ↦
  eqOn_controlledSol_of_eq_add_intervalIntegral_Icc (T := t) hA hF_cont hF_lip hα ht₀ ht
    (hy.mono Icc_subset_Ici_self) (fun s hs ↦ hsol s hs.1) ⟨ht, le_rfl⟩

/-- **Differential uniqueness of controlled Carathéodory trajectories on `[t₀, T]`.** -/
theorem eqOn_controlledSol_of_ae_hasDerivAt {α : ℝ → U} {y : ℝ → E} {t₀ T : ℝ} {x₀ : E}
    (hA : IsCompact A) (hF_cont : ContinuousOn (Function.uncurry F) (univ ×ˢ A))
    (hF_lip : ∀ a ∈ A, LipschitzWith K (fun x ↦ F x a))
    (hα : α ∈ admissibleControls A) (ht₀ : 0 ≤ t₀) (htT : t₀ ≤ T)
    (hy_ac : AbsolutelyContinuousOnInterval y t₀ T) (hy₀ : y t₀ = x₀)
    (hy_deriv : ∀ᵐ s ∂volume.restrict (Icc t₀ T), HasDerivAt y (F (y s) (α s)) s) :
    EqOn y (controlledSol F α t₀ x₀) (Icc t₀ T) := by
  have hfT := isCaratheodoryLipschitzOn_controlled hA hF_cont hF_lip hα ht₀ htT
  have hy_cont : ContinuousOn y (Icc t₀ T) := uIcc_of_le htT ▸ hy_ac.continuousOn
  have hsol := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    htT (hfT.integrableOn_comp hy_cont)).mp ⟨hy_ac, hy_deriv⟩
  exact eqOn_controlledSol_of_eq_add_intervalIntegral_Icc hA hF_cont hF_lip hα ht₀ htT hy_cont
    fun t ht ↦ hy₀ ▸ hsol t ht

/-- **Control causality / almost-everywhere congruence.** If `α₁, α₂ ∈ admissibleControls A` agree
almost everywhere on `[t₀, T]`, then their controlled trajectories coincide everywhere on
`[t₀, T]`. -/
theorem controlledSol_congr_control {α₁ α₂ : ℝ → U} {t₀ T : ℝ} (hA : IsCompact A)
    (hF_cont : ContinuousOn (Function.uncurry F) (univ ×ˢ A))
    (hF_lip : ∀ a ∈ A, LipschitzWith K (fun x ↦ F x a))
    (hα₁ : α₁ ∈ admissibleControls A) (hα₂ : α₂ ∈ admissibleControls A)
    (ht₀ : 0 ≤ t₀) (htT : t₀ ≤ T)
    (hα_ae : α₁ =ᵐ[volume.restrict (Icc t₀ T)] α₂) (x₀ : E) :
    EqOn (controlledSol F α₁ t₀ x₀) (controlledSol F α₂ t₀ x₀) (Icc t₀ T) := by
  have hf₁ := isCaratheodoryLipschitzOn_controlled hA hF_cont hF_lip hα₁ ht₀ htT
  have hf₂ := isCaratheodoryLipschitzOn_controlled hA hF_cont hF_lip hα₂ ht₀ htT
  have hy₁ := continuousOn_controlledSol_Icc hA hF_cont hF_lip hα₁ ht₀ htT x₀
  have hy₂ := continuousOn_controlledSol_Icc hA hF_cont hF_lip hα₂ ht₀ htT x₀
  intro t ht
  have hbnd := ODE.norm_sub_le_of_eq_add_intervalIntegral
    (f₁ := fun s x ↦ F x (α₁ s)) (f₂ := fun s x ↦ F x (α₂ s))
    hf₁ hy₁ hy₂ (hf₂.integrableOn_comp hy₂)
    (fun s hs ↦ by
      rw [controlledSol_initial]
      exact controlledSol_eq_add_intervalIntegral hA hF_cont hF_lip hα₁ ht₀ hs.1 x₀)
    (fun s hs ↦ by
      rw [controlledSol_initial]
      exact controlledSol_eq_add_intervalIntegral hA hF_cont hF_lip hα₂ ht₀ hs.1 x₀)
    t ht
  have hint0 : (∫ s in t₀..t,
      ‖F (controlledSol F α₂ t₀ x₀ s) (α₁ s) - F (controlledSol F α₂ t₀ x₀ s) (α₂ s)‖) = 0 := by
    have hae : ∀ᵐ s, s ∈ uIoc t₀ t →
        ‖F (controlledSol F α₂ t₀ x₀ s) (α₁ s) - F (controlledSol F α₂ t₀ x₀ s) (α₂ s)‖ = 0 := by
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hα_ae] with s hs hmem
      rw [uIoc_of_le ht.1] at hmem; rw [hs ⟨hmem.1.le, hmem.2.trans ht.2⟩, sub_self, norm_zero]
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_zero]
  simp only [controlledSol_initial, sub_self, norm_zero, hint0, add_zero, zero_mul] at hbnd
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hbnd)

/-- **Semigroup / flow cocycle property.** For `0 ≤ t₀ ≤ τ ≤ s`, restarting `controlledSol` at `τ`
from `controlledSol F α t₀ x₀ τ` yields `controlledSol F α t₀ x₀ s`. -/
theorem controlledSol_flow {α : ℝ → U} {t₀ τ s : ℝ} (hA : IsCompact A)
    (hF_cont : ContinuousOn (Function.uncurry F) (univ ×ˢ A))
    (hF_lip : ∀ a ∈ A, LipschitzWith K (fun x ↦ F x a))
    (hα : α ∈ admissibleControls A) (ht₀ : 0 ≤ t₀) (hτ : t₀ ≤ τ) (hs : τ ≤ s) (x₀ : E) :
    controlledSol F α τ (controlledSol F α t₀ x₀ τ) s = controlledSol F α t₀ x₀ s := by
  have hfs := isCaratheodoryLipschitzOn_controlled hA hF_cont hF_lip hα ht₀ (hτ.trans hs)
  have hy_cont := continuousOn_controlledSol_Icc hA hF_cont hF_lip hα ht₀ (hτ.trans hs) x₀
  have hf_int := hfs.integrableOn_comp hy_cont
  have heq := eqOn_controlledSol_of_eq_add_intervalIntegral_Icc
    (x₀ := controlledSol F α t₀ x₀ τ) hA hF_cont hF_lip hα
    (ht₀.trans hτ) hs (hy_cont.mono (Icc_subset_Icc_left hτ)) fun r hr ↦ by
      have hi₁ : IntervalIntegrable (fun u ↦ F (controlledSol F α t₀ x₀ u) (α u)) volume t₀ τ :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hτ).mpr
          (hf_int.mono_set (Icc_subset_Icc_right hs))
      have hi₂ : IntervalIntegrable (fun u ↦ F (controlledSol F α t₀ x₀ u) (α u)) volume τ r :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
          (hf_int.mono_set (Icc_subset_Icc hτ hr.2))
      rw [controlledSol_eq_add_intervalIntegral hA hF_cont hF_lip hα ht₀ (hτ.trans hr.1) x₀,
        controlledSol_eq_add_intervalIntegral hA hF_cont hF_lip hα ht₀ hτ x₀,
        ← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂]
      abel
  exact (heq ⟨hs, le_rfl⟩).symm

/-- **Grönwall state-Lipschitz stability** of `controlledSol` with respect to initial states. -/
theorem norm_controlledSol_sub_le {α : ℝ → U} {t₀ t : ℝ} (hA : IsCompact A)
    (hF_cont : ContinuousOn (Function.uncurry F) (univ ×ˢ A))
    (hF_lip : ∀ a ∈ A, LipschitzWith K (fun x ↦ F x a))
    (hα : α ∈ admissibleControls A) (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ t) (x₁ x₂ : E) :
    ‖controlledSol F α t₀ x₁ t - controlledSol F α t₀ x₂ t‖ ≤
      Real.exp ((K : ℝ) * (t - t₀)) * ‖x₁ - x₂‖ := by
  have hft := isCaratheodoryLipschitzOn_controlled hA hF_cont hF_lip hα ht₀ ht
  have hy₁ := continuousOn_controlledSol_Icc hA hF_cont hF_lip hα ht₀ ht x₁
  have hy₂ := continuousOn_controlledSol_Icc hA hF_cont hF_lip hα ht₀ ht x₂
  have hbnd := ODE.norm_sub_le_of_eq_add_intervalIntegral
    (f₁ := fun s x ↦ F x (α s)) (f₂ := fun s x ↦ F x (α s))
    hft hy₁ hy₂ (hft.integrableOn_comp hy₂)
    (fun s hs ↦ by
      rw [controlledSol_initial]
      exact controlledSol_eq_add_intervalIntegral hA hF_cont hF_lip hα ht₀ hs.1 x₁)
    (fun s hs ↦ by
      rw [controlledSol_initial]
      exact controlledSol_eq_add_intervalIntegral hA hF_cont hF_lip hα ht₀ hs.1 x₂)
    t ⟨ht, le_rfl⟩
  simp only [controlledSol_initial, sub_self, norm_zero, intervalIntegral.integral_zero, add_zero,
    intervalIntegral.integral_const, smul_eq_mul] at hbnd
  simpa only [mul_comm] using hbnd

/-- **Uniform trajectory increment bound** on `[t₀, ∞)`: when `‖F 0 a‖ ≤ C₀` on `A`, the excursion
`‖controlledSol F α t₀ x₀ t - x₀‖` is bounded by `(t - t₀) * (K * ‖x₀‖ + C₀) * exp (K * (t - t₀))`
uniformly across all `α ∈ admissibleControls A`. -/
theorem norm_controlledSol_sub_initial_le {C₀ : ℝ} {α : ℝ → U} {t₀ t : ℝ} (hA : IsCompact A)
    (hF_cont : ContinuousOn (Function.uncurry F) (univ ×ˢ A))
    (hF_lip : ∀ a ∈ A, LipschitzWith K (fun x ↦ F x a)) (hF_zero : ∀ a ∈ A, ‖F 0 a‖ ≤ C₀)
    (hα : α ∈ admissibleControls A) (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ t) (x₀ : E) :
    ‖controlledSol F α t₀ x₀ t - x₀‖ ≤
      (t - t₀) * ((K : ℝ) * ‖x₀‖ + C₀) * Real.exp ((K : ℝ) * (t - t₀)) := by
  have hft := isCaratheodoryLipschitzOn_controlled hA hF_cont hF_lip hα ht₀ ht
  have hy := continuousOn_controlledSol_Icc hA hF_cont hF_lip hα ht₀ ht x₀
  have hbnd := ODE.norm_sub_le_of_eq_add_intervalIntegral
    (f₁ := fun s x ↦ F x (α s)) (f₂ := fun _ _ ↦ (0 : E))
    (x₁ := controlledSol F α t₀ x₀) (x₂ := fun _ ↦ x₀) hft hy continuousOn_const integrableOn_zero
    (fun s hs ↦ by
      rw [controlledSol_initial]
      exact controlledSol_eq_add_intervalIntegral hA hF_cont hF_lip hα ht₀ hs.1 x₀)
    (fun _ _ ↦ by simp) t ⟨ht, le_rfl⟩
  simp only [controlledSol_initial, sub_self, norm_zero, sub_zero, zero_add,
    intervalIntegral.integral_const, smul_eq_mul] at hbnd
  have hint_le : (∫ s in t₀..t, ‖F x₀ (α s)‖) ≤ (t - t₀) * ((K : ℝ) * ‖x₀‖ + C₀) := by
    have hFi : IntervalIntegrable (fun s ↦ ‖F x₀ (α s)‖) volume t₀ t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr
        (hft.integrableOn_comp continuousOn_const).norm
    calc (∫ s in t₀..t, ‖F x₀ (α s)‖)
      _ ≤ ∫ _ in t₀..t, ((K : ℝ) * ‖x₀‖ + C₀) := by
          refine intervalIntegral.integral_mono_on ht hFi intervalIntegrable_const fun s hs ↦ ?_
          have ha : α s ∈ A := hα.2 s (ht₀.trans hs.1)
          have hlip : ‖F x₀ (α s) - F 0 (α s)‖ ≤ (K : ℝ) * ‖x₀‖ := by
            simpa only [dist_eq_norm, sub_zero] using (hF_lip (α s) ha).dist_le_mul x₀ 0
          calc ‖F x₀ (α s)‖ = ‖(F x₀ (α s) - F 0 (α s)) + F 0 (α s)‖ := by abel_nf
            _ ≤ ‖F x₀ (α s) - F 0 (α s)‖ + ‖F 0 (α s)‖ := norm_add_le _ _
            _ ≤ (K : ℝ) * ‖x₀‖ + C₀ := add_le_add hlip (hF_zero (α s) ha)
      _ = (t - t₀) * ((K : ℝ) * ‖x₀‖ + C₀) := by rw [intervalIntegral.integral_const, smul_eq_mul]
  calc ‖controlledSol F α t₀ x₀ t - x₀‖
    _ ≤ (∫ s in t₀..t, ‖F x₀ (α s)‖) * Real.exp ((t - t₀) * (K : ℝ)) := hbnd
    _ ≤ (t - t₀) * ((K : ℝ) * ‖x₀‖ + C₀) * Real.exp ((K : ℝ) * (t - t₀)) := by
        rw [mul_comm (t - t₀) (K : ℝ)]; exact mul_le_mul_of_nonneg_right hint_le (Real.exp_nonneg _)

/-- **Uniform trajectory radius bound** on `[t₀, ∞)`: when `‖F 0 a‖ ≤ C₀` on `A`,
`‖controlledSol F α t₀ x₀ t‖ ≤ (‖x₀‖ + C₀ * (t - t₀)) * exp (K * (t - t₀))` uniformly across all
`α ∈ admissibleControls A`. -/
theorem norm_controlledSol_le {C₀ : ℝ} {α : ℝ → U} {t₀ t : ℝ} (hA : IsCompact A)
    (hF_cont : ContinuousOn (Function.uncurry F) (univ ×ˢ A))
    (hF_lip : ∀ a ∈ A, LipschitzWith K (fun x ↦ F x a)) (hF_zero : ∀ a ∈ A, ‖F 0 a‖ ≤ C₀)
    (hα : α ∈ admissibleControls A) (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ t) (x₀ : E) :
    ‖controlledSol F α t₀ x₀ t‖ ≤ (‖x₀‖ + C₀ * (t - t₀)) * Real.exp ((K : ℝ) * (t - t₀)) := by
  have h₀ := norm_controlledSol_sub_initial_le hA hF_cont hF_lip hF_zero hα ht₀ ht 0
  have hsub := norm_controlledSol_sub_le hA hF_cont hF_lip hα ht₀ ht x₀ 0
  simp only [sub_zero, norm_zero, mul_zero, zero_add] at h₀ hsub
  calc ‖controlledSol F α t₀ x₀ t‖
    _ = ‖(controlledSol F α t₀ x₀ t - controlledSol F α t₀ 0 t) + controlledSol F α t₀ 0 t‖ := by
        abel_nf
    _ ≤ ‖controlledSol F α t₀ x₀ t - controlledSol F α t₀ 0 t‖ + ‖controlledSol F α t₀ 0 t‖ :=
        norm_add_le _ _
    _ ≤ Real.exp ((K : ℝ) * (t - t₀)) * ‖x₀‖ +
          (t - t₀) * C₀ * Real.exp ((K : ℝ) * (t - t₀)) := add_le_add hsub h₀
    _ = (‖x₀‖ + C₀ * (t - t₀)) * Real.exp ((K : ℝ) * (t - t₀)) := by ring

end GlobalFlow
end ControlledCaratheodory

/-! ### Section 3: Finite-Horizon Bolza Cost, Value Function & Bellman Dynamic Programming -/

section BolzaAndDPP

section InfHelper

private lemma abs_csInf_image_sub_le {ι : Type*} {S : Set ι} {g₁ g₂ : ι → ℝ} {C : ℝ}
    (hS : S.Nonempty) (hb₁ : BddBelow (g₁ '' S)) (hb₂ : BddBelow (g₂ '' S))
    (hle : ∀ a ∈ S, |g₁ a - g₂ a| ≤ C) : |sInf (g₁ '' S) - sInf (g₂ '' S)| ≤ C := by
  rw [abs_sub_le_iff]; refine ⟨?_, ?_⟩
  · suffices h : sInf (g₁ '' S) - C ≤ sInf (g₂ '' S) by linarith
    refine le_csInf (hS.image g₂) ?_
    rintro _ ⟨a, ha, rfl⟩
    have h₁ := csInf_le hb₁ (mem_image_of_mem g₁ ha)
    have h₂ := (abs_sub_le_iff.mp (hle a ha)).1; linarith
  · suffices h : sInf (g₂ '' S) - C ≤ sInf (g₁ '' S) by linarith
    refine le_csInf (hS.image g₁) ?_
    rintro _ ⟨a, ha, rfl⟩
    have h₁ := csInf_le hb₂ (mem_image_of_mem g₂ ha)
    have h₂ := (abs_sub_le_iff.mp (hle a ha)).2; linarith

/-- Bound on `|∫ s in a..b, g s|` when `|g s| ≤ M` on `[a, b]`. -/
theorem abs_intervalIntegral_le_of_le {g : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b)
    (hg : IntervalIntegrable g volume a b) (hM : ∀ s ∈ Icc a b, |g s| ≤ M) :
    |∫ s in a..b, g s| ≤ (b - a) * M := by
  calc |∫ s in a..b, g s|
    _ = ‖∫ s in a..b, g s‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ s in a..b, ‖g s‖ := intervalIntegral.norm_integral_le_integral_norm hab
    _ ≤ ∫ _ in a..b, M := intervalIntegral.integral_mono_on hab hg.norm intervalIntegrable_const
          fun s hs ↦ by rw [Real.norm_eq_abs]; exact hM s hs
    _ = (b - a) * M := by rw [intervalIntegral.integral_const, smul_eq_mul]

end InfHelper

section BolzaDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Finite-horizon Bolza objective functional for initial state `x` at initial time `t`, horizon
`tf`, dynamics `F`, running cost `ℓ`, terminal cost `φ`, and control signal `α`. -/
@[expose]
noncomputable def bolzaObjective {U : Type*} (F : E → U → E) (ℓ : E → U → ℝ → ℝ) (φ : E → ℝ)
    (tf : ℝ) (x : E) (t : ℝ) (α : ℝ → U) : ℝ :=
  (∫ s in t..tf, ℓ (controlledSol F α t x s) (α s) s) + φ (controlledSol F α t x tf)

/-- Definitional unfolding of `Dynamics.bolzaObjective`. -/
theorem bolzaObjective_def {U : Type*} (F : E → U → E) (ℓ : E → U → ℝ → ℝ) (φ : E → ℝ)
    (tf : ℝ) (x : E) (t : ℝ) (α : ℝ → U) :
    bolzaObjective F ℓ φ tf x t α =
      (∫ s in t..tf, ℓ (controlledSol F α t x s) (α s) s) + φ (controlledSol F α t x tf) := rfl

/-- Value function of the finite-horizon Bolza optimal control problem over
`admissibleControls A`. -/
@[expose]
noncomputable def valueFunction {U : Type*} [MeasurableSpace U]
    (F : E → U → E) (A : Set U) (ℓ : E → U → ℝ → ℝ) (φ : E → ℝ)
    (tf : ℝ) (x : E) (t : ℝ) : ℝ :=
  sInf ((bolzaObjective F ℓ φ tf x t) '' admissibleControls A)

/-- Definitional unfolding of `Dynamics.valueFunction`. -/
theorem valueFunction_def {U : Type*} [MeasurableSpace U]
    (F : E → U → E) (A : Set U) (ℓ : E → U → ℝ → ℝ) (φ : E → ℝ) (tf : ℝ) (x : E) (t : ℝ) :
    valueFunction F A ℓ φ tf x t =
      sInf ((bolzaObjective F ℓ φ tf x t) '' admissibleControls A) := rfl

@[simp, grind =]
theorem valueFunction_terminal {U : Type*} [MeasurableSpace U]
    {F : E → U → E} {A : Set U} (hA_ne : A.Nonempty)
    (ℓ : E → U → ℝ → ℝ) (φ : E → ℝ) (tf : ℝ) (x : E) :
    valueFunction F A ℓ φ tf x tf = φ x := by
  have himg : (bolzaObjective F ℓ φ tf x tf) '' admissibleControls A = {φ x} := by
    ext r; simp only [mem_image, mem_singleton_iff]
    refine ⟨fun ⟨_, _, hr⟩ ↦ by simpa [bolzaObjective] using hr.symm, fun hr ↦ ?_⟩
    obtain ⟨α, hα⟩ := nonempty_admissibleControls hA_ne
    exact ⟨α, hα, by simp [bolzaObjective, hr]⟩
  rw [valueFunction_def, himg, csInf_singleton]

end BolzaDefs

section BolzaPropertiesAndDPP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {U : Type*} [TopologicalSpace U] [MeasurableSpace U] [OpensMeasurableSpace U]
  {F : E → U → E} {A : Set U} {K : ℝ≥0} {ℓ : E → U → ℝ → ℝ} {φ : E → ℝ} {tf : ℝ}

/-- **Running-cost integrability** along controlled Carathéodory trajectories on `[t, τ]`. -/
theorem integrableOn_runningCost {α : ℝ → U} {t τ : ℝ} (hA : IsCompact A)
    (hF_cont : ContinuousOn (Function.uncurry F) (univ ×ˢ A))
    (hF_lip : ∀ a ∈ A, LipschitzWith K (fun x ↦ F x a))
    (hℓ_cont : ContinuousOn (fun p : E × U × ℝ ↦ ℓ p.1 p.2.1 p.2.2) (univ ×ˢ A ×ˢ Icc t τ))
    (hα : α ∈ admissibleControls A) (ht : 0 ≤ t) (htτ : t ≤ τ) (x : E) :
    IntegrableOn (fun s ↦ ℓ (controlledSol F α t x s) (α s) s) (Icc t τ) := by
  borelize E
  set y : ℝ → E := controlledSol F α t x
  have hy := continuousOn_controlledSol_Icc hA hF_cont hF_lip hα ht htτ x
  let SE : Set E := y '' Icc t τ
  have hSE_comp : IsCompact SE := isCompact_Icc.image_of_continuousOn hy
  have : SecondCountableTopology SE := hSE_comp.isSeparable.secondCountableTopology
  let φR : ℝ → Icc t τ := projIcc t τ htτ
  let φE : ℝ → SE := fun s ↦ ⟨y (φR s), mem_image_of_mem y (φR s).2⟩
  have hφE_cont : Continuous φE :=
    (hy.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun s ↦ (φR s).2).subtype_mk _
  let φA : ℝ → A := fun s ↦ ⟨α (max 0 s), hα.2 _ (le_max_left 0 s)⟩
  have hL_cont : Continuous (fun q : SE × A × Icc t τ ↦ ℓ q.1.1 q.2.1.1 q.2.2.1) :=
    hℓ_cont.comp_continuous (continuous_subtype_val.fst'.prodMk
      ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).prodMk
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))))
      fun q ↦ ⟨mem_univ _, q.2.1.2, q.2.2.2⟩
  have h_meas : Measurable (fun s : ℝ ↦ ℓ (φE s).1 (φA s).1 (φR s).1) :=
    hL_cont.measurable.comp (hφE_cont.measurable.prodMk
      (((hα.1.comp (measurable_const.max measurable_id)).subtype_mk).prodMk
        (continuous_projIcc : Continuous φR).measurable))
  obtain ⟨M, hM⟩ := (hSE_comp.prod (hA.prod isCompact_Icc)).exists_bound_of_continuousOn
    (hℓ_cont.mono (prod_mono_left (subset_univ SE)))
  refine (integrableOn_const (C := max M 0) (hs := measure_Icc_lt_top.ne)).mono'
    (h_meas.stronglyMeasurable.aestronglyMeasurable.congr ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    simp only [φE, φA, φR, projIcc_of_mem htτ hs, max_eq_right (ht.trans hs.1)]
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact (hM (y s, α s, s) ⟨mem_image_of_mem y hs, hα.2 s (ht.trans hs.1), hs⟩).trans
      (le_max_left M 0)

private lemma abs_intervalIntegral_runningCost_le {Mℓ t τ : ℝ} {x : E} {α : ℝ → U}
    (hA : IsCompact A) (hF_cont : ContinuousOn (Function.uncurry F) (univ ×ˢ A))
    (hF_lip : ∀ a ∈ A, LipschitzWith K (fun x ↦ F x a))
    (hℓ_cont : ContinuousOn (fun p : E × U × ℝ ↦ ℓ p.1 p.2.1 p.2.2) (univ ×ˢ A ×ˢ Icc 0 tf))
    (hMℓ : ∀ z, ∀ a ∈ A, ∀ s ∈ Icc 0 tf, |ℓ z a s| ≤ Mℓ)
    (hα : α ∈ admissibleControls A) (ht : 0 ≤ t) (htτ : t ≤ τ) (hτtf : τ ≤ tf) :
    |∫ s in t..τ, ℓ (controlledSol F α t x s) (α s) s| ≤ (τ - t) * Mℓ :=
  abs_intervalIntegral_le_of_le htτ
    ((intervalIntegrable_iff_integrableOn_Icc_of_le htτ).mpr (integrableOn_runningCost hA hF_cont
      hF_lip (hℓ_cont.mono (prod_mono_right (prod_mono_right (Icc_subset_Icc ht hτtf))))
      hα ht htτ x))
    fun s hs ↦ hMℓ _ (α s) (hα.2 s (ht.trans hs.1)) s ⟨ht.trans hs.1, hs.2.trans hτtf⟩

private lemma abs_bolzaObjective_le {t Mℓ Mφ : ℝ} {x : E} {α : ℝ → U}
    (hA : IsCompact A) (hF_cont : ContinuousOn (Function.uncurry F) (univ ×ˢ A))
    (hF_lip : ∀ a ∈ A, LipschitzWith K (fun x ↦ F x a))
    (hℓ_cont : ContinuousOn (fun p : E × U × ℝ ↦ ℓ p.1 p.2.1 p.2.2) (univ ×ˢ A ×ˢ Icc 0 tf))
    (hMℓ : ∀ z, ∀ a ∈ A, ∀ s ∈ Icc 0 tf, |ℓ z a s| ≤ Mℓ) (hMφ : ∀ z, |φ z| ≤ Mφ)
    (hα : α ∈ admissibleControls A) (ht : 0 ≤ t) (httf : t ≤ tf) :
    |bolzaObjective F ℓ φ tf x t α| ≤ (tf - t) * Mℓ + Mφ :=
  (abs_add_le _ _).trans (add_le_add
    (abs_intervalIntegral_runningCost_le hA hF_cont hF_lip hℓ_cont hMℓ hα ht httf le_rfl)
    (hMφ _))

/-- Boundedness below of `{bolzaObjective F ℓ φ tf x t α | α ∈ admissibleControls A}` under
bounded continuous `ℓ` and bounded `φ`. -/
theorem bddBelow_bolzaObjective_image {t : ℝ} (hA : IsCompact A)
    (hF_cont : ContinuousOn (Function.uncurry F) (univ ×ˢ A))
    (hF_lip : ∀ a ∈ A, LipschitzWith K (fun x ↦ F x a))
    (hℓ_cont : ContinuousOn (fun p : E × U × ℝ ↦ ℓ p.1 p.2.1 p.2.2) (univ ×ˢ A ×ˢ Icc 0 tf))
    (hℓ_bdd : ∃ Mℓ ≥ 0, ∀ z, ∀ a ∈ A, ∀ s ∈ Icc 0 tf, |ℓ z a s| ≤ Mℓ)
    (hφ_bdd : ∃ Mφ ≥ 0, ∀ z, |φ z| ≤ Mφ) (ht : 0 ≤ t) (httf : t ≤ tf) (x : E) :
    BddBelow ((bolzaObjective F ℓ φ tf x t) '' admissibleControls A) := by
  obtain ⟨Mℓ, _, hMℓ⟩ := hℓ_bdd; obtain ⟨Mφ, _, hMφ⟩ := hφ_bdd
  refine ⟨-((tf - t) * Mℓ + Mφ), ?_⟩
  rintro _ ⟨α, hα, rfl⟩
  exact neg_le_of_abs_le (abs_bolzaObjective_le hA hF_cont hF_lip hℓ_cont hMℓ hMφ hα ht httf)

/-- `valueFunction` is bounded above by the Bolza cost of every admissible control. -/
theorem valueFunction_le_bolzaObjective {t : ℝ} {α : ℝ → U} (hA : IsCompact A)
    (hF_cont : ContinuousOn (Function.uncurry F) (univ ×ˢ A))
    (hF_lip : ∀ a ∈ A, LipschitzWith K (fun x ↦ F x a))
    (hℓ_cont : ContinuousOn (fun p : E × U × ℝ ↦ ℓ p.1 p.2.1 p.2.2) (univ ×ˢ A ×ˢ Icc 0 tf))
    (hℓ_bdd : ∃ Mℓ ≥ 0, ∀ z, ∀ a ∈ A, ∀ s ∈ Icc 0 tf, |ℓ z a s| ≤ Mℓ)
    (hφ_bdd : ∃ Mφ ≥ 0, ∀ z, |φ z| ≤ Mφ) (ht : 0 ≤ t) (httf : t ≤ tf) (x : E)
    (hα : α ∈ admissibleControls A) :
    valueFunction F A ℓ φ tf x t ≤ bolzaObjective F ℓ φ tf x t α :=
  csInf_le (bddBelow_bolzaObjective_image hA hF_cont hF_lip hℓ_cont hℓ_bdd hφ_bdd ht httf x)
    (mem_image_of_mem _ hα)

/-- Greatest-lower-bound characterization of `valueFunction`. -/
theorem le_valueFunction_iff {t c : ℝ} (hA_ne : A.Nonempty) (hA : IsCompact A)
    (hF_cont : ContinuousOn (Function.uncurry F) (univ ×ˢ A))
    (hF_lip : ∀ a ∈ A, LipschitzWith K (fun x ↦ F x a))
    (hℓ_cont : ContinuousOn (fun p : E × U × ℝ ↦ ℓ p.1 p.2.1 p.2.2) (univ ×ˢ A ×ˢ Icc 0 tf))
    (hℓ_bdd : ∃ Mℓ ≥ 0, ∀ z, ∀ a ∈ A, ∀ s ∈ Icc 0 tf, |ℓ z a s| ≤ Mℓ)
    (hφ_bdd : ∃ Mφ ≥ 0, ∀ z, |φ z| ≤ Mφ) (ht : 0 ≤ t) (httf : t ≤ tf) (x : E) :
    c ≤ valueFunction F A ℓ φ tf x t ↔
      ∀ α ∈ admissibleControls A, c ≤ bolzaObjective F ℓ φ tf x t α := by
  rw [valueFunction_def, le_csInf_iff
    (bddBelow_bolzaObjective_image hA hF_cont hF_lip hℓ_cont hℓ_bdd hφ_bdd ht httf x)
    ((nonempty_admissibleControls hA_ne).image _)]
  simp only [mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

/-- Global supremum bound on `valueFunction`:
`|valueFunction F A ℓ φ tf x t| ≤ (tf - t) * Mℓ + Mφ`. -/
theorem abs_valueFunction_le {t Mℓ Mφ : ℝ} (hA_ne : A.Nonempty) (hA : IsCompact A)
    (hF_cont : ContinuousOn (Function.uncurry F) (univ ×ˢ A))
    (hF_lip : ∀ a ∈ A, LipschitzWith K (fun x ↦ F x a))
    (hℓ_cont : ContinuousOn (fun p : E × U × ℝ ↦ ℓ p.1 p.2.1 p.2.2) (univ ×ˢ A ×ˢ Icc 0 tf))
    (hMℓ0 : 0 ≤ Mℓ) (hMℓ : ∀ z, ∀ a ∈ A, ∀ s ∈ Icc 0 tf, |ℓ z a s| ≤ Mℓ)
    (hMφ0 : 0 ≤ Mφ) (hMφ : ∀ z, |φ z| ≤ Mφ) (ht : 0 ≤ t) (httf : t ≤ tf) (x : E) :
    |valueFunction F A ℓ φ tf x t| ≤ (tf - t) * Mℓ + Mφ := by
  rw [abs_le]; refine ⟨?_, ?_⟩
  · rw [le_valueFunction_iff hA_ne hA hF_cont hF_lip hℓ_cont ⟨Mℓ, hMℓ0, hMℓ⟩ ⟨Mφ, hMφ0, hMφ⟩
      ht httf x]
    exact fun α hα ↦
      neg_le_of_abs_le (abs_bolzaObjective_le hA hF_cont hF_lip hℓ_cont hMℓ hMφ hα ht httf)
  · obtain ⟨α₀, hα₀⟩ := nonempty_admissibleControls hA_ne
    exact (valueFunction_le_bolzaObjective hA hF_cont hF_lip hℓ_cont ⟨Mℓ, hMℓ0, hMℓ⟩
      ⟨Mφ, hMφ0, hMφ⟩ ht httf x hα₀).trans
      (le_of_abs_le (abs_bolzaObjective_le hA hF_cont hF_lip hℓ_cont hMℓ hMφ hα₀ ht httf))

/-- **Bolza concatenation identity** under `switchControl α β τ` for `0 ≤ t ≤ τ ≤ tf`. -/
theorem bolzaObjective_switchControl {t τ : ℝ} {α β : ℝ → U} (hA : IsCompact A)
    (hF_cont : ContinuousOn (Function.uncurry F) (univ ×ˢ A))
    (hF_lip : ∀ a ∈ A, LipschitzWith K (fun x ↦ F x a))
    (hℓ_cont : ContinuousOn (fun p : E × U × ℝ ↦ ℓ p.1 p.2.1 p.2.2) (univ ×ˢ A ×ˢ Icc 0 tf))
    (hα : α ∈ admissibleControls A) (hβ : β ∈ admissibleControls A)
    (ht : 0 ≤ t) (htτ : t ≤ τ) (hτtf : τ ≤ tf) (x : E) :
    bolzaObjective F ℓ φ tf x t (switchControl α β τ) =
      (∫ s in t..τ, ℓ (controlledSol F α t x s) (α s) s) +
        bolzaObjective F ℓ φ tf (controlledSol F α t x τ) τ β := by
  set γ := switchControl α β τ
  have hγ : γ ∈ admissibleControls A := switchControl_mem_admissibleControls hα hβ τ
  have h_left : EqOn (controlledSol F γ t x) (controlledSol F α t x) (Icc t τ) :=
    controlledSol_congr_control hA hF_cont hF_lip hγ hα ht htτ (switchControl_ae_eq_left α β) x
  have h_right : ∀ s ∈ Icc τ tf,
      controlledSol F γ t x s = controlledSol F β τ (controlledSol F α t x τ) s := fun s hs ↦ by
    have hfl := controlledSol_flow hA hF_cont hF_lip hγ ht htτ hs.1 x
    have hcg := controlledSol_congr_control hA hF_cont hF_lip hγ hβ (ht.trans htτ) hτtf
      (by filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
          exact switchControl_of_ge α β hr.1) (controlledSol F γ t x τ) hs
    rw [← hfl, hcg, h_left ⟨htτ, le_rfl⟩]
  have hint_all := integrableOn_runningCost hA hF_cont hF_lip
    (hℓ_cont.mono (prod_mono_right (prod_mono_right (Icc_subset_Icc_left ht))))
    hγ ht (htτ.trans hτtf) x
  have hi₁ : IntervalIntegrable (fun s ↦ ℓ (controlledSol F γ t x s) (γ s) s) volume t τ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le htτ).mpr
      (hint_all.mono_set (Icc_subset_Icc_right hτtf))
  have hi₂ : IntervalIntegrable (fun s ↦ ℓ (controlledSol F γ t x s) (γ s) s) volume τ tf :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hτtf).mpr
      (hint_all.mono_set (Icc_subset_Icc_left htτ))
  have heq₁ : (∫ s in t..τ, ℓ (controlledSol F γ t x s) (γ s) s) =
      ∫ s in t..τ, ℓ (controlledSol F α t x s) (α s) s := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [show ∀ᵐ s, s ≠ τ by simp [ae_iff, measure_singleton]] with s hsne hmem
    rw [uIoc_of_le htτ] at hmem; dsimp only [γ]
    rw [h_left ⟨hmem.1.le, hmem.2⟩, switchControl_of_lt α β (lt_of_le_of_ne hmem.2 hsne)]
  have heq₂ : (∫ s in τ..tf, ℓ (controlledSol F γ t x s) (γ s) s) =
      ∫ s in τ..tf, ℓ (controlledSol F β τ (controlledSol F α t x τ) s) (β s) s := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hτtf] at hs; rw [h_right s hs]; dsimp only [γ]
    rw [switchControl_of_ge α β hs.1]
  rw [bolzaObjective_def, ← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂,
    heq₁, heq₂, h_right tf ⟨hτtf, le_rfl⟩, bolzaObjective_def]
  ring

/-- Lower bound for the Bellman DPP candidate objective family. -/
theorem bddBelow_dpp_image {t τ : ℝ} (hA_ne : A.Nonempty) (hA : IsCompact A)
    (hF_cont : ContinuousOn (Function.uncurry F) (univ ×ˢ A))
    (hF_lip : ∀ a ∈ A, LipschitzWith K (fun x ↦ F x a))
    (hℓ_cont : ContinuousOn (fun p : E × U × ℝ ↦ ℓ p.1 p.2.1 p.2.2) (univ ×ˢ A ×ˢ Icc 0 tf))
    (hℓ_bdd : ∃ Mℓ ≥ 0, ∀ z, ∀ a ∈ A, ∀ s ∈ Icc 0 tf, |ℓ z a s| ≤ Mℓ)
    (hφ_bdd : ∃ Mφ ≥ 0, ∀ z, |φ z| ≤ Mφ) (ht : 0 ≤ t) (htτ : t ≤ τ) (hτtf : τ ≤ tf) (x : E) :
    BddBelow ((fun α ↦ (∫ s in t..τ, ℓ (controlledSol F α t x s) (α s) s) +
      valueFunction F A ℓ φ tf (controlledSol F α t x τ) τ) '' admissibleControls A) := by
  obtain ⟨Mℓ, hMℓ0, hMℓ⟩ := hℓ_bdd; obtain ⟨Mφ, hMφ0, hMφ⟩ := hφ_bdd
  refine ⟨-((tf - t) * Mℓ + Mφ), ?_⟩
  rintro _ ⟨α, hα, rfl⟩
  have hI := neg_le_of_abs_le
    (abs_intervalIntegral_runningCost_le (x := x) hA hF_cont hF_lip hℓ_cont hMℓ hα ht htτ hτtf)
  have hv := neg_le_of_abs_le (abs_valueFunction_le hA_ne hA hF_cont hF_lip hℓ_cont
    hMℓ0 hMℓ hMφ0 hMφ (ht.trans htτ) hτtf (controlledSol F α t x τ))
  dsimp only; linarith

/-- **Bellman Dynamic Programming Principle (`valueFunction_dpp`).**
For `0 ≤ t ≤ τ ≤ tf`, `valueFunction` at `(x, t)` equals the infimum over admissible controls `α`
of the running cost over `[t, τ]` plus `valueFunction` at `(controlledSol F α t x τ, τ)`. -/
theorem valueFunction_dpp {t τ : ℝ} (hA_ne : A.Nonempty) (hA : IsCompact A)
    (hF_cont : ContinuousOn (Function.uncurry F) (univ ×ˢ A))
    (hF_lip : ∀ a ∈ A, LipschitzWith K (fun x ↦ F x a))
    (hℓ_cont : ContinuousOn (fun p : E × U × ℝ ↦ ℓ p.1 p.2.1 p.2.2) (univ ×ˢ A ×ˢ Icc 0 tf))
    (hℓ_bdd : ∃ Mℓ ≥ 0, ∀ z, ∀ a ∈ A, ∀ s ∈ Icc 0 tf, |ℓ z a s| ≤ Mℓ)
    (hφ_bdd : ∃ Mφ ≥ 0, ∀ z, |φ z| ≤ Mφ) (ht : 0 ≤ t) (htτ : t ≤ τ) (hτtf : τ ≤ tf) (x : E) :
    valueFunction F A ℓ φ tf x t =
      sInf ((fun α ↦ (∫ s in t..τ, ℓ (controlledSol F α t x s) (α s) s) +
        valueFunction F A ℓ φ tf (controlledSol F α t x τ) τ) '' admissibleControls A) := by
  have httf : t ≤ tf := htτ.trans hτtf; have hτ0 : 0 ≤ τ := ht.trans htτ
  set g : (ℝ → U) → ℝ := fun α ↦
    (∫ s in t..τ, ℓ (controlledSol F α t x s) (α s) s) +
      valueFunction F A ℓ φ tf (controlledSol F α t x τ) τ
  have hg_bdd := bddBelow_dpp_image hA_ne hA hF_cont hF_lip hℓ_cont hℓ_bdd hφ_bdd ht htτ hτtf x
  refine le_antisymm ?_ ?_
  · refine le_csInf ((nonempty_admissibleControls hA_ne).image g) ?_
    rintro _ ⟨α, hα, rfl⟩
    set Iα : ℝ := ∫ s in t..τ, ℓ (controlledSol F α t x s) (α s) s
    suffices h : valueFunction F A ℓ φ tf x t - Iα ≤
        valueFunction F A ℓ φ tf (controlledSol F α t x τ) τ by dsimp only [g]; linarith
    rw [le_valueFunction_iff hA_ne hA hF_cont hF_lip hℓ_cont hℓ_bdd hφ_bdd hτ0 hτtf]
    intro β hβ
    have hsw := bolzaObjective_switchControl (φ := φ) hA hF_cont hF_lip hℓ_cont hα hβ ht htτ hτtf x
    have hle := valueFunction_le_bolzaObjective hA hF_cont hF_lip hℓ_cont hℓ_bdd hφ_bdd
      ht httf x (switchControl_mem_admissibleControls hα hβ τ)
    linarith
  · rw [le_valueFunction_iff hA_ne hA hF_cont hF_lip hℓ_cont hℓ_bdd hφ_bdd ht httf x]
    intro α hα
    have hsw := bolzaObjective_switchControl (φ := φ) hA hF_cont hF_lip hℓ_cont hα hα ht htτ hτtf x
    rw [switchControl_self] at hsw
    have hv_le := valueFunction_le_bolzaObjective hA hF_cont hF_lip hℓ_cont hℓ_bdd hφ_bdd
      hτ0 hτtf (controlledSol F α t x τ) hα
    have hinf_le : sInf (g '' admissibleControls A) ≤ g α :=
      csInf_le hg_bdd (mem_image_of_mem g hα)
    dsimp only [g] at hinf_le; linarith

private lemma abs_valueFunction_sub_time_le_of_space_bound {Mℓ Mφ t₁ t₂ B : ℝ}
    (hA_ne : A.Nonempty) (hA : IsCompact A)
    (hF_cont : ContinuousOn (Function.uncurry F) (univ ×ˢ A))
    (hF_lip : ∀ a ∈ A, LipschitzWith K (fun x ↦ F x a))
    (hℓ_cont : ContinuousOn (fun p : E × U × ℝ ↦ ℓ p.1 p.2.1 p.2.2) (univ ×ˢ A ×ˢ Icc 0 tf))
    (hMℓ0 : 0 ≤ Mℓ) (hMℓ : ∀ z, ∀ a ∈ A, ∀ s ∈ Icc 0 tf, |ℓ z a s| ≤ Mℓ)
    (hMφ0 : 0 ≤ Mφ) (hMφ : ∀ z, |φ z| ≤ Mφ)
    (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ ≤ tf) (x : E)
    (hspace : ∀ α ∈ admissibleControls A,
      |valueFunction F A ℓ φ tf (controlledSol F α t₁ x t₂) t₂ -
        valueFunction F A ℓ φ tf x t₂| ≤ B) :
    |valueFunction F A ℓ φ tf x t₁ - valueFunction F A ℓ φ tf x t₂| ≤ (t₂ - t₁) * Mℓ + B := by
  rw [valueFunction_dpp hA_ne hA hF_cont hF_lip hℓ_cont ⟨Mℓ, hMℓ0, hMℓ⟩ ⟨Mφ, hMφ0, hMφ⟩
    ht₁ ht₁₂ ht₂ x]
  set v₂ : ℝ := valueFunction F A ℓ φ tf x t₂
  have hconst_img : (fun _ : ℝ → U ↦ v₂) '' admissibleControls A = {v₂} := by
    ext r; simp only [mem_image, mem_singleton_iff]
    exact ⟨fun ⟨_, _, h⟩ ↦ h.symm,
      fun hr ↦ let ⟨α₀, hα₀⟩ := nonempty_admissibleControls hA_ne; ⟨α₀, hα₀, hr.symm⟩⟩
  conv_lhs => rw [show v₂ = sInf ((fun _ : ℝ → U ↦ v₂) '' admissibleControls A) by
    rw [hconst_img, csInf_singleton]]
  refine abs_csInf_image_sub_le (nonempty_admissibleControls hA_ne)
    (bddBelow_dpp_image hA_ne hA hF_cont hF_lip hℓ_cont ⟨Mℓ, hMℓ0, hMℓ⟩ ⟨Mφ, hMφ0, hMφ⟩
      ht₁ ht₁₂ ht₂ x)
    (by rw [hconst_img]; exact bddBelow_singleton) fun α hα ↦ ?_
  have hI := abs_intervalIntegral_runningCost_le (x := x) hA hF_cont hF_lip hℓ_cont hMℓ
    hα ht₁ ht₁₂ ht₂
  calc |((∫ s in t₁..t₂, ℓ (controlledSol F α t₁ x s) (α s) s) +
          valueFunction F A ℓ φ tf (controlledSol F α t₁ x t₂) t₂) - v₂|
    _ = |(∫ s in t₁..t₂, ℓ (controlledSol F α t₁ x s) (α s) s) +
          (valueFunction F A ℓ φ tf (controlledSol F α t₁ x t₂) t₂ - v₂)| := by ring_nf
    _ ≤ |∫ s in t₁..t₂, ℓ (controlledSol F α t₁ x s) (α s) s| +
          |valueFunction F A ℓ φ tf (controlledSol F α t₁ x t₂) t₂ - v₂| := abs_add_le _ _
    _ ≤ (t₂ - t₁) * Mℓ + B := add_le_add hI (hspace α hα)

/-- **Explicit spatial Lipschitz estimate** on `valueFunction`: if `φ` is `Lφ`-Lipschitz and
`x ↦ ℓ x a s` is `Lℓ`-Lipschitz for all `a ∈ A` and `s ∈ [0, tf]`, then for `0 ≤ t ≤ tf`,
`|valueFunction F A ℓ φ tf x₁ t - valueFunction F A ℓ φ tf x₂ t| ≤
  ((tf - t) * Lℓ + Lφ) * exp (K * (tf - t)) * ‖x₁ - x₂‖`. -/
theorem abs_valueFunction_sub_space_le {Lℓ Lφ : ℝ≥0} {t : ℝ} (hA_ne : A.Nonempty)
    (hA : IsCompact A) (hF_cont : ContinuousOn (Function.uncurry F) (univ ×ˢ A))
    (hF_lip : ∀ a ∈ A, LipschitzWith K (fun x ↦ F x a))
    (hℓ_cont : ContinuousOn (fun p : E × U × ℝ ↦ ℓ p.1 p.2.1 p.2.2) (univ ×ˢ A ×ˢ Icc 0 tf))
    (hℓ_lip : ∀ a ∈ A, ∀ s ∈ Icc 0 tf, LipschitzWith Lℓ (fun x ↦ ℓ x a s))
    (hφ_lip : LipschitzWith Lφ φ) (ht : 0 ≤ t) (httf : t ≤ tf) (x₁ x₂ : E) :
    |valueFunction F A ℓ φ tf x₁ t - valueFunction F A ℓ φ tf x₂ t| ≤
      ((tf - t) * (Lℓ : ℝ) + (Lφ : ℝ)) * Real.exp ((K : ℝ) * (tf - t)) * ‖x₁ - x₂‖ := by
  obtain ⟨C₀, _, hC₀⟩ := exists_norm_zero_le_of_isCompact hA hF_cont
  obtain ⟨M₀, hM₀⟩ :=
    (isCompact_singleton.prod (hA.prod isCompact_Icc)).exists_bound_of_continuousOn
      (hℓ_cont.mono (prod_mono_left (subset_univ ({(0 : E)} : Set E))))
  have hbdd_at : ∀ z : E, BddBelow ((bolzaObjective F ℓ φ tf z t) '' admissibleControls A) := by
    intro z; set R : ℝ := (‖z‖ + C₀ * (tf - t)) * Real.exp ((K : ℝ) * (tf - t))
    refine ⟨-((tf - t) * (max M₀ 0 + (Lℓ : ℝ) * R) + (|φ 0| + (Lφ : ℝ) * R)), ?_⟩
    rintro _ ⟨α, hα, rfl⟩
    have hint := (intervalIntegrable_iff_integrableOn_Icc_of_le httf).mpr
      (integrableOn_runningCost hA hF_cont hF_lip
        (hℓ_cont.mono (prod_mono_right (prod_mono_right (Icc_subset_Icc_left ht)))) hα ht httf z)
    have hyR : ∀ s ∈ Icc t tf, ‖controlledSol F α t z s‖ ≤ R := fun s hs ↦
      (norm_controlledSol_le hA hF_cont hF_lip hC₀ hα ht hs.1 z).trans
        (mul_le_mul (by nlinarith [hs.2]) (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (by linarith [hs.2]) K.coe_nonneg))
          (Real.exp_nonneg _) (by positivity))
    have hI := abs_intervalIntegral_le_of_le httf hint fun s hs ↦ by
      have ha : α s ∈ A := hα.2 s (ht.trans hs.1); have hs0 : s ∈ Icc 0 tf := ⟨ht.trans hs.1, hs.2⟩
      have h0b : |ℓ 0 (α s) s| ≤ max M₀ 0 := by
        simpa only [Real.norm_eq_abs] using
          (hM₀ (0, α s, s) ⟨mem_singleton 0, ha, hs0⟩).trans (le_max_left M₀ 0)
      have hdlip : |ℓ (controlledSol F α t z s) (α s) s - ℓ 0 (α s) s| ≤ (Lℓ : ℝ) * R := by
        have h1 := (hℓ_lip (α s) ha s hs0).dist_le_mul (controlledSol F α t z s) 0
        rw [Real.dist_eq, dist_zero_right] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left (hyR s hs) Lℓ.coe_nonneg)
      calc |ℓ (controlledSol F α t z s) (α s) s|
        _ = |ℓ 0 (α s) s + (ℓ (controlledSol F α t z s) (α s) s - ℓ 0 (α s) s)| := by ring_nf
        _ ≤ |ℓ 0 (α s) s| + |ℓ (controlledSol F α t z s) (α s) s - ℓ 0 (α s) s| :=
            abs_add_le _ _
        _ ≤ max M₀ 0 + (Lℓ : ℝ) * R := add_le_add h0b hdlip
    have hφR : |φ (controlledSol F α t z tf)| ≤ |φ 0| + (Lφ : ℝ) * R := by
      have h1 := hφ_lip.dist_le_mul (controlledSol F α t z tf) 0
      rw [Real.dist_eq, dist_zero_right] at h1
      calc |φ (controlledSol F α t z tf)|
        _ = |φ 0 + (φ (controlledSol F α t z tf) - φ 0)| := by ring_nf
        _ ≤ |φ 0| + |φ (controlledSol F α t z tf) - φ 0| := abs_add_le _ _
        _ ≤ |φ 0| + (Lφ : ℝ) * R :=
            add_le_add le_rfl
              (h1.trans (mul_le_mul_of_nonneg_left (hyR tf ⟨httf, le_rfl⟩) Lφ.coe_nonneg))
    exact neg_le_of_abs_le ((abs_add_le _ _).trans (add_le_add hI hφR))
  rw [valueFunction_def, valueFunction_def]
  refine abs_csInf_image_sub_le (nonempty_admissibleControls hA_ne) (hbdd_at x₁) (hbdd_at x₂)
    fun α hα ↦ ?_
  have hint₁ := (intervalIntegrable_iff_integrableOn_Icc_of_le httf).mpr
    (integrableOn_runningCost hA hF_cont hF_lip
      (hℓ_cont.mono (prod_mono_right (prod_mono_right (Icc_subset_Icc_left ht)))) hα ht httf x₁)
  have hint₂ := (intervalIntegrable_iff_integrableOn_Icc_of_le httf).mpr
    (integrableOn_runningCost hA hF_cont hF_lip
      (hℓ_cont.mono (prod_mono_right (prod_mono_right (Icc_subset_Icc_left ht)))) hα ht httf x₂)
  have hstate : ∀ s ∈ Icc t tf,
      ‖controlledSol F α t x₁ s - controlledSol F α t x₂ s‖ ≤
        Real.exp ((K : ℝ) * (tf - t)) * ‖x₁ - x₂‖ := fun s hs ↦
    (norm_controlledSol_sub_le hA hF_cont hF_lip hα ht hs.1 x₁ x₂).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (by linarith [hs.2]) K.coe_nonneg)) (norm_nonneg _))
  have hI_diff : |(∫ s in t..tf, ℓ (controlledSol F α t x₁ s) (α s) s) -
      (∫ s in t..tf, ℓ (controlledSol F α t x₂ s) (α s) s)| ≤
      (tf - t) * ((Lℓ : ℝ) * (Real.exp ((K : ℝ) * (tf - t)) * ‖x₁ - x₂‖)) := by
    rw [← intervalIntegral.integral_sub hint₁ hint₂]
    exact abs_intervalIntegral_le_of_le httf (hint₁.sub hint₂) fun s hs ↦ by
      have h1 := (hℓ_lip (α s) (hα.2 s (ht.trans hs.1)) s ⟨ht.trans hs.1, hs.2⟩).dist_le_mul
        (controlledSol F α t x₁ s) (controlledSol F α t x₂ s)
      rw [Real.dist_eq, dist_eq_norm] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (hstate s hs) Lℓ.coe_nonneg)
  have hφ_diff : |φ (controlledSol F α t x₁ tf) - φ (controlledSol F α t x₂ tf)| ≤
      (Lφ : ℝ) * (Real.exp ((K : ℝ) * (tf - t)) * ‖x₁ - x₂‖) := by
    have h1 := hφ_lip.dist_le_mul (controlledSol F α t x₁ tf) (controlledSol F α t x₂ tf)
    rw [Real.dist_eq, dist_eq_norm] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (hstate tf ⟨httf, le_rfl⟩) Lφ.coe_nonneg)
  calc |bolzaObjective F ℓ φ tf x₁ t α - bolzaObjective F ℓ φ tf x₂ t α|
    _ ≤ |(∫ s in t..tf, ℓ (controlledSol F α t x₁ s) (α s) s) -
          (∫ s in t..tf, ℓ (controlledSol F α t x₂ s) (α s) s)| +
          |φ (controlledSol F α t x₁ tf) - φ (controlledSol F α t x₂ tf)| := by
        rw [bolzaObjective_def, bolzaObjective_def,
          show (∫ s in t..tf, ℓ (controlledSol F α t x₁ s) (α s) s) +
              φ (controlledSol F α t x₁ tf) -
              ((∫ s in t..tf, ℓ (controlledSol F α t x₂ s) (α s) s) +
              φ (controlledSol F α t x₂ tf)) =
              ((∫ s in t..tf, ℓ (controlledSol F α t x₁ s) (α s) s) -
              (∫ s in t..tf, ℓ (controlledSol F α t x₂ s) (α s) s)) +
              (φ (controlledSol F α t x₁ tf) - φ (controlledSol F α t x₂ tf)) by ring]
        exact abs_add_le _ _
    _ ≤ ((tf - t) * (Lℓ : ℝ) + (Lφ : ℝ)) * Real.exp ((K : ℝ) * (tf - t)) * ‖x₁ - x₂‖ := by
        linarith [hI_diff, hφ_diff]

/-- **Explicit temporal Lipschitz estimate** on `valueFunction`: for `t, s ∈ [0, tf]` and `x : E`,
`|valueFunction F A ℓ φ tf x t - valueFunction F A ℓ φ tf x s| ≤
  (Mℓ + (tf * Lℓ + Lφ) * (K * ‖x‖ + C₀) * exp (K * tf)) * |t - s|`. -/
theorem abs_valueFunction_sub_time_le {Lℓ Lφ : ℝ≥0} {Mℓ Mφ C₀ : ℝ}
    (hA_ne : A.Nonempty) (hA : IsCompact A)
    (hF_cont : ContinuousOn (Function.uncurry F) (univ ×ˢ A))
    (hF_lip : ∀ a ∈ A, LipschitzWith K (fun x ↦ F x a))
    (hF_zero : ∀ a ∈ A, ‖F 0 a‖ ≤ C₀)
    (hℓ_cont : ContinuousOn (fun p : E × U × ℝ ↦ ℓ p.1 p.2.1 p.2.2) (univ ×ˢ A ×ˢ Icc 0 tf))
    (hℓ_lip : ∀ a ∈ A, ∀ r ∈ Icc 0 tf, LipschitzWith Lℓ (fun x ↦ ℓ x a r))
    (hMℓ0 : 0 ≤ Mℓ) (hMℓ : ∀ z, ∀ a ∈ A, ∀ r ∈ Icc 0 tf, |ℓ z a r| ≤ Mℓ)
    (hφ_lip : LipschitzWith Lφ φ) (hMφ0 : 0 ≤ Mφ) (hMφ : ∀ z, |φ z| ≤ Mφ)
    {t s : ℝ} (ht : t ∈ Icc 0 tf) (hs : s ∈ Icc 0 tf) (x : E) :
    |valueFunction F A ℓ φ tf x t - valueFunction F A ℓ φ tf x s| ≤
      (Mℓ + (tf * (Lℓ : ℝ) + (Lφ : ℝ)) * ((K : ℝ) * ‖x‖ + C₀) * Real.exp ((K : ℝ) * tf)) *
        |t - s| := by
  have hC₀_nn : 0 ≤ C₀ := let ⟨a₀, ha₀⟩ := hA_ne; (norm_nonneg _).trans (hF_zero a₀ ha₀)
  have hord : ∀ t₁ t₂, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ tf →
      |valueFunction F A ℓ φ tf x t₁ - valueFunction F A ℓ φ tf x t₂| ≤
        (Mℓ + (tf * (Lℓ : ℝ) + (Lφ : ℝ)) * ((K : ℝ) * ‖x‖ + C₀) * Real.exp ((K : ℝ) * tf)) *
          (t₂ - t₁) := fun t₁ t₂ ht₁ ht₁₂ ht₂ ↦ by
    have htf0 : 0 ≤ tf := ht₁.trans (ht₁₂.trans ht₂)
    have h := abs_valueFunction_sub_time_le_of_space_bound hA_ne hA hF_cont hF_lip hℓ_cont
      hMℓ0 hMℓ hMφ0 hMφ ht₁ ht₁₂ ht₂ x
      (B := (tf * (Lℓ : ℝ) + (Lφ : ℝ)) * ((K : ℝ) * ‖x‖ + C₀) * Real.exp ((K : ℝ) * tf) *
        (t₂ - t₁)) fun α hα ↦ by
        have hsp := abs_valueFunction_sub_space_le hA_ne hA hF_cont hF_lip hℓ_cont hℓ_lip hφ_lip
          (ht₁.trans ht₁₂) ht₂ (controlledSol F α t₁ x t₂) x
        have hinc := norm_controlledSol_sub_initial_le hA hF_cont hF_lip hF_zero hα ht₁ ht₁₂ x
        have hexp_prod : Real.exp ((K : ℝ) * (tf - t₂)) * Real.exp ((K : ℝ) * (t₂ - t₁)) ≤
            Real.exp ((K : ℝ) * tf) := by
          rw [← Real.exp_add, show (K : ℝ) * (tf - t₂) + (K : ℝ) * (t₂ - t₁) =
            (K : ℝ) * (tf - t₁) by ring]
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) K.coe_nonneg)
        have hcoeff_le : (tf - t₂) * (Lℓ : ℝ) + (Lφ : ℝ) ≤ tf * (Lℓ : ℝ) + (Lφ : ℝ) := by
          gcongr; linarith
        calc |valueFunction F A ℓ φ tf (controlledSol F α t₁ x t₂) t₂ -
              valueFunction F A ℓ φ tf x t₂|
          _ ≤ ((tf - t₂) * (Lℓ : ℝ) + (Lφ : ℝ)) * Real.exp ((K : ℝ) * (tf - t₂)) *
                ((t₂ - t₁) * ((K : ℝ) * ‖x‖ + C₀) * Real.exp ((K : ℝ) * (t₂ - t₁))) :=
              hsp.trans (mul_le_mul_of_nonneg_left hinc (by positivity))
          _ = ((tf - t₂) * (Lℓ : ℝ) + (Lφ : ℝ)) * ((K : ℝ) * ‖x‖ + C₀) *
                (Real.exp ((K : ℝ) * (tf - t₂)) * Real.exp ((K : ℝ) * (t₂ - t₁))) * (t₂ - t₁) := by
              ring
          _ ≤ (tf * (Lℓ : ℝ) + (Lφ : ℝ)) * ((K : ℝ) * ‖x‖ + C₀) * Real.exp ((K : ℝ) * tf) *
                (t₂ - t₁) :=
              mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right hcoeff_le
                (by positivity)) hexp_prod (by positivity) (by positivity)) (sub_nonneg.mpr ht₁₂)
    exact h.trans_eq (by ring)
  rcases le_total t s with hts | hst
  · simpa only [abs_sub_comm t s, abs_of_nonneg (sub_nonneg.mpr hts)] using hord t s ht.1 hts hs.2
  · rw [abs_sub_comm (valueFunction F A ℓ φ tf x t), abs_of_nonneg (sub_nonneg.mpr hst)]
    exact hord s t hs.1 hst ht.2

end BolzaPropertiesAndDPP

section RunningCostModulus

variable {E : Type*} [NormedAddCommGroup E] {U : Type*} [UniformSpace U]

/-- Uniform continuity modulus for a running cost `ℓ` on `univ ×ˢ A ×ˢ T`. -/
theorem exists_delta_of_uniformContinuousOn_runningCost {A : Set U} {T : Set ℝ}
    {ℓ : E → U → ℝ → ℝ}
    (hℓ_uc : UniformContinuousOn (fun p : E × U × ℝ ↦ ℓ p.1 p.2.1 p.2.2) (univ ×ˢ A ×ˢ T))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x y : E, ∀ a ∈ A, ∀ t ∈ T, ∀ s ∈ T,
      ‖x - y‖ < δ → |t - s| < δ → |ℓ x a t - ℓ y a s| < ε := by
  have hent := hℓ_uc (Metric.dist_mem_uniformity hε)
  rw [mem_map, mem_inf_principal, uniformity_prod_eq_comap_prod] at hent
  obtain ⟨W, hW, hW_sub⟩ := hent; rw [Filter.mem_prod_iff] at hW
  obtain ⟨VE, hVE, W', hW', hVW'⟩ := hW; rw [uniformity_prod_eq_comap_prod] at hW'
  obtain ⟨W₂, hW₂, hW₂_sub⟩ := hW'; rw [Filter.mem_prod_iff] at hW₂
  obtain ⟨VU, hVU, VR, hVR, hVUR⟩ := hW₂
  obtain ⟨δ₁, hδ₁, hVE_ball⟩ := Metric.mem_uniformity_dist.mp hVE
  obtain ⟨δ₂, hδ₂, hVR_ball⟩ := Metric.mem_uniformity_dist.mp hVR
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x y a ha t ht s hs hxy hts ↦ ?_⟩
  have hxyd := hVE_ball (by simpa only [dist_eq_norm] using hxy.trans_le (min_le_left _ _))
  have htsd := hVR_ball (by simpa only [Real.dist_eq] using hts.trans_le (min_le_right _ _))
  have hmem_W : ((x, a, t), (y, a, s)) ∈
      (fun p : (E × U × ℝ) × (E × U × ℝ) ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2))) ⁻¹' W :=
    hVW' ⟨hxyd, hW₂_sub (hVUR ⟨refl_mem_uniformity hVU, htsd⟩)⟩
  simpa only [mem_preimage, mem_ofPred_eq, Real.dist_eq] using
    hW_sub hmem_W ⟨⟨mem_univ x, ha, ht⟩, ⟨mem_univ y, ha, hs⟩⟩

end RunningCostModulus

section ValueFunctionUniformContinuity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {U : Type*} [UniformSpace U] [MeasurableSpace U] [OpensMeasurableSpace U]

/-- **Space-time continuity of `valueFunction` on `Icc 0 tf ×ˢ univ`** under bounded uniformly
continuous running cost `ℓ` and terminal cost `φ`. -/
theorem continuousOn_valueFunction {F : E → U → E} {A : Set U} {K : ℝ≥0}
    {ℓ : E → U → ℝ → ℝ} {φ : E → ℝ} {tf : ℝ} (hA_ne : A.Nonempty) (hA : IsCompact A)
    (hF_cont : ContinuousOn (Function.uncurry F) (univ ×ˢ A))
    (hF_lip : ∀ a ∈ A, LipschitzWith K (fun x ↦ F x a))
    (hℓ_uc : UniformContinuousOn (fun p : E × U × ℝ ↦ ℓ p.1 p.2.1 p.2.2) (univ ×ˢ A ×ˢ Icc 0 tf))
    (hℓ_bdd : ∃ Mℓ ≥ 0, ∀ z, ∀ a ∈ A, ∀ s ∈ Icc 0 tf, |ℓ z a s| ≤ Mℓ)
    (hφ_uc : UniformContinuous φ) (hφ_bdd : ∃ Mφ ≥ 0, ∀ z, |φ z| ≤ Mφ) :
    ContinuousOn (fun q : ℝ × E ↦ valueFunction F A ℓ φ tf q.2 q.1) (Icc 0 tf ×ˢ univ) := by
  by_cases htf0 : 0 ≤ tf
  · have hℓ_cont := hℓ_uc.continuousOn
    obtain ⟨C₀, _, hC₀⟩ := exists_norm_zero_le_of_isCompact hA hF_cont
    obtain ⟨Mℓ, hMℓ0, hMℓ⟩ := hℓ_bdd; obtain ⟨Mφ, hMφ0, hMφ⟩ := hφ_bdd
    have hsp_unif : ∀ ε > 0, ∃ η > 0, ∀ τ ∈ Icc 0 tf, ∀ z₁ z₂ : E, ‖z₁ - z₂‖ < η →
        |valueFunction F A ℓ φ tf z₁ τ - valueFunction F A ℓ φ tf z₂ τ| ≤ ε := by
      intro ε hε
      obtain ⟨δφ, hδφ, hφ_mod⟩ := Metric.uniformContinuous_iff.mp hφ_uc (ε / 2) (half_pos hε)
      obtain ⟨δℓ, hδℓ, hℓ_mod⟩ := exists_delta_of_uniformContinuousOn_runningCost hℓ_uc
        (div_pos hε (by linarith) : 0 < ε / (2 * (tf + 1)))
      set Emax : ℝ := Real.exp ((K : ℝ) * tf)
      have hEpos : 0 < Emax := Real.exp_pos _
      refine ⟨min δφ δℓ / Emax, div_pos (lt_min hδφ hδℓ) hEpos, fun τ hτ z₁ z₂ hz ↦ ?_⟩
      rw [valueFunction_def, valueFunction_def]
      refine abs_csInf_image_sub_le (nonempty_admissibleControls hA_ne)
        (bddBelow_bolzaObjective_image hA hF_cont hF_lip hℓ_cont ⟨Mℓ, hMℓ0, hMℓ⟩ ⟨Mφ, hMφ0, hMφ⟩
          hτ.1 hτ.2 z₁)
        (bddBelow_bolzaObjective_image hA hF_cont hF_lip hℓ_cont ⟨Mℓ, hMℓ0, hMℓ⟩ ⟨Mφ, hMφ0, hMφ⟩
          hτ.1 hτ.2 z₂) fun α hα ↦ ?_
      have hstate : ∀ s ∈ Icc τ tf,
          ‖controlledSol F α τ z₁ s - controlledSol F α τ z₂ s‖ < min δφ δℓ := fun s hs ↦ by
        have hb := norm_controlledSol_sub_le hA hF_cont hF_lip hα hτ.1 hs.1 z₁ z₂
        have hexp : Real.exp ((K : ℝ) * (s - τ)) ≤ Emax :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hτ.1, hs.2]) K.coe_nonneg)
        calc ‖controlledSol F α τ z₁ s - controlledSol F α τ z₂ s‖
          _ ≤ Emax * ‖z₁ - z₂‖ := hb.trans (mul_le_mul_of_nonneg_right hexp (norm_nonneg _))
          _ < Emax * (min δφ δℓ / Emax) := mul_lt_mul_of_pos_left hz hEpos
          _ = min δφ δℓ := mul_div_cancel₀ _ hEpos.ne'
      have hint₁ := (intervalIntegrable_iff_integrableOn_Icc_of_le hτ.2).mpr
        (integrableOn_runningCost hA hF_cont hF_lip
          (hℓ_cont.mono (prod_mono_right (prod_mono_right (Icc_subset_Icc_left hτ.1))))
          hα hτ.1 hτ.2 z₁)
      have hint₂ := (intervalIntegrable_iff_integrableOn_Icc_of_le hτ.2).mpr
        (integrableOn_runningCost hA hF_cont hF_lip
          (hℓ_cont.mono (prod_mono_right (prod_mono_right (Icc_subset_Icc_left hτ.1))))
          hα hτ.1 hτ.2 z₂)
      have hI : |(∫ s in τ..tf, ℓ (controlledSol F α τ z₁ s) (α s) s) -
          (∫ s in τ..tf, ℓ (controlledSol F α τ z₂ s) (α s) s)| ≤ ε / 2 := by
        rw [← intervalIntegral.integral_sub hint₁ hint₂]
        calc |∫ s in τ..tf, (ℓ (controlledSol F α τ z₁ s) (α s) s -
                ℓ (controlledSol F α τ z₂ s) (α s) s)|
          _ ≤ (tf - τ) * (ε / (2 * (tf + 1))) :=
              abs_intervalIntegral_le_of_le hτ.2 (hint₁.sub hint₂) fun s hs ↦
                (hℓ_mod _ _ (α s) (hα.2 s (hτ.1.trans hs.1)) s ⟨hτ.1.trans hs.1, hs.2⟩
                  s ⟨hτ.1.trans hs.1, hs.2⟩ ((hstate s hs).trans_le (min_le_right _ _))
                  (by rw [sub_self, abs_zero]; exact hδℓ)).le
          _ ≤ (tf + 1) * (ε / (2 * (tf + 1))) :=
              mul_le_mul_of_nonneg_right (by linarith [hτ.1]) (div_nonneg hε.le (by linarith))
          _ = ε / 2 := by field_simp
      have hφd : |φ (controlledSol F α τ z₁ tf) - φ (controlledSol F α τ z₂ tf)| ≤ ε / 2 := by
        have hlt := hφ_mod (by
          simpa only [dist_eq_norm] using
            (hstate tf ⟨hτ.2, le_rfl⟩).trans_le (min_le_left _ _))
        simpa only [Real.dist_eq] using hlt.le
      have hadd := abs_add_le
        ((∫ s in τ..tf, ℓ (controlledSol F α τ z₁ s) (α s) s) -
          ∫ s in τ..tf, ℓ (controlledSol F α τ z₂ s) (α s) s)
        (φ (controlledSol F α τ z₁ tf) - φ (controlledSol F α τ z₂ tf))
      have hsub_eq : bolzaObjective F ℓ φ tf z₁ τ α - bolzaObjective F ℓ φ tf z₂ τ α =
          ((∫ s in τ..tf, ℓ (controlledSol F α τ z₁ s) (α s) s) -
            ∫ s in τ..tf, ℓ (controlledSol F α τ z₂ s) (α s) s) +
            (φ (controlledSol F α τ z₁ tf) - φ (controlledSol F α τ z₂ tf)) := by
        rw [bolzaObjective_def, bolzaObjective_def]; ring
      rw [hsub_eq]; exact hadd.trans (by linarith [hI, hφd])
    rw [Metric.continuousOn_iff]
    intro ⟨t₀, x₀⟩ hq₀ ε hε
    obtain ⟨η₁, hη₁, hsp₁⟩ := hsp_unif (ε / 3) (by linarith)
    obtain ⟨η₂, hη₂, hsp₂⟩ := hsp_unif (ε / 6) (by linarith)
    set MF : ℝ := ((K : ℝ) * ‖x₀‖ + C₀ + 1) * Real.exp ((K : ℝ) * tf)
    have hMF_pos : 0 < MF := mul_pos (by positivity) (Real.exp_pos _)
    set δt : ℝ := min (η₂ / MF) ((ε / 6) / (Mℓ + 1))
    refine ⟨min η₁ δt, lt_min hη₁ (lt_min (div_pos hη₂ hMF_pos)
      (div_pos (by linarith) (by positivity))), fun ⟨t, x⟩ hq hdist ↦ ?_⟩
    have hxt : ‖x - x₀‖ < η₁ := by
      simpa only [dist_eq_norm] using
        ((le_max_right (dist t t₀) (dist x x₀)).trans_lt hdist).trans_le (min_le_left _ _)
    have htt₀ : |t - t₀| < δt := by
      simpa only [Real.dist_eq] using
        ((le_max_left (dist t t₀) (dist x x₀)).trans_lt hdist).trans_le (min_le_right _ _)
    have h_space := hsp₁ t hq.1 x x₀ hxt
    have h_time_ord : ∀ t₁ t₂, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ tf → t₂ - t₁ < δt →
        |valueFunction F A ℓ φ tf x₀ t₁ - valueFunction F A ℓ φ tf x₀ t₂| ≤ ε / 3 := by
      intro t₁ t₂ ht₁ ht₁₂ ht₂ hdt
      have hb := abs_valueFunction_sub_time_le_of_space_bound hA_ne hA hF_cont hF_lip hℓ_cont
        hMℓ0 hMℓ hMφ0 hMφ ht₁ ht₁₂ ht₂ x₀ (B := ε / 6) fun α hα ↦ by
          apply hsp₂ t₂ ⟨ht₁.trans ht₁₂, ht₂⟩ (controlledSol F α t₁ x₀ t₂) x₀
          have hinc := norm_controlledSol_sub_initial_le hA hF_cont hF_lip hC₀ hα ht₁ ht₁₂ x₀
          have hexp : Real.exp ((K : ℝ) * (t₂ - t₁)) ≤ Real.exp ((K : ℝ) * tf) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) K.coe_nonneg)
          have hle_MF : ((K : ℝ) * ‖x₀‖ + C₀) * Real.exp ((K : ℝ) * (t₂ - t₁)) ≤ MF :=
            mul_le_mul (by linarith) hexp (Real.exp_nonneg _) (by positivity)
          calc ‖controlledSol F α t₁ x₀ t₂ - x₀‖
            _ ≤ (t₂ - t₁) * MF := (hinc.trans_eq (by ring)).trans
                (mul_le_mul_of_nonneg_left hle_MF (sub_nonneg.mpr ht₁₂))
            _ < (η₂ / MF) * MF :=
                mul_lt_mul_of_pos_right (hdt.trans_le (min_le_left _ _)) hMF_pos
            _ = η₂ := div_mul_cancel₀ _ hMF_pos.ne'
      have hdt_M : (t₂ - t₁) * Mℓ ≤ ε / 6 :=
        (mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr ht₁₂)).trans
          ((lt_div_iff₀ (by positivity)).mp (hdt.trans_le (min_le_right _ _))).le
      linarith
    have h_time : |valueFunction F A ℓ φ tf x₀ t - valueFunction F A ℓ φ tf x₀ t₀| ≤ ε / 3 := by
      rcases le_total t t₀ with hle | hge
      · exact h_time_ord t t₀ hq.1.1 hle hq₀.1.2
          (by rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at htt₀)
      · rw [abs_sub_comm]; exact h_time_ord t₀ t hq₀.1.1 hge hq.1.2
          (by rwa [abs_of_nonneg (sub_nonneg.mpr hge)] at htt₀)
    rw [Real.dist_eq]
    have hadd := abs_add_le (valueFunction F A ℓ φ tf x t - valueFunction F A ℓ φ tf x₀ t)
      (valueFunction F A ℓ φ tf x₀ t - valueFunction F A ℓ φ tf x₀ t₀)
    rw [sub_add_sub_cancel] at hadd
    linarith [h_space, h_time]
  · rw [show Icc (0 : ℝ) tf ×ˢ (univ : Set E) = ∅ by rw [Icc_eq_empty htf0, empty_prod]]
    exact continuousOn_empty _

end ValueFunctionUniformContinuity
end BolzaAndDPP

end Dynamics
