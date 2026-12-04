/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Dynamics.Flow.Hysteresis.Preisach

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Monotone Hysteresis Branches and Directional Turning-Point Updates

Monotone-input reductions of the non-ideal relay and Preisach operators on a Preisach domain
$P \subseteq \{\alpha_1 < \alpha_2\}$, together with strict monotonicity, global
$q_\infty$-Lipschitz regularity, a uniform-density benchmark, and directional updates in
`namespace PaperLib.Dynamics`:

1. **Monotone relay & Preisach branches**: `PaperLib.Dynamics.relayBranch`,
   `PaperLib.Dynamics.preisachBranch`, and `PaperLib.Dynamics.preisachBranchLp`, with
   compatibility preservation and boundary formulas at $w \le 0$ and $1 \le w$ on
   `PaperLib.Dynamics.unitPreisachDomain`.
2. **Monotone representation, strict monotonicity, and Lipschitz regularity**: for any monotone
   (nondecreasing or nonincreasing) input on $[0, t]$, `PaperLib.Dynamics.relayEval`,
   `PaperLib.Dynamics.preisachState`, `PaperLib.Dynamics.preisachOutput`, and
   `PaperLib.Dynamics.preisachOutputLp` reduce to `PaperLib.Dynamics.relayBranch`,
   `PaperLib.Dynamics.preisachBranch`, and `PaperLib.Dynamics.preisachBranchLp`; on
   `PaperLib.Dynamics.unitPreisachDomain`, `PaperLib.Dynamics.preisachBranch` is globally
   `PaperLib.Dynamics.densitySup`-Lipschitz, strictly increasing on $[0, 1]$, jointly Lipschitz in
   $L^1(\Pi)$ initial state and scalar input, and evaluates explicitly to $w^2$ for
   `PaperLib.Dynamics.uniformUnitDensity` from zero initial state.
3. **Directional turning-point updates**: updating a state at a turning point $w_*$ shifts the
   subsequent branch upward for $w \le w_*$ and downward for $w_* \le w$, both pointwise for
   `PaperLib.Dynamics.relayBranch` and integrated against $q$ for
   `PaperLib.Dynamics.preisachBranch`, with branch jump bounded linearly by
   `PaperLib.Dynamics.densitySup * |w_* - w|`.

## Main declarations

* `PaperLib.Dynamics.relayBranch`, `PaperLib.Dynamics.relayBranch_def`,
  `PaperLib.Dynamics.relayBranch_of_le_upper`, `PaperLib.Dynamics.relayBranch_of_le_lower`,
  `PaperLib.Dynamics.relayBranch_of_mem_Ioo`, `PaperLib.Dynamics.relayBranch_zero_or_one`,
  `PaperLib.Dynamics.relayBranch_mem_Icc`, `PaperLib.Dynamics.isRelayCompatible_relayBranch`,
  `PaperLib.Dynamics.relayBranch_eq_self`, `PaperLib.Dynamics.relayBranch_mono_input`,
  `PaperLib.Dynamics.relayBranch_mono_state`, `PaperLib.Dynamics.abs_relayBranch_sub_le`,
  `PaperLib.Dynamics.measurable_relayBranch`, `PaperLib.Dynamics.relayBranch_eq_relayEval_const`.
* `PaperLib.Dynamics.preisachBranch`, `PaperLib.Dynamics.preisachBranch_def`,
  `PaperLib.Dynamics.preisachBranchLp`, `PaperLib.Dynamics.preisachBranchLp_def`,
  `PaperLib.Dynamics.integrableOn_mul_relayBranch`, `PaperLib.Dynamics.preisachBranch_nonneg`,
  `PaperLib.Dynamics.preisachBranch_le_one`, `PaperLib.Dynamics.preisachBranch_empty`,
  `PaperLib.Dynamics.preisachBranchLp_empty`, `PaperLib.Dynamics.preisachBranch_unit_of_nonpos`,
  `PaperLib.Dynamics.preisachBranch_unit_of_one_le`,
  `PaperLib.Dynamics.preisachBranchLp_eq_preisachBranch`,
  `PaperLib.Dynamics.preisachBranch_eq_stateIntegral_self`,
  `PaperLib.Dynamics.isPreisachState_relayBranch`.
* `PaperLib.Dynamics.relayEval_eq_relayBranch_of_monotoneOn`,
  `PaperLib.Dynamics.relayEval_eq_relayBranch_of_antitoneOn`,
  `PaperLib.Dynamics.preisachState_eq_relayBranch_of_monotoneOn`,
  `PaperLib.Dynamics.preisachState_eq_relayBranch_of_antitoneOn`,
  `PaperLib.Dynamics.preisachOutput_eq_preisachBranch_of_monotoneOn`,
  `PaperLib.Dynamics.preisachOutput_eq_preisachBranch_of_antitoneOn`,
  `PaperLib.Dynamics.preisachOutputLp_eq_preisachBranchLp_of_monotoneOn`,
  `PaperLib.Dynamics.preisachOutputLp_eq_preisachBranchLp_of_antitoneOn`.
* `PaperLib.Dynamics.preisachBranch_mono`, `PaperLib.Dynamics.preisachBranch_strictMonoOn_unit`,
  `PaperLib.Dynamics.preisachBranchLp_mono`, `PaperLib.Dynamics.preisachBranchLp_strictMonoOn_unit`,
  `PaperLib.Dynamics.preisachBranch_sub_le_densitySup_mul`,
  `PaperLib.Dynamics.preisachBranch_sub_abs_le`, `PaperLib.Dynamics.lipschitzWith_preisachBranch`,
  `PaperLib.Dynamics.continuous_preisachBranch`, `PaperLib.Dynamics.preisachBranchLp_sub_abs_le`,
  `PaperLib.Dynamics.lipschitzWith_preisachBranchLp`,
  `PaperLib.Dynamics.preisachBranch_uniformUnitDensity_zero`.
* `PaperLib.Dynamics.relayBranch_upward_turn`, `PaperLib.Dynamics.relayBranch_downward_turn`,
  `PaperLib.Dynamics.preisachBranch_upward_turn`, `PaperLib.Dynamics.preisachBranch_downward_turn`.
-/

public section

open Filter MeasureTheory Set Topology

namespace PaperLib.Dynamics

/-! ### 1. Monotone Relay Branches and Preisach Branch Maps -/

section BranchDefs

/-- **Monotone relay branch** $\mathcal{B}_{\alpha_1,\alpha_2}(r_0, w)$: returns `1` for
`α₂ ≤ w`, `0` for `w ≤ α₁`, and preserves `r₀` for `α₁ < w < α₂`. -/
@[expose] noncomputable def relayBranch (α₁ α₂ r₀ w : ℝ) : ℝ :=
  if α₂ ≤ w then 1 else if w ≤ α₁ then 0 else r₀

/-- Defining equality for `PaperLib.Dynamics.relayBranch`. -/
theorem relayBranch_def (α₁ α₂ r₀ w : ℝ) :
    relayBranch α₁ α₂ r₀ w = if α₂ ≤ w then 1 else if w ≤ α₁ then 0 else r₀ := rfl

/-- Evaluation of `relayBranch` at or above the upper threshold `α₂`. -/
@[simp]
theorem relayBranch_of_le_upper {α₁ α₂ r₀ w : ℝ} (hw : α₂ ≤ w) :
    relayBranch α₁ α₂ r₀ w = 1 := by
  simp [relayBranch_def, hw]

/-- Evaluation of `relayBranch` at or below the lower threshold `α₁` (when `α₁ < α₂`). -/
@[simp]
theorem relayBranch_of_le_lower {α₁ α₂ r₀ w : ℝ} (hα : α₁ < α₂) (hw : w ≤ α₁) :
    relayBranch α₁ α₂ r₀ w = 0 := by
  simp [relayBranch_def, (hw.trans_lt hα).not_ge, hw]

/-- Evaluation of `relayBranch` strictly inside `(α₁, α₂)`. -/
@[simp]
theorem relayBranch_of_mem_Ioo {α₁ α₂ r₀ w : ℝ} (hw : w ∈ Ioo α₁ α₂) :
    relayBranch α₁ α₂ r₀ w = r₀ := by
  simp [relayBranch_def, hw.2.not_ge, hw.1.not_ge]

/-- If `r₀ ∈ {0, 1}`, then `relayBranch α₁ α₂ r₀ w ∈ {0, 1}`. -/
theorem relayBranch_zero_or_one {α₁ α₂ r₀ w : ℝ} (hr₀ : r₀ = 0 ∨ r₀ = 1) :
    relayBranch α₁ α₂ r₀ w = 0 ∨ relayBranch α₁ α₂ r₀ w = 1 := by
  rw [relayBranch_def]
  split_ifs <;> simp [hr₀]

/-- If `r₀ ∈ [0, 1]`, then `relayBranch α₁ α₂ r₀ w ∈ [0, 1]`. -/
theorem relayBranch_mem_Icc {α₁ α₂ r₀ w : ℝ} (hr₀ : r₀ ∈ Icc (0 : ℝ) 1) :
    relayBranch α₁ α₂ r₀ w ∈ Icc (0 : ℝ) 1 := by
  rw [relayBranch_def]
  split_ifs
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨le_rfl, zero_le_one⟩
  · exact hr₀

/-- Updating by `relayBranch α₁ α₂ r₀ w` always yields a compatible relay state at `w` when
`α₁ < α₂` and `r₀ ∈ {0, 1}`. -/
theorem isRelayCompatible_relayBranch {α₁ α₂ r₀ w : ℝ} (hα : α₁ < α₂)
    (hr₀ : r₀ = 0 ∨ r₀ = 1) :
    IsRelayCompatible α₁ α₂ w (relayBranch α₁ α₂ r₀ w) :=
  ⟨relayBranch_zero_or_one hr₀, fun hw ↦ relayBranch_of_le_lower hα hw,
    fun hw ↦ relayBranch_of_le_upper hw⟩

/-- Compatibility at `u₀` fixes `relayBranch α₁ α₂ r₀ u₀ = r₀`. -/
theorem relayBranch_eq_self {α₁ α₂ r₀ u₀ : ℝ} (hc : IsRelayCompatible α₁ α₂ u₀ r₀) :
    relayBranch α₁ α₂ r₀ u₀ = r₀ := by
  rw [relayBranch_def]
  split_ifs with h1 h2
  · exact (hc.eq_one_of_le h1).symm
  · exact (hc.eq_zero_of_le h2).symm
  · rfl

/-- Monotonicity of `relayBranch` in the target value `w` when `r₀ ∈ [0, 1]`. -/
theorem relayBranch_mono_input {α₁ α₂ r₀ w₁ w₂ : ℝ} (hr₀ : r₀ ∈ Icc (0 : ℝ) 1)
    (hw : w₁ ≤ w₂) :
    relayBranch α₁ α₂ r₀ w₁ ≤ relayBranch α₁ α₂ r₀ w₂ := by
  rw [relayBranch_def, relayBranch_def]
  split_ifs with h1 h2 h3 h4 h5
  · exact le_rfl
  · linarith
  · linarith
  · exact zero_le_one
  · exact le_rfl
  · exact hr₀.1
  · exact hr₀.2
  · linarith
  · exact le_rfl

/-- Monotonicity of `relayBranch` in the initial relay state `r₀`. -/
theorem relayBranch_mono_state {α₁ α₂ r₀ r₁ w : ℝ} (hr : r₀ ≤ r₁) :
    relayBranch α₁ α₂ r₀ w ≤ relayBranch α₁ α₂ r₁ w := by
  rw [relayBranch_def, relayBranch_def]
  split_ifs <;> linarith [hr]

/-- Pointwise distance between two relay branches is bounded by `|r₀ - r₁|`. -/
theorem abs_relayBranch_sub_le {α₁ α₂ r₀ r₁ w : ℝ} :
    |relayBranch α₁ α₂ r₀ w - relayBranch α₁ α₂ r₁ w| ≤ |r₀ - r₁| := by
  rw [relayBranch_def, relayBranch_def]
  split_ifs <;> simp

/-- Borel measurability of `α ↦ relayBranch α.1 α.2 (r₀ α) w` for measurable `r₀`. -/
theorem measurable_relayBranch {r₀ : ℝ × ℝ → ℝ} (hr₀ : Measurable r₀) (w : ℝ) :
    Measurable fun α : ℝ × ℝ ↦ relayBranch α.1 α.2 (r₀ α) w := by
  let s₁ : Set (ℝ × ℝ) := {α | α.2 ≤ w}
  let s₂ : Set (ℝ × ℝ) := {α | w ≤ α.1}
  have hs₁ : MeasurableSet s₁ := (isClosed_le continuous_snd continuous_const).measurableSet
  have hs₂ : MeasurableSet s₂ := (isClosed_le continuous_const continuous_fst).measurableSet
  change Measurable (fun α ↦ if α ∈ s₁ then (1 : ℝ) else if α ∈ s₂ then 0 else r₀ α)
  exact Measurable.ite hs₁ measurable_const (Measurable.ite hs₂ measurable_const hr₀)

/-- Identification of `relayBranch` with `relayEval` at `t = 0` on the constant input `w`
when `α₁ < α₂`. -/
theorem relayBranch_eq_relayEval_const {α₁ α₂ r₀ w : ℝ} (hα : α₁ < α₂) :
    relayBranch α₁ α₂ r₀ w = relayEval α₁ α₂ r₀ (fun _ ↦ w) 0 := by
  rw [relayBranch_def]
  split_ifs with h1 h2
  · exact (relayEval_eq_one_of_le hα le_rfl h1).symm
  · exact (relayEval_eq_zero_of_le le_rfl h2).symm
  · push Not at h1 h2
    refine (relayEval_of_not_reset ?_ ?_).symm
    · rintro ⟨_, _, hle, _⟩; exact (hlt_of_not_le h2 hle)
    · rintro ⟨_, _, hge, _⟩; exact (hlt_of_not_le h1 hge)
where
  hlt_of_not_le {a b : ℝ} (h : a < b) (hle : b ≤ a) : False := not_le_of_gt h hle

/-- **Preisach branch map** generated by state `r₀ : ℝ × ℝ → ℝ` on domain `P` with weight `q`. -/
@[expose] noncomputable def preisachBranch (P : Set (ℝ × ℝ)) (q r₀ : ℝ × ℝ → ℝ) (w : ℝ) : ℝ :=
  ∫ α in P, q α * relayBranch α.1 α.2 (r₀ α) w

/-- Defining equality for `PaperLib.Dynamics.preisachBranch`. -/
theorem preisachBranch_def (P : Set (ℝ × ℝ)) (q r₀ : ℝ × ℝ → ℝ) (w : ℝ) :
    preisachBranch P q r₀ w = ∫ α in P, q α * relayBranch α.1 α.2 (r₀ α) w := rfl

/-- **`L¹(P)` Preisach branch map** generated by `r₀ ∈ L¹(P)` on domain `P` with weight `q`. -/
@[expose] noncomputable def preisachBranchLp (P : Set (ℝ × ℝ)) (q : ℝ × ℝ → ℝ)
    (r₀ : MeasureTheory.Lp ℝ 1 (volume.restrict P)) (w : ℝ) : ℝ :=
  ∫ α in P, q α * relayBranch α.1 α.2 (r₀ α) w

/-- Defining equality for `PaperLib.Dynamics.preisachBranchLp`. -/
theorem preisachBranchLp_def (P : Set (ℝ × ℝ)) (q : ℝ × ℝ → ℝ)
    (r₀ : MeasureTheory.Lp ℝ 1 (volume.restrict P)) (w : ℝ) :
    preisachBranchLp P q r₀ w = ∫ α in P, q α * relayBranch α.1 α.2 (r₀ α) w := rfl

/-- Integrability of `α ↦ q α * relayBranch α.1 α.2 (r₀ α) w` on `P`. -/
theorem integrableOn_mul_relayBranch {P : Set (ℝ × ℝ)} {q r₀ : ℝ × ℝ → ℝ}
    (hq : IsPreisachDensity P q) (hr₀ : Measurable r₀) (hb : ∀ α ∈ P, r₀ α ∈ Icc (0 : ℝ) 1)
    (w : ℝ) :
    IntegrableOn (fun α ↦ q α * relayBranch α.1 α.2 (r₀ α) w) P volume := by
  refine Integrable.mono hq.integrableOn
    (hq.measurable.mul (measurable_relayBranch hr₀ w)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem hq.measurableSet] with α hα
  have hmem := relayBranch_mem_Icc (α₁ := α.1) (α₂ := α.2) (w := w) (hb α hα)
  have hqnn : 0 ≤ q α := hq.nonneg hα
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hqnn, Real.norm_eq_abs, abs_of_nonneg hqnn,
    abs_of_nonneg hmem.1]
  exact mul_le_of_le_one_right hqnn hmem.2

/-- Nonnegativity of `preisachBranch` for admissible densities and `[0, 1]`-valued states. -/
theorem preisachBranch_nonneg {P : Set (ℝ × ℝ)} {q r₀ : ℝ × ℝ → ℝ}
    (hq : IsPreisachDensity P q) (hb : ∀ α ∈ P, r₀ α ∈ Icc (0 : ℝ) 1) (w : ℝ) :
    0 ≤ preisachBranch P q r₀ w := by
  refine setIntegral_nonneg hq.measurableSet fun α hα ↦ ?_
  exact mul_nonneg (hq.nonneg hα) (relayBranch_mem_Icc (hb α hα)).1

/-- Upper bound `preisachBranch ≤ 1` for admissible densities and `[0, 1]`-valued states. -/
theorem preisachBranch_le_one {P : Set (ℝ × ℝ)} {q r₀ : ℝ × ℝ → ℝ}
    (hq : IsPreisachDensity P q) (hb : ∀ α ∈ P, r₀ α ∈ Icc (0 : ℝ) 1) (w : ℝ) :
    preisachBranch P q r₀ w ≤ 1 := by
  by_cases hint : IntegrableOn (fun α ↦ q α * relayBranch α.1 α.2 (r₀ α) w) P volume
  · rw [preisachBranch_def, ← hq.integral_eq_one]
    refine setIntegral_mono_on hint hq.integrableOn hq.measurableSet fun α hα ↦ ?_
    exact mul_le_of_le_one_right (hq.nonneg hα) (relayBranch_mem_Icc (hb α hα)).2
  · rw [preisachBranch_def, MeasureTheory.integral_undef hint]
    exact zero_le_one

/-- On an empty domain, `preisachBranch` vanishes identically. -/
@[simp]
theorem preisachBranch_empty (q r₀ : ℝ × ℝ → ℝ) (w : ℝ) :
    preisachBranch ∅ q r₀ w = 0 := by
  simp [preisachBranch_def]

/-- On an empty domain, `preisachBranchLp` vanishes identically. -/
@[simp]
theorem preisachBranchLp_empty (q : ℝ × ℝ → ℝ)
    (r₀ : MeasureTheory.Lp ℝ 1 (volume.restrict (∅ : Set (ℝ × ℝ)))) (w : ℝ) :
    preisachBranchLp ∅ q r₀ w = 0 := by
  simp [preisachBranchLp_def]

/-- On `unitPreisachDomain`, `preisachBranch` vanishes identically for `w ≤ 0`. -/
@[simp]
theorem preisachBranch_unit_of_nonpos {q r₀ : ℝ × ℝ → ℝ} {w : ℝ} (hw : w ≤ 0) :
    preisachBranch unitPreisachDomain q r₀ w = 0 := by
  rw [preisachBranch_def]
  refine setIntegral_eq_zero_of_forall_eq_zero fun α hα ↦ ?_
  rw [relayBranch_of_le_lower hα.2.1 (hw.trans hα.1), mul_zero]

/-- On `unitPreisachDomain`, `preisachBranch` equals `1` identically for `1 ≤ w`. -/
theorem preisachBranch_unit_of_one_le {q r₀ : ℝ × ℝ → ℝ}
    (hq : IsPreisachDensity unitPreisachDomain q) {w : ℝ} (hw : 1 ≤ w) :
    preisachBranch unitPreisachDomain q r₀ w = 1 := by
  rw [preisachBranch_def, ← hq.integral_eq_one]
  refine setIntegral_congr_fun measurableSet_unitPreisachDomain fun α hα ↦ ?_
  rw [relayBranch_of_le_upper (hα.2.2.trans hw), mul_one]

/-- Identification of `preisachBranchLp` on `hr₀.toLp hP` with `preisachBranch`. -/
theorem preisachBranchLp_eq_preisachBranch {P : Set (ℝ × ℝ)} (hP : MeasurableSet P)
    [IsFiniteMeasure (volume.restrict P)] (q : ℝ × ℝ → ℝ) {r₀ : ℝ × ℝ → ℝ} {u₀ : ℝ}
    (hr₀ : IsPreisachState P u₀ r₀) (w : ℝ) :
    preisachBranchLp P q (hr₀.toLp hP) w = preisachBranch P q r₀ w := by
  refine integral_congr_ae ?_
  filter_upwards [hr₀.coeFn_toLp hP] with α heq
  rw [heq]

/-- At the compatible value `u₀`, `preisachBranch P q r₀ u₀` agrees with the initial weighted
integral `∫ α in P, q α * r₀ α`. -/
theorem preisachBranch_eq_stateIntegral_self {P : Set (ℝ × ℝ)} (hP : MeasurableSet P)
    (q : ℝ × ℝ → ℝ) {r₀ : ℝ × ℝ → ℝ} {u₀ : ℝ} (hr₀ : IsPreisachState P u₀ r₀) :
    preisachBranch P q r₀ u₀ = ∫ α in P, q α * r₀ α := by
  refine setIntegral_congr_fun hP fun α hα ↦ ?_
  rw [relayBranch_eq_self (hr₀.2 α hα)]

/-- Updating a pointwise `IsPreisachState` along a branch yields an `IsPreisachState` at `w`. -/
theorem isPreisachState_relayBranch {P : Set (ℝ × ℝ)} (hP_lt : ∀ α ∈ P, α.1 < α.2)
    {r₀ : ℝ × ℝ → ℝ} {u₀ : ℝ} (hr₀ : IsPreisachState P u₀ r₀) (w : ℝ) :
    IsPreisachState P w (fun α ↦ relayBranch α.1 α.2 (r₀ α) w) :=
  ⟨measurable_relayBranch hr₀.1 w,
    fun α hα ↦ isRelayCompatible_relayBranch (hP_lt α hα) (hr₀.2 α hα).zero_or_one⟩

end BranchDefs

/-! ### 2. Monotone-Input Realization, Strict Monotonicity, Lipschitz Continuity, and Benchmark -/

section BranchProperties

/-- **Monotone-input realization** (nondecreasing case): along a nondecreasing input on `[0, t]`
starting from a compatible state, `relayEval` equals `relayBranch`. -/
theorem relayEval_eq_relayBranch_of_monotoneOn {α₁ α₂ r₀ t : ℝ} {u : ℝ → ℝ}
    (hα : α₁ < α₂) (ht : 0 ≤ t) (hc : IsRelayCompatible α₁ α₂ (u 0) r₀)
    (hu_mono : MonotoneOn u (Icc 0 t)) :
    relayEval α₁ α₂ r₀ u t = relayBranch α₁ α₂ r₀ (u t) := by
  by_cases hup : α₂ ≤ u t
  · rw [relayEval_eq_one_of_le hα ht hup, relayBranch_of_le_upper hup]
  · push Not at hup
    by_cases hlow : u t ≤ α₁
    · rw [relayEval_eq_zero_of_le ht hlow, relayBranch_of_le_lower hα hlow]
    · push Not at hlow
      rw [relayBranch_of_mem_Ioo ⟨hlow, hup⟩]
      have hnot1 : ¬ relayResetOne α₁ α₂ u t := by
        rintro ⟨t₁, ht₁, hu₁, _⟩
        have hle : u t₁ ≤ u t := hu_mono ht₁ ⟨ht, le_rfl⟩ ht₁.2
        linarith
      by_cases h0 : u 0 ≤ α₁
      · rw [hc.eq_zero_of_le h0]
        refine relayEval_of_resetZero ⟨0, ⟨le_rfl, ht⟩, h0, fun τ hτ ↦ ?_⟩
        exact (hu_mono ⟨hτ.1.le, hτ.2⟩ ⟨ht, le_rfl⟩ hτ.2).trans_lt hup
      · push Not at h0
        refine relayEval_of_not_reset ?_ hnot1
        rintro ⟨t₁, ht₁, hu₁, _⟩
        have hge : u 0 ≤ u t₁ := hu_mono ⟨le_rfl, ht⟩ ht₁ ht₁.1
        linarith

/-- **Monotone-input realization** (nonincreasing case): along a nonincreasing input on `[0, t]`
starting from a compatible state, `relayEval` equals `relayBranch`. -/
theorem relayEval_eq_relayBranch_of_antitoneOn {α₁ α₂ r₀ t : ℝ} {u : ℝ → ℝ}
    (hα : α₁ < α₂) (ht : 0 ≤ t) (hc : IsRelayCompatible α₁ α₂ (u 0) r₀)
    (hu_anti : AntitoneOn u (Icc 0 t)) :
    relayEval α₁ α₂ r₀ u t = relayBranch α₁ α₂ r₀ (u t) := by
  by_cases hup : α₂ ≤ u t
  · rw [relayEval_eq_one_of_le hα ht hup, relayBranch_of_le_upper hup]
  · push Not at hup
    by_cases hlow : u t ≤ α₁
    · rw [relayEval_eq_zero_of_le ht hlow, relayBranch_of_le_lower hα hlow]
    · push Not at hlow
      rw [relayBranch_of_mem_Ioo ⟨hlow, hup⟩]
      have hnot0 : ¬ relayResetZero α₁ α₂ u t := by
        rintro ⟨t₁, ht₁, hu₁, _⟩
        have hge : u t ≤ u t₁ := hu_anti ht₁ ⟨ht, le_rfl⟩ ht₁.2
        linarith
      by_cases h0 : α₂ ≤ u 0
      · rw [hc.eq_one_of_le h0]
        refine relayEval_of_resetOne hα ⟨0, ⟨le_rfl, ht⟩, h0, fun τ hτ ↦ ?_⟩
        exact hlow.trans_le (hu_anti ⟨hτ.1.le, hτ.2⟩ ⟨ht, le_rfl⟩ hτ.2)
      · push Not at h0
        refine relayEval_of_not_reset hnot0 ?_
        rintro ⟨t₁, ht₁, hu₁, _⟩
        have hle : u t₁ ≤ u 0 := hu_anti ⟨le_rfl, ht⟩ ht₁ ht₁.1
        linarith

/-- State-level monotone realization (nondecreasing case) for `preisachState`. -/
theorem preisachState_eq_relayBranch_of_monotoneOn {P : Set (ℝ × ℝ)}
    (hP_lt : ∀ α ∈ P, α.1 < α.2) {r₀ : ℝ × ℝ → ℝ} {u : ℝ → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hr₀ : IsPreisachState P (u 0) r₀) (hu_mono : MonotoneOn u (Icc 0 t)) :
    preisachState P r₀ u t = P.indicator (fun α ↦ relayBranch α.1 α.2 (r₀ α) (u t)) := by
  ext α
  by_cases hα : α ∈ P
  · simp only [preisachState_eq_relayEval hα, indicator_of_mem hα]
    exact relayEval_eq_relayBranch_of_monotoneOn (hP_lt α hα) ht (hr₀.2 α hα) hu_mono
  · simp [hα]

/-- State-level monotone realization (nonincreasing case) for `preisachState`. -/
theorem preisachState_eq_relayBranch_of_antitoneOn {P : Set (ℝ × ℝ)}
    (hP_lt : ∀ α ∈ P, α.1 < α.2) {r₀ : ℝ × ℝ → ℝ} {u : ℝ → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hr₀ : IsPreisachState P (u 0) r₀) (hu_anti : AntitoneOn u (Icc 0 t)) :
    preisachState P r₀ u t = P.indicator (fun α ↦ relayBranch α.1 α.2 (r₀ α) (u t)) := by
  ext α
  by_cases hα : α ∈ P
  · simp only [preisachState_eq_relayEval hα, indicator_of_mem hα]
    exact relayEval_eq_relayBranch_of_antitoneOn (hP_lt α hα) ht (hr₀.2 α hα) hu_anti
  · simp [hα]

/-- Output-level monotone realization (nondecreasing case) for `preisachOutput`. -/
theorem preisachOutput_eq_preisachBranch_of_monotoneOn {P : Set (ℝ × ℝ)} (hP : MeasurableSet P)
    (hP_lt : ∀ α ∈ P, α.1 < α.2) (q : ℝ × ℝ → ℝ) {r₀ : ℝ × ℝ → ℝ} {u : ℝ → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hr₀ : IsPreisachState P (u 0) r₀) (hu_mono : MonotoneOn u (Icc 0 t)) :
    preisachOutput P q r₀ u t = preisachBranch P q r₀ (u t) := by
  refine setIntegral_congr_fun hP fun α hα ↦ ?_
  rw [relayEval_eq_relayBranch_of_monotoneOn (hP_lt α hα) ht (hr₀.2 α hα) hu_mono]

/-- Output-level monotone realization (nonincreasing case) for `preisachOutput`. -/
theorem preisachOutput_eq_preisachBranch_of_antitoneOn {P : Set (ℝ × ℝ)} (hP : MeasurableSet P)
    (hP_lt : ∀ α ∈ P, α.1 < α.2) (q : ℝ × ℝ → ℝ) {r₀ : ℝ × ℝ → ℝ} {u : ℝ → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hr₀ : IsPreisachState P (u 0) r₀) (hu_anti : AntitoneOn u (Icc 0 t)) :
    preisachOutput P q r₀ u t = preisachBranch P q r₀ (u t) := by
  refine setIntegral_congr_fun hP fun α hα ↦ ?_
  rw [relayEval_eq_relayBranch_of_antitoneOn (hP_lt α hα) ht (hr₀.2 α hα) hu_anti]

/-- `L¹(P)` output-level monotone realization (nondecreasing case) for `preisachOutputLp`. -/
theorem preisachOutputLp_eq_preisachBranchLp_of_monotoneOn {P : Set (ℝ × ℝ)}
    (hP : MeasurableSet P) (hP_lt : ∀ α ∈ P, α.1 < α.2) (q : ℝ × ℝ → ℝ)
    {r₀ : MeasureTheory.Lp ℝ 1 (volume.restrict P)} {u : ℝ → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hr₀ : IsPreisachStateLp P (u 0) r₀) (hu_mono : MonotoneOn u (Icc 0 t)) :
    preisachOutputLp P q r₀ u t = preisachBranchLp P q r₀ (u t) := by
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem hP, hr₀] with α hα hc
  rw [relayEval_eq_relayBranch_of_monotoneOn (hP_lt α hα) ht hc hu_mono]

/-- `L¹(P)` output-level monotone realization (nonincreasing case) for `preisachOutputLp`. -/
theorem preisachOutputLp_eq_preisachBranchLp_of_antitoneOn {P : Set (ℝ × ℝ)}
    (hP : MeasurableSet P) (hP_lt : ∀ α ∈ P, α.1 < α.2) (q : ℝ × ℝ → ℝ)
    {r₀ : MeasureTheory.Lp ℝ 1 (volume.restrict P)} {u : ℝ → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hr₀ : IsPreisachStateLp P (u 0) r₀) (hu_anti : AntitoneOn u (Icc 0 t)) :
    preisachOutputLp P q r₀ u t = preisachBranchLp P q r₀ (u t) := by
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem hP, hr₀] with α hα hc
  rw [relayEval_eq_relayBranch_of_antitoneOn (hP_lt α hα) ht hc hu_anti]

/-- Monotonicity of `preisachBranch P q r₀` across `ℝ`. -/
theorem preisachBranch_mono {P : Set (ℝ × ℝ)} {q r₀ : ℝ × ℝ → ℝ}
    (hq : IsPreisachDensity P q) (hr₀ : Measurable r₀) (hb : ∀ α ∈ P, r₀ α ∈ Icc (0 : ℝ) 1) :
    Monotone (preisachBranch P q r₀) := by
  intro w₁ w₂ hw
  refine setIntegral_mono_on (integrableOn_mul_relayBranch hq hr₀ hb w₁)
    (integrableOn_mul_relayBranch hq hr₀ hb w₂) hq.measurableSet fun α hα ↦ ?_
  exact mul_le_mul_of_nonneg_left (relayBranch_mono_input (hb α hα) hw) (hq.nonneg hα)

/-- **Strict monotonicity on `[0, 1]`** for `preisachBranch` on `unitPreisachDomain`. -/
theorem preisachBranch_strictMonoOn_unit {q r₀ : ℝ × ℝ → ℝ}
    (hq : IsPreisachDensity unitPreisachDomain q) (hr₀ : Measurable r₀)
    (hb : ∀ α ∈ unitPreisachDomain, r₀ α ∈ Icc (0 : ℝ) 1) :
    StrictMonoOn (preisachBranch unitPreisachDomain q r₀) (Icc (0 : ℝ) 1) := by
  intro w₁ hw₁ w₂ hw₂ hlt
  let m : ℝ := (w₁ + w₂) / 2
  let K : Set (ℝ × ℝ) := Ioo w₁ m ×ˢ Ioo m w₂
  have hK_meas : MeasurableSet K := measurableSet_Ioo.prod measurableSet_Ioo
  have hK_sub : K ⊆ unitPreisachDomain := fun α hα ↦ by
    have hα1 : w₁ < α.1 ∧ α.1 < m := hα.1
    have hα2 : m < α.2 ∧ α.2 < w₂ := hα.2
    exact ⟨hw₁.1.trans hα1.1.le, hα1.2.trans hα2.1, hα2.2.le.trans hw₂.2⟩
  let g₁ : ℝ × ℝ → ℝ := fun α ↦ q α * relayBranch α.1 α.2 (r₀ α) w₁
  let g₂ : ℝ × ℝ → ℝ := fun α ↦ q α * relayBranch α.1 α.2 (r₀ α) w₂
  have hg₁ := integrableOn_mul_relayBranch hq hr₀ hb w₁
  have hg₂ := integrableOn_mul_relayBranch hq hr₀ hb w₂
  have hK_int : IntegrableOn q K volume := hq.integrableOn.mono_set hK_sub
  have hpos_K : 0 < ∫ α in K, q α := by
    have hK_vol : 0 < volume K := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
      exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by dsimp [m]; linarith)).ne'
        (ENNReal.ofReal_pos.mpr (by dsimp [m]; linarith)).ne'
    have hnonneg : 0 ≤ᵐ[volume.restrict K] q := by
      filter_upwards [ae_restrict_mem hK_meas] with α hα
      exact hq.nonneg (hK_sub hα)
    refine lt_of_le_of_ne (setIntegral_nonneg hK_meas fun α hα ↦ hq.nonneg (hK_sub hα)) ?_
    intro hzero
    have hae_zero : q =ᵐ[volume.restrict K] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hnonneg hK_int).mp hzero.symm
    have hnull : volume.restrict K {α | q α ≠ 0} = 0 := ae_iff.mp hae_zero
    have hsub : K ⊆ {α | q α ≠ 0} := fun α hα ↦ (hq.pos (hK_sub hα)).ne'
    have hvol0 : volume K = 0 := by
      have hle : volume.restrict K K ≤ volume.restrict K {α | q α ≠ 0} := measure_mono hsub
      rw [Measure.restrict_apply hK_meas, inter_self, hnull] at hle
      exact le_antisymm hle bot_le
    exact hK_vol.ne' hvol0
  have hK_ind_int : IntegrableOn (K.indicator q) unitPreisachDomain volume :=
    hq.integrableOn.indicator hK_meas
  have hsub_ge : ∫ α in K, q α ≤ ∫ α in unitPreisachDomain, (g₂ α - g₁ α) := by
    calc ∫ α in K, q α
        = ∫ α, K.indicator q α := (integral_indicator hK_meas).symm
      _ = ∫ α in unitPreisachDomain, K.indicator q α := by
          rw [← integral_indicator measurableSet_unitPreisachDomain, indicator_indicator,
            inter_eq_right.mpr hK_sub]
      _ ≤ ∫ α in unitPreisachDomain, (g₂ α - g₁ α) := by
          refine setIntegral_mono_on hK_ind_int (hg₂.sub hg₁)
            measurableSet_unitPreisachDomain fun α hα ↦ ?_
          have hbranch_le : relayBranch α.1 α.2 (r₀ α) w₁ ≤ relayBranch α.1 α.2 (r₀ α) w₂ :=
            relayBranch_mono_input (hb α hα) hlt.le
          by_cases hmem : α ∈ K
          · rw [indicator_of_mem hmem]
            have h0 : relayBranch α.1 α.2 (r₀ α) w₁ = 0 :=
              relayBranch_of_le_lower hα.2.1 hmem.1.1.le
            have h1 : relayBranch α.1 α.2 (r₀ α) w₂ = 1 :=
              relayBranch_of_le_upper hmem.2.2.le
            dsimp [g₁, g₂]
            rw [h0, h1]
            linarith
          · rw [indicator_of_notMem hmem]
            exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left hbranch_le (hq.nonneg hα))
  have hdiff_eq : preisachBranch unitPreisachDomain q r₀ w₂ -
      preisachBranch unitPreisachDomain q r₀ w₁ =
      ∫ α in unitPreisachDomain, (g₂ α - g₁ α) := by
    rw [preisachBranch_def, preisachBranch_def, ← integral_sub hg₂ hg₁]
  linarith

private theorem exists_measurable_Icc_eq_preisachBranchLp {P : Set (ℝ × ℝ)} (q : ℝ × ℝ → ℝ)
    {r₀ : MeasureTheory.Lp ℝ 1 (volume.restrict P)}
    (hb : ∀ᵐ α ∂(volume.restrict P), r₀ α ∈ Icc (0 : ℝ) 1) :
    ∃ c : ℝ × ℝ → ℝ, Measurable c ∧ (∀ α ∈ P, c α ∈ Icc (0 : ℝ) 1) ∧
      ∀ w, preisachBranchLp P q r₀ w = preisachBranch P q c w := by
  let g : ℝ × ℝ → ℝ := (Lp.aestronglyMeasurable r₀).mk r₀
  have hg_ae : (r₀ : ℝ × ℝ → ℝ) =ᵐ[volume.restrict P] g := (Lp.aestronglyMeasurable r₀).ae_eq_mk
  let c : ℝ × ℝ → ℝ := fun α ↦ max 0 (min 1 (g α))
  have hc_m : Measurable c :=
    measurable_const.max
      (measurable_const.min (Lp.aestronglyMeasurable r₀).stronglyMeasurable_mk.measurable)
  have hc_b : ∀ α ∈ P, c α ∈ Icc (0 : ℝ) 1 := fun α _ ↦
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hc_ae : (r₀ : ℝ × ℝ → ℝ) =ᵐ[volume.restrict P] c := by
    filter_upwards [hb, hg_ae] with α hmem hmk
    have hm : g α ∈ Icc (0 : ℝ) 1 := hmk ▸ hmem
    dsimp [c]
    rw [hmk, min_eq_right hm.2, max_eq_right hm.1]
  refine ⟨c, hc_m, hc_b, fun w ↦ ?_⟩
  refine integral_congr_ae ?_
  filter_upwards [hc_ae] with α hα
  rw [hα]

/-- Monotonicity of `preisachBranchLp` on `P`. -/
theorem preisachBranchLp_mono {P : Set (ℝ × ℝ)} {q : ℝ × ℝ → ℝ}
    (hq : IsPreisachDensity P q) {r₀ : MeasureTheory.Lp ℝ 1 (volume.restrict P)}
    (hb : ∀ᵐ α ∂(volume.restrict P), r₀ α ∈ Icc (0 : ℝ) 1) :
    Monotone (preisachBranchLp P q r₀) := by
  rcases exists_measurable_Icc_eq_preisachBranchLp q hb with ⟨c, hc_m, hc_b, hc_eq⟩
  intro w₁ w₂ hw
  rw [hc_eq w₁, hc_eq w₂]
  exact preisachBranch_mono hq hc_m hc_b hw

/-- Strict monotonicity on `[0, 1]` of `preisachBranchLp` on `unitPreisachDomain`. -/
theorem preisachBranchLp_strictMonoOn_unit {q : ℝ × ℝ → ℝ}
    (hq : IsPreisachDensity unitPreisachDomain q)
    {r₀ : MeasureTheory.Lp ℝ 1 (volume.restrict unitPreisachDomain)}
    (hb : ∀ᵐ α ∂(volume.restrict unitPreisachDomain), r₀ α ∈ Icc (0 : ℝ) 1) :
    StrictMonoOn (preisachBranchLp unitPreisachDomain q r₀) (Icc (0 : ℝ) 1) := by
  rcases exists_measurable_Icc_eq_preisachBranchLp q hb with ⟨c, hc_m, hc_b, hc_eq⟩
  intro w₁ hw₁ w₂ hw₂ hlt
  rw [hc_eq w₁, hc_eq w₂]
  exact preisachBranch_strictMonoOn_unit hq hc_m hc_b hw₁ hw₂ hlt

/-- **Joint state-input Lipschitz bound** for `preisachBranch` on `unitPreisachDomain`. -/
theorem preisachBranch_sub_abs_le {q r₁ r₂ : ℝ × ℝ → ℝ}
    (hq : IsPreisachDensity unitPreisachDomain q) (hr₁ : Measurable r₁) (hr₂ : Measurable r₂)
    (hb₁ : ∀ α ∈ unitPreisachDomain, r₁ α ∈ Icc (0 : ℝ) 1)
    (hb₂ : ∀ α ∈ unitPreisachDomain, r₂ α ∈ Icc (0 : ℝ) 1) (w₁ w₂ : ℝ) :
    |preisachBranch unitPreisachDomain q r₁ w₁ - preisachBranch unitPreisachDomain q r₂ w₂| ≤
      densitySup unitPreisachDomain q *
        ((∫ α in unitPreisachDomain, |r₁ α - r₂ α|) + |w₁ - w₂|) := by
  have heq₁ : preisachBranch unitPreisachDomain q r₁ w₁ =
      preisachOutput unitPreisachDomain q r₁ (fun _ ↦ w₁) 0 := by
    refine setIntegral_congr_fun measurableSet_unitPreisachDomain fun α hα ↦ ?_
    rw [relayBranch_eq_relayEval_const hα.2.1]
  have heq₂ : preisachBranch unitPreisachDomain q r₂ w₂ =
      preisachOutput unitPreisachDomain q r₂ (fun _ ↦ w₂) 0 := by
    refine setIntegral_congr_fun measurableSet_unitPreisachDomain fun α hα ↦ ?_
    rw [relayBranch_eq_relayEval_const hα.2.1]
  rw [heq₁, heq₂]
  exact preisachOutput_sub_abs_le hq le_rfl hr₁ hr₂ hb₁ hb₂ continuousOn_const
    continuousOn_const fun _ _ ↦ le_rfl

/-- **Global `densitySup`-Lipschitz increment bound** for `preisachBranch` on
`unitPreisachDomain`. -/
theorem preisachBranch_sub_le_densitySup_mul {q r₀ : ℝ × ℝ → ℝ}
    (hq : IsPreisachDensity unitPreisachDomain q) (hr₀ : Measurable r₀)
    (hb : ∀ α ∈ unitPreisachDomain, r₀ α ∈ Icc (0 : ℝ) 1) {w₁ w₂ : ℝ} (hw : w₁ ≤ w₂) :
    0 ≤ preisachBranch unitPreisachDomain q r₀ w₂ - preisachBranch unitPreisachDomain q r₀ w₁ ∧
      preisachBranch unitPreisachDomain q r₀ w₂ - preisachBranch unitPreisachDomain q r₀ w₁ ≤
        densitySup unitPreisachDomain q * (w₂ - w₁) := by
  have hmono : 0 ≤ preisachBranch unitPreisachDomain q r₀ w₂ -
      preisachBranch unitPreisachDomain q r₀ w₁ :=
    sub_nonneg.mpr (preisachBranch_mono hq hr₀ hb hw)
  have hlip := preisachBranch_sub_abs_le hq hr₀ hr₀ hb hb w₂ w₁
  have hzero : ∫ α in unitPreisachDomain, |r₀ α - r₀ α| = 0 := by simp
  rw [hzero, zero_add, abs_of_nonneg hmono, abs_of_nonneg (sub_nonneg.mpr hw)] at hlip
  exact ⟨hmono, hlip⟩

/-- `LipschitzWith (densitySup unitPreisachDomain q).toNNReal` witness for `preisachBranch`. -/
theorem lipschitzWith_preisachBranch {q r₀ : ℝ × ℝ → ℝ}
    (hq : IsPreisachDensity unitPreisachDomain q) (hr₀ : Measurable r₀)
    (hb : ∀ α ∈ unitPreisachDomain, r₀ α ∈ Icc (0 : ℝ) 1) :
    LipschitzWith (densitySup unitPreisachDomain q).toNNReal
      (preisachBranch unitPreisachDomain q r₀) := by
  refine LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_
  rw [Real.coe_toNNReal _ hq.densitySup_pos.le, Real.dist_eq, Real.dist_eq]
  have hlip := preisachBranch_sub_abs_le hq hr₀ hr₀ hb hb w₁ w₂
  have hzero : ∫ α in unitPreisachDomain, |r₀ α - r₀ α| = 0 := by simp
  simpa [hzero] using hlip

/-- Continuity of `preisachBranch unitPreisachDomain q r₀`. -/
theorem continuous_preisachBranch {q r₀ : ℝ × ℝ → ℝ}
    (hq : IsPreisachDensity unitPreisachDomain q) (hr₀ : Measurable r₀)
    (hb : ∀ α ∈ unitPreisachDomain, r₀ α ∈ Icc (0 : ℝ) 1) :
    Continuous (preisachBranch unitPreisachDomain q r₀) :=
  (lipschitzWith_preisachBranch hq hr₀ hb).continuous

/-- Joint state-input Lipschitz bound for `preisachBranchLp` on `unitPreisachDomain`. -/
theorem preisachBranchLp_sub_abs_le {q : ℝ × ℝ → ℝ}
    {r₁ r₂ : MeasureTheory.Lp ℝ 1 (volume.restrict unitPreisachDomain)}
    (hq : IsPreisachDensity unitPreisachDomain q)
    (hb₁ : ∀ᵐ α ∂(volume.restrict unitPreisachDomain), r₁ α ∈ Icc (0 : ℝ) 1)
    (hb₂ : ∀ᵐ α ∂(volume.restrict unitPreisachDomain), r₂ α ∈ Icc (0 : ℝ) 1) (w₁ w₂ : ℝ) :
    |preisachBranchLp unitPreisachDomain q r₁ w₁ -
        preisachBranchLp unitPreisachDomain q r₂ w₂| ≤
      densitySup unitPreisachDomain q * (dist r₁ r₂ + |w₁ - w₂|) := by
  have heq₁ : preisachBranchLp unitPreisachDomain q r₁ w₁ =
      preisachOutputLp unitPreisachDomain q r₁ (fun _ ↦ w₁) 0 := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_unitPreisachDomain] with α hα
    rw [relayBranch_eq_relayEval_const hα.2.1]
  have heq₂ : preisachBranchLp unitPreisachDomain q r₂ w₂ =
      preisachOutputLp unitPreisachDomain q r₂ (fun _ ↦ w₂) 0 := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_unitPreisachDomain] with α hα
    rw [relayBranch_eq_relayEval_const hα.2.1]
  rw [heq₁, heq₂]
  exact preisachOutputLp_sub_abs_le hq le_rfl hb₁ hb₂ continuousOn_const
    continuousOn_const fun _ _ ↦ le_rfl

/-- `LipschitzWith` witness for `preisachBranchLp` on `unitPreisachDomain`. -/
theorem lipschitzWith_preisachBranchLp {q : ℝ × ℝ → ℝ}
    (hq : IsPreisachDensity unitPreisachDomain q)
    {r₀ : MeasureTheory.Lp ℝ 1 (volume.restrict unitPreisachDomain)}
    (hb : ∀ᵐ α ∂(volume.restrict unitPreisachDomain), r₀ α ∈ Icc (0 : ℝ) 1) :
    LipschitzWith (densitySup unitPreisachDomain q).toNNReal
      (preisachBranchLp unitPreisachDomain q r₀) := by
  refine LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_
  rw [Real.coe_toNNReal _ hq.densitySup_pos.le, Real.dist_eq, Real.dist_eq]
  simpa using preisachBranchLp_sub_abs_le hq hb hb w₁ w₂

/-- **Uniform-density benchmark**: on `unitPreisachDomain`, `uniformUnitDensity` starting from `0`
yields `preisachBranch unitPreisachDomain uniformUnitDensity (fun _ ↦ 0) w = w ^ 2` for every
`w ∈ [0, 1]`. -/
theorem preisachBranch_uniformUnitDensity_zero {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    preisachBranch unitPreisachDomain uniformUnitDensity (fun _ ↦ 0) w = w ^ 2 := by
  rw [preisachBranch_def]
  let g : ℝ → ℝ → ℝ := fun α₁ α₂ ↦
    unitPreisachDomain.indicator
      (fun α ↦ uniformUnitDensity α * relayBranch α.1 α.2 0 w) (α₁, α₂)
  have hg_eq : Function.uncurry g =
      unitPreisachDomain.indicator
        (fun α ↦ uniformUnitDensity α * relayBranch α.1 α.2 0 w) := by
    ext ⟨α₁, α₂⟩; rfl
  have hint_prod : Integrable (Function.uncurry g) (volume.prod volume) := by
    rw [hg_eq, ← Measure.volume_eq_prod]
    exact (integrable_indicator_iff measurableSet_unitPreisachDomain).mpr
      (integrableOn_mul_relayBranch isPreisachDensity_uniformUnitDensity measurable_const
        (fun _ _ ↦ ⟨le_rfl, zero_le_one⟩) w)
  have hind : (∫ α in unitPreisachDomain, uniformUnitDensity α * relayBranch α.1 α.2 0 w) =
      ∫ α₂ : ℝ, ∫ α₁ : ℝ, g α₁ α₂ := by
    rw [← integral_indicator measurableSet_unitPreisachDomain, Measure.volume_eq_prod, ← hg_eq]
    exact integral_prod_symm _ hint_prod
  rw [hind]
  have hinner : ∀ α₂ : ℝ, (∫ α₁ : ℝ, g α₁ α₂) = (Icc 0 w).indicator (fun x ↦ 2 * x) α₂ := by
    intro α₂
    by_cases hα₂ : α₂ ∈ Icc 0 w
    · rw [indicator_of_mem hα₂]
      have hset : (fun α₁ ↦ g α₁ α₂) = (Ico 0 α₂).indicator (fun _ ↦ 2) := by
        ext α₁
        dsimp [g]
        by_cases hmem : (α₁, α₂) ∈ unitPreisachDomain
        · rw [indicator_of_mem hmem, uniformUnitDensity_def]
          have hmem_ico : α₁ ∈ Ico 0 α₂ := ⟨hmem.1, hmem.2.1⟩
          rw [indicator_of_mem hmem_ico, relayBranch_of_le_upper (hα₂.2)]
          norm_num
        · rw [indicator_of_notMem hmem]
          by_cases hmem_ico : α₁ ∈ Ico 0 α₂
          · exfalso; exact hmem ⟨hmem_ico.1, hmem_ico.2, hα₂.2.trans hw.2⟩
          · rw [indicator_of_notMem hmem_ico]
      rw [hset, integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul,
        measureReal_def, Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal hα₂.1]
      ring
    · rw [indicator_of_notMem hα₂]
      have hzero : (fun α₁ ↦ g α₁ α₂) = 0 := by
        ext α₁
        dsimp [g]
        by_cases hmem : (α₁, α₂) ∈ unitPreisachDomain
        · rw [indicator_of_mem hmem]
          have hnot_upper : ¬ (α₂ ≤ w) := fun hle ↦
            hα₂ ⟨hmem.1.trans hmem.2.1.le, hle⟩
          rw [relayBranch_def]
          split_ifs with hup hlow
          · exact (hnot_upper hup).elim
          · simp
          · simp
        · exact indicator_of_notMem hmem _
      simp [hzero]
  simp_rw [hinner, integral_indicator measurableSet_Icc]
  rw [setIntegral_congr_set Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le hw.1]
  have hmul : ∫ x in (0 : ℝ)..w, (2 : ℝ) * x = (2 : ℝ) * ∫ x in (0 : ℝ)..w, x :=
    intervalIntegral.integral_const_mul 2 _
  rw [hmul, integral_id]
  ring

end BranchProperties

/-! ### 3. Directional Turning-Point Updates -/

section DirectionalUpdates

/-- **Pointwise upward-turn ordering**: if `α₁ < α₂`, `r₀ ∈ [0, 1]`, and `w ≤ w_*`, then
updating `r₀` at `w_*` sits between `relayBranch α₁ α₂ r₀ w` and `relayBranch α₁ α₂ r₀ w_*`. -/
theorem relayBranch_upward_turn {α₁ α₂ r₀ w w_star : ℝ} (hα : α₁ < α₂)
    (hr₀ : r₀ ∈ Icc (0 : ℝ) 1) (hw : w ≤ w_star) :
    relayBranch α₁ α₂ r₀ w ≤
        relayBranch α₁ α₂ (relayBranch α₁ α₂ r₀ w_star) w ∧
      relayBranch α₁ α₂ (relayBranch α₁ α₂ r₀ w_star) w ≤
        relayBranch α₁ α₂ r₀ w_star := by
  by_cases h1 : α₂ ≤ w
  · have h1' : α₂ ≤ w_star := h1.trans hw
    simp [relayBranch_of_le_upper h1, relayBranch_of_le_upper h1']
  · push Not at h1
    by_cases h2 : w ≤ α₁
    · rw [relayBranch_of_le_lower hα h2, relayBranch_of_le_lower hα h2]
      exact ⟨le_rfl, (relayBranch_mem_Icc hr₀).1⟩
    · push Not at h2
      rw [relayBranch_of_mem_Ioo ⟨h2, h1⟩, relayBranch_of_mem_Ioo ⟨h2, h1⟩]
      refine ⟨?_, le_rfl⟩
      by_cases h3 : α₂ ≤ w_star
      · rw [relayBranch_of_le_upper h3]; exact hr₀.2
      · push Not at h3
        have h4 : α₁ < w_star := h2.trans_le hw
        rw [relayBranch_of_mem_Ioo ⟨h4, h3⟩]

/-- **Pointwise downward-turn ordering**: if `α₁ < α₂`, `r₀ ∈ [0, 1]`, and `w_* ≤ w`, then
updating `r₀` at `w_*` sits between `relayBranch α₁ α₂ r₀ w_*` and `relayBranch α₁ α₂ r₀ w`. -/
theorem relayBranch_downward_turn {α₁ α₂ r₀ w w_star : ℝ} (hα : α₁ < α₂)
    (hr₀ : r₀ ∈ Icc (0 : ℝ) 1) (hw : w_star ≤ w) :
    relayBranch α₁ α₂ r₀ w_star ≤
        relayBranch α₁ α₂ (relayBranch α₁ α₂ r₀ w_star) w ∧
      relayBranch α₁ α₂ (relayBranch α₁ α₂ r₀ w_star) w ≤
        relayBranch α₁ α₂ r₀ w := by
  by_cases h1 : w ≤ α₁
  · have h1' : w_star ≤ α₁ := hw.trans h1
    simp [relayBranch_of_le_lower hα h1, relayBranch_of_le_lower hα h1']
  · push Not at h1
    by_cases h2 : α₂ ≤ w
    · rw [relayBranch_of_le_upper h2, relayBranch_of_le_upper h2]
      exact ⟨(relayBranch_mem_Icc hr₀).2, le_rfl⟩
    · push Not at h2
      rw [relayBranch_of_mem_Ioo ⟨h1, h2⟩, relayBranch_of_mem_Ioo ⟨h1, h2⟩]
      refine ⟨le_rfl, ?_⟩
      by_cases h3 : w_star ≤ α₁
      · rw [relayBranch_of_le_lower hα h3]; exact hr₀.1
      · push Not at h3
        have h4 : w_star < α₂ := hw.trans_lt h2
        rw [relayBranch_of_mem_Ioo ⟨h3, h4⟩]

/-- **Integrated upward-turn ordering and bound**: turning upward at `w_*` (`w ≤ w_*`) shifts
the Preisach branch upward at `w` by at most `densitySup Π q * (w_* - w)`. -/
theorem preisachBranch_upward_turn {q r₀ : ℝ × ℝ → ℝ}
    (hq : IsPreisachDensity unitPreisachDomain q) (hr₀ : Measurable r₀)
    (hb : ∀ α ∈ unitPreisachDomain, r₀ α ∈ Icc (0 : ℝ) 1) {w w_star : ℝ} (hw : w ≤ w_star) :
    let r₁ : ℝ × ℝ → ℝ := fun α ↦ relayBranch α.1 α.2 (r₀ α) w_star
    0 ≤ preisachBranch unitPreisachDomain q r₁ w - preisachBranch unitPreisachDomain q r₀ w ∧
      preisachBranch unitPreisachDomain q r₁ w - preisachBranch unitPreisachDomain q r₀ w ≤
        preisachBranch unitPreisachDomain q r₀ w_star - preisachBranch unitPreisachDomain q r₀ w ∧
      preisachBranch unitPreisachDomain q r₀ w_star - preisachBranch unitPreisachDomain q r₀ w ≤
        densitySup unitPreisachDomain q * (w_star - w) := by
  dsimp only
  let r₁ : ℝ × ℝ → ℝ := fun α ↦ relayBranch α.1 α.2 (r₀ α) w_star
  have hr₁_m : Measurable r₁ := measurable_relayBranch hr₀ w_star
  have hr₁_b : ∀ α ∈ unitPreisachDomain, r₁ α ∈ Icc (0 : ℝ) 1 := fun α hα ↦
    relayBranch_mem_Icc (hb α hα)
  have hint0 := integrableOn_mul_relayBranch hq hr₀ hb w
  have hint1 := integrableOn_mul_relayBranch hq hr₁_m hr₁_b w
  have hint_star := integrableOn_mul_relayBranch hq hr₀ hb w_star
  have hle1 : preisachBranch unitPreisachDomain q r₀ w ≤
      preisachBranch unitPreisachDomain q r₁ w := by
    refine setIntegral_mono_on hint0 hint1 measurableSet_unitPreisachDomain fun α hα ↦ ?_
    exact mul_le_mul_of_nonneg_left
      (relayBranch_upward_turn hα.2.1 (hb α hα) hw).1 (hq.nonneg hα)
  have hle2 : preisachBranch unitPreisachDomain q r₁ w ≤
      preisachBranch unitPreisachDomain q r₀ w_star := by
    refine setIntegral_mono_on hint1 hint_star measurableSet_unitPreisachDomain fun α hα ↦ ?_
    exact mul_le_mul_of_nonneg_left
      (relayBranch_upward_turn hα.2.1 (hb α hα) hw).2 (hq.nonneg hα)
  have hlip := (preisachBranch_sub_le_densitySup_mul hq hr₀ hb hw).2
  exact ⟨sub_nonneg.mpr hle1, sub_le_sub_right hle2 _, hlip⟩

/-- **Integrated downward-turn ordering and bound**: turning downward at `w_*` (`w_* ≤ w`)
shifts the Preisach branch downward at `w` by at most `densitySup Π q * (w - w_*)`. -/
theorem preisachBranch_downward_turn {q r₀ : ℝ × ℝ → ℝ}
    (hq : IsPreisachDensity unitPreisachDomain q) (hr₀ : Measurable r₀)
    (hb : ∀ α ∈ unitPreisachDomain, r₀ α ∈ Icc (0 : ℝ) 1) {w w_star : ℝ} (hw : w_star ≤ w) :
    let r₁ : ℝ × ℝ → ℝ := fun α ↦ relayBranch α.1 α.2 (r₀ α) w_star
    0 ≤ preisachBranch unitPreisachDomain q r₀ w - preisachBranch unitPreisachDomain q r₁ w ∧
      preisachBranch unitPreisachDomain q r₀ w - preisachBranch unitPreisachDomain q r₁ w ≤
        preisachBranch unitPreisachDomain q r₀ w - preisachBranch unitPreisachDomain q r₀ w_star ∧
      preisachBranch unitPreisachDomain q r₀ w - preisachBranch unitPreisachDomain q r₀ w_star ≤
        densitySup unitPreisachDomain q * (w - w_star) := by
  dsimp only
  let r₁ : ℝ × ℝ → ℝ := fun α ↦ relayBranch α.1 α.2 (r₀ α) w_star
  have hr₁_m : Measurable r₁ := measurable_relayBranch hr₀ w_star
  have hr₁_b : ∀ α ∈ unitPreisachDomain, r₁ α ∈ Icc (0 : ℝ) 1 := fun α hα ↦
    relayBranch_mem_Icc (hb α hα)
  have hint0 := integrableOn_mul_relayBranch hq hr₀ hb w
  have hint1 := integrableOn_mul_relayBranch hq hr₁_m hr₁_b w
  have hint_star := integrableOn_mul_relayBranch hq hr₀ hb w_star
  have hle1 : preisachBranch unitPreisachDomain q r₀ w_star ≤
      preisachBranch unitPreisachDomain q r₁ w := by
    refine setIntegral_mono_on hint_star hint1 measurableSet_unitPreisachDomain fun α hα ↦ ?_
    exact mul_le_mul_of_nonneg_left
      (relayBranch_downward_turn hα.2.1 (hb α hα) hw).1 (hq.nonneg hα)
  have hle2 : preisachBranch unitPreisachDomain q r₁ w ≤
      preisachBranch unitPreisachDomain q r₀ w := by
    refine setIntegral_mono_on hint1 hint0 measurableSet_unitPreisachDomain fun α hα ↦ ?_
    exact mul_le_mul_of_nonneg_left
      (relayBranch_downward_turn hα.2.1 (hb α hα) hw).2 (hq.nonneg hα)
  have hlip := (preisachBranch_sub_le_densitySup_mul hq hr₀ hb hw).2
  exact ⟨sub_nonneg.mpr hle2, sub_le_sub_left hle1 _, hlip⟩

end DirectionalUpdates

end PaperLib.Dynamics
