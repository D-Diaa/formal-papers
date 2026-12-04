/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Dynamics.Flow.Hysteresis.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Continuous Preisach Operators and $L^1$-Lipschitz Continuity

Superposition of non-ideal relays over a Borel Preisach domain $P \subseteq \{\alpha_1 < \alpha_2\}$
against an admissible probability density $q$, yielding the Preisach state semiflow
`PaperLib.Dynamics.preisachState`, Banach-valued $L^1(P)$ state trajectory
`PaperLib.Dynamics.preisachStateLp`, and scalar Preisach output `PaperLib.Dynamics.preisachOutput` /
`PaperLib.Dynamics.preisachOutputLp`, together with:

1. **Measurability, compatibility propagation, causality, monotonicity, semigroup, and rate
   independence** lifted from `PaperLib.Dynamics.relayEval` to `PaperLib.Dynamics.preisachState` and
   `PaperLib.Dynamics.preisachOutput`.
2. **Sharp $L^1(\Pi)$ relay difference bound**: for bounded measurable initial states
   $r_0^1, r_0^2 \colon \Pi \to [0, 1]$ and continuous inputs $u, v$ on $[0, t]$ with
   $\sup_{\tau \in [0, t]} |u(\tau) - v(\tau)| \le \delta$,
   `∫ α in Π, |relayEval α.1 α.2 (r₁ α) u t - relayEval α.1 α.2 (r₂ α) v t|` is at most
   `∫ α in Π, |r₁ α - r₂ α| + δ`.
3. **Output Lipschitz regularity and time continuity**:
   `PaperLib.Dynamics.preisachOutput_sub_abs_le`, `PaperLib.Dynamics.dist_preisachStateLp_le`,
   `PaperLib.Dynamics.preisachOutputLp_sub_abs_le`,
   `PaperLib.Dynamics.continuousOn_preisachStateLp`,
   `PaperLib.Dynamics.continuousOn_preisachOutputLp`, and
   `PaperLib.Dynamics.continuousOn_preisachOutput`.

## Main declarations

* `PaperLib.Dynamics.preisachState`, `PaperLib.Dynamics.preisachState_def`,
  `PaperLib.Dynamics.preisachState_eq_relayEval`, `PaperLib.Dynamics.preisachState_of_notMem`,
  `PaperLib.Dynamics.measurable_preisachState`, `PaperLib.Dynamics.isPreisachState_preisachState`,
  `PaperLib.Dynamics.preisachState_zero`, `PaperLib.Dynamics.preisachState_congr`,
  `PaperLib.Dynamics.preisachState_mono`, `PaperLib.Dynamics.preisachState_semigroup`,
  `PaperLib.Dynamics.preisachState_comp_monotoneOn`.
* `PaperLib.Dynamics.preisachOutput`, `PaperLib.Dynamics.preisachOutput_def`,
  `PaperLib.Dynamics.preisachOutput_eq_integral_preisachState`,
  `PaperLib.Dynamics.integrableOn_mul_relayEval`, `PaperLib.Dynamics.preisachOutput_zero`,
  `PaperLib.Dynamics.preisachOutput_nonneg`, `PaperLib.Dynamics.preisachOutput_le_one`,
  `PaperLib.Dynamics.preisachOutput_congr`, `PaperLib.Dynamics.preisachOutput_mono`,
  `PaperLib.Dynamics.preisachOutput_semigroup`, `PaperLib.Dynamics.preisachOutput_comp_monotoneOn`.
* `PaperLib.Dynamics.unitPreisach_l1_relayEval_sub_le`,
  `PaperLib.Dynamics.unitPreisach_l1_preisachState_sub_le`,
  `PaperLib.Dynamics.preisachOutput_sub_abs_le`, `PaperLib.Dynamics.continuousOn_preisachOutput`.
* `PaperLib.Dynamics.preisachStateLp`, `PaperLib.Dynamics.preisachOutputLp`,
  `PaperLib.Dynamics.preisachStateIntegral`, `PaperLib.Dynamics.coeFn_preisachStateLp`,
  `PaperLib.Dynamics.isPreisachStateLp_preisachStateLp`, `PaperLib.Dynamics.preisachStateLp_zero`,
  `PaperLib.Dynamics.preisachStateLp_toLp`, `PaperLib.Dynamics.preisachStateLp_congr`,
  `PaperLib.Dynamics.preisachStateLp_semigroup`,
  `PaperLib.Dynamics.preisachStateLp_comp_monotoneOn`,
  `PaperLib.Dynamics.preisachOutputLp_eq_preisachOutput`,
  `PaperLib.Dynamics.preisachOutputLp_eq_integral_preisachStateLp`,
  `PaperLib.Dynamics.preisachStateIntegral_sub_abs_le`,
  `PaperLib.Dynamics.continuous_preisachStateIntegral`, `PaperLib.Dynamics.dist_preisachStateLp_le`,
  `PaperLib.Dynamics.preisachOutputLp_sub_abs_le`,
  `PaperLib.Dynamics.continuousOn_preisachStateLp`,
  `PaperLib.Dynamics.continuousOn_preisachOutputLp`.
-/

public section

open Filter MeasureTheory Set Topology

namespace PaperLib.Dynamics

/-! ### 1. Preisach State and Output Operators -/

section PreisachOperators

/-- **Preisach state operator** on `P`: restricts
`α ↦ relayEval α.1 α.2 (r₀ α) u t` to `P` by indicator multiplication. -/
@[expose]
noncomputable def preisachState (P : Set (ℝ × ℝ)) (r₀ : ℝ × ℝ → ℝ) (u : ℝ → ℝ) (t : ℝ) :
    ℝ × ℝ → ℝ :=
  P.indicator fun α ↦ relayEval α.1 α.2 (r₀ α) u t

/-- Defining equality for `PaperLib.Dynamics.preisachState`. -/
theorem preisachState_def (P : Set (ℝ × ℝ)) (r₀ : ℝ × ℝ → ℝ) (u : ℝ → ℝ) (t : ℝ) :
    preisachState P r₀ u t = P.indicator fun α ↦ relayEval α.1 α.2 (r₀ α) u t := rfl

/-- On `α ∈ P`, `preisachState` evaluates to `relayEval α.1 α.2 (r₀ α) u t`. -/
@[simp]
theorem preisachState_eq_relayEval {P : Set (ℝ × ℝ)} {r₀ : ℝ × ℝ → ℝ} {u : ℝ → ℝ} {t : ℝ}
    {α : ℝ × ℝ} (hα : α ∈ P) :
    preisachState P r₀ u t α = relayEval α.1 α.2 (r₀ α) u t :=
  indicator_of_mem hα _

/-- Outside `P`, `preisachState` vanishes. -/
@[simp]
theorem preisachState_of_notMem {P : Set (ℝ × ℝ)} {r₀ : ℝ × ℝ → ℝ} {u : ℝ → ℝ} {t : ℝ}
    {α : ℝ × ℝ} (hα : α ∉ P) :
    preisachState P r₀ u t α = 0 :=
  indicator_of_notMem hα _

/-- **Preisach scalar output operator**: weighted integral of the relay family over `P` against
density `q`. -/
@[expose]
noncomputable def preisachOutput (P : Set (ℝ × ℝ)) (q r₀ : ℝ × ℝ → ℝ) (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ α in P, q α * relayEval α.1 α.2 (r₀ α) u t

/-- Defining equality for `PaperLib.Dynamics.preisachOutput`. -/
theorem preisachOutput_def (P : Set (ℝ × ℝ)) (q r₀ : ℝ × ℝ → ℝ) (u : ℝ → ℝ) (t : ℝ) :
    preisachOutput P q r₀ u t = ∫ α in P, q α * relayEval α.1 α.2 (r₀ α) u t := rfl

/-- `preisachOutput` equals the `P`-integral of `q` against `preisachState`. -/
theorem preisachOutput_eq_integral_preisachState {P : Set (ℝ × ℝ)} (hP : MeasurableSet P)
    (q r₀ : ℝ × ℝ → ℝ) (u : ℝ → ℝ) (t : ℝ) :
    preisachOutput P q r₀ u t = ∫ α in P, q α * preisachState P r₀ u t α := by
  refine setIntegral_congr_fun hP fun α hα ↦ ?_
  rw [preisachState_eq_relayEval hα]

/-- Borel measurability of `preisachState P r₀ u t` for continuous inputs on `[0, t]`. -/
theorem measurable_preisachState {P : Set (ℝ × ℝ)} (hP : MeasurableSet P)
    (hP_lt : ∀ α ∈ P, α.1 < α.2) {r₀ : ℝ × ℝ → ℝ} (hr₀ : Measurable r₀)
    {u : ℝ → ℝ} {t : ℝ} (hu : ContinuousOn u (Icc 0 t)) :
    Measurable (preisachState P r₀ u t) :=
  measurable_indicator_relayEval hP hP_lt hr₀ hu

/-- Compatibility propagation for `preisachState`: if `r₀` is a compatible Preisach state at
`u 0` and `u` is continuous on `[0, t]` (`t ≥ 0`), then `preisachState P r₀ u t` is a compatible
Preisach state at `u t`. -/
theorem isPreisachState_preisachState {P : Set (ℝ × ℝ)} (hP : MeasurableSet P)
    (hP_lt : ∀ α ∈ P, α.1 < α.2) {r₀ : ℝ × ℝ → ℝ} {u : ℝ → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hu : ContinuousOn u (Icc 0 t)) (hr₀ : IsPreisachState P (u 0) r₀) :
    IsPreisachState P (u t) (preisachState P r₀ u t) := by
  refine ⟨measurable_preisachState hP hP_lt hr₀.1 hu, fun α hα ↦ ?_⟩
  rw [preisachState_eq_relayEval hα]
  exact isRelayCompatible_relayEval (hP_lt α hα) ht (hr₀.2 α hα)

/-- At `t = 0`, `preisachState` recovers `P.indicator r₀` for any compatible initial state `r₀`. -/
theorem preisachState_zero {P : Set (ℝ × ℝ)} {r₀ : ℝ × ℝ → ℝ} {u : ℝ → ℝ}
    (hr₀ : IsPreisachState P (u 0) r₀) :
    preisachState P r₀ u 0 = P.indicator r₀ := by
  ext α
  by_cases hα : α ∈ P
  · rw [preisachState_eq_relayEval hα, indicator_of_mem hα, relayEval_zero (hr₀.2 α hα)]
  · rw [preisachState_of_notMem hα, indicator_of_notMem hα]

/-- At `t = 0`, `preisachOutput` recovers `∫ α in P, q α * r₀ α` for any compatible `r₀`. -/
theorem preisachOutput_zero {P : Set (ℝ × ℝ)} (hP : MeasurableSet P) {q r₀ : ℝ × ℝ → ℝ}
    {u : ℝ → ℝ} (hr₀ : IsPreisachState P (u 0) r₀) :
    preisachOutput P q r₀ u 0 = ∫ α in P, q α * r₀ α := by
  refine setIntegral_congr_fun hP fun α hα ↦ ?_
  rw [relayEval_zero (hr₀.2 α hα)]

/-- Integrability of `α ↦ q α * relayEval α.1 α.2 (r₀ α) u t` on `P` for an admissible Preisach
density `q`, measurable `[0, 1]`-valued `r₀`, and continuous input `u` on `[0, t]`. -/
theorem integrableOn_mul_relayEval {P : Set (ℝ × ℝ)} {q r₀ : ℝ × ℝ → ℝ}
    (hq : IsPreisachDensity P q) (hr₀ : Measurable r₀)
    (hr₀_bdd : ∀ α ∈ P, r₀ α ∈ Icc (0 : ℝ) 1) {u : ℝ → ℝ} {t : ℝ}
    (hu : ContinuousOn u (Icc 0 t)) :
    IntegrableOn (fun α ↦ q α * relayEval α.1 α.2 (r₀ α) u t) P volume := by
  have hmeas : AEStronglyMeasurable (fun α ↦ q α * relayEval α.1 α.2 (r₀ α) u t)
      (volume.restrict P) := by
    refine AEStronglyMeasurable.congr
      (hq.measurable.mul (measurable_preisachState hq.measurableSet hq.2.1 hr₀ hu)
        ).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hq.measurableSet] with α hα
    dsimp only [Pi.mul_apply]
    rw [preisachState_eq_relayEval hα]
  refine Integrable.mono hq.integrableOn hmeas ?_
  filter_upwards [ae_restrict_mem hq.measurableSet] with α hα
  have hmem := relayEval_mem_Icc (α₁ := α.1) (α₂ := α.2) (u := u) (t := t) (hr₀_bdd α hα)
  have hqnn : 0 ≤ q α := hq.nonneg hα
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hqnn, Real.norm_eq_abs, abs_of_nonneg hqnn,
    abs_of_nonneg hmem.1]
  exact mul_le_of_le_one_right hqnn hmem.2

/-- Nonnegativity of `preisachOutput` for an admissible density and `[0, 1]`-valued states. -/
theorem preisachOutput_nonneg {P : Set (ℝ × ℝ)} {q r₀ : ℝ × ℝ → ℝ} (hq : IsPreisachDensity P q)
    (hr₀_bdd : ∀ α ∈ P, r₀ α ∈ Icc (0 : ℝ) 1) (u : ℝ → ℝ) (t : ℝ) :
    0 ≤ preisachOutput P q r₀ u t := by
  refine setIntegral_nonneg hq.measurableSet fun α hα ↦ ?_
  exact mul_nonneg (hq.nonneg hα) (relayEval_mem_Icc (hr₀_bdd α hα)).1

/-- Upper bound `preisachOutput ≤ 1` for an admissible probability density `q` and `[0, 1]`-valued
states. -/
theorem preisachOutput_le_one {P : Set (ℝ × ℝ)} {q r₀ : ℝ × ℝ → ℝ} (hq : IsPreisachDensity P q)
    (hr₀_bdd : ∀ α ∈ P, r₀ α ∈ Icc (0 : ℝ) 1) (u : ℝ → ℝ) (t : ℝ) :
    preisachOutput P q r₀ u t ≤ 1 := by
  by_cases hint : IntegrableOn (fun α ↦ q α * relayEval α.1 α.2 (r₀ α) u t) P volume
  · rw [preisachOutput_def, ← hq.integral_eq_one]
    refine setIntegral_mono_on hint hq.integrableOn hq.measurableSet fun α hα ↦ ?_
    exact mul_le_of_le_one_right (hq.nonneg hα) (relayEval_mem_Icc (hr₀_bdd α hα)).2
  · rw [preisachOutput_def, MeasureTheory.integral_undef hint]
    exact zero_le_one

/-- Volterra causality for `preisachState`. -/
theorem preisachState_congr {P : Set (ℝ × ℝ)} {r₀ : ℝ × ℝ → ℝ} {u v : ℝ → ℝ} {t : ℝ}
    (huv : ∀ τ ∈ Icc 0 t, u τ = v τ) :
    preisachState P r₀ u t = preisachState P r₀ v t := by
  ext α
  by_cases hα : α ∈ P
  · simp only [preisachState_eq_relayEval hα]
    exact relayEval_congr huv
  · simp [hα]

/-- Volterra causality for `preisachOutput`. -/
theorem preisachOutput_congr {P : Set (ℝ × ℝ)} (hP : MeasurableSet P) (q r₀ : ℝ × ℝ → ℝ)
    {u v : ℝ → ℝ} {t : ℝ} (huv : ∀ τ ∈ Icc 0 t, u τ = v τ) :
    preisachOutput P q r₀ u t = preisachOutput P q r₀ v t := by
  refine setIntegral_congr_fun hP fun α _ ↦ ?_
  rw [relayEval_congr huv]

/-- Pointwise order preservation for `preisachState` in initial state and input on `[0, t]`. -/
theorem preisachState_mono {P : Set (ℝ × ℝ)} {r₀ r₁ : ℝ × ℝ → ℝ} {u v : ℝ → ℝ} {t : ℝ}
    (hr : ∀ α ∈ P, r₀ α ≤ r₁ α) (hr₀ : ∀ α ∈ P, r₀ α ∈ Icc (0 : ℝ) 1)
    (hr₁ : ∀ α ∈ P, r₁ α ∈ Icc (0 : ℝ) 1) (huv : ∀ τ ∈ Icc 0 t, u τ ≤ v τ) :
    preisachState P r₀ u t ≤ preisachState P r₁ v t := by
  intro α
  by_cases hα : α ∈ P
  · simp only [preisachState_eq_relayEval hα]
    exact relayEval_mono (hr α hα) (hr₀ α hα) (hr₁ α hα) huv
  · simp [hα]

/-- Monotonicity of `preisachOutput` in initial state and input on `[0, t]`. -/
theorem preisachOutput_mono {P : Set (ℝ × ℝ)} {q r₀ r₁ : ℝ × ℝ → ℝ}
    (hq : IsPreisachDensity P q) (hr₀_m : Measurable r₀) (hr₁_m : Measurable r₁)
    (hr : ∀ α ∈ P, r₀ α ≤ r₁ α) (hr₀ : ∀ α ∈ P, r₀ α ∈ Icc (0 : ℝ) 1)
    (hr₁ : ∀ α ∈ P, r₁ α ∈ Icc (0 : ℝ) 1) {u v : ℝ → ℝ} {t : ℝ}
    (hu : ContinuousOn u (Icc 0 t)) (hv : ContinuousOn v (Icc 0 t))
    (huv : ∀ τ ∈ Icc 0 t, u τ ≤ v τ) :
    preisachOutput P q r₀ u t ≤ preisachOutput P q r₁ v t := by
  refine setIntegral_mono_on
    (integrableOn_mul_relayEval hq hr₀_m hr₀ hu)
    (integrableOn_mul_relayEval hq hr₁_m hr₁ hv)
    hq.measurableSet fun α hα ↦ ?_
  exact mul_le_mul_of_nonneg_left
    (relayEval_mono (hr α hα) (hr₀ α hα) (hr₁ α hα) huv) (hq.nonneg hα)

/-- Semigroup property for `preisachState` along continuous inputs on `[0, t]`. -/
theorem preisachState_semigroup {P : Set (ℝ × ℝ)} (hP_lt : ∀ α ∈ P, α.1 < α.2)
    (r₀ : ℝ × ℝ → ℝ) {u : ℝ → ℝ} {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (hu : ContinuousOn u (Icc 0 t)) :
    preisachState P (preisachState P r₀ u s) (fun τ ↦ u (s + τ)) (t - s) =
      preisachState P r₀ u t := by
  ext α
  by_cases hα : α ∈ P
  · simp only [preisachState_eq_relayEval hα]
    exact relayEval_semigroup (hP_lt α hα) hs hst hu
  · simp [hα]

/-- Semigroup property for `preisachOutput` along continuous inputs on `[0, t]`. -/
theorem preisachOutput_semigroup {P : Set (ℝ × ℝ)} (hP : MeasurableSet P)
    (hP_lt : ∀ α ∈ P, α.1 < α.2) (q r₀ : ℝ × ℝ → ℝ) {u : ℝ → ℝ} {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (hu : ContinuousOn u (Icc 0 t)) :
    preisachOutput P q (preisachState P r₀ u s) (fun τ ↦ u (s + τ)) (t - s) =
      preisachOutput P q r₀ u t := by
  refine setIntegral_congr_fun hP fun α hα ↦ ?_
  rw [preisachState_eq_relayEval hα, relayEval_semigroup (hP_lt α hα) hs hst hu]

/-- Rate independence of `preisachState` under continuous nondecreasing time reparameterizations.
-/
theorem preisachState_comp_monotoneOn {P : Set (ℝ × ℝ)} (hP_lt : ∀ α ∈ P, α.1 < α.2)
    (r₀ : ℝ × ℝ → ℝ) {u φ : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (hφ_zero : φ 0 = 0)
    (hφ_mono : MonotoneOn φ (Icc 0 t)) (hφ_cont : ContinuousOn φ (Icc 0 t)) :
    preisachState P r₀ (u ∘ φ) t = preisachState P r₀ u (φ t) := by
  ext α
  by_cases hα : α ∈ P
  · simp only [preisachState_eq_relayEval hα]
    exact relayEval_comp_monotoneOn (hP_lt α hα) ht hφ_zero hφ_mono hφ_cont
  · simp [hα]

/-- Rate independence of `preisachOutput` under continuous nondecreasing time reparameterizations.
-/
theorem preisachOutput_comp_monotoneOn {P : Set (ℝ × ℝ)} (hP : MeasurableSet P)
    (hP_lt : ∀ α ∈ P, α.1 < α.2) (q r₀ : ℝ × ℝ → ℝ) {u φ : ℝ → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hφ_zero : φ 0 = 0) (hφ_mono : MonotoneOn φ (Icc 0 t))
    (hφ_cont : ContinuousOn φ (Icc 0 t)) :
    preisachOutput P q r₀ (u ∘ φ) t = preisachOutput P q r₀ u (φ t) := by
  refine setIntegral_congr_fun hP fun α hα ↦ ?_
  rw [relayEval_comp_monotoneOn (hP_lt α hα) ht hφ_zero hφ_mono hφ_cont]

end PreisachOperators

/-! ### 2. Sharp $L^1(\Pi)$ Relay Difference Bound -/

section L1DifferenceBound

private lemma unitPreisach_integrable_indicator {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) :
    IntegrableOn (S.indicator fun _ ↦ (1 : ℝ)) unitPreisachDomain volume := by
  refine (integrable_const (1 : ℝ) : Integrable _ (volume.restrict unitPreisachDomain)).mono
    (measurable_const.indicator hS).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_unitPreisachDomain] with α _
  rw [Real.norm_eq_abs, norm_one]
  by_cases hmem : α ∈ S <;> simp [hmem]

private lemma unitPreisach_integrable_abs_sub {f g : ℝ × ℝ → ℝ} (hf : Measurable f)
    (hg : Measurable g) (hf_bdd : ∀ α ∈ unitPreisachDomain, f α ∈ Icc (0 : ℝ) 1)
    (hg_bdd : ∀ α ∈ unitPreisachDomain, g α ∈ Icc (0 : ℝ) 1) :
    IntegrableOn (fun α ↦ |f α - g α|) unitPreisachDomain volume := by
  refine (integrable_const (1 : ℝ) : Integrable _ (volume.restrict unitPreisachDomain)).mono
    (hf.sub hg).norm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_unitPreisachDomain] with α hα
  have h1 := hf_bdd α hα
  have h2 := hg_bdd α hα
  rw [Real.norm_eq_abs, abs_abs, norm_one, abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

private lemma unitPreisach_l1_envelope_le {u v : ℝ → ℝ} {r₀_fn : ℝ × ℝ → ℝ} {t δ : ℝ}
    (ht : 0 ≤ t) (hr₀_m : Measurable r₀_fn)
    (hr₀_bdd : ∀ α ∈ unitPreisachDomain, r₀_fn α ∈ Icc (0 : ℝ) 1)
    (hu : ContinuousOn u (Icc 0 t)) (hv : ContinuousOn v (Icc 0 t))
    (huv : ∀ τ ∈ Icc 0 t, |u τ - v τ| ≤ δ) :
    ∫ α in unitPreisachDomain,
        |relayEval α.1 α.2 (r₀_fn α) u t - relayEval α.1 α.2 (r₀_fn α) v t| ≤ δ := by
  let dom := unitPreisachDomain
  let m : ℝ → ℝ := fun τ ↦ min (u τ) (v τ)
  let M : ℝ → ℝ := fun τ ↦ m τ + δ
  have hm_cont : ContinuousOn m (Icc 0 t) := fun τ hτ ↦ (hu τ hτ).min (hv τ hτ)
  have hM_cont : ContinuousOn M (Icc 0 t) := hm_cont.add continuousOn_const
  have hδ_nonneg : 0 ≤ δ := (abs_nonneg (u 0 - v 0)).trans (huv 0 ⟨le_rfl, ht⟩)
  have hm_le_u : ∀ τ ∈ Icc 0 t, m τ ≤ u τ := fun τ _ ↦ min_le_left _ _
  have hm_le_v : ∀ τ ∈ Icc 0 t, m τ ≤ v τ := fun τ _ ↦ min_le_right _ _
  have hv_le_M : ∀ τ ∈ Icc 0 t, v τ ≤ M τ := fun τ hτ ↦ by
    have h := abs_le.mp (huv τ hτ)
    dsimp [M, m]
    rcases le_total (u τ) (v τ) with hle | hle
    · simp only [min_eq_left hle]; linarith
    · simp only [min_eq_right hle]; linarith
  have hu_le_M : ∀ τ ∈ Icc 0 t, u τ ≤ M τ := fun τ hτ ↦ by
    have h := abs_le.mp (huv τ hτ)
    dsimp [M, m]
    rcases le_total (u τ) (v τ) with hle | hle
    · simp only [min_eq_left hle]; linarith
    · simp only [min_eq_right hle]; linarith
  let Rm : ℝ × ℝ → ℝ := fun α ↦ relayEval α.1 α.2 (r₀_fn α) m t
  let RM : ℝ × ℝ → ℝ := fun α ↦ relayEval α.1 α.2 (r₀_fn α) M t
  have hdiff_le : ∀ α ∈ dom,
      |relayEval α.1 α.2 (r₀_fn α) u t - relayEval α.1 α.2 (r₀_fn α) v t| ≤ RM α - Rm α := by
    intro α hα
    have h1 := relayEval_mono (α₁ := α.1) (α₂ := α.2)
      le_rfl (hr₀_bdd α hα) (hr₀_bdd α hα) hm_le_u
    have h2 := relayEval_mono (α₁ := α.1) (α₂ := α.2)
      le_rfl (hr₀_bdd α hα) (hr₀_bdd α hα) hu_le_M
    have h3 := relayEval_mono (α₁ := α.1) (α₂ := α.2)
      le_rfl (hr₀_bdd α hα) (hr₀_bdd α hα) hm_le_v
    have h4 := relayEval_mono (α₁ := α.1) (α₂ := α.2)
      le_rfl (hr₀_bdd α hα) (hr₀_bdd α hα) hv_le_M
    rw [abs_le]
    constructor <;> linarith
  let Om : Set (ℝ × ℝ) := dom ∩ {α | α.1 < α.2 ∧ relayResetOne α.1 α.2 m t}
  let Zm : Set (ℝ × ℝ) := dom ∩ {α | α.1 < α.2 ∧ relayResetZero α.1 α.2 m t}
  let Um : Set (ℝ × ℝ) := dom \ (Om ∪ Zm)
  let OM : Set (ℝ × ℝ) := dom ∩ {α | α.1 < α.2 ∧ relayResetOne α.1 α.2 M t}
  let ZM : Set (ℝ × ℝ) := dom ∩ {α | α.1 < α.2 ∧ relayResetZero α.1 α.2 M t}
  let UM : Set (ℝ × ℝ) := dom \ (OM ∪ ZM)
  have hOm_m : MeasurableSet Om :=
    measurableSet_unitPreisachDomain.inter (measurableSet_relayResetOne_inter_lt hm_cont)
  have hZm_m : MeasurableSet Zm :=
    measurableSet_unitPreisachDomain.inter (measurableSet_relayResetZero_inter_lt hm_cont)
  have hOM_m : MeasurableSet OM :=
    measurableSet_unitPreisachDomain.inter (measurableSet_relayResetOne_inter_lt hM_cont)
  have hZM_m : MeasurableSet ZM :=
    measurableSet_unitPreisachDomain.inter (measurableSet_relayResetZero_inter_lt hM_cont)
  let G : Set (ℝ × ℝ) := Om ∪ ZM ∪ (Um ∩ UM)
  have hG_m : MeasurableSet G :=
    (hOm_m.union hZM_m).union ((measurableSet_unitPreisachDomain.diff (hOm_m.union hZm_m)).inter
      (measurableSet_unitPreisachDomain.diff (hOM_m.union hZM_m)))
  have hOm_sub : Om ⊆ OM := by
    rintro α ⟨hα, hlt, t₁, ht₁, hm₁, hgt⟩
    exact ⟨hα, hlt, t₁, ht₁, hm₁.trans (by dsimp [M]; linarith), fun τ hτ ↦
      (hgt τ hτ).trans_le (by dsimp [M]; linarith)⟩
  have hZM_sub : ZM ⊆ Zm := by
    rintro α ⟨hα, hlt, t₁, ht₁, hM₁, hlt'⟩
    dsimp [M] at hM₁
    exact ⟨hα, hlt, t₁, ht₁, (by linarith), fun τ hτ ↦
      (by dsimp [M]; linarith : m τ ≤ M τ).trans_lt (hlt' τ hτ)⟩
  have hRM_m_ind : ∀ α ∈ dom, RM α - Rm α ≤ (dom \ G).indicator (fun _ ↦ (1 : ℝ)) α := by
    intro α hα
    by_cases hmemG : α ∈ G
    · rw [indicator_of_notMem (fun (h : α ∈ dom \ G) ↦ h.2 hmemG)]
      have hzero : RM α - Rm α = 0 := by
        rcases hmemG with (hOm | hZM) | ⟨hUm, hUM⟩
        · have hOM := hOm_sub hOm
          have h1 : Rm α = 1 := relayEval_of_resetOne hα.2.1 hOm.2.2
          have h2 : RM α = 1 := relayEval_of_resetOne hα.2.1 hOM.2.2
          linarith
        · have hZm := hZM_sub hZM
          have h1 : Rm α = 0 := relayEval_of_resetZero hZm.2.2
          have h2 : RM α = 0 := relayEval_of_resetZero hZM.2.2
          linarith
        · have hm0 : ¬ relayResetZero α.1 α.2 m t := fun hz ↦ hUm.2 (Or.inr ⟨hα, hα.2.1, hz⟩)
          have hm1 : ¬ relayResetOne α.1 α.2 m t := fun ho ↦ hUm.2 (Or.inl ⟨hα, hα.2.1, ho⟩)
          have hM0 : ¬ relayResetZero α.1 α.2 M t := fun hz ↦ hUM.2 (Or.inr ⟨hα, hα.2.1, hz⟩)
          have hM1 : ¬ relayResetOne α.1 α.2 M t := fun ho ↦ hUM.2 (Or.inl ⟨hα, hα.2.1, ho⟩)
          have h1 : Rm α = r₀_fn α := relayEval_of_not_reset hm0 hm1
          have h2 : RM α = r₀_fn α := relayEval_of_not_reset hM0 hM1
          linarith
      exact hzero.le
    · rw [indicator_of_mem (show α ∈ dom \ G from ⟨hα, hmemG⟩)]
      have h1 := relayEval_mem_Icc (α₁ := α.1) (α₂ := α.2) (u := m) (t := t) (hr₀_bdd α hα)
      have h2 := relayEval_mem_Icc (α₁ := α.1) (α₂ := α.2) (u := M) (t := t) (hr₀_bdd α hα)
      linarith [h1.1, h2.2]
  have hcomp_ne : (Icc 0 t).Nonempty := ⟨0, ⟨le_rfl, ht⟩⟩
  obtain ⟨τ_min, hτ_min_mem, hτ_min⟩ := isCompact_Icc.exists_isMinOn hcomp_ne hm_cont
  obtain ⟨τ_max, hτ_max_mem, hτ_max⟩ := isCompact_Icc.exists_isMaxOn hcomp_ne hm_cont
  let m_min := m τ_min
  let m_max := m τ_max
  let a : ℝ := max 0 (min 1 m_min)
  have ha_nonneg : 0 ≤ a := le_max_left _ _
  have ha_le_one : a ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have hZm_ge_a : ∀ α ∈ Zm, a ≤ α.1 := by
    intro α ⟨hα, _, t₁, ht₁, hm₁, _⟩
    have hmin_le : m_min ≤ α.1 := (hτ_min ht₁).trans hm₁
    exact max_le hα.1 ((min_le_right _ _).trans hmin_le)
  have hUm_Ioo : ∀ α ∈ Um, ∀ τ ∈ Icc 0 t, m τ ∈ Ioo α.1 α.2 := by
    intro α ⟨hα, hnot⟩
    have hn0 : ¬ relayResetZero α.1 α.2 m t := fun hz ↦ hnot (Or.inr ⟨hα, hα.2.1, hz⟩)
    have hn1 : ¬ relayResetOne α.1 α.2 m t := fun ho ↦ hnot (Or.inl ⟨hα, hα.2.1, ho⟩)
    exact mem_Ioo_of_not_reset hm_cont hn0 hn1
  have hUm_diff_sub : Um \ UM ⊆ Icc 0 a ×ˢ Icc m_max (m_max + δ) := by
    rintro α ⟨hUm, hUM⟩
    have hα : α ∈ dom := hUm.1
    have hmid := hUm_Ioo α hUm
    have hlt_min : α.1 < m_min := (hmid τ_min hτ_min_mem).1
    have hgt_max : m_max < α.2 := (hmid τ_max hτ_max_mem).2
    have ha1 : α.1 ≤ a := (lt_min (hα.2.1.trans_le hα.2.2) hlt_min).le.trans (le_max_right _ _)
    have hOM : α ∈ OM := by
      by_contra hnotOM
      by_cases hZM : α ∈ ZM
      · exact hUm.2 (Or.inr (hZM_sub hZM))
      · exact hUM ⟨hα, by rintro (h | h) <;> contradiction⟩
    rcases hOM with ⟨_, _, t₁, ht₁, hM₁, _⟩
    have hle_max : α.2 ≤ m_max + δ := by
      have : m t₁ ≤ m_max := hτ_max ht₁
      dsimp [M] at hM₁
      linarith
    exact ⟨⟨hα.1, ha1⟩, ⟨hgt_max.le, hle_max⟩⟩
  have hvol_U : volume (Um \ UM) ≤ ENNReal.ofReal (a * δ) := by
    refine (measure_mono hUm_diff_sub).trans ?_
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc, sub_zero,
      show m_max + δ - m_max = δ by ring, ← ENNReal.ofReal_mul ha_nonneg]
  let S₁ : Set (ℝ × ℝ) := Zm ∩ {α | α.2 ≤ 1 - δ}
  let S₂ : Set (ℝ × ℝ) := Zm ∩ {α | 1 - δ < α.2}
  have hS₁_sub : S₁ ⊆ (fun α : ℝ × ℝ ↦ (δ, δ) + α) ⁻¹' ZM := by
    rintro ⟨α₁, α₂⟩ ⟨⟨hα, _, t₁, ht₁, hm₁, hlt'⟩, hleδ⟩
    change (δ + α₁, δ + α₂) ∈ ZM
    dsimp [dom] at hα
    have hα1 : 0 ≤ α₁ := hα.1
    have hα2 : α₂ ≤ 1 - δ := hleδ
    refine ⟨⟨by linarith, by linarith, by linarith⟩, by linarith, t₁, ht₁,
      by dsimp [M]; linarith, fun τ hτ ↦ by dsimp [M]; linarith [hlt' τ hτ]⟩
  have hS₁_vol : volume S₁ ≤ volume ZM := by
    calc volume S₁ ≤ volume ((fun α : ℝ × ℝ ↦ (δ, δ) + α) ⁻¹' ZM) := measure_mono hS₁_sub
      _ = volume ZM := by rw [Measure.volume_eq_prod, measure_preimage_add]
  have hS₂_sub : S₂ ⊆ Icc a 1 ×ˢ Icc (max 0 (1 - δ)) 1 := by
    rintro α ⟨hZm, hgtδ⟩
    have hα : α ∈ dom := hZm.1
    refine ⟨⟨hZm_ge_a α hZm, hα.2.1.le.trans hα.2.2⟩,
      ⟨max_le (hα.1.trans hα.2.1.le) hgtδ.le, hα.2.2⟩⟩
  have hS₂_vol : volume S₂ ≤ ENNReal.ofReal ((1 - a) * δ) := by
    refine (measure_mono hS₂_sub).trans ?_
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
      ← ENNReal.ofReal_mul (sub_nonneg.mpr ha_le_one)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (by linarith [le_max_right (0 : ℝ) (1 - δ)]) (sub_nonneg.mpr ha_le_one))
  have hZm_le_sum : volume Zm ≤ volume ZM + volume S₂ := by
    have hunion : Zm ⊆ S₁ ∪ S₂ := fun α hα ↦ by
      by_cases hle : α.2 ≤ 1 - δ
      · exact Or.inl ⟨hα, hle⟩
      · exact Or.inr ⟨hα, not_le.mp hle⟩
    exact (measure_mono hunion).trans ((measure_union_le S₁ S₂).trans (add_le_add_left hS₁_vol _))
  have hZM_ne_top : volume ZM ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    exact (measure_mono inter_subset_left).trans volume_unitPreisachDomain_le_one
  have hvol_Z : volume (Zm \ ZM) ≤ ENNReal.ofReal ((1 - a) * δ) := by
    rw [measure_sdiff hZM_sub hZM_m.nullMeasurableSet hZM_ne_top]
    exact (tsub_le_iff_left.mpr hZm_le_sum).trans hS₂_vol
  have hdiff_sub : dom \ G ⊆ (Zm \ ZM) ∪ (Um \ UM) := by
    intro α ⟨hα, hnotG⟩
    have hnotOm : α ∉ Om := fun h ↦ hnotG (Or.inl (Or.inl h))
    have hnotZM : α ∉ ZM := fun h ↦ hnotG (Or.inl (Or.inr h))
    have hnotU : α ∉ Um ∩ UM := fun h ↦ hnotG (Or.inr h)
    by_cases hZm : α ∈ Zm
    · exact Or.inl ⟨hZm, hnotZM⟩
    · have hUm : α ∈ Um := ⟨hα, by rintro (h | h) <;> contradiction⟩
      exact Or.inr ⟨hUm, fun hUM ↦ hnotU ⟨hUm, hUM⟩⟩
  have hvol_diff : volume (dom \ G) ≤ ENNReal.ofReal δ := by
    calc volume (dom \ G) ≤ volume (Zm \ ZM) + volume (Um \ UM) :=
          (measure_mono hdiff_sub).trans (measure_union_le _ _)
      _ ≤ ENNReal.ofReal ((1 - a) * δ) + ENNReal.ofReal (a * δ) := add_le_add hvol_Z hvol_U
      _ = ENNReal.ofReal δ := by
          rw [← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr ha_le_one) hδ_nonneg)
            (mul_nonneg ha_nonneg hδ_nonneg)]
          congr 1
          ring
  have hdomG_meas : MeasurableSet (dom \ G) := measurableSet_unitPreisachDomain.diff hG_m
  have hint_diff : IntegrableOn (fun α ↦
      |relayEval α.1 α.2 (r₀_fn α) u t - relayEval α.1 α.2 (r₀_fn α) v t|) dom volume := by
    have hm1 := measurable_preisachState measurableSet_unitPreisachDomain
      (fun _ h ↦ h.2.1) hr₀_m hu
    have hm2 := measurable_preisachState measurableSet_unitPreisachDomain
      (fun _ h ↦ h.2.1) hr₀_m hv
    refine (integrable_const (1 : ℝ) : Integrable _ (volume.restrict dom)).mono ?_ ?_
    · refine AEStronglyMeasurable.congr (hm1.sub hm2).norm.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_unitPreisachDomain] with α hα
      have hα' : α ∈ unitPreisachDomain := hα
      simp only [Pi.sub_apply, preisachState_eq_relayEval hα', Real.norm_eq_abs]
    · filter_upwards [ae_restrict_mem measurableSet_unitPreisachDomain] with α hα
      have h1 := relayEval_mem_Icc (α₁ := α.1) (α₂ := α.2) (u := u) (t := t) (hr₀_bdd α hα)
      have h2 := relayEval_mem_Icc (α₁ := α.1) (α₂ := α.2) (u := v) (t := t) (hr₀_bdd α hα)
      rw [Real.norm_eq_abs, abs_abs, norm_one, abs_le]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  calc ∫ α in dom, |relayEval α.1 α.2 (r₀_fn α) u t - relayEval α.1 α.2 (r₀_fn α) v t|
      ≤ ∫ α in dom, (dom \ G).indicator (fun _ ↦ (1 : ℝ)) α := by
        refine setIntegral_mono_on hint_diff (unitPreisach_integrable_indicator hdomG_meas)
          measurableSet_unitPreisachDomain fun α hα ↦ (hdiff_le α hα).trans (hRM_m_ind α hα)
    _ = (volume (dom ∩ (dom \ G))).toReal := by
        rw [setIntegral_indicator hdomG_meas, setIntegral_const, smul_eq_mul, mul_one,
          Measure.real_def]
    _ = (volume (dom \ G)).toReal := by
        congr 2
        exact inter_eq_self_of_subset_right sdiff_subset
    _ ≤ (ENNReal.ofReal δ).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_diff
    _ = δ := ENNReal.toReal_ofReal hδ_nonneg

/-- **Sharp $L^1(\Pi)$ relay difference bound**: for measurable `[0, 1]`-valued initial states
`r₀₁, r₀₂` on `unitPreisachDomain` and continuous inputs `u, v` on `[0, t]` (`t ≥ 0`) with
`|u τ - v τ| ≤ δ`, the $L^1(\Pi)$ distance of evolved relay states is at most
`∫ α in Π, |r₀₁ α - r₀₂ α| + δ`. -/
theorem unitPreisach_l1_relayEval_sub_le {u v : ℝ → ℝ} {r₀₁ r₀₂ : ℝ × ℝ → ℝ}
    {t δ : ℝ} (ht : 0 ≤ t) (hr₁ : Measurable r₀₁) (hr₂ : Measurable r₀₂)
    (hb₁ : ∀ α ∈ unitPreisachDomain, r₀₁ α ∈ Icc (0 : ℝ) 1)
    (hb₂ : ∀ α ∈ unitPreisachDomain, r₀₂ α ∈ Icc (0 : ℝ) 1)
    (hu : ContinuousOn u (Icc 0 t)) (hv : ContinuousOn v (Icc 0 t))
    (huv : ∀ τ ∈ Icc 0 t, |u τ - v τ| ≤ δ) :
    ∫ α in unitPreisachDomain,
        |relayEval α.1 α.2 (r₀₁ α) u t - relayEval α.1 α.2 (r₀₂ α) v t| ≤
      (∫ α in unitPreisachDomain, |r₀₁ α - r₀₂ α|) + δ := by
  let R₁ : ℝ × ℝ → ℝ := fun α ↦ relayEval α.1 α.2 (r₀₁ α) u t
  let R₁₂ : ℝ × ℝ → ℝ := fun α ↦ relayEval α.1 α.2 (r₀₂ α) u t
  let R₂ : ℝ × ℝ → ℝ := fun α ↦ relayEval α.1 α.2 (r₀₂ α) v t
  have htri : ∀ α ∈ unitPreisachDomain, |R₁ α - R₂ α| ≤ |R₁ α - R₁₂ α| + |R₁₂ α - R₂ α| :=
    fun α _ ↦ abs_sub_le (R₁ α) (R₁₂ α) (R₂ α)
  have hinit : ∀ α ∈ unitPreisachDomain, |R₁ α - R₁₂ α| ≤ |r₀₁ α - r₀₂ α| := by
    intro α _
    by_cases h0 : relayResetZero α.1 α.2 u t
    · simp [R₁, R₁₂, relayEval_of_resetZero h0]
    · by_cases h1 : relayResetOne α.1 α.2 u t
      · simp [R₁, R₁₂, relayEval_def, h0, h1]
      · simp [R₁, R₁₂, relayEval_of_not_reset h0 h1]
  have hint_fn : ∀ {f : ℝ × ℝ → ℝ} {w : ℝ → ℝ}, Measurable f →
      (∀ α ∈ unitPreisachDomain, f α ∈ Icc (0 : ℝ) 1) → ContinuousOn w (Icc 0 t) →
      IntegrableOn (fun α ↦ relayEval α.1 α.2 (f α) w t) unitPreisachDomain volume := by
    intro f w hf hfb hw
    refine (integrable_const (1 : ℝ) : Integrable _ (volume.restrict unitPreisachDomain)).mono
      ?_ ?_
    · refine AEStronglyMeasurable.congr
        (measurable_preisachState measurableSet_unitPreisachDomain
          (fun _ h ↦ h.2.1) hf hw).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_unitPreisachDomain] with α hα
      rw [preisachState_eq_relayEval hα]
    · filter_upwards [ae_restrict_mem measurableSet_unitPreisachDomain] with α hα
      have hm := relayEval_mem_Icc (α₁ := α.1) (α₂ := α.2) (u := w) (t := t) (hfb α hα)
      rw [Real.norm_eq_abs, norm_one, abs_of_nonneg hm.1]
      exact hm.2
  have hI₁ : IntegrableOn (fun α ↦ |R₁ α - R₂ α|) unitPreisachDomain volume :=
    ((hint_fn hr₁ hb₁ hu).sub (hint_fn hr₂ hb₂ hv)).norm
  have hI₂ : IntegrableOn (fun α ↦ |r₀₁ α - r₀₂ α|) unitPreisachDomain volume :=
    unitPreisach_integrable_abs_sub hr₁ hr₂ hb₁ hb₂
  have hI₃ : IntegrableOn (fun α ↦ |R₁₂ α - R₂ α|) unitPreisachDomain volume :=
    ((hint_fn hr₂ hb₂ hu).sub (hint_fn hr₂ hb₂ hv)).norm
  have hstep1 : ∫ α in unitPreisachDomain, |R₁ α - R₂ α| ≤
      ∫ α in unitPreisachDomain, (|r₀₁ α - r₀₂ α| + |R₁₂ α - R₂ α|) := by
    refine setIntegral_mono_on hI₁ (hI₂.add hI₃) measurableSet_unitPreisachDomain fun α hα ↦ ?_
    exact (htri α hα).trans (add_le_add_left (hinit α hα) _)
  rw [integral_add hI₂ hI₃] at hstep1
  exact hstep1.trans (add_le_add le_rfl (unitPreisach_l1_envelope_le ht hr₂ hb₂ hu hv huv))

/-- Corollary of `unitPreisach_l1_relayEval_sub_le` written directly for `preisachState`. -/
theorem unitPreisach_l1_preisachState_sub_le {u v : ℝ → ℝ} {r₀₁ r₀₂ : ℝ × ℝ → ℝ}
    {t δ : ℝ} (ht : 0 ≤ t) (hr₁ : Measurable r₀₁) (hr₂ : Measurable r₀₂)
    (hb₁ : ∀ α ∈ unitPreisachDomain, r₀₁ α ∈ Icc (0 : ℝ) 1)
    (hb₂ : ∀ α ∈ unitPreisachDomain, r₀₂ α ∈ Icc (0 : ℝ) 1)
    (hu : ContinuousOn u (Icc 0 t)) (hv : ContinuousOn v (Icc 0 t))
    (huv : ∀ τ ∈ Icc 0 t, |u τ - v τ| ≤ δ) :
    ∫ α in unitPreisachDomain,
        |preisachState unitPreisachDomain r₀₁ u t α -
          preisachState unitPreisachDomain r₀₂ v t α| ≤
      (∫ α in unitPreisachDomain, |r₀₁ α - r₀₂ α|) + δ := by
  have hcongr : ∫ α in unitPreisachDomain,
        |preisachState unitPreisachDomain r₀₁ u t α -
          preisachState unitPreisachDomain r₀₂ v t α| =
      ∫ α in unitPreisachDomain,
        |relayEval α.1 α.2 (r₀₁ α) u t - relayEval α.1 α.2 (r₀₂ α) v t| :=
    setIntegral_congr_fun measurableSet_unitPreisachDomain fun α hα ↦ by
      simp only [preisachState_eq_relayEval hα]
  rw [hcongr]
  exact unitPreisach_l1_relayEval_sub_le ht hr₁ hr₂ hb₁ hb₂ hu hv huv

end L1DifferenceBound

/-! ### 3. $L^1(P)$ State Realization, Output Lipschitz Bounds, and Time Continuity -/

section PreisachLpAndContinuity

/-- **Banach-space Preisach state operator** returning a canonical vector in
`MeasureTheory.Lp ℝ 1 (volume.restrict P)`. -/
noncomputable def preisachStateLp (P : Set (ℝ × ℝ))
    (r₀ : MeasureTheory.Lp ℝ 1 (volume.restrict P)) (u : ℝ → ℝ) (t : ℝ) :
    MeasureTheory.Lp ℝ 1 (volume.restrict P) := by
  classical
  exact if h : MemLp (fun α ↦ relayEval α.1 α.2 (r₀ α) u t) 1 (volume.restrict P) then
    h.toLp (fun α ↦ relayEval α.1 α.2 (r₀ α) u t)
  else 0

/-- Defining equality for `PaperLib.Dynamics.preisachStateLp`. -/
theorem preisachStateLp_def (P : Set (ℝ × ℝ))
    (r₀ : MeasureTheory.Lp ℝ 1 (volume.restrict P)) (u : ℝ → ℝ) (t : ℝ) :
    preisachStateLp P r₀ u t = by
      classical
      exact if h : MemLp (fun α ↦ relayEval α.1 α.2 (r₀ α) u t) 1 (volume.restrict P) then
        h.toLp (fun α ↦ relayEval α.1 α.2 (r₀ α) u t)
      else 0 := by
  unfold preisachStateLp
  rfl

/-- **Banach-space Preisach output operator** driven by an initial vector in `L¹(P)`. -/
@[expose]
noncomputable def preisachOutputLp (P : Set (ℝ × ℝ)) (q : ℝ × ℝ → ℝ)
    (r₀ : MeasureTheory.Lp ℝ 1 (volume.restrict P)) (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ α in P, q α * relayEval α.1 α.2 (r₀ α) u t

/-- Defining equality for `PaperLib.Dynamics.preisachOutputLp`. -/
theorem preisachOutputLp_def (P : Set (ℝ × ℝ)) (q : ℝ × ℝ → ℝ)
    (r₀ : MeasureTheory.Lp ℝ 1 (volume.restrict P)) (u : ℝ → ℝ) (t : ℝ) :
    preisachOutputLp P q r₀ u t = ∫ α in P, q α * relayEval α.1 α.2 (r₀ α) u t := rfl

/-- Instantaneous weighted **Preisach integral functional** on `MeasureTheory.Lp ℝ 1
(volume.restrict P)`. -/
@[expose]
noncomputable def preisachStateIntegral (P : Set (ℝ × ℝ)) (q : ℝ × ℝ → ℝ)
    (r : MeasureTheory.Lp ℝ 1 (volume.restrict P)) : ℝ :=
  ∫ α in P, q α * r α

/-- Defining equality for `PaperLib.Dynamics.preisachStateIntegral`. -/
theorem preisachStateIntegral_def (P : Set (ℝ × ℝ)) (q : ℝ × ℝ → ℝ)
    (r : MeasureTheory.Lp ℝ 1 (volume.restrict P)) :
    preisachStateIntegral P q r = ∫ α in P, q α * r α := rfl

/-- Constant inputs leave a compatible relay state fixed. -/
theorem relayEval_const {α₁ α₂ c r₀ t : ℝ} (hc : IsRelayCompatible α₁ α₂ c r₀) :
    relayEval α₁ α₂ r₀ (fun _ ↦ c) t = r₀ := by
  classical
  rw [relayEval_def]
  split_ifs with h0 h1
  · rcases h0 with ⟨_, _, hle, _⟩; exact (hc.eq_zero_of_le hle).symm
  · rcases h1 with ⟨_, _, hge, _⟩; exact (hc.eq_one_of_le hge).symm
  · rfl

/-- `L¹(P)` membership of `α ↦ relayEval α.1 α.2 (r₀ α) u t` for any `r₀ ∈ L¹(P)` and continuous
input `u` on `[0, t]`. -/
theorem memLp_relayEval_of_lp {P : Set (ℝ × ℝ)} (hP : MeasurableSet P)
    (hP_lt : ∀ α ∈ P, α.1 < α.2) [IsFiniteMeasure (volume.restrict P)]
    (r₀ : MeasureTheory.Lp ℝ 1 (volume.restrict P)) {u : ℝ → ℝ} {t : ℝ}
    (hu : ContinuousOn u (Icc 0 t)) :
    MemLp (fun α ↦ relayEval α.1 α.2 (r₀ α) u t) 1 (volume.restrict P) := by
  let g : ℝ × ℝ → ℝ := (Lp.aestronglyMeasurable r₀).mk r₀
  have hg_meas : Measurable g := (Lp.aestronglyMeasurable r₀).stronglyMeasurable_mk.measurable
  have hg_ae : (r₀ : ℝ × ℝ → ℝ) =ᵐ[volume.restrict P] g :=
    (Lp.aestronglyMeasurable r₀).ae_eq_mk
  have haesm : AEStronglyMeasurable (fun α ↦ relayEval α.1 α.2 (r₀ α) u t)
      (volume.restrict P) := by
    refine AEStronglyMeasurable.congr
      (measurable_indicator_relayEval hP hP_lt hg_meas hu).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hP, hg_ae] with α hα hga
    rw [indicator_of_mem hα, hga]
  have hr₀_int : Integrable (fun α ↦ ‖r₀ α‖) (volume.restrict P) :=
    (memLp_one_iff_integrable.mp (Lp.memLp r₀)).norm
  have hint_bound : Integrable (fun α ↦ (1 : ℝ) + ‖r₀ α‖) (volume.restrict P) :=
    (integrable_const (1 : ℝ)).add hr₀_int
  have hint_norm : Integrable (fun α ↦ relayEval α.1 α.2 (r₀ α) u t) (volume.restrict P) := by
    refine hint_bound.mono haesm ?_
    filter_upwards with α
    have hnorm_le : ‖relayEval α.1 α.2 (r₀ α) u t‖ ≤ 1 + ‖r₀ α‖ := by
      classical
      rw [relayEval_def]
      split_ifs
      · simp only [norm_zero]; linarith [norm_nonneg (r₀ α)]
      · simp only [norm_one]; linarith [norm_nonneg (r₀ α)]
      · linarith
    exact hnorm_le.trans_eq (Real.norm_of_nonneg (by positivity)).symm
  exact memLp_one_iff_integrable.mpr hint_norm

/-- Almost-everywhere evaluation formula for `preisachStateLp` along continuous inputs. -/
theorem coeFn_preisachStateLp {P : Set (ℝ × ℝ)} (hP : MeasurableSet P)
    (hP_lt : ∀ α ∈ P, α.1 < α.2) [IsFiniteMeasure (volume.restrict P)]
    (r₀ : MeasureTheory.Lp ℝ 1 (volume.restrict P)) {u : ℝ → ℝ} {t : ℝ}
    (hu : ContinuousOn u (Icc 0 t)) :
    (preisachStateLp P r₀ u t : ℝ × ℝ → ℝ) =ᵐ[volume.restrict P]
      fun α ↦ relayEval α.1 α.2 (r₀ α) u t := by
  classical
  have hmem := memLp_relayEval_of_lp hP hP_lt r₀ hu
  have heq : preisachStateLp P r₀ u t = hmem.toLp (fun α ↦ relayEval α.1 α.2 (r₀ α) u t) := by
    rw [preisachStateLp_def, dite_eq_left_of_eq_true (eq_true hmem)]
  rw [heq]
  exact hmem.coeFn_toLp

/-- Compatibility propagation in `L¹(P)` along continuous inputs on `[0, t]`. -/
theorem isPreisachStateLp_preisachStateLp {P : Set (ℝ × ℝ)} (hP : MeasurableSet P)
    (hP_lt : ∀ α ∈ P, α.1 < α.2) [IsFiniteMeasure (volume.restrict P)]
    {r₀ : MeasureTheory.Lp ℝ 1 (volume.restrict P)} {u : ℝ → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hu : ContinuousOn u (Icc 0 t)) (hr₀ : IsPreisachStateLp P (u 0) r₀) :
    IsPreisachStateLp P (u t) (preisachStateLp P r₀ u t) := by
  rw [isPreisachStateLp_iff]
  filter_upwards [ae_restrict_mem hP, hr₀, coeFn_preisachStateLp hP hP_lt r₀ hu]
    with α hα hc heq
  rw [heq]
  exact isRelayCompatible_relayEval (hP_lt α hα) ht hc

/-- At `t = 0`, `preisachStateLp` returns `r₀` whenever `IsPreisachStateLp P (u 0) r₀`. -/
theorem preisachStateLp_zero {P : Set (ℝ × ℝ)} (hP : MeasurableSet P)
    (hP_lt : ∀ α ∈ P, α.1 < α.2) [IsFiniteMeasure (volume.restrict P)]
    {r₀ : MeasureTheory.Lp ℝ 1 (volume.restrict P)} {u : ℝ → ℝ}
    (hr₀ : IsPreisachStateLp P (u 0) r₀) :
    preisachStateLp P r₀ u 0 = r₀ := by
  have hu0 : ContinuousOn u (Icc (0 : ℝ) 0) := by
    intro x hx
    have hx0 : x = 0 := le_antisymm hx.2 hx.1
    rw [Metric.continuousWithinAt_iff]
    exact fun ε hε ↦ ⟨1, zero_lt_one, fun {y} hy _ ↦ by
      have hy0 : y = 0 := le_antisymm hy.2 hy.1
      simpa [hx0, hy0] using hε⟩
  refine Lp.ext ?_
  filter_upwards [coeFn_preisachStateLp hP hP_lt r₀ hu0, hr₀] with α heq hc
  rw [heq, relayEval_zero hc]

/-- Intertwining `IsPreisachState.toLp` with `preisachStateLp`. -/
theorem preisachStateLp_toLp {P : Set (ℝ × ℝ)} (hP : MeasurableSet P)
    (hP_lt : ∀ α ∈ P, α.1 < α.2) [IsFiniteMeasure (volume.restrict P)]
    {r₀ : ℝ × ℝ → ℝ} {u : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hu : ContinuousOn u (Icc 0 t)) (hr₀ : IsPreisachState P (u 0) r₀) :
    preisachStateLp P (hr₀.toLp hP) u t =
      (isPreisachState_preisachState hP hP_lt ht hu hr₀).toLp hP := by
  refine Lp.ext ?_
  filter_upwards [ae_restrict_mem hP,
    coeFn_preisachStateLp hP hP_lt (hr₀.toLp hP) hu,
    hr₀.coeFn_toLp hP,
    (isPreisachState_preisachState hP hP_lt ht hu hr₀).coeFn_toLp hP]
    with α hα h1 h2 h3
  rw [h1, h3, preisachState_eq_relayEval hα, h2]

/-- Volterra causality for `preisachStateLp`. -/
theorem preisachStateLp_congr {P : Set (ℝ × ℝ)} (hP : MeasurableSet P)
    (hP_lt : ∀ α ∈ P, α.1 < α.2) [IsFiniteMeasure (volume.restrict P)]
    {r₀ r₁ : MeasureTheory.Lp ℝ 1 (volume.restrict P)} (hr : r₀ = r₁)
    {u v : ℝ → ℝ} {t : ℝ} (hu : ContinuousOn u (Icc 0 t))
    (huv : ∀ τ ∈ Icc 0 t, u τ = v τ) :
    preisachStateLp P r₀ u t = preisachStateLp P r₁ v t := by
  subst hr
  have hv : ContinuousOn v (Icc 0 t) := hu.congr fun τ hτ ↦ (huv τ hτ).symm
  refine Lp.ext ?_
  filter_upwards [coeFn_preisachStateLp hP hP_lt r₀ hu,
    coeFn_preisachStateLp hP hP_lt r₀ hv] with α h1 h2
  rw [h1, h2, relayEval_congr huv]

/-- Semigroup law in `L¹(P)` for `preisachStateLp`. -/
theorem preisachStateLp_semigroup {P : Set (ℝ × ℝ)} (hP : MeasurableSet P)
    (hP_lt : ∀ α ∈ P, α.1 < α.2) [IsFiniteMeasure (volume.restrict P)]
    (r₀ : MeasureTheory.Lp ℝ 1 (volume.restrict P)) {u : ℝ → ℝ} {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (hu : ContinuousOn u (Icc 0 t)) :
    preisachStateLp P (preisachStateLp P r₀ u s) (fun τ ↦ u (s + τ)) (t - s) =
      preisachStateLp P r₀ u t := by
  have hus : ContinuousOn u (Icc 0 s) := hu.mono (Icc_subset_Icc_right hst)
  have hu_shift : ContinuousOn (fun τ ↦ u (s + τ)) (Icc 0 (t - s)) :=
    hu.comp (continuous_const.add continuous_id).continuousOn
      fun τ hτ ↦ ⟨add_nonneg hs hτ.1, by linarith [hτ.2]⟩
  refine Lp.ext ?_
  filter_upwards [ae_restrict_mem hP,
    coeFn_preisachStateLp hP hP_lt (preisachStateLp P r₀ u s) hu_shift,
    coeFn_preisachStateLp hP hP_lt r₀ hus,
    coeFn_preisachStateLp hP hP_lt r₀ hu] with α hα h1 h2 h3
  rw [h1, h2, h3, relayEval_semigroup (hP_lt α hα) hs hst hu]

/-- Rate independence in `L¹(P)` for `preisachStateLp`. -/
theorem preisachStateLp_comp_monotoneOn {P : Set (ℝ × ℝ)} (hP : MeasurableSet P)
    (hP_lt : ∀ α ∈ P, α.1 < α.2) [IsFiniteMeasure (volume.restrict P)]
    (r₀ : MeasureTheory.Lp ℝ 1 (volume.restrict P)) {u φ : ℝ → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hφ_zero : φ 0 = 0) (hφ_mono : MonotoneOn φ (Icc 0 t))
    (hφ_cont : ContinuousOn φ (Icc 0 t)) (hu : ContinuousOn u (Icc 0 (φ t))) :
    preisachStateLp P r₀ (u ∘ φ) t = preisachStateLp P r₀ u (φ t) := by
  have hcomp : ContinuousOn (u ∘ φ) (Icc 0 t) :=
    hu.comp hφ_cont fun τ hτ ↦
      ⟨hφ_zero ▸ hφ_mono ⟨le_rfl, ht⟩ hτ hτ.1, hφ_mono hτ ⟨ht, le_rfl⟩ hτ.2⟩
  refine Lp.ext ?_
  filter_upwards [ae_restrict_mem hP,
    coeFn_preisachStateLp hP hP_lt r₀ hcomp,
    coeFn_preisachStateLp hP hP_lt r₀ hu] with α hα h1 h2
  rw [h1, h2, relayEval_comp_monotoneOn (hP_lt α hα) ht hφ_zero hφ_mono hφ_cont]

/-- Constant input at `u₀` fixes any `IsPreisachStateLp P u₀ r₀`. -/
theorem preisachStateLp_const {P : Set (ℝ × ℝ)} (hP : MeasurableSet P)
    (hP_lt : ∀ α ∈ P, α.1 < α.2) [IsFiniteMeasure (volume.restrict P)]
    {r₀ : MeasureTheory.Lp ℝ 1 (volume.restrict P)} {c t : ℝ}
    (hr₀ : IsPreisachStateLp P c r₀) :
    preisachStateLp P r₀ (fun _ ↦ c) t = r₀ := by
  refine Lp.ext ?_
  filter_upwards [coeFn_preisachStateLp hP hP_lt r₀ continuousOn_const, hr₀] with α h1 hc
  rw [h1, relayEval_const hc]

/-- Identification of `preisachOutputLp P q (hr₀.toLp hP) u t` with `preisachOutput P q r₀ u t`. -/
theorem preisachOutputLp_eq_preisachOutput {P : Set (ℝ × ℝ)} (hP : MeasurableSet P)
    [IsFiniteMeasure (volume.restrict P)] (q : ℝ × ℝ → ℝ) {r₀ : ℝ × ℝ → ℝ} {u : ℝ → ℝ}
    (hr₀ : IsPreisachState P (u 0) r₀) (t : ℝ) :
    preisachOutputLp P q (hr₀.toLp hP) u t = preisachOutput P q r₀ u t := by
  refine integral_congr_ae ?_
  filter_upwards [hr₀.coeFn_toLp hP] with α heq
  rw [heq]

/-- Identification of `preisachOutputLp P q r₀ u t` with `preisachStateIntegral P q` evaluated
at `preisachStateLp P r₀ u t`. -/
theorem preisachOutputLp_eq_integral_preisachStateLp {P : Set (ℝ × ℝ)} (hP : MeasurableSet P)
    (hP_lt : ∀ α ∈ P, α.1 < α.2) [IsFiniteMeasure (volume.restrict P)]
    (q : ℝ × ℝ → ℝ) (r₀ : MeasureTheory.Lp ℝ 1 (volume.restrict P)) {u : ℝ → ℝ} {t : ℝ}
    (hu : ContinuousOn u (Icc 0 t)) :
    preisachOutputLp P q r₀ u t = preisachStateIntegral P q (preisachStateLp P r₀ u t) := by
  refine integral_congr_ae ?_
  filter_upwards [coeFn_preisachStateLp hP hP_lt r₀ hu] with α heq
  rw [heq]

/-- At `t = 0`, `preisachOutputLp` reduces to `preisachStateIntegral P q r₀`. -/
theorem preisachOutputLp_zero {P : Set (ℝ × ℝ)}
    (q : ℝ × ℝ → ℝ) {r₀ : MeasureTheory.Lp ℝ 1 (volume.restrict P)} {u : ℝ → ℝ}
    (hr₀ : IsPreisachStateLp P (u 0) r₀) :
    preisachOutputLp P q r₀ u 0 = preisachStateIntegral P q r₀ := by
  refine integral_congr_ae ?_
  filter_upwards [hr₀] with α hc
  rw [relayEval_zero hc]

/-- Almost-everywhere `[0, 1]`-valuedness of any `IsPreisachStateLp P u₀ r`. -/
theorem IsPreisachStateLp.ae_mem_Icc {P : Set (ℝ × ℝ)} {u₀ : ℝ}
    {r : MeasureTheory.Lp ℝ 1 (volume.restrict P)} (hr : IsPreisachStateLp P u₀ r) :
    ∀ᵐ α ∂(volume.restrict P), r α ∈ Icc (0 : ℝ) 1 := by
  filter_upwards [hr] with α hc
  exact hc.mem_Icc

/-- Semigroup identity for `preisachOutputLp`. -/
theorem preisachOutputLp_semigroup {P : Set (ℝ × ℝ)} (hP : MeasurableSet P)
    (hP_lt : ∀ α ∈ P, α.1 < α.2) [IsFiniteMeasure (volume.restrict P)]
    (q : ℝ × ℝ → ℝ) (r₀ : MeasureTheory.Lp ℝ 1 (volume.restrict P)) {u : ℝ → ℝ} {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (hu : ContinuousOn u (Icc 0 t)) :
    preisachOutputLp P q (preisachStateLp P r₀ u s) (fun τ ↦ u (s + τ)) (t - s) =
      preisachOutputLp P q r₀ u t := by
  have hus : ContinuousOn u (Icc 0 s) := hu.mono (Icc_subset_Icc_right hst)
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem hP, coeFn_preisachStateLp hP hP_lt r₀ hus] with α hα heq
  rw [heq, relayEval_semigroup (hP_lt α hα) hs hst hu]

/-- Lipschitz bound for `preisachStateIntegral` on `L¹(P)` with Lipschitz constant
`densitySup P q`. -/
theorem preisachStateIntegral_sub_abs_le {P : Set (ℝ × ℝ)} {q : ℝ × ℝ → ℝ}
    (hq : IsPreisachDensity P q) (r₁ r₂ : MeasureTheory.Lp ℝ 1 (volume.restrict P)) :
    |preisachStateIntegral P q r₁ - preisachStateIntegral P q r₂| ≤
      densitySup P q * dist r₁ r₂ := by
  have hint_prod : ∀ r : MeasureTheory.Lp ℝ 1 (volume.restrict P),
      IntegrableOn (fun α ↦ q α * r α) P volume := by
    intro r
    have hr_int : Integrable (r : ℝ × ℝ → ℝ) (volume.restrict P) :=
      memLp_one_iff_integrable.mp (Lp.memLp r)
    refine (hr_int.norm.const_mul (densitySup P q)).mono
      (hq.measurable.aestronglyMeasurable.mul (Lp.aestronglyMeasurable r)) ?_
    filter_upwards [ae_restrict_mem hq.measurableSet] with α hα
    have hds : 0 ≤ densitySup P q := hq.densitySup_pos.le
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hq.nonneg hα), Real.norm_of_nonneg
      (mul_nonneg hds (norm_nonneg _)), Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hq.le_densitySup hα) (abs_nonneg _)
  have hint_diff : Integrable (fun α ↦ q α * (r₁ α - r₂ α)) (volume.restrict P) := by
    refine ((hint_prod r₁).sub (hint_prod r₂)).congr ?_
    filter_upwards with α
    exact (mul_sub (q α) (r₁ α) (r₂ α)).symm
  have hsub_eq : preisachStateIntegral P q r₁ - preisachStateIntegral P q r₂ =
      ∫ α in P, q α * (r₁ α - r₂ α) := by
    rw [preisachStateIntegral_def, preisachStateIntegral_def,
      ← integral_sub (hint_prod r₁) (hint_prod r₂)]
    refine integral_congr_ae (ae_of_all _ fun α ↦ by ring)
  have hnorm_diff : Integrable (fun α ↦ densitySup P q * |r₁ α - r₂ α|) (volume.restrict P) := by
    have h12 : Integrable (fun α ↦ |r₁ α - r₂ α|) (volume.restrict P) := by
      refine (memLp_one_iff_integrable.mp (Lp.memLp (r₁ - r₂))).norm.congr ?_
      filter_upwards [Lp.coeFn_sub r₁ r₂] with α hα
      simpa [Real.norm_eq_abs] using congrArg (|·|) hα
    exact h12.const_mul (densitySup P q)
  rw [hsub_eq]
  calc |∫ α in P, q α * (r₁ α - r₂ α)|
      ≤ ∫ α in P, |q α * (r₁ α - r₂ α)| := by
        simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (fun α ↦ q α * (r₁ α - r₂ α))
    _ ≤ ∫ α in P, densitySup P q * |r₁ α - r₂ α| := by
        refine integral_mono_ae hint_diff.abs hnorm_diff ?_
        filter_upwards [ae_restrict_mem hq.measurableSet] with α hα
        rw [abs_mul, abs_of_nonneg (hq.nonneg hα)]
        exact mul_le_mul_of_nonneg_right (hq.le_densitySup hα) (abs_nonneg _)
    _ = densitySup P q * ∫ α in P, |r₁ α - r₂ α| := integral_const_mul _ _
    _ = densitySup P q * dist r₁ r₂ := by
        congr 1
        rw [L1.dist_eq_integral_dist]
        simp_rw [Real.dist_eq]

/-- Continuity of `preisachStateIntegral P q : L¹(P) → ℝ`. -/
theorem continuous_preisachStateIntegral {P : Set (ℝ × ℝ)} {q : ℝ × ℝ → ℝ}
    (hq : IsPreisachDensity P q) : Continuous (preisachStateIntegral P q) := by
  refine Metric.continuous_iff.mpr fun r₁ ε hε ↦ ?_
  let C := densitySup P q + 1
  have hC : 0 < C := by linarith [hq.densitySup_pos]
  refine ⟨ε / C, div_pos hε hC, fun {r₂} hr₂ ↦ ?_⟩
  rw [Real.dist_eq]
  have h1 := preisachStateIntegral_sub_abs_le hq r₂ r₁
  have h2 : densitySup P q * dist r₂ r₁ ≤ C * dist r₂ r₁ :=
    mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
  have h3 : C * dist r₂ r₁ < C * (ε / C) := mul_lt_mul_of_pos_left hr₂ hC
  have h4 : C * (ε / C) = ε := mul_div_cancel₀ ε hC.ne'
  linarith

private lemma ae_clamp_unit_Icc {P : Set (ℝ × ℝ)} (r : MeasureTheory.Lp ℝ 1 (volume.restrict P))
    (hr : ∀ᵐ α ∂(volume.restrict P), r α ∈ Icc (0 : ℝ) 1) :
    ∃ g : ℝ × ℝ → ℝ, Measurable g ∧ (∀ α, g α ∈ Icc (0 : ℝ) 1) ∧
      (r : ℝ × ℝ → ℝ) =ᵐ[volume.restrict P] g := by
  let raw : ℝ × ℝ → ℝ := (Lp.aestronglyMeasurable r).mk r
  have hraw_m : Measurable raw := (Lp.aestronglyMeasurable r).stronglyMeasurable_mk.measurable
  have hraw_ae : (r : ℝ × ℝ → ℝ) =ᵐ[volume.restrict P] raw :=
    (Lp.aestronglyMeasurable r).ae_eq_mk
  let g : ℝ × ℝ → ℝ := fun α ↦ max 0 (min 1 (raw α))
  refine ⟨g, measurable_const.max (measurable_const.min hraw_m), fun α ↦ ?_, ?_⟩
  · exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  · filter_upwards [hr, hraw_ae] with α hIcc hmk
    have hraw_mem : raw α ∈ Icc (0 : ℝ) 1 := hmk ▸ hIcc
    dsimp [g]
    rw [hmk, min_eq_right hraw_mem.2, max_eq_right hraw_mem.1]

/-- Sharp Lipschitz distance bound on `unitPreisachDomain` in `L¹(Π)`. -/
theorem dist_preisachStateLp_le
    {r₀₁ r₀₂ : MeasureTheory.Lp ℝ 1 (volume.restrict unitPreisachDomain)} {u v : ℝ → ℝ}
    {t δ : ℝ} (ht : 0 ≤ t)
    (hb₁ : ∀ᵐ α ∂(volume.restrict unitPreisachDomain), r₀₁ α ∈ Icc (0 : ℝ) 1)
    (hb₂ : ∀ᵐ α ∂(volume.restrict unitPreisachDomain), r₀₂ α ∈ Icc (0 : ℝ) 1)
    (hu : ContinuousOn u (Icc 0 t)) (hv : ContinuousOn v (Icc 0 t))
    (huv : ∀ τ ∈ Icc 0 t, |u τ - v τ| ≤ δ) :
    dist (preisachStateLp unitPreisachDomain r₀₁ u t)
        (preisachStateLp unitPreisachDomain r₀₂ v t) ≤ dist r₀₁ r₀₂ + δ := by
  obtain ⟨g₁, hg₁_m, hg₁_b, hg₁_ae⟩ := ae_clamp_unit_Icc r₀₁ hb₁
  obtain ⟨g₂, hg₂_m, hg₂_b, hg₂_ae⟩ := ae_clamp_unit_Icc r₀₂ hb₂
  have hdom_m := measurableSet_unitPreisachDomain
  have hdom_lt : ∀ α ∈ unitPreisachDomain, α.1 < α.2 := fun _ hα ↦ hα.2.1
  have hdist_lhs : dist (preisachStateLp unitPreisachDomain r₀₁ u t)
      (preisachStateLp unitPreisachDomain r₀₂ v t) =
      ∫ α in unitPreisachDomain,
        |relayEval α.1 α.2 (g₁ α) u t - relayEval α.1 α.2 (g₂ α) v t| := by
    rw [L1.dist_eq_integral_dist]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_preisachStateLp hdom_m hdom_lt r₀₁ hu,
      coeFn_preisachStateLp hdom_m hdom_lt r₀₂ hv, hg₁_ae, hg₂_ae] with α h1 h2 h3 h4
    rw [Real.dist_eq, h1, h2, h3, h4]
  have hdist_rhs : dist r₀₁ r₀₂ = ∫ α in unitPreisachDomain, |g₁ α - g₂ α| := by
    rw [L1.dist_eq_integral_dist]
    refine integral_congr_ae ?_
    filter_upwards [hg₁_ae, hg₂_ae] with α h3 h4
    rw [Real.dist_eq, h3, h4]
  rw [hdist_lhs, hdist_rhs]
  exact unitPreisach_l1_relayEval_sub_le ht hg₁_m hg₂_m
    (fun α _ ↦ hg₁_b α) (fun α _ ↦ hg₂_b α) hu hv huv

/-- Lipschitz bound for `preisachOutput` on `unitPreisachDomain` with respect to $L^1(\Pi)$
initial-state perturbation and uniform input perturbation. -/
theorem preisachOutput_sub_abs_le {q r₀₁ r₀₂ : ℝ × ℝ → ℝ} {u v : ℝ → ℝ} {t δ : ℝ}
    (hq : IsPreisachDensity unitPreisachDomain q) (ht : 0 ≤ t)
    (hr₁ : Measurable r₀₁) (hr₂ : Measurable r₀₂)
    (hb₁ : ∀ α ∈ unitPreisachDomain, r₀₁ α ∈ Icc (0 : ℝ) 1)
    (hb₂ : ∀ α ∈ unitPreisachDomain, r₀₂ α ∈ Icc (0 : ℝ) 1)
    (hu : ContinuousOn u (Icc 0 t)) (hv : ContinuousOn v (Icc 0 t))
    (huv : ∀ τ ∈ Icc 0 t, |u τ - v τ| ≤ δ) :
    |preisachOutput unitPreisachDomain q r₀₁ u t -
        preisachOutput unitPreisachDomain q r₀₂ v t| ≤
      densitySup unitPreisachDomain q *
        ((∫ α in unitPreisachDomain, |r₀₁ α - r₀₂ α|) + δ) := by
  have hint₁ := integrableOn_mul_relayEval hq hr₁ hb₁ hu
  have hint₂ := integrableOn_mul_relayEval hq hr₂ hb₂ hv
  have hsub : preisachOutput unitPreisachDomain q r₀₁ u t -
      preisachOutput unitPreisachDomain q r₀₂ v t =
      ∫ α in unitPreisachDomain,
        q α * (relayEval α.1 α.2 (r₀₁ α) u t - relayEval α.1 α.2 (r₀₂ α) v t) := by
    rw [preisachOutput_def, preisachOutput_def, ← integral_sub hint₁ hint₂]
    refine integral_congr_ae (ae_of_all _ fun α ↦ by ring)
  have hdom_m := measurableSet_unitPreisachDomain
  have hdom_lt : ∀ α ∈ unitPreisachDomain, α.1 < α.2 := fun _ hα ↦ hα.2.1
  have hm_R : Measurable (fun α ↦
      |preisachState unitPreisachDomain r₀₁ u t α -
        preisachState unitPreisachDomain r₀₂ v t α|) :=
    ((measurable_preisachState hdom_m hdom_lt hr₁ hu).sub
      (measurable_preisachState hdom_m hdom_lt hr₂ hv)).norm
  have hint_R : IntegrableOn (fun α ↦
      |relayEval α.1 α.2 (r₀₁ α) u t - relayEval α.1 α.2 (r₀₂ α) v t|)
      unitPreisachDomain volume := by
    refine (integrable_const (1 : ℝ) : Integrable _ (volume.restrict unitPreisachDomain)).mono
      ?_ ?_
    · refine hm_R.aestronglyMeasurable.congr ?_
      filter_upwards [ae_restrict_mem hdom_m] with α hα
      rw [preisachState_eq_relayEval hα, preisachState_eq_relayEval hα]
    · filter_upwards [ae_restrict_mem hdom_m] with α hα
      have h1 := relayEval_mem_Icc (α₁ := α.1) (α₂ := α.2) (u := u) (t := t) (hb₁ α hα)
      have h2 := relayEval_mem_Icc (α₁ := α.1) (α₂ := α.2) (u := v) (t := t) (hb₂ α hα)
      rw [Real.norm_eq_abs, abs_abs, norm_one, abs_le]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hint_qR : Integrable (fun α ↦
      q α * (relayEval α.1 α.2 (r₀₁ α) u t - relayEval α.1 α.2 (r₀₂ α) v t))
      (volume.restrict unitPreisachDomain) := by
    refine (hint₁.sub hint₂).congr ?_
    filter_upwards with α
    simp only [Pi.sub_apply]
    ring
  rw [hsub]
  calc |∫ α in unitPreisachDomain,
          q α * (relayEval α.1 α.2 (r₀₁ α) u t - relayEval α.1 α.2 (r₀₂ α) v t)|
      ≤ ∫ α in unitPreisachDomain,
          |q α * (relayEval α.1 α.2 (r₀₁ α) u t - relayEval α.1 α.2 (r₀₂ α) v t)| := by
        simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (fun α ↦ q α * (relayEval α.1 α.2 (r₀₁ α) u t - relayEval α.1 α.2 (r₀₂ α) v t))
    _ ≤ ∫ α in unitPreisachDomain, densitySup unitPreisachDomain q *
          |relayEval α.1 α.2 (r₀₁ α) u t - relayEval α.1 α.2 (r₀₂ α) v t| := by
        refine setIntegral_mono_on hint_qR.abs (hint_R.const_mul _) hdom_m fun α hα ↦ ?_
        rw [abs_mul, abs_of_nonneg (hq.nonneg hα)]
        exact mul_le_mul_of_nonneg_right (hq.le_densitySup hα) (abs_nonneg _)
    _ = densitySup unitPreisachDomain q * ∫ α in unitPreisachDomain,
          |relayEval α.1 α.2 (r₀₁ α) u t - relayEval α.1 α.2 (r₀₂ α) v t| :=
        integral_const_mul _ _
    _ ≤ densitySup unitPreisachDomain q *
          ((∫ α in unitPreisachDomain, |r₀₁ α - r₀₂ α|) + δ) :=
        mul_le_mul_of_nonneg_left
          (unitPreisach_l1_relayEval_sub_le ht hr₁ hr₂ hb₁ hb₂ hu hv huv)
          hq.densitySup_pos.le

/-- Lipschitz bound for `preisachOutputLp` on `unitPreisachDomain` with respect to initial state
distance and uniform input perturbation. -/
theorem preisachOutputLp_sub_abs_le {q : ℝ × ℝ → ℝ}
    {r₀₁ r₀₂ : MeasureTheory.Lp ℝ 1 (volume.restrict unitPreisachDomain)} {u v : ℝ → ℝ}
    {t δ : ℝ} (hq : IsPreisachDensity unitPreisachDomain q) (ht : 0 ≤ t)
    (hb₁ : ∀ᵐ α ∂(volume.restrict unitPreisachDomain), r₀₁ α ∈ Icc (0 : ℝ) 1)
    (hb₂ : ∀ᵐ α ∂(volume.restrict unitPreisachDomain), r₀₂ α ∈ Icc (0 : ℝ) 1)
    (hu : ContinuousOn u (Icc 0 t)) (hv : ContinuousOn v (Icc 0 t))
    (huv : ∀ τ ∈ Icc 0 t, |u τ - v τ| ≤ δ) :
    |preisachOutputLp unitPreisachDomain q r₀₁ u t -
        preisachOutputLp unitPreisachDomain q r₀₂ v t| ≤
      densitySup unitPreisachDomain q * (dist r₀₁ r₀₂ + δ) := by
  have hdom_m := measurableSet_unitPreisachDomain
  have hdom_lt : ∀ α ∈ unitPreisachDomain, α.1 < α.2 := fun _ hα ↦ hα.2.1
  rw [preisachOutputLp_eq_integral_preisachStateLp hdom_m hdom_lt q r₀₁ hu,
    preisachOutputLp_eq_integral_preisachStateLp hdom_m hdom_lt q r₀₂ hv]
  exact (preisachStateIntegral_sub_abs_le hq _ _).trans
    (mul_le_mul_of_nonneg_left (dist_preisachStateLp_le ht hb₁ hb₂ hu hv huv)
      hq.densitySup_pos.le)

private lemma dist_preisachStateLp_ordered_lt
    {T t₁ t₂ ε : ℝ} {u : ℝ → ℝ}
    {r₀ : MeasureTheory.Lp ℝ 1 (volume.restrict unitPreisachDomain)}
    (hu : ContinuousOn u (Icc 0 T))
    (hr₀ : IsPreisachStateLp unitPreisachDomain (u 0) r₀)
    (ht₁ : t₁ ∈ Icc 0 T) (ht₂ : t₂ ∈ Icc 0 T) (hle : t₁ ≤ t₂) (hε : 0 < ε)
    (hosc : ∀ τ ∈ Icc t₁ t₂, |u τ - u t₁| ≤ ε / 2) :
    dist (preisachStateLp unitPreisachDomain r₀ u t₂)
      (preisachStateLp unitPreisachDomain r₀ u t₁) < ε := by
  have hdom_m := measurableSet_unitPreisachDomain
  have hdom_lt : ∀ α ∈ unitPreisachDomain, α.1 < α.2 := fun _ hα ↦ hα.2.1
  have hu₁ : ContinuousOn u (Icc 0 t₁) := hu.mono (Icc_subset_Icc_right ht₁.2)
  have hu₂ : ContinuousOn u (Icc 0 t₂) := hu.mono (Icc_subset_Icc_right ht₂.2)
  have hr₁ : IsPreisachStateLp unitPreisachDomain (u t₁)
      (preisachStateLp unitPreisachDomain r₀ u t₁) :=
    isPreisachStateLp_preisachStateLp hdom_m hdom_lt ht₁.1 hu₁ hr₀
  have hu_shift : ContinuousOn (fun τ ↦ u (t₁ + τ)) (Icc 0 (t₂ - t₁)) :=
    hu₂.comp (continuous_const.add continuous_id).continuousOn
      fun τ hτ ↦ ⟨add_nonneg ht₁.1 hτ.1, by linarith [hτ.2]⟩
  have hle_half := dist_preisachStateLp_le (t := t₂ - t₁) (sub_nonneg.mpr hle)
    hr₁.ae_mem_Icc hr₁.ae_mem_Icc hu_shift continuousOn_const fun τ hτ ↦
      hosc (t₁ + τ) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  rw [preisachStateLp_semigroup hdom_m hdom_lt r₀ ht₁.1 hle hu₂,
    preisachStateLp_const hdom_m hdom_lt (t := t₂ - t₁) hr₁, dist_self, zero_add] at hle_half
  linarith

/-- Continuity of the `L¹(Π)`-valued Preisach state trajectory `t ↦ preisachStateLp Π r₀ u t`
on `[0, T]`. -/
theorem continuousOn_preisachStateLp {T : ℝ} {u : ℝ → ℝ}
    {r₀ : MeasureTheory.Lp ℝ 1 (volume.restrict unitPreisachDomain)}
    (hu : ContinuousOn u (Icc 0 T))
    (hr₀ : IsPreisachStateLp unitPreisachDomain (u 0) r₀) :
    ContinuousOn (fun t ↦ preisachStateLp unitPreisachDomain r₀ u t) (Icc 0 T) := by
  intro t₀ ht₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp (hu t₀ ht₀) (ε / 4) (by linarith)
  refine ⟨δ, hδ_pos, fun {t} ht hdist ↦ ?_⟩
  rcases le_total t₀ t with hle | hle
  · refine dist_preisachStateLp_ordered_lt hu hr₀ ht₀ ht hle hε fun τ hτ ↦ ?_
    have hτ_mem : τ ∈ Icc 0 T := ⟨ht₀.1.trans hτ.1, hτ.2.trans ht.2⟩
    have hτ_dist : dist τ t₀ < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hτ.1)]
      have ht_dist : |t - t₀| < δ := by simpa [Real.dist_eq] using hdist
      rw [abs_of_nonneg (sub_nonneg.mpr hle)] at ht_dist
      linarith [hτ.2]
    exact ((hδ hτ_mem hτ_dist).le).trans (by linarith)
  · rw [dist_comm]
    refine dist_preisachStateLp_ordered_lt hu hr₀ ht ht₀ hle hε fun τ hτ ↦ ?_
    have hτ_mem : τ ∈ Icc 0 T := ⟨ht.1.trans hτ.1, hτ.2.trans ht₀.2⟩
    have htu : |u t - u t₀| < ε / 4 := by simpa [Real.dist_eq] using hδ ht hdist
    have hτt₀ : dist τ t₀ < δ := by
      rw [Real.dist_eq] at hdist ⊢
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hτ.2)]
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at hdist
      linarith [hτ.1]
    have hτu : |u τ - u t₀| < ε / 4 := by simpa [Real.dist_eq] using hδ hτ_mem hτt₀
    have htri := abs_sub_le (u τ) (u t₀) (u t)
    rw [abs_sub_comm (u t₀) (u t)] at htri
    linarith

/-- Continuity of the scalar Preisach output trajectory `t ↦ preisachOutputLp Π q r₀ u t` on
`[0, T]`. -/
theorem continuousOn_preisachOutputLp {T : ℝ} {q : ℝ × ℝ → ℝ} {u : ℝ → ℝ}
    {r₀ : MeasureTheory.Lp ℝ 1 (volume.restrict unitPreisachDomain)}
    (hq : IsPreisachDensity unitPreisachDomain q) (hu : ContinuousOn u (Icc 0 T))
    (hr₀ : IsPreisachStateLp unitPreisachDomain (u 0) r₀) :
    ContinuousOn (fun t ↦ preisachOutputLp unitPreisachDomain q r₀ u t) (Icc 0 T) := by
  have hcomp := (continuous_preisachStateIntegral hq).comp_continuousOn
    (continuousOn_preisachStateLp hu hr₀)
  refine hcomp.congr fun t ht ↦ ?_
  dsimp only [Function.comp_apply]
  exact preisachOutputLp_eq_integral_preisachStateLp measurableSet_unitPreisachDomain
    (fun _ hα ↦ hα.2.1) q r₀ (hu.mono (Icc_subset_Icc_right ht.2))

/-- Continuity of the scalar Preisach output trajectory `t ↦ preisachOutput Π q r₀ u t` on
`[0, T]` for any pointwise compatible initial state `r₀`. -/
theorem continuousOn_preisachOutput {T : ℝ} {q r₀ : ℝ × ℝ → ℝ} {u : ℝ → ℝ}
    (hq : IsPreisachDensity unitPreisachDomain q) (hu : ContinuousOn u (Icc 0 T))
    (hr₀ : IsPreisachState unitPreisachDomain (u 0) r₀) :
    ContinuousOn (fun t ↦ preisachOutput unitPreisachDomain q r₀ u t) (Icc 0 T) := by
  have hdom_m := measurableSet_unitPreisachDomain
  have hcont := continuousOn_preisachOutputLp hq hu (isPreisachStateLp_toLp hdom_m hr₀)
  refine hcont.congr fun t _ ↦ ?_
  exact (preisachOutputLp_eq_preisachOutput hdom_m q hr₀ t).symm

end PreisachLpAndContinuity

end PaperLib.Dynamics
