module

public import PaperLib.Probability.MarkovProcess.SeparationDiscrepancy
public import Mathlib.MeasureTheory.Measure.Support

/-!
# Diaconis–Fill Strong Stationary Times, Kernel Intertwining, and Sharpness Criteria

This module develops Diaconis–Fill strong stationary times (in both inclusive $\{\tau \le t\}$ and
strict $\{\tau < t\}$ forms) and sharp strong stationary times for general stochastic processes
$X : T \to \Omega \to E$ over a preordered or linearly ordered time index $T$, establishes the
Diaconis–Fill tail upper bounds on `ProbabilityTheory.separationDiscrepancy` and Markov-kernel /
dual-process intertwining upper bounds, proves discrete atomic halting-state and continuous
first-countable support-avoidance / metric-ball sharpness criteria, and exhibits nontrivial
positive and negative witnesses.

## Main declarations

- `ProbabilityTheory.IsStrongStationaryTime`, `ProbabilityTheory.IsStrictStrongStationaryTime`,
  `ProbabilityTheory.IsSharpStrongStationaryTime`,
  `ProbabilityTheory.IsSharpStrictStrongStationaryTime`:
  inclusive ($\{\tau \le t\}$) and strict ($\{\tau < t\}$) Diaconis–Fill strong stationary times
  and sharp strong stationary times, with `@[simp, grind =]` `_iff` characterizations.
- `ProbabilityTheory.separationDiscrepancy_le_of_isStrongStationaryTime`,
  `ProbabilityTheory.separationDiscrepancy_le_of_isStrictStrongStationaryTime`,
  `ProbabilityTheory.separationDiscrepancy_le_prob_gt_of_isStrongStationaryTime`,
  `ProbabilityTheory.separationDiscrepancy_le_prob_ge_of_isStrictStrongStationaryTime`,
  `ProbabilityTheory.separationDiscrepancy_bind_le_of_eq_on_event`,
  `ProbabilityTheory.separationDiscrepancy_map_le_of_bind_eq_on_lt`:
  inclusive and strict Diaconis–Fill tail bounds and Markov-kernel intertwining upper bounds.
- `ProbabilityTheory.isSharpStrongStationaryTime_of_atom_avoidance`,
  `ProbabilityTheory.separationDiscrepancy_eq_prob_ge_of_atom_avoidance`,
  `ProbabilityTheory.separationDiscrepancy_bind_eq_of_shrinking_events`,
  `ProbabilityTheory.separationDiscrepancy_bind_eq_of_notMem_support`,
  `ProbabilityTheory.separationDiscrepancy_bind_eq_of_ball_null`,
  `ProbabilityTheory.isSharpStrictStrongStationaryTime_of_ball_null`:
  atomic halting-state, asymptotic rare-event, first-countable support-avoidance, and metric
  shrinking-ball sharpness criteria.
- `ProbabilityTheory.isSharpStrongStationaryTime_const_bot`,
  `ProbabilityTheory.not_isStrongStationaryTime_dirac_of_ne`,
  `ProbabilityTheory.not_isStrictStrongStationaryTime_dirac_of_ne`,
  `ProbabilityTheory.isSharpStrictStrongStationaryTime_bool_step`:
  nontrivial positive and negative witnesses on general measurable spaces and `Bool`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace ProbabilityTheory

section StrongStationaryTimes

variable {Ω T E : Type*} [MeasurableSpace Ω] [Preorder T] [MeasurableSpace E]

/-- **Inclusive Diaconis–Fill strong stationary time**: let $P$ be a measure on $\Omega$, let
$X : T \to \Omega \to E$ be a stochastic process with values in $E$, let $\nu$ be a measure on $E$,
and let $\tau : \Omega \to \mathrm{WithTop}\,T$ be a random time. We say that $\tau$ is an
*inclusive strong stationary time* for $X$ with target law $\nu$ under $P$ if for every time
$t : T$:
1. the event $\{\omega \mid \tau(\omega) \le t\}$ is measurable;
2. the state $X_t$ is measurable; and
3. for every measurable set $A \subseteq E$,
   $P(\{\omega \mid \tau(\omega) \le t\} \cap X_t^{-1}(A))
   = P(\{\omega \mid \tau(\omega) \le t\}) \cdot \nu(A)$. -/
def IsStrongStationaryTime (P : Measure Ω) (X : T → Ω → E) (ν : Measure E)
    (τ : Ω → WithTop T) : Prop :=
  (∀ t : T, MeasurableSet {ω | τ ω ≤ (t : WithTop T)}) ∧
    (∀ t : T, Measurable (X t)) ∧
    ∀ (t : T) ⦃A : Set E⦄, MeasurableSet A →
      P ({ω | τ ω ≤ (t : WithTop T)} ∩ X t ⁻¹' A) =
        P {ω | τ ω ≤ (t : WithTop T)} * ν A

/-- Characterization of `ProbabilityTheory.IsStrongStationaryTime`. -/
@[simp, grind =]
theorem isStrongStationaryTime_iff (P : Measure Ω) (X : T → Ω → E) (ν : Measure E)
    (τ : Ω → WithTop T) :
    IsStrongStationaryTime P X ν τ ↔
      (∀ t : T, MeasurableSet {ω | τ ω ≤ (t : WithTop T)}) ∧
        (∀ t : T, Measurable (X t)) ∧
        ∀ (t : T) ⦃A : Set E⦄, MeasurableSet A →
          P ({ω | τ ω ≤ (t : WithTop T)} ∩ X t ⁻¹' A) =
            P {ω | τ ω ≤ (t : WithTop T)} * ν A :=
  Iff.rfl

/-- **Strict Diaconis–Fill strong stationary time**: $\tau : \Omega \to \mathrm{WithTop}\,T$ is a
*strict strong stationary time* for $X$ with target law $\nu$ under $P$ if for every time $t : T$:
1. the strict sublevel event $\{\omega \mid \tau(\omega) < t\}$ is measurable;
2. the state $X_t$ is measurable; and
3. for every measurable set $A \subseteq E$,
   $P(\{\omega \mid \tau(\omega) < t\} \cap X_t^{-1}(A))
   = P(\{\omega \mid \tau(\omega) < t\}) \cdot \nu(A)$. -/
def IsStrictStrongStationaryTime (P : Measure Ω) (X : T → Ω → E) (ν : Measure E)
    (τ : Ω → WithTop T) : Prop :=
  (∀ t : T, MeasurableSet {ω | τ ω < (t : WithTop T)}) ∧
    (∀ t : T, Measurable (X t)) ∧
    ∀ (t : T) ⦃A : Set E⦄, MeasurableSet A →
      P ({ω | τ ω < (t : WithTop T)} ∩ X t ⁻¹' A) =
        P {ω | τ ω < (t : WithTop T)} * ν A

/-- Characterization of `ProbabilityTheory.IsStrictStrongStationaryTime`. -/
@[simp, grind =]
theorem isStrictStrongStationaryTime_iff (P : Measure Ω) (X : T → Ω → E) (ν : Measure E)
    (τ : Ω → WithTop T) :
    IsStrictStrongStationaryTime P X ν τ ↔
      (∀ t : T, MeasurableSet {ω | τ ω < (t : WithTop T)}) ∧
        (∀ t : T, Measurable (X t)) ∧
        ∀ (t : T) ⦃A : Set E⦄, MeasurableSet A →
          P ({ω | τ ω < (t : WithTop T)} ∩ X t ⁻¹' A) =
            P {ω | τ ω < (t : WithTop T)} * ν A :=
  Iff.rfl

/-- **Sharp Diaconis–Fill strong stationary time** (inclusive form): $\tau$ is an inclusive strong
stationary time for $X$ with target law $\nu$ under $P$ whose tail probability achieves equality in
the Diaconis–Fill bound at every time $t : T$:
$\mathfrak{s}(P.\mathrm{map}(X_t), \nu) = P_{\mathbb{R}}(\{\tau \le t\}^c)$. -/
def IsSharpStrongStationaryTime (P : Measure Ω) (X : T → Ω → E) (ν : Measure E)
    (τ : Ω → WithTop T) : Prop :=
  IsStrongStationaryTime P X ν τ ∧
    ∀ t : T, separationDiscrepancy (P.map (X t)) ν = P.real {ω | τ ω ≤ (t : WithTop T)}ᶜ

/-- Characterization of `ProbabilityTheory.IsSharpStrongStationaryTime`. -/
@[simp, grind =]
theorem isSharpStrongStationaryTime_iff (P : Measure Ω) (X : T → Ω → E) (ν : Measure E)
    (τ : Ω → WithTop T) :
    IsSharpStrongStationaryTime P X ν τ ↔
      IsStrongStationaryTime P X ν τ ∧
        ∀ t : T, separationDiscrepancy (P.map (X t)) ν =
          P.real {ω | τ ω ≤ (t : WithTop T)}ᶜ :=
  Iff.rfl

/-- **Sharp strict Diaconis–Fill strong stationary time**: $\tau$ is a strict strong stationary
time for $X$ with target law $\nu$ under $P$ whose tail probability achieves equality at every time
$t : T$: $\mathfrak{s}(P.\mathrm{map}(X_t), \nu) = P_{\mathbb{R}}(\{\tau < t\}^c)$ (which equals
$P_{\mathbb{R}}(\tau \ge t)$ when $T$ is linearly ordered). -/
def IsSharpStrictStrongStationaryTime (P : Measure Ω) (X : T → Ω → E) (ν : Measure E)
    (τ : Ω → WithTop T) : Prop :=
  IsStrictStrongStationaryTime P X ν τ ∧
    ∀ t : T, separationDiscrepancy (P.map (X t)) ν = P.real {ω | τ ω < (t : WithTop T)}ᶜ

/-- Characterization of `ProbabilityTheory.IsSharpStrictStrongStationaryTime`. -/
@[simp, grind =]
theorem isSharpStrictStrongStationaryTime_iff (P : Measure Ω) (X : T → Ω → E) (ν : Measure E)
    (τ : Ω → WithTop T) :
    IsSharpStrictStrongStationaryTime P X ν τ ↔
      IsStrictStrongStationaryTime P X ν τ ∧
        ∀ t : T, separationDiscrepancy (P.map (X t)) ν =
          P.real {ω | τ ω < (t : WithTop T)}ᶜ :=
  Iff.rfl

private lemma separationDiscrepancy_map_le_of_event_factor (P : Measure Ω) [IsProbabilityMeasure P]
    {Z : Ω → E} (hZ : Measurable Z) (ν : Measure E) [IsProbabilityMeasure ν]
    {S : Set Ω} (hS : MeasurableSet S)
    (hfactor : ∀ ⦃A : Set E⦄, MeasurableSet A → P (S ∩ Z ⁻¹' A) = P S * ν A) :
    separationDiscrepancy (P.map Z) ν ≤ P.real Sᶜ := by
  have : IsProbabilityMeasure (P.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).mpr inferInstance
  have hSc_le : P.real Sᶜ ≤ 1 := by simp
  have h1_sub : 1 - P.real Sᶜ = P.real S := by
    rw [probReal_compl_eq_one_sub hS]
    ring
  have hofReal : ENNReal.ofReal (1 - P.real Sᶜ) = P S := by
    rw [h1_sub, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P S)]
  refine separationDiscrepancy_le_of_le_smul (P.map Z) ν hSc_le ?_
  rw [hofReal, Measure.le_iff]
  intro A hA
  rw [smul_apply, smul_eq_mul, ← hfactor hA, Measure.map_apply hZ hA]
  exact measure_mono inter_subset_right

private lemma separationDiscrepancy_map_eq_of_event_factor_of_atom_avoidance (P : Measure Ω)
    [IsProbabilityMeasure P] {Z : Ω → E} (hZ : Measurable Z) (ν : Measure E)
    [IsProbabilityMeasure ν] {S : Set Ω} (hS : MeasurableSet S)
    (hfactor : ∀ ⦃A : Set E⦄, MeasurableSet A → P (S ∩ Z ⁻¹' A) = P S * ν A)
    {y : E} (hy_meas : MeasurableSet ({y} : Set E)) (hνy : ν {y} ≠ 0)
    (hnull : P (Sᶜ ∩ Z ⁻¹' {y}) = 0) :
    separationDiscrepancy (P.map Z) ν = P.real Sᶜ := by
  refine le_antisymm (separationDiscrepancy_map_le_of_event_factor P hZ ν hS hfactor) ?_
  have : IsProbabilityMeasure (P.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).mpr inferInstance
  have hmap_apply : (P.map Z) {y} = P S * ν {y} := by
    rw [Measure.map_apply hZ hy_meas]
    have hsplit := measure_inter_add_sdiff (Z ⁻¹' {y}) hS (μ := P)
    rw [Set.sdiff_eq, inter_comm (Z ⁻¹' {y}), inter_comm (Z ⁻¹' {y})] at hsplit
    rw [← hsplit, hfactor hy_meas, hnull, add_zero]
  have hreal_div : (P.map Z).real {y} / ν.real {y} = P.real S := by
    have hνy_pos : 0 < ν.real {y} := ENNReal.toReal_pos hνy (measure_ne_top ν {y})
    rw [measureReal_def, hmap_apply, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
      mul_div_cancel_right₀ _ hνy_pos.ne']
  have hlow := one_sub_div_le_separationDiscrepancy (P.map Z) ν hy_meas hνy
  rwa [hreal_div, ← probReal_compl_eq_one_sub hS] at hlow

/-- **Diaconis–Fill inequality (inclusive form)**: if $\tau$ is an inclusive strong stationary time
for $X$ with target probability measure $\nu$, then for all $t : T$,
$\mathfrak{s}(P.\mathrm{map}(X_t), \nu) \le P_{\mathbb{R}}(\{\tau \le t\}^c)$. -/
theorem separationDiscrepancy_le_of_isStrongStationaryTime (P : Measure Ω)
    [IsProbabilityMeasure P] {X : T → Ω → E} {ν : Measure E} [IsProbabilityMeasure ν]
    {τ : Ω → WithTop T} (hτ : IsStrongStationaryTime P X ν τ) (t : T) :
    separationDiscrepancy (P.map (X t)) ν ≤ P.real {ω | τ ω ≤ (t : WithTop T)}ᶜ :=
  separationDiscrepancy_map_le_of_event_factor P (hτ.2.1 t) ν (hτ.1 t) (hτ.2.2 t)

/-- **Diaconis–Fill inequality (strict form)**: if $\tau$ is a strict strong stationary time for
$X$ with target probability measure $\nu$, then for all $t : T$,
$\mathfrak{s}(P.\mathrm{map}(X_t), \nu) \le P_{\mathbb{R}}(\{\tau < t\}^c)$. -/
theorem separationDiscrepancy_le_of_isStrictStrongStationaryTime (P : Measure Ω)
    [IsProbabilityMeasure P] {X : T → Ω → E} {ν : Measure E} [IsProbabilityMeasure ν]
    {τ : Ω → WithTop T} (hτ : IsStrictStrongStationaryTime P X ν τ) (t : T) :
    separationDiscrepancy (P.map (X t)) ν ≤ P.real {ω | τ ω < (t : WithTop T)}ᶜ :=
  separationDiscrepancy_map_le_of_event_factor P (hτ.2.1 t) ν (hτ.1 t) (hτ.2.2 t)

/-- Tail equality for a sharp inclusive strong stationary time:
$\mathfrak{s}(P.\mathrm{map}(X_t), \nu) = P_{\mathbb{R}}(\{\tau \le t\}^c)$. -/
theorem separationDiscrepancy_eq_of_isSharpStrongStationaryTime {P : Measure Ω} {X : T → Ω → E}
    {ν : Measure E} {τ : Ω → WithTop T} (hτ : IsSharpStrongStationaryTime P X ν τ) (t : T) :
    separationDiscrepancy (P.map (X t)) ν = P.real {ω | τ ω ≤ (t : WithTop T)}ᶜ :=
  hτ.2 t

/-- Tail equality for a sharp strict strong stationary time:
$\mathfrak{s}(P.\mathrm{map}(X_t), \nu) = P_{\mathbb{R}}(\{\tau < t\}^c)$. -/
theorem separationDiscrepancy_eq_of_isSharpStrictStrongStationaryTime {P : Measure Ω}
    {X : T → Ω → E} {ν : Measure E} {τ : Ω → WithTop T}
    (hτ : IsSharpStrictStrongStationaryTime P X ν τ) (t : T) :
    separationDiscrepancy (P.map (X t)) ν = P.real {ω | τ ω < (t : WithTop T)}ᶜ :=
  hτ.2 t

/-- **Discrete / atomic halting-state criterion for sharp strong stationary times**
(Diaconis–Fill halting state): if $\tau$ is an inclusive strong stationary time for $X$ with target
probability measure $\nu$, and at each time $t : T$ there exists a measurable singleton $\{y_t\}$
of positive $\nu$-mass such that $P(\{\tau \le t\}^c \cap \{X_t = y_t\}) = 0$, then $\tau$ is a
sharp strong stationary time. -/
theorem isSharpStrongStationaryTime_of_atom_avoidance (P : Measure Ω) [IsProbabilityMeasure P]
    {X : T → Ω → E} {ν : Measure E} [IsProbabilityMeasure ν] {τ : Ω → WithTop T}
    (hτ : IsStrongStationaryTime P X ν τ)
    (havoid : ∀ t : T, ∃ y : E, MeasurableSet ({y} : Set E) ∧ ν {y} ≠ 0 ∧
      P ({ω | τ ω ≤ (t : WithTop T)}ᶜ ∩ X t ⁻¹' {y}) = 0) :
    IsSharpStrongStationaryTime P X ν τ := by
  refine ⟨hτ, fun t ↦ ?_⟩
  obtain ⟨y, hy_meas, hνy, hnull⟩ := havoid t
  exact separationDiscrepancy_map_eq_of_event_factor_of_atom_avoidance P (hτ.2.1 t) ν (hτ.1 t)
    (hτ.2.2 t) hy_meas hνy hnull

end StrongStationaryTimes

section LinearOrderStrongStationaryTimes

variable {Ω T E : Type*} [MeasurableSpace Ω] [LinearOrder T] [MeasurableSpace E]

/-- On a linearly ordered time index $T$, the inclusive Diaconis–Fill inequality reads
$\mathfrak{s}(P.\mathrm{map}(X_t), \nu) \le P_{\mathbb{R}}(\tau > t)$. -/
theorem separationDiscrepancy_le_prob_gt_of_isStrongStationaryTime
    (P : Measure Ω) [IsProbabilityMeasure P] {X : T → Ω → E} {ν : Measure E}
    [IsProbabilityMeasure ν] {τ : Ω → WithTop T} (hτ : IsStrongStationaryTime P X ν τ) (t : T) :
    separationDiscrepancy (P.map (X t)) ν ≤ P.real {ω | (t : WithTop T) < τ ω} := by
  convert separationDiscrepancy_le_of_isStrongStationaryTime P hτ t using 2
  ext ω
  simp

/-- On a linearly ordered time index $T$, the strict Diaconis–Fill inequality reads
$\mathfrak{s}(P.\mathrm{map}(X_t), \nu) \le P_{\mathbb{R}}(\tau \ge t)$. -/
theorem separationDiscrepancy_le_prob_ge_of_isStrictStrongStationaryTime
    (P : Measure Ω) [IsProbabilityMeasure P] {X : T → Ω → E} {ν : Measure E}
    [IsProbabilityMeasure ν] {τ : Ω → WithTop T} (hτ : IsStrictStrongStationaryTime P X ν τ)
    (t : T) :
    separationDiscrepancy (P.map (X t)) ν ≤ P.real {ω | (t : WithTop T) ≤ τ ω} := by
  convert separationDiscrepancy_le_of_isStrictStrongStationaryTime P hτ t using 2
  ext ω
  simp

/-- Strict-time atomic halting-state criterion: if $\tau$ is a strict strong stationary time on a
linearly ordered time set $T$ and at time $t$ there is a measurable singleton $\{y\}$ with
$\nu(\{y\}) \ne 0$ and $P(\{\tau \ge t\} \cap \{X_t = y\}) = 0$, then
$\mathfrak{s}(P.\mathrm{map}(X_t), \nu) = P_{\mathbb{R}}(\tau \ge t)$. -/
theorem separationDiscrepancy_eq_prob_ge_of_atom_avoidance
    (P : Measure Ω) [IsProbabilityMeasure P] {X : T → Ω → E} {ν : Measure E}
    [IsProbabilityMeasure ν] {τ : Ω → WithTop T} (hτ : IsStrictStrongStationaryTime P X ν τ)
    (t : T) {y : E} (hy_meas : MeasurableSet ({y} : Set E)) (hνy : ν {y} ≠ 0)
    (hnull : P ({ω | (t : WithTop T) ≤ τ ω} ∩ X t ⁻¹' {y}) = 0) :
    separationDiscrepancy (P.map (X t)) ν = P.real {ω | (t : WithTop T) ≤ τ ω} := by
  have hcompl : {ω | τ ω < (t : WithTop T)}ᶜ = {ω | (t : WithTop T) ≤ τ ω} := by
    ext ω
    simp
  rw [← hcompl] at hnull ⊢
  exact separationDiscrepancy_map_eq_of_event_factor_of_atom_avoidance P (hτ.2.1 t) ν (hτ.1 t)
    (hτ.2.2 t) hy_meas hνy hnull

end LinearOrderStrongStationaryTimes

section KernelIntertwiningSharpness

variable {Ω D E : Type*} [MeasurableSpace Ω] [MeasurableSpace D] [MeasurableSpace E]

/-- **Markov-kernel / set-valued dual intertwining criterion for separation**: let $\Lambda$ be a
Markov kernel from $D$ to $E$, let $D_t : \Omega \to D$ be measurable, and suppose the marginal law
of $X_t$ is intertwined through $\Lambda$ as
$\mu_t = (P.\mathrm{map}\,D_t).\mathrm{bind}\,\Lambda$. If on a measurable event
$S \subseteq \Omega$ we have $\Lambda(D_t(\omega)) = \nu$ for all $\omega \in S$, then
$\mathfrak{s}(\mu_t, \nu) \le P_{\mathbb{R}}(S^c)$. -/
theorem separationDiscrepancy_bind_le_of_eq_on_event (P : Measure Ω) [IsProbabilityMeasure P]
    (Λ : Kernel D E) [IsMarkovKernel Λ] {Dt : Ω → D} (hDt : Measurable Dt)
    (ν : Measure E) [IsProbabilityMeasure ν] {S : Set Ω} (hS : MeasurableSet S)
    (habsorb : ∀ ω ∈ S, Λ (Dt ω) = ν) :
    separationDiscrepancy ((P.map Dt).bind Λ) ν ≤ P.real Sᶜ := by
  have : IsProbabilityMeasure (P.map Dt) :=
    (Measure.isProbabilityMeasure_map_iff hDt.aemeasurable).mpr inferInstance
  have hSc_le : P.real Sᶜ ≤ 1 := by simp
  have h1_sub : 1 - P.real Sᶜ = P.real S := by
    rw [probReal_compl_eq_one_sub hS]
    ring
  have hofReal : ENNReal.ofReal (1 - P.real Sᶜ) = P S := by
    rw [h1_sub, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P S)]
  refine separationDiscrepancy_le_of_le_smul ((P.map Dt).bind Λ) ν hSc_le ?_
  rw [hofReal, Measure.le_iff]
  intro A hA
  rw [smul_apply, smul_eq_mul, Measure.bind_apply hA Λ.aemeasurable,
    lintegral_map (Λ.measurable_coe hA) hDt]
  calc
    P S * ν A = ∫⁻ _ in S, ν A ∂P := by rw [setLIntegral_const, mul_comm]
    _ = ∫⁻ ω in S, Λ (Dt ω) A ∂P :=
      setLIntegral_congr_fun hS fun ω hω ↦
        (congr_arg (fun m : Measure E ↦ m A) (habsorb ω hω)).symm
    _ ≤ ∫⁻ ω, Λ (Dt ω) A ∂P := setLIntegral_le_lintegral S _

/-- If $X_t$ has marginal law $(P.\mathrm{map}\,D_{\mathrm{proc}}(t)).\mathrm{bind}\,\Lambda$ for a
dual process $D_{\mathrm{proc}} : T \to \Omega \to D$ absorbed at
$\Lambda(D_{\mathrm{proc}}(t, \omega)) = \nu$ whenever $\tau(\omega) < t$ on a linearly ordered
time set $T$, then $\mathfrak{s}(P.\mathrm{map}(X_t), \nu) \le P_{\mathbb{R}}(\tau \ge t)$. -/
theorem separationDiscrepancy_map_le_of_bind_eq_on_lt {T : Type*} [LinearOrder T]
    (P : Measure Ω) [IsProbabilityMeasure P] (Λ : Kernel D E) [IsMarkovKernel Λ]
    {X : T → Ω → E} {Dproc : T → Ω → D} (hD : ∀ t, Measurable (Dproc t))
    (ν : Measure E) [IsProbabilityMeasure ν] {τ : Ω → WithTop T}
    (hτ_lt : ∀ t : T, MeasurableSet {ω | τ ω < (t : WithTop T)})
    (hintertwine : ∀ t : T, P.map (X t) = (P.map (Dproc t)).bind Λ)
    (habsorb : ∀ (t : T) (ω : Ω), τ ω < (t : WithTop T) → Λ (Dproc t ω) = ν) (t : T) :
    separationDiscrepancy (P.map (X t)) ν ≤ P.real {ω | (t : WithTop T) ≤ τ ω} := by
  rw [hintertwine t]
  have hle := separationDiscrepancy_bind_le_of_eq_on_event P Λ (hD t) ν (hτ_lt t) (habsorb t)
  convert hle using 2
  ext ω
  simp

/-- **Asymptotic rare-event sharpness criterion**: let
$\mu_t = (P.\mathrm{map}\,D_t).\mathrm{bind}\,\Lambda$ for a Markov kernel $\Lambda$ from $D$ to
$E$, and let $S \subseteq \Omega$ be a measurable absorption event on which
$\Lambda(D_t(\omega)) = \nu$ for every $\omega \in S$. Suppose there exist measurable events
$F_k \subseteq S^c$, measurable sets $A_k \subseteq E$ with $\nu(A_k) \ne 0$, and constants
$c_k \in \mathbb{R}_{\ge 0}$ ($k \in \mathbb{N}$) such that:
1. for all $\omega \in F_k$, $\Lambda(D_t(\omega))(A_k) = 0$;
2. for all $\omega \in S^c \setminus F_k$,
   $\Lambda(D_t(\omega))(A_k) \le c_k \cdot \nu(A_k)$; and
3. $\lim_{k \to \infty} c_k \cdot P_{\mathbb{R}}(S^c \setminus F_k) = 0$.
Then $\mathfrak{s}(\mu_t, \nu) = P_{\mathbb{R}}(S^c)$. -/
theorem separationDiscrepancy_bind_eq_of_shrinking_events (P : Measure Ω)
    [IsProbabilityMeasure P] (Λ : Kernel D E) [IsMarkovKernel Λ] {Dt : Ω → D}
    (hDt : Measurable Dt) (ν : Measure E) [IsProbabilityMeasure ν] {S : Set Ω}
    (hS : MeasurableSet S) (habsorb : ∀ ω ∈ S, Λ (Dt ω) = ν) {F : ℕ → Set Ω}
    {A : ℕ → Set E} {c : ℕ → ℝ} (hF_meas : ∀ k, MeasurableSet (F k))
    (hF_sub : ∀ k, F k ⊆ Sᶜ) (hA_meas : ∀ k, MeasurableSet (A k))
    (hνA : ∀ k, ν (A k) ≠ 0) (hc_nonneg : ∀ k, 0 ≤ c k)
    (hzero : ∀ k, ∀ ω ∈ F k, Λ (Dt ω) (A k) = 0)
    (hdom : ∀ k, ∀ ω ∈ Sᶜ \ F k, Λ (Dt ω) (A k) ≤ ENNReal.ofReal (c k) * ν (A k))
    (htendsto : Tendsto (fun k ↦ c k * P.real (Sᶜ \ F k)) atTop (𝓝 0)) :
    separationDiscrepancy ((P.map Dt).bind Λ) ν = P.real Sᶜ := by
  let μt : Measure E := (P.map Dt).bind Λ
  have : IsProbabilityMeasure (P.map Dt) :=
    (Measure.isProbabilityMeasure_map_iff hDt.aemeasurable).mpr inferInstance
  refine le_antisymm (separationDiscrepancy_bind_le_of_eq_on_event P Λ hDt ν hS habsorb) ?_
  have hstep : ∀ k, P.real Sᶜ - c k * P.real (Sᶜ \ F k) ≤ separationDiscrepancy μt ν := by
    intro k
    have hbind : μt (A k) = ∫⁻ ω, Λ (Dt ω) (A k) ∂P := by
      dsimp [μt]
      rw [Measure.bind_apply (hA_meas k) Λ.aemeasurable,
        lintegral_map (Λ.measurable_coe (hA_meas k)) hDt]
    have hsplit1 : ∫⁻ ω, Λ (Dt ω) (A k) ∂P =
        ∫⁻ ω in S, Λ (Dt ω) (A k) ∂P + ∫⁻ ω in Sᶜ, Λ (Dt ω) (A k) ∂P :=
      (lintegral_add_compl (fun ω ↦ Λ (Dt ω) (A k)) hS).symm
    have hint_S : ∫⁻ ω in S, Λ (Dt ω) (A k) ∂P = P S * ν (A k) := by
      calc
        ∫⁻ ω in S, Λ (Dt ω) (A k) ∂P = ∫⁻ _ in S, ν (A k) ∂P :=
          setLIntegral_congr_fun hS fun ω hω ↦
            congr_arg (fun m : Measure E ↦ m (A k)) (habsorb ω hω)
        _ = P S * ν (A k) := by rw [setLIntegral_const, mul_comm]
    have hsplit2 : ∫⁻ ω in Sᶜ, Λ (Dt ω) (A k) ∂P =
        ∫⁻ ω in Sᶜ ∩ F k, Λ (Dt ω) (A k) ∂P + ∫⁻ ω in Sᶜ \ F k, Λ (Dt ω) (A k) ∂P := by
      rw [← lintegral_inter_add_sdiff _ Sᶜ (hF_meas k)]
    have hint_Fk : ∫⁻ ω in Sᶜ ∩ F k, Λ (Dt ω) (A k) ∂P = 0 := by
      rw [inter_eq_self_of_subset_right (hF_sub k)]
      calc
        ∫⁻ ω in F k, Λ (Dt ω) (A k) ∂P = ∫⁻ _ in F k, (0 : ℝ≥0∞) ∂P :=
          setLIntegral_congr_fun (hF_meas k) fun ω hω ↦ hzero k ω hω
        _ = 0 := by simp
    have hint_rem : ∫⁻ ω in Sᶜ \ F k, Λ (Dt ω) (A k) ∂P ≤
        ENNReal.ofReal (c k) * ν (A k) * P (Sᶜ \ F k) := by
      calc
        ∫⁻ ω in Sᶜ \ F k, Λ (Dt ω) (A k) ∂P ≤
            ∫⁻ _ in Sᶜ \ F k, ENNReal.ofReal (c k) * ν (A k) ∂P :=
          setLIntegral_mono measurable_const fun ω hω ↦ hdom k ω hω
        _ = ENNReal.ofReal (c k) * ν (A k) * P (Sᶜ \ F k) := setLIntegral_const _ _
    have hμt_le : μt (A k) ≤ (P S + ENNReal.ofReal (c k) * P (Sᶜ \ F k)) * ν (A k) := by
      rw [hbind, hsplit1, hint_S, hsplit2, hint_Fk, zero_add]
      calc
        P S * ν (A k) + ∫⁻ ω in Sᶜ \ F k, Λ (Dt ω) (A k) ∂P ≤
            P S * ν (A k) + ENNReal.ofReal (c k) * ν (A k) * P (Sᶜ \ F k) :=
          add_le_add le_rfl hint_rem
        _ = (P S + ENNReal.ofReal (c k) * P (Sᶜ \ F k)) * ν (A k) := by ring
    have hνAk_pos : 0 < ν.real (A k) := ENNReal.toReal_pos (hνA k) (measure_ne_top ν (A k))
    have hdiv_le : μt.real (A k) / ν.real (A k) ≤ P.real S + c k * P.real (Sᶜ \ F k) := by
      rw [div_le_iff₀ hνAk_pos]
      have hne_top : (P S + ENNReal.ofReal (c k) * P (Sᶜ \ F k)) * ν (A k) ≠ ∞ :=
        ENNReal.mul_ne_top
          (ENNReal.add_ne_top.mpr ⟨measure_ne_top P S,
            ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P _)⟩)
          (measure_ne_top ν (A k))
      have htoReal := (ENNReal.toReal_le_toReal (measure_ne_top μt (A k)) hne_top).mpr hμt_le
      rw [ENNReal.toReal_mul, ENNReal.toReal_add (measure_ne_top P S)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P _)),
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (hc_nonneg k)] at htoReal
      exact htoReal
    have hlow := one_sub_div_le_separationDiscrepancy μt ν (hA_meas k) (hνA k)
    have hcompl : 1 - P.real S = P.real Sᶜ := (probReal_compl_eq_one_sub hS).symm
    linarith
  have hlim : Tendsto (fun k ↦ P.real Sᶜ - c k * P.real (Sᶜ \ F k)) atTop (𝓝 (P.real Sᶜ)) := by
    simpa using tendsto_const_nhds.sub htendsto
  exact le_of_tendsto' hlim hstep

/-- **Uniformly dominated support-avoidance sharpness theorem**: let
$\mu_t = (P.\mathrm{map}\,D_t).\mathrm{bind}\,\Lambda$ on a first-countable topological space $E$
with `OpensMeasurableSpace` and target probability measure $\nu$ satisfying
`MeasureTheory.Measure.IsOpenPosMeasure`. Suppose:
1. on a measurable absorption event $S \subseteq \Omega$, $\Lambda(D_t(\omega)) = \nu$;
2. there exists $C \ge 0$ such that for all $\omega \in S^c$,
   $\Lambda(D_t(\omega)) \le C \cdot \nu$; and
3. there exists an antipodal / halting point $y_* \in E$ such that for all $\omega \in S^c$,
   $y_* \notin \mathrm{support}(\Lambda(D_t(\omega)))$.
Then $\mathfrak{s}(\mu_t, \nu) = P_{\mathbb{R}}(S^c)$. -/
theorem separationDiscrepancy_bind_eq_of_notMem_support [TopologicalSpace E]
    [OpensMeasurableSpace E] [FirstCountableTopology E]
    (P : Measure Ω) [IsProbabilityMeasure P] (Λ : Kernel D E) [IsMarkovKernel Λ]
    {Dt : Ω → D} (hDt : Measurable Dt) (ν : Measure E) [IsProbabilityMeasure ν]
    [ν.IsOpenPosMeasure] {S : Set Ω} (hS : MeasurableSet S)
    (habsorb : ∀ ω ∈ S, Λ (Dt ω) = ν) {C : ℝ} (hC : 0 ≤ C)
    (hdom : ∀ ω ∈ Sᶜ, Λ (Dt ω) ≤ ENNReal.ofReal C • ν) (y_star : E)
    (havoid : ∀ ω ∈ Sᶜ, y_star ∉ (Λ (Dt ω)).support) :
    separationDiscrepancy ((P.map Dt).bind Λ) ν = P.real Sᶜ := by
  obtain ⟨U, hU_open, hU_basis⟩ := (nhds_basis_opens y_star).exists_antitone_subbasis
  let F : ℕ → Set Ω := fun k ↦ Sᶜ ∩ {ω | Λ (Dt ω) (U k) = 0}
  have hA_meas : ∀ k, MeasurableSet (U k) := fun k ↦ (hU_open k).2.measurableSet
  have hνU : ∀ k, ν (U k) ≠ 0 := fun k ↦
    ((hU_open k).2.measure_pos ν ⟨y_star, (hU_open k).1⟩).ne'
  have hF_meas : ∀ k, MeasurableSet (F k) := fun k ↦
    hS.compl.inter (hDt (measurableSet_eq_fun (Λ.measurable_coe (hA_meas k)) measurable_const))
  have hF_mono : Monotone F := by
    intro i j hij ω hω
    refine ⟨hω.1, measure_mono_null (hU_basis.antitone hij) hω.2⟩
  have hF_iUnion : (⋃ k, F k) = Sᶜ := by
    refine Subset.antisymm (iUnion_subset fun _ ↦ inter_subset_left) fun ω hω ↦ ?_
    have hnot := (hU_basis.toHasBasis.notMem_measureSupport).mp (havoid ω hω)
    obtain ⟨k, -, hk0⟩ := hnot
    exact mem_iUnion.mpr ⟨k, hω, hk0⟩
  have hrem_anti : Antitone (fun k ↦ Sᶜ \ F k) :=
    fun _ _ hij ↦ sdiff_subset_sdiff_right (hF_mono hij)
  have hrem_iInter : (⋂ k, Sᶜ \ F k) = ∅ := by
    rw [← sdiff_iUnion, hF_iUnion, sdiff_self]
  have htendsto_enn : Tendsto (fun k ↦ P (Sᶜ \ F k)) atTop (𝓝 0) := by
    have h1 := tendsto_measure_iInter_atTop (μ := P)
      (fun k ↦ (hS.compl.diff (hF_meas k)).nullMeasurableSet) hrem_anti ⟨0, measure_ne_top P _⟩
    rwa [hrem_iInter, measure_empty] at h1
  have htendsto_real : Tendsto (fun k ↦ P.real (Sᶜ \ F k)) atTop (𝓝 0) := by
    simpa [measureReal_def, Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htendsto_enn
  have htendsto_prod : Tendsto (fun k ↦ C * P.real (Sᶜ \ F k)) atTop (𝓝 0) := by
    simpa using htendsto_real.const_mul C
  exact separationDiscrepancy_bind_eq_of_shrinking_events P Λ hDt ν hS habsorb hF_meas
    (fun _ ↦ inter_subset_left) hA_meas hνU (fun _ ↦ hC) (fun _ _ hω ↦ hω.2)
    (fun k ω hω ↦ by
      simpa [smul_apply, smul_eq_mul] using hdom ω hω.1 (U k))
    htendsto_prod

end KernelIntertwiningSharpness

section MetricShrinkingBallAndWitnesses

open Metric

variable {Ω D : Type*} [MeasurableSpace Ω] [MeasurableSpace D]

/-- **Metric-space antipodal-ball sharpness criterion**: let $E$ be a metric space equipped with a
measurable space satisfying `OpensMeasurableSpace`, and let $\nu$ be a target probability measure
on $E$ satisfying `MeasureTheory.Measure.IsOpenPosMeasure`. Suppose the marginal law of $X_t$ is
intertwined through a Markov kernel $\Lambda$ from $D$ to $E$ as
$\mu_t = (P.\mathrm{map}\,D_t).\mathrm{bind}\,\Lambda$ such that:
1. on a measurable absorption event $S \subseteq \Omega$, $\Lambda(D_t(\omega)) = \nu$;
2. there exists $C \ge 0$ such that for all $\omega \in S^c$,
   $\Lambda(D_t(\omega)) \le C \cdot \nu$; and
3. there exists an antipodal point $y_* \in E$ such that for every $\omega \in S^c$, some open
   metric ball $\mathrm{ball}(y_*, r_\omega)$ ($r_\omega > 0$) has $\Lambda(D_t(\omega))$-mass
   zero.
Then $\mathfrak{s}(\mu_t, \nu) = P_{\mathbb{R}}(S^c)$. -/
theorem separationDiscrepancy_bind_eq_of_ball_null {E : Type*} [MetricSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (Λ : Kernel D E) [IsMarkovKernel Λ]
    {Dt : Ω → D} (hDt : Measurable Dt) (ν : Measure E) [IsProbabilityMeasure ν]
    [ν.IsOpenPosMeasure] {S : Set Ω} (hS : MeasurableSet S)
    (habsorb : ∀ ω ∈ S, Λ (Dt ω) = ν) {C : ℝ} (hC : 0 ≤ C)
    (hdom : ∀ ω ∈ Sᶜ, Λ (Dt ω) ≤ ENNReal.ofReal C • ν) (y_star : E)
    (hball : ∀ ω ∈ Sᶜ, ∃ r > 0, Λ (Dt ω) (ball y_star r) = 0) :
    separationDiscrepancy ((P.map Dt).bind Λ) ν = P.real Sᶜ := by
  refine separationDiscrepancy_bind_eq_of_notMem_support P Λ hDt ν hS habsorb hC hdom y_star
    fun ω hω ↦ ?_
  obtain ⟨r, hr_pos, hr_zero⟩ := hball ω hω
  exact Measure.notMem_support_iff_exists.mpr
    ⟨ball y_star r, ball_mem_nhds y_star hr_pos, hr_zero⟩

/-- **Metric-space sharp strict strong stationary time theorem**: let $T$ be linearly ordered, let
$E$ be a metric space with `OpensMeasurableSpace`, and let $\tau : \Omega \to \mathrm{WithTop}\,T$
be a strict strong stationary time for $X : T \to \Omega \to E$ with target probability measure
$\nu$ satisfying `MeasureTheory.Measure.IsOpenPosMeasure`. If at each time $t : T$, $X_t$ is
intertwined with $D_{\mathrm{proc}}(t)$ via a Markov kernel $\Lambda$ such that
$\Lambda(D_{\mathrm{proc}}(t, \omega)) = \nu$ when $\tau(\omega) < t$, while for some $C_t \ge 0$
and antipodal point $y_*(t) \in E$, every $\omega$ with $\tau(\omega) \ge t$ satisfies
$\Lambda(D_{\mathrm{proc}}(t, \omega)) \le C_t \cdot \nu$ and
$\Lambda(D_{\mathrm{proc}}(t, \omega))(\mathrm{ball}(y_*(t), r)) = 0$ for some $r > 0$, then $\tau$
is a sharp strict strong stationary time. -/
theorem isSharpStrictStrongStationaryTime_of_ball_null {T E : Type*} [LinearOrder T]
    [MetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (Λ : Kernel D E) [IsMarkovKernel Λ]
    {X : T → Ω → E} {Dproc : T → Ω → D} (hD : ∀ t, Measurable (Dproc t))
    {ν : Measure E} [IsProbabilityMeasure ν] [ν.IsOpenPosMeasure] {τ : Ω → WithTop T}
    (hτ : IsStrictStrongStationaryTime P X ν τ)
    (hintertwine : ∀ t : T, P.map (X t) = (P.map (Dproc t)).bind Λ)
    (habsorb : ∀ (t : T) (ω : Ω), τ ω < (t : WithTop T) → Λ (Dproc t ω) = ν)
    (hpre : ∀ t : T, ∃ (C : ℝ) (y_star : E), 0 ≤ C ∧
      (∀ ω, (t : WithTop T) ≤ τ ω → Λ (Dproc t ω) ≤ ENNReal.ofReal C • ν) ∧
      (∀ ω, (t : WithTop T) ≤ τ ω → ∃ r > 0, Λ (Dproc t ω) (ball y_star r) = 0)) :
    IsSharpStrictStrongStationaryTime P X ν τ := by
  refine ⟨hτ, fun t ↦ ?_⟩
  obtain ⟨C, y_star, hC, hdom, hball⟩ := hpre t
  have hmem : ∀ ω ∈ ({ω | τ ω < (t : WithTop T)}ᶜ : Set Ω), (t : WithTop T) ≤ τ ω :=
    fun _ hω ↦ not_lt.mp hω
  rw [hintertwine t]
  exact separationDiscrepancy_bind_eq_of_ball_null P Λ (hD t) ν (hτ.1 t)
    (habsorb t) hC (fun ω hω ↦ hdom ω (hmem ω hω)) y_star (fun ω hω ↦ hball ω (hmem ω hω))

/-- Positive witness for `ProbabilityTheory.IsSharpStrongStationaryTime`: on any preorder $T$ with
bottom element $\bot$ and any measurable space $E$ equipped with a probability measure $\nu$, the
stationary process $X_t = \mathrm{id}_E$ with immediate absorption time $\tau \equiv \bot$ is a
sharp inclusive strong stationary time. -/
theorem isSharpStrongStationaryTime_const_bot {T E : Type*} [Preorder T] [OrderBot T]
    [MeasurableSpace E] (ν : Measure E) [IsProbabilityMeasure ν] :
    IsSharpStrongStationaryTime ν (fun _ (x : E) ↦ x) ν
      (fun _ ↦ ((⊥ : T) : WithTop T)) := by
  have hset : ∀ t : T, {x : E | ((⊥ : T) : WithTop T) ≤ (t : WithTop T)} = univ := by
    intro t
    ext x
    simp
  refine ⟨⟨fun t ↦ by rw [hset t]; exact MeasurableSet.univ,
    fun _ ↦ measurable_id, fun t A _ ↦ ?_⟩, fun t ↦ ?_⟩
  · rw [hset t, univ_inter, measure_univ, one_mul, preimage_id']
  · rw [Measure.map_id', separationDiscrepancy_self, hset t, compl_univ, measureReal_empty]

/-- Negative witness for `ProbabilityTheory.IsStrongStationaryTime` on a measurable space with
measurable singletons: if $X_t \equiv x$ while the target law is $\delta_y$ for $x \ne y$, then
$\tau \equiv \bot$ is not an inclusive strong stationary time. -/
theorem not_isStrongStationaryTime_dirac_of_ne {T E : Type*} [Preorder T] [OrderBot T]
    [MeasurableSpace E] [MeasurableSingletonClass E] {x y : E} (hxy : x ≠ y) :
    ¬ IsStrongStationaryTime (Measure.dirac x) (fun _ (_ : E) ↦ x) (Measure.dirac y)
        (fun _ ↦ ((⊥ : T) : WithTop T)) := by
  intro hτ
  have heq := hτ.2.2 (⊥ : T) (measurableSet_singleton y)
  have hset : {z : E | ((⊥ : T) : WithTop T) ≤ ((⊥ : T) : WithTop T)} = univ := by
    ext z
    simp
  rw [hset, univ_inter] at heq
  have hlhs : (Measure.dirac x) ((fun _ : E ↦ x) ⁻¹' {y}) = 0 := by
    have hpre : (fun _ : E ↦ x) ⁻¹' ({y} : Set E) = ∅ := by
      ext z
      simp [hxy]
    simp [hpre]
  have hrhs : (Measure.dirac x) univ * (Measure.dirac y) {y} = 1 := by simp
  rw [hlhs, hrhs] at heq
  exact zero_ne_one heq

/-- Negative witness for `ProbabilityTheory.IsStrictStrongStationaryTime` on a measurable space
with measurable singletons and ordered times $t_0 < t_1$: if $X_t \equiv x$ and $\nu = \delta_y$
for $x \ne y$, then $\tau \equiv t_0$ is not a strict strong stationary time. -/
theorem not_isStrictStrongStationaryTime_dirac_of_ne {T E : Type*} [Preorder T]
    [MeasurableSpace E] [MeasurableSingletonClass E] {t₀ t₁ : T} (ht : t₀ < t₁)
    {x y : E} (hxy : x ≠ y) :
    ¬ IsStrictStrongStationaryTime (Measure.dirac x) (fun _ (_ : E) ↦ x) (Measure.dirac y)
        (fun _ ↦ (t₀ : WithTop T)) := by
  intro hτ
  have heq := hτ.2.2 t₁ (measurableSet_singleton y)
  have hset : {z : E | (t₀ : WithTop T) < (t₁ : WithTop T)} = univ := by
    ext z
    simpa using ht
  rw [hset, univ_inter] at heq
  have hlhs : (Measure.dirac x) ((fun _ : E ↦ x) ⁻¹' {y}) = 0 := by
    have hpre : (fun _ : E ↦ x) ⁻¹' ({y} : Set E) = ∅ := by
      ext z
      simp [hxy]
    simp [hpre]
  have hrhs : (Measure.dirac x) univ * (Measure.dirac y) {y} = 1 := by simp
  rw [hlhs, hrhs] at heq
  exact zero_ne_one heq

/-- Positive witness for `ProbabilityTheory.IsSharpStrictStrongStationaryTime` on the two-point
space `Bool` over discrete time $T = \mathbb{N}$: under the uniform measure $\nu$ on `Bool`, the
process starting at `false` at $t = 0$ and jumping to equilibrium $X_t(b) = b$ for $t \ge 1$ has
$\tau \equiv 0$ as a sharp strict strong stationary time, with separation discrepancy jumping from
$1$ at $t = 0$ to $0$ for $t \ge 1$. -/
theorem isSharpStrictStrongStationaryTime_bool_step :
    IsSharpStrictStrongStationaryTime
      ((1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true)
      (fun (t : ℕ) (b : Bool) ↦ if t = 0 then false else b)
      ((1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true)
      (fun _ ↦ (0 : WithTop ℕ)) := by
  set ν : Measure Bool :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true
  have : IsProbabilityMeasure ν := by
    constructor
    simp only [ν, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem (mem_univ _), mul_one, one_div]
    exact ENNReal.inv_two_add_inv_two
  let X : ℕ → Bool → Bool := fun t b ↦ if t = 0 then false else b
  let τ : Bool → WithTop ℕ := fun _ ↦ ((0 : ℕ) : WithTop ℕ)
  have hstrict : IsStrictStrongStationaryTime ν X ν τ := by
    refine ⟨fun t ↦ ?_, fun _ ↦ by fun_prop, fun t A _ ↦ ?_⟩
    · cases t with
      | zero => simp [τ]
      | succ n =>
        convert MeasurableSet.univ using 1
        ext b
        simp [τ]
    cases t with
    | zero => simp [τ]
    | succ n =>
      calc
        _ = ν A := by
          congr 1
          ext b
          simp [τ, X]
        _ = 1 * ν A := (one_mul _).symm
        _ = ν univ * ν A := by rw [measure_univ]
        _ = _ := by
          congr 2
          ext b
          simp [τ]
  refine ⟨hstrict, fun t ↦ ?_⟩
  cases t with
  | zero =>
    have hν_true : ν {true} ≠ 0 := by simp [ν]
    have hnull : ν ({ω : Bool | ((0 : ℕ) : WithTop ℕ) ≤ τ ω} ∩ X 0 ⁻¹' {true}) = 0 := by
      have hpre : X 0 ⁻¹' ({true} : Set Bool) = ∅ := by
        ext b
        simp [X]
      simp [hpre]
    have heq := separationDiscrepancy_eq_prob_ge_of_atom_avoidance ν hstrict 0
      (measurableSet_singleton true) hν_true hnull
    convert heq using 2
    ext b
    simp [τ]
  | succ n =>
    have hmap : ν.map (X (n + 1)) = ν := Measure.map_id'
    change separationDiscrepancy (ν.map (X (n + 1))) ν = _
    rw [hmap, separationDiscrepancy_self]
    symm
    rw [measureReal_def, ← ENNReal.toReal_zero]
    congr 1
    rw [← measure_empty (μ := ν)]
    congr 1
    ext b
    simp

/-- Negative witness for `ProbabilityTheory.IsSharpStrongStationaryTime`: on any measurable space
$E$ with a probability measure $\nu$, the stationary process $X_t = \mathrm{id}_E$ over
$T = \mathbb{N}$ with delayed constant time $\tau \equiv 1$ is an inclusive strong stationary time
that is not sharp, because $\mathfrak{s}(\nu, \nu) = 0 \ne 1 = \nu(\{\tau \le 0\}^c)$. -/
theorem not_isSharpStrongStationaryTime_const_one {E : Type*} [MeasurableSpace E]
    (ν : Measure E) [IsProbabilityMeasure ν] :
    IsStrongStationaryTime ν (fun (_ : ℕ) (x : E) ↦ x) ν (fun _ ↦ ((1 : ℕ) : WithTop ℕ)) ∧
      ¬ IsSharpStrongStationaryTime ν (fun (_ : ℕ) (x : E) ↦ x) ν
          (fun _ ↦ ((1 : ℕ) : WithTop ℕ)) := by
  have hstrong : IsStrongStationaryTime ν (fun (_ : ℕ) (x : E) ↦ x) ν
      (fun _ ↦ ((1 : ℕ) : WithTop ℕ)) := by
    refine ⟨fun t ↦ ?_, fun _ ↦ measurable_id, fun t A _ ↦ ?_⟩
    · by_cases ht : (1 : ℕ) ≤ t
      · convert MeasurableSet.univ using 1
        ext x
        simp [ht]
      · convert MeasurableSet.empty using 1
        ext x
        simp [ht]
    · by_cases ht : (1 : ℕ) ≤ t
      · simp [ht]
      · simp [ht]
  refine ⟨hstrong, fun hsharp ↦ ?_⟩
  have h0 := hsharp.2 0
  simp at h0

/-- Negative witness for `ProbabilityTheory.IsSharpStrictStrongStationaryTime`: on any measurable
space $E$ with a probability measure $\nu$, the stationary process $X_t = \mathrm{id}_E$ over
$T = \mathbb{N}$ with delayed constant time $\tau \equiv 1$ is a strict strong stationary time that
is not sharp, because $\mathfrak{s}(\nu, \nu) = 0 \ne 1 = \nu(\{\tau < 0\}^c)$. -/
theorem not_isSharpStrictStrongStationaryTime_const_one {E : Type*} [MeasurableSpace E]
    (ν : Measure E) [IsProbabilityMeasure ν] :
    IsStrictStrongStationaryTime ν (fun (_ : ℕ) (x : E) ↦ x) ν (fun _ ↦ ((1 : ℕ) : WithTop ℕ)) ∧
      ¬ IsSharpStrictStrongStationaryTime ν (fun (_ : ℕ) (x : E) ↦ x) ν
          (fun _ ↦ ((1 : ℕ) : WithTop ℕ)) := by
  have hstrict : IsStrictStrongStationaryTime ν (fun (_ : ℕ) (x : E) ↦ x) ν
      (fun _ ↦ ((1 : ℕ) : WithTop ℕ)) := by
    refine ⟨fun t ↦ ?_, fun _ ↦ measurable_id, fun t A _ ↦ ?_⟩
    · by_cases ht : (1 : ℕ) < t
      · convert MeasurableSet.univ using 1
        ext x
        simp [ht]
      · convert MeasurableSet.empty using 1
        ext x
        simp [ht]
    · by_cases ht : (1 : ℕ) < t
      · simp [ht]
      · simp [ht]
  refine ⟨hstrict, fun hsharp ↦ ?_⟩
  have h0 := hsharp.2 0
  simp at h0

end MetricShrinkingBallAndWitnesses

end ProbabilityTheory
