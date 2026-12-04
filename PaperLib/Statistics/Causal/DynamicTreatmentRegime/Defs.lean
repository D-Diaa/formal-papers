module

public import PaperLib.Statistics.Causal.DynamicTreatmentRegime.Histories
public import PaperLib.Statistics.Estimation.ProperScore.ConditionalLaw
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.FactorsThrough

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Dynamic Treatment Regimes: Causal Processes, Filtrations, and Arm Expectations

This module defines finite-horizon dynamic treatment regime probability processes over arbitrary
measurable state spaces and finite stagewise action spaces, together with their induced
filtrations and Doob--Dynkin conditional expectations:

1. **DTR processes and observable filtrations**: `DtrProcess`, `DtrProcess.obsActPrefix`,
   `DtrProcess.obsStatePrefix`, `DtrProcess.obsHist`, `DtrProcess.potHist`, `DtrProcess.mHist`,
   `DtrProcess.mHistAct`, and `DtrProcess.mFuturePath`.
2. **Doob--Dynkin conditional expectations, propensities, and arm expectations**:
   `DtrProcess.histCondExp`, `DtrProcess.propensity`, `DtrProcess.ae_propensity_pos_self`, and
   `DtrProcess.armCondExp` with characterization `DtrProcess.armCondExp_ae_eq_condExp_mHistAct`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators ENNReal NNReal

namespace ProbabilityTheory
open PaperLib.ProbabilityTheory

/-! ### 1. Dynamic Treatment Regime Processes and Observable Filtrations -/

/-- A finite-horizon dynamic treatment regime probability process with potential states and
potential outcomes satisfying sequential consistency. -/
structure DtrProcess {T : ℕ} (Act : Fin T → Type*) (State : Fin T → Type*) (Ω : Type*)
    [∀ t, Fintype (Act t)] [∀ t, DecidableEq (Act t)] [∀ t, MeasurableSpace (Act t)]
    [∀ t, MeasurableSingletonClass (Act t)] [∀ t, MeasurableSpace (State t)]
    [MeasurableSpace Ω] where
  /-- Ambient probability measure. -/
  P : Measure Ω
  /-- Proof that `P` is a probability measure. -/
  isProb : IsProbabilityMeasure P := by infer_instance
  /-- Observed stage-`t` action. -/
  obsAct : (t : Fin T) → Ω → Act t
  /-- Observed stage-`t` state covariates. -/
  obsState : (t : Fin T) → Ω → State t
  /-- Observed stage-`t` outcome/reward. -/
  obsOutcome : (t : Fin T) → Ω → ℝ
  /-- Potential stage-`t` state under action prefix `a : ActPrefix Act t.1`. -/
  potState : (t : Fin T) → ActPrefix Act t.1 → Ω → State t
  /-- Potential stage-`t` outcome under action prefix `a : ActPrefix Act (t.1 + 1)`. -/
  potOutcome : (t : Fin T) → ActPrefix Act (t.1 + 1) → Ω → ℝ
  /-- Measurability of `obsAct`. -/
  measurable_obsAct : ∀ t, Measurable (obsAct t)
  /-- Measurability of `obsState`. -/
  measurable_obsState : ∀ t, Measurable (obsState t)
  /-- Measurability of `obsOutcome`. -/
  measurable_obsOutcome : ∀ t, Measurable (obsOutcome t)
  /-- Measurability of `potState`. -/
  measurable_potState : ∀ t a, Measurable (potState t a)
  /-- Measurability of `potOutcome`. -/
  measurable_potOutcome : ∀ t a, Measurable (potOutcome t a)
  /-- State consistency: observed state equals potential state at observed prior actions. -/
  consistency_state : ∀ t ω, obsState t ω = potState t (fun s ↦ obsAct s.1 ω) ω
  /-- Outcome consistency: observed outcome equals potential outcome at observed actions. -/
  consistency_outcome : ∀ t ω, obsOutcome t ω = potOutcome t (fun s ↦ obsAct s.1 ω) ω

namespace DtrProcess

section Filtration

variable {T : ℕ} {Act : Fin T → Type*} {State : Fin T → Type*} {Ω : Type*}
  [∀ t, Fintype (Act t)] [∀ t, DecidableEq (Act t)] [∀ t, MeasurableSpace (Act t)]
  [∀ t, MeasurableSingletonClass (Act t)] [∀ t, MeasurableSpace (State t)]
  [mΩ : MeasurableSpace Ω]

/-- `M.P` is a probability measure. -/
instance instIsProbabilityMeasure (M : DtrProcess Act State Ω) :
    IsProbabilityMeasure M.P := M.isProb

/-- Observed action prefix up to stage `k`. -/
def obsActPrefix (M : DtrProcess Act State Ω) (k : ℕ) (ω : Ω) : ActPrefix Act k :=
  fun s ↦ M.obsAct s.1 ω

/-- Pointwise evaluation of `DtrProcess.obsActPrefix`. -/
@[simp] theorem obsActPrefix_apply (M : DtrProcess Act State Ω) (k : ℕ) (ω : Ω)
    (s : {s : Fin T // (s : ℕ) < k}) : M.obsActPrefix k ω s = M.obsAct s.1 ω := by
  rw [obsActPrefix]

/-- Definitional unfolding of `DtrProcess.obsActPrefix`. -/
theorem obsActPrefix_def (M : DtrProcess Act State Ω) (k : ℕ) :
    M.obsActPrefix k = fun ω (s : {s : Fin T // (s : ℕ) < k}) ↦ M.obsAct s.1 ω :=
  funext fun ω ↦ funext (M.obsActPrefix_apply k ω)

/-- Measurability of `DtrProcess.obsActPrefix`. -/
theorem measurable_obsActPrefix (M : DtrProcess Act State Ω) (k : ℕ) :
    Measurable (M.obsActPrefix k) :=
  Measurable.of_eval fun s ↦ by simpa only [obsActPrefix_apply] using M.measurable_obsAct s.1

/-- Observed state prefix up to stage `k`. -/
def obsStatePrefix (M : DtrProcess Act State Ω) (k : ℕ) (ω : Ω) : StatePrefix State k :=
  fun s ↦ M.obsState s.1 ω

/-- Pointwise evaluation of `DtrProcess.obsStatePrefix`. -/
@[simp] theorem obsStatePrefix_apply (M : DtrProcess Act State Ω) (k : ℕ) (ω : Ω)
    (s : {s : Fin T // (s : ℕ) ≤ k}) : M.obsStatePrefix k ω s = M.obsState s.1 ω := by
  rw [obsStatePrefix]

/-- Definitional unfolding of `DtrProcess.obsStatePrefix`. -/
theorem obsStatePrefix_def (M : DtrProcess Act State Ω) (k : ℕ) :
    M.obsStatePrefix k = fun ω (s : {s : Fin T // (s : ℕ) ≤ k}) ↦ M.obsState s.1 ω :=
  funext fun ω ↦ funext (M.obsStatePrefix_apply k ω)

/-- Measurability of `DtrProcess.obsStatePrefix`. -/
theorem measurable_obsStatePrefix (M : DtrProcess Act State Ω) (k : ℕ) :
    Measurable (M.obsStatePrefix k) :=
  Measurable.of_eval fun s ↦ by simpa only [obsStatePrefix_apply] using M.measurable_obsState s.1

/-- Observed history at stage `t`. -/
def obsHist (M : DtrProcess Act State Ω) (t : Fin T) (ω : Ω) : Hist Act State t :=
  (M.obsActPrefix t.1 ω, M.obsStatePrefix t.1 ω)

/-- First projection of `DtrProcess.obsHist`. -/
@[simp] theorem obsHist_fst (M : DtrProcess Act State Ω) (t : Fin T) (ω : Ω) :
    (M.obsHist t ω).1 = M.obsActPrefix t.1 ω := by rw [obsHist]

/-- Second projection of `DtrProcess.obsHist`. -/
@[simp] theorem obsHist_snd (M : DtrProcess Act State Ω) (t : Fin T) (ω : Ω) :
    (M.obsHist t ω).2 = M.obsStatePrefix t.1 ω := by rw [obsHist]

/-- Definitional unfolding of `DtrProcess.obsHist`. -/
theorem obsHist_def (M : DtrProcess Act State Ω) (t : Fin T) :
    M.obsHist t = fun ω ↦ (M.obsActPrefix t.1 ω, M.obsStatePrefix t.1 ω) :=
  funext fun ω ↦ Prod.ext (obsHist_fst M t ω) (obsHist_snd M t ω)

/-- Measurability of `DtrProcess.obsHist`. -/
theorem measurable_obsHist (M : DtrProcess Act State Ω) (t : Fin T) :
    Measurable (M.obsHist t) := by
  rw [obsHist_def]; exact (M.measurable_obsActPrefix t.1).prodMk (M.measurable_obsStatePrefix t.1)

/-- Potential history at stage `t` induced by action prefix `a : ActPrefix Act t.1`. -/
def potHist (M : DtrProcess Act State Ω) (t : Fin T) (a : ActPrefix Act t.1) (ω : Ω) :
    Hist Act State t := (a, fun s ↦ M.potState s.1 (restrictActPrefix s.2 a) ω)

/-- First projection of `DtrProcess.potHist`. -/
@[simp] theorem potHist_fst (M : DtrProcess Act State Ω) (t : Fin T) (a : ActPrefix Act t.1)
    (ω : Ω) : (M.potHist t a ω).1 = a := by rw [potHist]

/-- Second projection of `DtrProcess.potHist`. -/
@[simp] theorem potHist_snd (M : DtrProcess Act State Ω) (t : Fin T) (a : ActPrefix Act t.1)
    (ω : Ω) :
    (M.potHist t a ω).2 = fun s : {s : Fin T // (s : ℕ) ≤ t.1} ↦
      M.potState s.1 (restrictActPrefix s.2 a) ω := by rw [potHist]

/-- Definitional unfolding of `DtrProcess.potHist`. -/
theorem potHist_def (M : DtrProcess Act State Ω) (t : Fin T) (a : ActPrefix Act t.1) :
    M.potHist t a = fun ω ↦
      (a, fun s : {s : Fin T // (s : ℕ) ≤ t.1} ↦
        M.potState s.1 (restrictActPrefix s.2 a) ω) :=
  funext fun ω ↦ Prod.ext (potHist_fst M t a ω) (potHist_snd M t a ω)

/-- Measurability of `DtrProcess.potHist`. -/
theorem measurable_potHist (M : DtrProcess Act State Ω) (t : Fin T) (a : ActPrefix Act t.1) :
    Measurable (M.potHist t a) := by
  rw [potHist_def]
  exact measurable_const.prodMk (Measurable.of_eval fun s ↦ M.measurable_potState s.1 _)

/-- Potential history evaluated at observed actions equals observed history. -/
@[simp] theorem potHist_obsActPrefix (M : DtrProcess Act State Ω) (t : Fin T) (ω : Ω) :
    M.potHist t (M.obsActPrefix t.1 ω) ω = M.obsHist t ω := by
  ext s
  · simp
  · simp only [potHist_snd, obsHist_snd, obsStatePrefix_apply, M.consistency_state s.1 ω]
    congr 1; ext x; simp

/-- Stage-`t` observable history $\sigma$-algebra `σ(H_t)`. -/
@[instance_reducible] def mHist (M : DtrProcess Act State Ω) (t : Fin T) :
    MeasurableSpace Ω :=
  MeasurableSpace.comap (M.obsHist t) inferInstance

/-- Definitional unfolding of `DtrProcess.mHist`. -/
theorem mHist_def (M : DtrProcess Act State Ω) (t : Fin T) :
    M.mHist t = MeasurableSpace.comap (M.obsHist t) inferInstance := by rw [mHist]

/-- Stage-`t` history-and-action $\sigma$-algebra `σ(H_t, A_t)`. -/
@[instance_reducible] def mHistAct (M : DtrProcess Act State Ω) (t : Fin T) :
    MeasurableSpace Ω :=
  M.mHist t ⊔ MeasurableSpace.comap (M.obsAct t) inferInstance

/-- Definitional unfolding of `DtrProcess.mHistAct`. -/
theorem mHistAct_def (M : DtrProcess Act State Ω) (t : Fin T) :
    M.mHistAct t = M.mHist t ⊔ MeasurableSpace.comap (M.obsAct t) inferInstance := by rw [mHistAct]

/-- `M.mHist t` is a sub-$\sigma$-algebra of the ambient $\sigma$-algebra. -/
theorem mHist_le (M : DtrProcess Act State Ω) (t : Fin T) : M.mHist t ≤ mΩ := by
  rw [mHist_def]; exact (M.measurable_obsHist t).comap_le

/-- Monotonicity of the observable history filtration. -/
theorem mHist_mono (M : DtrProcess Act State Ω) {ℓ t : Fin T} (h : ℓ ≤ t) :
    M.mHist ℓ ≤ M.mHist t := by
  have heq : M.obsHist ℓ = truncHist h ∘ M.obsHist t := by
    ext ω s <;> simp [truncHist_fst, truncHist_snd]
  rw [mHist_def, mHist_def, heq, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (measurable_truncHist h).comap_le

/-- `M.mHist t ≤ M.mHistAct t`. -/
theorem mHist_le_mHistAct (M : DtrProcess Act State Ω) (t : Fin T) :
    M.mHist t ≤ M.mHistAct t := by rw [mHistAct_def]; exact le_sup_left

/-- `M.mHistAct t` is a sub-$\sigma$-algebra of the ambient $\sigma$-algebra. -/
theorem mHistAct_le (M : DtrProcess Act State Ω) (t : Fin T) : M.mHistAct t ≤ mΩ := by
  rw [mHistAct_def]; exact sup_le (M.mHist_le t) (M.measurable_obsAct t).comap_le

/-- For `t < s`, `M.mHistAct t ≤ M.mHist s`. -/
theorem mHistAct_le_mHist_of_lt (M : DtrProcess Act State Ω) {t s : Fin T} (h : t < s) :
    M.mHistAct t ≤ M.mHist s := by
  rw [mHistAct_def]; refine sup_le (M.mHist_mono h.le) ?_
  have heq : M.obsAct t = (fun p : Hist Act State s ↦ p.1 ⟨t, h⟩) ∘ M.obsHist s := by
    ext ω; simp
  rw [mHist_def, heq, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono
    ((measurable_pi_apply (⟨t, h⟩ : {u : Fin T // (u : ℕ) < s.1})).comp measurable_fst).comap_le

/-- Future potential-path $\sigma$-algebra from stage `t` onward along regime prefix `a`. -/
@[instance_reducible] def mFuturePath (M : DtrProcess Act State Ω) (t : Fin T)
    (a : ActPrefix Act T) : MeasurableSpace Ω :=
  (⨆ s : {s : Fin T // t ≤ s}, MeasurableSpace.comap
    (M.potOutcome s.1 (restrictActPrefix (Nat.succ_le_of_lt s.1.2) a)) inferInstance) ⊔
  (⨆ u : {u : Fin T // t < u}, MeasurableSpace.comap
    (M.potState u.1 (restrictActPrefix u.1.2.le a)) inferInstance)

/-- Definitional unfolding of `DtrProcess.mFuturePath`. -/
theorem mFuturePath_def (M : DtrProcess Act State Ω) (t : Fin T) (a : ActPrefix Act T) :
    M.mFuturePath t a =
      (⨆ s : {s : Fin T // t ≤ s}, MeasurableSpace.comap
        (M.potOutcome s.1 (restrictActPrefix (Nat.succ_le_of_lt s.1.2) a)) inferInstance) ⊔
      (⨆ u : {u : Fin T // t < u}, MeasurableSpace.comap
        (M.potState u.1 (restrictActPrefix u.1.2.le a)) inferInstance) := by rw [mFuturePath]

/-- `M.mFuturePath t a` is a sub-$\sigma$-algebra of the ambient $\sigma$-algebra. -/
theorem mFuturePath_le (M : DtrProcess Act State Ω) (t : Fin T) (a : ActPrefix Act T) :
    M.mFuturePath t a ≤ mΩ := by
  rw [mFuturePath_def]
  exact sup_le (iSup_le fun s ↦ (M.measurable_potOutcome s.1 _).comap_le)
    (iSup_le fun u ↦ (M.measurable_potState u.1 _).comap_le)

/-- `M.obsHist t` is measurable with respect to `M.mHist t`. -/
theorem mHist_obsHist_measurable (M : DtrProcess Act State Ω) (t : Fin T) :
    @Measurable Ω (Hist Act State t) (M.mHist t) _ (M.obsHist t) :=
  measurable_iff_comap_le.mpr (M.mHist_def t).ge

end Filtration

/-! ### 2. Doob--Dynkin Conditional Expectations, Propensities, and Arm Expectations -/

section PropensityAndArmCondExp

variable {T : ℕ} {Act : Fin T → Type*} {State : Fin T → Type*} {Ω : Type*}
  [∀ t, Fintype (Act t)] [∀ t, DecidableEq (Act t)] [∀ t, MeasurableSpace (Act t)]
  [∀ t, MeasurableSingletonClass (Act t)] [∀ t, MeasurableSpace (State t)]
  [mΩ : MeasurableSpace Ω]

/-- Rewriting an action-gated branch `(if M.obsAct t ω = a then Z ω else 0)` as an indicator. -/
theorem ite_act_eq_indicator (M : DtrProcess Act State Ω) (t : Fin T) (a : Act t) (Z : Ω → ℝ) :
    (fun ω ↦ if M.obsAct t ω = a then Z ω else 0) = (M.obsAct t ⁻¹' {a}).indicator Z := by
  ext ω; by_cases ha : M.obsAct t ω = a <;> simp [ha]

/-- Action-gated truncation of an integrable function remains integrable. -/
theorem integrable_ite_act (M : DtrProcess Act State Ω) {Z : Ω → ℝ} (hZ : Integrable Z M.P)
    (t : Fin T) (a : Act t) :
    Integrable (fun ω ↦ if M.obsAct t ω = a then Z ω else 0) M.P := by
  rw [M.ite_act_eq_indicator]
  exact hZ.indicator (M.measurable_obsAct t (measurableSet_singleton a))

/-- Doob--Dynkin measurable version `Hist Act State t → ℝ` of `M.P[Z | M.mHist t]`. -/
def histCondExp (M : DtrProcess Act State Ω) (t : Fin T) (Z : Ω → ℝ) : Hist Act State t → ℝ :=
  Classical.choose (StronglyMeasurable.exists_eq_measurable_comp
    (show StronglyMeasurable[MeasurableSpace.comap (M.obsHist t) inferInstance]
      (M.P[Z | M.mHist t]) from M.mHist_def t ▸ stronglyMeasurable_condExp))

/-- Definitional unfolding of `DtrProcess.histCondExp`. -/
theorem histCondExp_def (M : DtrProcess Act State Ω) (t : Fin T) (Z : Ω → ℝ) :
    M.histCondExp t Z = Classical.choose (StronglyMeasurable.exists_eq_measurable_comp
      (show StronglyMeasurable[MeasurableSpace.comap (M.obsHist t) inferInstance]
        (M.P[Z | M.mHist t]) from M.mHist_def t ▸ stronglyMeasurable_condExp)) := by
  rw [histCondExp]

private lemma histCondExp_spec (M : DtrProcess Act State Ω) (t : Fin T) (Z : Ω → ℝ) :
    StronglyMeasurable (M.histCondExp t Z) ∧
      M.P[Z | M.mHist t] = M.histCondExp t Z ∘ M.obsHist t := by
  have hex := StronglyMeasurable.exists_eq_measurable_comp
    (show StronglyMeasurable[MeasurableSpace.comap (M.obsHist t) inferInstance]
        (M.P[Z | M.mHist t]) from
      M.mHist_def t ▸ stronglyMeasurable_condExp)
  rw [show M.histCondExp t Z = Classical.choose hex from M.histCondExp_def t Z]
  exact Classical.choose_spec hex

/-- Strong measurability of `DtrProcess.histCondExp`. -/
theorem stronglyMeasurable_histCondExp (M : DtrProcess Act State Ω) (t : Fin T) (Z : Ω → ℝ) :
    StronglyMeasurable (M.histCondExp t Z) := (histCondExp_spec M t Z).1

/-- Measurability of `DtrProcess.histCondExp`. -/
theorem measurable_histCondExp (M : DtrProcess Act State Ω) (t : Fin T) (Z : Ω → ℝ) :
    Measurable (M.histCondExp t Z) := (M.stronglyMeasurable_histCondExp t Z).measurable

/-- Composing `DtrProcess.histCondExp` with `M.obsHist t` equals `M.P[Z | M.mHist t]`. -/
theorem histCondExp_comp_obsHist (M : DtrProcess Act State Ω) (t : Fin T) (Z : Ω → ℝ) :
    M.histCondExp t Z ∘ M.obsHist t = M.P[Z | M.mHist t] := (histCondExp_spec M t Z).2.symm

/-- Pointwise evaluation of `DtrProcess.histCondExp` at `M.obsHist t ω`. -/
theorem histCondExp_obsHist (M : DtrProcess Act State Ω) (t : Fin T) (Z : Ω → ℝ) (ω : Ω) :
    M.histCondExp t Z (M.obsHist t ω) = M.P[Z | M.mHist t] ω :=
  congrFun (M.histCondExp_comp_obsHist t Z) ω

/-- Stage-`t` observable propensity score `P(A_t = a | H_t = h)`. -/
def propensity (M : DtrProcess Act State Ω) (t : Fin T) (h : Hist Act State t)
    (a : Act t) : ℝ :=
  Classical.choose (StronglyMeasurable.exists_eq_measurable_comp
    (show StronglyMeasurable[MeasurableSpace.comap (M.obsHist t) inferInstance]
        (fun ω ↦ condProbLaw M.P (M.obsAct t) (M.mHist t) (M.mHist_le t) ω a) from
      M.mHist_def t ▸ ((measurable_pi_apply a).comp
        (measurable_condProbLaw M.P (M.obsAct t) (M.mHist t)
          (M.mHist_le t))).stronglyMeasurable))
    h

/-- Definitional unfolding of `DtrProcess.propensity`. -/
theorem propensity_def (M : DtrProcess Act State Ω) (t : Fin T) (h : Hist Act State t)
    (a : Act t) : M.propensity t h a = Classical.choose
      (StronglyMeasurable.exists_eq_measurable_comp
        (show StronglyMeasurable[MeasurableSpace.comap (M.obsHist t) inferInstance]
            (fun ω ↦ condProbLaw M.P (M.obsAct t) (M.mHist t) (M.mHist_le t) ω a) from
          M.mHist_def t ▸ ((measurable_pi_apply a).comp
            (measurable_condProbLaw M.P (M.obsAct t) (M.mHist t)
              (M.mHist_le t))).stronglyMeasurable)) h := by
  rw [propensity]

private lemma propensity_spec (M : DtrProcess Act State Ω) (t : Fin T) (a : Act t) :
    StronglyMeasurable (fun h ↦ M.propensity t h a) ∧
      (fun ω ↦ condProbLaw M.P (M.obsAct t) (M.mHist t) (M.mHist_le t) ω a) =
        (fun h ↦ M.propensity t h a) ∘ M.obsHist t := by
  have hex := StronglyMeasurable.exists_eq_measurable_comp
    (show StronglyMeasurable[MeasurableSpace.comap (M.obsHist t) inferInstance]
        (fun ω ↦ condProbLaw M.P (M.obsAct t) (M.mHist t) (M.mHist_le t) ω a) from
      M.mHist_def t ▸ ((measurable_pi_apply a).comp
        (measurable_condProbLaw M.P (M.obsAct t) (M.mHist t)
          (M.mHist_le t))).stronglyMeasurable)
  rw [show (fun h ↦ M.propensity t h a) = Classical.choose hex from
    funext fun h ↦ M.propensity_def t h a]
  exact Classical.choose_spec hex

/-- Measurability of `DtrProcess.propensity` in history `h`. -/
theorem measurable_propensity (M : DtrProcess Act State Ω) (t : Fin T) (a : Act t) :
    Measurable (fun h ↦ M.propensity t h a) := (propensity_spec M t a).1.measurable

/-- Evaluation of `M.propensity` at `M.obsHist t ω` recovers `condProbLaw`. -/
theorem propensity_obsHist (M : DtrProcess Act State Ω) (t : Fin T) (ω : Ω) (a : Act t) :
    M.propensity t (M.obsHist t ω) a =
      condProbLaw M.P (M.obsAct t) (M.mHist t) (M.mHist_le t) ω a :=
  (congrFun (propensity_spec M t a).2 ω).symm

/-- Nonnegativity of `M.propensity t (M.obsHist t ω) a` everywhere on `Ω`. -/
theorem propensity_obsHist_nonneg (M : DtrProcess Act State Ω) (t : Fin T) (ω : Ω) (a : Act t) :
    0 ≤ M.propensity t (M.obsHist t ω) a := by
  rw [M.propensity_obsHist]
  exact (isProbDist_condProbLaw M.P (M.obsAct t) (M.mHist t) (M.mHist_le t) ω).nonneg a

/-- Upper bound `M.propensity t (M.obsHist t ω) a ≤ 1` everywhere on `Ω`. -/
theorem propensity_obsHist_le_one (M : DtrProcess Act State Ω) (t : Fin T) (ω : Ω) (a : Act t) :
    M.propensity t (M.obsHist t ω) a ≤ 1 := by
  rw [M.propensity_obsHist]
  exact (isProbDist_condProbLaw M.P (M.obsAct t) (M.mHist t) (M.mHist_le t) ω).le_one a

/-- Action propensities sum to `1` at every observed history `M.obsHist t ω`. -/
theorem sum_propensity_obsHist (M : DtrProcess Act State Ω) (t : Fin T) (ω : Ω) :
    ∑ a : Act t, M.propensity t (M.obsHist t ω) a = 1 := by
  simp_rw [M.propensity_obsHist]
  exact (isProbDist_condProbLaw M.P (M.obsAct t) (M.mHist t) (M.mHist_le t) ω).sum_eq_one

/-- `M.propensity t (M.obsHist t ·) a` agrees a.e. with the conditional indicator expectation. -/
theorem propensity_ae_eq_condExp (M : DtrProcess Act State Ω) (t : Fin T) (a : Act t) :
    (fun ω ↦ M.propensity t (M.obsHist t ω) a) =ᵐ[M.P]
      M.P[(M.obsAct t ⁻¹' {a}).indicator (fun _ ↦ (1 : ℝ)) | M.mHist t] := by
  simp_rw [M.propensity_obsHist]
  exact condProbLaw_ae_eq_condExp_indicator M.P (M.measurable_obsAct t) (M.mHist_le t) a

private lemma propensity_zero_inter_act_null (M : DtrProcess Act State Ω) (t : Fin T) (a : Act t) :
    M.P ({ω | M.propensity t (M.obsHist t ω) a = 0} ∩ M.obsAct t ⁻¹' {a}) = 0 := by
  have hEm : MeasurableSet[M.mHist t] {ω | M.propensity t (M.obsHist t ω) a = 0} :=
    ((M.measurable_propensity t a).comp (mHist_obsHist_measurable M t))
      (measurableSet_singleton 0)
  have hint0 : ∫ ω in {ω | M.propensity t (M.obsHist t ω) a = 0},
      condProbLaw M.P (M.obsAct t) (M.mHist t) (M.mHist_le t) ω a ∂M.P = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun ω hω ↦ by
      rw [← M.propensity_obsHist t ω a]; exact hω
  exact (measureReal_eq_zero_iff (measure_ne_top M.P _)).mp <| by
    rw [← setIntegral_condProbLaw M.P (M.measurable_obsAct t) (M.mHist_le t) hEm a, hint0]

/-- Observed actions have positive conditional propensity almost everywhere. -/
theorem ae_propensity_pos_self (M : DtrProcess Act State Ω) (t : Fin T) :
    ∀ᵐ ω ∂M.P, 0 < M.propensity t (M.obsHist t ω) (M.obsAct t ω) :=
  measure_mono_null
    (show {ω | ¬ 0 < M.propensity t (M.obsHist t ω) (M.obsAct t ω)} ⊆
        ⋃ a : Act t, {ω | M.propensity t (M.obsHist t ω) a = 0} ∩ M.obsAct t ⁻¹' {a} from
      fun ω hω ↦ Set.mem_iUnion.mpr ⟨M.obsAct t ω,
        le_antisymm (not_lt.mp hω) (M.propensity_obsHist_nonneg t ω _), rfl⟩)
    (measure_iUnion_null (propensity_zero_inter_act_null M t))

/-- Stage-`t` conditional expectation of `Z` given history `h` and action `a`. -/
def armCondExp (M : DtrProcess Act State Ω) (t : Fin T) (Z : Ω → ℝ) (h : Hist Act State t)
    (a : Act t) : ℝ :=
  M.histCondExp t (fun ω ↦ if M.obsAct t ω = a then Z ω else 0) h / M.propensity t h a

/-- Definitional unfolding of `DtrProcess.armCondExp`. -/
theorem armCondExp_def (M : DtrProcess Act State Ω) (t : Fin T) (Z : Ω → ℝ)
    (h : Hist Act State t) (a : Act t) : M.armCondExp t Z h a =
      M.histCondExp t (fun ω ↦ if M.obsAct t ω = a then Z ω else 0) h /
        M.propensity t h a := by
  rw [armCondExp]

/-- Measurability of `DtrProcess.armCondExp` in history `h`. -/
theorem measurable_armCondExp (M : DtrProcess Act State Ω) (t : Fin T) (Z : Ω → ℝ) (a : Act t) :
    Measurable (fun h ↦ M.armCondExp t Z h a) := by
  rw [show (fun h ↦ M.armCondExp t Z h a) = fun h ↦ M.histCondExp t
    (fun ω ↦ if M.obsAct t ω = a then Z ω else 0) h / M.propensity t h a from
    funext fun h ↦ M.armCondExp_def t Z h a]
  exact (M.measurable_histCondExp t _).div (M.measurable_propensity t a)

/-- Almost-sure boundedness of `DtrProcess.armCondExp` under a.e. bounded `Z`. -/
theorem armCondExp_ae_bounded (M : DtrProcess Act State Ω) {Z : Ω → ℝ} {C : ℝ}
    (hZ : ∀ᵐ ω ∂M.P, |Z ω| ≤ C) (hC : 0 ≤ C) (t : Fin T) (a : Act t) :
    ∀ᵐ ω ∂M.P, |M.armCondExp t Z (M.obsHist t ω) a| ≤ C := by
  let W : Ω → ℝ := fun ω ↦ if M.obsAct t ω = a then Z ω else 0
  by_cases hW : Integrable W M.P
  case neg =>
    filter_upwards with ω
    rw [M.armCondExp_def, M.histCondExp_obsHist, condExp_of_not_integrable hW]
    simpa [Pi.zero_apply, zero_div] using hC
  have hI : Integrable ((M.obsAct t ⁻¹' {a}).indicator (fun _ ↦ C)) M.P :=
    (integrable_const C).indicator (M.measurable_obsAct t (measurableSet_singleton a))
  have hWI : (fun ω ↦ |W ω|) ≤ᵐ[M.P] (M.obsAct t ⁻¹' {a}).indicator (fun _ ↦ C) := by
    filter_upwards [hZ] with ω hω; by_cases ha : M.obsAct t ω = a <;> simp [W, ha, hω]
  have hce3 : M.P[(M.obsAct t ⁻¹' {a}).indicator (fun _ ↦ C) | M.mHist t] =ᵐ[M.P]
      fun ω ↦ C * M.propensity t (M.obsHist t ω) a := by
    have hsm : (M.obsAct t ⁻¹' {a}).indicator (fun _ ↦ C) =
        C • (M.obsAct t ⁻¹' {a}).indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω; by_cases ha : M.obsAct t ω = a <;> simp [ha]
    rw [hsm]
    filter_upwards
      [condExp_smul C ((M.obsAct t ⁻¹' {a}).indicator fun _ ↦ (1 : ℝ)) (M.mHist t),
       M.propensity_ae_eq_condExp t a] with ω h1 h2
    simp only [Pi.smul_apply, smul_eq_mul] at h1; rw [h1, ← h2]
  filter_upwards [abs_condExp_ae_le_condExp_abs W, condExp_mono hW.abs hI hWI, hce3]
    with ω h1 h2 h3
  rw [M.armCondExp_def, M.histCondExp_obsHist]
  have hbd : |M.P[W | M.mHist t] ω| ≤ C * M.propensity t (M.obsHist t ω) a := h3 ▸ (h1.trans h2)
  rcases eq_or_lt_of_le (M.propensity_obsHist_nonneg t ω a) with hp0 | hppos
  · rw [← hp0, mul_zero] at hbd
    simpa [abs_eq_zero.mp (le_antisymm hbd (abs_nonneg _)), ← hp0] using hC
  · rw [abs_div, abs_of_pos hppos]; exact (div_le_iff₀ hppos).mpr hbd

/-- Multiplying `armCondExp` by propensity cancels the denominator a.e. -/
theorem armCondExp_mul_propensity_ae_eq (M : DtrProcess Act State Ω) {Z : Ω → ℝ}
    (hZ : Integrable Z M.P) (t : Fin T) (a : Act t) :
    ∀ᵐ ω ∂M.P, M.armCondExp t Z (M.obsHist t ω) a * M.propensity t (M.obsHist t ω) a =
      M.P[fun ω' ↦ if M.obsAct t ω' = a then Z ω' else 0 | M.mHist t] ω := by
  let E : Set Ω := {ω | M.propensity t (M.obsHist t ω) a = 0}
  have hEm : MeasurableSet[M.mHist t] E :=
    ((M.measurable_propensity t a).comp (mHist_obsHist_measurable M t))
      (measurableSet_singleton 0)
  let W : Ω → ℝ := fun ω ↦ if M.obsAct t ω = a then Z ω else 0
  have hEW : E.indicator W =ᵐ[M.P] 0 := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun ω hω ↦ ?_) (propensity_zero_inter_act_null M t a)
    by_contra hnot
    exact hω (by by_cases h1 : ω ∈ E <;> by_cases h2 : M.obsAct t ω = a <;> simp_all [E, W])
  have hEcond : E.indicator (M.P[W | M.mHist t]) =ᵐ[M.P] 0 := by
    have h1 := condExp_indicator (integrable_ite_act M hZ t a) hEm
    have h2 : M.P[E.indicator W | M.mHist t] =ᵐ[M.P] M.P[0 | M.mHist t] := condExp_congr_ae hEW
    rw [condExp_zero] at h2; exact h1.symm.trans h2
  filter_upwards [hEcond] with ω hω
  rw [M.armCondExp_def, M.histCondExp_obsHist]
  by_cases hp0 : M.propensity t (M.obsHist t ω) a = 0
  · have hN0 : M.P[W | M.mHist t] ω = 0 := by simpa [E, hp0] using hω
    change M.P[W | M.mHist t] ω / M.propensity t (M.obsHist t ω) a *
      M.propensity t (M.obsHist t ω) a = M.P[W | M.mHist t] ω
    rw [hN0, hp0, zero_div, zero_mul]
  · exact div_mul_cancel₀ _ hp0

@[instance_reducible]
private def mHistActSlice (M : DtrProcess Act State Ω) (t : Fin T) : MeasurableSpace Ω where
  MeasurableSet' U := ∀ b : Act t, ∃ B, MeasurableSet[M.mHist t] B ∧
    U ∩ M.obsAct t ⁻¹' {b} = B ∩ M.obsAct t ⁻¹' {b}
  measurableSet_empty _ := ⟨∅, @MeasurableSet.empty Ω (M.mHist t), by simp⟩
  measurableSet_compl U hU b := by
    obtain ⟨B, hB, hEq⟩ := hU b
    refine ⟨Bᶜ, @MeasurableSet.compl Ω B (M.mHist t) hB, ?_⟩
    ext ω; have h := Set.ext_iff.mp hEq ω
    simp only [Set.mem_inter_iff, Set.mem_compl_iff] at h ⊢; tauto
  measurableSet_iUnion f hf b :=
    ⟨⋃ n, (hf n b).choose,
      @MeasurableSet.iUnion Ω ℕ (M.mHist t) _ _ fun n ↦ (hf n b).choose_spec.1, by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_iUnion]
      exact ⟨fun ⟨⟨n, hn⟩, ha⟩ ↦
        ⟨⟨n, ((Set.ext_iff.mp (hf n b).choose_spec.2 ω).mp ⟨hn, ha⟩).1⟩, ha⟩,
        fun ⟨⟨n, hn⟩, ha⟩ ↦
        ⟨⟨n, ((Set.ext_iff.mp (hf n b).choose_spec.2 ω).mpr ⟨hn, ha⟩).1⟩, ha⟩⟩⟩

private lemma mHistAct_inter_act (M : DtrProcess Act State Ω) (t : Fin T) {S : Set Ω}
    (hS : MeasurableSet[M.mHistAct t] S) (a : Act t) :
    ∃ B, MeasurableSet[M.mHist t] B ∧ S ∩ M.obsAct t ⁻¹' {a} = B ∩ M.obsAct t ⁻¹' {a} := by
  have hle : M.mHistAct t ≤ mHistActSlice M t := by
    rw [M.mHistAct_def]; refine sup_le (fun U hU b ↦ ⟨U, hU, rfl⟩) ?_
    rintro _ ⟨V, _, rfl⟩ b
    by_cases hb : b ∈ V
    · exact ⟨Set.univ, @MeasurableSet.univ Ω (M.mHist t),
        by ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
          Set.mem_univ, true_and]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hb, h⟩⟩⟩
    · exact ⟨∅, @MeasurableSet.empty Ω (M.mHist t),
        by ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
          Set.mem_empty_iff_false, false_and, iff_false]; exact fun ⟨hV, hEq⟩ ↦ hb (hEq ▸ hV)⟩
  exact hle S hS a

private lemma condExp_indicator_act_mul (M : DtrProcess Act State Ω) (t : Fin T) (a : Act t)
    {f : Ω → ℝ} (hf_m : StronglyMeasurable[M.mHist t] f)
    (hf_int : Integrable (((M.obsAct t ⁻¹' {a}).indicator fun _ ↦ (1 : ℝ)) * f) M.P) :
    M.P[((M.obsAct t ⁻¹' {a}).indicator fun _ ↦ (1 : ℝ)) * f | M.mHist t] =ᵐ[M.P]
      fun ω ↦ M.propensity t (M.obsHist t ω) a * f ω := by
  have hS := M.measurable_obsAct t (measurableSet_singleton a)
  have hpull := condExp_mul_of_stronglyMeasurable_right (μ := M.P) (m := M.mHist t) hf_m hf_int
    ((integrable_const 1).indicator hS)
  filter_upwards [hpull, M.propensity_ae_eq_condExp t a] with ω h1 h2
  simp only [Pi.mul_apply] at h1 ⊢; rw [h1, ← h2]

/-- `M.armCondExp t Z (M.obsHist t ·) (M.obsAct t ·)` represents `M.P[Z | M.mHistAct t]`. -/
theorem armCondExp_ae_eq_condExp_mHistAct (M : DtrProcess Act State Ω) {Z : Ω → ℝ}
    (hZ : Integrable Z M.P) (t : Fin T) :
    (fun ω ↦ M.armCondExp t Z (M.obsHist t ω) (M.obsAct t ω)) =ᵐ[M.P]
      M.P[Z | M.mHistAct t] := by
  let g : Ω → ℝ := fun ω ↦ M.armCondExp t Z (M.obsHist t ω) (M.obsAct t ω)
  let hArm : Act t → Ω → ℝ := fun a ω ↦ M.armCondExp t Z (M.obsHist t ω) a
  have hhArm_m : ∀ a, Measurable[M.mHist t] (hArm a) := fun a ↦
    (M.measurable_armCondExp t Z a).comp (mHist_obsHist_measurable M t)
  have hg_eq : g = ∑ a : Act t, (M.obsAct t ⁻¹' {a}).indicator (hArm a) := by
    ext ω; rw [Finset.sum_apply, Finset.sum_eq_single (M.obsAct t ω)]
    · simp [g, hArm]
    · intro b _ hb; simp [Set.indicator_of_notMem, Ne.symm hb]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hg_m : Measurable[M.mHistAct t] g := by
    rw [show g = fun ω ↦ ∑ a : Act t, (M.obsAct t ⁻¹' {a}).indicator (hArm a) ω from
      funext fun ω ↦ by rw [hg_eq, Finset.sum_apply]]
    refine Finset.measurable_sum (M := ℝ) (m := M.mHistAct t) Finset.univ fun a _ ↦
      ((hhArm_m a).mono (M.mHist_le_mHistAct t) le_rfl).indicator ?_
    rw [M.mHistAct_def]
    exact (le_sup_right : MeasurableSpace.comap (M.obsAct t) inferInstance ≤ _)
      _ ⟨{a}, measurableSet_singleton a, rfl⟩
  have harm_int : ∀ a : Act t, Integrable ((M.obsAct t ⁻¹' {a}).indicator (hArm a)) M.P := by
    intro a; let S : Set Ω := M.obsAct t ⁻¹' {a}
    have hS : MeasurableSet S := M.measurable_obsAct t (measurableSet_singleton a)
    let W : Ω → ℝ := fun ω ↦ if M.obsAct t ω = a then Z ω else 0
    let φ : ℕ → Ω → ℝ := fun n ω ↦ min |hArm a ω| (n : ℝ)
    have hφ_m : ∀ n, Measurable[M.mHist t] (φ n) := fun n ↦
      (continuous_abs.measurable.comp (hhArm_m a)).min measurable_const
    have hφ_int : ∀ n, Integrable (φ n) M.P := fun n ↦
      Integrable.of_bound ((hφ_m n).mono (M.mHist_le t) le_rfl).aestronglyMeasurable n
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (le_min (abs_nonneg _) (Nat.cast_nonneg n))]
          exact min_le_right _ _)
    have hbound : ∀ n, ∫ ω in S, φ n ω ∂M.P ≤ ∫ ω, |M.P[W | M.mHist t] ω| ∂M.P := fun n ↦ by
      have h1 : ∫ ω in S, φ n ω ∂M.P = ∫ ω, ((S.indicator fun _ ↦ (1 : ℝ)) * φ n) ω ∂M.P := by
        rw [← integral_indicator hS]; congr 1; ext ω; by_cases hω : ω ∈ S <;> simp [hω]
      have hprod_int : Integrable ((S.indicator fun _ ↦ (1 : ℝ)) * φ n) M.P := by
        rw [show (S.indicator fun _ ↦ (1 : ℝ)) * φ n = S.indicator (φ n) from
          by ext ω; by_cases hω : ω ∈ S <;> simp [hω]]
        exact (hφ_int n).indicator hS
      have h2 := condExp_indicator_act_mul M t a (hφ_m n).stronglyMeasurable hprod_int
      rw [h1, ← integral_condExp (M.mHist_le t), integral_congr_ae h2]
      refine integral_mono_ae (integrable_condExp.congr h2) integrable_condExp.abs ?_
      filter_upwards [M.armCondExp_mul_propensity_ae_eq hZ t a] with ω hω
      have hp := M.propensity_obsHist_nonneg t ω a
      calc M.propensity t (M.obsHist t ω) a * φ n ω
          ≤ M.propensity t (M.obsHist t ω) a * |hArm a ω| :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) hp
        _ = |M.P[W | M.mHist t] ω| := by rw [← hω, abs_mul, abs_of_nonneg hp, mul_comm]
    have hfin : ∫⁻ ω, ‖S.indicator (hArm a) ω‖ₑ ∂M.P < ⊤ := by
      have hsup : (fun ω ↦ ‖S.indicator (hArm a) ω‖ₑ) =
          fun ω ↦ ⨆ n : ℕ, ENNReal.ofReal (S.indicator (φ n) ω) := by
        ext ω; by_cases hω : ω ∈ S
        · simp only [Set.indicator_of_mem hω, Real.eNorm_eq_ofReal_abs, φ]
          refine le_antisymm ?_ (iSup_le fun n ↦ ENNReal.ofReal_le_ofReal (min_le_left _ _))
          obtain ⟨n, hn⟩ := exists_nat_ge |hArm a ω|
          exact le_iSup_of_le n (ENNReal.ofReal_le_ofReal (le_min le_rfl hn))
        · simp [Set.indicator_of_notMem hω]
      have hmono : Monotone (fun n ω ↦ ENNReal.ofReal (S.indicator (φ n) ω)) := fun m n hmn ω ↦ by
        by_cases hω : ω ∈ S
        · simpa [hω, φ] using ENNReal.ofReal_le_ofReal
            (le_min (min_le_left _ _) (le_trans (min_le_right _ _) (Nat.cast_le.mpr hmn)))
        · simp [hω]
      rw [hsup, lintegral_iSup
        (fun n ↦ (((hφ_m n).mono (M.mHist_le t) le_rfl).indicator hS).ennreal_ofReal) hmono]
      refine lt_of_le_of_lt (iSup_le fun n ↦ ?_)
        (ENNReal.ofReal_lt_top (r := ∫ ω, |M.P[W | M.mHist t] ω| ∂M.P))
      rw [← ofReal_integral_eq_lintegral_ofReal ((hφ_int n).indicator hS)
        (ae_of_all _ fun ω ↦ by
          by_cases hω : ω ∈ S <;>
            simp [hω, φ, le_min (abs_nonneg (hArm a ω)) (Nat.cast_nonneg n)]),
        integral_indicator hS]
      exact ENNReal.ofReal_le_ofReal (hbound n)
    exact ⟨((hhArm_m a).mono (M.mHist_le t) le_rfl).aestronglyMeasurable.indicator hS,
      (hasFiniteIntegral_def _ _).mpr hfin⟩
  have hg_int : Integrable g M.P := by
    rw [hg_eq]; exact integrable_finsetSum' _ fun a _ ↦ harm_int a
  refine ae_eq_condExp_of_forall_setIntegral_eq (M.mHistAct_le t) hZ
    (fun _ _ _ ↦ hg_int.integrableOn) (fun S hS _ ↦ ?_) hg_m.stronglyMeasurable.aestronglyMeasurable
  choose B hB hEq using mHistAct_inter_act M t hS
  have hS_eq : S = ⋃ a ∈ (Finset.univ : Finset (Act t)), S ∩ M.obsAct t ⁻¹' {a} := by ext ω; simp
  have hdisj : ((Finset.univ : Finset (Act t)) : Set (Act t)).PairwiseDisjoint
      (fun a ↦ S ∩ M.obsAct t ⁻¹' {a}) := fun _ _ _ _ hne ↦ Set.disjoint_iff.mpr
    fun ω ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ ↦ hne ((Set.mem_singleton_iff.mp h1).symm.trans
      (Set.mem_singleton_iff.mp h2))
  have hm : ∀ a ∈ (Finset.univ : Finset (Act t)), MeasurableSet (S ∩ M.obsAct t ⁻¹' {a}) :=
    fun a _ ↦ (M.mHistAct_le t _ hS).inter (M.measurable_obsAct t (measurableSet_singleton a))
  rw [hS_eq, integral_biUnion_finset Finset.univ hm hdisj (fun _ _ ↦ hg_int.integrableOn),
    integral_biUnion_finset Finset.univ hm hdisj (fun _ _ ↦ hZ.integrableOn)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [hEq a]
  let S_a : Set Ω := M.obsAct t ⁻¹' {a}
  have hSa : MeasurableSet S_a := M.measurable_obsAct t (measurableSet_singleton a)
  have hBa : MeasurableSet (B a) := M.mHist_le t _ (hB a)
  let f_a : Ω → ℝ := (B a).indicator (hArm a)
  have hfa_int : Integrable ((S_a.indicator fun _ ↦ (1 : ℝ)) * f_a) M.P := by
    rw [show (S_a.indicator fun _ ↦ (1 : ℝ)) * f_a = (B a).indicator (S_a.indicator (hArm a)) from
      by ext ω; by_cases hb : ω ∈ B a <;> by_cases ha : ω ∈ S_a <;> simp [f_a, hb, ha]]
    exact (harm_int a).indicator hBa
  have hpull := condExp_indicator_act_mul M t a ((hhArm_m a).indicator (hB a)).stronglyMeasurable
    hfa_int
  let W : Ω → ℝ := fun ω ↦ if M.obsAct t ω = a then Z ω else 0
  calc ∫ ω in B a ∩ S_a, g ω ∂M.P
      = ∫ ω in B a ∩ S_a, hArm a ω ∂M.P := setIntegral_congr_fun (hBa.inter hSa) fun ω ⟨_, hωa⟩ ↦
          by simp [g, hArm, Set.mem_singleton_iff.mp (Set.mem_preimage.mp hωa)]
    _ = ∫ ω, ((S_a.indicator fun _ ↦ (1 : ℝ)) * f_a) ω ∂M.P := by
        rw [← integral_indicator (hBa.inter hSa)]
        congr 1; ext ω; by_cases hb : ω ∈ B a <;> by_cases ha : ω ∈ S_a <;> simp [f_a, hb, ha]
    _ = ∫ ω, M.P[(S_a.indicator fun _ ↦ (1 : ℝ)) * f_a | M.mHist t] ω ∂M.P :=
        (integral_condExp (M.mHist_le t)).symm
    _ = ∫ ω, M.propensity t (M.obsHist t ω) a * f_a ω ∂M.P := integral_congr_ae hpull
    _ = ∫ ω in B a, hArm a ω * M.propensity t (M.obsHist t ω) a ∂M.P := by
        rw [← integral_indicator hBa]; congr 1; ext ω; by_cases hb : ω ∈ B a <;>
          simp [f_a, hb, mul_comm]
    _ = ∫ ω in B a, M.P[W | M.mHist t] ω ∂M.P := setIntegral_congr_ae hBa <| by
        filter_upwards [M.armCondExp_mul_propensity_ae_eq hZ t a] with ω hω _; exact hω
    _ = ∫ ω in B a, W ω ∂M.P := setIntegral_condExp (M.mHist_le t)
        (integrable_ite_act M hZ t a) (hB a)
    _ = ∫ ω in B a ∩ S_a, Z ω ∂M.P := by
        rw [← integral_indicator hBa, ← integral_indicator (hBa.inter hSa)]
        congr 1; ext ω; by_cases hb : ω ∈ B a <;> by_cases ha : M.obsAct t ω = a <;>
          simp [W, S_a, hb, ha]

/-- Congruence a.e. for `DtrProcess.armCondExp`. -/
theorem armCondExp_congr_ae (M : DtrProcess Act State Ω) {Z₁ Z₂ : Ω → ℝ} (hZ : Z₁ =ᵐ[M.P] Z₂)
    (t : Fin T) (a : Act t) :
    ∀ᵐ ω ∂M.P, M.armCondExp t Z₁ (M.obsHist t ω) a =
      M.armCondExp t Z₂ (M.obsHist t ω) a := by
  have hW : (fun ω ↦ if M.obsAct t ω = a then Z₁ ω else 0) =ᵐ[M.P]
      fun ω ↦ if M.obsAct t ω = a then Z₂ ω else 0 := by
    filter_upwards [hZ] with ω hω; split_ifs <;> simp [hω]
  filter_upwards [condExp_congr_ae hW] with ω hω
  simp only [M.armCondExp_def, M.histCondExp_obsHist]; rw [hω]

/-- Monotonicity a.e. for `DtrProcess.armCondExp`. -/
theorem armCondExp_mono_ae (M : DtrProcess Act State Ω) {Z₁ Z₂ : Ω → ℝ}
    (hZ₁ : Integrable Z₁ M.P) (hZ₂ : Integrable Z₂ M.P) (h : Z₁ ≤ᵐ[M.P] Z₂)
    (t : Fin T) (a : Act t) :
    ∀ᵐ ω ∂M.P, M.armCondExp t Z₁ (M.obsHist t ω) a ≤
      M.armCondExp t Z₂ (M.obsHist t ω) a := by
  have hW : (fun ω ↦ if M.obsAct t ω = a then Z₁ ω else 0) ≤ᵐ[M.P]
      fun ω ↦ if M.obsAct t ω = a then Z₂ ω else 0 := by
    filter_upwards [h] with ω hω; split_ifs <;> simp [hω]
  filter_upwards [condExp_mono (M.integrable_ite_act hZ₁ t a) (M.integrable_ite_act hZ₂ t a) hW]
    with ω hω
  simp only [M.armCondExp_def, M.histCondExp_obsHist]
  exact div_le_div_of_nonneg_right hω (M.propensity_obsHist_nonneg t ω a)

end PropensityAndArmCondExp

end DtrProcess

end ProbabilityTheory
