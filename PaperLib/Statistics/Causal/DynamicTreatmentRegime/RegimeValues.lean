module

public import PaperLib.Statistics.Causal.DynamicTreatmentRegime.Defs

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Dynamic Treatment Regimes: Policy Values, Q-Functions, AIPW Scores, and Bounds

This module defines policy value functionals (`DtrProcess.welfare`, `DtrProcess.policyValue`,
`DtrProcess.futurePolicySum`, `DtrProcess.condPolicyValue`), backward-induction Q-functions
(`DtrProcess.qFunc`), and the recursive oracle AIPW score (`DtrProcess.oracleAIPWScore`),
together with recursion/measurability APIs, uniform outcome bounds (`IsBoundedOutcome`) and score
bounds, the inverse-propensity conditional expectation identity
(`DtrProcess.condExp_ipw_mul_ae_eq`), and the counterfactual slice decomposition
(`DtrProcess.cfOutcomeTerm`, `DtrProcess.cfOutcomeSum`).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace ProbabilityTheory

section Values

variable {T : ℕ} {Act : Fin T → Type*} {State : Fin T → Type*} {Ω : Type*}
  [∀ t, Fintype (Act t)] [∀ t, DecidableEq (Act t)] [∀ t, MeasurableSpace (Act t)]
  [∀ t, MeasurableSingletonClass (Act t)] [∀ t, MeasurableSpace (State t)]
  [mΩ : MeasurableSpace Ω]

namespace DtrProcess

/-! ### 1. Welfare, Policy Values, Q-Functions, and Oracle AIPW Score -/

/-- Total expected potential outcome (welfare) under policy sequence `π`. -/
def welfare (M : DtrProcess Act State Ω) (π : PolicySeq Act State) : ℝ :=
  ∑ t : Fin T, ∑ a : ActPrefix Act (t.1 + 1), ∫ ω, M.potOutcome t a ω *
    (∏ s : {s : Fin T // s ≤ t},
      if π s.1 (M.potHist s.1 (restrictActPrefix (Nat.le_succ_of_le s.2) a) ω) =
        a ⟨s.1, Nat.lt_succ_of_le s.2⟩ then 1 else 0) ∂M.P

/-- Definitional unfolding of `DtrProcess.welfare`. -/
theorem welfare_def (M : DtrProcess Act State Ω) (π : PolicySeq Act State) :
    M.welfare π = ∑ t : Fin T, ∑ a : ActPrefix Act (t.1 + 1), ∫ ω, M.potOutcome t a ω *
      (∏ s : {s : Fin T // s ≤ t},
        if π s.1 (M.potHist s.1 (restrictActPrefix (Nat.le_succ_of_le s.2) a) ω) =
          a ⟨s.1, Nat.lt_succ_of_le s.2⟩ then 1 else 0) ∂M.P := by rw [welfare]

private def policyTerm (M : DtrProcess Act State Ω) (π : PolicySeq Act State) (t : Fin T)
    (s : {s : Fin T // t ≤ s}) (a : ActPrefix Act (s.1.1 + 1)) (ω : Ω) : ℝ :=
  (if M.obsActPrefix t.1 ω = restrictActPrefix (Nat.le_succ_of_le s.2) a then (1 : ℝ) else 0) *
    M.potOutcome s.1 a ω * (∏ u : {u : Fin T // t ≤ u ∧ u ≤ s.1},
      if π u.1 (M.potHist u.1 (restrictActPrefix (Nat.le_succ_of_le u.2.2) a) ω) =
        a ⟨u.1, Nat.lt_succ_of_le u.2.2⟩ then 1 else 0)

/-- Expected cumulative continuation reward `V_t(π_{t:T})` from stage `t` onward. -/
def policyValue (M : DtrProcess Act State Ω) (π : PolicySeq Act State) (t : Fin T) : ℝ :=
  ∑ s : {s : Fin T // t ≤ s}, ∑ a : ActPrefix Act (s.1.1 + 1), ∫ ω, policyTerm M π t s a ω ∂M.P

/-- Definitional unfolding of `DtrProcess.policyValue`. -/
theorem policyValue_def (M : DtrProcess Act State Ω) (π : PolicySeq Act State) (t : Fin T) :
    M.policyValue π t = ∑ s : {s : Fin T // t ≤ s}, ∑ a : ActPrefix Act (s.1.1 + 1),
      ∫ ω, (if M.obsActPrefix t.1 ω = restrictActPrefix (Nat.le_succ_of_le s.2) a
            then (1 : ℝ) else 0) * M.potOutcome s.1 a ω *
        (∏ u : {u : Fin T // t ≤ u ∧ u ≤ s.1},
          if π u.1 (M.potHist u.1 (restrictActPrefix (Nat.le_succ_of_le u.2.2) a) ω) =
            a ⟨u.1, Nat.lt_succ_of_le u.2.2⟩ then 1 else 0) ∂M.P := by rw [policyValue]; rfl

/-- Stage-`0` policy value equals total welfare when `0 < T`. -/
theorem policyValue_zero_eq_welfare [NeZero T] (M : DtrProcess Act State Ω)
    (π : PolicySeq Act State) :
    M.policyValue π ⟨0, Nat.pos_of_ne_zero (NeZero.ne T)⟩ = M.welfare π := by
  change M.policyValue π 0 = M.welfare π; rw [policyValue_def, welfare_def]
  refine Fintype.sum_equiv (Equiv.subtypeUnivEquiv Fin.zero_le) _ _ fun s ↦
    Finset.sum_congr rfl fun a _ ↦ congrArg (fun f ↦ ∫ ω, f ω ∂M.P) (funext fun ω ↦ ?_)
  have h0 : M.obsActPrefix (0 : Fin T).1 ω = restrictActPrefix (Nat.le_succ_of_le s.2) a := by
    ext ⟨u, hu⟩; exact absurd hu (Nat.not_lt_zero _)
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd h0 h), one_mul]
  exact congrArg _ <| Fintype.prod_equiv
    (Equiv.subtypeEquivRight fun _ ↦ ⟨And.right, fun h ↦ ⟨Fin.zero_le _, h⟩⟩) _ _ fun _ ↦ rfl

/-- Random variable summing future potential outcomes from stage `t` onward under `π`. -/
def futurePolicySum (M : DtrProcess Act State Ω) (π : PolicySeq Act State) (t : Fin T)
    (ω : Ω) : ℝ :=
  ∑ s : {s : Fin T // t ≤ s}, ∑ a : ActPrefix Act (s.1.1 + 1), policyTerm M π t s a ω

/-- Definitional unfolding of `DtrProcess.futurePolicySum`. -/
theorem futurePolicySum_def (M : DtrProcess Act State Ω) (π : PolicySeq Act State) (t : Fin T)
    (ω : Ω) :
    M.futurePolicySum π t ω = ∑ s : {s : Fin T // t ≤ s}, ∑ a : ActPrefix Act (s.1.1 + 1),
      (if M.obsActPrefix t.1 ω = restrictActPrefix (Nat.le_succ_of_le s.2) a
        then (1 : ℝ) else 0) * M.potOutcome s.1 a ω *
      (∏ u : {u : Fin T // t ≤ u ∧ u ≤ s.1},
        if π u.1 (M.potHist u.1 (restrictActPrefix (Nat.le_succ_of_le u.2.2) a) ω) =
          a ⟨u.1, Nat.lt_succ_of_le u.2.2⟩ then 1 else 0) := by rw [futurePolicySum]; rfl

/-- Stage-`t` conditional policy value `E[futurePolicySum π t | H_t = h]`. -/
def condPolicyValue (M : DtrProcess Act State Ω) (π : PolicySeq Act State) (t : Fin T) :
    Hist Act State t → ℝ := M.histCondExp t (M.futurePolicySum π t)

/-- Definitional unfolding of `DtrProcess.condPolicyValue`. -/
theorem condPolicyValue_def (M : DtrProcess Act State Ω) (π : PolicySeq Act State) (t : Fin T) :
    M.condPolicyValue π t = M.histCondExp t (M.futurePolicySum π t) := by rw [condPolicyValue]

/-- Measurability of `DtrProcess.condPolicyValue`. -/
theorem measurable_condPolicyValue (M : DtrProcess Act State Ω) (π : PolicySeq Act State)
    (t : Fin T) : Measurable (M.condPolicyValue π t) :=
  (M.condPolicyValue_def π t).symm ▸ M.measurable_histCondExp t _

private def qFuncAux (M : DtrProcess Act State Ω) (π : PolicySeq Act State) (k : ℕ) (hk : k < T)
    (h : Hist Act State ⟨k, hk⟩) (a : Act ⟨k, hk⟩) : ℝ :=
  if hlt : k + 1 < T then M.armCondExp ⟨k, hk⟩ (fun ω ↦ M.obsOutcome ⟨k, hk⟩ ω +
      qFuncAux M π (k + 1) hlt (M.obsHist ⟨k + 1, hlt⟩ ω)
        (π ⟨k + 1, hlt⟩ (M.obsHist ⟨k + 1, hlt⟩ ω))) h a
  else M.armCondExp ⟨k, hk⟩ (M.obsOutcome ⟨k, hk⟩) h a
termination_by T - k

/-- Backward-induction Q-function `Q_t(h, a)` for policy `π`. -/
def qFunc (M : DtrProcess Act State Ω) (π : PolicySeq Act State) (t : Fin T)
    (h : Hist Act State t) (a : Act t) : ℝ := qFuncAux M π t.1 t.2 h a

/-- Recursive definitional unfolding of `DtrProcess.qFunc`. -/
theorem qFunc_def (M : DtrProcess Act State Ω) (π : PolicySeq Act State) (t : Fin T)
    (h : Hist Act State t) (a : Act t) :
    M.qFunc π t h a = if hlt : t.1 + 1 < T then M.armCondExp t (fun ω ↦ M.obsOutcome t ω +
        M.qFunc π ⟨t.1 + 1, hlt⟩ (M.obsHist ⟨t.1 + 1, hlt⟩ ω)
          (π ⟨t.1 + 1, hlt⟩ (M.obsHist ⟨t.1 + 1, hlt⟩ ω))) h a
      else M.armCondExp t (M.obsOutcome t) h a := by
  change qFuncAux M π t.1 t.2 h a = _; rw [qFuncAux]; rfl

/-- Terminal-stage formula for `DtrProcess.qFunc`. -/
theorem qFunc_last (M : DtrProcess Act State Ω) (π : PolicySeq Act State) {t : Fin T}
    (hlt : ¬ t.1 + 1 < T) (h : Hist Act State t) (a : Act t) :
    M.qFunc π t h a = M.armCondExp t (M.obsOutcome t) h a := by rw [qFunc_def, dite_eq_right hlt]

/-- Recursive step formula for `DtrProcess.qFunc`. -/
theorem qFunc_step (M : DtrProcess Act State Ω) (π : PolicySeq Act State) {t : Fin T}
    (hlt : t.1 + 1 < T) (h : Hist Act State t) (a : Act t) :
    M.qFunc π t h a = M.armCondExp t (fun ω ↦ M.obsOutcome t ω +
      M.qFunc π ⟨t.1 + 1, hlt⟩ (M.obsHist ⟨t.1 + 1, hlt⟩ ω)
        (π ⟨t.1 + 1, hlt⟩ (M.obsHist ⟨t.1 + 1, hlt⟩ ω))) h a := by rw [qFunc_def, dite_eq_left hlt]

/-- Measurability of `DtrProcess.qFunc` in history `h`. -/
theorem measurable_qFunc (M : DtrProcess Act State Ω) (π : PolicySeq Act State) (t : Fin T)
    (a : Act t) : Measurable (fun h ↦ M.qFunc π t h a) := by
  by_cases hlt : t.1 + 1 < T <;>
    [simp_rw [M.qFunc_step π hlt]; simp_rw [M.qFunc_last π hlt]] <;>
    exact M.measurable_armCondExp t _ a

private def oracleAIPWScoreAux (M : DtrProcess Act State Ω) (π : PolicySeq Act State)
    (k : ℕ) (hk : k < T) (ω : Ω) : ℝ :=
  let t : Fin T := ⟨k, hk⟩; let h := M.obsHist t ω; let a := π t h; let q := M.qFunc π t h a
  let w := (if M.obsAct t ω = a then (1 : ℝ) else 0) / M.propensity t h a
  if hlt : k + 1 < T then q + w * (M.obsOutcome t ω + oracleAIPWScoreAux M π (k + 1) hlt ω - q)
  else q + w * (M.obsOutcome t ω - q)
termination_by T - k

/-- Recursive oracle augmented inverse propensity weighted (AIPW) score from stage `t` onward. -/
def oracleAIPWScore (M : DtrProcess Act State Ω) (π : PolicySeq Act State) (t : Fin T)
    (ω : Ω) : ℝ := oracleAIPWScoreAux M π t.1 t.2 ω

/-- Recursive definitional unfolding of `DtrProcess.oracleAIPWScore`. -/
theorem oracleAIPWScore_def (M : DtrProcess Act State Ω) (π : PolicySeq Act State) (t : Fin T)
    (ω : Ω) : M.oracleAIPWScore π t ω =
      let h := M.obsHist t ω; let a := π t h; let q := M.qFunc π t h a
      let w := (if M.obsAct t ω = a then (1 : ℝ) else 0) / M.propensity t h a
      if hlt : t.1 + 1 < T then
        q + w * (M.obsOutcome t ω + M.oracleAIPWScore π ⟨t.1 + 1, hlt⟩ ω - q)
      else q + w * (M.obsOutcome t ω - q) := by
  change oracleAIPWScoreAux M π t.1 t.2 ω = _; rw [oracleAIPWScoreAux]; rfl

/-- Terminal-stage formula for `DtrProcess.oracleAIPWScore`. -/
theorem oracleAIPWScore_last (M : DtrProcess Act State Ω) (π : PolicySeq Act State) {t : Fin T}
    (hlt : ¬ t.1 + 1 < T) (ω : Ω) :
    M.oracleAIPWScore π t ω = M.qFunc π t (M.obsHist t ω) (π t (M.obsHist t ω)) +
      ((if M.obsAct t ω = π t (M.obsHist t ω) then (1 : ℝ) else 0) /
        M.propensity t (M.obsHist t ω) (π t (M.obsHist t ω))) *
      (M.obsOutcome t ω - M.qFunc π t (M.obsHist t ω) (π t (M.obsHist t ω))) := by
  rw [oracleAIPWScore_def, dite_eq_right hlt]

/-- Recursive step formula for `DtrProcess.oracleAIPWScore`. -/
theorem oracleAIPWScore_step (M : DtrProcess Act State Ω) (π : PolicySeq Act State) {t : Fin T}
    (hlt : t.1 + 1 < T) (ω : Ω) :
    M.oracleAIPWScore π t ω = M.qFunc π t (M.obsHist t ω) (π t (M.obsHist t ω)) +
      ((if M.obsAct t ω = π t (M.obsHist t ω) then (1 : ℝ) else 0) /
        M.propensity t (M.obsHist t ω) (π t (M.obsHist t ω))) *
      (M.obsOutcome t ω + M.oracleAIPWScore π ⟨t.1 + 1, hlt⟩ ω -
        M.qFunc π t (M.obsHist t ω) (π t (M.obsHist t ω))) := by
  rw [oracleAIPWScore_def, dite_eq_left hlt]

private lemma eval_hist_eq_sum (M : DtrProcess Act State Ω) (π : PolicySeq Act State)
    (t : Fin T) (f : Hist Act State t → Act t → ℝ) :
    (fun ω ↦ f (M.obsHist t ω) (π t (M.obsHist t ω))) = fun ω ↦ ∑ a : Act t,
      ((fun ω' ↦ π t (M.obsHist t ω')) ⁻¹' {a}).indicator (fun ω' ↦ f (M.obsHist t ω') a) ω := by
  ext ω; rw [Finset.sum_eq_single (π t (M.obsHist t ω))]
  · simp
  · exact fun b _ hb ↦ by simp [Set.indicator_of_notMem, Ne.symm hb]
  · exact fun hm ↦ absurd (Finset.mem_univ _) hm

/-- Ambient measurability of `ω ↦ f (M.obsHist t ω) (π t (M.obsHist t ω))`. -/
theorem measurable_eval_hist (M : DtrProcess Act State Ω) {π : PolicySeq Act State}
    (hπ : PolicyMeasurable π) (t : Fin T) {f : Hist Act State t → Act t → ℝ}
    (hf : ∀ a, Measurable (fun h ↦ f h a)) :
    Measurable (fun ω ↦ f (M.obsHist t ω) (π t (M.obsHist t ω))) := by
  rw [eval_hist_eq_sum]
  exact Finset.measurable_sum Finset.univ fun a _ ↦ ((hf a).comp (M.measurable_obsHist t)).indicator
    (((policyMeasurable_iff.mp hπ t).comp (M.measurable_obsHist t)) (measurableSet_singleton a))

/-- `M.mHist t`-measurability of `ω ↦ f (M.obsHist t ω) (π t (M.obsHist t ω))`. -/
theorem measurable_eval_mHist (M : DtrProcess Act State Ω) {π : PolicySeq Act State}
    (hπ : PolicyMeasurable π) (t : Fin T) {f : Hist Act State t → Act t → ℝ}
    (hf : ∀ a, Measurable (fun h ↦ f h a)) :
    Measurable[M.mHist t] (fun ω ↦ f (M.obsHist t ω) (π t (M.obsHist t ω))) := by
  rw [eval_hist_eq_sum]
  exact Finset.measurable_sum (M := ℝ) (m := M.mHist t) Finset.univ fun a _ ↦
    ((hf a).comp (M.mHist_obsHist_measurable t)).indicator
      (((policyMeasurable_iff.mp hπ t).comp (M.mHist_obsHist_measurable t))
        (measurableSet_singleton a))

/-- Measurability of `DtrProcess.oracleAIPWScore` under `PolicyMeasurable π`. -/
theorem measurable_oracleAIPWScore (M : DtrProcess Act State Ω) {π : PolicySeq Act State}
    (hπ : PolicyMeasurable π) : ∀ t : Fin T, Measurable (M.oracleAIPWScore π t) := by
  have hmain : ∀ d : ℕ, ∀ t : Fin T, T - t.1 = d → Measurable (M.oracleAIPWScore π t) := by
    intro d; induction d with
    | zero => intro t ht; exact absurd t.2 (by omega)
    | succ d ih =>
      intro t ht; have hq := M.measurable_eval_hist hπ t (M.measurable_qFunc π t)
      have hp := M.measurable_eval_hist hπ t (M.measurable_propensity t)
      have hind : Measurable (fun ω ↦ if M.obsAct t ω = π t (M.obsHist t ω) then (1 : ℝ) else 0) :=
        Measurable.ite (measurableSet_eq_fun (M.measurable_obsAct t)
          ((policyMeasurable_iff.mp hπ t).comp (M.measurable_obsHist t)))
          measurable_const measurable_const
      by_cases hlt : t.1 + 1 < T
      · rw [show M.oracleAIPWScore π t = fun ω ↦ _ from funext (M.oracleAIPWScore_step π hlt)]
        exact hq.add ((hind.div hp).mul (((M.measurable_obsOutcome t).add
          (ih ⟨t.1 + 1, hlt⟩ (by dsimp only; omega))).sub hq))
      · rw [show M.oracleAIPWScore π t = fun ω ↦ _ from funext (M.oracleAIPWScore_last π hlt)]
        exact hq.add ((hind.div hp).mul ((M.measurable_obsOutcome t).sub hq))
  exact fun t ↦ hmain (T - t.1) t rfl

end DtrProcess

/-! ### 2. Bounded Outcomes, Integrability, and Bounds -/

/-- Uniform a.e. bound `B ≥ 0` on potential stage outcomes. -/
def IsBoundedOutcome (M : DtrProcess Act State Ω) (B : ℝ) : Prop :=
  0 ≤ B ∧ ∀ t a, ∀ᵐ ω ∂M.P, |M.potOutcome t a ω| ≤ B

/-- Definitional unfolding of `ProbabilityTheory.IsBoundedOutcome`. -/
theorem isBoundedOutcome_def (M : DtrProcess Act State Ω) (B : ℝ) : IsBoundedOutcome M B =
    (0 ≤ B ∧ ∀ t a, ∀ᵐ ω ∂M.P, |M.potOutcome t a ω| ≤ B) := by rw [IsBoundedOutcome]

/-- Characterization of `ProbabilityTheory.IsBoundedOutcome`. -/
@[simp] theorem isBoundedOutcome_iff {M : DtrProcess Act State Ω} {B : ℝ} :
    IsBoundedOutcome M B ↔ 0 ≤ B ∧ ∀ t a, ∀ᵐ ω ∂M.P, |M.potOutcome t a ω| ≤ B := by
  rw [isBoundedOutcome_def]

namespace DtrProcess

private lemma abs_ite_mul_prod_ite_le {ι : Type*} [Fintype ι] (c : Prop) [Decidable c]
    (y : ℝ) (p : ι → Prop) [DecidablePred p] :
    |(if c then (1 : ℝ) else 0) * y * ∏ i : ι, (if p i then (1 : ℝ) else 0)| ≤ |y| := by
  have h1 : |if c then (1 : ℝ) else 0| ≤ 1 := by split_ifs <;> norm_num
  have h2 : |∏ i : ι, if p i then (1 : ℝ) else 0| ≤ 1 := (Finset.abs_prod _ _).le.trans <|
    Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun _ _ ↦ by split_ifs <;> norm_num
  rw [abs_mul, abs_mul]; exact (by gcongr : _ ≤ 1 * |y| * 1).trans_eq (by ring)

/-- Under `IsBoundedOutcome M B`, observed stage outcomes are bounded a.e. by `B`. -/
theorem obsOutcome_ae_bounded (M : DtrProcess Act State Ω) {B : ℝ}
    (hB : IsBoundedOutcome M B) (t : Fin T) : ∀ᵐ ω ∂M.P, |M.obsOutcome t ω| ≤ B := by
  filter_upwards [ae_all_iff.mpr fun a ↦ (isBoundedOutcome_iff.mp hB).2 t a] with ω hω
  rw [M.consistency_outcome t ω]; exact hω _

/-- Under `IsBoundedOutcome M B`, observed stage outcomes are integrable. -/
theorem integrable_obsOutcome (M : DtrProcess Act State Ω) {B : ℝ}
    (hB : IsBoundedOutcome M B) (t : Fin T) : Integrable (M.obsOutcome t) M.P :=
  (integrable_const B).mono' (M.measurable_obsOutcome t).aestronglyMeasurable
    ((M.obsOutcome_ae_bounded hB t).mono fun ω hω ↦ by simpa using hω)

private lemma policyTerm_integrable (M : DtrProcess Act State Ω) {π : PolicySeq Act State}
    {B : ℝ} (hB : IsBoundedOutcome M B) (hπ : PolicyMeasurable π) (t : Fin T)
    (s : {s : Fin T // t ≤ s}) (a : ActPrefix Act (s.1.1 + 1)) :
    Integrable (policyTerm M π t s a) M.P := by
  refine (integrable_const B).mono' (((Measurable.ite ((M.measurable_obsActPrefix t.1)
      (measurableSet_singleton _)) measurable_const measurable_const).mul
      (M.measurable_potOutcome s.1 a)).mul (Finset.measurable_prod Finset.univ fun u _ ↦
        Measurable.ite (((policyMeasurable_iff.mp hπ u.1).comp (M.measurable_potHist u.1 _))
          (measurableSet_singleton _)) measurable_const measurable_const)).aestronglyMeasurable ?_
  filter_upwards [(isBoundedOutcome_iff.mp hB).2 s.1 a] with ω hω
  exact (abs_ite_mul_prod_ite_le _ _ _).trans hω

/-- Under `IsBoundedOutcome M B` and `hπ`, `M.futurePolicySum π t` is integrable. -/
theorem integrable_futurePolicySum (M : DtrProcess Act State Ω) {π : PolicySeq Act State}
    {B : ℝ} (hB : IsBoundedOutcome M B) (hπ : PolicyMeasurable π) (t : Fin T) :
    Integrable (M.futurePolicySum π t) M.P := by
  rw [show M.futurePolicySum π t = ∑ s : {s : Fin T // t ≤ s},
      ∑ a : ActPrefix Act (s.1.1 + 1), policyTerm M π t s a from by ext ω; simp [futurePolicySum]]
  exact integrable_finsetSum' Finset.univ fun s _ ↦
    integrable_finsetSum' Finset.univ fun a _ ↦ policyTerm_integrable M hB hπ t s a

/-- Expected conditional policy value equals `DtrProcess.policyValue`. -/
theorem integral_condPolicyValue (M : DtrProcess Act State Ω) {π : PolicySeq Act State}
    {B : ℝ} (hB : IsBoundedOutcome M B) (hπ : PolicyMeasurable π) (t : Fin T) :
    ∫ ω, M.condPolicyValue π t (M.obsHist t ω) ∂M.P = M.policyValue π t := by
  rw [show (fun ω ↦ M.condPolicyValue π t (M.obsHist t ω)) =
      M.P[M.futurePolicySum π t | M.mHist t] from by
    ext ω; rw [M.condPolicyValue_def, M.histCondExp_obsHist], integral_condExp (M.mHist_le t),
    policyValue]; simp_rw [futurePolicySum]
  rw [integral_finsetSum Finset.univ fun s _ ↦ (integrable_finsetSum' Finset.univ fun a _ ↦
    policyTerm_integrable M hB hπ t s a).congr (ae_of_all _ fun ω ↦ by simp)]
  exact Finset.sum_congr rfl fun s _ ↦
    integral_finsetSum Finset.univ fun a _ ↦ policyTerm_integrable M hB hπ t s a

/-- Almost-sure bound `|Q_t(H_t, a)| ≤ (T - t) * B`. -/
theorem qFunc_ae_bounded (M : DtrProcess Act State Ω) {π : PolicySeq Act State} {B : ℝ}
    (hB : IsBoundedOutcome M B) : ∀ (t : Fin T) (a : Act t),
    ∀ᵐ ω ∂M.P, |M.qFunc π t (M.obsHist t ω) a| ≤ ((T - t.1 : ℕ) : ℝ) * B := by
  have hmain : ∀ d : ℕ, ∀ (t : Fin T), T - t.1 = d → ∀ a : Act t,
      ∀ᵐ ω ∂M.P, |M.qFunc π t (M.obsHist t ω) a| ≤ (d : ℝ) * B := by
    intro d; induction d with
    | zero => intro t ht; exact absurd t.2 (by omega)
    | succ d ih =>
      intro t ht a; by_cases hlt : t.1 + 1 < T
      · let t' : Fin T := ⟨t.1 + 1, hlt⟩
        have hsum : ∀ᵐ ω ∂M.P, |M.obsOutcome t ω +
            M.qFunc π t' (M.obsHist t' ω) (π t' (M.obsHist t' ω))| ≤ ((d + 1 : ℕ) : ℝ) * B := by
          filter_upwards [M.obsOutcome_ae_bounded hB t,
            ae_all_iff.mpr fun b ↦ ih t' (by dsimp only [t']; omega) b] with ω h1 h2
          exact (abs_add_le _ _).trans (by linarith [h2 (π t' (M.obsHist t' ω)),
            show ((d + 1 : ℕ) : ℝ) * B = B + (d : ℝ) * B by push_cast; ring])
        exact (M.armCondExp_ae_bounded hsum (mul_nonneg (Nat.cast_nonneg _)
          (isBoundedOutcome_iff.mp hB).1) t a).mono fun ω hω ↦ by
          simpa [M.qFunc_step π hlt] using hω
      · have hd0 : d = 0 := by omega
        subst hd0; exact (M.armCondExp_ae_bounded (M.obsOutcome_ae_bounded hB t)
          (isBoundedOutcome_iff.mp hB).1 t a).mono fun ω hω ↦ by
          simpa [M.qFunc_last π hlt] using hω
  exact fun t a ↦ hmain (T - t.1) t rfl a

/-- Integrability of `ω ↦ M.qFunc π₁ t (M.obsHist t ω) (π₂ t (M.obsHist t ω))`. -/
theorem integrable_qFunc_eval (M : DtrProcess Act State Ω) {π₁ π₂ : PolicySeq Act State}
    {B : ℝ} (hB : IsBoundedOutcome M B) (hπ₂ : PolicyMeasurable π₂) (t : Fin T) :
    Integrable (fun ω ↦ M.qFunc π₁ t (M.obsHist t ω) (π₂ t (M.obsHist t ω))) M.P := by
  refine (integrable_const (((T - t.1 : ℕ) : ℝ) * B)).mono'
    (M.measurable_eval_hist hπ₂ t (M.measurable_qFunc π₁ t)).aestronglyMeasurable ?_
  filter_upwards [ae_all_iff.mpr (M.qFunc_ae_bounded (π := π₁) hB t)] with ω hω
  simpa using hω (π₂ t (M.obsHist t ω))

/-- Almost-sure bound on `oracleAIPWScore` under overlap `η > 0`. -/
theorem oracleAIPWScore_ae_bounded (M : DtrProcess Act State Ω) {π : PolicySeq Act State}
    {B η : ℝ} (hB : IsBoundedOutcome M B) (hη : 0 < η)
    (hOv : ∀ s, ∀ᵐ ω ∂M.P, η ≤ M.propensity s (M.obsHist s ω) (π s (M.obsHist s ω)))
    (t : Fin T) :
    ∀ᵐ ω ∂M.P, |M.oracleAIPWScore π t ω| ≤ (3 / η) ^ (T - t.1) * ((T : ℝ) * B) := by
  have hη1 : η ≤ 1 := by
    obtain ⟨ω, hω⟩ := (hOv t).exists; exact hω.trans (M.propensity_obsHist_le_one t ω _)
  have hB0 : 0 ≤ B := (isBoundedOutcome_iff.mp hB).1
  have hu : 1 ≤ 1 / η := one_le_one_div hη hη1
  have h3u : 3 ≤ 3 / η := by linarith [show 3 / η = 3 * (1 / η) from by ring]
  have hmain : ∀ d : ℕ, ∀ t : Fin T, T - t.1 = d →
      ∀ᵐ ω ∂M.P, |M.oracleAIPWScore π t ω| ≤ (3 / η) ^ d * ((T : ℝ) * B) := by
    intro d; induction d with
    | zero => intro t ht; exact absurd t.2 (by omega)
    | succ d ih =>
      intro t ht; let K : ℝ := (T : ℝ) * B; have hK : 0 ≤ K := mul_nonneg (Nat.cast_nonneg T) hB0
      have hq_bd : ∀ᵐ ω ∂M.P, |M.qFunc π t (M.obsHist t ω) (π t (M.obsHist t ω))| ≤ K :=
        (ae_all_iff.mpr (M.qFunc_ae_bounded (π := π) hB t)).mono fun ω hω ↦
          (hω _).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le T t.1)) hB0)
      have hY_bd : ∀ᵐ ω ∂M.P, |M.obsOutcome t ω| ≤ K := (M.obsOutcome_ae_bounded hB t).mono
        fun ω hω ↦ hω.trans (le_mul_of_one_le_left hB0 (by exact_mod_cast (Nat.one_le_of_lt t.2)))
      have hw_bd : ∀ᵐ ω ∂M.P, |(if M.obsAct t ω = π t (M.obsHist t ω) then (1 : ℝ) else 0) /
          M.propensity t (M.obsHist t ω) (π t (M.obsHist t ω))| ≤ 1 / η := (hOv t).mono fun ω hω ↦
        (abs_div _ _).trans_le <| by
          rw [abs_of_pos (lt_of_lt_of_le hη hω)]
          exact div_le_div₀ zero_le_one (by split_ifs <;> norm_num) hη hω
      by_cases hlt : t.1 + 1 < T
      · have h3d : 3 ≤ (3 / η) ^ d :=
          h3u.trans <| (pow_one _).symm.trans_le (pow_le_pow_right₀ (by linarith) (by omega))
        have hcoef : 1 + (1 / η) * (2 + (3 / η) ^ d) ≤ (3 / η) ^ (d + 1) := by
          rw [pow_succ']; nlinarith [show 3 / η = 3 * (1 / η) from by ring]
        filter_upwards [hq_bd, hY_bd, hw_bd, ih ⟨t.1 + 1, hlt⟩ (by dsimp only; omega)]
          with ω hq hY hw hnext
        rw [M.oracleAIPWScore_step π hlt ω]
        have hdiff : |M.obsOutcome t ω + M.oracleAIPWScore π ⟨t.1 + 1, hlt⟩ ω -
            M.qFunc π t (M.obsHist t ω) (π t (M.obsHist t ω))| ≤ (2 + (3 / η) ^ d) * K :=
          ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans (by linarith)
        have hmul := mul_le_mul hw hdiff (abs_nonneg _) (by positivity)
        exact ((abs_add_le _ _).trans_eq (by rw [abs_mul])).trans <|
          (by nlinarith : _ ≤ (1 + (1 / η) * (2 + (3 / η) ^ d)) * K).trans
            (mul_le_mul_of_nonneg_right hcoef hK)
      · have hd0 : d = 0 := by omega
        subst hd0; filter_upwards [hq_bd, hY_bd, hw_bd] with ω hq hY hw
        rw [M.oracleAIPWScore_last π hlt ω]
        have hdiff : |M.obsOutcome t ω - M.qFunc π t (M.obsHist t ω) (π t (M.obsHist t ω))| ≤
            2 * K := (abs_sub _ _).trans (by linarith)
        have hmul := mul_le_mul hw hdiff (abs_nonneg _) (by positivity)
        have h31 : 1 + 2 * (1 / η) ≤ (3 / η) ^ (0 + 1) := by
          rw [pow_one, show 3 / η = 3 * (1 / η) from by ring]; linarith
        exact ((abs_add_le _ _).trans_eq (by rw [abs_mul])).trans <|
          (by nlinarith : _ ≤ (1 + 2 * (1 / η)) * K).trans (mul_le_mul_of_nonneg_right h31 hK)
  exact hmain (T - t.1) t rfl

/-! ### 3. IPW Conditional Expectation and Counterfactual Decomposition -/

/-- Inverse-propensity-weighted conditional expectation equals the arm conditional expectation. -/
theorem condExp_ipw_mul_ae_eq (M : DtrProcess Act State Ω) {π : PolicySeq Act State}
    (hπ : PolicyMeasurable π) {t : Fin T} {η : ℝ} (hη : 0 < η)
    (hOv : ∀ᵐ ω ∂M.P, η ≤ M.propensity t (M.obsHist t ω) (π t (M.obsHist t ω)))
    {f : Ω → ℝ} (hf : Integrable f M.P) :
    M.P[(fun ω ↦ ((if M.obsAct t ω = π t (M.obsHist t ω) then (1 : ℝ) else 0) /
        M.propensity t (M.obsHist t ω) (π t (M.obsHist t ω))) * f ω) | M.mHist t] =ᵐ[M.P]
      fun ω ↦ M.armCondExp t f (M.obsHist t ω) (π t (M.obsHist t ω)) := by
  let pₜ : Ω → ℝ := fun ω ↦ M.propensity t (M.obsHist t ω) (π t (M.obsHist t ω))
  let invp : Ω → ℝ := fun ω ↦ if η ≤ pₜ ω then (pₜ ω)⁻¹ else 0
  let ind : Ω → ℝ := fun ω ↦ if M.obsAct t ω = π t (M.obsHist t ω) then (1 : ℝ) else 0
  have hp_m : Measurable[M.mHist t] pₜ := M.measurable_eval_mHist hπ t (M.measurable_propensity t)
  have hinvp_m : StronglyMeasurable[M.mHist t] invp := (Measurable.ite (m := M.mHist t)
    (hp_m measurableSet_Ici) hp_m.inv measurable_const).stronglyMeasurable
  have hind_m : Measurable ind := Measurable.ite (measurableSet_eq_fun (M.measurable_obsAct t)
    ((policyMeasurable_iff.mp hπ t).comp (M.measurable_obsHist t)))
    measurable_const measurable_const
  have h1 : ∀ ω, |ind ω| ≤ 1 := fun ω ↦ by dsimp [ind]; split_ifs <;> norm_num
  have hind_f_int : Integrable (ind * f) M.P := hf.abs.mono'
    (hind_m.aestronglyMeasurable.mul hf.aestronglyMeasurable) (ae_of_all _ fun ω ↦ by
      simpa [Real.norm_eq_abs, abs_mul] using mul_le_mul_of_nonneg_right (h1 ω) (abs_nonneg _))
  have hprod_int : Integrable (invp * (ind * f)) M.P := (hf.abs.const_mul η⁻¹).mono'
    ((hinvp_m.measurable.mono (M.mHist_le t) le_rfl).aestronglyMeasurable.mul
      hind_f_int.aestronglyMeasurable) (ae_of_all _ fun ω ↦ by
      have hinvp_bd : |invp ω| ≤ η⁻¹ := by
        dsimp [invp]; split_ifs with h <;> [exact ((abs_inv _).trans (congrArg Inv.inv
          (abs_of_pos (lt_of_lt_of_le hη h)))).le.trans (inv_anti₀ hη h); simp [hη.le]]
      simpa [Real.norm_eq_abs, abs_mul, mul_assoc] using mul_le_mul hinvp_bd
        (mul_le_mul_of_nonneg_right (h1 ω) (abs_nonneg (f ω))) (by positivity) (by positivity))
  have heq_in : (fun ω ↦ (ind ω / pₜ ω) * f ω) =ᵐ[M.P] invp * (ind * f) := hOv.mono fun ω hω ↦ by
    simp only [invp, pₜ, ite_eq_left_iff.mpr (fun hc ↦ absurd hω hc), Pi.mul_apply, div_eq_mul_inv]
    ring
  have hdecomp : ind * f = ∑ a : Act t, ((fun ω ↦ if π t (M.obsHist t ω) = a then (1 : ℝ) else 0) *
      fun ω ↦ if M.obsAct t ω = a then f ω else 0) := by
    ext ω; rw [Finset.sum_apply, Finset.sum_eq_single (π t (M.obsHist t ω))]
    · simp only [Pi.mul_apply, ind]; split_ifs <;> simp
    exacts [fun b _ hb ↦ by simp [Ne.symm hb], fun hm ↦ absurd (Finset.mem_univ _) hm]
  have hterm_int (a : Act t) : Integrable ((fun ω ↦ if π t (M.obsHist t ω) = a then 1 else 0) *
      fun ω ↦ if M.obsAct t ω = a then f ω else 0) M.P :=
    ((M.integrable_ite_act hf t a).indicator (((policyMeasurable_iff.mp hπ t).comp
      (M.measurable_obsHist t)) (measurableSet_singleton a))).congr
      (ae_of_all _ fun ω ↦ by by_cases h : π t (M.obsHist t ω) = a <;> simp [h])
  have hterm_pull (a : Act t) : M.P[(fun ω ↦ if π t (M.obsHist t ω) = a then (1 : ℝ) else 0) *
      fun ω ↦ if M.obsAct t ω = a then f ω else 0 | M.mHist t] =ᵐ[M.P] fun ω ↦
      (if π t (M.obsHist t ω) = a then (1 : ℝ) else 0) *
        M.P[fun ω' ↦ if M.obsAct t ω' = a then f ω' else 0 | M.mHist t] ω :=
    condExp_mul_of_stronglyMeasurable_left ((Measurable.ite (m := M.mHist t)
      (((policyMeasurable_iff.mp hπ t).comp (M.mHist_obsHist_measurable t))
        (measurableSet_singleton a)) measurable_const measurable_const).stronglyMeasurable)
      (hterm_int a) (M.integrable_ite_act hf t a)
  filter_upwards [condExp_congr_ae heq_in, condExp_mul_of_stronglyMeasurable_left hinvp_m
    hprod_int hind_f_int, condExp_finsetSum (μ := M.P) (fun a _ ↦ hterm_int a) (M.mHist t),
    ae_all_iff.mpr hterm_pull, hOv] with ω h1 h2 h3 h4 hω
  rw [h1, h2]; simp only [Pi.mul_apply]; rw [hdecomp, h3, Finset.sum_apply,
    Finset.sum_congr rfl (fun a _ ↦ h4 a), Finset.sum_eq_single (π t (M.obsHist t ω))]
  · simp only [invp, pₜ, ite_eq_left_iff.mpr (fun hc ↦ absurd hω hc), ite_true, one_mul,
      M.armCondExp_def, M.histCondExp_obsHist, div_eq_mul_inv, mul_comm]
  exacts [fun b _ hb ↦ by simp [Ne.symm hb], fun hm ↦ absurd (Finset.mem_univ _) hm]

/-- Extend a length-`k` action prefix to full horizon `T` using a default observed trajectory. -/
def extendToHorizon (M : DtrProcess Act State Ω) {k : ℕ} (a : ActPrefix Act k) :
    ActPrefix Act T :=
  let ω₀ := (MeasureTheory.nonempty_of_isProbabilityMeasure M.P).some
  fun u ↦ if hu : (u.1 : ℕ) < k then a ⟨u.1, hu⟩ else M.obsAct u.1 ω₀

/-- Definitional unfolding of `DtrProcess.extendToHorizon`. -/
theorem extendToHorizon_def (M : DtrProcess Act State Ω) {k : ℕ} (a : ActPrefix Act k) :
    M.extendToHorizon a = fun u : {u : Fin T // (u : ℕ) < T} ↦ if hu : (u.1 : ℕ) < k then
      a ⟨u.1, hu⟩ else M.obsAct u.1 (MeasureTheory.nonempty_of_isProbabilityMeasure M.P).some := by
  rw [extendToHorizon]

/-- Restricting `M.extendToHorizon a` to `k₁ ≤ k₂` agrees with restricting `a`. -/
@[simp] theorem restrictActPrefix_extendToHorizon (M : DtrProcess Act State Ω) {k₁ k₂ : ℕ}
    (h₁ : k₁ ≤ T) (h₂ : k₁ ≤ k₂) (a : ActPrefix Act k₂) :
    restrictActPrefix h₁ (M.extendToHorizon a) = restrictActPrefix h₂ a := by
  ext s; simp [extendToHorizon_def, lt_of_lt_of_le s.2 h₂]

/-- Stage-`s` counterfactual term in the horizon sum from stage `t` onward along prefix `b`. -/
def cfOutcomeTerm (M : DtrProcess Act State Ω) (π : PolicySeq Act State) (t : Fin T)
    (s : {s : Fin T // t ≤ s}) (b : ActPrefix Act (s.1.1 + 1)) (ω : Ω) : ℝ :=
  (if M.obsActPrefix t.1 ω = restrictActPrefix (Nat.le_succ_of_le s.2) b then (1 : ℝ) else 0) *
    M.potOutcome s.1 b ω * (∏ u : {u : Fin T // t < u ∧ u ≤ s.1},
      if π u.1 (M.potHist u.1 (restrictActPrefix (Nat.le_succ_of_le u.2.2) b) ω) =
        b ⟨u.1, Nat.lt_succ_of_le u.2.2⟩ then 1 else 0)

/-- Definitional unfolding of `DtrProcess.cfOutcomeTerm`. -/
theorem cfOutcomeTerm_def (M : DtrProcess Act State Ω) (π : PolicySeq Act State) (t : Fin T)
    (s : {s : Fin T // t ≤ s}) (b : ActPrefix Act (s.1.1 + 1)) (ω : Ω) :
    M.cfOutcomeTerm π t s b ω =
      (if M.obsActPrefix t.1 ω = restrictActPrefix (Nat.le_succ_of_le s.2) b
        then (1 : ℝ) else 0) * M.potOutcome s.1 b ω * (∏ u : {u : Fin T // t < u ∧ u ≤ s.1},
          if π u.1 (M.potHist u.1 (restrictActPrefix (Nat.le_succ_of_le u.2.2) b) ω) =
            b ⟨u.1, Nat.lt_succ_of_le u.2.2⟩ then 1 else 0) := by rw [cfOutcomeTerm]

/-- Counterfactual continuation sum from stage `t` onward with stage-`t` action fixed to `a`. -/
def cfOutcomeSum (M : DtrProcess Act State Ω) (π : PolicySeq Act State) (t : Fin T)
    (a : Act t) (ω : Ω) : ℝ :=
  ∑ s : {s : Fin T // t ≤ s}, ∑ b : ActPrefix Act (s.1.1 + 1),
    if b ⟨t, Nat.lt_succ_of_le s.2⟩ = a then M.cfOutcomeTerm π t s b ω else 0

/-- Definitional unfolding of `DtrProcess.cfOutcomeSum`. -/
theorem cfOutcomeSum_def (M : DtrProcess Act State Ω) (π : PolicySeq Act State) (t : Fin T)
    (a : Act t) (ω : Ω) : M.cfOutcomeSum π t a ω = ∑ s : {s : Fin T // t ≤ s},
      ∑ b : ActPrefix Act (s.1.1 + 1), if b ⟨t, Nat.lt_succ_of_le s.2⟩ = a
        then M.cfOutcomeTerm π t s b ω else 0 := by rw [cfOutcomeSum]

/-- Almost-sure bound `|M.cfOutcomeTerm π t s b ω| ≤ B` under `IsBoundedOutcome M B`. -/
theorem cfOutcomeTerm_ae_bounded (M : DtrProcess Act State Ω) (π : PolicySeq Act State)
    (t : Fin T) (s : {s : Fin T // t ≤ s}) (b : ActPrefix Act (s.1.1 + 1)) {B : ℝ}
    (hB : IsBoundedOutcome M B) : ∀ᵐ ω ∂M.P, |M.cfOutcomeTerm π t s b ω| ≤ B := by
  filter_upwards [(isBoundedOutcome_iff.mp hB).2 s.1 b] with ω hω
  rw [M.cfOutcomeTerm_def]; exact (abs_ite_mul_prod_ite_le _ _ _).trans hω

private lemma measurable_prodMk_pi {α β : Type*} {m₀ : MeasurableSpace α} [MeasurableSpace β]
    {δ : Type*} {X : δ → Type*} [∀ d, MeasurableSpace (X d)] (a : β)
    {f : α → (d : δ) → X d} (hf : ∀ d, Measurable[m₀] fun x ↦ f x d) :
    Measurable[m₀] (fun x ↦ (a, f x)) :=
  @Measurable.prodMk α m₀ β ((d : δ) → X d) _ _ _ _ measurable_const (measurable_pi_iff.mpr hf)

/-- `M.cfOutcomeTerm π t s b` is `(M.mHist t ⊔ M.mFuturePath t b.extendToHorizon)`-measurable. -/
theorem cfOutcomeTerm_measurable (M : DtrProcess Act State Ω) {π : PolicySeq Act State}
    (hπ : PolicyMeasurable π) (t : Fin T) (s : {s : Fin T // t ≤ s})
    (b : ActPrefix Act (s.1.1 + 1)) :
    Measurable[M.mHist t ⊔ M.mFuturePath t (M.extendToHorizon b)] (M.cfOutcomeTerm π t s b) := by
  let bFull := M.extendToHorizon b
  rw [show M.cfOutcomeTerm π t s b = fun ω ↦
      (if (M.obsHist t ω).1 = restrictActPrefix (Nat.le_succ_of_le s.2) b then (1 : ℝ) else 0) *
        M.potOutcome s.1 (restrictActPrefix (Nat.succ_le_of_lt s.1.2) bFull) ω *
        (∏ u : {u : Fin T // t < u ∧ u ≤ s.1},
          if π u.1 (restrictActPrefix (Nat.le_succ_of_le u.2.2) b,
            fun v : {v : Fin T // (v : ℕ) ≤ u.1} ↦
              if hv : (v.1 : ℕ) ≤ t.1 then (M.obsHist t ω).2 ⟨v.1, hv⟩
              else M.potState v.1 (restrictActPrefix v.1.2.le bFull) ω) =
            b ⟨u.1, Nat.lt_succ_of_le u.2.2⟩ then 1 else 0) from by
    ext ω; rw [M.cfOutcomeTerm_def]
    by_cases heq_a : M.obsActPrefix t.1 ω = restrictActPrefix (Nat.le_succ_of_le s.2) b
    · have hb_eq : restrictActPrefix (Nat.succ_le_of_lt s.1.2) bFull = b := by
        rw [M.restrictActPrefix_extendToHorizon _ le_rfl, restrictActPrefix_refl]
      simp only [M.obsHist_fst, heq_a, ite_true, hb_eq]; congr 1
      refine Finset.prod_congr rfl fun u _ ↦ congrArg (fun h ↦ if π u.1 h = _ then _ else _)
        (Prod.ext (M.potHist_fst _ _ _) ?_)
      ext v; simp only [M.potHist_snd]; by_cases hv : (v.1 : ℕ) ≤ t.1
      · rw [dite_eq_left hv, M.obsHist_snd, M.obsStatePrefix_apply, M.consistency_state]
        congr 1; ext x; simpa using (congrFun heq_a ⟨x.1, lt_of_lt_of_le x.2 hv⟩).symm
      · rw [dite_eq_right hv, restrictActPrefix_trans,
          M.restrictActPrefix_extendToHorizon _ (le_trans v.2 (Nat.le_succ_of_le u.2.2))]
    · simp [heq_a]]
  have hm_hist : Measurable[M.mHist t ⊔ M.mFuturePath t bFull] (M.obsHist t) :=
    (M.mHist_obsHist_measurable t).mono le_sup_left le_rfl
  have hm_out : Measurable[M.mHist t ⊔ M.mFuturePath t bFull]
      (M.potOutcome s.1 (restrictActPrefix (Nat.succ_le_of_lt s.1.2) bFull)) :=
    (measurable_iff_comap_le.mpr (by
      rw [M.mFuturePath_def]; exact le_trans (le_iSup (fun s' : {s' : Fin T // t ≤ s'} ↦
        MeasurableSpace.comap (M.potOutcome s'.1 (restrictActPrefix
          (Nat.succ_le_of_lt s'.1.2) bFull)) inferInstance) s) le_sup_left)).mono
      le_sup_right le_rfl
  refine ((Measurable.ite ((measurable_fst.comp hm_hist) (measurableSet_singleton _))
      measurable_const measurable_const).mul hm_out).mul (Finset.measurable_prod Finset.univ
      fun u _ ↦ Measurable.ite (((policyMeasurable_iff.mp hπ u.1).comp
        (measurable_prodMk_pi (m₀ := M.mHist t ⊔ M.mFuturePath t bFull) _ fun v ↦ ?_))
        (measurableSet_singleton _)) measurable_const measurable_const)
  by_cases hv : (v.1 : ℕ) ≤ t.1
  · simp_rw [dite_eq_left hv]
    exact (measurable_pi_apply ⟨v.1, hv⟩).comp (measurable_snd.comp hm_hist)
  · simp_rw [dite_eq_right hv]
    exact (measurable_iff_comap_le.mpr (by
      rw [M.mFuturePath_def]; exact le_trans (le_iSup (fun w : {w : Fin T // t < w} ↦
        MeasurableSpace.comap (M.potState w.1 (restrictActPrefix w.1.2.le bFull)) inferInstance)
        (⟨v.1, not_le.mp hv⟩ : {w : Fin T // t < w})) le_sup_right)).mono le_sup_right le_rfl

/-- Integrability of `M.cfOutcomeTerm π t s b` under `IsBoundedOutcome M B` and `hπ`. -/
theorem cfOutcomeTerm_integrable (M : DtrProcess Act State Ω) {π : PolicySeq Act State} {B : ℝ}
    (hB : IsBoundedOutcome M B) (hπ : PolicyMeasurable π) (t : Fin T)
    (s : {s : Fin T // t ≤ s}) (b : ActPrefix Act (s.1.1 + 1)) :
    Integrable (M.cfOutcomeTerm π t s b) M.P :=
  (integrable_const B).mono' ((M.cfOutcomeTerm_measurable hπ t s b).mono
      (sup_le (M.mHist_le t) (M.mFuturePath_le t _)) le_rfl).aestronglyMeasurable
    ((M.cfOutcomeTerm_ae_bounded π t s b hB).mono fun ω hω ↦ by simpa using hω)

/-- Integrability of `M.cfOutcomeSum π t a` under `IsBoundedOutcome M B` and `hπ`. -/
theorem integrable_cfOutcomeSum (M : DtrProcess Act State Ω) {π : PolicySeq Act State} {B : ℝ}
    (hB : IsBoundedOutcome M B) (hπ : PolicyMeasurable π) (t : Fin T) (a : Act t) :
    Integrable (M.cfOutcomeSum π t a) M.P := by
  rw [show M.cfOutcomeSum π t a = ∑ s : {s : Fin T // t ≤ s}, ∑ b : ActPrefix Act (s.1.1 + 1),
      fun ω ↦ if b ⟨t, Nat.lt_succ_of_le s.2⟩ = a then M.cfOutcomeTerm π t s b ω else 0 from
    by ext ω; simp [M.cfOutcomeSum_def, Finset.sum_apply]]
  exact integrable_finsetSum' Finset.univ fun s _ ↦ integrable_finsetSum' Finset.univ fun b _ ↦
    by split_ifs <;> [exact M.cfOutcomeTerm_integrable hB hπ t s b; exact integrable_zero _ _ _]

private lemma sum_le_eq_add_sum_lt (t : Fin T) (f : {s : Fin T // t ≤ s} → ℝ) :
    ∑ s, f s = f ⟨t, le_rfl⟩ + ∑ s : {s : Fin T // t < s}, f ⟨s.1, s.2.le⟩ := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨t, le_rfl⟩ : _))]
  exact congrArg (_ + ·) (Finset.sum_bij (fun s hs ↦ (⟨s.1, lt_of_le_of_ne s.2 fun h ↦
    (Finset.mem_erase.mp hs).1 (Subtype.ext h.symm)⟩ : {s : Fin T // t < s}))
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ by simpa [Subtype.ext_iff] using h)
    (fun s _ ↦ ⟨⟨s.1, s.2.le⟩, Finset.mem_erase.mpr
      ⟨fun h ↦ absurd (Subtype.ext_iff.mp h) (ne_of_gt s.2), Finset.mem_univ _⟩, rfl⟩)
    fun _ _ ↦ rfl)

private lemma prod_le_le_eq_mul_prod_lt_le {t s : Fin T} (hts : t ≤ s)
    (f : {u : Fin T // t ≤ u ∧ u ≤ s} → ℝ) : ∏ u, f u = f ⟨t, le_rfl, hts⟩ *
      ∏ u : {u : Fin T // t < u ∧ u ≤ s}, f ⟨u.1, u.2.1.le, u.2.2⟩ := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨t, le_rfl, hts⟩ : _))]
  exact congrArg (_ * ·) (Finset.prod_bij (fun u hu ↦ (⟨u.1, lt_of_le_of_ne u.2.1 fun h ↦
    (Finset.mem_erase.mp hu).1 (Subtype.ext h.symm), u.2.2⟩ : {u : Fin T // t < u ∧ u ≤ s}))
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ by simpa [Subtype.ext_iff] using h)
    (fun u _ ↦ ⟨⟨u.1, u.2.1.le, u.2.2⟩, Finset.mem_erase.mpr
      ⟨fun h ↦ absurd (Subtype.ext_iff.mp h) (ne_of_gt u.2.1), Finset.mem_univ _⟩, rfl⟩)
    fun _ _ ↦ rfl)

/-- On `{ω | M.obsAct t ω = a}`, `M.cfOutcomeSum π t a ω` decomposes into stage-`t` outcome plus
continuation `futurePolicySum`. -/
theorem cfOutcomeSum_eq_on_obsAct (M : DtrProcess Act State Ω) (π : PolicySeq Act State)
    (t : Fin T) {a : Act t} {ω : Ω} (ha : M.obsAct t ω = a) :
    M.cfOutcomeSum π t a ω = if hlt : t.1 + 1 < T then
      M.obsOutcome t ω + M.futurePolicySum π ⟨t.1 + 1, hlt⟩ ω else M.obsOutcome t ω := by
  have hnow : (∑ b : ActPrefix Act (t.1 + 1), if b ⟨t, Nat.lt_succ_self t.1⟩ = a then
      M.cfOutcomeTerm π t ⟨t, le_rfl⟩ b ω else 0) = M.obsOutcome t ω := by
    let b₀ := extendActPrefix (M.obsActPrefix t.1 ω) a; rw [Finset.sum_eq_single b₀]
    · have hb₀_a : b₀ ⟨t, Nat.lt_succ_self t.1⟩ = a := extendActPrefix_self _ _
      have hb₀_obs : b₀ = M.obsActPrefix (t.1 + 1) ω := by
        ext ⟨s, hs⟩; by_cases hst : (s : ℕ) < t.1
        · simp [b₀, extendActPrefix_lt _ _ ⟨s, hs⟩ hst]
        · rw [show (⟨s, hs⟩ : {u : Fin T // (u : ℕ) < t.1 + 1}) = ⟨t, Nat.lt_succ_self t.1⟩ from
            Subtype.ext (Fin.ext (Nat.eq_of_lt_succ_of_not_lt hs hst)), hb₀_a,
            M.obsActPrefix_apply, ha]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hb₀_a h), M.cfOutcomeTerm_def,
        ite_eq_left_iff.mpr (fun h ↦ absurd (by ext s; simp [hb₀_obs]) h), one_mul,
        Finset.prod_eq_one (fun u _ ↦ absurd u.2.1 (not_lt_of_ge u.2.2)), mul_one,
        M.consistency_outcome t ω, show (fun s : {s : Fin T // (s : ℕ) < t.1 + 1} ↦
          M.obsAct s.1 ω) = b₀ from by ext s; rw [← M.obsActPrefix_apply (t.1 + 1), hb₀_obs]]
    · refine fun b _ hne ↦ by
        by_cases hbt : b ⟨t, Nat.lt_succ_self t.1⟩ = a
        · simp [M.cfOutcomeTerm_def, hbt, show M.obsActPrefix t.1 ω ≠
            restrictActPrefix (Nat.le_succ t.1) b from fun heq ↦
              hne <| (extendActPrefix_restrictActPrefix b).symm.trans (by rw [← heq, hbt])]
        · simp [hbt]
    · exact fun hm ↦ absurd (Finset.mem_univ _) hm
  rw [M.cfOutcomeSum_def, sum_le_eq_add_sum_lt, hnow]; by_cases hlt : t.1 + 1 < T
  · rw [dite_eq_left hlt]; congr 1
    let t' : Fin T := ⟨t.1 + 1, hlt⟩
    let eT : {s : Fin T // t < s} ≃ {s : Fin T // t' ≤ s} :=
      ⟨fun s ↦ ⟨s.1, Nat.succ_le_of_lt s.2⟩, fun s ↦ ⟨s.1, s.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [M.futurePolicySum_def]
    refine Fintype.sum_equiv eT _ _ fun s ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    let hts : t' ≤ s.1 := Nat.succ_le_of_lt s.2
    have hpref : (M.obsActPrefix t'.1 ω = restrictActPrefix (Nat.le_succ_of_le hts) b) ↔
        (b ⟨t, Nat.lt_succ_of_le s.2.le⟩ = a ∧
          M.obsActPrefix t.1 ω = restrictActPrefix (Nat.le_succ_of_le s.2.le) b) :=
      ⟨fun heq ↦ ⟨by simpa [t', ha] using (congrFun heq ⟨t, Nat.lt_succ_self t.1⟩).symm,
        by ext u; simpa [t'] using congrFun heq ⟨u.1, Nat.lt_succ_of_lt u.2⟩⟩, fun ⟨hba, heq⟩ ↦ by
        ext ⟨u, hu⟩; by_cases hut : (u : ℕ) < t.1
        · simpa [t'] using congrFun heq ⟨u, hut⟩
        · rw [show (⟨u, hu⟩ : {w : Fin T // (w : ℕ) < t'.1}) = ⟨t, Nat.lt_succ_self t.1⟩ from
            Subtype.ext (Fin.ext (Nat.eq_of_lt_succ_of_not_lt hu hut))]
          simp [ha, hba]⟩
    by_cases hmatch : M.obsActPrefix t'.1 ω = restrictActPrefix (Nat.le_succ_of_le hts) b
    · obtain ⟨hba, hpref_t⟩ := hpref.mp hmatch
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hba h), M.cfOutcomeTerm_def,
        ite_eq_left_iff.mpr (fun h ↦ absurd hpref_t h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hmatch h), one_mul, one_mul]; congr 1
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmatch)]
      by_cases hba : b ⟨t, Nat.lt_succ_of_le s.2.le⟩ = a
      · simp [hba, M.cfOutcomeTerm_def, show M.obsActPrefix t.1 ω ≠
          restrictActPrefix (Nat.le_succ_of_le s.2.le) b from fun h ↦ hmatch (hpref.mpr ⟨hba, h⟩)]
      · simp [hba]
  · rw [dite_eq_right hlt]
    have : IsEmpty {s : Fin T // t < s} := ⟨fun s ↦ hlt (by have := s.2; have := s.1.2; omega)⟩
    simp

/-- `M.futurePolicySum π t ω` equals `M.cfOutcomeSum π t (π t (M.obsHist t ω)) ω`. -/
theorem futurePolicySum_eq_cfOutcomeSum (M : DtrProcess Act State Ω) (π : PolicySeq Act State)
    (t : Fin T) (ω : Ω) :
    M.futurePolicySum π t ω = M.cfOutcomeSum π t (π t (M.obsHist t ω)) ω := by
  rw [M.futurePolicySum_def, M.cfOutcomeSum_def]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases hpref : M.obsActPrefix t.1 ω = restrictActPrefix (Nat.le_succ_of_le s.2) b
  · have hhist : M.potHist t (restrictActPrefix (Nat.le_succ_of_le s.2) b) ω = M.obsHist t ω :=
      (congrArg (fun x ↦ M.potHist t x ω) hpref.symm).trans (M.potHist_obsActPrefix t ω)
    rw [prod_le_le_eq_mul_prod_lt_le s.2]
    by_cases hpi : b ⟨t, Nat.lt_succ_of_le s.2⟩ = π t (M.obsHist t ω)
    · simp [hpi, hpref, hhist, M.cfOutcomeTerm_def]
    · simp [hpi, Ne.symm hpi, hhist]
  · simp [M.cfOutcomeTerm_def, hpref]

end DtrProcess

end Values

end ProbabilityTheory
