/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Probability.Independence.Conditional
public import PaperLib.Statistics.Causal.DynamicTreatmentRegime.RegimeValues

import TauCeti.Probability.Independence.Conditional

/-!
# Dynamic Treatment Regimes: Sequential-Ignorability Identification and AIPW Unbiasedness

This module establishes sequential-ignorability identification for finite-horizon dynamic treatment
regimes on canonical `DtrProcess` models, under standard Lean axioms.

## Main definitions

* `ProbabilityTheory.DtrProcess.IsSequentialIgnorable`: sequential exchangeability of stage-`t`
  observed actions and future potential paths given observed histories `M.mHist t`.
* `ProbabilityTheory.HasPolicyOverlap`: uniform positivity `η > 0` of the stagewise policy
  propensity along `π`.

## Main results

* `ProbabilityTheory.DtrProcess.armCondExp_eq_histCondExp_of_condIndep`,
  `ProbabilityTheory.DtrProcess.armCondExp_cfOutcomeSum_ae_eq`: conditional-independence collapse
  of arm-specific conditional expectations to history conditional expectations.
* `ProbabilityTheory.DtrProcess.qFunc_ae_eq_condPolicyValue`,
  `ProbabilityTheory.DtrProcess.qFunc_ae_eq_condPolicyValue_of_overlap`,
  `ProbabilityTheory.DtrProcess.integral_qFunc_eq_policyValue`,
  `ProbabilityTheory.DtrProcess.integral_qFunc_zero_eq_welfare`: backward-induction Q-function
  identification of conditional and unconditional policy values and welfare.
* `ProbabilityTheory.DtrProcess.condExp_oracleAIPWScore_ae_eq`,
  `ProbabilityTheory.DtrProcess.condExp_oracleAIPWScore_ae_eq_condPolicyValue`,
  `ProbabilityTheory.DtrProcess.integral_oracleAIPWScore_eq_policyValue`,
  `ProbabilityTheory.DtrProcess.integral_oracleAIPWScore_zero_eq_welfare`: conditional and
  unconditional unbiasedness of the recursive oracle AIPW score.
* `ProbabilityTheory.exists_dtrIdentification_witness`,
  `ProbabilityTheory.exists_confounded_dtr_nonidentification`: non-degenerate positive and
  confounded finite-space witnesses.

## References

* J. M. Robins, "A new approach to causal inference in mortality studies with a sustained exposure
  period—application to control of the healthy worker survivor effect", *Mathematical Modelling*,
  vol. 7, pp. 1393–1512, 1986, doi:10.1016/0270-0255(86)90088-6.
* S. A. Murphy, "Optimal dynamic treatment regimes", *J. R. Stat. Soc. Ser. B Stat. Methodol.*,
  vol. 65, no. 2, pp. 331–366, 2003, doi:10.1111/1467-9868.00389.
* B. Chakraborty and E. E. M. Moodie, *Statistical Methods for Dynamic Treatment Regimes*,
  Springer, 2013, doi:10.1007/978-1-4614-7428-9.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace ProbabilityTheory

section Assumptions

variable {T : ℕ} {Act : Fin T → Type*} {State : Fin T → Type*} {Ω : Type*}
  [∀ t, Fintype (Act t)] [∀ t, DecidableEq (Act t)] [∀ t, MeasurableSpace (Act t)]
  [∀ t, MeasurableSingletonClass (Act t)] [∀ t, MeasurableSpace (State t)]
  [mΩ : MeasurableSpace Ω]

/-! ### 1. Sequential Ignorability and Policy Overlap -/

/-- Sequential ignorability (sequential exchangeability): at every stage `t` and every full-horizon
action plan `a`, the observed stage-`t` action is conditionally independent of future potential
states and outcomes given the observed history `M.mHist t`. -/
def DtrProcess.IsSequentialIgnorable [StandardBorelSpace Ω] (M : DtrProcess Act State Ω) : Prop :=
  ∀ (t : Fin T) (a : ActPrefix Act T),
    CondIndep (M.mHist t) (MeasurableSpace.comap (M.obsAct t) inferInstance)
      (M.mFuturePath t a) (M.mHist_le t) M.P

/-- Definitional unfolding of `DtrProcess.IsSequentialIgnorable`. -/
theorem DtrProcess.isSequentialIgnorable_def [StandardBorelSpace Ω] (M : DtrProcess Act State Ω) :
    M.IsSequentialIgnorable = ∀ (t : Fin T) (a : ActPrefix Act T),
      CondIndep (M.mHist t) (MeasurableSpace.comap (M.obsAct t) inferInstance)
        (M.mFuturePath t a) (M.mHist_le t) M.P := by
  rw [DtrProcess.IsSequentialIgnorable]

/-- Characterization of `DtrProcess.IsSequentialIgnorable`. -/
@[simp] theorem DtrProcess.isSequentialIgnorable_iff [StandardBorelSpace Ω]
    {M : DtrProcess Act State Ω} :
    M.IsSequentialIgnorable ↔ ∀ (t : Fin T) (a : ActPrefix Act T),
      CondIndep (M.mHist t) (MeasurableSpace.comap (M.obsAct t) inferInstance)
        (M.mFuturePath t a) (M.mHist_le t) M.P := by
  rw [DtrProcess.isSequentialIgnorable_def]

/-- Uniform overlap (positivity) along policy `π` with lower bound `η > 0`. -/
def HasPolicyOverlap (M : DtrProcess Act State Ω) (π : PolicySeq Act State) (η : ℝ) : Prop :=
  0 < η ∧ ∀ t : Fin T, ∀ᵐ ω ∂M.P, η ≤ M.propensity t (M.obsHist t ω) (π t (M.obsHist t ω))

/-- Definitional unfolding of `HasPolicyOverlap`. -/
theorem hasPolicyOverlap_def (M : DtrProcess Act State Ω) (π : PolicySeq Act State) (η : ℝ) :
    HasPolicyOverlap M π η = (0 < η ∧ ∀ t : Fin T, ∀ᵐ ω ∂M.P,
      η ≤ M.propensity t (M.obsHist t ω) (π t (M.obsHist t ω))) := by
  rw [HasPolicyOverlap]

/-- Characterization of `HasPolicyOverlap`. -/
@[simp] theorem hasPolicyOverlap_iff {M : DtrProcess Act State Ω} {π : PolicySeq Act State}
    {η : ℝ} :
    HasPolicyOverlap M π η ↔ 0 < η ∧ ∀ t : Fin T, ∀ᵐ ω ∂M.P,
      η ≤ M.propensity t (M.obsHist t ω) (π t (M.obsHist t ω)) := by
  rw [hasPolicyOverlap_def]

/-- Policy overlap implies almost-sure strict positivity of the policy propensity at every stage. -/
theorem HasPolicyOverlap.ae_propensity_pos {M : DtrProcess Act State Ω} {π : PolicySeq Act State}
    {η : ℝ} (h : HasPolicyOverlap M π η) (t : Fin T) :
    ∀ᵐ ω ∂M.P, 0 < M.propensity t (M.obsHist t ω) (π t (M.obsHist t ω)) := by
  obtain ⟨hη, hOv⟩ := hasPolicyOverlap_iff.mp h
  exact (hOv t).mono fun ω hω ↦ lt_of_lt_of_le hη hω

end Assumptions

namespace DtrProcess

section ArmIdentification

variable {T : ℕ} {Act : Fin T → Type*} {State : Fin T → Type*} {Ω : Type*}
  [∀ t, Fintype (Act t)] [∀ t, DecidableEq (Act t)] [∀ t, MeasurableSpace (Act t)]
  [∀ t, MeasurableSingletonClass (Act t)] [∀ t, MeasurableSpace (State t)]

/-! ### 2. Conditional-Independence Arm Identification -/

/-- Under conditional independence of `obsAct t` and `mF` given `mHist t`, any
`(mHist t ⊔ mF)`-measurable integrable random variable `Z` has the same arm-`a` conditional
expectation as its history conditional expectation wherever the propensity of arm `a` is
strictly positive. -/
theorem armCondExp_eq_histCondExp_of_condIndep {mF : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] (M : DtrProcess Act State Ω) {t : Fin T} (hmF : mF ≤ mΩ)
    (hCI : CondIndep (M.mHist t) (MeasurableSpace.comap (M.obsAct t) inferInstance) mF
      (M.mHist_le t) M.P)
    {Z : Ω → ℝ} (hZm : Measurable[M.mHist t ⊔ mF] Z) (hZ : Integrable Z M.P) (a : Act t) :
    ∀ᵐ ω ∂M.P, 0 < M.propensity t (M.obsHist t ω) a →
      M.armCondExp t Z (M.obsHist t ω) a = M.histCondExp t Z (M.obsHist t ω) := by
  let S : Set Ω := M.obsAct t ⁻¹' {a}
  let ind : Ω → ℝ := S.indicator fun _ ↦ (1 : ℝ)
  let p : Ω → ℝ := fun ω ↦ M.propensity t (M.obsHist t ω) a
  have hS : MeasurableSet S := M.measurable_obsAct t (measurableSet_singleton a)
  have hS_comap : MeasurableSet[MeasurableSpace.comap (M.obsAct t) inferInstance] S :=
    ⟨{a}, measurableSet_singleton a, rfl⟩
  have hind_int : Integrable ind M.P := (integrable_const (1 : ℝ)).indicator hS
  have hindZ_eq : (fun ω ↦ if M.obsAct t ω = a then Z ω else 0) = ind * Z := by
    ext ω; by_cases h : M.obsAct t ω = a <;> simp [ind, S, h]
  have hindZ_int : Integrable (ind * Z) M.P := hindZ_eq ▸ M.integrable_ite_act hZ t a
  have hcond_ind : M.P[ind | M.mHist t ⊔ mF] =ᵐ[M.P] p := by
    rw [sup_comm]
    exact (TauCeti.Probability.condExp_indicator_sup_eq_of_condIndep hmF (M.mHist_le t)
      (M.measurable_obsAct t).comap_le hCI.symm hS_comap).trans
        (M.propensity_ae_eq_condExp t a).symm
  have hpull_sup : M.P[ind * Z | M.mHist t ⊔ mF] =ᵐ[M.P] p * Z := by
    filter_upwards [condExp_mul_of_stronglyMeasurable_right (μ := M.P) (m := M.mHist t ⊔ mF)
      hZm.stronglyMeasurable hindZ_int hind_int, hcond_ind] with ω h1 h2
    simp only [Pi.mul_apply] at h1 ⊢; rw [h1, h2]
  have hp_m : StronglyMeasurable[M.mHist t] p :=
    ((M.measurable_propensity t a).comp (M.mHist_obsHist_measurable t)).stronglyMeasurable
  have hpZ_int : Integrable (p * Z) M.P := hZ.abs.mono'
    ((hp_m.measurable.mono (M.mHist_le t) le_rfl).aestronglyMeasurable.mul
      hZ.aestronglyMeasurable) (ae_of_all _ fun ω ↦ by
      have hp0 := M.propensity_obsHist_nonneg t ω a
      have hp1 := M.propensity_obsHist_le_one t ω a
      simpa [Real.norm_eq_abs, abs_mul, p, abs_of_nonneg hp0] using
        mul_le_mul_of_nonneg_right hp1 (abs_nonneg (Z ω)))
  have htower : M.P[ind * Z | M.mHist t] =ᵐ[M.P] p * M.P[Z | M.mHist t] := by
    have h1 := condExp_condExp_of_le (μ := M.P) (le_sup_left : M.mHist t ≤ M.mHist t ⊔ mF)
      (sup_le (M.mHist_le t) hmF) (f := ind * Z)
    have h2 : M.P[M.P[ind * Z | M.mHist t ⊔ mF] | M.mHist t] =ᵐ[M.P] M.P[p * Z | M.mHist t] :=
      condExp_congr_ae hpull_sup
    exact h1.symm.trans (h2.trans (condExp_mul_of_stronglyMeasurable_left hp_m hpZ_int hZ))
  filter_upwards [M.armCondExp_mul_propensity_ae_eq hZ t a, htower] with ω hmul htw hp
  rw [hindZ_eq] at hmul
  have heq : M.armCondExp t Z (M.obsHist t ω) a * p ω =
      M.histCondExp t Z (M.obsHist t ω) * p ω := by
    rw [hmul, htw, Pi.mul_apply, M.histCondExp_obsHist, mul_comm]
  exact mul_right_cancel₀ hp.ne' heq

end ArmIdentification

section Identification

variable {T : ℕ} {Act : Fin T → Type*} {State : Fin T → Type*} {Ω : Type*}
  [∀ t, Fintype (Act t)] [∀ t, DecidableEq (Act t)] [∀ t, MeasurableSpace (Act t)]
  [∀ t, MeasurableSingletonClass (Act t)] [∀ t, MeasurableSpace (State t)]
  [mΩ : MeasurableSpace Ω]

private lemma condExp_doubleSum_ae_eq {Ω : Type*} {ι : Type*} {κ : ι → Type*}
    [Fintype ι] [∀ i, Fintype (κ i)] [MeasurableSpace Ω]
    (μ : Measure Ω) (m : MeasurableSpace Ω) (f : (i : ι) → κ i → Ω → ℝ)
    (hf : ∀ i j, Integrable (f i j) μ) :
    μ[∑ i : ι, ∑ j : κ i, f i j | m] =ᵐ[μ] ∑ i : ι, ∑ j : κ i, μ[f i j | m] := by
  have h1 := condExp_finsetSum (μ := μ) (m := m) (s := Finset.univ)
    (fun i _ ↦ integrable_finsetSum' Finset.univ fun j _ ↦ hf i j)
  have h2 : ∀ i, μ[∑ j : κ i, f i j | m] =ᵐ[μ] ∑ j : κ i, μ[f i j | m] := fun i ↦
    condExp_finsetSum (μ := μ) (m := m) (s := Finset.univ) fun j _ ↦ hf i j
  filter_upwards [h1, ae_all_iff.mpr h2] with ω hω1 hω2
  rw [hω1]; simp only [Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by simpa [Finset.sum_apply] using hω2 i

/-- Under sequential ignorability, bounded outcomes, and measurable policy `π`, the arm-`a`
conditional expectation of `M.cfOutcomeSum π t a` equals its history conditional expectation
wherever the propensity of arm `a` is strictly positive. -/
theorem armCondExp_cfOutcomeSum_ae_eq [StandardBorelSpace Ω] (M : DtrProcess Act State Ω)
    {π : PolicySeq Act State} {B : ℝ} (hSI : IsSequentialIgnorable M)
    (hB : IsBoundedOutcome M B) (hπ : PolicyMeasurable π) (t : Fin T) (a : Act t) :
    ∀ᵐ ω ∂M.P, 0 < M.propensity t (M.obsHist t ω) a →
      M.armCondExp t (M.cfOutcomeSum π t a) (M.obsHist t ω) a =
        M.histCondExp t (M.cfOutcomeSum π t a) (M.obsHist t ω) := by
  let term : (s : {s : Fin T // t ≤ s}) → ActPrefix Act (s.1.1 + 1) → Ω → ℝ :=
    fun s b ω ↦ if b ⟨t, Nat.lt_succ_of_le s.2⟩ = a then M.cfOutcomeTerm π t s b ω else 0
  have hterm_int : ∀ s b, Integrable (term s b) M.P := fun s b ↦ by
    dsimp only [term]; split_ifs
    · exact M.cfOutcomeTerm_integrable hB hπ t s b
    · exact integrable_zero _ _ _
  have hterm_eq : ∀ s b, ∀ᵐ ω ∂M.P, 0 < M.propensity t (M.obsHist t ω) a →
      M.armCondExp t (term s b) (M.obsHist t ω) a =
        M.histCondExp t (term s b) (M.obsHist t ω) := by
    intro s b; dsimp only [term]; split_ifs
    · exact M.armCondExp_eq_histCondExp_of_condIndep (M.mFuturePath_le t _)
        (isSequentialIgnorable_iff.mp hSI t _) (M.cfOutcomeTerm_measurable hπ t s b)
        (M.cfOutcomeTerm_integrable hB hπ t s b) a
    · exact ae_of_all _ fun ω _ ↦ by
        have hite0 : (fun ω' ↦ if M.obsAct t ω' = a then (0 : ℝ) else 0) = 0 := by ext; simp
        rw [M.armCondExp_def, hite0, M.histCondExp_obsHist, M.histCondExp_obsHist]
        change M.P[0 | M.mHist t] ω / M.propensity t (M.obsHist t ω) a = M.P[0 | M.mHist t] ω
        simp [condExp_zero]
  have hsum_eq : M.cfOutcomeSum π t a =
      ∑ s : {s : Fin T // t ≤ s}, ∑ b : ActPrefix Act (s.1.1 + 1), term s b := by
    ext ω; simp [M.cfOutcomeSum_def, term, Finset.sum_apply]
  have hite_sum : (fun ω ↦ if M.obsAct t ω = a then M.cfOutcomeSum π t a ω else 0) =
      ∑ s : {s : Fin T // t ≤ s}, ∑ b : ActPrefix Act (s.1.1 + 1),
        fun ω ↦ if M.obsAct t ω = a then term s b ω else 0 := by
    ext ω; rw [hsum_eq]; simp only [Finset.sum_apply]
    split_ifs <;> simp
  have hce_hist : M.P[M.cfOutcomeSum π t a | M.mHist t] =ᵐ[M.P]
      ∑ s : {s : Fin T // t ≤ s}, ∑ b : ActPrefix Act (s.1.1 + 1),
        M.P[term s b | M.mHist t] := by
    rw [hsum_eq]
    exact condExp_doubleSum_ae_eq M.P (M.mHist t) term hterm_int
  have hce_arm : M.P[fun ω ↦ if M.obsAct t ω = a then M.cfOutcomeSum π t a ω else 0 | M.mHist t]
      =ᵐ[M.P] ∑ s : {s : Fin T // t ≤ s}, ∑ b : ActPrefix Act (s.1.1 + 1),
        M.P[fun ω ↦ if M.obsAct t ω = a then term s b ω else 0 | M.mHist t] := by
    rw [hite_sum]
    exact condExp_doubleSum_ae_eq M.P (M.mHist t)
      (fun s b ω ↦ if M.obsAct t ω = a then term s b ω else 0)
      fun s b ↦ M.integrable_ite_act (hterm_int s b) t a
  filter_upwards [hce_hist, hce_arm,
    ae_all_iff.mpr fun s ↦ ae_all_iff.mpr fun b ↦ hterm_eq s b] with ω h1 h2 h3 hp
  rw [M.armCondExp_def, M.histCondExp_obsHist, M.histCondExp_obsHist, h1, h2]
  simp only [Finset.sum_apply, Finset.sum_div]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  have hsb := h3 s b hp
  rwa [M.armCondExp_def, M.histCondExp_obsHist, M.histCondExp_obsHist] at hsb

/-! ### 3. Q-Function and Conditional Policy Value Identification -/

private lemma armCondExp_add_condExp_next_ae_eq (M : DtrProcess Act State Ω) {t t' : Fin T}
    (hlt : t < t') {Y Z : Ω → ℝ} (hY : Integrable Y M.P) (hZ : Integrable Z M.P) (a : Act t) :
    ∀ᵐ ω ∂M.P, M.armCondExp t (fun ω' ↦ Y ω' + M.P[Z | M.mHist t'] ω') (M.obsHist t ω) a =
      M.armCondExp t (fun ω' ↦ Y ω' + Z ω') (M.obsHist t ω) a := by
  let S : Set Ω := M.obsAct t ⁻¹' {a}
  have hS_t' : MeasurableSet[M.mHist t'] S :=
    M.mHistAct_le_mHist_of_lt hlt _ (by
      rw [M.mHistAct_def]
      exact (le_sup_right : MeasurableSpace.comap (M.obsAct t) inferInstance ≤ _) _
        ⟨{a}, measurableSet_singleton a, rfl⟩)
  have hS_ind : M.P[S.indicator (M.P[Z | M.mHist t']) | M.mHist t] =ᵐ[M.P]
      M.P[S.indicator Z | M.mHist t] := by
    have h1 := (condExp_indicator (μ := M.P) (m := M.mHist t') hZ hS_t').symm
    have h2 := condExp_condExp_of_le (μ := M.P) (M.mHist_mono hlt.le) (M.mHist_le t')
      (f := S.indicator Z)
    exact (condExp_congr_ae h1).trans h2
  have hsum1 : (fun ω ↦ if M.obsAct t ω = a then Y ω + M.P[Z | M.mHist t'] ω else 0) =
      (fun ω ↦ if M.obsAct t ω = a then Y ω else 0) + S.indicator (M.P[Z | M.mHist t']) := by
    ext ω; by_cases h : M.obsAct t ω = a <;> simp [S, h]
  have hsum2 : (fun ω ↦ if M.obsAct t ω = a then Y ω + Z ω else 0) =
      (fun ω ↦ if M.obsAct t ω = a then Y ω else 0) + S.indicator Z := by
    ext ω; by_cases h : M.obsAct t ω = a <;> simp [S, h]
  have hZce_int : Integrable (S.indicator (M.P[Z | M.mHist t'])) M.P :=
    integrable_condExp.indicator (M.mHist_le t' _ hS_t')
  have hZ_ind_int : Integrable (S.indicator Z) M.P := hZ.indicator (M.mHist_le t' _ hS_t')
  have hnum : M.P[fun ω ↦ if M.obsAct t ω = a then Y ω + M.P[Z | M.mHist t'] ω else 0 | M.mHist t]
      =ᵐ[M.P] M.P[fun ω ↦ if M.obsAct t ω = a then Y ω + Z ω else 0 | M.mHist t] := by
    rw [hsum1, hsum2]
    filter_upwards [condExp_add (M.integrable_ite_act hY t a) hZce_int (M.mHist t),
      condExp_add (M.integrable_ite_act hY t a) hZ_ind_int (M.mHist t), hS_ind] with ω h1 h2 h3
    rw [h1, h2, Pi.add_apply, Pi.add_apply, h3]
  filter_upwards [hnum] with ω hω
  rw [M.armCondExp_def, M.armCondExp_def, M.histCondExp_obsHist, M.histCondExp_obsHist, hω]

private lemma histCondExp_futurePolicySum_ae_eq (M : DtrProcess Act State Ω)
    {π : PolicySeq Act State} {B : ℝ} (hB : IsBoundedOutcome M B) (hπ : PolicyMeasurable π)
    (t : Fin T) :
    (fun ω ↦ M.condPolicyValue π t (M.obsHist t ω)) =ᵐ[M.P]
      fun ω ↦ M.histCondExp t (M.cfOutcomeSum π t (π t (M.obsHist t ω))) (M.obsHist t ω) := by
  let g : Act t → Ω → ℝ := fun a ω ↦ if π t (M.obsHist t ω) = a then (1 : ℝ) else 0
  have hdecomp : M.futurePolicySum π t = ∑ a : Act t, g a * M.cfOutcomeSum π t a := by
    ext ω; rw [M.futurePolicySum_eq_cfOutcomeSum, Finset.sum_apply,
      Finset.sum_eq_single (π t (M.obsHist t ω))]
    · simp [g]
    · intro b _ hb; simp [g, Ne.symm hb]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hgm : ∀ a, StronglyMeasurable[M.mHist t] (g a) := fun a ↦
    (Measurable.ite (m := M.mHist t) (((policyMeasurable_iff.mp hπ t).comp
      (M.mHist_obsHist_measurable t)) (measurableSet_singleton a))
      measurable_const measurable_const).stronglyMeasurable
  have hg_int : ∀ a, Integrable (g a * M.cfOutcomeSum π t a) M.P := fun a ↦
    ((M.integrable_cfOutcomeSum hB hπ t a).indicator
      (((policyMeasurable_iff.mp hπ t).comp (M.measurable_obsHist t))
        (measurableSet_singleton a))).congr
      (ae_of_all _ fun ω ↦ by by_cases h : π t (M.obsHist t ω) = a <;> simp [g, h])
  have hpull : ∀ a, M.P[g a * M.cfOutcomeSum π t a | M.mHist t] =ᵐ[M.P]
      g a * M.P[M.cfOutcomeSum π t a | M.mHist t] := fun a ↦
    condExp_mul_of_stronglyMeasurable_left (hgm a) (hg_int a) (M.integrable_cfOutcomeSum hB hπ t a)
  filter_upwards [condExp_finsetSum (μ := M.P) (m := M.mHist t) (s := Finset.univ)
    (fun a _ ↦ hg_int a), ae_all_iff.mpr hpull] with ω h1 h2
  rw [M.condPolicyValue_def, M.histCondExp_obsHist, hdecomp, h1, Finset.sum_apply,
    Finset.sum_eq_single (π t (M.obsHist t ω))]
  · rw [h2 (π t (M.obsHist t ω))]; simp [g, M.histCondExp_obsHist]
  · intro b _ hb; rw [h2 b]; simp [g, Ne.symm hb]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Backward-induction Q-function identification: under sequential ignorability, bounded outcomes,
measurable policy `π`, and stagewise positivity from stage `t` onward, `Q_t(H_t, π_t(H_t))` equals
the conditional policy value `V_t^π(H_t)` almost surely. -/
theorem qFunc_ae_eq_condPolicyValue [StandardBorelSpace Ω] (M : DtrProcess Act State Ω)
    {π : PolicySeq Act State} {B : ℝ} (hSI : IsSequentialIgnorable M)
    (hB : IsBoundedOutcome M B) (hπ : PolicyMeasurable π) (t : Fin T)
    (hPos : ∀ s : Fin T, t ≤ s →
      ∀ᵐ ω ∂M.P, 0 < M.propensity s (M.obsHist s ω) (π s (M.obsHist s ω))) :
    (fun ω ↦ M.qFunc π t (M.obsHist t ω) (π t (M.obsHist t ω))) =ᵐ[M.P]
      fun ω ↦ M.condPolicyValue π t (M.obsHist t ω) := by
  have hmain : ∀ d : ℕ, ∀ t : Fin T, T - t.1 = d →
      (∀ s : Fin T, t ≤ s →
        ∀ᵐ ω ∂M.P, 0 < M.propensity s (M.obsHist s ω) (π s (M.obsHist s ω))) →
      (fun ω ↦ M.qFunc π t (M.obsHist t ω) (π t (M.obsHist t ω))) =ᵐ[M.P]
        fun ω ↦ M.condPolicyValue π t (M.obsHist t ω) := by
    intro d; induction d with
    | zero => intro t ht; exact absurd t.2 (by omega)
    | succ d ih =>
      intro t ht hPos_t
      -- Step 1: Identify `Q_t(H_t, a)` with `E[S_t^π(a) | H_t, A_t = a]` for every arm `a`.
      have hq_arm : ∀ a : Act t, ∀ᵐ ω ∂M.P, M.qFunc π t (M.obsHist t ω) a =
          M.armCondExp t (M.cfOutcomeSum π t a) (M.obsHist t ω) a := by
        intro a; by_cases hlt : t.1 + 1 < T
        · let t' : Fin T := ⟨t.1 + 1, hlt⟩
          have htt' : t < t' := Nat.lt_succ_self t.1
          have hih := ih t' (by dsimp only [t']; omega)
            (fun s hs ↦ hPos_t s (le_trans htt'.le hs))
          have h1 : ∀ᵐ ω ∂M.P, M.qFunc π t (M.obsHist t ω) a =
              M.armCondExp t (fun ω' ↦ M.obsOutcome t ω' +
                M.condPolicyValue π t' (M.obsHist t' ω')) (M.obsHist t ω) a :=
            (M.armCondExp_congr_ae (hih.mono fun ω hω ↦
              congrArg (M.obsOutcome t ω + ·) hω) t a).mono fun ω hω ↦ by
                simpa [M.qFunc_step π hlt] using hω
          have h2 : ∀ᵐ ω ∂M.P, M.armCondExp t (fun ω' ↦ M.obsOutcome t ω' +
                M.condPolicyValue π t' (M.obsHist t' ω')) (M.obsHist t ω) a =
              M.armCondExp t (fun ω' ↦ M.obsOutcome t ω' +
                M.futurePolicySum π t' ω') (M.obsHist t ω) a := by
            have hce_eq : (fun ω' ↦ M.obsOutcome t ω' + M.condPolicyValue π t' (M.obsHist t' ω')) =
                fun ω' ↦ M.obsOutcome t ω' + M.P[M.futurePolicySum π t' | M.mHist t'] ω' := by
              ext ω'; rw [M.condPolicyValue_def, M.histCondExp_obsHist]
            rw [hce_eq]
            exact M.armCondExp_add_condExp_next_ae_eq htt' (M.integrable_obsOutcome hB t)
              (M.integrable_futurePolicySum hB hπ t') a
          have h3 : (fun ω' ↦ if M.obsAct t ω' = a then
                M.obsOutcome t ω' + M.futurePolicySum π t' ω' else 0) =
              fun ω' ↦ if M.obsAct t ω' = a then M.cfOutcomeSum π t a ω' else 0 := by
            ext ω'; by_cases ha : M.obsAct t ω' = a
            · simp [ha, M.cfOutcomeSum_eq_on_obsAct π t ha, hlt, t']
            · simp [ha]
          filter_upwards [h1, h2] with ω hω1 hω2
          rw [hω1, hω2, M.armCondExp_def, M.armCondExp_def, h3]
        · have h3 : (fun ω' ↦ if M.obsAct t ω' = a then M.obsOutcome t ω' else 0) =
              fun ω' ↦ if M.obsAct t ω' = a then M.cfOutcomeSum π t a ω' else 0 := by
            ext ω'; by_cases ha : M.obsAct t ω' = a
            · simp [ha, M.cfOutcomeSum_eq_on_obsAct π t ha, hlt]
            · simp [ha]
          exact ae_of_all _ fun ω ↦ by
            rw [M.qFunc_last π hlt, M.armCondExp_def, M.armCondExp_def, h3]
      -- Step 2: Collapse the arm conditioning at `π_t(H_t)` via sequential ignorability.
      filter_upwards [ae_all_iff.mpr hq_arm,
        ae_all_iff.mpr fun a ↦ M.armCondExp_cfOutcomeSum_ae_eq hSI hB hπ t a,
        hPos_t t le_rfl, M.histCondExp_futurePolicySum_ae_eq hB hπ t] with ω hq hcf hpos hfut
      rw [hq (π t (M.obsHist t ω)), hcf (π t (M.obsHist t ω)) hpos, ← hfut]
  exact hmain (T - t.1) t rfl hPos

/-- Corollary of `qFunc_ae_eq_condPolicyValue` under uniform policy overlap. -/
theorem qFunc_ae_eq_condPolicyValue_of_overlap [StandardBorelSpace Ω]
    (M : DtrProcess Act State Ω) {π : PolicySeq Act State} {B η : ℝ}
    (hSI : IsSequentialIgnorable M) (hB : IsBoundedOutcome M B) (hπ : PolicyMeasurable π)
    (hOv : HasPolicyOverlap M π η) (t : Fin T) :
    (fun ω ↦ M.qFunc π t (M.obsHist t ω) (π t (M.obsHist t ω))) =ᵐ[M.P]
      fun ω ↦ M.condPolicyValue π t (M.obsHist t ω) :=
  M.qFunc_ae_eq_condPolicyValue hSI hB hπ t fun s _ ↦ hOv.ae_propensity_pos s

/-- Under sequential ignorability and positivity from stage `t` onward, integrating the stage-`t`
Q-function evaluated at `π` yields the stage-`t` policy value. -/
theorem integral_qFunc_eq_policyValue [StandardBorelSpace Ω] (M : DtrProcess Act State Ω)
    {π : PolicySeq Act State} {B : ℝ} (hSI : IsSequentialIgnorable M)
    (hB : IsBoundedOutcome M B) (hπ : PolicyMeasurable π) (t : Fin T)
    (hPos : ∀ s : Fin T, t ≤ s →
      ∀ᵐ ω ∂M.P, 0 < M.propensity s (M.obsHist s ω) (π s (M.obsHist s ω))) :
    ∫ ω, M.qFunc π t (M.obsHist t ω) (π t (M.obsHist t ω)) ∂M.P = M.policyValue π t :=
  (integral_congr_ae (M.qFunc_ae_eq_condPolicyValue hSI hB hπ t hPos)).trans
    (M.integral_condPolicyValue hB hπ t)

/-- At stage `0`, integrating the Q-function evaluated at `π` identifies `M.welfare π`. -/
theorem integral_qFunc_zero_eq_welfare [NeZero T] [StandardBorelSpace Ω]
    (M : DtrProcess Act State Ω) {π : PolicySeq Act State} {B : ℝ}
    (hSI : IsSequentialIgnorable M) (hB : IsBoundedOutcome M B) (hπ : PolicyMeasurable π)
    (hPos : ∀ s : Fin T, ∀ᵐ ω ∂M.P, 0 < M.propensity s (M.obsHist s ω) (π s (M.obsHist s ω))) :
    ∫ ω, M.qFunc π ⟨0, Nat.pos_of_ne_zero (NeZero.ne T)⟩
      (M.obsHist ⟨0, Nat.pos_of_ne_zero (NeZero.ne T)⟩ ω)
      (π ⟨0, Nat.pos_of_ne_zero (NeZero.ne T)⟩
        (M.obsHist ⟨0, Nat.pos_of_ne_zero (NeZero.ne T)⟩ ω)) ∂M.P = M.welfare π :=
  (M.integral_qFunc_eq_policyValue hSI hB hπ ⟨0, Nat.pos_of_ne_zero (NeZero.ne T)⟩
    fun s _ ↦ hPos s).trans (M.policyValue_zero_eq_welfare π)

/-! ### 4. Oracle AIPW Conditional and Unconditional Unbiasedness -/

private lemma integrable_oracleAIPWScore (M : DtrProcess Act State Ω) {π : PolicySeq Act State}
    {B η : ℝ} (hB : IsBoundedOutcome M B) (hπ : PolicyMeasurable π)
    (hOv : HasPolicyOverlap M π η) (t : Fin T) :
    Integrable (M.oracleAIPWScore π t) M.P := by
  obtain ⟨hη, hpos⟩ := hasPolicyOverlap_iff.mp hOv
  refine (integrable_const ((3 / η) ^ (T - t.1) * ((T : ℝ) * B))).mono'
    (M.measurable_oracleAIPWScore hπ t).aestronglyMeasurable ?_
  exact (M.oracleAIPWScore_ae_bounded hB hη hpos t).mono fun ω hω ↦ by simpa using hω

private lemma armCondExp_sub_mHist_ae_eq (M : DtrProcess Act State Ω) {t : Fin T}
    {f g : Ω → ℝ} (hf : Integrable f M.P) (hg_m : StronglyMeasurable[M.mHist t] g)
    (hg_int : Integrable g M.P) (a : Act t) :
    ∀ᵐ ω ∂M.P, 0 < M.propensity t (M.obsHist t ω) a →
      M.armCondExp t (f - g) (M.obsHist t ω) a = M.armCondExp t f (M.obsHist t ω) a - g ω := by
  let S : Set Ω := M.obsAct t ⁻¹' {a}
  let ind : Ω → ℝ := S.indicator fun _ ↦ (1 : ℝ)
  have hS : MeasurableSet S := M.measurable_obsAct t (measurableSet_singleton a)
  have hsub : (fun ω ↦ if M.obsAct t ω = a then (f - g) ω else 0) =
      (fun ω ↦ if M.obsAct t ω = a then f ω else 0) - ind * g := by
    ext ω; by_cases h : M.obsAct t ω = a <;> simp [ind, S, h]
  have hindg_int : Integrable (ind * g) M.P := by
    have : ind * g = fun ω ↦ if M.obsAct t ω = a then g ω else 0 := by
      ext ω; by_cases h : M.obsAct t ω = a <;> simp [ind, S, h]
    exact this ▸ M.integrable_ite_act hg_int t a
  have hpull := condExp_mul_of_stronglyMeasurable_right (μ := M.P) (m := M.mHist t)
    hg_m hindg_int ((integrable_const (1 : ℝ)).indicator hS)
  filter_upwards [condExp_sub (M.integrable_ite_act hf t a) hindg_int (M.mHist t),
    hpull, M.propensity_ae_eq_condExp t a] with ω h1 h2 h3 hp
  rw [M.armCondExp_def, M.armCondExp_def, M.histCondExp_obsHist, M.histCondExp_obsHist, hsub, h1,
    Pi.sub_apply, h2, Pi.mul_apply, ← h3, sub_div, mul_div_cancel_left₀ _ hp.ne']

/-- Conditional unbiasedness of the recursive oracle AIPW score: at every stage `t`, its
conditional expectation given `M.mHist t` equals `Q_t(H_t, π_t(H_t))` almost surely. -/
theorem condExp_oracleAIPWScore_ae_eq (M : DtrProcess Act State Ω) {π : PolicySeq Act State}
    {B η : ℝ} (hB : IsBoundedOutcome M B) (hπ : PolicyMeasurable π)
    (hOv : HasPolicyOverlap M π η) (t : Fin T) :
    M.P[M.oracleAIPWScore π t | M.mHist t] =ᵐ[M.P]
      fun ω ↦ M.qFunc π t (M.obsHist t ω) (π t (M.obsHist t ω)) := by
  obtain ⟨hη, hpos⟩ := hasPolicyOverlap_iff.mp hOv
  have hmain : ∀ d : ℕ, ∀ t : Fin T, T - t.1 = d →
      M.P[M.oracleAIPWScore π t | M.mHist t] =ᵐ[M.P]
        fun ω ↦ M.qFunc π t (M.obsHist t ω) (π t (M.obsHist t ω)) := by
    intro d; induction d with
    | zero => intro t ht; exact absurd t.2 (by omega)
    | succ d ih =>
      intro t ht
      -- Step 1: Set up `q_t`, the IPW weight `w_t`, and boundedness/measurability estimates.
      let qₜ : Ω → ℝ := fun ω ↦ M.qFunc π t (M.obsHist t ω) (π t (M.obsHist t ω))
      let wₜ : Ω → ℝ := fun ω ↦ (if M.obsAct t ω = π t (M.obsHist t ω) then (1 : ℝ) else 0) /
        M.propensity t (M.obsHist t ω) (π t (M.obsHist t ω))
      have hq_m : StronglyMeasurable[M.mHist t] qₜ :=
        (M.measurable_eval_mHist hπ t (M.measurable_qFunc π t)).stronglyMeasurable
      have hq_int : Integrable qₜ M.P := M.integrable_qFunc_eval hB hπ t
      have hq_ce : M.P[qₜ | M.mHist t] = qₜ :=
        condExp_of_stronglyMeasurable (M.mHist_le t) hq_m hq_int
      have hbd_w : ∀ᵐ ω ∂M.P, |wₜ ω| ≤ η⁻¹ := (hpos t).mono fun ω hω ↦ by
        dsimp only [wₜ]; rw [abs_div, abs_of_pos (lt_of_lt_of_le hη hω), div_eq_mul_inv]
        have h1 : |(if M.obsAct t ω = π t (M.obsHist t ω) then (1 : ℝ) else 0)| ≤ 1 := by
          split_ifs <;> norm_num
        exact (mul_le_mul h1 (inv_anti₀ hη hω) (inv_nonneg.mpr (lt_of_lt_of_le hη hω).le)
          zero_le_one).trans_eq (one_mul _)
      have hw_meas : Measurable[M.mHistAct t] wₜ := by
        have hact : Measurable[M.mHistAct t] (M.obsAct t) :=
          measurable_iff_comap_le.mpr (by rw [M.mHistAct_def]; exact le_sup_right)
        have hpi : Measurable[M.mHistAct t] (fun ω ↦ π t (M.obsHist t ω)) :=
          ((policyMeasurable_iff.mp hπ t).comp (M.mHist_obsHist_measurable t)).mono
            (M.mHist_le_mHistAct t) le_rfl
        have hp : Measurable[M.mHistAct t] (fun ω ↦ M.propensity t (M.obsHist t ω)
            (π t (M.obsHist t ω))) :=
          (M.measurable_eval_mHist hπ t (M.measurable_propensity t)).mono
            (M.mHist_le_mHistAct t) le_rfl
        exact (Measurable.ite (measurableSet_eq_fun hact hpi)
          measurable_const measurable_const).div hp
      have hint_wmul : ∀ {f : Ω → ℝ}, Integrable f M.P → Integrable (fun ω ↦ wₜ ω * f ω) M.P :=
        fun {f} hf ↦ (hf.abs.const_mul η⁻¹).mono'
          ((hw_meas.mono (M.mHistAct_le t) le_rfl).aestronglyMeasurable.mul hf.aestronglyMeasurable)
          (hbd_w.mono fun ω hω ↦ by
            simpa [Real.norm_eq_abs, abs_mul] using mul_le_mul_of_nonneg_right hω (abs_nonneg _))
      -- Step 2: Evaluate `E[ψ_t^π | H_t]` via the inductive step (`t + 1 < T`) or terminal stage.
      by_cases hlt : t.1 + 1 < T
      · let t' : Fin T := ⟨t.1 + 1, hlt⟩
        have htt' : t < t' := Nat.lt_succ_self t.1
        have hih := ih t' (by dsimp only [t']; omega)
        let q' : Ω → ℝ := fun ω ↦ M.qFunc π t' (M.obsHist t' ω) (π t' (M.obsHist t' ω))
        have hS_int := M.integrable_oracleAIPWScore hB hπ hOv t'
        have hq'_int := M.integrable_qFunc_eval (π₁ := π) hB hπ t'
        have hY_int := M.integrable_obsOutcome hB t
        let invp : Ω → ℝ := fun ω ↦ if η ≤ M.propensity t (M.obsHist t ω) (π t (M.obsHist t ω))
          then (M.propensity t (M.obsHist t ω) (π t (M.obsHist t ω)))⁻¹ else 0
        let wcap : Ω → ℝ := fun ω ↦
          (if M.obsAct t ω = π t (M.obsHist t ω) then (1 : ℝ) else 0) * invp ω
        have hwcap_eq : wₜ =ᵐ[M.P] wcap := (hpos t).mono fun ω hω ↦ by
          simp only [wₜ, wcap, invp, ite_eq_left_iff.mpr (fun hc ↦ absurd hω hc), div_eq_mul_inv]
        have hwcap_m : StronglyMeasurable[M.mHist t'] wcap := by
          have hp_m := M.measurable_eval_mHist hπ t (M.measurable_propensity t)
          have hinv_m : Measurable[M.mHist t'] invp :=
            (Measurable.ite (m := M.mHist t) (hp_m measurableSet_Ici)
              hp_m.inv measurable_const).mono (M.mHist_mono htt'.le) le_rfl
          have hact : Measurable[M.mHist t'] (M.obsAct t) :=
            (measurable_iff_comap_le.mpr (by rw [M.mHistAct_def]; exact le_sup_right)).mono
              (M.mHistAct_le_mHist_of_lt htt') le_rfl
          have hpi : Measurable[M.mHist t'] (fun ω ↦ π t (M.obsHist t ω)) :=
            ((policyMeasurable_iff.mp hπ t).comp (M.mHist_obsHist_measurable t)).mono
              (M.mHist_mono htt'.le) le_rfl
          exact ((Measurable.ite (measurableSet_eq_fun hact hpi)
            measurable_const measurable_const).mul hinv_m).stronglyMeasurable
        have hstep_ce : M.P[fun ω ↦ wₜ ω * M.oracleAIPWScore π t' ω | M.mHist t] =ᵐ[M.P]
            M.P[fun ω ↦ wₜ ω * q' ω | M.mHist t] := by
          have h1 : (fun ω ↦ wₜ ω * M.oracleAIPWScore π t' ω) =ᵐ[M.P]
              wcap * M.oracleAIPWScore π t' := hwcap_eq.mono fun ω hω ↦ by simp [hω]
          have h2 : (fun ω ↦ wₜ ω * q' ω) =ᵐ[M.P] wcap * q' :=
            hwcap_eq.mono fun ω hω ↦ by simp [hω]
          have hcapS_int : Integrable (wcap * M.oracleAIPWScore π t') M.P :=
            (hint_wmul hS_int).congr h1
          have hce_t' : M.P[wcap * M.oracleAIPWScore π t' | M.mHist t'] =ᵐ[M.P] wcap * q' :=
            (condExp_mul_of_stronglyMeasurable_left hwcap_m hcapS_int hS_int).trans
              (hih.mono fun ω hω ↦ by simp [Pi.mul_apply, hω, q'])
          have htw := condExp_condExp_of_le (μ := M.P) (M.mHist_mono htt'.le) (M.mHist_le t')
            (f := wcap * M.oracleAIPWScore π t')
          exact (condExp_congr_ae h1).trans (htw.symm.trans
            ((condExp_congr_ae hce_t').trans (condExp_congr_ae h2.symm)))
        have hdecomp : M.oracleAIPWScore π t =
            qₜ + ((fun ω ↦ wₜ ω * (M.obsOutcome t - qₜ) ω) +
              fun ω ↦ wₜ ω * M.oracleAIPWScore π t' ω) := by
          ext ω; rw [M.oracleAIPWScore_step π hlt ω]
          simp only [Pi.add_apply, Pi.sub_apply, qₜ, wₜ, t']; ring
        have hdecomp2 : (fun ω ↦ wₜ ω * ((M.obsOutcome t + q') - qₜ) ω) =
            (fun ω ↦ wₜ ω * (M.obsOutcome t - qₜ) ω) + fun ω ↦ wₜ ω * q' ω := by
          ext ω; simp only [Pi.add_apply, Pi.sub_apply]; ring
        have hipw := M.condExp_ipw_mul_ae_eq hπ hη (hpos t) ((hY_int.add hq'_int).sub hq_int)
        filter_upwards [condExp_add hq_int ((hint_wmul (hY_int.sub hq_int)).add (hint_wmul hS_int))
          (M.mHist t), condExp_add (hint_wmul (hY_int.sub hq_int)) (hint_wmul hS_int) (M.mHist t),
          condExp_add (hint_wmul (hY_int.sub hq_int)) (hint_wmul hq'_int) (M.mHist t),
          hstep_ce, hipw, ae_all_iff.mpr fun a ↦
            M.armCondExp_sub_mHist_ae_eq (hY_int.add hq'_int) hq_m hq_int a,
          hOv.ae_propensity_pos t] with ω hadd1 hadd2 hadd3 hst hipwω hsub hp
        rw [hdecomp, hadd1, Pi.add_apply, hq_ce, hadd2, Pi.add_apply, hst, ← Pi.add_apply, ← hadd3,
          ← hdecomp2]
        have hipw' : M.P[fun ω' ↦ wₜ ω' * ((M.obsOutcome t + q') - qₜ) ω' | M.mHist t] ω =
            M.armCondExp t ((M.obsOutcome t + q') - qₜ)
              (M.obsHist t ω) (π t (M.obsHist t ω)) := hipwω
        rw [hipw', hsub (π t (M.obsHist t ω)) hp,
          show (M.obsOutcome t + fun ω' ↦ M.qFunc π t' (M.obsHist t' ω') (π t' (M.obsHist t' ω'))) =
            fun ω' ↦ M.obsOutcome t ω' + M.qFunc π t' (M.obsHist t' ω') (π t' (M.obsHist t' ω'))
            from rfl, ← M.qFunc_step π hlt]
        dsimp only [qₜ]; ring
      · have hY_int := M.integrable_obsOutcome hB t
        have hdecomp : M.oracleAIPWScore π t =
            qₜ + fun ω ↦ wₜ ω * (M.obsOutcome t - qₜ) ω := by
          ext ω; rw [M.oracleAIPWScore_last π hlt ω]
          simp only [Pi.add_apply, Pi.sub_apply, qₜ, wₜ]
        have hipw := M.condExp_ipw_mul_ae_eq hπ hη (hpos t) (hY_int.sub hq_int)
        filter_upwards [condExp_add hq_int (hint_wmul (hY_int.sub hq_int)) (M.mHist t),
          hipw, ae_all_iff.mpr fun a ↦ M.armCondExp_sub_mHist_ae_eq hY_int hq_m hq_int a,
          hOv.ae_propensity_pos t] with ω hadd hipwω hsub hp
        rw [hdecomp, hadd, Pi.add_apply, hq_ce]
        have hipw' : M.P[fun ω' ↦ wₜ ω' * (M.obsOutcome t - qₜ) ω' | M.mHist t] ω =
            M.armCondExp t (M.obsOutcome t - qₜ) (M.obsHist t ω) (π t (M.obsHist t ω)) := hipwω
        rw [hipw', hsub (π t (M.obsHist t ω)) hp, ← M.qFunc_last π hlt]
        dsimp only [qₜ]; ring
  exact hmain (T - t.1) t rfl

/-- Under sequential ignorability, bounded outcomes, measurable policy `π`, and policy overlap,
the conditional expectation of `M.oracleAIPWScore π t` given `M.mHist t` equals the conditional
policy value `M.condPolicyValue π t (M.obsHist t ·)` almost surely. -/
theorem condExp_oracleAIPWScore_ae_eq_condPolicyValue [StandardBorelSpace Ω]
    (M : DtrProcess Act State Ω) {π : PolicySeq Act State} {B η : ℝ}
    (hSI : IsSequentialIgnorable M) (hB : IsBoundedOutcome M B) (hπ : PolicyMeasurable π)
    (hOv : HasPolicyOverlap M π η) (t : Fin T) :
    M.P[M.oracleAIPWScore π t | M.mHist t] =ᵐ[M.P]
      fun ω ↦ M.condPolicyValue π t (M.obsHist t ω) :=
  (M.condExp_oracleAIPWScore_ae_eq hB hπ hOv t).trans
    (M.qFunc_ae_eq_condPolicyValue_of_overlap hSI hB hπ hOv t)

/-- Unconditional unbiasedness of the stage-`t` oracle AIPW score for `M.policyValue π t`. -/
theorem integral_oracleAIPWScore_eq_policyValue [StandardBorelSpace Ω]
    (M : DtrProcess Act State Ω) {π : PolicySeq Act State} {B η : ℝ}
    (hSI : IsSequentialIgnorable M) (hB : IsBoundedOutcome M B) (hπ : PolicyMeasurable π)
    (hOv : HasPolicyOverlap M π η) (t : Fin T) :
    ∫ ω, M.oracleAIPWScore π t ω ∂M.P = M.policyValue π t := by
  rw [← integral_condExp (M.mHist_le t)]
  exact (integral_congr_ae (M.condExp_oracleAIPWScore_ae_eq_condPolicyValue hSI hB hπ hOv t)).trans
    (M.integral_condPolicyValue hB hπ t)

/-- Unconditional unbiasedness of the stage-`0` oracle AIPW score for `M.welfare π`. -/
theorem integral_oracleAIPWScore_zero_eq_welfare [NeZero T] [StandardBorelSpace Ω]
    (M : DtrProcess Act State Ω) {π : PolicySeq Act State} {B η : ℝ}
    (hSI : IsSequentialIgnorable M) (hB : IsBoundedOutcome M B) (hπ : PolicyMeasurable π)
    (hOv : HasPolicyOverlap M π η) :
    ∫ ω, M.oracleAIPWScore π ⟨0, Nat.pos_of_ne_zero (NeZero.ne T)⟩ ω ∂M.P = M.welfare π :=
  (M.integral_oracleAIPWScore_eq_policyValue hSI hB hπ hOv _).trans
    (M.policyValue_zero_eq_welfare π)

end Identification

end DtrProcess

/-! ### 5. Non-Degenerate Positive and Confounded Witnesses -/

section Witnesses

private lemma condIndep_of_le_left {Ω : Type*} {m' m₁ m₂ : MeasurableSpace Ω}
    {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω] (hm' : m' ≤ mΩ) (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ m')
    {μ : Measure Ω} [IsProbabilityMeasure μ] :
    CondIndep m' m₁ m₂ hm' μ := by
  rw [condIndep_iff m' m₁ m₂ hm' hm₁ (hm₂.trans hm') μ]
  intro s t hs ht
  have hs_m : MeasurableSet s := hm₁ _ hs
  have ht_m' : MeasurableSet[m'] t := hm₂ _ ht
  have ht_m : MeasurableSet t := hm' _ ht_m'
  have h1 : (s ∩ t).indicator (fun _ ↦ (1 : ℝ)) =
      t.indicator (s.indicator fun _ ↦ (1 : ℝ)) := by
    ext ω; by_cases h1 : ω ∈ s <;> by_cases h2 : ω ∈ t <;> simp [h1, h2]
  have h2 := condExp_indicator (μ := μ) (m := m') ((integrable_const (1 : ℝ)).indicator hs_m) ht_m'
  have h3 : μ[t.indicator (fun _ ↦ (1 : ℝ)) | m'] = t.indicator (fun _ ↦ (1 : ℝ)) :=
    condExp_of_stronglyMeasurable hm'
      (stronglyMeasurable_const.indicator ht_m') ((integrable_const (1 : ℝ)).indicator ht_m)
  filter_upwards [h2] with ω hω
  change μ[(s ∩ t).indicator (fun _ ↦ (1 : ℝ)) | m'] ω =
    μ[s.indicator (fun _ ↦ (1 : ℝ)) | m'] ω * μ[t.indicator (fun _ ↦ (1 : ℝ)) | m'] ω
  rw [h1, hω, h3]
  by_cases htω : ω ∈ t <;> simp [htω]

private lemma uniformCount_isProb {Ω : Type*} [Fintype Ω] [Nonempty Ω] [MeasurableSpace Ω] :
    IsProbabilityMeasure (((Fintype.card Ω : ℝ≥0∞)⁻¹) • (Measure.count : Measure Ω)) := by
  refine ⟨?_⟩
  have hcard : (Measure.count : Measure Ω) Set.univ = (Fintype.card Ω : ℝ≥0∞) := by
    simp [Measure.count_univ, ENat.card_eq_coe_fintype_card]
  rw [smul_apply, smul_eq_mul, hcard,
    ENNReal.inv_mul_cancel (by positivity) (ENNReal.natCast_ne_top _)]

private lemma integral_uniformCount {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (f : Ω → ℝ) :
    ∫ ω, f ω ∂(((Fintype.card Ω : ℝ≥0∞)⁻¹) • (Measure.count : Measure Ω)) =
      (Fintype.card Ω : ℝ)⁻¹ * ∑ ω : Ω, f ω := by
  rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    integral_fintype Integrable.of_finite, smul_eq_mul]
  simp

private lemma setIntegral_uniformCount {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] [MeasurableSingletonClass Ω] (U : Set Ω) (f : Ω → ℝ) :
    ∫ ω in U, f ω ∂(((Fintype.card Ω : ℝ≥0∞)⁻¹) • (Measure.count : Measure Ω)) =
      (Fintype.card Ω : ℝ)⁻¹ * ∑ ω : Ω, U.indicator f ω := by
  rw [← integral_indicator (MeasurableSet.of_discrete), integral_uniformCount]

private lemma condExp_involution_half {Ω : Type*} [Fintype Ω] [Nonempty Ω] {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (hm : m ≤ mΩ) (A : Ω → Bool) (hA : Measurable A) (σ : Ω → Ω) (hσ_inv : Function.Involutive σ)
    (hσ_m : ∀ U, MeasurableSet[m] U → ∀ ω, σ ω ∈ U ↔ ω ∈ U)
    (hσ_A : ∀ ω, A (σ ω) = !A ω) (b : Bool) :
    (((Fintype.card Ω : ℝ≥0∞)⁻¹) • (Measure.count : Measure Ω))[
        (A ⁻¹' {b}).indicator (fun _ ↦ (1 : ℝ)) | m] =ᵐ[
        ((Fintype.card Ω : ℝ≥0∞)⁻¹) • (Measure.count : Measure Ω)]
      fun _ ↦ (1 / 2 : ℝ) := by
  let μ : Measure Ω := ((Fintype.card Ω : ℝ≥0∞)⁻¹) • Measure.count
  have : IsProbabilityMeasure μ := uniformCount_isProb
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm
    ((integrable_const (1 : ℝ)).indicator (hA (measurableSet_singleton b)))
    (fun _ _ _ ↦ (integrable_const _).integrableOn) (fun U hU _ ↦ ?_)
    stronglyMeasurable_const.aestronglyMeasurable).symm
  rw [setIntegral_uniformCount, setIntegral_uniformCount]
  congr 1
  have hsum_inv : (∑ ω : Ω, U.indicator ((A ⁻¹' {b}).indicator fun _ ↦ (1 : ℝ)) ω) =
      ∑ ω : Ω, U.indicator ((A ⁻¹' {b}).indicator fun _ ↦ (1 : ℝ)) (σ ω) :=
    Fintype.sum_equiv hσ_inv.toPerm _ _ fun ω ↦ by simp [hσ_inv ω]
  have hsum_inv' : (∑ ω : Ω, U.indicator ((A ⁻¹' {b}).indicator fun _ ↦ (1 : ℝ)) (σ ω)) =
      ∑ ω : Ω, U.indicator (fun x ↦ (A ⁻¹' {b}).indicator (fun _ ↦ (1 : ℝ)) (σ x)) ω := by
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases hω : ω ∈ U
    · simp [Set.indicator_of_mem, hω, (hσ_m U hU ω).mpr hω]
    · simp [Set.indicator_of_notMem, hω, mt (hσ_m U hU ω).mp hω]
  have hadd : (∑ ω : Ω, U.indicator ((A ⁻¹' {b}).indicator fun _ ↦ (1 : ℝ)) ω) +
      (∑ ω : Ω, U.indicator (fun x ↦ (A ⁻¹' {b}).indicator (fun _ ↦ (1 : ℝ)) (σ x)) ω) =
      ∑ ω : Ω, U.indicator (fun _ ↦ (1 : ℝ)) ω := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases hω : ω ∈ U
    · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω, Set.indicator_of_mem hω]
      cases hAω : A ω <;> cases b <;> simp [hσ_A, hAω]
    · simp [Set.indicator_of_notMem hω]
  have hhalf : ∑ ω : Ω, U.indicator (fun _ ↦ (1 / 2 : ℝ)) ω =
      (1 / 2 : ℝ) * ∑ ω : Ω, U.indicator (fun _ ↦ (1 : ℝ)) ω := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases hω : ω ∈ U <;> simp [hω]
  linarith

/-- Non-degenerate 2-stage binary-action DTR witness on `Bool × Bool × Bool` satisfying sequential
ignorability, bounded outcomes, overlap with `η = 1/2`, a state-dependent policy `π`, strictly
nonzero welfare, and exact oracle AIPW unbiasedness. -/
theorem exists_dtrIdentification_witness :
    ∃ (M : DtrProcess (T := 2) (fun _ ↦ Bool) (fun _ ↦ Bool) (Bool × Bool × Bool))
      (π : PolicySeq (T := 2) (fun _ ↦ Bool) (fun _ ↦ Bool)),
      M.IsSequentialIgnorable ∧
      IsBoundedOutcome M 2 ∧
      PolicyMeasurable π ∧
      HasPolicyOverlap M π (1 / 2) ∧
      (∃ h₁ h₂, π 0 h₁ ≠ π 0 h₂) ∧
      M.welfare π ≠ 0 ∧
      ∫ ω, M.oracleAIPWScore π 0 ω ∂M.P = M.welfare π := by
  let Ω := Bool × Bool × Bool
  let P : Measure Ω := ((Fintype.card Ω : ℝ≥0∞)⁻¹) • Measure.count
  have : IsProbabilityMeasure P := uniformCount_isProb
  let M : DtrProcess (T := 2) (fun _ ↦ Bool) (fun _ ↦ Bool) Ω := {
    P := P
    isProb := inferInstance
    obsAct := fun t ω ↦ if t.1 = 0 then ω.2.1 else ω.2.2
    obsState := fun t ω ↦ if t.1 = 0 then ω.1 else xor ω.1 ω.2.1
    obsOutcome := fun t ω ↦ if t.1 = 0 then (if ω.2.1 = ω.1 then 2 else 0)
      else (if ω.2.2 = xor ω.1 ω.2.1 then 1 else 0)
    potState := fun t a ω ↦ if ht : t.1 = 0 then ω.1 else xor ω.1 (a ⟨0, by omega⟩)
    potOutcome := fun t a ω ↦ if ht : t.1 = 0 then (if a ⟨0, by omega⟩ = ω.1 then 2 else 0)
      else (if a ⟨1, by omega⟩ = xor ω.1 (a ⟨0, by omega⟩) then 1 else 0)
    measurable_obsAct := fun _ ↦ measurable_of_finite _
    measurable_obsState := fun _ ↦ measurable_of_finite _
    measurable_obsOutcome := fun _ ↦ measurable_of_finite _
    measurable_potState := fun _ _ ↦ measurable_of_finite _
    measurable_potOutcome := fun _ _ ↦ measurable_of_finite _
    consistency_state := fun t ω ↦ by fin_cases t <;> rfl
    consistency_outcome := fun t ω ↦ by fin_cases t <;> rfl
  }
  let π : PolicySeq (T := 2) (fun _ ↦ Bool) (fun _ ↦ Bool) := fun t h ↦ h.2 ⟨t, le_rfl⟩
  have hSI : M.IsSequentialIgnorable := by
    rw [DtrProcess.isSequentialIgnorable_iff]; intro t a
    refine condIndep_of_le_left (M.mHist_le t) (M.measurable_obsAct t).comap_le ?_
    have hfst : Measurable[M.mHist t] (fun ω : Ω ↦ ω.1) := by
      have h0 : (fun ω : Ω ↦ ω.1) = fun ω ↦ (M.obsHist 0 ω).2 ⟨0, le_rfl⟩ := by
        ext ω; simp [M]
      rw [h0]
      exact ((measurable_pi_apply _).comp (measurable_snd.comp
        (M.mHist_obsHist_measurable 0))).mono (M.mHist_mono (Fin.zero_le t)) le_rfl
    rw [M.mFuturePath_def]
    refine sup_le (iSup_le fun s ↦ measurable_iff_comap_le.mp ?_)
      (iSup_le fun w ↦ measurable_iff_comap_le.mp ?_)
    · have hfac : M.potOutcome s.1 (restrictActPrefix (Nat.succ_le_of_lt s.1.2) a) =
          (fun b : Bool ↦ if hs : s.1.1 = 0 then
            (if restrictActPrefix (Nat.succ_le_of_lt s.1.2) a ⟨0, by omega⟩ = b then (2 : ℝ) else 0)
            else (if restrictActPrefix (Nat.succ_le_of_lt s.1.2) a ⟨1, by omega⟩ =
              xor b (restrictActPrefix (Nat.succ_le_of_lt s.1.2) a ⟨0, by omega⟩) then 1 else 0)) ∘
            (fun ω : Ω ↦ ω.1) := by ext ω; rfl
      rw [hfac]; exact (measurable_of_finite _).comp hfst
    · have hfac : M.potState w.1 (restrictActPrefix w.1.2.le a) =
          (fun b : Bool ↦ if hw : w.1.1 = 0 then b
            else xor b (restrictActPrefix w.1.2.le a ⟨0, by omega⟩)) ∘ (fun ω : Ω ↦ ω.1) := by
        ext ω; rfl
      rw [hfac]; exact (measurable_of_finite _).comp hfst
  have hB : IsBoundedOutcome M 2 := isBoundedOutcome_iff.mpr ⟨by norm_num, fun t a ↦
    ae_of_all _ fun ω ↦ by
      fin_cases t <;> dsimp only [M] <;> split_ifs <;> norm_num⟩
  have hπ : PolicyMeasurable π := policyMeasurable_iff.mpr fun _ ↦ measurable_of_finite _
  have hOv : HasPolicyOverlap M π (1 / 2) := by
    rw [hasPolicyOverlap_iff]; refine ⟨by norm_num, fun t ↦ ?_⟩
    have hprop : ∀ b : Bool, ∀ᵐ ω ∂M.P, M.propensity t (M.obsHist t ω) b = 1 / 2 := by
      intro b
      fin_cases t
      · let σ : Ω → Ω := fun ω ↦ (ω.1, !ω.2.1, ω.2.2)
        have hσ_hist : ∀ ω, M.obsHist 0 (σ ω) = M.obsHist 0 ω := fun ω ↦ by
          refine Prod.ext (funext fun s ↦ absurd s.2 (Nat.not_lt_zero _)) (funext fun s ↦ ?_)
          have hs0 : s.1 = 0 := Fin.ext (Nat.eq_zero_of_le_zero s.2)
          simp [hs0, M, σ]
        have hce := condExp_involution_half (m := M.mHist 0) (M.mHist_le 0) (M.obsAct 0)
          (M.measurable_obsAct 0) σ (fun ⟨x, a, c⟩ ↦ by simp [σ])
          (fun U hU ω ↦ by
            rw [M.mHist_def] at hU; obtain ⟨V, _, rfl⟩ := hU
            simp [Set.mem_preimage, hσ_hist]) (fun _ ↦ rfl) b
        exact (M.propensity_ae_eq_condExp 0 b).trans hce
      · let σ : Ω → Ω := fun ω ↦ (ω.1, ω.2.1, !ω.2.2)
        have hσ_hist : ∀ ω, M.obsHist 1 (σ ω) = M.obsHist 1 ω := fun ω ↦ by
          refine Prod.ext (funext fun s ↦ ?_) (funext fun s ↦ ?_)
          · have hs0 : s.1 = 0 := Fin.ext (Nat.lt_one_iff.mp s.2)
            simp [hs0, M, σ]
          · simp only [M.obsHist_snd, M.obsStatePrefix_apply]
            have : s.1 = 0 ∨ s.1 = 1 := by omega
            rcases this with hs | hs <;> simp [hs, M, σ]
        have hce := condExp_involution_half (m := M.mHist 1) (M.mHist_le 1) (M.obsAct 1)
          (M.measurable_obsAct 1) σ (fun ⟨x, a, c⟩ ↦ by simp [σ])
          (fun U hU ω ↦ by
            rw [M.mHist_def] at hU; obtain ⟨V, _, rfl⟩ := hU
            simp [Set.mem_preimage, hσ_hist]) (fun _ ↦ rfl) b
        exact (M.propensity_ae_eq_condExp 1 b).trans hce
    filter_upwards [ae_all_iff.mpr hprop] with ω hω
    exact (hω (π t (M.obsHist t ω))).ge
  have hpi_nontriv : ∃ h₁ h₂, π 0 h₁ ≠ π 0 h₂ :=
    ⟨(fun s ↦ absurd s.2 (Nat.not_lt_zero _), fun _ ↦ false),
      (fun s ↦ absurd s.2 (Nat.not_lt_zero _), fun _ ↦ true), by simp [π]⟩
  have hwelf : M.welfare π ≠ 0 := by
    rw [M.welfare_def]
    have hnonneg : ∀ t : Fin 2, ∀ a : ActPrefix (fun _ : Fin 2 ↦ Bool) (t.1 + 1),
        0 ≤ ∫ ω, M.potOutcome t a ω * (∏ s : {s : Fin 2 // s ≤ t},
          if π s.1 (M.potHist s.1 (restrictActPrefix (Nat.le_succ_of_le s.2) a) ω) =
            a ⟨s.1, Nat.lt_succ_of_le s.2⟩ then (1 : ℝ) else 0) ∂M.P := fun t a ↦
      integral_nonneg fun ω ↦ mul_nonneg
        (by fin_cases t <;> dsimp only [M] <;> split_ifs <;> norm_num)
        (Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> norm_num)
    have hpos_term : 0 < ∑ a : ActPrefix (fun _ : Fin 2 ↦ Bool) (0 + 1),
        ∫ ω, M.potOutcome 0 a ω * (∏ s : {s : Fin 2 // s ≤ 0},
          if π s.1 (M.potHist s.1 (restrictActPrefix (Nat.le_succ_of_le s.2) a) ω) =
            a ⟨s.1, Nat.lt_succ_of_le s.2⟩ then (1 : ℝ) else 0) ∂M.P := by
      let a₀ : ActPrefix (fun _ : Fin 2 ↦ Bool) 1 := fun _ ↦ true
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun a _ ↦ hnonneg 0 a) (Finset.mem_univ a₀))
      rw [show M.P = ((Fintype.card Ω : ℝ≥0∞)⁻¹) • Measure.count from rfl, integral_uniformCount]
      refine mul_pos (by norm_num [Ω]) ?_
      refine lt_of_lt_of_le (b := (2 : ℝ)) (by norm_num) ?_
      refine le_trans ?_ (Finset.single_le_sum (f := fun ω : Ω ↦ M.potOutcome 0 a₀ ω *
          ∏ s : {s : Fin 2 // s ≤ 0},
            if π s.1 (M.potHist s.1 (restrictActPrefix (Nat.le_succ_of_le s.2) a₀) ω) =
              a₀ ⟨s.1, Nat.lt_succ_of_le s.2⟩ then (1 : ℝ) else 0)
        (fun ω _ ↦ mul_nonneg (by dsimp only [M]; split_ifs <;> norm_num)
          (Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> norm_num))
        (Finset.mem_univ (true, true, true)))
      have hprod1 : (∏ s : {s : Fin 2 // s ≤ 0},
          if π s.1 (M.potHist s.1 (restrictActPrefix (Nat.le_succ_of_le s.2) a₀) (true, true, true))
            = a₀ ⟨s.1, Nat.lt_succ_of_le s.2⟩ then (1 : ℝ) else 0) = 1 := by
        refine Finset.prod_eq_one fun s _ ↦ ?_
        have hs0 : s.1 = 0 := Fin.ext (Nat.eq_zero_of_le_zero s.2)
        simp [hs0, π, M, a₀]
      rw [hprod1, mul_one]; simp [M, a₀]
    let stageVal : Fin 2 → ℝ := fun t ↦ ∑ a : ActPrefix (fun _ : Fin 2 ↦ Bool) (t.1 + 1),
      ∫ ω, M.potOutcome t a ω * (∏ s : {s : Fin 2 // s ≤ t},
        if π s.1 (M.potHist s.1 (restrictActPrefix (Nat.le_succ_of_le s.2) a) ω) =
          a ⟨s.1, Nat.lt_succ_of_le s.2⟩ then (1 : ℝ) else 0) ∂M.P
    have htotal : 0 < ∑ t : Fin 2, stageVal t :=
      lt_of_lt_of_le hpos_term (Finset.single_le_sum (f := stageVal)
        (fun t _ ↦ Finset.sum_nonneg fun a _ ↦ hnonneg t a) (Finset.mem_univ 0))
    exact htotal.ne'
  exact ⟨M, π, hSI, hB, hπ, hOv, hpi_nontriv, hwelf,
    M.integral_oracleAIPWScore_zero_eq_welfare hSI hB hπ hOv⟩

/-- Confounded 1-stage binary-action DTR witness on `Fin 4` showing that without sequential
ignorability (even under uniform overlap and bounded outcomes), integrating the Q-function fails to
identify `M.welfare π`. -/
theorem exists_confounded_dtr_nonidentification :
    ∃ (M : DtrProcess (T := 1) (fun _ ↦ Bool) (fun _ ↦ Unit) (Fin 4))
      (π : PolicySeq (T := 1) (fun _ ↦ Bool) (fun _ ↦ Unit)),
      IsBoundedOutcome M 1 ∧
      PolicyMeasurable π ∧
      HasPolicyOverlap M π (1 / 4) ∧
      ¬ M.IsSequentialIgnorable ∧
      ∫ ω, M.qFunc π 0 (M.obsHist 0 ω) (π 0 (M.obsHist 0 ω)) ∂M.P ≠ M.welfare π := by
  let P : Measure (Fin 4) := ((Fintype.card (Fin 4) : ℝ≥0∞)⁻¹) • Measure.count
  have : IsProbabilityMeasure P := uniformCount_isProb
  let M : DtrProcess (T := 1) (fun _ ↦ Bool) (fun _ ↦ Unit) (Fin 4) := {
    P := P
    isProb := inferInstance
    obsAct := fun _ ω ↦ decide (ω = 3)
    obsState := fun _ _ ↦ ()
    obsOutcome := fun _ ω ↦ if 2 ≤ ω.1 then 1 else 0
    potState := fun _ _ _ ↦ ()
    potOutcome := fun _ _ ω ↦ if 2 ≤ ω.1 then 1 else 0
    measurable_obsAct := fun _ ↦ measurable_of_finite _
    measurable_obsState := fun _ ↦ measurable_of_finite _
    measurable_obsOutcome := fun _ ↦ measurable_of_finite _
    measurable_potState := fun _ _ ↦ measurable_of_finite _
    measurable_potOutcome := fun _ _ ↦ measurable_of_finite _
    consistency_state := fun _ _ ↦ rfl
    consistency_outcome := fun _ _ ↦ rfl
  }
  let π : PolicySeq (T := 1) (fun _ ↦ Bool) (fun _ ↦ Unit) := fun _ _ ↦ true
  have hm0 : M.mHist 0 = ⊥ := by
    rw [M.mHist_def]
    have hconst : M.obsHist 0 = fun _ ↦ M.obsHist 0 0 := funext fun ω ↦
      Prod.ext (funext fun s ↦ absurd s.2 (Nat.not_lt_zero _)) (funext fun _ ↦ rfl)
    rw [hconst]; exact MeasurableSpace.comap_const _
  have hce_bot : ∀ f : Fin 4 → ℝ, M.P[f | M.mHist 0] = fun _ ↦ ∫ ω, f ω ∂M.P := fun f ↦ by
    rw [hm0, condExp_bot' (μ := M.P) f]
    ext ω; simp
  have hprop_true : ∀ᵐ ω ∂M.P, M.propensity 0 (M.obsHist 0 ω) true = 1 / 4 := by
    filter_upwards [M.propensity_ae_eq_condExp 0 true] with ω hω
    rw [hω, hce_bot, show M.P = P from rfl, integral_uniformCount]
    simp [Fin.sum_univ_four, M]
  have hB : IsBoundedOutcome M 1 := isBoundedOutcome_iff.mpr ⟨by norm_num, fun _ _ ↦
    ae_of_all _ fun ω ↦ by dsimp only [M]; split_ifs <;> norm_num⟩
  have hπ : PolicyMeasurable π := policyMeasurable_iff.mpr fun _ ↦ measurable_of_finite _
  have hOv : HasPolicyOverlap M π (1 / 4) := hasPolicyOverlap_iff.mpr ⟨by norm_num, fun t ↦ by
    have ht0 : t = 0 := Fin.eq_zero t
    subst ht0; exact hprop_true.mono fun ω hω ↦ hω.ge⟩
  have hq_val : ∫ ω, M.qFunc π 0 (M.obsHist 0 ω) (π 0 (M.obsHist 0 ω)) ∂M.P = 1 := by
    have hq_ae : (fun ω ↦ M.qFunc π 0 (M.obsHist 0 ω) (π 0 (M.obsHist 0 ω))) =ᵐ[M.P]
        fun _ ↦ (1 : ℝ) := hprop_true.mono fun ω hω ↦ by
      dsimp only
      rw [M.qFunc_last π (by omega), M.armCondExp_def, M.histCondExp_obsHist, hce_bot]
      change (∫ ω', (if M.obsAct 0 ω' = true then M.obsOutcome 0 ω' else 0) ∂M.P) /
        M.propensity 0 (M.obsHist 0 ω) true = 1
      rw [hω, show M.P = P from rfl, integral_uniformCount]
      simp [M]
    rw [integral_congr_ae hq_ae, integral_const, probReal_univ, one_smul]
  have hwelf_val : M.welfare π = 1 / 2 := by
    rw [M.welfare_def, Fin.sum_univ_one]
    let aT : ActPrefix (fun _ : Fin 1 ↦ Bool) 1 := fun _ ↦ true
    change ∑ a ∈ (Finset.univ : Finset (ActPrefix (fun _ : Fin 1 ↦ Bool) 1)), _ = _
    rw [Finset.sum_eq_single aT]
    · have hprod : ∀ ω : Fin 4, (∏ s : {s : Fin 1 // s ≤ 0},
          if π s.1 (M.potHist s.1 (restrictActPrefix (Nat.le_succ_of_le s.2) aT) ω) =
            aT ⟨s.1, Nat.lt_succ_of_le s.2⟩ then (1 : ℝ) else 0) = 1 := fun ω ↦
        Finset.prod_eq_one fun _ _ ↦ by simp [π, aT]
      simp_rw [hprod, mul_one]
      rw [show M.P = P from rfl, integral_uniformCount, Fin.sum_univ_four]
      dsimp only [M]; norm_num
    · intro a _ hne
      have haF : a ⟨0, Nat.zero_lt_one⟩ = false := by
        cases h : a ⟨0, Nat.zero_lt_one⟩
        · rfl
        · exfalso; apply hne; ext ⟨s, hs⟩
          have hs0 : s = 0 := Fin.eq_zero s
          subst hs0; simpa [aT] using h
      have hprod0 : ∀ ω : Fin 4, (∏ s : {s : Fin 1 // s ≤ 0},
          if π s.1 (M.potHist s.1 (restrictActPrefix (Nat.le_succ_of_le s.2) a) ω) =
            a ⟨s.1, Nat.lt_succ_of_le s.2⟩ then (1 : ℝ) else 0) = 0 := fun ω ↦
        Finset.prod_eq_zero (Finset.mem_univ (⟨0, le_rfl⟩ : {s : Fin 1 // s ≤ 0}))
          (by simp [π, haF])
      simp [hprod0]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hne : ∫ ω, M.qFunc π 0 (M.obsHist 0 ω) (π 0 (M.obsHist 0 ω)) ∂M.P ≠ M.welfare π := by
    rw [hq_val, hwelf_val]; norm_num
  have hnotSI : ¬ M.IsSequentialIgnorable := fun hSI ↦
    hne (M.integral_qFunc_zero_eq_welfare hSI hB hπ hOv.ae_propensity_pos)
  exact ⟨M, π, hB, hπ, hOv, hnotSI, hne⟩

end Witnesses

end ProbabilityTheory
