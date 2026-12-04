/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Entropy.DistributedTesting.SteinRegime
public import PaperLib.InformationTheory.Entropy.Shannon

import PaperLib.InformationTheory.Entropy.DistributedTesting.Converse
import PaperLib.InformationTheory.Entropy.DistributedTesting.Typicality

/-!
# Single-Letter Full-Entropy Stein-Regime Achievability

Single-letter achievability theorems connecting the operational Stein-regime quantities
(`maxExponent`, `criticalRate`) of
`PaperLib.InformationTheory.Entropy.DistributedTesting.SteinRegime`
with Kullback–Leibler divergence when the communication rate meets or exceeds the marginal source
entropy, proved unconditionally under standard Lean axioms:

- `PaperLib.InformationTheory.klDiv_le_maxExponent_of_entropy_le`: $D(P \Vert Q) \le E(R)$
  whenever $H_P(X) \le R$.
- `PaperLib.InformationTheory.maxExponent_eq_klDiv_of_entropy_le`: $E(R) = D(P \Vert Q)$
  whenever $H_P(X) \le R$.
- `PaperLib.InformationTheory.criticalRate_le_entropy`: $R_{\mathrm{crit}}(P, Q) \le H_P(X)$.
- `PaperLib.InformationTheory.criticalRate_le_log_card`:
  $R_{\mathrm{crit}}(P, Q) \le \log |\mathcal{X}|$.

## Main results

- `PaperLib.InformationTheory.klDiv_le_maxExponent_of_entropy_le`: full-entropy Stein-regime
  achievability lower bound $D(P \Vert Q) \le E(R)$.
- `PaperLib.InformationTheory.maxExponent_eq_klDiv_of_entropy_le`: exact full-entropy Stein-regime
  exponent identity $E(R) = D(P \Vert Q)$.
- `PaperLib.InformationTheory.criticalRate_le_entropy`: critical-rate marginal entropy bound
  $R_{\mathrm{crit}}(P, Q) \le H_P(X)$.
- `PaperLib.InformationTheory.criticalRate_le_log_card`: critical-rate alphabet cardinality bound
  $R_{\mathrm{crit}}(P, Q) \le \log |X|$.

## References

* R. Ahlswede and I. Csiszár, *Hypothesis testing with communication constraints*, IEEE
  Transactions on Information Theory **32** (1986), no. 4, 533–542.
* I. Csiszár and J. Körner, *Information Theory: Coding Theorems for Discrete Memoryless Systems*,
  2nd ed., Cambridge University Press, 2011, Ch. 12–13, ISBN 978-0-521-19681-9.
* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley-Interscience, 2006,
  Ch. 11 (§11.8), ISBN 978-0-471-24195-9.

## Tags

distributed hypothesis testing, Stein regime, Kullback-Leibler divergence, Shannon entropy,
critical rate, method of types
-/

public section

noncomputable section

open scoped BigOperators ENNReal
open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open InformationTheory

namespace PaperLib.InformationTheory

section Helpers

private lemma iidBlockPMF_sum_eq_pi_toReal {X Y : Type*} [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (P : PMF (X × Y)) (n : ℕ) (S : Set (Fin n → X × Y)) [DecidablePred (· ∈ S)] :
    (∑ xy : (Fin n → X) × (Fin n → Y),
      if (fun i ↦ (xy.1 i, xy.2 i)) ∈ S then (iidBlockPMF P n xy).toReal else 0) =
      ((Measure.pi fun _ : Fin n ↦ P.toMeasure) S).toReal := by
  classical
  let e : (Fin n → X × Y) ≃ (Fin n → X) × (Fin n → Y) :=
    Equiv.arrowProdEquivProdArrow (Fin n) (fun _ ↦ X) (fun _ ↦ Y)
  let T : Finset (Fin n → X × Y) := Finset.univ.filter (· ∈ S)
  have hS : S = (T : Set (Fin n → X × Y)) := by ext z; simp [T]
  let μ := Measure.pi fun _ : Fin n ↦ P.toMeasure
  have hmeas : (μ (T : Set (Fin n → X × Y))).toReal = ∑ z ∈ T, (μ {z}).toReal := by
    rw [← sum_measure_singleton]
    exact ENNReal.toReal_sum fun z _ ↦ measure_ne_top μ {z}
  have hiff : ∀ xy : (Fin n → X) × (Fin n → Y),
      ((fun i ↦ (xy.1 i, xy.2 i)) ∈ S) ↔ (fun i ↦ (xy.1 i, xy.2 i)) ∈ T := fun xy ↦ by
    simp [T]
  simp_rw [hiff]
  rw [hS, hmeas, Finset.sum_filter, ← e.sum_comp]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have hz_mem : (fun i ↦ ((e z).1 i, (e z).2 i)) ∈ T ↔ z ∈ T := by
    simp [e]
  have hz_S : z ∈ S ↔ z ∈ T := by simp [T]
  by_cases hz : z ∈ T
  · rw [ite_eq_left (hz_mem.mpr hz), ite_eq_left (hz_S.mpr hz), iidBlockPMF_apply]
    simp only [μ, Measure.pi_singleton, ENNReal.toReal_prod,
      P.toMeasure_apply_singleton _ (measurableSet_singleton _), e,
      Equiv.arrowProdEquivProdArrow_apply]
  · rw [ite_eq_right (fun h ↦ hz (hz_mem.mp h)), ite_eq_right (fun h ↦ hz (hz_S.mp h))]

private lemma toReal_pi_preimage_le {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (P : PMF α) (n : ℕ) (Γ : Set (ProbabilityMeasure α)) {L : ℝ} (hL0 : 0 ≤ L)
    (hsan : ∀ σ ∈ Γ, ENNReal.ofReal L ≤ sanovRate (pmfToProb P) σ) :
    ((Measure.pi fun _ : Fin (n + 1) ↦ P.toMeasure)
      {z : Fin (n + 1) → α | empiricalMeasureOfFintype z ∈ Γ}).toReal ≤
      ((n + 2 : ℝ) ^ Fintype.card α) * Real.exp (-((n + 1 : ℝ)) * L) := by
  let μ := pmfToProb P
  have hpi := pi_preimage_empiricalMeasure_le μ n Γ
  have hinf_le : ENNReal.ofReal L ≤ sInf (sanovRate μ '' Γ) :=
    le_sInf fun r ⟨σ, hσ, hr⟩ ↦ hr ▸ hsan σ hσ
  have hbound :
      ((n + 2 : ℝ≥0∞) ^ Fintype.card α) *
        EReal.exp (-((n + 1 : ℝ) : EReal) * ((sInf (sanovRate μ '' Γ) : ℝ≥0∞) : EReal)) ≤
      ENNReal.ofReal (((n + 2 : ℝ) ^ Fintype.card α) * Real.exp (-((n + 1 : ℝ)) * L)) := by
    have hexp_le :
        EReal.exp (-((n + 1 : ℝ) : EReal) * ((sInf (sanovRate μ '' Γ) : ℝ≥0∞) : EReal)) ≤
          ENNReal.ofReal (Real.exp (-((n + 1 : ℝ)) * L)) := by
      rw [← EReal.exp_coe]
      refine EReal.exp_monotone ?_
      rw [mul_comm (-((n + 1 : ℝ) : EReal)), mul_comm (-((n + 1 : ℝ)))]
      have h1 : ((ENNReal.ofReal L : ℝ≥0∞) : EReal) ≤
          ((sInf (sanovRate μ '' Γ) : ℝ≥0∞) : EReal) :=
        EReal.coe_ennreal_le_coe_ennreal_iff.mpr hinf_le
      have h2 : ((L : ℝ) : EReal) = ((ENNReal.ofReal L : ℝ≥0∞) : EReal) := by
        rw [EReal.coe_ennreal_ofReal, max_eq_left hL0]
      have h3 : ((L * -((n + 1 : ℝ)) : ℝ) : EReal) =
          ((L : ℝ) : EReal) * (-((n + 1 : ℝ) : EReal)) := by
        rw [← EReal.coe_neg, ← EReal.coe_mul]
      rw [h3, h2]
      exact EReal.mul_le_mul_of_nonpos_right h1
        (by rw [← EReal.coe_neg]; exact EReal.coe_le_coe_iff.mpr (by linarith))
    have hpow_eq : ((n + 2 : ℝ≥0∞) ^ Fintype.card α) =
        ENNReal.ofReal ((n + 2 : ℝ) ^ Fintype.card α) := by
      rw [ENNReal.ofReal_pow (by positivity),
        ENNReal.ofReal_add (Nat.cast_nonneg n) (by norm_num),
        ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
    rw [hpow_eq, ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul_of_nonneg_left hexp_le bot_le
  have htot := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hpi.trans hbound)
  rwa [ENNReal.toReal_ofReal (by positivity)] at htot

private lemma tendsto_log_add_two_div_add_one :
    Filter.Tendsto (fun n : ℕ ↦ Real.log (n + 2 : ℝ) / (n + 1 : ℝ)) Filter.atTop (nhds 0) := by
  have hlog : Filter.Tendsto (fun n : ℕ ↦ Real.log (n + 2 : ℝ) / (n + 2 : ℝ))
      Filter.atTop (nhds 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
    simpa [Function.comp_def] using h
  have hrat : Filter.Tendsto (fun n : ℕ ↦ (n + 2 : ℝ) / (n + 1 : ℝ)) Filter.atTop (nhds 1) := by
    have heq : ∀ n : ℕ, (n + 2 : ℝ) / (n + 1 : ℝ) = 1 + 1 / (n + 1 : ℝ) := fun n ↦ by
      have : (n + 1 : ℝ) ≠ 0 := by positivity
      field_simp; ring
    simp_rw [heq]
    simpa [one_div] using (tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have heq : ∀ n : ℕ, Real.log (n + 2 : ℝ) / (n + 1 : ℝ) =
      (Real.log (n + 2 : ℝ) / (n + 2 : ℝ)) * ((n + 2 : ℝ) / (n + 1 : ℝ)) := fun n ↦ by
    have h1' : (n + 1 : ℝ) ≠ 0 := by positivity
    have h2' : (n + 2 : ℝ) ≠ 0 := by positivity
    field_simp
  simp_rw [heq]
  simpa using hlog.mul hrat

private lemma exists_divergence_gap_typical {X Y : Type*} [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (P Q : PMF (X × Y)) {E : ℝ}
    (ha : ENNReal.ofReal E < klDiv P.toMeasure Q.toMeasure) :
    ∃ L : ℝ, E < L ∧ ∃ k₁ : ℕ,
      ∀ w ∈ simplexSet (X × Y) ∩ vecTypicalSet (probToVec (pmfToProb P)) (1 / (k₁ + 1 : ℝ)) ∩
        {w : X × Y → ℝ | ∀ z, probToVec (pmfToProb Q) z = 0 → w z = 0},
        L < discreteKLDiv w (probToVec (pmfToProb Q)) := by
  classical
  let μP := pmfToProb P
  let μQ := pmfToProb Q
  let p : X × Y → ℝ := probToVec μP
  let q : X × Y → ℝ := probToVec μQ
  let F : ℕ → Set (X × Y → ℝ) := fun k ↦
    simplexSet (X × Y) ∩ vecTypicalSet p (1 / (k + 1 : ℝ)) ∩
      {w : X × Y → ℝ | ∀ z, q z = 0 → w z = 0}
  have hF_closed : ∀ k, IsClosed (F k) := fun k ↦ by
    refine ((isClosed_simplexSet (X × Y)).inter
      (isClosed_vecTypicalSet p (1 / (k + 1 : ℝ)))).inter ?_
    rw [show {w : X × Y → ℝ | ∀ z, q z = 0 → w z = 0} =
        ⋂ z : X × Y, {w : X × Y → ℝ | q z = 0 → w z = 0} by ext; simp]
    refine isClosed_iInter fun z ↦ ?_
    by_cases hqz : q z = 0
    · simp only [hqz, true_implies]
      exact isClosed_eq (continuous_apply z) continuous_const
    · simp only [hqz, false_implies, Set.ofPred_true, isClosed_univ]
  have hF_sub : ∀ k, F k ⊆ simplexSet (X × Y) := fun k ↦
    Set.inter_subset_left.trans Set.inter_subset_left
  have hF_anti : Antitone F := fun i j hij w ⟨⟨h1, h2⟩, h3⟩ ↦
    ⟨⟨h1, fun z ↦ (h2.1 z).trans (by gcongr), h2.2⟩, h3⟩
  have hF_iInter : ⋂ k, F k = {w : X × Y → ℝ | w = p ∧ ∀ z, q z = 0 → w z = 0} := by
    ext w
    simp only [F, Set.mem_iInter, Set.mem_inter_iff, Set.mem_ofPred_eq]
    refine ⟨fun hw ↦ ⟨funext fun z ↦ ?_, (hw 0).2⟩, ?_⟩
    · refine eq_of_abs_sub_le_all fun ε hε ↦ ?_
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      exact ((hw k).1.2.1 z).trans hk.le
    · rintro ⟨rfl, hsupp⟩ k
      exact ⟨⟨probToVec_mem_simplexSet μP,
        fun z ↦ by simp only [sub_self, abs_zero, one_div, inv_nonneg]; positivity,
        fun z hz ↦ by simp [hz]⟩, hsupp⟩
  let L : ℝ := if klDiv P.toMeasure Q.toMeasure = ∞ then E + 1
    else (E + (klDiv P.toMeasure Q.toMeasure).toReal) / 2
  have hEL : E < L := by
    dsimp only [L]
    split_ifs with htop
    · linarith
    · have hlt : E < (klDiv P.toMeasure Q.toMeasure).toReal := by
        by_contra hle; push Not at hle
        have hle' : klDiv P.toMeasure Q.toMeasure ≤ ENNReal.ofReal E := by
          rw [← ENNReal.ofReal_toReal htop]
          exact ENNReal.ofReal_le_ofReal hle
        exact ha.not_ge hle'
      linarith
  have h_sep : ∃ k₁ : ℕ, ∀ w ∈ F k₁, L < discreteKLDiv w q := by
    refine exists_forall_lt_of_iInter q F hF_closed hF_sub (fun _ _ hw ↦ hw.2) hF_anti (L := L) ?_
    rw [hF_iInter]
    rintro w ⟨rfl, hsupp⟩
    have hkl_eq : klDiv P.toMeasure Q.toMeasure = ENNReal.ofReal (discreteKLDiv p q) := by
      have h1 : P.toMeasure =
          (probOfVec p (probToVec_nonneg μP) (probToVec_sum_eq_one μP)).toMeasure :=
        (toMeasure_probOfVec_probToVec μP).symm
      have h2 : Q.toMeasure =
          (probOfVec q (probToVec_nonneg μQ) (probToVec_sum_eq_one μQ)).toMeasure :=
        (toMeasure_probOfVec_probToVec μQ).symm
      rw [h1, h2]
      exact klDiv_probOfVec_eq_discreteKLDiv p q (probToVec_nonneg μP) (probToVec_sum_eq_one μP)
        (probToVec_nonneg μQ) (probToVec_sum_eq_one μQ) hsupp
    have hne_top : klDiv P.toMeasure Q.toMeasure ≠ ∞ := by
      rw [hkl_eq]; exact ENNReal.ofReal_ne_top
    have hvec_nn : 0 ≤ discreteKLDiv p q :=
      discreteKLDiv_nonneg (probToVec_mem_simplexSet μP).1 (probToVec_mem_simplexSet μQ).1
        (probToVec_mem_simplexSet μP).2 (probToVec_mem_simplexSet μQ).2 hsupp
    have htoReal : (klDiv P.toMeasure Q.toMeasure).toReal = discreteKLDiv p q := by
      rw [hkl_eq, ENNReal.toReal_ofReal hvec_nn]
    have hL_eq : L = (E + discreteKLDiv p q) / 2 := by
      dsimp only [L]; rw [ite_eq_right hne_top, htoReal]
    have hE_lt : E < discreteKLDiv p q := by
      by_contra hle; push Not at hle
      exact ha.not_ge (by rw [hkl_eq]; exact ENNReal.ofReal_le_ofReal hle)
    rw [hL_eq]; linarith [hE_lt]
  exact ⟨L, hEL, h_sep⟩

private def fullEntropyTypicalX {X Y : Type*} [Fintype X] [Fintype Y] [MeasurableSpace X]
    (P : PMF (X × Y)) (δ : ℝ)
    [DecidablePred (· ∈ vecTypicalSet (probToVec (pmfToProb (P.map Prod.fst)))
      ((Fintype.card Y : ℝ) * δ))]
    (n : ℕ) : Finset (Fin (n + 1) → X) :=
  Finset.univ.filter fun x : Fin (n + 1) → X ↦
    probToVec (empiricalMeasureOfFintype x) ∈
      vecTypicalSet (probToVec (pmfToProb (P.map Prod.fst))) ((Fintype.card Y : ℝ) * δ)

private def fullEntropyTestSeq {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSpace Y] (P : PMF (X × Y)) (δ : ℝ)
    [DecidablePred (· ∈ vecTypicalSet (probToVec (pmfToProb (P.map Prod.fst)))
      ((Fintype.card Y : ℝ) * δ))]
    [DecidablePred (· ∈ vecTypicalSet (probToVec (pmfToProb P)) δ)] :
    DistributedTestSeq X Y where
  Msg
    | 0 => Unit
    | n + 1 => Option (Fin (fullEntropyTypicalX P δ n).card)
  instFintype
    | 0 => inferInstance
    | _ + 1 => inferInstance
  instNonempty
    | 0 => ⟨()⟩
    | _ + 1 => ⟨none⟩
  scheme
    | 0 => { encode := fun _ ↦ (), decode := fun _ _ ↦ true }
    | n + 1 =>
      { encode := fun x ↦
          if hx : x ∈ fullEntropyTypicalX P δ n then
            some ((fullEntropyTypicalX P δ n).equivFin ⟨x, hx⟩)
          else none
        decode := fun m y ↦ match m with
          | none => false
          | some idx =>
            let x := ((fullEntropyTypicalX P δ n).equivFin.symm idx).1
            decide (probToVec (empiricalMeasureOfFintype (fun i ↦ (x i, y i))) ∈
              vecTypicalSet (probToVec (pmfToProb P)) δ) }

private lemma fullEntropyTestSeq_rate_le {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
    [Nonempty X] [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y]
    (P : PMF (X × Y)) {δ ε R : ℝ}
    [DecidablePred (· ∈ vecTypicalSet (probToVec (pmfToProb (P.map Prod.fst)))
      ((Fintype.card Y : ℝ) * δ))]
    [DecidablePred (· ∈ vecTypicalSet (probToVec (pmfToProb P)) δ)]
    (hε : 0 < ε) (h_ent_lt : pmfShannonEntropyReal (P.map Prod.fst) + ε < R)
    (hH_bound : ∀ w ∈ simplexSet X ∩
      vecTypicalSet (probToVec (pmfToProb (P.map Prod.fst))) ((Fintype.card Y : ℝ) * δ),
      vecEntropy w ≤ pmfShannonEntropyReal (P.map Prod.fst) + ε) :
    ∀ᶠ n in Filter.atTop,
      Real.log (Fintype.card ((fullEntropyTestSeq P δ).Msg n)) / (n : ℝ) ≤ R := by
  classical
  let pX : X → ℝ := probToVec (pmfToProb (P.map Prod.fst))
  let GoodFin := fullEntropyTypicalX P δ
  let S := fullEntropyTestSeq P δ
  have hcard_ub : ∀ n : ℕ, (Fintype.card (S.Msg (n + 1)) : ℝ) ≤
      2 * ((n + 2 : ℝ) ^ Fintype.card X) *
        Real.exp ((n + 1 : ℝ) * (pmfShannonEntropyReal (P.map Prod.fst) + ε)) := by
    intro n
    have hmsg_eq : Fintype.card (S.Msg (n + 1)) = 1 + (GoodFin n).card := by
      simp only [S, fullEntropyTestSeq, GoodFin, Fintype.card_option, Fintype.card_fin]
      omega
    rw [hmsg_eq, Nat.cast_add, Nat.cast_one]
    have hcard1 := card_filter_vecTypicalSet_le n pX ((Fintype.card Y : ℝ) * δ)
      (pmfShannonEntropyReal (P.map Prod.fst) + ε) hH_bound
    have hncard : ((GoodFin n).card : ℝ) ≤
        ((n + 2 : ℝ) ^ Fintype.card X) *
          Real.exp ((n + 1 : ℝ) * (pmfShannonEntropyReal (P.map Prod.fst) + ε)) := by
      have h1 : ((GoodFin n : Set (Fin (n + 1) → X)).ncard : ℝ) = ((GoodFin n).card : ℝ) := by
        exact_mod_cast Set.ncard_coe_finset (GoodFin n)
      rw [← h1]
      convert hcard1 using 3
      ext x
      simp [GoodFin, fullEntropyTypicalX, pX]
    have hge1 : (1 : ℝ) ≤ ((n + 2 : ℝ) ^ Fintype.card X) *
        Real.exp ((n + 1 : ℝ) * (pmfShannonEntropyReal (P.map Prod.fst) + ε)) := by
      have hp1 : (1 : ℝ) ≤ (n + 2 : ℝ) ^ Fintype.card X := one_le_pow₀ (by linarith)
      have hp2 : (1 : ℝ) ≤
          Real.exp ((n + 1 : ℝ) * (pmfShannonEntropyReal (P.map Prod.fst) + ε)) :=
        Real.one_le_exp (mul_nonneg (by positivity)
          (add_nonneg (pmfShannonEntropyReal_nonneg _) hε.le))
      nlinarith
    linarith
  let U : ℕ → ℝ := fun n ↦
    (Real.log 2 + (Fintype.card X : ℝ) * Real.log (n + 2 : ℝ)) / (n + 1 : ℝ) +
      (pmfShannonEntropyReal (P.map Prod.fst) + ε)
  have hU_lim : Filter.Tendsto U Filter.atTop
      (nhds (pmfShannonEntropyReal (P.map Prod.fst) + ε)) := by
    have h1 : Filter.Tendsto (fun n : ℕ ↦ Real.log 2 / (n + 1 : ℝ))
        Filter.atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_const_nhds (x := Real.log 2)).mul
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have h2 : Filter.Tendsto
        (fun n : ℕ ↦ (Fintype.card X : ℝ) * (Real.log (n + 2 : ℝ) / (n + 1 : ℝ)))
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := (Fintype.card X : ℝ))).mul
        tendsto_log_add_two_div_add_one
    have hsum : Filter.Tendsto
        (fun n : ℕ ↦ Real.log 2 / (n + 1 : ℝ) +
          (Fintype.card X : ℝ) * (Real.log (n + 2 : ℝ) / (n + 1 : ℝ)) +
          (pmfShannonEntropyReal (P.map Prod.fst) + ε))
        Filter.atTop (nhds (pmfShannonEntropyReal (P.map Prod.fst) + ε)) := by
      simpa using (h1.add h2).add tendsto_const_nhds
    refine hsum.congr fun n ↦ ?_
    dsimp only [U]; ring
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hU_lim.eventually (ge_mem_nhds h_ent_lt))
  rw [eventually_atTop]
  refine ⟨N + 1, fun n hn ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
  have hm_rate : Real.log (Fintype.card (S.Msg (m + 1))) / (m + 1 : ℝ) ≤ U m := by
    have hpos_card : (0 : ℝ) < Fintype.card (S.Msg (m + 1)) := Nat.cast_pos.mpr Fintype.card_pos
    have hlog_le : Real.log (Fintype.card (S.Msg (m + 1))) ≤
        Real.log (2 * ((m + 2 : ℝ) ^ Fintype.card X) *
          Real.exp ((m + 1 : ℝ) * (pmfShannonEntropyReal (P.map Prod.fst) + ε))) :=
      Real.log_le_log hpos_card (hcard_ub m)
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_exp] at hlog_le
    have hm1_pos : (0 : ℝ) < m + 1 := by positivity
    rw [div_le_iff₀ hm1_pos]
    have hU_mul : U m * (m + 1 : ℝ) =
        Real.log 2 + (Fintype.card X : ℝ) * Real.log (m + 2 : ℝ) +
          (m + 1 : ℝ) * (pmfShannonEntropyReal (P.map Prod.fst) + ε) := by
      dsimp only [U]
      have := hm1_pos.ne'
      field_simp
    linarith
  have hle := hm_rate.trans (hN m (by omega))
  rw [Nat.cast_succ, Subsingleton.elim (S.instFintype (m + 1)) instFintypeOption]
  exact hle

private lemma fullEntropyTestSeq_typeI_tendsto_zero {X Y : Type*} [Fintype X] [DecidableEq X]
    [Fintype Y] [Nonempty X] [Nonempty Y] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (P : PMF (X × Y)) {δ : ℝ}
    [DecidablePred (· ∈ vecTypicalSet (probToVec (pmfToProb (P.map Prod.fst)))
      ((Fintype.card Y : ℝ) * δ))]
    [DecidablePred (· ∈ vecTypicalSet (probToVec (pmfToProb P)) δ)]
    (hδ : 0 < δ) :
    Filter.Tendsto
      (fun n : ℕ ↦ typeIErrorProb (iidBlockPMF P n) ((fullEntropyTestSeq P δ).scheme n))
      Filter.atTop (nhds 0) := by
  classical
  let p : X × Y → ℝ := probToVec (pmfToProb P)
  let pX : X → ℝ := probToVec (pmfToProb (P.map Prod.fst))
  let GoodFin := fullEntropyTypicalX P δ
  let S := fullEntropyTestSeq P δ
  have h1_ub : ∀ n : ℕ,
      typeIErrorProb (iidBlockPMF P (n + 1)) (S.scheme (n + 1)) ≤
        ((Measure.pi fun _ : Fin (n + 1) ↦ P.toMeasure)
          {z : Fin (n + 1) → X × Y |
            probToVec (empiricalMeasureOfFintype z) ∉ vecTypicalSet p δ}).toReal := by
    intro n
    rw [typeIErrorProb_eq_sum, ← iidBlockPMF_sum_eq_pi_toReal]
    refine Finset.sum_le_sum fun ⟨x, y⟩ _ ↦ ?_
    by_cases htyp :
        probToVec (empiricalMeasureOfFintype (fun i ↦ (x i, y i))) ∈ vecTypicalSet p δ
    · have hx_good : x ∈ GoodFin n := by
        simp only [GoodFin, fullEntropyTypicalX, Finset.mem_filter, Finset.mem_univ, true_and]
        have hp_eq : p = fun z ↦ (P z).toReal := funext (probToVec_pmfToProb P)
        have htyp' :
            probToVec (empiricalMeasureOfFintype (fun i ↦ (x i, y i))) ∈
              vecTypicalSet (fun z ↦ (P z).toReal) δ := by
          rwa [← hp_eq]
        have hfst := probToVec_fst_mem_vecTypicalSet P htyp'
        have heq : (fun a : X ↦
            ∑ b : Y, probToVec (empiricalMeasureOfFintype (fun i ↦ (x i, y i))) (a, b)) =
            probToVec (empiricalMeasureOfFintype x) :=
          funext (probToVec_empiricalMeasureOfFintype_fst x y)
        have hpX_eq : pX = fun a ↦ ((P.map Prod.fst) a).toReal :=
          funext (probToVec_pmfToProb (P.map Prod.fst))
        rw [heq, ← hpX_eq] at hfst
        exact hfst
      have hdec : (S.scheme (n + 1)).decode ((S.scheme (n + 1)).encode x) y = true := by
        simp [S, fullEntropyTestSeq, GoodFin, hx_good, htyp, p]
      simp only [hdec, Bool.true_eq_false, ↓reduceIte]
      split_ifs <;> first | exact le_rfl | exact ENNReal.toReal_nonneg
    · have hmem : (fun i ↦ ((x, y).1 i, (x, y).2 i)) ∈
          {z | probToVec (empiricalMeasureOfFintype z) ∉ vecTypicalSet p δ} := htyp
      rw [ite_eq_left hmem]
      split_ifs <;> first | exact le_rfl | exact ENNReal.toReal_nonneg
  have hlim_shift : Filter.Tendsto
      (fun n : ℕ ↦ typeIErrorProb (iidBlockPMF P (n + 1)) (S.scheme (n + 1)))
      Filter.atTop (nhds 0) :=
    squeeze_zero (fun _ ↦ typeIErrorProb_nonneg _ _) h1_ub
      (pi_not_vecTypicalSet_tendsto_zero P hδ)
  exact (tendsto_add_atTop_iff_nat 1).mp hlim_shift

private lemma fullEntropyTestSeq_typeII_exponent_ge {X Y : Type*} [Fintype X] [DecidableEq X]
    [Fintype Y] [Nonempty X] [Nonempty Y] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (P Q : PMF (X × Y)) {E L δ : ℝ} {k₁ : ℕ}
    [DecidablePred (· ∈ vecTypicalSet (probToVec (pmfToProb (P.map Prod.fst)))
      ((Fintype.card Y : ℝ) * δ))]
    [DecidablePred (· ∈ vecTypicalSet (probToVec (pmfToProb P)) δ)]
    (hEL : E < L) (hL_pos : 0 < L)
    (hδ_le : δ ≤ 1 / (k₁ + 1 : ℝ))
    (hk₁ : ∀ w ∈ simplexSet (X × Y) ∩ vecTypicalSet (probToVec (pmfToProb P)) (1 / (k₁ + 1 : ℝ)) ∩
      {w : X × Y → ℝ | ∀ z, probToVec (pmfToProb Q) z = 0 → w z = 0},
      L < discreteKLDiv w (probToVec (pmfToProb Q))) :
    ENNReal.ofReal E ≤ Filter.liminf
      (fun n ↦ negDivLog n (typeIIErrorProb (iidBlockPMF Q n) ((fullEntropyTestSeq P δ).scheme n)))
      Filter.atTop := by
  classical
  let μQ := pmfToProb Q
  let p : X × Y → ℝ := probToVec (pmfToProb P)
  let q : X × Y → ℝ := probToVec μQ
  let GoodFin := fullEntropyTypicalX P δ
  let S := fullEntropyTestSeq P δ
  let Γ : Set (ProbabilityMeasure (X × Y)) :=
    {σ : ProbabilityMeasure (X × Y) | probToVec σ ∈ vecTypicalSet p δ}
  have hsanov_ge : ∀ σ ∈ Γ, ENNReal.ofReal L ≤ sanovRate μQ σ := by
    intro σ hσ
    by_cases hac : (σ : Measure (X × Y)) ≪ (μQ : Measure (X × Y))
    · have hsupp : ∀ z : X × Y, q z = 0 → probToVec σ z = 0 := by
        intro z hqz
        have hμ0 : (μQ : Measure (X × Y)) {z} = 0 := by
          have hqz' : (Q z).toReal = 0 := by
            rw [← probToVec_pmfToProb Q z]; exact hqz
          rcases (ENNReal.toReal_eq_zero_iff (Q z)).mp hqz' with h0 | htop
          · dsimp only [μQ]
            rw [pmfToProb_def, PMF.toMeasure_apply_singleton Q z (measurableSet_singleton z), h0]
          · exact absurd htop (Q.apply_ne_top z)
        rw [probToVec_def]
        simp [Measure.real, hac hμ0]
      have hwF : probToVec σ ∈ simplexSet (X × Y) ∩ vecTypicalSet p (1 / (k₁ + 1 : ℝ)) ∩
          {w : X × Y → ℝ | ∀ z, q z = 0 → w z = 0} :=
        ⟨⟨probToVec_mem_simplexSet σ, vecTypicalSet_mono p hδ_le hσ⟩, hsupp⟩
      rw [sanovRate_eq_ofReal_discreteKLDiv μQ σ hsupp]
      exact ENNReal.ofReal_le_ofReal (hk₁ (probToVec σ) hwF).le
    · rw [sanovRate_of_not_ac hac]; exact le_top
  have h2_ub : ∀ n : ℕ,
      typeIIErrorProb (iidBlockPMF Q (n + 1)) (S.scheme (n + 1)) ≤
        ((n + 2 : ℝ) ^ Fintype.card (X × Y)) * Real.exp (-((n + 1 : ℝ)) * L) := by
    intro n
    have hsum_le : typeIIErrorProb (iidBlockPMF Q (n + 1)) (S.scheme (n + 1)) ≤
        ((Measure.pi fun _ : Fin (n + 1) ↦ Q.toMeasure)
          {z : Fin (n + 1) → X × Y | empiricalMeasureOfFintype z ∈ Γ}).toReal := by
      rw [typeIIErrorProb_eq_sum, ← iidBlockPMF_sum_eq_pi_toReal]
      refine Finset.sum_le_sum fun ⟨x, y⟩ _ ↦ ?_
      by_cases hx_good : x ∈ GoodFin n
      · by_cases htyp :
            probToVec (empiricalMeasureOfFintype (fun i ↦ (x i, y i))) ∈ vecTypicalSet p δ
        · have hdec : (S.scheme (n + 1)).decode ((S.scheme (n + 1)).encode x) y = true := by
            simp [S, fullEntropyTestSeq, GoodFin, hx_good, htyp, p]
          have hmem : (fun i ↦ (x i, y i)) ∈
              {z : Fin (n + 1) → X × Y | empiricalMeasureOfFintype z ∈ Γ} := htyp
          simp [hdec, hmem]
        · have hdec : (S.scheme (n + 1)).decode ((S.scheme (n + 1)).encode x) y = false := by
            simp [S, fullEntropyTestSeq, GoodFin, hx_good, htyp, p]
          simp only [hdec, Bool.false_eq_true, ↓reduceIte]
          split_ifs <;> positivity
      · have hdec : (S.scheme (n + 1)).decode ((S.scheme (n + 1)).encode x) y = false := by
          simp [S, fullEntropyTestSeq, GoodFin, hx_good]
        simp only [hdec, Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> positivity
    exact hsum_le.trans (toReal_pi_preimage_le Q n Γ hL_pos.le hsanov_ge)
  have hev_neg : ∀ᶠ n : ℕ in Filter.atTop,
      ENNReal.ofReal E ≤ negDivLog n (typeIIErrorProb (iidBlockPMF Q n) (S.scheme n)) := by
    have hev_exp := eventually_pow_add_two_mul_exp_le (d := Fintype.card (X × Y)) hEL
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev_exp
    rw [eventually_atTop]
    refine ⟨N + 1, fun n hn ↦ ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
    have hle_exp : typeIIErrorProb (iidBlockPMF Q (m + 1)) (S.scheme (m + 1)) ≤
        Real.exp (-E * (m + 1 : ℝ)) := by
      refine ((h2_ub m).trans (hN m (by omega))).trans_eq ?_
      congr 1; ring
    exact (le_negDivLog_iff (Nat.succ_pos m) (typeIIErrorProb_nonneg _ _)
      (typeIIErrorProb_le_one _ _)).mpr (by simpa [Nat.cast_succ] using hle_exp)
  exact Filter.liminf_const (f := (Filter.atTop : Filter ℕ)) (ENNReal.ofReal E) ▸
    Filter.liminf_le_liminf (hev_neg.mono fun _ h ↦ h)

end Helpers

section FullEntropyAchievability

variable {X Y : Type*}

private lemma klDiv_le_maxExponent_of_entropy_lt [Fintype X] [Finite Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (P Q : PMF (X × Y)) {R : ℝ}
    (hR : pmfShannonEntropyReal (P.map Prod.fst) < R) :
    klDiv P.toMeasure Q.toMeasure ≤ maxExponent P Q R := by
  classical
  let _ : Fintype Y := Fintype.ofFinite Y
  have hne_xy : Nonempty (X × Y) := P.support_nonempty.nonempty
  have _ : Nonempty X := ⟨hne_xy.some.1⟩
  have _ : Nonempty Y := ⟨hne_xy.some.2⟩
  have hR_nn : 0 ≤ R := (pmfShannonEntropyReal_nonneg (P.map Prod.fst)).trans hR.le
  refine le_of_forall_lt fun a₀ ha₀ ↦ ?_
  obtain ⟨a, ha₀_lt, ha⟩ := exists_between ha₀
  have ha_top : a ≠ ∞ := ne_top_of_lt ha
  set E : ℝ := a.toReal
  have hE_nn : 0 ≤ E := ENNReal.toReal_nonneg
  have ha_eq : a = ENNReal.ofReal E := (ENNReal.ofReal_toReal ha_top).symm
  -- Step 1: Extract uniform KL separation threshold `L > E` on a small typical neighborhood.
  obtain ⟨L, hEL, k₁, hk₁⟩ := exists_divergence_gap_typical P Q (ha_eq ▸ ha)
  have hL_pos : 0 < L := hE_nn.trans_lt hEL
  -- Step 2: Choose entropy tolerance `ε`, continuity radius `δ₁`, and joint radius `δ₂`.
  set ε : ℝ := (R - pmfShannonEntropyReal (P.map Prod.fst)) / 3
  have hε_pos : 0 < ε := by dsimp only [ε]; linarith
  have h_ent_lt : pmfShannonEntropyReal (P.map Prod.fst) + ε < R := by
    dsimp only [ε]; linarith
  let pX : X → ℝ := probToVec (pmfToProb (P.map Prod.fst))
  obtain ⟨δ₁, hδ₁_pos, hδ₁_ent⟩ := exists_delta_vecEntropy pX hε_pos
  have hY_pos : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.mpr Fintype.card_pos
  set δ₂ : ℝ := min (1 / (k₁ + 1 : ℝ)) (δ₁ / (Fintype.card Y : ℝ))
  have hδ₂_pos : 0 < δ₂ := lt_min (by positivity) (div_pos hδ₁_pos hY_pos)
  have hδ₂_le1 : δ₂ ≤ 1 / (k₁ + 1 : ℝ) := min_le_left _ _
  have hδ₂_leY : (Fintype.card Y : ℝ) * δ₂ ≤ δ₁ := by
    have : δ₂ ≤ δ₁ / (Fintype.card Y : ℝ) := min_le_right _ _
    rw [le_div_iff₀ hY_pos] at this; linarith
  have hH_bound : ∀ w ∈ simplexSet X ∩ vecTypicalSet pX ((Fintype.card Y : ℝ) * δ₂),
      vecEntropy w ≤ pmfShannonEntropyReal (P.map Prod.fst) + ε := by
    rintro w ⟨_, hw_typ⟩
    have habs := hδ₁_ent w fun x ↦ (hw_typ.1 x).trans hδ₂_leY
    rw [← pmfShannonEntropyReal_eq_vecEntropy (P.map Prod.fst)] at habs
    linarith [(abs_le.mp habs).2]
  -- Step 3: Verify rate, vanishing Type I error, and Type II exponent for `fullEntropyTestSeq`.
  refine ha₀_lt.trans_le (ha_eq ▸ IsAchievableSteinPair.le_maxExponent ?_)
  exact isAchievableSteinPair_of_eventually_rate_le hR_nn (fullEntropyTestSeq P δ₂)
    (fullEntropyTestSeq_rate_le P hε_pos h_ent_lt hH_bound)
    (fullEntropyTestSeq_typeI_tendsto_zero P hδ₂_pos)
    (fullEntropyTestSeq_typeII_exponent_ge P Q hEL hL_pos hδ₂_le1 hk₁)

/-- **Full-entropy Stein achievability**: whenever
`pmfShannonEntropyReal (P.map Prod.fst) ≤ R`, the single-letter divergence
`klDiv P.toMeasure Q.toMeasure` is achievable at rate `R`. -/
theorem klDiv_le_maxExponent_of_entropy_le [Fintype X] [Finite Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (P Q : PMF (X × Y)) {R : ℝ}
    (hR : pmfShannonEntropyReal (P.map Prod.fst) ≤ R) :
    klDiv P.toMeasure Q.toMeasure ≤ maxExponent P Q R := by
  rcases hR.eq_or_lt with hEq | hLt
  · have hR_nn : 0 ≤ R := hEq ▸ pmfShannonEntropyReal_nonneg (P.map Prod.fst)
    let R_ : ℕ → ℝ := fun k ↦ R + 1 / (k + 1 : ℝ)
    have hR_lim : Filter.Tendsto R_ Filter.atTop (nhds R) := by
      simpa [R_, one_div] using (tendsto_const_nhds (x := R)).add
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hAch : ∀ k : ℕ, IsAchievableSteinPair P Q (R_ k) (klDiv P.toMeasure Q.toMeasure) := by
      intro k
      have hk_gt : pmfShannonEntropyReal (P.map Prod.fst) < R_ k := by
        dsimp only [R_]
        have : (0 : ℝ) < 1 / (k + 1 : ℝ) := by positivity
        linarith
      have hk_nn : 0 ≤ R_ k := (pmfShannonEntropyReal_nonneg (P.map Prod.fst)).trans hk_gt.le
      exact (isAchievableSteinPair_maxExponent P Q hk_nn).mono_exponent
        (klDiv_le_maxExponent_of_entropy_lt P Q hk_gt)
    exact (isAchievableSteinPair_of_tendsto hR_nn hR_lim tendsto_const_nhds hAch).le_maxExponent
  · exact klDiv_le_maxExponent_of_entropy_lt P Q hLt

/-- **Full-entropy Stein equality**: whenever `pmfShannonEntropyReal (P.map Prod.fst) ≤ R`,
`maxExponent P Q R = klDiv P.toMeasure Q.toMeasure`. -/
theorem maxExponent_eq_klDiv_of_entropy_le [Fintype X] [Finite Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (P Q : PMF (X × Y)) {R : ℝ}
    (hR : pmfShannonEntropyReal (P.map Prod.fst) ≤ R) :
    maxExponent P Q R = klDiv P.toMeasure Q.toMeasure :=
  le_antisymm (maxExponent_le_klDiv P Q R) (klDiv_le_maxExponent_of_entropy_le P Q hR)

/-- **Critical rate entropy bound**: `criticalRate P Q ≤ pmfShannonEntropyReal (P.map Prod.fst)`. -/
theorem criticalRate_le_entropy [Fintype X] [Finite Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (P Q : PMF (X × Y)) :
    criticalRate P Q ≤ pmfShannonEntropyReal (P.map Prod.fst) :=
  csInf_le ⟨0, fun _ h ↦ h.1⟩
    ⟨pmfShannonEntropyReal_nonneg (P.map Prod.fst),
      maxExponent_eq_klDiv_of_entropy_le P Q le_rfl⟩

/-- **Critical rate alphabet cardinality bound**:
`criticalRate P Q ≤ Real.log (Fintype.card X)`. -/
theorem criticalRate_le_log_card [Fintype X] [Finite Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (P Q : PMF (X × Y)) :
    criticalRate P Q ≤ Real.log (Fintype.card X) :=
  (criticalRate_le_entropy P Q).trans (pmfShannonEntropyReal_le_log_card (P.map Prod.fst))

-- Non-vacuity check on `PMF.uniformFintype (Bool × Bool)` with nonzero marginal entropy.
example :
    maxExponent (PMF.uniformFintype (Bool × Bool)) (PMF.pure (true, true))
      (Real.log 2) =
      klDiv (PMF.uniformFintype (Bool × Bool)).toMeasure (PMF.pure (true, true)).toMeasure ∧
    criticalRate (PMF.uniformFintype (Bool × Bool)) (PMF.pure (true, true)) ≤ Real.log 2 := by
  have hle : pmfShannonEntropyReal ((PMF.uniformFintype (Bool × Bool)).map Prod.fst) ≤
      Real.log 2 := by
    simpa [Fintype.card_bool] using
      pmfShannonEntropyReal_le_log_card ((PMF.uniformFintype (Bool × Bool)).map Prod.fst)
  exact ⟨maxExponent_eq_klDiv_of_entropy_le _ _ hle,
    by simpa [Fintype.card_bool] using
      criticalRate_le_log_card (PMF.uniformFintype (Bool × Bool)) (PMF.pure (true, true))⟩

end FullEntropyAchievability

end PaperLib.InformationTheory

end
