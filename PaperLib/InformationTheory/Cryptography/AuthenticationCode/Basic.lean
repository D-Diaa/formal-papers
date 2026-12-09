module

public import PaperLib.InformationTheory.Entropy.QaryEntropy
public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.Entropy.Shannon
public import CslibFrontier.Crypto.Protocols.MAC.OneTime

import CslibFrontier.Probability.HashFamily
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Unconditional Authentication Code Bounds (Simmons '84/'88 and Stinson '90)

This module formalizes unconditionally secure (non-splitting) authentication codes without
secrecy restrictions, establishing Simmons' information-theoretic lower bounds on impersonation
and substitution deception probabilities, Stinson's key-space and message-space lower bounds,
tightness of the strongly 2-universal affine authentication code over any finite field, and a
bridge to one-time MAC unforgeability in `Cslib.Crypto`.

## Main definitions

- `PaperLib.InformationTheory.Cryptography.AuthenticationCode.AuthCode`: non-splitting
  deterministic authentication code `enc : E → S → M` with `∀ e, Function.Injective (enc e)`.
- `PaperLib.InformationTheory.Cryptography.AuthenticationCode.AuthCode.isValid`: message
  validity predicate `∃ s : S, A.enc e s = m`.
- `PaperLib.InformationTheory.Cryptography.AuthenticationCode.authJointPMF`: joint law of
  `(s, A.enc e s, e)` under independent source law `pS` and key law `pE`.
- `PaperLib.InformationTheory.Cryptography.AuthenticationCode.authKeyEntropyBits`,
  `authKeyCondEntropyBits`, `authMutualInfoBits`: base-2 key entropy `H₂(E)`, conditional
  key equivocation `H₂(E | M)`, and message-key mutual information `I₂(M; E)`.
- `PaperLib.InformationTheory.Cryptography.AuthenticationCode.impersonationProb`,
  `substitutionProb`: totalization-free impersonation and substitution deception probabilities.
- `PaperLib.InformationTheory.Cryptography.AuthenticationCode.affineAuthCode`: strongly
  2-universal affine authentication code `enc (a, b) s = (s, a * s + b)` over a finite field `F`.

## Main results

- `simmons_impersonation_bound` and `simmons_impersonation_logb_bound`:
  `2 ^ (-I₂(M; E)) ≤ impersonationProb A pE` for arbitrary `pS` and `pE`.
- `simmons_substitution_bound` and `simmons_substitution_logb_bound`:
  `2 ^ (-H₂(E | M)) ≤ substitutionProb A pS pE hS` whenever `2 ≤ |S|`.
- `simmons_product_bound` and `stinson_keyCard_lower_bound`:
  `|E|⁻¹ ≤ 2 ^ (-H₂(E)) ≤ P_I * P_S` and `(√|E|)⁻¹ ≤ max P_I P_S`.
- `impersonationProb_ge_card_div`: combinatorial lower bound `|S| / |M| ≤ P_I`.
- `stronglyUniversal_authCode_tight` and `affineAuthCode_entropies`: exact sharpness of all
  bounds for `affineAuthCode F` over any finite field `F`, with concrete `ZMod 5` non-vacuity
  witnesses achieving `P_I = P_S = 1 / 5 = 1 / √25`.
- `affineAuthCode_oneTimeForge_le`: bridge to `Cslib.Crypto.oneTimeForgeExperiment_hash_le`.

All results are proved under standard Lean axioms.

## References

- G. J. Simmons, *Authentication Theory/Coding Theory*, Advances in Cryptology — CRYPTO '84,
  LNCS 196, Springer (1985), 411–431, doi:10.1007/3-540-39568-7_32, OpenAlex:W1743965195.
- G. J. Simmons, *A Survey of Information Authentication*, Proceedings of the IEEE 76(5) (1988),
  603–620, doi:10.1109/5.4445, OpenAlex:W2038257637.
- D. R. Stinson, *The combinatorics of authentication and secrecy codes*, Journal of Cryptology
  2(1) (1990), 23–49, doi:10.1007/BF02252868, OpenAlex:W1992558221, Zbl 0714.94013.
- M. N. Wegman and J. L. Carter, *New hash functions and their use in authentication and set
  equality*, Journal of Computer and System Sciences 22(3) (1981), 265–279,
  doi:10.1016/0022-0000(81)90033-7, OpenAlex:W1985623009.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory MeasureTheory ProbabilityTheory

namespace PaperLib.InformationTheory.Cryptography.AuthenticationCode

/-! ### 1. Authentication codes, joint distributions, and attack probabilities -/

/-- A deterministic (non-splitting) authentication code without secrecy restrictions,
consisting of an encoding family `enc : E → S → M` that is injective for every key `e : E`. -/
structure AuthCode (S M E : Type*) where
  /-- Encoding map sending key `e` and source state `s` to an authenticated message `m`. -/
  enc : E → S → M
  /-- Non-splitting condition: each encoding rule `e` maps distinct source states to distinct
  messages. -/
  enc_injective : ∀ e : E, Function.Injective (enc e)

/-- Message `m` is valid (authentic) under key `e` if some source state encodes to `m`. -/
def AuthCode.isValid {S M E : Type*} (A : AuthCode S M E) (e : E) (m : M) : Prop :=
  ∃ s : S, A.enc e s = m

/-- Definitional unfolding of `AuthCode.isValid`. -/
lemma AuthCode.isValid_def {S M E : Type*} (A : AuthCode S M E) (e : E) (m : M) :
    A.isValid e m ↔ ∃ s : S, A.enc e s = m := by
  rfl

/-- Every encoded message `A.enc e s` is valid under key `e`. -/
theorem AuthCode.isValid_enc {S M E : Type*} (A : AuthCode S M E) (e : E) (s : S) :
    A.isValid e (A.enc e s) :=
  ⟨s, rfl⟩

/-- Non-splitting codes require at least as many messages as source states whenever `E` is
nonempty. -/
theorem AuthCode.card_le_card {S M E : Type*} [Fintype S] [Fintype M] [Nonempty E]
    (A : AuthCode S M E) : Fintype.card S ≤ Fintype.card M :=
  Fintype.card_le_of_injective _ (A.enc_injective (Classical.arbitrary E))

/-- Whenever `2 ≤ |S|` and `pE` is a key distribution, `Finset.univ.erase m` is nonempty for
every message `m : M` because non-splitting forces `|M| ≥ |S| ≥ 2`. -/
theorem AuthCode.univ_erase_nonempty {S M E : Type*} [Fintype S] [Fintype M] [DecidableEq M]
    (A : AuthCode S M E) (hS : 2 ≤ Fintype.card S) (pE : PMF E) (m : M) :
    (Finset.univ.erase m).Nonempty := by
  have : Nonempty E := pE.support_nonempty.nonempty
  have hM : 2 ≤ Fintype.card M := hS.trans A.card_le_card
  rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ m), Finset.card_univ]
  omega

/-- Joint probability mass function of `(source, message, key)` obtained by sampling
`s ← pS` and `e ← pE` independently and outputting `(s, A.enc e s, e)`. -/
def authJointPMF {S M E : Type*} (A : AuthCode S M E) (pS : PMF S) (pE : PMF E) :
    PMF (S × M × E) :=
  pS.bind fun s ↦ pE.map fun e ↦ (s, A.enc e s, e)

/-- Definitional unfolding of `authJointPMF`. -/
lemma authJointPMF_def {S M E : Type*} (A : AuthCode S M E) (pS : PMF S) (pE : PMF E) :
    authJointPMF A pS pE = pS.bind fun s ↦ pE.map fun e ↦ (s, A.enc e s, e) := by
  rfl

/-- Pointwise evaluation of `authJointPMF`. -/
theorem authJointPMF_apply {S M E : Type*} [DecidableEq M]
    (A : AuthCode S M E) (pS : PMF S) (pE : PMF E) (s : S) (m : M) (e : E) :
    authJointPMF A pS pE (s, m, e) = if A.enc e s = m then pS s * pE e else 0 := by
  classical
  rw [authJointPMF_def, PMF.bind_apply]
  have hinner : ∀ s' : S,
      (pE.map fun e' ↦ (s', A.enc e' s', e')) (s, m, e) =
        if s' = s ∧ A.enc e s = m then pE e else 0 := by
    intro s'
    rw [PMF.map_apply, tsum_eq_single e fun e' he' ↦ by simp [Prod.mk.injEq, Ne.symm he']]
    by_cases hs' : s' = s
    · subst hs'
      by_cases hm : A.enc e s' = m
      · simp [hm]
      · simp [hm, Ne.symm hm]
    · simp [hs', Ne.symm hs']
  simp_rw [hinner]
  rw [tsum_eq_single s fun s' hs' ↦ by simp [hs']]
  by_cases hm : A.enc e s = m <;> simp [hm]

/-- Marginalizing `authJointPMF` onto the key coordinate recovers `pE`. -/
@[simp]
theorem authJointPMF_map_key {S M E : Type*} (A : AuthCode S M E) (pS : PMF S) (pE : PMF E) :
    (authJointPMF A pS pE).map (fun x : S × M × E ↦ x.2.2) = pE := by
  rw [authJointPMF_def, PMF.map_bind]
  have hmap : ∀ s : S,
      (pE.map fun e ↦ (s, A.enc e s, e)).map (fun x : S × M × E ↦ x.2.2) = pE := by
    intro s
    rw [PMF.map_comp]
    exact pE.map_id
  simp_rw [hmap]
  exact pS.bind_const pE

/-- Marginalizing `authJointPMF` onto the source coordinate recovers `pS`. -/
@[simp]
theorem authJointPMF_map_source {S M E : Type*} (A : AuthCode S M E) (pS : PMF S) (pE : PMF E) :
    (authJointPMF A pS pE).map (fun x : S × M × E ↦ x.1) = pS := by
  rw [authJointPMF_def, PMF.map_bind]
  have hmap : ∀ s : S,
      (pE.map fun e ↦ (s, A.enc e s, e)).map (fun x : S × M × E ↦ x.1) = PMF.pure s := by
    intro s
    rw [PMF.map_comp]
    exact pE.map_const s
  simp_rw [hmap]
  exact pS.bind_pure

/-- Base-2 Shannon entropy `H₂(E)` of the key under `authJointPMF A pS pE`. -/
def authKeyEntropyBits {S M E : Type*} [MeasurableSpace S] [MeasurableSpace M]
    [Fintype E] [MeasurableSpace E] (A : AuthCode S M E) (pS : PMF S) (pE : PMF E) : ℝ :=
  measureEntropyBits (fun x : S × M × E ↦ x.2.2) (authJointPMF A pS pE).toMeasure

/-- Definitional unfolding of `authKeyEntropyBits`. -/
lemma authKeyEntropyBits_def {S M E : Type*} [MeasurableSpace S] [MeasurableSpace M]
    [Fintype E] [MeasurableSpace E] (A : AuthCode S M E) (pS : PMF S) (pE : PMF E) :
    authKeyEntropyBits A pS pE =
      measureEntropyBits (fun x : S × M × E ↦ x.2.2) (authJointPMF A pS pE).toMeasure := by
  rfl

/-- Base-2 conditional entropy `H₂(E | M)` of the key given the transmitted message. -/
def authKeyCondEntropyBits {S M E : Type*} [MeasurableSpace S] [Fintype M] [MeasurableSpace M]
    [Fintype E] [MeasurableSpace E] (A : AuthCode S M E) (pS : PMF S) (pE : PMF E) : ℝ :=
  measureCondEntropyBits (fun x : S × M × E ↦ x.2.2) (fun x : S × M × E ↦ x.2.1)
    (authJointPMF A pS pE).toMeasure

/-- Definitional unfolding of `authKeyCondEntropyBits`. -/
lemma authKeyCondEntropyBits_def {S M E : Type*} [MeasurableSpace S] [Fintype M]
    [MeasurableSpace M] [Fintype E] [MeasurableSpace E]
    (A : AuthCode S M E) (pS : PMF S) (pE : PMF E) :
    authKeyCondEntropyBits A pS pE =
      measureCondEntropyBits (fun x : S × M × E ↦ x.2.2) (fun x : S × M × E ↦ x.2.1)
        (authJointPMF A pS pE).toMeasure := by
  rfl

/-- Base-2 mutual information `I₂(M; E) = H₂(E) - H₂(E | M)` between message and key. -/
def authMutualInfoBits {S M E : Type*} [MeasurableSpace S] [Fintype M] [MeasurableSpace M]
    [Fintype E] [MeasurableSpace E] (A : AuthCode S M E) (pS : PMF S) (pE : PMF E) : ℝ :=
  authKeyEntropyBits A pS pE - authKeyCondEntropyBits A pS pE

/-- Definitional unfolding of `authMutualInfoBits`. -/
lemma authMutualInfoBits_def {S M E : Type*} [MeasurableSpace S] [Fintype M]
    [MeasurableSpace M] [Fintype E] [MeasurableSpace E]
    (A : AuthCode S M E) (pS : PMF S) (pE : PMF E) :
    authMutualInfoBits A pS pE =
      authKeyEntropyBits A pS pE - authKeyCondEntropyBits A pS pE := by
  rfl

/-- Key entropy `H₂(E)` decomposes as `I₂(M; E) + H₂(E | M)`. -/
theorem authKeyEntropyBits_eq_add {S M E : Type*} [MeasurableSpace S] [Fintype M]
    [MeasurableSpace M] [Fintype E] [MeasurableSpace E]
    (A : AuthCode S M E) (pS : PMF S) (pE : PMF E) :
    authKeyEntropyBits A pS pE =
      authMutualInfoBits A pS pE + authKeyCondEntropyBits A pS pE := by
  rw [authMutualInfoBits_def]
  ring

/-- `authKeyEntropyBits A pS pE` equals the base-2 Shannon entropy of `pE`. -/
theorem authKeyEntropyBits_eq_pmfShannonEntropyReal {S M E : Type*}
    [MeasurableSpace S] [MeasurableSpace M] [Fintype E] [MeasurableSpace E]
    [MeasurableSingletonClass E] (A : AuthCode S M E) (pS : PMF S) (pE : PMF E) :
    authKeyEntropyBits A pS pE = pmfShannonEntropyReal pE / Real.log 2 := by
  have hE_meas : Measurable (fun x : S × M × E ↦ x.2.2) := measurable_snd.comp measurable_snd
  rw [authKeyEntropyBits_def, measureEntropyBits_apply, shannonEntropyRVReal_def,
    PMF.toMeasure_map (fun x : S × M × E ↦ x.2.2) (authJointPMF A pS pE) hE_meas,
    authJointPMF_map_key, shannonEntropyReal_toMeasure]

/-- `authMutualInfoBits A pS pE` equals `mutualInfoRVBase2` of the message and key projections. -/
theorem authMutualInfoBits_eq_mutualInfoRVBase2 {S M E : Type*}
    [MeasurableSpace S] [Fintype M] [MeasurableSpace M] [MeasurableSingletonClass M]
    [Fintype E] [MeasurableSpace E] [MeasurableSingletonClass E]
    (A : AuthCode S M E) (pS : PMF S) (pE : PMF E) :
    authMutualInfoBits A pS pE =
      mutualInfoRVBase2 (fun x : S × M × E ↦ x.2.1) (fun x : S × M × E ↦ x.2.2)
        (authJointPMF A pS pE).toMeasure := by
  have hM_meas : Measurable (fun x : S × M × E ↦ x.2.1) := measurable_fst.comp measurable_snd
  have hE_meas : Measurable (fun x : S × M × E ↦ x.2.2) := measurable_snd.comp measurable_snd
  rw [mutualInfoRVBase2_eq_sub_measureCondEntropyBits hM_meas.aemeasurable hE_meas.aemeasurable,
    authMutualInfoBits_def, authKeyEntropyBits_def, authKeyCondEntropyBits_def]

/-- Optimal impersonation deception probability `P_I = max_{m ∈ M} Pr_{e ← pE}[A.isValid e m]`. -/
def impersonationProb {S M E : Type*} [Fintype M] [Nonempty M] [Fintype E]
    (A : AuthCode S M E) (pE : PMF E) : ℝ :=
  open Classical in
  Finset.univ.sup' Finset.univ_nonempty fun m : M ↦
    ∑ e : E, if A.isValid e m then (pE e).toReal else 0

/-- Definitional unfolding of `impersonationProb`. -/
lemma impersonationProb_def {S M E : Type*} [Fintype M] [Nonempty M] [Fintype E]
    (A : AuthCode S M E) (pE : PMF E) :
    impersonationProb A pE =
      (open Classical in
        Finset.univ.sup' Finset.univ_nonempty fun m : M ↦
          ∑ e : E, if A.isValid e m then (pE e).toReal else 0) := by
  rfl

/-- Optimal substitution deception probability `P_S`, formulated via joint probabilities
`∑ m, max_{m' ≠ m} Pr[M = m ∧ A.isValid e m']` so that no conditioning on zero-probability
messages occurs. -/
def substitutionProb {S M E : Type*} [Fintype S] [Fintype M] [DecidableEq M] [Fintype E]
    (A : AuthCode S M E) (pS : PMF S) (pE : PMF E) (hS : 2 ≤ Fintype.card S) : ℝ :=
  open Classical in
  ∑ m : M, (Finset.univ.erase m).sup' (A.univ_erase_nonempty hS pE m) fun m' ↦
    ∑ e : E, ∑ s : S,
      if A.enc e s = m ∧ A.isValid e m' then (pS s).toReal * (pE e).toReal else 0

/-- Definitional unfolding of `substitutionProb`. -/
lemma substitutionProb_def {S M E : Type*} [Fintype S] [Fintype M] [DecidableEq M] [Fintype E]
    (A : AuthCode S M E) (pS : PMF S) (pE : PMF E) (hS : 2 ≤ Fintype.card S) :
    substitutionProb A pS pE hS =
      (open Classical in
        ∑ m : M, (Finset.univ.erase m).sup' (A.univ_erase_nonempty hS pE m) fun m' ↦
          ∑ e : E, ∑ s : S,
            if A.enc e s = m ∧ A.isValid e m' then (pS s).toReal * (pE e).toReal else 0) := by
  rfl

/-! ### 2. Elementary properties and combinatorial impersonation bound -/

/-- Double-counting combinatorial lower bound on impersonation probability:
`|S| / |M| ≤ impersonationProb A pE` for every key distribution `pE`. -/
theorem impersonationProb_ge_card_div {S M E : Type*} [Fintype S] [Fintype M] [Nonempty M]
    [Fintype E] (A : AuthCode S M E) (pE : PMF E) :
    (Fintype.card S : ℝ) / (Fintype.card M : ℝ) ≤ impersonationProb A pE := by
  classical
  have hM_pos : (0 : ℝ) < (Fintype.card M : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [div_le_iff₀ hM_pos]
  have hdouble :
      ∑ m : M, ∑ e : E, (if A.isValid e m then (pE e).toReal else 0) = (Fintype.card S : ℝ) := by
    rw [Finset.sum_comm]
    have he : ∀ e : E,
        ∑ m : M, (if A.isValid e m then (pE e).toReal else 0) =
          (Fintype.card S : ℝ) * (pE e).toReal := by
      intro e
      have hfilt :
          (Finset.univ.filter fun m : M ↦ A.isValid e m) = Finset.univ.image (A.enc e) := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          AuthCode.isValid_def]
      rw [← Finset.sum_filter, hfilt, Finset.sum_const,
        Finset.card_image_of_injective _ (A.enc_injective e), Finset.card_univ, nsmul_eq_mul]
    simp_rw [he, ← Finset.mul_sum, pE.sum_toReal_eq_one, mul_one]
  have hle :
      ∑ m : M, ∑ e : E, (if A.isValid e m then (pE e).toReal else 0) ≤
        ∑ _m : M, impersonationProb A pE := by
    refine Finset.sum_le_sum fun m _ ↦ ?_
    rw [impersonationProb_def]
    exact Finset.le_sup' (f := fun m : M ↦ ∑ e : E, if A.isValid e m then (pE e).toReal else 0)
      (Finset.mem_univ m)
  rw [hdouble, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm] at hle
  exact hle

/-- Every authentication code with a nonempty source space has strictly positive impersonation
probability. -/
theorem impersonationProb_pos {S M E : Type*} [Nonempty S] [Fintype M] [Nonempty M]
    [Fintype E] (A : AuthCode S M E) (pE : PMF E) :
    0 < impersonationProb A pE := by
  classical
  obtain ⟨s₀⟩ := ‹Nonempty S›
  obtain ⟨e₀, he₀⟩ := pE.support_nonempty
  have he₀_pos : 0 < (pE e₀).toReal :=
    ENNReal.toReal_pos ((PMF.mem_support_iff pE e₀).mp he₀) (pE.apply_ne_top e₀)
  let m₀ : M := A.enc e₀ s₀
  have hsingle : (pE e₀).toReal ≤
      ∑ e : E, (if A.isValid e m₀ then (pE e).toReal else 0) := by
    have hterm : (if A.isValid e₀ m₀ then (pE e₀).toReal else 0) = (pE e₀).toReal :=
      ite_eq_left ⟨s₀, rfl⟩
    rw [← hterm]
    exact Finset.single_le_sum (f := fun e : E ↦ if A.isValid e m₀ then (pE e).toReal else 0)
      (fun e _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
      (Finset.mem_univ e₀)
  have hsup : (∑ e : E, if A.isValid e m₀ then (pE e).toReal else 0) ≤ impersonationProb A pE := by
    rw [impersonationProb_def]
    exact Finset.le_sup' (f := fun m : M ↦ ∑ e : E, if A.isValid e m then (pE e).toReal else 0)
      (Finset.mem_univ m₀)
  exact lt_of_lt_of_le he₀_pos (hsingle.trans hsup)

/-- `impersonationProb` is always nonnegative. -/
theorem impersonationProb_nonneg {S M E : Type*} [Fintype M] [Nonempty M] [Fintype E]
    (A : AuthCode S M E) (pE : PMF E) :
    0 ≤ impersonationProb A pE := by
  classical
  rw [impersonationProb_def]
  obtain ⟨m₀⟩ := ‹Nonempty M›
  refine le_trans ?_ (Finset.le_sup'
    (f := fun m : M ↦ ∑ e : E, if A.isValid e m then (pE e).toReal else 0) (Finset.mem_univ m₀))
  refine Finset.sum_nonneg fun e _ ↦ ?_
  split_ifs
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

/-- `impersonationProb` never exceeds `1`. -/
theorem impersonationProb_le_one {S M E : Type*} [Fintype M] [Nonempty M] [Fintype E]
    (A : AuthCode S M E) (pE : PMF E) :
    impersonationProb A pE ≤ 1 := by
  classical
  rw [impersonationProb_def]
  refine Finset.sup'_le _ _ fun m _ ↦ ?_
  calc ∑ e : E, (if A.isValid e m then (pE e).toReal else 0)
      ≤ ∑ e : E, (pE e).toReal := Finset.sum_le_sum fun e _ ↦ by
        split_ifs
        · exact le_rfl
        · exact ENNReal.toReal_nonneg
    _ = 1 := pE.sum_toReal_eq_one

/-! ### 3. Jensen helper and Simmons' information-theoretic bounds -/

private lemma sum_mul_log_le_log_of_sum_mul_le {ι : Type*} (s : Finset ι)
    (w f : ι → ℝ) {A : ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1)
    (hf : ∀ i ∈ s, w i ≠ 0 → 0 < f i) (hA : 0 < A) (hle : ∑ i ∈ s, w i * f i ≤ A) :
    ∑ i ∈ s, w i * Real.log (f i) ≤ Real.log A := by
  have hpoint : ∀ i ∈ s, w i * (Real.log (f i) - Real.log A) ≤ w i * (f i / A - 1) := by
    intro i hi
    by_cases hwi : w i = 0
    · simp [hwi]
    · have hf_pos : 0 < f i := hf i hi hwi
      have hlog : Real.log (f i / A) ≤ f i / A - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hf_pos hA)
      rw [Real.log_div hf_pos.ne' hA.ne'] at hlog
      exact mul_le_mul_of_nonneg_left hlog (hw i hi)
  have htot := Finset.sum_le_sum hpoint
  have hlhs :
      ∑ i ∈ s, w i * (Real.log (f i) - Real.log A) =
        ∑ i ∈ s, w i * Real.log (f i) - Real.log A := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]
  have hrhs :
      ∑ i ∈ s, w i * (f i / A - 1) = (∑ i ∈ s, w i * f i) / A - 1 := by
    have h1 : ∀ i ∈ s, w i * (f i / A - 1) = (w i * f i) / A - w i := fun i _ ↦ by ring
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.sum_div, hsum]
  rw [hlhs, hrhs] at htot
  have hdiv : (∑ i ∈ s, w i * f i) / A ≤ 1 := by
    rw [div_le_one hA]
    exact hle
  linarith

private def msgKeyPMF {S M E : Type*} (A : AuthCode S M E) (pS : PMF S) (pE : PMF E) :
    PMF (M × E) :=
  (authJointPMF A pS pE).map fun x ↦ (x.2.1, x.2.2)

private lemma msgKeyPMF_apply_toReal {S M E : Type*} [Fintype S] [DecidableEq M]
    (A : AuthCode S M E) (pS : PMF S) (pE : PMF E) (m : M) (e : E) :
    (msgKeyPMF A pS pE (m, e)).toReal =
      ∑ s : S, if A.enc e s = m then (pS s).toReal * (pE e).toReal else 0 := by
  classical
  have h1 : msgKeyPMF A pS pE (m, e) =
      ∑ s : S, if A.enc e s = m then pS s * pE e else 0 := by
    rw [msgKeyPMF, PMF.map_apply, tsum_prod']
    trans (∑' s : S, authJointPMF A pS pE (s, m, e))
    · refine tsum_congr fun s ↦ ?_
      rw [tsum_prod', tsum_eq_single m fun m' hm' ↦ by simp [Prod.mk.injEq, Ne.symm hm']]
      rw [tsum_eq_single e fun e' he' ↦ by simp [Prod.mk.injEq, Ne.symm he']]
      simp
    · rw [tsum_fintype]
      exact Finset.sum_congr rfl fun s _ ↦ authJointPMF_apply A pS pE s m e
  rw [h1, ENNReal.toReal_sum fun s _ ↦ by
    split_ifs
    · exact ENNReal.mul_ne_top (pS.apply_ne_top s) (pE.apply_ne_top e)
    · exact ENNReal.zero_ne_top]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  split_ifs
  · exact ENNReal.toReal_mul
  · simp

private lemma msgKeyPMF_map_snd {S M E : Type*} (A : AuthCode S M E) (pS : PMF S) (pE : PMF E) :
    (msgKeyPMF A pS pE).map Prod.snd = pE := by
  rw [msgKeyPMF, PMF.map_comp]
  exact authJointPMF_map_key A pS pE

private lemma isValid_of_msgKeyPMF_toReal_ne_zero {S M E : Type*}
    (A : AuthCode S M E) (pS : PMF S) (pE : PMF E) {m : M} {e : E}
    (hne : (msgKeyPMF A pS pE (m, e)).toReal ≠ 0) : A.isValid e m := by
  have hne' : msgKeyPMF A pS pE (m, e) ≠ 0 := fun h0 ↦ hne (by simp [h0])
  have hsupp : (m, e) ∈ (msgKeyPMF A pS pE).support := (PMF.mem_support_iff _ _).mpr hne'
  rw [msgKeyPMF, PMF.mem_support_map_iff] at hsupp
  obtain ⟨⟨s, m', e'⟩, hx, hme⟩ := hsupp
  simp only [Prod.mk.injEq] at hme
  obtain ⟨rfl, rfl⟩ := hme
  rw [authJointPMF_def, PMF.mem_support_bind_iff] at hx
  obtain ⟨s', _, hs'⟩ := hx
  rw [PMF.mem_support_map_iff] at hs'
  obtain ⟨e'', _, he''⟩ := hs'
  simp only [Prod.mk.injEq] at he''
  obtain ⟨_, hm_eq, rfl⟩ := he''
  exact ⟨s', hm_eq⟩

private lemma authKeyCondEntropyBits_mul_log_two {S M E : Type*}
    [MeasurableSpace S] [Fintype M] [MeasurableSpace M] [MeasurableSingletonClass M]
    [Fintype E] [MeasurableSpace E] [MeasurableSingletonClass E]
    (A : AuthCode S M E) (pS : PMF S) (pE : PMF E) :
    authKeyCondEntropyBits A pS pE * Real.log 2 =
      ∑ m : M, ∑ e : E,
        (msgKeyPMF A pS pE (m, e)).toReal *
          Real.log (((msgKeyPMF A pS pE).map Prod.fst m).toReal /
            (msgKeyPMF A pS pE (m, e)).toReal) := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [authKeyCondEntropyBits_def, measureCondEntropyBits_apply, div_mul_cancel₀ _ hlog2,
    condEntropyRVReal_def, condEntropyReal_def]
  set ρ := msgKeyPMF A pS pE
  have hEM_meas : Measurable (fun x : S × M × E ↦ (x.2.2, x.2.1)) :=
    (measurable_snd.comp measurable_snd).prodMk (measurable_fst.comp measurable_snd)
  have hmap_eq : (authJointPMF A pS pE).toMeasure.map (fun x : S × M × E ↦ (x.2.2, x.2.1)) =
      (ρ.map Prod.swap).toMeasure := by
    rw [PMF.toMeasure_map (fun x : S × M × E ↦ (x.2.2, x.2.1)) (authJointPMF A pS pE) hEM_meas,
      show ρ = (authJointPMF A pS pE).map (fun x ↦ (x.2.1, x.2.2)) from rfl, PMF.map_comp]
    rfl
  have hsnd_eq : (ρ.map Prod.swap).toMeasure.snd = (ρ.map Prod.fst).toMeasure := by
    rw [Measure.snd, PMF.toMeasure_map Prod.snd (ρ.map Prod.swap) measurable_snd, PMF.map_comp]
    rfl
  rw [hmap_eq, hsnd_eq]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
  have hsing : (ρ.map Prod.swap).toMeasure.real {(e, m)} = (ρ (m, e)).toReal := by
    rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.map_apply, tsum_eq_single (m, e) fun z hz ↦ by
        have : (e, m) ≠ Prod.swap z := fun heq ↦ hz <| by
          rcases z with ⟨m', e'⟩
          simp only [Prod.swap_prod_mk, Prod.mk.injEq] at heq
          exact Prod.ext heq.2.symm heq.1.symm
        simp [this]]
    simp
  have hm_sing : (ρ.map Prod.fst).toMeasure.real {m} = (ρ.map Prod.fst m).toReal := by
    rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  rw [hsing, hm_sing]

/-- **Simmons' impersonation lower bound** (log form): for any non-splitting authentication code
and arbitrary source and key distributions, `-I₂(M; E) ≤ log₂ P_I`. -/
theorem simmons_impersonation_logb_bound {S M E : Type*}
    [MeasurableSpace S]
    [Fintype M] [Nonempty M] [MeasurableSpace M] [MeasurableSingletonClass M]
    [Fintype E] [MeasurableSpace E] [MeasurableSingletonClass E]
    (A : AuthCode S M E) (pS : PMF S) (pE : PMF E) :
    -authMutualInfoBits A pS pE ≤ Real.logb 2 (impersonationProb A pE) := by
  classical
  have : Nonempty S := pS.support_nonempty.nonempty
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hPI_pos : 0 < impersonationProb A pE := impersonationProb_pos A pE
  set ρ := msgKeyPMF A pS pE with hρ_def
  set pM := ρ.map Prod.fst with hpM_def
  have hpM_row : ∀ m : M, (pM m).toReal = ∑ e : E, (ρ (m, e)).toReal := fun m ↦ by
    rw [PMF.map_fst_apply_fintype, ENNReal.toReal_sum fun e _ ↦ ρ.apply_ne_top (m, e)]
  have hpE_col : ∀ e : E, (pE e).toReal = ∑ m : M, (ρ (m, e)).toReal := fun e ↦ by
    have heq : pE = ρ.map Prod.snd := (msgKeyPMF_map_snd A pS pE).symm
    rw [heq, PMF.map_snd_apply_fintype, ENNReal.toReal_sum fun m _ ↦ ρ.apply_ne_top (m, e)]
  have hMI_log :
      -authMutualInfoBits A pS pE * Real.log 2 =
        ∑ z : M × E, (ρ z).toReal *
          Real.log (((pM z.1).toReal * (pE z.2).toReal) / (ρ z).toReal) := by
    have hH : authKeyEntropyBits A pS pE * Real.log 2 =
        ∑ m : M, ∑ e : E, -(ρ (m, e)).toReal * Real.log (pE e).toReal := by
      rw [authKeyEntropyBits_eq_pmfShannonEntropyReal, div_mul_cancel₀ _ hlog2_pos.ne',
        pmfShannonEntropyReal_def, Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [Real.negMulLog_def]
      dsimp only
      rw [neg_mul, hpE_col e, Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ by ring
    have hcond : authKeyCondEntropyBits A pS pE * Real.log 2 =
        ∑ m : M, ∑ e : E, (ρ (m, e)).toReal * Real.log ((pM m).toReal / (ρ (m, e)).toReal) :=
      authKeyCondEntropyBits_mul_log_two A pS pE
    rw [authMutualInfoBits_def, sub_eq_add_neg, neg_add, neg_neg, add_mul, neg_mul, hH, hcond,
      Fintype.sum_prod_type, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases hme : (ρ (m, e)).toReal = 0
    · simp [hme]
    · have hme_pos : 0 < (ρ (m, e)).toReal :=
        lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hme)
      have hpM_pos : 0 < (pM m).toReal := by
        rw [hpM_row m]
        exact lt_of_lt_of_le hme_pos (Finset.single_le_sum (f := fun e' ↦ (ρ (m, e')).toReal)
          (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ e))
      have hpE_pos : 0 < (pE e).toReal := by
        rw [hpE_col e]
        exact lt_of_lt_of_le hme_pos (Finset.single_le_sum (f := fun m' ↦ (ρ (m', e)).toReal)
          (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ m))
      rw [Real.log_div hpM_pos.ne' hme_pos.ne',
        Real.log_div (mul_pos hpM_pos hpE_pos).ne' hme_pos.ne',
        Real.log_mul hpM_pos.ne' hpE_pos.ne']
      ring
  have hsum_le :
      ∑ z : M × E, (ρ z).toReal * (((pM z.1).toReal * (pE z.2).toReal) / (ρ z).toReal) ≤
        impersonationProb A pE := by
    rw [Fintype.sum_prod_type]
    calc ∑ m : M, ∑ e : E, (ρ (m, e)).toReal *
            (((pM m).toReal * (pE e).toReal) / (ρ (m, e)).toReal)
        ≤ ∑ m : M, ∑ e : E,
            if A.isValid e m then (pM m).toReal * (pE e).toReal else 0 := by
          refine Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun e _ ↦ ?_
          by_cases hme : (ρ (m, e)).toReal = 0
          · simp only [hme, zero_mul]
            split_ifs
            · exact mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
            · exact le_rfl
          · have hv : A.isValid e m := isValid_of_msgKeyPMF_toReal_ne_zero A pS pE hme
            rw [ite_eq_left hv, mul_div_cancel₀ _ hme]
      _ = ∑ m : M, (pM m).toReal *
            ∑ e : E, (if A.isValid e m then (pE e).toReal else 0) := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          split_ifs <;> ring
      _ ≤ ∑ m : M, (pM m).toReal * impersonationProb A pE := by
          refine Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          rw [impersonationProb_def]
          exact Finset.le_sup' (f := fun m : M ↦
            ∑ e : E, if A.isValid e m then (pE e).toReal else 0) (Finset.mem_univ m)
      _ = impersonationProb A pE := by
          rw [← Finset.sum_mul, pM.sum_toReal_eq_one, one_mul]
  have hjensen : -authMutualInfoBits A pS pE * Real.log 2 ≤ Real.log (impersonationProb A pE) := by
    rw [hMI_log]
    refine sum_mul_log_le_log_of_sum_mul_le Finset.univ
      (fun z ↦ (ρ z).toReal)
      (fun z ↦ ((pM z.1).toReal * (pE z.2).toReal) / (ρ z).toReal)
      (fun _ _ ↦ ENNReal.toReal_nonneg) ρ.sum_toReal_eq_one ?_ hPI_pos hsum_le
    intro ⟨m, e⟩ _ hme
    have hme_pos : 0 < (ρ (m, e)).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hme)
    have hpM_pos : 0 < (pM m).toReal := by
      rw [hpM_row m]
      exact lt_of_lt_of_le hme_pos (Finset.single_le_sum (f := fun e' ↦ (ρ (m, e')).toReal)
        (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ e))
    have hpE_pos : 0 < (pE e).toReal := by
      rw [hpE_col e]
      exact lt_of_lt_of_le hme_pos (Finset.single_le_sum (f := fun m' ↦ (ρ (m', e)).toReal)
        (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ m))
    exact div_pos (mul_pos hpM_pos hpE_pos) hme_pos
  rw [Real.logb, le_div_iff₀ hlog2_pos]
  exact hjensen

/-- **Simmons' impersonation lower bound** (exponential form):
`2 ^ (-I₂(M; E)) ≤ impersonationProb A pE` for arbitrary `pS` and `pE`. -/
theorem simmons_impersonation_bound {S M E : Type*}
    [MeasurableSpace S]
    [Fintype M] [Nonempty M] [MeasurableSpace M] [MeasurableSingletonClass M]
    [Fintype E] [MeasurableSpace E] [MeasurableSingletonClass E]
    (A : AuthCode S M E) (pS : PMF S) (pE : PMF E) :
    (2 : ℝ) ^ (-authMutualInfoBits A pS pE) ≤ impersonationProb A pE := by
  have : Nonempty S := pS.support_nonempty.nonempty
  have hPI_pos : 0 < impersonationProb A pE := impersonationProb_pos A pE
  calc (2 : ℝ) ^ (-authMutualInfoBits A pS pE)
      ≤ (2 : ℝ) ^ (Real.logb 2 (impersonationProb A pE)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (simmons_impersonation_logb_bound A pS pE)
    _ = impersonationProb A pE := Real.rpow_logb (by norm_num) (by norm_num) hPI_pos

private def substMsgContribution {S M E : Type*} [Fintype S] [Fintype M] [DecidableEq M]
    [Fintype E] (A : AuthCode S M E) (pS : PMF S) (pE : PMF E)
    (hS : 2 ≤ Fintype.card S) (m : M) : ℝ :=
  open Classical in
  (Finset.univ.erase m).sup' (A.univ_erase_nonempty hS pE m) fun m' ↦
    ∑ e : E, ∑ s : S,
      if A.enc e s = m ∧ A.isValid e m' then (pS s).toReal * (pE e).toReal else 0

private lemma substMsgContribution_nonneg {S M E : Type*} [Fintype S] [Fintype M] [DecidableEq M]
    [Fintype E] (A : AuthCode S M E) (pS : PMF S) (pE : PMF E)
    (hS : 2 ≤ Fintype.card S) (m : M) :
    0 ≤ substMsgContribution A pS pE hS m := by
  classical
  obtain ⟨m', hm'⟩ := A.univ_erase_nonempty hS pE m
  refine le_trans ?_ (Finset.le_sup' (f := fun m' : M ↦ ∑ e : E, ∑ s : S,
    if A.enc e s = m ∧ A.isValid e m' then (pS s).toReal * (pE e).toReal else 0) hm')
  refine Finset.sum_nonneg fun e _ ↦ Finset.sum_nonneg fun s _ ↦ ?_
  split_ifs
  · exact mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  · exact le_rfl

private lemma msgKeyPMF_le_substMsgContribution {S M E : Type*} [Fintype S] [Fintype M]
    [DecidableEq M] [Fintype E] (A : AuthCode S M E) (pS : PMF S) (pE : PMF E)
    (hS : 2 ≤ Fintype.card S) (m : M) (e : E) :
    (msgKeyPMF A pS pE (m, e)).toReal ≤ substMsgContribution A pS pE hS m := by
  classical
  by_cases hme : (msgKeyPMF A pS pE (m, e)).toReal = 0
  · rw [hme]
    exact substMsgContribution_nonneg A pS pE hS m
  · obtain ⟨s, hs⟩ := isValid_of_msgKeyPMF_toReal_ne_zero A pS pE hme
    have herase : (Finset.univ.erase s).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ]
      omega
    obtain ⟨s', hs'⟩ := herase
    have hs'_ne : s' ≠ s := (Finset.mem_erase.mp hs').1
    let m' : M := A.enc e s'
    have hm'_ne : m' ≠ m := by
      intro heq
      exact hs'_ne (A.enc_injective e (heq.trans hs.symm))
    have hm'_mem : m' ∈ Finset.univ.erase m := Finset.mem_erase.mpr ⟨hm'_ne, Finset.mem_univ m'⟩
    have hv' : A.isValid e m' := ⟨s', rfl⟩
    have hsingle :
        (msgKeyPMF A pS pE (m, e)).toReal ≤
          ∑ e' : E, ∑ s₁ : S,
            if A.enc e' s₁ = m ∧ A.isValid e' m' then (pS s₁).toReal * (pE e').toReal else 0 := by
      have hterm :
          (msgKeyPMF A pS pE (m, e)).toReal =
            ∑ s₁ : S,
              if A.enc e s₁ = m ∧ A.isValid e m' then (pS s₁).toReal * (pE e).toReal else 0 := by
        rw [msgKeyPMF_apply_toReal]
        refine Finset.sum_congr rfl fun s₁ _ ↦ by simp [hv']
      rw [hterm]
      exact Finset.single_le_sum
        (f := fun e' : E ↦ ∑ s₁ : S,
          if A.enc e' s₁ = m ∧ A.isValid e' m' then (pS s₁).toReal * (pE e').toReal else 0)
        (fun e' _ ↦ Finset.sum_nonneg fun s₁ _ ↦ by
          split_ifs
          · exact mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
          · exact le_rfl)
        (Finset.mem_univ e)
    exact hsingle.trans (Finset.le_sup' (f := fun m'' : M ↦ ∑ e' : E, ∑ s₁ : S,
      if A.enc e' s₁ = m ∧ A.isValid e' m'' then (pS s₁).toReal * (pE e').toReal else 0) hm'_mem)

/-- `substitutionProb` is nonnegative. -/
theorem substitutionProb_nonneg {S M E : Type*} [Fintype S] [Fintype M] [DecidableEq M]
    [Fintype E] (A : AuthCode S M E) (pS : PMF S) (pE : PMF E) (hS : 2 ≤ Fintype.card S) :
    0 ≤ substitutionProb A pS pE hS :=
  Finset.sum_nonneg fun m _ ↦ substMsgContribution_nonneg A pS pE hS m

/-- `substitutionProb` is strictly positive whenever `2 ≤ |S|`. -/
theorem substitutionProb_pos {S M E : Type*} [Fintype S] [Fintype M] [DecidableEq M] [Fintype E]
    (A : AuthCode S M E) (pS : PMF S) (pE : PMF E) (hS : 2 ≤ Fintype.card S) :
    0 < substitutionProb A pS pE hS := by
  obtain ⟨⟨m₀, e₀⟩, hme₀⟩ := (msgKeyPMF A pS pE).support_nonempty
  have hpos : 0 < (msgKeyPMF A pS pE (m₀, e₀)).toReal :=
    ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hme₀) ((msgKeyPMF A pS pE).apply_ne_top _)
  have hle : (msgKeyPMF A pS pE (m₀, e₀)).toReal ≤ substMsgContribution A pS pE hS m₀ :=
    msgKeyPMF_le_substMsgContribution A pS pE hS m₀ e₀
  have hsum : substMsgContribution A pS pE hS m₀ ≤ substitutionProb A pS pE hS :=
    Finset.single_le_sum (f := substMsgContribution A pS pE hS)
      (fun m _ ↦ substMsgContribution_nonneg A pS pE hS m) (Finset.mem_univ m₀)
  exact lt_of_lt_of_le hpos (hle.trans hsum)

/-- `substitutionProb` never exceeds `1`. -/
theorem substitutionProb_le_one {S M E : Type*} [Fintype S] [Fintype M] [DecidableEq M]
    [Fintype E] (A : AuthCode S M E) (pS : PMF S) (pE : PMF E) (hS : 2 ≤ Fintype.card S) :
    substitutionProb A pS pE hS ≤ 1 := by
  classical
  set ρ := msgKeyPMF A pS pE
  have hle : ∀ m : M, substMsgContribution A pS pE hS m ≤ (ρ.map Prod.fst m).toReal := by
    intro m
    refine Finset.sup'_le _ _ fun m' _ ↦ ?_
    rw [PMF.map_fst_apply_fintype, ENNReal.toReal_sum fun e _ ↦ ρ.apply_ne_top (m, e)]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    rw [msgKeyPMF_apply_toReal]
    refine Finset.sum_le_sum fun s _ ↦ ?_
    by_cases h1 : A.enc e s = m
    · by_cases h2 : A.isValid e m'
      · simp [h1, h2]
      · simp only [h1, h2, and_false, ↓reduceIte]
        exact mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    · simp [h1]
  calc substitutionProb A pS pE hS
      = ∑ m : M, substMsgContribution A pS pE hS m := rfl
    _ ≤ ∑ m : M, (ρ.map Prod.fst m).toReal := Finset.sum_le_sum fun m _ ↦ hle m
    _ = 1 := (ρ.map Prod.fst).sum_toReal_eq_one

/-- **Simmons' substitution lower bound** (log form): whenever `2 ≤ |S|`,
`-H₂(E | M) ≤ log₂ P_S` for arbitrary source and key distributions `pS` and `pE`. -/
theorem simmons_substitution_logb_bound {S M E : Type*}
    [Fintype S] [MeasurableSpace S]
    [Fintype M] [DecidableEq M] [MeasurableSpace M] [MeasurableSingletonClass M]
    [Fintype E] [MeasurableSpace E] [MeasurableSingletonClass E]
    (A : AuthCode S M E) (pS : PMF S) (pE : PMF E) (hS : 2 ≤ Fintype.card S) :
    -authKeyCondEntropyBits A pS pE ≤ Real.logb 2 (substitutionProb A pS pE hS) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hPS_pos : 0 < substitutionProb A pS pE hS := substitutionProb_pos A pS pE hS
  set ρ := msgKeyPMF A pS pE
  set pM := ρ.map Prod.fst
  have hpM_row : ∀ m : M, (pM m).toReal = ∑ e : E, (ρ (m, e)).toReal := fun m ↦ by
    rw [PMF.map_fst_apply_fintype, ENNReal.toReal_sum fun e _ ↦ ρ.apply_ne_top (m, e)]
  have hcond : authKeyCondEntropyBits A pS pE * Real.log 2 =
      ∑ m : M, ∑ e : E, (ρ (m, e)).toReal * Real.log ((pM m).toReal / (ρ (m, e)).toReal) :=
    authKeyCondEntropyBits_mul_log_two A pS pE
  have hstep1 :
      -authKeyCondEntropyBits A pS pE * Real.log 2 ≤
        ∑ m : M, (pM m).toReal * Real.log (substMsgContribution A pS pE hS m / (pM m).toReal) := by
    rw [neg_mul, hcond, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    rw [← Finset.sum_neg_distrib,
      show (pM m).toReal * Real.log (substMsgContribution A pS pE hS m / (pM m).toReal) =
        ∑ e : E, (ρ (m, e)).toReal *
          Real.log (substMsgContribution A pS pE hS m / (pM m).toReal) by
        rw [← Finset.sum_mul, ← hpM_row m]]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    by_cases hme : (ρ (m, e)).toReal = 0
    · simp [hme]
    · have hme_pos : 0 < (ρ (m, e)).toReal :=
        lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hme)
      have hpM_pos : 0 < (pM m).toReal := by
        rw [hpM_row m]
        exact lt_of_lt_of_le hme_pos (Finset.single_le_sum (f := fun e' ↦ (ρ (m, e')).toReal)
          (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ e))
      have hneg_log : -((ρ (m, e)).toReal * Real.log ((pM m).toReal / (ρ (m, e)).toReal)) =
          (ρ (m, e)).toReal * Real.log ((ρ (m, e)).toReal / (pM m).toReal) := by
        rw [Real.log_div hpM_pos.ne' hme_pos.ne', Real.log_div hme_pos.ne' hpM_pos.ne']
        ring
      rw [hneg_log]
      refine mul_le_mul_of_nonneg_left ?_ hme_pos.le
      refine Real.log_le_log (div_pos hme_pos hpM_pos) ?_
      exact div_le_div_of_nonneg_right
        (msgKeyPMF_le_substMsgContribution A pS pE hS m e) hpM_pos.le
  have hsum_le :
      ∑ m : M, (pM m).toReal * (substMsgContribution A pS pE hS m / (pM m).toReal) ≤
        substitutionProb A pS pE hS := by
    change ∑ m : M, (pM m).toReal * (substMsgContribution A pS pE hS m / (pM m).toReal) ≤
      ∑ m : M, substMsgContribution A pS pE hS m
    refine Finset.sum_le_sum fun m _ ↦ ?_
    by_cases hm : (pM m).toReal = 0
    · rw [hm, zero_mul]
      exact substMsgContribution_nonneg A pS pE hS m
    · rw [mul_div_cancel₀ _ hm]
  have hstep2 :
      ∑ m : M, (pM m).toReal * Real.log (substMsgContribution A pS pE hS m / (pM m).toReal) ≤
        Real.log (substitutionProb A pS pE hS) := by
    refine sum_mul_log_le_log_of_sum_mul_le Finset.univ
      (fun m ↦ (pM m).toReal)
      (fun m ↦ substMsgContribution A pS pE hS m / (pM m).toReal)
      (fun _ _ ↦ ENNReal.toReal_nonneg) pM.sum_toReal_eq_one ?_ hPS_pos hsum_le
    intro m _ hm
    have hpM_pos : 0 < (pM m).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hm)
    rw [hpM_row m] at hm
    obtain ⟨e, _, he⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
    have hme_pos : 0 < (ρ (m, e)).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm he)
    have hSm_pos : 0 < substMsgContribution A pS pE hS m :=
      lt_of_lt_of_le hme_pos (msgKeyPMF_le_substMsgContribution A pS pE hS m e)
    exact div_pos hSm_pos hpM_pos
  rw [Real.logb, le_div_iff₀ hlog2_pos]
  exact hstep1.trans hstep2

/-- **Simmons' substitution lower bound** (exponential form): whenever `2 ≤ |S|`,
`2 ^ (-H₂(E | M)) ≤ substitutionProb A pS pE hS` for arbitrary `pS` and `pE`. -/
theorem simmons_substitution_bound {S M E : Type*}
    [Fintype S] [MeasurableSpace S]
    [Fintype M] [DecidableEq M] [MeasurableSpace M] [MeasurableSingletonClass M]
    [Fintype E] [MeasurableSpace E] [MeasurableSingletonClass E]
    (A : AuthCode S M E) (pS : PMF S) (pE : PMF E) (hS : 2 ≤ Fintype.card S) :
    (2 : ℝ) ^ (-authKeyCondEntropyBits A pS pE) ≤ substitutionProb A pS pE hS := by
  have hPS_pos : 0 < substitutionProb A pS pE hS := substitutionProb_pos A pS pE hS
  calc (2 : ℝ) ^ (-authKeyCondEntropyBits A pS pE)
      ≤ (2 : ℝ) ^ (Real.logb 2 (substitutionProb A pS pE hS)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (simmons_substitution_logb_bound A pS pE hS)
    _ = substitutionProb A pS pE hS := Real.rpow_logb (by norm_num) (by norm_num) hPS_pos

/-! ### 4. Simmons product bound and Stinson's key-cardinality lower bounds -/

/-- Upper bound `H₂(E) ≤ log₂ |E|` written in reciprocal exponential form:
`|E|⁻¹ ≤ 2 ^ (-H₂(E))`. -/
theorem inv_card_le_two_rpow_neg_authKeyEntropyBits {S M E : Type*}
    [MeasurableSpace S] [MeasurableSpace M]
    [Fintype E] [Nonempty E] [MeasurableSpace E] [MeasurableSingletonClass E]
    (A : AuthCode S M E) (pS : PMF S) (pE : PMF E) :
    (Fintype.card E : ℝ)⁻¹ ≤ (2 : ℝ) ^ (-authKeyEntropyBits A pS pE) := by
  have hE_pos : (0 : ℝ) < (Fintype.card E : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hH_le : authKeyEntropyBits A pS pE ≤ Real.logb 2 (Fintype.card E) := by
    rw [authKeyEntropyBits_def]
    exact measureEntropyBits_le_logb_card (measurable_snd.comp measurable_snd).aemeasurable
  calc (Fintype.card E : ℝ)⁻¹
      = ((2 : ℝ) ^ (Real.logb 2 (Fintype.card E)))⁻¹ := by
        rw [Real.rpow_logb (by norm_num) (by norm_num) hE_pos]
    _ = (2 : ℝ) ^ (-Real.logb 2 (Fintype.card E)) := (Real.rpow_neg (by norm_num) _).symm
    _ ≤ (2 : ℝ) ^ (-authKeyEntropyBits A pS pE) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg hH_le)

/-- **Simmons' product bound**: combining `simmons_impersonation_bound` and
`simmons_substitution_bound` via `H₂(E) = I₂(M; E) + H₂(E | M)` gives
`2 ^ (-H₂(E)) ≤ P_I * P_S`. -/
theorem simmons_product_bound {S M E : Type*}
    [Fintype S] [MeasurableSpace S]
    [Fintype M] [Nonempty M] [DecidableEq M] [MeasurableSpace M] [MeasurableSingletonClass M]
    [Fintype E] [MeasurableSpace E] [MeasurableSingletonClass E]
    (A : AuthCode S M E) (pS : PMF S) (pE : PMF E) (hS : 2 ≤ Fintype.card S) :
    (2 : ℝ) ^ (-authKeyEntropyBits A pS pE) ≤
      impersonationProb A pE * substitutionProb A pS pE hS := by
  have hexp :
      -authKeyEntropyBits A pS pE =
        -authMutualInfoBits A pS pE + -authKeyCondEntropyBits A pS pE := by
    rw [authKeyEntropyBits_eq_add A pS pE]
    ring
  rw [hexp, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  exact mul_le_mul (simmons_impersonation_bound A pS pE)
    (simmons_substitution_bound A pS pE hS)
    (Real.rpow_nonneg (by norm_num) _)
    (impersonationProb_nonneg A pE)

/-- **Stinson's product key-space lower bound** (measurable-space-free):
`|E|⁻¹ ≤ impersonationProb A pE * substitutionProb A pS pE hS`. -/
theorem stinson_keyCard_product_lower_bound {S M E : Type*}
    [Fintype S] [Fintype M] [Nonempty M] [DecidableEq M] [Fintype E]
    (A : AuthCode S M E) (pS : PMF S) (pE : PMF E) (hS : 2 ≤ Fintype.card S) :
    (Fintype.card E : ℝ)⁻¹ ≤ impersonationProb A pE * substitutionProb A pS pE hS := by
  let _ : MeasurableSpace S := ⊤
  let _ : MeasurableSpace M := ⊤
  let _ : MeasurableSpace E := ⊤
  have _ : MeasurableSingletonClass M := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass E := ⟨fun _ ↦ trivial⟩
  have _ : Nonempty E := pE.support_nonempty.nonempty
  exact (inv_card_le_two_rpow_neg_authKeyEntropyBits A pS pE).trans
    (simmons_product_bound A pS pE hS)

/-- **Simmons–Stinson square-root key-space lower bound**:
`(√|E|)⁻¹ ≤ max (impersonationProb A pE) (substitutionProb A pS pE hS)`. -/
theorem stinson_keyCard_lower_bound {S M E : Type*}
    [Fintype S] [Fintype M] [Nonempty M] [DecidableEq M] [Fintype E]
    (A : AuthCode S M E) (pS : PMF S) (pE : PMF E) (hS : 2 ≤ Fintype.card S) :
    (Real.sqrt (Fintype.card E : ℝ))⁻¹ ≤
      max (impersonationProb A pE) (substitutionProb A pS pE hS) := by
  set Mmax := max (impersonationProb A pE) (substitutionProb A pS pE hS)
  have hMmax_nn : 0 ≤ Mmax := le_trans (impersonationProb_nonneg A pE) (le_max_left _ _)
  have hsq : ((Real.sqrt (Fintype.card E : ℝ))⁻¹) ^ 2 ≤ Mmax ^ 2 := by
    rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg _), sq]
    exact (stinson_keyCard_product_lower_bound A pS pE hS).trans
      (mul_le_mul (le_max_left _ _) (le_max_right _ _)
        (substitutionProb_nonneg A pS pE hS) hMmax_nn)
  exact le_of_sq_le_sq hsq hMmax_nn

/-! ### 5. Tightness of the strongly 2-universal affine authentication code -/

/-- The strongly 2-universal affine authentication code over a semiring (in particular a finite
field) `F`: key `(a, b) : F × F` encodes source `s : F` as `(s, a * s + b) : F × F`. -/
def affineAuthCode (F : Type*) [Semiring F] : AuthCode F (F × F) (F × F) where
  enc e s := (s, e.1 * s + e.2)
  enc_injective _ _ _ h := congrArg Prod.fst h

/-- Validity characterization for `affineAuthCode F`: `(s, t)` is valid under `(a, b)` iff
`a * s + b = t`. -/
theorem affineAuthCode_isValid_iff {F : Type*} [Semiring F] (e m : F × F) :
    (affineAuthCode F).isValid e m ↔ e.1 * m.1 + e.2 = m.2 := by
  constructor
  · rintro ⟨s, hs⟩
    change (s, e.1 * s + e.2) = (m.1, m.2) at hs
    obtain ⟨rfl, ht⟩ := Prod.mk.inj hs
    exact ht
  · intro ht
    exact ⟨m.1, Prod.ext rfl ht⟩

/-- Exact impersonation probability `|F|⁻¹` for `affineAuthCode F` under uniform keys. -/
theorem affineAuthCode_impersonationProb (F : Type*) [Field F] [Fintype F] :
    impersonationProb (affineAuthCode F) (PMF.uniformFintype (F × F)) =
      (Fintype.card F : ℝ)⁻¹ := by
  classical
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hmsg : ∀ m : F × F,
      ∑ e : F × F, (if (affineAuthCode F).isValid e m then
          (PMF.uniformFintype (F × F) e).toReal else 0) = (Fintype.card F : ℝ)⁻¹ := by
    intro ⟨s, t⟩
    rw [Fintype.sum_prod_type]
    have hinner : ∀ a : F,
        ∑ b : F, (if (affineAuthCode F).isValid (a, b) (s, t) then
            (PMF.uniformFintype (F × F) (a, b)).toReal else 0) =
          ((Fintype.card F : ℝ) * (Fintype.card F : ℝ))⁻¹ := by
      intro a
      have heq : ∀ b : F,
          (if (affineAuthCode F).isValid (a, b) (s, t) then
              (PMF.uniformFintype (F × F) (a, b)).toReal else 0) =
            if b = t - a * s then ((Fintype.card F : ℝ) * (Fintype.card F : ℝ))⁻¹ else 0 := by
        intro b
        have hiff : (affineAuthCode F).isValid (a, b) (s, t) ↔ b = t - a * s := by
          rw [affineAuthCode_isValid_iff]
          exact ⟨fun h ↦ eq_sub_of_add_eq' h, fun h ↦ by rw [h]; ring⟩
        simp only [hiff, PMF.uniformFintype_apply, ENNReal.toReal_inv, Fintype.card_prod,
          Nat.cast_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast]
      simp_rw [heq]
      simp
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hq_ne : (Fintype.card F : ℝ) ≠ 0 := hq_pos.ne'
    field_simp
  rw [impersonationProb_def]
  simp_rw [hmsg]
  exact Finset.sup'_const _ _

/-- Exact substitution probability `|F|⁻¹` for `affineAuthCode F` under uniform keys and any
source distribution `pS`. -/
theorem affineAuthCode_substitutionProb (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (pS : PMF F) :
    substitutionProb (affineAuthCode F) pS (PMF.uniformFintype (F × F)) Fintype.one_lt_card =
      (Fintype.card F : ℝ)⁻¹ := by
  classical
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hq_ne : (Fintype.card F : ℝ) ≠ 0 := hq_pos.ne'
  set c : ℝ := ((Fintype.card F : ℝ) * (Fintype.card F : ℝ))⁻¹
  have hkey_prob : ∀ e : F × F, (PMF.uniformFintype (F × F) e).toReal = c := fun e ↦ by
    simp [c, PMF.uniformFintype_apply, ENNReal.toReal_inv, Fintype.card_prod,
      Nat.cast_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast]
  have hpair : ∀ (s₁ t₁ s₂ t₂ : F), (s₂, t₂) ≠ (s₁, t₁) →
      (∑ e : F × F, ∑ s : F,
        if (affineAuthCode F).enc e s = (s₁, t₁) ∧ (affineAuthCode F).isValid e (s₂, t₂)
        then (pS s).toReal * (PMF.uniformFintype (F × F) e).toReal else 0) =
        if s₁ = s₂ then 0 else (pS s₁).toReal * c := by
    intro s₁ t₁ s₂ t₂ hne
    have hs_collapse : ∀ e : F × F,
        (∑ s : F,
          if (affineAuthCode F).enc e s = (s₁, t₁) ∧ (affineAuthCode F).isValid e (s₂, t₂)
          then (pS s).toReal * (PMF.uniformFintype (F × F) e).toReal else 0) =
          if e.1 * s₁ + e.2 = t₁ ∧ e.1 * s₂ + e.2 = t₂ then (pS s₁).toReal * c else 0 := by
      intro e
      have hterm : ∀ s : F,
          (if (affineAuthCode F).enc e s = (s₁, t₁) ∧ (affineAuthCode F).isValid e (s₂, t₂)
            then (pS s).toReal * (PMF.uniformFintype (F × F) e).toReal else 0) =
            if s = s₁ then
              (if e.1 * s₁ + e.2 = t₁ ∧ e.1 * s₂ + e.2 = t₂ then (pS s₁).toReal * c else 0)
            else 0 := by
        intro s
        by_cases hss : s = s₁
        · subst hss
          have hcond :
              ((affineAuthCode F).enc e s = (s, t₁) ∧ (affineAuthCode F).isValid e (s₂, t₂)) ↔
                (e.1 * s + e.2 = t₁ ∧ e.1 * s₂ + e.2 = t₂) := by
            rw [affineAuthCode_isValid_iff]
            simp [affineAuthCode]
          simp only [hcond, ↓reduceIte, hkey_prob e]
        · have hfalse : ¬ ((affineAuthCode F).enc e s = (s₁, t₁) ∧
              (affineAuthCode F).isValid e (s₂, t₂)) := fun h ↦ hss (congrArg Prod.fst h.1)
          simp [hss, hfalse]
      simp_rw [hterm]
      simp
    simp_rw [hs_collapse]
    by_cases hs12 : s₁ = s₂
    · subst hs12
      have ht_ne : t₂ ≠ t₁ := fun ht ↦ hne (Prod.ext rfl ht)
      rw [ite_eq_left rfl]
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      rw [ite_eq_right]
      rintro ⟨h1, h2⟩
      exact ht_ne (h2.symm.trans h1)
    · rw [ite_eq_right hs12]
      have hsub_ne : s₁ - s₂ ≠ 0 := sub_ne_zero.mpr hs12
      let a₀ : F := (t₁ - t₂) * (s₁ - s₂)⁻¹
      let b₀ : F := t₁ - a₀ * s₁
      have huniq : ∀ e : F × F, (e.1 * s₁ + e.2 = t₁ ∧ e.1 * s₂ + e.2 = t₂) ↔ e = (a₀, b₀) := by
        intro ⟨a, b⟩
        constructor
        · rintro ⟨h1, h2⟩
          have ha_mul : a * (s₁ - s₂) = t₁ - t₂ := by linear_combination h1 - h2
          have ha : a = a₀ := by
            dsimp only [a₀]
            rw [← ha_mul, mul_assoc, mul_inv_cancel₀ hsub_ne, mul_one]
          have hb : b = b₀ := by
            dsimp only [b₀]
            rw [← ha]
            linear_combination h1
          exact Prod.ext ha hb
        · intro he
          rw [he]
          refine ⟨by dsimp only [b₀]; ring, ?_⟩
          have ha_mul : a₀ * (s₁ - s₂) = t₁ - t₂ := by
            dsimp only [a₀]
            rw [mul_assoc, inv_mul_cancel₀ hsub_ne, mul_one]
          dsimp only [b₀]
          linear_combination -ha_mul
      simp_rw [huniq]
      simp
  have hsup : ∀ m : F × F,
      substMsgContribution (affineAuthCode F) pS (PMF.uniformFintype (F × F))
        Fintype.one_lt_card m = (pS m.1).toReal * c := by
    intro ⟨s₁, t₁⟩
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun ⟨s₂, t₂⟩ hm' ↦ ?_
      have hne : (s₂, t₂) ≠ (s₁, t₁) := (Finset.mem_erase.mp hm').1
      rw [hpair s₁ t₁ s₂ t₂ hne]
      split_ifs
      · exact mul_nonneg ENNReal.toReal_nonneg (by positivity)
      · exact le_rfl
    · obtain ⟨s₂, hs₂⟩ : ∃ s₂ : F, s₂ ≠ s₁ := exists_ne s₁
      have hm'_mem : (s₂, t₁) ∈ Finset.univ.erase (s₁, t₁) :=
        Finset.mem_erase.mpr ⟨fun h ↦ hs₂ (congrArg Prod.fst h), Finset.mem_univ _⟩
      have hge := Finset.le_sup' (f := fun m' : F × F ↦ ∑ e : F × F, ∑ s : F,
        if (affineAuthCode F).enc e s = (s₁, t₁) ∧ (affineAuthCode F).isValid e m'
        then (pS s).toReal * (PMF.uniformFintype (F × F) e).toReal else 0) hm'_mem
      rw [hpair s₁ t₁ s₂ t₁ (fun h ↦ hs₂ (congrArg Prod.fst h)), ite_eq_right hs₂.symm] at hge
      exact hge
  change ∑ m : F × F,
    substMsgContribution (affineAuthCode F) pS (PMF.uniformFintype (F × F))
      Fintype.one_lt_card m = (Fintype.card F : ℝ)⁻¹
  simp_rw [hsup, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum, ← Finset.sum_mul, pS.sum_toReal_eq_one, one_mul]
  dsimp only [c]
  field_simp

/-- **Stinson '90 / Wegman–Carter tightness theorem**: over any finite field `F`, the affine
authentication code under uniform keys and any source distribution `pS` attains exact equality
in the impersonation, substitution, and square-root key-space bounds:
`P_I = P_S = |F|⁻¹ = (√|F × F|)⁻¹`. -/
theorem stronglyUniversal_authCode_tight (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (pS : PMF F) :
    impersonationProb (affineAuthCode F) (PMF.uniformFintype (F × F)) =
        (Fintype.card F : ℝ)⁻¹ ∧
      substitutionProb (affineAuthCode F) pS (PMF.uniformFintype (F × F)) Fintype.one_lt_card =
        (Fintype.card F : ℝ)⁻¹ ∧
      max (impersonationProb (affineAuthCode F) (PMF.uniformFintype (F × F)))
          (substitutionProb (affineAuthCode F) pS (PMF.uniformFintype (F × F))
            Fintype.one_lt_card) =
        (Real.sqrt (Fintype.card (F × F) : ℝ))⁻¹ := by
  have hPI := affineAuthCode_impersonationProb F
  have hPS := affineAuthCode_substitutionProb F pS
  refine ⟨hPI, hPS, ?_⟩
  rw [hPI, hPS, max_self, Fintype.card_prod, Nat.cast_mul, ← sq, Real.sqrt_sq (Nat.cast_nonneg _)]

/-- Exact base-2 entropies for `affineAuthCode F` under uniform keys and arbitrary `pS`:
`H₂(E) = 2 log₂ |F|`, `H₂(E | M) = log₂ |F|`, and `I₂(M; E) = log₂ |F|`, showing that
`simmons_impersonation_bound` and `simmons_substitution_bound` are individually tight. -/
theorem affineAuthCode_entropies (F : Type*) [Field F] [Fintype F]
    [MeasurableSpace F] [MeasurableSingletonClass F] (pS : PMF F) :
    authKeyEntropyBits (affineAuthCode F) pS (PMF.uniformFintype (F × F)) =
        2 * Real.logb 2 (Fintype.card F) ∧
      authKeyCondEntropyBits (affineAuthCode F) pS (PMF.uniformFintype (F × F)) =
        Real.logb 2 (Fintype.card F) ∧
      authMutualInfoBits (affineAuthCode F) pS (PMF.uniformFintype (F × F)) =
        Real.logb 2 (Fintype.card F) := by
  classical
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hq_ne : (Fintype.card F : ℝ) ≠ 0 := hq_pos.ne'
  have hHE : authKeyEntropyBits (affineAuthCode F) pS (PMF.uniformFintype (F × F)) =
      2 * Real.logb 2 (Fintype.card F) := by
    rw [authKeyEntropyBits_eq_pmfShannonEntropyReal,
      (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype (F × F))).mpr rfl,
      Fintype.card_prod, Nat.cast_mul, Real.log_mul hq_ne hq_ne, Real.logb]
    ring
  have hPI := affineAuthCode_impersonationProb F
  have hPS := affineAuthCode_substitutionProb F pS
  have hlog_inv : Real.logb 2 ((Fintype.card F : ℝ)⁻¹) = -Real.logb 2 (Fintype.card F) := by
    rw [Real.logb_inv]
  have hMI_ge : Real.logb 2 (Fintype.card F) ≤
      authMutualInfoBits (affineAuthCode F) pS (PMF.uniformFintype (F × F)) := by
    have h := simmons_impersonation_logb_bound (affineAuthCode F) pS (PMF.uniformFintype (F × F))
    rw [hPI, hlog_inv] at h
    linarith
  have hCond_ge : Real.logb 2 (Fintype.card F) ≤
      authKeyCondEntropyBits (affineAuthCode F) pS (PMF.uniformFintype (F × F)) := by
    have h := simmons_substitution_logb_bound (affineAuthCode F) pS
      (PMF.uniformFintype (F × F)) Fintype.one_lt_card
    rw [hPS, hlog_inv] at h
    linarith
  have hsum := authKeyEntropyBits_eq_add (affineAuthCode F) pS (PMF.uniformFintype (F × F))
  exact ⟨hHE, by linarith, by linarith⟩

/-! ### 6. Bridge to `Cslib.Crypto` one-time MAC unforgeability -/

/-- The tag map `fun (a, b) s ↦ a * s + b` underlying `affineAuthCode F` yields a
`|F|⁻¹`-unforgeable one-time MAC against arbitrary adaptive two-stage adversaries in
`Cslib.Crypto.oneTimeForgeExperiment`. -/
theorem affineAuthCode_oneTimeForge_le {F σ : Type} [Field F] [Fintype F] [DecidableEq F]
    (Adv : Cslib.Crypto.TwoStage Unit F F (F × F) σ) :
    Cslib.ProbComp.eval
      (Cslib.Crypto.oneTimeForgeExperiment (Cslib.ProbComp.uniform (F × F))
        (fun k s ↦ pure ((affineAuthCode F).enc k s).2)
        (fun k s t ↦ decide (((affineAuthCode F).enc k s).2 = t))
        (Adv.choose ()) Adv.guess) true ≤ (Fintype.card F : ℝ≥0∞)⁻¹ := by
  have hduf := Cslib.Probability.IsDeltaUniversalHash.of_card_le
    (ι := F) (X := F) (Y := F) (hash := fun a s : F ↦ a * s) (c := 1) fun s₁ s₂ hne d ↦ by
    have hsub : s₁ - s₂ ≠ 0 := sub_ne_zero.mpr hne
    have hfilt : (Finset.univ.filter fun a : F ↦ a * s₁ - a * s₂ = d) = {d * (s₁ - s₂)⁻¹} := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro h
        have h' : a * (s₁ - s₂) = d := by linear_combination h
        rw [← h', mul_assoc, mul_inv_cancel₀ hsub, mul_one]
      · rintro rfl
        have h' : d * (s₁ - s₂)⁻¹ * (s₁ - s₂) = d := by
          rw [mul_assoc, inv_mul_cancel₀ hsub, mul_one]
        linear_combination h'
    rw [hfilt, Finset.card_singleton]
  have hpuf : Cslib.Crypto.UHF.IsPairwiseUnpredictable
      (fun k s ↦ ((affineAuthCode F).enc k s).2) (Fintype.card F : ℝ≥0∞)⁻¹ := by
    rw [Nat.cast_one, one_div] at hduf
    exact Cslib.Crypto.UHF.isPairwiseUnpredictable_add_uniform hduf
  exact Cslib.Crypto.oneTimeForgeExperiment_hash_le hpuf Adv

/-! ### 7. Non-vacuity witness over `ZMod 5` -/

/-- Concrete non-vacuity and sharpness witness over `ZMod 5`: `affineAuthCode (ZMod 5)` under
uniform keys `(a, b) ∈ ZMod 5 × ZMod 5` and uniform source `s ∈ ZMod 5` satisfies all headline
bounds (including Simmons' exponential bounds and Stinson's key-size bound) and achieves exact
equality `P_I = P_S = 1 / 5 = 1 / √25`. -/
example :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let _ : MeasurableSpace (ZMod 5) := ⊤
    let A := affineAuthCode (ZMod 5)
    let pS := PMF.uniformFintype (ZMod 5)
    let pE := PMF.uniformFintype (ZMod 5 × ZMod 5)
    have hS : 2 ≤ Fintype.card (ZMod 5) := by decide
    impersonationProb A pE = (1 : ℝ) / 5 ∧
      substitutionProb A pS pE hS = (1 : ℝ) / 5 ∧
      max (impersonationProb A pE) (substitutionProb A pS pE hS) = (Real.sqrt 25)⁻¹ ∧
      (Real.sqrt 25)⁻¹ = (1 : ℝ) / 5 ∧
      (2 : ℝ) ^ (-authMutualInfoBits A pS pE) ≤ impersonationProb A pE ∧
      (2 : ℝ) ^ (-authKeyCondEntropyBits A pS pE) ≤ substitutionProb A pS pE hS ∧
      (2 : ℝ) ^ (-authKeyEntropyBits A pS pE) ≤
        impersonationProb A pE * substitutionProb A pS pE hS ∧
      (Fintype.card (ZMod 5) : ℝ) / (Fintype.card (ZMod 5 × ZMod 5) : ℝ) ≤
        impersonationProb A pE ∧
      (Real.sqrt (Fintype.card (ZMod 5 × ZMod 5) : ℝ))⁻¹ ≤
        max (impersonationProb A pE) (substitutionProb A pS pE hS) := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let _ : MeasurableSpace (ZMod 5) := ⊤
  have _ : MeasurableSingletonClass (ZMod 5) := ⟨fun _ ↦ trivial⟩
  have htight := stronglyUniversal_authCode_tight (ZMod 5) (PMF.uniformFintype (ZMod 5))
  have hcard : (Fintype.card (ZMod 5) : ℝ) = 5 := by simp [ZMod.card]
  have hcard2 : (Fintype.card (ZMod 5 × ZMod 5) : ℝ) = 25 := by
    simp [Fintype.card_prod, ZMod.card]
  have hsqrt : (Real.sqrt 25)⁻¹ = (1 : ℝ) / 5 := by
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  refine ⟨?_, ?_, ?_, hsqrt,
    simmons_impersonation_bound (affineAuthCode (ZMod 5)) (PMF.uniformFintype (ZMod 5))
      (PMF.uniformFintype (ZMod 5 × ZMod 5)),
    simmons_substitution_bound (affineAuthCode (ZMod 5)) (PMF.uniformFintype (ZMod 5))
      (PMF.uniformFintype (ZMod 5 × ZMod 5)) (by decide),
    simmons_product_bound (affineAuthCode (ZMod 5)) (PMF.uniformFintype (ZMod 5))
      (PMF.uniformFintype (ZMod 5 × ZMod 5)) (by decide),
    impersonationProb_ge_card_div (affineAuthCode (ZMod 5)) (PMF.uniformFintype (ZMod 5 × ZMod 5)),
    stinson_keyCard_lower_bound (affineAuthCode (ZMod 5)) (PMF.uniformFintype (ZMod 5))
      (PMF.uniformFintype (ZMod 5 × ZMod 5)) (by decide)⟩
  · simpa [hcard, one_div] using htight.1
  · simpa [hcard, one_div] using htight.2.1
  · simpa [hcard2] using htight.2.2

end PaperLib.InformationTheory.Cryptography.AuthenticationCode

end
