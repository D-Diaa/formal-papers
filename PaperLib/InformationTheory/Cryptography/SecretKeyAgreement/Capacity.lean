/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Cryptography.SecretKeyAgreement.Basic
public import PaperLib.InformationTheory.Cryptography.SecretKeyAgreement.PublicDiscussion

import PaperLib.InformationTheory.Cryptography.SecretKeyAgreement.BinarySymmetric
import PaperLib.InformationTheory.Entropy.Continuity
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Intrinsic Information and the Secret-Key Capacity of Public Discussion

The Maurer–Wolf intrinsic information `intrinsicInfo2`, the finite-blocklength and asymptotic
converse for multi-round public-discussion secret-key agreement (`R ≤ intrinsicInfo2 P`, for
both strong and weak secrecy), and the exact secret-key capacity `I₂(X; Y | Z)` of degraded
sources `X → Y → Z`.

## Main definitions

* `intrinsicInfo2`: $I(X; Y \downarrow Z) = \inf_{W} I_2(X; Y \mid \bar Z)$ over all discrete
  channels `W : Z → PMF (Fin (k + 1))` applied to Eve's observation.
* `IsAchievableRate`, `IsWeaklyAchievableRate`: operational secret-key rates of public
  discussion with strong (statistical-distance) and weak (entropy-gap) secrecy.
* `secretKeyCapacity`, `weakSecretKeyCapacity`: the corresponding capacities.

## Main results

* `intrinsicInfo2_nonneg`, `intrinsicInfo2_le_mutualInfo2`, `intrinsicInfo2_le_condMutualInfo2`.
* `publicDiscussionSKA_rate_le_channel`: finite-blocklength converse
  `H₂(K_A) - I₂(K_A; Z^m, M) - Fano ≤ m · I₂(X; Y | Z̄)` for every channel `Z → Z̄`.
* `ska_converse_le_intrinsicInfo2`, `weak_ska_converse_le_intrinsicInfo2`,
  `secretKeyCapacity_le_intrinsicInfo2`.
* `secretKeyCapacity_of_markov`: for `X → Y → Z`, both the one-way and the public-discussion
  secret-key capacities equal `I₂(X; Y | Z)`.

## References

* U. M. Maurer, *Secret key agreement by public discussion from common information*, IEEE
  Trans. Inf. Theory **39** (1993), no. 3, 733–742, `doi:10.1109/18.256484`.
* R. Ahlswede and I. Csiszár, *Common randomness in information theory and cryptography. I.
  Secret sharing*, IEEE Trans. Inf. Theory **39** (1993), no. 4, 1121–1132,
  `doi:10.1109/18.243431`.
* U. M. Maurer and S. Wolf, *Unconditionally secure key agreement and the intrinsic conditional
  information*, IEEE Trans. Inf. Theory **45** (1999), no. 2, 499–514, `doi:10.1109/18.748999`.
-/

public section
noncomputable section

open scoped BigOperators ENNReal NNReal
open Filter Set
open _root_.InformationTheory

namespace PaperLib.InformationTheory.Cryptography.SecretKeyAgreement

open MutualInfoChain PublicDiscussionSKAProtocol

/-! ### 1. Intrinsic information -/

section Intrinsic

variable {Ω X Y Z α β : Type*}

private lemma log_two_pos'' : 0 < Real.log 2 := Real.log_pos (by norm_num)

private lemma discreteMutualInfo_map [Fintype α] [Fintype β] (P : PMF Ω) (G : Ω → X × Y × Z)
    (A : X × Y × Z → α) (B : X × Y × Z → β) :
    discreteMutualInfo (P.map G) A B = discreteMutualInfo P (A ∘ G) (B ∘ G) := by
  simp only [discreteMutualInfo_def, PMF.map_comp]
  rfl

/-- **Maurer–Wolf intrinsic information** (in bits)
$I(X; Y \downarrow Z) = \inf_{W} I_2(X; Y \mid \bar Z)$, where `Z̄ = W(Z)` ranges over all
discrete channels `W : Z → PMF (Fin (k + 1))` applied to Eve's observation (every finite
nonempty output alphabet is covered up to equivalence). -/
def intrinsicInfo2 [Fintype X] [Fintype Y] (P : PMF (X × Y × Z)) : ℝ :=
  sInf {v | ∃ (k : ℕ) (W : Z → PMF (Fin (k + 1))),
    v = condMutualInfo2 (pushEveChannel P W) Prod.fst (fun t ↦ t.2.1) (fun t ↦ t.2.2)}

/-- Definitional unfolding of `intrinsicInfo2`. -/
lemma intrinsicInfo2_def [Fintype X] [Fintype Y] (P : PMF (X × Y × Z)) :
    intrinsicInfo2 P = sInf {v | ∃ (k : ℕ) (W : Z → PMF (Fin (k + 1))),
      v = condMutualInfo2 (pushEveChannel P W) Prod.fst (fun t ↦ t.2.1) (fun t ↦ t.2.2)} := by
  rfl

private lemma intrinsicInfo2_set_nonempty [Fintype X] [Fintype Y] (P : PMF (X × Y × Z)) :
    {v | ∃ (k : ℕ) (W : Z → PMF (Fin (k + 1))),
      v = condMutualInfo2 (pushEveChannel P W) Prod.fst (fun t ↦ t.2.1)
        (fun t ↦ t.2.2)}.Nonempty :=
  ⟨_, 0, fun _ ↦ PMF.pure 0, rfl⟩

private lemma intrinsicInfo2_set_bddBelow [Fintype X] [Fintype Y] (P : PMF (X × Y × Z)) :
    BddBelow {v | ∃ (k : ℕ) (W : Z → PMF (Fin (k + 1))),
      v = condMutualInfo2 (pushEveChannel P W) Prod.fst (fun t ↦ t.2.1) (fun t ↦ t.2.2)} :=
  ⟨0, by rintro _ ⟨k, W, rfl⟩; exact condMutualInfo2_nonneg _ _ _ _⟩

/-- Nonnegativity of the intrinsic information. -/
theorem intrinsicInfo2_nonneg [Fintype X] [Fintype Y] (P : PMF (X × Y × Z)) :
    0 ≤ intrinsicInfo2 P :=
  le_csInf (intrinsicInfo2_set_nonempty P) (by
    rintro _ ⟨k, W, rfl⟩; exact condMutualInfo2_nonneg _ _ _ _)

/-- The intrinsic information is at most `I₂(X; Y | W(Z))` for every channel `W`. -/
theorem intrinsicInfo2_le_channel [Fintype X] [Fintype Y] (P : PMF (X × Y × Z)) (k : ℕ)
    (W : Z → PMF (Fin (k + 1))) :
    intrinsicInfo2 P ≤
      condMutualInfo2 (pushEveChannel P W) Prod.fst (fun t ↦ t.2.1) (fun t ↦ t.2.2) :=
  csInf_le (intrinsicInfo2_set_bddBelow P) ⟨k, W, rfl⟩

private lemma pushEveChannel_pure (P : PMF (X × Y × Z)) {V : Type*} (f : Z → V) :
    pushEveChannel P (fun z ↦ PMF.pure (f z)) = P.map fun t ↦ (t.1, t.2.1, f t.2.2) := by
  rw [pushEveChannel, ← PMF.bind_pure_comp]
  congr 1
  funext t
  rw [PMF.pure_map]
  rfl

/-- **Intrinsic information is at most the mutual information**: $I(X; Y \downarrow Z) \le
I_2(X; Y)$ (constant channel). -/
theorem intrinsicInfo2_le_mutualInfo2 [Fintype X] [Fintype Y] (P : PMF (X × Y × Z)) :
    intrinsicInfo2 P ≤ mutualInfo2 P Prod.fst (fun t ↦ t.2.1) := by
  refine (intrinsicInfo2_le_channel P 0 fun _ ↦ PMF.pure 0).trans_eq ?_
  have : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
  rw [condMutualInfo2_def, discreteCondMutualInfo_of_subsingleton_cond, mutualInfo2_def,
    pushEveChannel_pure P (fun _ ↦ (0 : Fin 1)), discreteMutualInfo_map]
  rfl

/-- **Intrinsic information is at most the conditional mutual information**:
$I(X; Y \downarrow Z) \le I_2(X; Y \mid Z)$ (identity channel up to `Fintype.equivFin`). -/
theorem intrinsicInfo2_le_condMutualInfo2 [Fintype X] [Fintype Y] [Fintype Z]
    (P : PMF (X × Y × Z)) :
    intrinsicInfo2 P ≤ condMutualInfo2 P Prod.fst (fun t ↦ t.2.1) (fun t ↦ t.2.2) := by
  obtain ⟨⟨x₀, y₀, z₀⟩, -⟩ := P.support_nonempty
  have hcard : Fintype.card Z = Fintype.card Z - 1 + 1 :=
    (Nat.succ_pred_eq_of_pos (Fintype.card_pos_iff.2 ⟨z₀⟩)).symm
  let e : Z ≃ Fin (Fintype.card Z - 1 + 1) := (Fintype.equivFin Z).trans (finCongr hcard)
  refine (intrinsicInfo2_le_channel P _ fun z ↦ PMF.pure (e z)).trans_eq ?_
  rw [condMutualInfo2_def, condMutualInfo2_def, pushEveChannel_pure P e,
    ← discreteCondMutualInfo_comp_map]
  congr 1
  exact (discreteCondMutualInfo_congr_cond P Prod.fst (fun t ↦ t.2.1)
    (Z := fun t ↦ t.2.2) (Z' := fun t ↦ e t.2.2) e e.symm (fun ω ↦ rfl) (fun ω ↦ by simp)).symm

/-- $I(X; Y \downarrow Z) \le \min(I_2(X; Y), I_2(X; Y \mid Z))$. -/
theorem intrinsicInfo2_le_min [Fintype X] [Fintype Y] [Fintype Z] (P : PMF (X × Y × Z)) :
    intrinsicInfo2 P ≤ min (mutualInfo2 P Prod.fst (fun t ↦ t.2.1))
      (condMutualInfo2 P Prod.fst (fun t ↦ t.2.1) (fun t ↦ t.2.2)) :=
  le_min (intrinsicInfo2_le_mutualInfo2 P) (intrinsicInfo2_le_condMutualInfo2 P)

end Intrinsic

/-! ### 2. Single-letter tools: Fano for keys, secrecy-to-entropy, and the asymptotic step -/

section Tools

variable {Ω K E : Type*}

/-- Fano's inequality for key agreement, valid for every finite key alphabet:
$H(K_A \mid K_B) \le \log 2 + \Pr[K_A \ne K_B] \log |K|$ (natural base). -/
theorem discreteCondEntropy_le_log_two_add [Fintype K] [DecidableEq K] (Q : PMF Ω)
    (A B : Ω → K) :
    discreteCondEntropy Q A B ≤
      Real.log 2 + discreteErrorProb Q A B * Real.log (Fintype.card K) := by
  have hpe0 := discreteErrorProb_nonneg Q A B
  by_cases hcard : 2 ≤ Fintype.card K
  · have hfano := discreteCondEntropy_le_binEntropy_add_mul_log hcard Q A B id
    have hb := Real.binEntropy_le_log_two (p := discreteErrorProb Q A (id ∘ B))
    have hlog : Real.log ((Fintype.card K : ℝ) - 1) ≤ Real.log (Fintype.card K) :=
      Real.log_le_log (by
        have : (2 : ℝ) ≤ Fintype.card K := by exact_mod_cast hcard
        linarith) (by linarith)
    have : discreteErrorProb Q A (id ∘ B) = discreteErrorProb Q A B := rfl
    rw [this] at hfano hb
    nlinarith
  · have : Subsingleton K := Fintype.card_le_one_iff_subsingleton.1 (by omega)
    rw [discreteCondEntropy_of_subsingleton_left]
    have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hK : 0 ≤ Real.log (Fintype.card K) := Real.log_natCast_nonneg _
    positivity

private lemma pmfEntropyBase_two_uniform (K : Type*) [Fintype K] [Nonempty K] :
    pmfEntropyBase 2 (PMF.uniformFintype K) = Real.logb 2 (Fintype.card K) := by
  have hK : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  rw [pmfEntropyBase_def]
  simp only [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.negMulLog, Real.log_inv,
    Nat.cast_ofNat]
  rw [Real.logb]
  field_simp

/-- **Strong secrecy implies a small entropy gap**: for a joint law `r` of a key `K` and Eve's
information `E`, with `d` the statistical distance from the ideal `U_K ⊗ r_E`,
$\log_2 |K| - H_2(K \mid E) \le d \log_2 |K| + 1$ (Csiszár–Körner continuity of conditional
entropy). -/
theorem logb_card_sub_pmfCondEntropy2_le [Fintype K] [Nonempty K] [Fintype E]
    (r : PMF (K × E)) :
    Real.logb 2 (Fintype.card K) - pmfCondEntropy2 r ≤
      Computability.statisticalDistance r ((PMF.uniformFintype K).prod (r.map Prod.snd)) *
        Real.logb 2 (Fintype.card K) + 1 := by
  have hcont := @abs_condEntropyReal_pmf_sub_le K E _ _ ⊤
    (@MeasurableSingletonClass.mk K ⊤ fun _ ↦ trivial) ⊤
    (@MeasurableSingletonClass.mk E ⊤ fun _ ↦ trivial) r
    ((PMF.uniformFintype K).prod (r.map Prod.snd))
  have hideal : pmfCondEntropy2 ((PMF.uniformFintype K).prod (r.map Prod.snd)) =
      Real.logb 2 (Fintype.card K) := by
    rw [pmfCondEntropy2_prod, pmfEntropyBase_two_uniform]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set d := Computability.statisticalDistance r ((PMF.uniformFintype K).prod (r.map Prod.snd))
  have hd : pmfTVDist r ((PMF.uniformFintype K).prod (r.map Prod.snd)) = d := rfl
  rw [hd] at hcont
  have hb := Real.binEntropy_le_log_two (p := d)
  set cr := @condEntropyReal K E _ _ ⊤ ⊤
    (@PMF.toMeasure (K × E) (@Prod.instMeasurableSpace K E ⊤ ⊤) r) with hcr
  set ci := @condEntropyReal K E _ _ ⊤ ⊤
    (@PMF.toMeasure (K × E) (@Prod.instMeasurableSpace K E ⊤ ⊤)
      ((PMF.uniformFintype K).prod (r.map Prod.snd))) with hci
  have habs := (abs_le.1 hcont).1
  rw [pmfCondEntropy2_def, Real.logb] at hideal
  have hI : ci = Real.log (Fintype.card K) := (div_left_inj₀ hlog2.ne').1 hideal
  rw [pmfCondEntropy2_def, Real.logb]
  have key : Real.log (Fintype.card K) - cr ≤ d * Real.log (Fintype.card K) + Real.log 2 := by
    linarith
  calc Real.log (Fintype.card K) / Real.log 2 - cr / Real.log 2
      = (Real.log (Fintype.card K) - cr) / Real.log 2 := by ring
    _ ≤ (d * Real.log (Fintype.card K) + Real.log 2) / Real.log 2 := by gcongr
    _ = d * (Real.log (Fintype.card K) / Real.log 2) + 1 := by field_simp

/-- Asymptotic step of the converse: if `(1 - 2t)(R - t) ≤ I + 2t` for all small `t > 0`, then
`R ≤ I`. -/
private lemma le_of_forall_small {R I : ℝ} (hR : 0 ≤ R)
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 / 4 → (1 - 2 * t) * (R - t) ≤ I + 2 * t) : R ≤ I := by
  by_contra! hlt
  set t := min (1 / 4) ((R - I) / (2 * (2 * R + 3))) with ht
  have hpos : 0 < (R - I) / (2 * (2 * R + 3)) := by apply div_pos <;> linarith
  have ht0 : 0 < t := lt_min (by norm_num) hpos
  have ht1 : t ≤ 1 / 4 := min_le_left _ _
  have ht2 : t ≤ (R - I) / (2 * (2 * R + 3)) := min_le_right _ _
  have h' := h t ht0 ht1
  have h3 : t * (2 * (2 * R + 3)) ≤ R - I := by
    rwa [le_div_iff₀ (by linarith)] at ht2
  nlinarith

end Tools

/-! ### 3. Finite-blocklength converse for public discussion -/

section Converse

variable {X Y Z U : Type*} {m r : ℕ}

private lemma discreteCondEntropy_map {Ω Ω' α β : Type*} [Fintype α] [Fintype β] (P : PMF Ω)
    (G : Ω → Ω') (A : Ω' → α) (B : Ω' → β) :
    discreteCondEntropy (P.map G) A B = discreteCondEntropy P (A ∘ G) (B ∘ G) := by
  simp only [discreteCondEntropy_def, PMF.map_comp]
  rfl

/-- Natural-base converse core on the run-with-degraded-Eve sample space:
$H(K_A \mid Z^m, M) \le H(K_A \mid K_B) + m \cdot I(X; Y \mid \bar Z)$. -/
theorem eveJoint_condEntropy_aliceKey_le [Fintype X] [Fintype Y] [Fintype Z] [Fintype U]
    (P : PMF (X × Y × Z)) (W : Z → PMF U) (prot : PublicDiscussionSKAProtocol X Y m r) :
    discreteCondEntropy (eveJoint P W prot) prot.aliceKey
        (fun ω ↦ (prot.eveSource ω, prot.finalTranscript ω)) ≤
      discreteCondEntropy (eveJoint P W prot) prot.aliceKey prot.bobKey +
        m * discreteCondMutualInfo (pushEveChannel P W) Prod.fst (Prod.fst ∘ Prod.snd)
          (Prod.snd ∘ Prod.snd) := by
  have h1 := condEntropy_aliceKey_eveSource_le P W prot
  have h2 := discreteCondMutualInfo_eq_cond_sub (eveJoint P W prot) prot.aliceKey prot.bobKey
    (fun ω ↦ (ω.2, prot.finalTranscript ω))
  have h3 := discreteCondEntropy_le_comp_right (eveJoint P W prot) prot.aliceKey
    (fun ω ↦ (prot.bobKey ω, (ω.2, prot.finalTranscript ω))) Prod.fst
  have h4 := publicDiscussion_cmi_le P W prot
  have h3' : discreteCondEntropy (eveJoint P W prot) prot.aliceKey
      (Prod.fst ∘ fun ω ↦ (prot.bobKey ω, (ω.2, prot.finalTranscript ω))) =
      discreteCondEntropy (eveJoint P W prot) prot.aliceKey prot.bobKey := rfl
  linarith

/-- **Key single-letterization in bits (Maurer 1993; Maurer–Wolf 1999)**: for every
`r`-round public-discussion protocol and every memoryless channel `W` to a degraded copy `Z̄` of
Eve's observation, $I_2(K_A; K_B \mid \bar Z^m, M) \le m \cdot I_2(X; Y \mid \bar Z)$. -/
theorem publicDiscussion_condMutualInfo2_le [Fintype X] [Fintype Y] [Finite Z] [Fintype U]
    (P : PMF (X × Y × Z)) (W : Z → PMF U) (prot : PublicDiscussionSKAProtocol X Y m r) :
    condMutualInfo2 (eveJoint P W prot) prot.aliceKey prot.bobKey
        (fun ω ↦ (ω.2, prot.finalTranscript ω)) ≤
      m * condMutualInfo2 (pushEveChannel P W) Prod.fst (fun t ↦ t.2.1) (fun t ↦ t.2.2) := by
  rw [condMutualInfo2_def, condMutualInfo2_def, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (publicDiscussion_cmi_le P W prot) log_two_pos''.le

private lemma pdLaw_condEntropy_eq [Fintype Z]
    (P : PMF (X × Y × Z)) (W : Z → PMF U) (prot : PublicDiscussionSKAProtocol X Y m r) :
    discreteCondEntropy (pdLaw P prot) prot.pdKeyA prot.pdEveObs =
        discreteCondEntropy (eveJoint P W prot) prot.aliceKey
          (fun ω ↦ (prot.eveSource ω, prot.finalTranscript ω)) ∧
      discreteCondEntropy (pdLaw P prot) prot.pdKeyA prot.pdKeyB =
        discreteCondEntropy (eveJoint P W prot) prot.aliceKey prot.bobKey := by
  constructor <;> rw [← eveJoint_map_fst P W prot, discreteCondEntropy_map] <;> rfl

/-- Bits form of the converse core on the plain protocol law: for every channel `W` to a
degraded copy `Z̄` of Eve's observation,
$H_2(K_A \mid Z^m, M) \le 1 + P_e \log_2 |K| + m \cdot I_2(X; Y \mid \bar Z)$. -/
theorem condEntropy2_pdKeyA_le [Fintype X] [Fintype Y] [Fintype Z] [Fintype U]
    (P : PMF (X × Y × Z)) (W : Z → PMF U) (prot : PublicDiscussionSKAProtocol X Y m r) :
    condEntropy2 (pdLaw P prot) prot.pdKeyA prot.pdEveObs ≤
      1 + pdErrorProb P prot * Real.logb 2 (Fintype.card prot.Key) +
        m * condMutualInfo2 (pushEveChannel P W) Prod.fst (fun t ↦ t.2.1) (fun t ↦ t.2.2) := by
  have hcore := eveJoint_condEntropy_aliceKey_le P W prot
  have hfano := discreteCondEntropy_le_log_two_add (pdLaw P prot) prot.pdKeyA prot.pdKeyB
  obtain ⟨e1, e2⟩ := pdLaw_condEntropy_eq P W prot
  have hlog2 := log_two_pos''
  have key : discreteCondEntropy (pdLaw P prot) prot.pdKeyA prot.pdEveObs ≤
      Real.log 2 + pdErrorProb P prot * Real.log (Fintype.card prot.Key) +
        m * discreteCondMutualInfo (pushEveChannel P W) Prod.fst (fun t ↦ t.2.1)
          (fun t ↦ t.2.2) := by
    have hcmi' : discreteCondMutualInfo (pushEveChannel P W) Prod.fst (fun t ↦ t.2.1)
        (fun t ↦ t.2.2) = discreteCondMutualInfo (pushEveChannel P W) Prod.fst
          (Prod.fst ∘ Prod.snd) (Prod.snd ∘ Prod.snd) := rfl
    rw [pdErrorProb_def, hcmi']; linarith
  rw [condEntropy2_def, condMutualInfo2_def, Real.logb]
  calc discreteCondEntropy (pdLaw P prot) prot.pdKeyA prot.pdEveObs / Real.log 2
      ≤ (Real.log 2 + pdErrorProb P prot * Real.log (Fintype.card prot.Key) +
          m * discreteCondMutualInfo (pushEveChannel P W) Prod.fst (fun t ↦ t.2.1)
            (fun t ↦ t.2.2)) / Real.log 2 := by gcongr
    _ = _ := by field_simp

/-- **Finite-blocklength public-discussion converse (Maurer 1993; Maurer–Wolf 1999)**: for every
`r`-round protocol on `m` samples and every channel `W` from Eve's observation to a degraded
copy `Z̄`,
$H_2(K_A) - I_2(K_A; Z^m, M) - (h(P_e) / \log 2 + P_e \log_2(|K| - 1)) \le
m \cdot I_2(X; Y \mid \bar Z)$. -/
theorem publicDiscussionSKA_rate_le_channel [Fintype X] [Fintype Y] [Fintype Z] [Fintype U]
    (P : PMF (X × Y × Z)) (W : Z → PMF U) (prot : PublicDiscussionSKAProtocol X Y m r) :
    entropy2 (pdLaw P prot) prot.pdKeyA -
        mutualInfo2 (pdLaw P prot) prot.pdKeyA prot.pdEveObs -
        (Real.binEntropy (pdErrorProb P prot) / Real.log 2 +
          pdErrorProb P prot * Real.logb 2 ((Fintype.card prot.Key : ℝ) - 1)) ≤
      m * condMutualInfo2 (pushEveChannel P W) Prod.fst (fun t ↦ t.2.1) (fun t ↦ t.2.2) := by
  rw [mutualInfo2_eq_entropy2_sub, sub_sub_cancel]
  have hcore := eveJoint_condEntropy_aliceKey_le P W prot
  obtain ⟨e1, e2⟩ := pdLaw_condEntropy_eq P W prot
  have hlog2 := log_two_pos''
  have hpe0 : 0 ≤ pdErrorProb P prot := discreteErrorProb_nonneg _ _ _
  have hpe1 : pdErrorProb P prot ≤ 1 := discreteErrorProb_le_one _ _ _
  have hcmi : 0 ≤ discreteCondMutualInfo (pushEveChannel P W) Prod.fst (fun t ↦ t.2.1)
      (fun t ↦ t.2.2) := discreteCondMutualInfo_nonneg _ _ _ _
  have hcmi' : discreteCondMutualInfo (pushEveChannel P W) Prod.fst (fun t ↦ t.2.1)
      (fun t ↦ t.2.2) = discreteCondMutualInfo (pushEveChannel P W) Prod.fst
        (Prod.fst ∘ Prod.snd) (Prod.snd ∘ Prod.snd) := rfl
  rw [condEntropy2_def, condMutualInfo2_def, Real.logb]
  by_cases hcard : 2 ≤ Fintype.card prot.Key
  · have hfano := discreteCondEntropy_le_binEntropy_add_mul_log hcard (pdLaw P prot)
      prot.pdKeyA prot.pdKeyB id
    have hpe : discreteErrorProb (pdLaw P prot) prot.pdKeyA (id ∘ prot.pdKeyB) =
        pdErrorProb P prot := rfl
    rw [hpe] at hfano
    have key : discreteCondEntropy (pdLaw P prot) prot.pdKeyA prot.pdEveObs -
        Real.binEntropy (pdErrorProb P prot) -
          pdErrorProb P prot * Real.log ((Fintype.card prot.Key : ℝ) - 1) ≤
        m * discreteCondMutualInfo (pushEveChannel P W) Prod.fst (fun t ↦ t.2.1)
          (fun t ↦ t.2.2) := by
      rw [hcmi']; linarith
    calc discreteCondEntropy (pdLaw P prot) prot.pdKeyA prot.pdEveObs / Real.log 2 -
          (Real.binEntropy (pdErrorProb P prot) / Real.log 2 + pdErrorProb P prot *
            (Real.log ((Fintype.card prot.Key : ℝ) - 1) / Real.log 2))
        = (discreteCondEntropy (pdLaw P prot) prot.pdKeyA prot.pdEveObs -
            Real.binEntropy (pdErrorProb P prot) -
              pdErrorProb P prot * Real.log ((Fintype.card prot.Key : ℝ) - 1)) /
            Real.log 2 := by ring
      _ ≤ (m * discreteCondMutualInfo (pushEveChannel P W) Prod.fst (fun t ↦ t.2.1)
            (fun t ↦ t.2.2)) / Real.log 2 := by gcongr
      _ = _ := by ring
  · have : Subsingleton prot.Key := Fintype.card_le_one_iff_subsingleton.1 (by omega)
    have hcard1 : Fintype.card prot.Key = 1 :=
      le_antisymm (by omega) Fintype.card_pos
    rw [discreteCondEntropy_of_subsingleton_left, hcard1, Nat.cast_one, sub_self,
      Real.log_zero, zero_div, mul_zero, add_zero]
    have hb := Real.binEntropy_nonneg hpe0 hpe1
    have : 0 ≤ Real.binEntropy (pdErrorProb P prot) / Real.log 2 := by positivity
    have : 0 ≤ (m : ℝ) * (discreteCondMutualInfo (pushEveChannel P W) Prod.fst
        (fun t ↦ t.2.1) (fun t ↦ t.2.2) / Real.log 2) := by positivity
    linarith

end Converse

/-! ### 4. Operational secret-key rates and capacities of public discussion -/

section Operational

variable {X Y Z : Type*}

/-- **Weak-secrecy gap** (in bits) `log₂ |K| - H₂(K_A | Z^m, M)` of a public-discussion
protocol: it vanishes iff Alice's key is uniform and independent of Eve's information. -/
def pdWeakSecrecyGap [Fintype Z] {m r : ℕ} (P : PMF (X × Y × Z))
    (prot : PublicDiscussionSKAProtocol X Y m r) : ℝ :=
  Real.logb 2 (Fintype.card prot.Key) - condEntropy2 (pdLaw P prot) prot.pdKeyA prot.pdEveObs

/-- Definitional unfolding of `pdWeakSecrecyGap`. -/
lemma pdWeakSecrecyGap_def [Fintype Z] {m r : ℕ} (P : PMF (X × Y × Z))
    (prot : PublicDiscussionSKAProtocol X Y m r) :
    pdWeakSecrecyGap P prot = Real.logb 2 (Fintype.card prot.Key) -
      condEntropy2 (pdLaw P prot) prot.pdKeyA prot.pdEveObs := by rfl

/-- **Achievable secret-key rate by public discussion with strong secrecy**: `0 ≤ R` and for
all `ε, δ > 0`, for all sufficiently large `m` there is a protocol (with any number of rounds)
of key rate `log₂ |K| / m ≥ R - ε`, disagreement probability `≤ ε` and strong-secrecy distance
`≤ δ`. -/
def IsAchievableRate [Fintype Z] (P : PMF (X × Y × Z)) (R : ℝ) : Prop :=
  0 ≤ R ∧ ∀ ε > 0, ∀ δ > 0, ∀ᶠ m : ℕ in atTop,
    ∃ (r : ℕ) (prot : PublicDiscussionSKAProtocol X Y m r),
      R - ε ≤ Real.logb 2 (Fintype.card prot.Key) / m ∧ pdErrorProb P prot ≤ ε ∧
        pdStrongSecrecyDist P prot ≤ δ

/-- Definitional unfolding of `IsAchievableRate`. -/
lemma isAchievableRate_def [Fintype Z] (P : PMF (X × Y × Z)) (R : ℝ) :
    IsAchievableRate P R ↔ 0 ≤ R ∧ ∀ ε > 0, ∀ δ > 0, ∀ᶠ m : ℕ in atTop,
      ∃ (r : ℕ) (prot : PublicDiscussionSKAProtocol X Y m r),
        R - ε ≤ Real.logb 2 (Fintype.card prot.Key) / m ∧ pdErrorProb P prot ≤ ε ∧
          pdStrongSecrecyDist P prot ≤ δ := Iff.rfl

/-- **Achievable secret-key rate with weak secrecy** (Maurer 1993; Ahlswede–Csiszár 1993): as
`IsAchievableRate`, but with the normalized entropy gap `pdWeakSecrecyGap ≤ m δ`. -/
def IsWeaklyAchievableRate [Fintype Z] (P : PMF (X × Y × Z)) (R : ℝ) : Prop :=
  0 ≤ R ∧ ∀ ε > 0, ∀ δ > 0, ∀ᶠ m : ℕ in atTop,
    ∃ (r : ℕ) (prot : PublicDiscussionSKAProtocol X Y m r),
      R - ε ≤ Real.logb 2 (Fintype.card prot.Key) / m ∧ pdErrorProb P prot ≤ ε ∧
        pdWeakSecrecyGap P prot ≤ m * δ

/-- Definitional unfolding of `IsWeaklyAchievableRate`. -/
lemma isWeaklyAchievableRate_def [Fintype Z] (P : PMF (X × Y × Z)) (R : ℝ) :
    IsWeaklyAchievableRate P R ↔ 0 ≤ R ∧ ∀ ε > 0, ∀ δ > 0, ∀ᶠ m : ℕ in atTop,
      ∃ (r : ℕ) (prot : PublicDiscussionSKAProtocol X Y m r),
        R - ε ≤ Real.logb 2 (Fintype.card prot.Key) / m ∧ pdErrorProb P prot ≤ ε ∧
          pdWeakSecrecyGap P prot ≤ m * δ := Iff.rfl

/-- **Secret-key capacity** (strong secrecy) `sSup {R | IsAchievableRate P R}`. -/
def secretKeyCapacity [Fintype Z] (P : PMF (X × Y × Z)) : ℝ :=
  sSup {R | IsAchievableRate P R}

/-- Definitional unfolding of `secretKeyCapacity`. -/
lemma secretKeyCapacity_def [Fintype Z] (P : PMF (X × Y × Z)) :
    secretKeyCapacity P = sSup {R | IsAchievableRate P R} := by rfl

/-- **Weak-secrecy secret-key capacity** `sSup {R | IsWeaklyAchievableRate P R}`. -/
def weakSecretKeyCapacity [Fintype Z] (P : PMF (X × Y × Z)) : ℝ :=
  sSup {R | IsWeaklyAchievableRate P R}

/-- Definitional unfolding of `weakSecretKeyCapacity`. -/
lemma weakSecretKeyCapacity_def [Fintype Z] (P : PMF (X × Y × Z)) :
    weakSecretKeyCapacity P = sSup {R | IsWeaklyAchievableRate P R} := by rfl

private lemma eventually_small {t : ℝ} (ht : 0 < t) : ∀ᶠ m : ℕ in atTop, 1 ≤ (m : ℝ) * t := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / t)
  filter_upwards [eventually_ge_atTop N] with m hm
  have : 1 / t < m := hN.trans_le (by exact_mod_cast hm)
  rw [div_lt_iff₀ ht] at this; linarith

/-- **Weak-secrecy converse against every degraded eavesdropper**: every weakly achievable rate
is at most `I₂(X; Y | W(Z))` for every channel `W`. -/
theorem IsWeaklyAchievableRate.le_channel [Fintype X] [Fintype Y] [Fintype Z] {U : Type*}
    [Fintype U] {P : PMF (X × Y × Z)} {R : ℝ} (h : IsWeaklyAchievableRate P R)
    (W : Z → PMF U) :
    R ≤ condMutualInfo2 (pushEveChannel P W) Prod.fst (fun t ↦ t.2.1) (fun t ↦ t.2.2) := by
  refine le_of_forall_small h.1 fun t ht0 ht1 ↦ ?_
  obtain ⟨m, ⟨r, prot, hrate, herr, hgap⟩, hm⟩ :=
    ((h.2 t ht0 t ht0).and (eventually_small ht0)).exists
  have hm0 : (0 : ℝ) < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0, Nat.cast_zero, zero_mul] at hm; linarith
    · exact_mod_cast h0
  have hcore := condEntropy2_pdKeyA_le P W prot
  rw [pdWeakSecrecyGap_def] at hgap
  set L := Real.logb 2 (Fintype.card prot.Key)
  set I := condMutualInfo2 (pushEveChannel P W) Prod.fst (fun t ↦ t.2.1) (fun t ↦ t.2.2)
  have hI : 0 ≤ I := condMutualInfo2_nonneg _ _ _ _
  have hL : 0 ≤ L := Real.logb_nonneg (by norm_num) (by exact_mod_cast Fintype.card_pos)
  have hpe0 : 0 ≤ pdErrorProb P prot := discreteErrorProb_nonneg _ _ _
  have hmR : (m : ℝ) * (R - t) ≤ L := by rwa [le_div_iff₀ hm0, mul_comm] at hrate
  have hpeL : pdErrorProb P prot * L ≤ t * L := mul_le_mul_of_nonneg_right herr hL
  have h1 : (1 - t) * L ≤ m * (t + I) + 1 := by nlinarith
  have h2 : (m : ℝ) * ((1 - t) * (R - t)) ≤ m * (I + 2 * t) := by nlinarith
  have h3 : (1 - t) * (R - t) ≤ I + 2 * t := le_of_mul_le_mul_left h2 hm0
  rcases le_or_gt 0 (R - t) with hRt | hRt
  · nlinarith
  · nlinarith

/-- **Strong-secrecy converse against every degraded eavesdropper**: every achievable rate is at
most `I₂(X; Y | W(Z))` for every channel `W`. -/
theorem IsAchievableRate.le_channel [Fintype X] [Fintype Y] [Fintype Z] {U : Type*}
    [Fintype U] {P : PMF (X × Y × Z)} {R : ℝ} (h : IsAchievableRate P R) (W : Z → PMF U) :
    R ≤ condMutualInfo2 (pushEveChannel P W) Prod.fst (fun t ↦ t.2.1) (fun t ↦ t.2.2) := by
  refine le_of_forall_small h.1 fun t ht0 ht1 ↦ ?_
  obtain ⟨m, ⟨r, prot, hrate, herr, hsec⟩, hm⟩ :=
    ((h.2 t ht0 t ht0).and (eventually_small (by positivity : (0 : ℝ) < t / 2))).exists
  have hm0 : (0 : ℝ) < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0, Nat.cast_zero, zero_mul] at hm; linarith
    · exact_mod_cast h0
  have hcore := condEntropy2_pdKeyA_le P W prot
  have hgap := logb_card_sub_pmfCondEntropy2_le (pdEveRealView P prot)
  rw [← pdEveIdealView_def, ← pdStrongSecrecyDist_def, pdEveRealView_def,
    ← condEntropy2_eq_pmfCondEntropy2] at hgap
  set L := Real.logb 2 (Fintype.card prot.Key)
  set I := condMutualInfo2 (pushEveChannel P W) Prod.fst (fun t ↦ t.2.1) (fun t ↦ t.2.2)
  have hI : 0 ≤ I := condMutualInfo2_nonneg _ _ _ _
  have hL : 0 ≤ L := Real.logb_nonneg (by norm_num) (by exact_mod_cast Fintype.card_pos)
  have hmR : (m : ℝ) * (R - t) ≤ L := by rwa [le_div_iff₀ hm0, mul_comm] at hrate
  have hpeL : pdErrorProb P prot * L ≤ t * L := mul_le_mul_of_nonneg_right herr hL
  have hsecL : pdStrongSecrecyDist P prot * L ≤ t * L := mul_le_mul_of_nonneg_right hsec hL
  have h1 : (1 - 2 * t) * L ≤ m * I + 2 := by nlinarith
  have h2 : (m : ℝ) * ((1 - 2 * t) * (R - t)) ≤ m * (I + 2 * t) := by nlinarith
  exact le_of_mul_le_mul_left h2 hm0

/-- **Public-discussion converse via intrinsic information (Maurer–Wolf 1999)**, strong
secrecy: every achievable rate satisfies `R ≤ intrinsicInfo2 P`. -/
theorem ska_converse_le_intrinsicInfo2 [Fintype X] [Fintype Y] [Fintype Z]
    {P : PMF (X × Y × Z)} {R : ℝ} (h : IsAchievableRate P R) : R ≤ intrinsicInfo2 P :=
  le_csInf (intrinsicInfo2_set_nonempty P) (by rintro _ ⟨k, W, rfl⟩; exact h.le_channel W)

/-- **Public-discussion converse via intrinsic information (Maurer–Wolf 1999)**, weak secrecy:
every weakly achievable rate satisfies `R ≤ intrinsicInfo2 P`. -/
theorem weak_ska_converse_le_intrinsicInfo2 [Fintype X] [Fintype Y] [Fintype Z]
    {P : PMF (X × Y × Z)} {R : ℝ} (h : IsWeaklyAchievableRate P R) : R ≤ intrinsicInfo2 P :=
  le_csInf (intrinsicInfo2_set_nonempty P) (by rintro _ ⟨k, W, rfl⟩; exact h.le_channel W)

/-- One-way achievable rates are achievable by public discussion (one round). -/
theorem IsOneWayAchievableRate.isAchievableRate [Finite X] [Fintype Z] {P : PMF (X × Y × Z)}
    {R : ℝ} (h : IsOneWayAchievableRate P R) : IsAchievableRate P R := by
  rw [isOneWayAchievableRate_def] at h
  refine ⟨h.1, fun ε hε δ hδ ↦ (h.2 ε hε δ hδ).mono fun m ⟨l, prot, h1, h2, h3⟩ ↦
    ⟨1, prot.toPublicDiscussion, ?_, ?_, ?_⟩⟩
  · rw [OneWaySKAProtocol.card_toPublicDiscussion_key, Nat.cast_pow, Nat.cast_ofNat,
      Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    exact h1
  · rw [OneWaySKAProtocol.pdErrorProb_toPublicDiscussion]; exact h2
  · exact (OneWaySKAProtocol.pdStrongSecrecyDist_toPublicDiscussion_le P prot).trans h3

/-- The rate `0` is achievable by public discussion. -/
theorem isAchievableRate_zero [Finite X] [Fintype Z] (P : PMF (X × Y × Z)) :
    IsAchievableRate P 0 :=
  (isOneWayAchievableRate_zero P).isAchievableRate

/-- The secret-key capacity is at most the intrinsic information:
`secretKeyCapacity P ≤ intrinsicInfo2 P`. -/
theorem secretKeyCapacity_le_intrinsicInfo2 [Fintype X] [Fintype Y] [Fintype Z]
    (P : PMF (X × Y × Z)) : secretKeyCapacity P ≤ intrinsicInfo2 P :=
  csSup_le ⟨0, isAchievableRate_zero P⟩ fun _ hR ↦ ska_converse_le_intrinsicInfo2 hR

/-- `secretKeyCapacity P ≤ min (I₂(X; Y)) (I₂(X; Y | Z))`. -/
theorem secretKeyCapacity_le_min [Fintype X] [Fintype Y] [Fintype Z] (P : PMF (X × Y × Z)) :
    secretKeyCapacity P ≤ min (mutualInfo2 P Prod.fst (fun t ↦ t.2.1))
      (condMutualInfo2 P Prod.fst (fun t ↦ t.2.1) (fun t ↦ t.2.2)) :=
  (secretKeyCapacity_le_intrinsicInfo2 P).trans (intrinsicInfo2_le_min P)

/-- The weak-secrecy secret-key capacity is at most the intrinsic information. -/
theorem weakSecretKeyCapacity_le_intrinsicInfo2 [Fintype X] [Fintype Y] [Fintype Z]
    (P : PMF (X × Y × Z)) : weakSecretKeyCapacity P ≤ intrinsicInfo2 P := by
  by_cases hne : {R | IsWeaklyAchievableRate P R}.Nonempty
  · exact csSup_le hne fun _ hR ↦ weak_ska_converse_le_intrinsicInfo2 hR
  · rw [weakSecretKeyCapacity_def, Set.not_nonempty_iff_eq_empty.1 hne, Real.sSup_empty]
    exact intrinsicInfo2_nonneg P

/-- The set of achievable rates is bounded above (by the intrinsic information). -/
theorem secretKey_rate_bddAbove [Finite X] [Finite Y] [Fintype Z] (P : PMF (X × Y × Z)) :
    BddAbove {R | IsAchievableRate P R} := by
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  exact ⟨intrinsicInfo2 P, fun _ hR ↦ ska_converse_le_intrinsicInfo2 hR⟩

/-- One-way capacity is at most the public-discussion capacity. -/
theorem oneWaySecretKeyCapacity_le_secretKeyCapacity [Finite X] [Finite Y] [Fintype Z]
    (P : PMF (X × Y × Z)) : oneWaySecretKeyCapacity P ≤ secretKeyCapacity P := by
  rw [oneWaySecretKeyCapacity_def, secretKeyCapacity_def]
  exact csSup_le_csSup (secretKey_rate_bddAbove P) ⟨0, isOneWayAchievableRate_zero P⟩
    fun _ hR ↦ IsOneWayAchievableRate.isAchievableRate hR

end Operational

/-! ### 5. Exact capacity of degraded sources -/

section Degraded

variable {X Y Z : Type*}

/-- **Secret-key capacity of degraded sources (Maurer 1993; Ahlswede–Csiszár 1993)**: if
`X → Y → Z` is a Markov chain, then both the one-way and the public-discussion (strong-secrecy)
secret-key capacities equal `I₂(X; Y | Z)`. -/
theorem secretKeyCapacity_of_markov [Fintype X] [Fintype Y] [Fintype Z] {P : PMF (X × Y × Z)}
    (h : IsMarkovTriple P Prod.fst (fun t ↦ t.2.1) (fun t ↦ t.2.2)) :
    oneWaySecretKeyCapacity P = condMutualInfo2 P Prod.fst (fun t ↦ t.2.1) (fun t ↦ t.2.2) ∧
      secretKeyCapacity P = condMutualInfo2 P Prod.fst (fun t ↦ t.2.1) (fun t ↦ t.2.2) := by
  have hgap := condMutualInfo2_eq_sub_of_markov h
  have hlow := oneWaySecretKeyCapacity_ge P
  rw [hgap, max_eq_left (condMutualInfo2_nonneg _ _ _ _)] at hlow
  have hmid := oneWaySecretKeyCapacity_le_secretKeyCapacity P
  have hup := (secretKeyCapacity_le_intrinsicInfo2 P).trans (intrinsicInfo2_le_condMutualInfo2 P)
  exact ⟨le_antisymm (hmid.trans hup) hlow, le_antisymm hup (hlow.trans hmid)⟩

/-- Weak-secrecy capacity bound `weakSecretKeyCapacity P ≤ I₂(X; Y | Z)` (tight for degraded
sources `X → Y → Z` by `secretKeyCapacity_of_markov`). -/
theorem weakSecretKeyCapacity_le_condMutualInfo2 [Fintype X] [Fintype Y] [Fintype Z]
    (P : PMF (X × Y × Z)) :
    weakSecretKeyCapacity P ≤ condMutualInfo2 P Prod.fst (fun t ↦ t.2.1) (fun t ↦ t.2.2) :=
  (weakSecretKeyCapacity_le_intrinsicInfo2 P).trans (intrinsicInfo2_le_condMutualInfo2 P)

/-- **Non-vacuity witness** (binary symmetric cascade): for `X ~ Unif({0,1})`,
`Y = BSC(1/8)(X)`, `Z = BSC(1/4)(Y)`, the chain `X → Y → Z` is Markov, the conditional mutual
information `I₂(X; Y | Z)` is strictly positive, it equals the secret-key capacity, and half of
it is achievable by one-way communication with strong secrecy. -/
example :
    IsMarkovTriple bscCascadeSource Prod.fst (fun t ↦ t.2.1) (fun t ↦ t.2.2) ∧
      0 < condMutualInfo2 bscCascadeSource Prod.fst (fun t ↦ t.2.1) (fun t ↦ t.2.2) ∧
      secretKeyCapacity bscCascadeSource =
        condMutualInfo2 bscCascadeSource Prod.fst (fun t ↦ t.2.1) (fun t ↦ t.2.2) ∧
      IsOneWayAchievableRate bscCascadeSource
        (condMutualInfo2 bscCascadeSource Prod.fst (fun t ↦ t.2.1) (fun t ↦ t.2.2) / 2) := by
  have hpos := condMutualInfo2_bscCascadeSource_pos
  refine ⟨isMarkovTriple_bscCascadeSource, hpos,
    (secretKeyCapacity_of_markov isMarkovTriple_bscCascadeSource).2,
    oneWaySKA_achievable _ (by positivity) ?_⟩
  rw [mutualInfo2_sub_eq_condMutualInfo2_bscCascadeSource]
  linarith

end Degraded

end PaperLib.InformationTheory.Cryptography.SecretKeyAgreement
