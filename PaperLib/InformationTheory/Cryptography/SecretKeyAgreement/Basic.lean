/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Entropy.PrivacyAmplification
public import PaperLib.InformationTheory.MutualInformation.ChainDpiFano

import PaperLib.InformationTheory.KullbackLeibler.RelativeEntropyCoupling
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Secret-Key Agreement from Correlated Randomness: Bits Layer and One-Way Achievability

Base-$2$ (mutual) information functionals aligned with `InformationTheory.pmfCondEntropy2`, and
the one-way secret-key agreement achievability theorem of Maurer (1993) and Ahlswede–Csiszár
(1993) with *strong* secrecy (statistical distance), obtained by composing Slepian–Wolf
information reconciliation with privacy amplification by $2$-universal hashing.

## Main definitions

* `entropy2`, `condEntropy2`, `mutualInfo2`, `condMutualInfo2`: base-$2$ discrete entropy,
  conditional entropy, mutual information, and conditional mutual information.
* `OneWaySKAProtocol`: a one-way secret-key agreement protocol at blocklength `m` and key length
  `l` with a finite public message alphabet.
* `skaErrorProb`, `skaStrongSecrecyDist`: key-disagreement probability and strong-secrecy
  statistical distance of the eavesdropper's view from an ideal uniform independent key.
* `IsOneWayAchievableRate`, `oneWaySecretKeyCapacity`: operational one-way secret-key rate
  and capacity.

## Main results

* `mutualInfo2_eq_sub_pmfCondEntropy2`, `mutualInfo2_sub_eq_pmfCondEntropy2_sub`,
  `condMutualInfo2_eq_sub_of_markov`: bridges to `pmfCondEntropy2` and Markov identities.
* `oneWaySKA_achievable`: every rate `0 ≤ R < I₂(X; Y) - I₂(X; Z)` is one-way achievable.
* `oneWaySKA_rate_bddAbove`, `oneWaySecretKeyCapacity_ge`:
  `max (I₂(X; Y) - I₂(X; Z)) 0 ≤ oneWaySecretKeyCapacity P`.

## References

* U. M. Maurer, *Secret key agreement by public discussion from common information*, IEEE
  Trans. Inf. Theory **39** (1993), no. 3, 733–742, `doi:10.1109/18.256484`.
* R. Ahlswede and I. Csiszár, *Common randomness in information theory and cryptography. I.
  Secret sharing*, IEEE Trans. Inf. Theory **39** (1993), no. 4, 1121–1132,
  `doi:10.1109/18.243431`.
-/

public section
noncomputable section

open scoped BigOperators ENNReal NNReal
open Filter Set
open _root_.InformationTheory

namespace PaperLib.InformationTheory.Cryptography.SecretKeyAgreement

open MutualInfoChain

/-! ### 1. Base-2 information functionals -/

section Bits

variable {Ω α β γ : Type*}

private lemma log_two_pos' : 0 < Real.log 2 := Real.log_pos (by norm_num)

/-- Base-$2$ Shannon entropy $H_2(X)$ (in bits) of `X : Ω → α` under `P : PMF Ω`. -/
def entropy2 [Fintype α] (P : PMF Ω) (X : Ω → α) : ℝ :=
  discreteEntropy P X / Real.log 2

/-- Definitional unfolding of `entropy2`. -/
lemma entropy2_def [Fintype α] (P : PMF Ω) (X : Ω → α) :
    entropy2 P X = discreteEntropy P X / Real.log 2 := by rfl

/-- Base-$2$ conditional Shannon entropy $H_2(X \mid Y)$ (in bits). -/
def condEntropy2 [Fintype α] [Fintype β] (P : PMF Ω) (X : Ω → α) (Y : Ω → β) : ℝ :=
  discreteCondEntropy P X Y / Real.log 2

/-- Definitional unfolding of `condEntropy2`. -/
lemma condEntropy2_def [Fintype α] [Fintype β] (P : PMF Ω) (X : Ω → α) (Y : Ω → β) :
    condEntropy2 P X Y = discreteCondEntropy P X Y / Real.log 2 := by rfl

/-- Base-$2$ mutual information $I_2(X; Y)$ (in bits). -/
def mutualInfo2 [Fintype α] [Fintype β] (P : PMF Ω) (X : Ω → α) (Y : Ω → β) : ℝ :=
  discreteMutualInfo P X Y / Real.log 2

/-- Definitional unfolding of `mutualInfo2`. -/
lemma mutualInfo2_def [Fintype α] [Fintype β] (P : PMF Ω) (X : Ω → α) (Y : Ω → β) :
    mutualInfo2 P X Y = discreteMutualInfo P X Y / Real.log 2 := by rfl

/-- Base-$2$ conditional mutual information $I_2(X; Y \mid Z)$ (in bits). -/
def condMutualInfo2 [Fintype α] [Fintype β] [Fintype γ] (P : PMF Ω) (X : Ω → α) (Y : Ω → β)
    (Z : Ω → γ) : ℝ :=
  discreteCondMutualInfo P X Y Z / Real.log 2

/-- Definitional unfolding of `condMutualInfo2`. -/
lemma condMutualInfo2_def [Fintype α] [Fintype β] [Fintype γ] (P : PMF Ω) (X : Ω → α)
    (Y : Ω → β) (Z : Ω → γ) :
    condMutualInfo2 P X Y Z = discreteCondMutualInfo P X Y Z / Real.log 2 := by rfl

/-- Nonnegativity of `entropy2`. -/
theorem entropy2_nonneg [Fintype α] (P : PMF Ω) (X : Ω → α) : 0 ≤ entropy2 P X :=
  div_nonneg (discreteEntropy_nonneg P X) log_two_pos'.le

/-- Nonnegativity of `condEntropy2`. -/
theorem condEntropy2_nonneg [Fintype α] [Fintype β] (P : PMF Ω) (X : Ω → α) (Y : Ω → β) :
    0 ≤ condEntropy2 P X Y :=
  div_nonneg (discreteCondEntropy_nonneg P X Y) log_two_pos'.le

/-- Nonnegativity of `mutualInfo2`. -/
theorem mutualInfo2_nonneg [Fintype α] [Fintype β] (P : PMF Ω) (X : Ω → α) (Y : Ω → β) :
    0 ≤ mutualInfo2 P X Y :=
  div_nonneg (discreteMutualInfo_nonneg P X Y) log_two_pos'.le

/-- Nonnegativity of `condMutualInfo2`. -/
theorem condMutualInfo2_nonneg [Fintype α] [Fintype β] [Fintype γ] (P : PMF Ω) (X : Ω → α)
    (Y : Ω → β) (Z : Ω → γ) : 0 ≤ condMutualInfo2 P X Y Z :=
  div_nonneg (discreteCondMutualInfo_nonneg P X Y Z) log_two_pos'.le

/-- Symmetry of `mutualInfo2`. -/
theorem mutualInfo2_comm [Fintype α] [Fintype β] (P : PMF Ω) (X : Ω → α) (Y : Ω → β) :
    mutualInfo2 P X Y = mutualInfo2 P Y X := by
  rw [mutualInfo2_def, mutualInfo2_def, discreteMutualInfo_comm]

/-- Symmetry of `condMutualInfo2`. -/
theorem condMutualInfo2_comm [Fintype α] [Fintype β] [Fintype γ] (P : PMF Ω) (X : Ω → α)
    (Y : Ω → β) (Z : Ω → γ) : condMutualInfo2 P X Y Z = condMutualInfo2 P Y X Z := by
  rw [condMutualInfo2_def, condMutualInfo2_def, discreteCondMutualInfo_comm]

/-- Entropy-drop identity in bits: $I_2(X; Y) = H_2(X) - H_2(X \mid Y)$. -/
theorem mutualInfo2_eq_entropy2_sub [Fintype α] [Fintype β] (P : PMF Ω) (X : Ω → α)
    (Y : Ω → β) : mutualInfo2 P X Y = entropy2 P X - condEntropy2 P X Y := by
  rw [mutualInfo2_def, entropy2_def, condEntropy2_def, discreteMutualInfo_eq_sub_condEntropy,
    sub_div]

/-- Entropy-drop identity in bits: $I_2(X; Y \mid Z) = H_2(X \mid Z) - H_2(X \mid Y, Z)$. -/
theorem condMutualInfo2_eq_condEntropy2_sub [Fintype α] [Fintype β] [Fintype γ] (P : PMF Ω)
    (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    condMutualInfo2 P X Y Z =
      condEntropy2 P X Z - condEntropy2 P X (fun ω ↦ (Y ω, Z ω)) := by
  rw [condMutualInfo2_def, condEntropy2_def, condEntropy2_def,
    discreteCondMutualInfo_eq_cond_sub, sub_div]

/-- `entropy2 P X` is the base-$2$ entropy `pmfEntropyBase 2` of the law of `X`. -/
theorem entropy2_eq_pmfEntropyBase [Fintype α] (P : PMF Ω) (X : Ω → α) :
    entropy2 P X = pmfEntropyBase 2 (P.map X) := by
  rw [entropy2_def, discreteEntropy_apply, pmfEntropyBase_def, Nat.cast_ofNat]

/-- `condEntropy2 P X Y` is `pmfCondEntropy2` of the joint law of `(X, Y)`. -/
theorem condEntropy2_eq_pmfCondEntropy2 [Fintype α] [Fintype β] (P : PMF Ω) (X : Ω → α)
    (Y : Ω → β) : condEntropy2 P X Y = pmfCondEntropy2 (P.map fun ω ↦ (X ω, Y ω)) := by
  have hY : (P.map fun ω ↦ (X ω, Y ω)).map Prod.snd = P.map Y := by
    rw [PMF.map_comp]; rfl
  rw [pmfCondEntropy2_eq_sub, hY, condEntropy2_def]
  congr 1
  have h1 := discreteEntropy_prod_eq_right P X Y
  rw [discreteEntropy_def, discreteEntropy_def] at h1
  linarith

/-- **Bits bridge**: $I_2(X; Y) = H_2(P_X) - H_2(X \mid Y)$ in terms of `pmfEntropyBase 2` and
`pmfCondEntropy2`. -/
theorem mutualInfo2_eq_sub_pmfCondEntropy2 [Fintype α] [Fintype β] (P : PMF Ω) (X : Ω → α)
    (Y : Ω → β) :
    mutualInfo2 P X Y =
      pmfEntropyBase 2 (P.map X) - pmfCondEntropy2 (P.map fun ω ↦ (X ω, Y ω)) := by
  rw [mutualInfo2_eq_entropy2_sub, entropy2_eq_pmfEntropyBase,
    condEntropy2_eq_pmfCondEntropy2]

/-- **Rate-gap bridge**: $I_2(X; Y) - I_2(X; Z) = H_2(X \mid Z) - H_2(X \mid Y)$. -/
theorem mutualInfo2_sub_eq_pmfCondEntropy2_sub [Fintype α] [Fintype β] [Fintype γ]
    (P : PMF Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    mutualInfo2 P X Y - mutualInfo2 P X Z =
      pmfCondEntropy2 (P.map fun ω ↦ (X ω, Z ω)) -
        pmfCondEntropy2 (P.map fun ω ↦ (X ω, Y ω)) := by
  rw [mutualInfo2_eq_sub_pmfCondEntropy2, mutualInfo2_eq_sub_pmfCondEntropy2]; ring

/-- Chain rule in bits: $I_2(X; (Y, Z)) = I_2(X; Z) + I_2(X; Y \mid Z)$. -/
theorem mutualInfo2_prod_right [Fintype α] [Fintype β] [Fintype γ] (P : PMF Ω) (X : Ω → α)
    (Y : Ω → β) (Z : Ω → γ) :
    mutualInfo2 P X (fun ω ↦ (Y ω, Z ω)) = mutualInfo2 P X Z + condMutualInfo2 P X Y Z := by
  rw [mutualInfo2_def, mutualInfo2_def, condMutualInfo2_def, discreteMutualInfo_prod_right,
    add_div]

/-- Chain rule in bits: $I_2(X; (Y, Z)) = I_2(X; Y) + I_2(X; Z \mid Y)$. -/
theorem mutualInfo2_prod_right' [Fintype α] [Fintype β] [Fintype γ] (P : PMF Ω) (X : Ω → α)
    (Y : Ω → β) (Z : Ω → γ) :
    mutualInfo2 P X (fun ω ↦ (Y ω, Z ω)) = mutualInfo2 P X Y + condMutualInfo2 P X Z Y := by
  rw [mutualInfo2_def, mutualInfo2_def, condMutualInfo2_def, discreteMutualInfo_prod_right',
    add_div]

/-- Chain rule in bits: $H_2(X, Y) = H_2(Y) + H_2(X \mid Y)$. -/
theorem entropy2_prod_eq [Fintype α] [Fintype β] (P : PMF Ω) (X : Ω → α) (Y : Ω → β) :
    entropy2 P (fun ω ↦ (X ω, Y ω)) = entropy2 P Y + condEntropy2 P X Y := by
  rw [entropy2_def, entropy2_def, condEntropy2_def, discreteEntropy_prod_eq_right, add_div]

/-- Markov chain-rule identity: if $X \to Y \to Z$ then
$I_2(X; Y) - I_2(X; Z) = I_2(X; Y \mid Z)$. -/
theorem condMutualInfo2_eq_sub_of_markov [Fintype α] [Fintype β] [Fintype γ] {P : PMF Ω}
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} (h : IsMarkovTriple P X Y Z) :
    mutualInfo2 P X Y - mutualInfo2 P X Z = condMutualInfo2 P X Y Z := by
  have h0 : condMutualInfo2 P X Z Y = 0 := by
    rw [condMutualInfo2_def, (isMarkovTriple_iff_condMutualInfo_eq_zero P X Y Z).1 h,
      zero_div]
  have h1 := mutualInfo2_prod_right P X Y Z
  have h2 := mutualInfo2_prod_right' P X Y Z
  linarith

/-- Markov data processing in bits: if $X \to Y \to Z$ then $I_2(X; Z) \le I_2(X; Y)$. -/
theorem mutualInfo2_le_of_markov [Fintype α] [Fintype β] [Fintype γ] {P : PMF Ω}
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} (h : IsMarkovTriple P X Y Z) :
    mutualInfo2 P X Z ≤ mutualInfo2 P X Y := by
  linarith [condMutualInfo2_eq_sub_of_markov h, condMutualInfo2_nonneg P X Y Z]

/-- **Fano's inequality in bits**: for an estimator `g ∘ Y` of `X` with error probability
`pe`, $H_2(X \mid Y) \le h(p_e) / \log 2 + p_e \log_2(|\alpha| - 1)$. -/
theorem condEntropy2_le_fano [Fintype α] [Fintype β] [DecidableEq α]
    (hcard : 2 ≤ Fintype.card α) (P : PMF Ω) (X : Ω → α) (Y : Ω → β) (g : β → α) :
    condEntropy2 P X Y ≤
      Real.binEntropy (discreteErrorProb P X (g ∘ Y)) / Real.log 2 +
        discreteErrorProb P X (g ∘ Y) * Real.logb 2 ((Fintype.card α : ℝ) - 1) := by
  have h := (fanoInequality_sharp_binaryEntropy hcard P X Y g).2
  exact h.1.trans h.2

/-- **Memoryless tensorization in bits**: under a homogeneous memoryless channel,
$I_2(X^n; Y^n) \le \sum_i I_2(X_i; Y_i)$. -/
theorem mutualInfo2_dmcExtend_le_sum [Fintype α] [Fintype β] (n : ℕ)
    (W : DiscreteChannel α β) (q : PMF (Fin n → α)) :
    mutualInfo2 (channelJointPMF q (dmcExtend n W)) Prod.fst Prod.snd ≤
      ∑ i : Fin n, mutualInfo2 (channelJointPMF (q.map fun x ↦ x i) W) Prod.fst Prod.snd := by
  simp only [mutualInfo2_def, ← Finset.sum_div]
  exact div_le_div_of_nonneg_right (discreteMutualInfo_dmcExtend_le_sum n W q)
    log_two_pos'.le

end Bits

/-! ### 2. One-way secret-key agreement protocols -/

section OneWayProtocol

variable {X Y Z : Type*}

/-- A **one-way secret-key agreement protocol** at blocklength `m` and key length `l`: on her
source block `X^m`, Alice samples her key `K_A ∈ {0,1}^l` jointly with a public message `M` from
a finite alphabet `Msg` (`alice`); Bob outputs `K_B = bob(Y^m, M)`. -/
structure OneWaySKAProtocol (X Y : Type*) (m l : ℕ) where
  /-- Finite public message alphabet. -/
  Msg : Type
  /-- Finiteness of the public message alphabet. -/
  [msgFintype : Fintype Msg]
  /-- Alice's randomized key-and-message map. -/
  alice : (Fin m → X) → PMF ((Fin l → Bool) × Msg)
  /-- Bob's deterministic key-recovery map. -/
  bob : (Fin m → Y) → Msg → (Fin l → Bool)

attribute [instance] OneWaySKAProtocol.msgFintype

variable {m l : ℕ}

/-- Joint law of the source block `(X^m, Y^m, Z^m) ~ P^{⊗m}` and Alice's key-message pair
`(K_A, M)` in a one-way protocol. -/
def skaJointDist (P : PMF (X × Y × Z)) (prot : OneWaySKAProtocol X Y m l) :
    PMF ((Fin m → X × Y × Z) × ((Fin l → Bool) × prot.Msg)) :=
  (PMF.pi fun _ : Fin m ↦ P).bind fun w ↦ (prot.alice fun i ↦ (w i).1).map fun km ↦ (w, km)

/-- Definitional unfolding of `skaJointDist`. -/
lemma skaJointDist_def (P : PMF (X × Y × Z)) (prot : OneWaySKAProtocol X Y m l) :
    skaJointDist P prot = (PMF.pi fun _ : Fin m ↦ P).bind fun w ↦
      (prot.alice fun i ↦ (w i).1).map fun km ↦ (w, km) := by rfl

/-- Key-disagreement probability $\Pr[K_A \ne K_B]$ of a one-way protocol. -/
def skaErrorProb (P : PMF (X × Y × Z)) (prot : OneWaySKAProtocol X Y m l) : ℝ :=
  ((skaJointDist P prot).toOuterMeasure
    {t | t.2.1 ≠ prot.bob (fun i ↦ (t.1 i).2.1) t.2.2}).toReal

/-- Definitional unfolding of `skaErrorProb`. -/
lemma skaErrorProb_def (P : PMF (X × Y × Z)) (prot : OneWaySKAProtocol X Y m l) :
    skaErrorProb P prot = ((skaJointDist P prot).toOuterMeasure
      {t | t.2.1 ≠ prot.bob (fun i ↦ (t.1 i).2.1) t.2.2}).toReal := by rfl

/-- The eavesdropper's real joint view `(K_A, (Z^m, M))`. -/
def skaEveRealView (P : PMF (X × Y × Z)) (prot : OneWaySKAProtocol X Y m l) :
    PMF ((Fin l → Bool) × ((Fin m → Z) × prot.Msg)) :=
  (skaJointDist P prot).map fun t ↦ (t.2.1, (fun i ↦ (t.1 i).2.2, t.2.2))

/-- Definitional unfolding of `skaEveRealView`. -/
lemma skaEveRealView_def (P : PMF (X × Y × Z)) (prot : OneWaySKAProtocol X Y m l) :
    skaEveRealView P prot =
      (skaJointDist P prot).map fun t ↦ (t.2.1, (fun i ↦ (t.1 i).2.2, t.2.2)) := by rfl

/-- The ideal view `U_{\{0,1\}^l} ⊗ P_{Z^m M}`: a uniform key independent of Eve's
information. -/
def skaEveIdealView (P : PMF (X × Y × Z)) (prot : OneWaySKAProtocol X Y m l) :
    PMF ((Fin l → Bool) × ((Fin m → Z) × prot.Msg)) :=
  (PMF.uniformFintype (Fin l → Bool)).prod ((skaEveRealView P prot).map Prod.snd)

/-- Definitional unfolding of `skaEveIdealView`. -/
lemma skaEveIdealView_def (P : PMF (X × Y × Z)) (prot : OneWaySKAProtocol X Y m l) :
    skaEveIdealView P prot =
      (PMF.uniformFintype (Fin l → Bool)).prod ((skaEveRealView P prot).map Prod.snd) := by rfl

/-- **Strong secrecy distance**: statistical distance between the real view `(K_A, Z^m, M)` and
the ideal view `U ⊗ (Z^m, M)`. -/
def skaStrongSecrecyDist [Fintype Z] (P : PMF (X × Y × Z))
    (prot : OneWaySKAProtocol X Y m l) : ℝ :=
  Computability.statisticalDistance (skaEveRealView P prot) (skaEveIdealView P prot)

/-- Definitional unfolding of `skaStrongSecrecyDist`. -/
lemma skaStrongSecrecyDist_def [Fintype Z] (P : PMF (X × Y × Z))
    (prot : OneWaySKAProtocol X Y m l) :
    skaStrongSecrecyDist P prot =
      Computability.statisticalDistance (skaEveRealView P prot) (skaEveIdealView P prot) := by
  rfl

/-- **One-way achievable secret-key rate** (strong secrecy): `0 ≤ R` and for all `ε, δ > 0`,
for all sufficiently large blocklengths `m` there is a key length `l` with `l / m ≥ R - ε` and a
one-way protocol with disagreement probability `≤ ε` and strong-secrecy distance `≤ δ`. -/
def IsOneWayAchievableRate [Fintype Z] (P : PMF (X × Y × Z)) (R : ℝ) : Prop :=
  0 ≤ R ∧ ∀ ε > 0, ∀ δ > 0, ∀ᶠ m : ℕ in atTop, ∃ (l : ℕ) (prot : OneWaySKAProtocol X Y m l),
    R - ε ≤ (l : ℝ) / m ∧ skaErrorProb P prot ≤ ε ∧ skaStrongSecrecyDist P prot ≤ δ

/-- Definitional unfolding of `IsOneWayAchievableRate`. -/
lemma isOneWayAchievableRate_def [Fintype Z] (P : PMF (X × Y × Z)) (R : ℝ) :
    IsOneWayAchievableRate P R ↔ 0 ≤ R ∧ ∀ ε > 0, ∀ δ > 0, ∀ᶠ m : ℕ in atTop,
      ∃ (l : ℕ) (prot : OneWaySKAProtocol X Y m l),
        R - ε ≤ (l : ℝ) / m ∧ skaErrorProb P prot ≤ ε ∧ skaStrongSecrecyDist P prot ≤ δ :=
  Iff.rfl

/-- **One-way secret-key capacity** `sSup {R | IsOneWayAchievableRate P R}`. -/
def oneWaySecretKeyCapacity [Fintype Z] (P : PMF (X × Y × Z)) : ℝ :=
  sSup {R | IsOneWayAchievableRate P R}

/-- Definitional unfolding of `oneWaySecretKeyCapacity`. -/
lemma oneWaySecretKeyCapacity_def [Fintype Z] (P : PMF (X × Y × Z)) :
    oneWaySecretKeyCapacity P = sSup {R | IsOneWayAchievableRate P R} := by rfl

end OneWayProtocol

/-! ### 3. One-way achievability: reconciliation followed by privacy amplification -/

section Achievability

variable {X Y Z : Type*}

private lemma statisticalDistance_map_le {α β : Type*} [Fintype α] [Fintype β] (p q : PMF α)
    (f : α → β) : Computability.statisticalDistance (p.map f) (q.map f) ≤
      Computability.statisticalDistance p q := by
  simpa only [PMF.bind_pure_comp] using
    Computability.statisticalDistance_bind_le p q (PMF.pure ∘ f)

open scoped Classical in
private lemma prod_map_right {α β γ : Type*} (p : PMF α) (q : PMF β) (g : β → γ) :
    (p.prod q).map (Prod.map id g) = p.prod (q.map g) := by
  ext ⟨a, c⟩
  simp only [PMF.map_apply, PMF.prod_apply]
  calc _ = ∑' x : α × β, (if x.1 = a then p a * (if c = g x.2 then q x.2 else 0) else 0) := by
        refine tsum_congr fun x ↦ ?_
        rcases x with ⟨a', b⟩
        by_cases h1 : a' = a
        · subst h1; by_cases h2 : c = g b <;> simp [h2]
        · have : (a, c) ≠ Prod.map id g (a', b) := fun h ↦ h1 (congrArg Prod.fst h).symm
          simp only [this, h1, ↓reduceIte]
    _ = ∑' (a' : α) (b : β), (if a' = a then p a * (if c = g b then q b else 0) else 0) :=
        tsum_prod (f := fun (a' : α) (b : β) ↦
          if a' = a then p a * (if c = g b then q b else 0) else 0)
    _ = ∑' a' : α, (if a' = a then p a * ∑' b : β, (if c = g b then q b else 0) else 0) := by
        refine tsum_congr fun a' ↦ ?_
        split_ifs
        · exact ENNReal.tsum_mul_left
        · exact tsum_zero
    _ = _ := tsum_ite_eq a _

private lemma toOuterMeasure_le_one {α : Type*} (p : PMF α) (s : Set α) :
    p.toOuterMeasure s ≤ 1 := by
  calc p.toOuterMeasure s ≤ p.toOuterMeasure univ := MeasureTheory.measure_mono (subset_univ s)
    _ = 1 := by simp [PMF.toOuterMeasure_apply, PMF.tsum_coe]

private lemma toOuterMeasure_bind_le {α β : Type*} (p : PMF α) (f : α → PMF β) (s : Set β)
    (S : Set α) (h : ∀ a ∉ S, (f a).toOuterMeasure s = 0) :
    (p.bind f).toOuterMeasure s ≤ p.toOuterMeasure S := by
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply]
  refine tsum_le_tsum fun a ↦ ?_
  by_cases ha : a ∈ S
  · rw [Set.indicator_of_mem ha]
    exact mul_le_of_le_one_right' (toOuterMeasure_le_one _ _)
  · simp [h a ha]

private lemma reconciliationErrorProb_eq_toReal [Fintype X] [Fintype Y] {β : Type*}
    (P : PMF (X × Y)) {m : ℕ} (enc : (Fin m → X) → β) (dec : β → (Fin m → Y) → (Fin m → X)) :
    reconciliationErrorProb P enc dec = ((PMF.pi fun _ : Fin m ↦ P).toOuterMeasure
      {w | dec (enc fun i ↦ (w i).1) (fun i ↦ (w i).2) ≠ fun i ↦ (w i).1}).toReal := by
  have hfin : ∀ z ∈ (Finset.univ : Finset (Fin m → X × Y)),
      ({w : Fin m → X × Y |
        dec (enc fun i ↦ (w i).1) (fun i ↦ (w i).2) ≠ fun i ↦ (w i).1}).indicator
        (⇑(PMF.pi fun _ : Fin m ↦ P)) z ≠ ⊤ := fun z _ ↦ by
    by_cases hz : z ∈ {w : Fin m → X × Y |
        dec (enc fun i ↦ (w i).1) (fun i ↦ (w i).2) ≠ fun i ↦ (w i).1}
    · rw [Set.indicator_of_mem hz]; exact PMF.apply_ne_top _ _
    · rw [Set.indicator_of_notMem hz]; exact ENNReal.zero_ne_top
  rw [reconciliationErrorProb_def, PMF.toOuterMeasure_apply_fintype, ENNReal.toReal_sum hfin]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  by_cases hz : z ∈ {w : Fin m → X × Y |
      dec (enc fun i ↦ (w i).1) (fun i ↦ (w i).2) ≠ fun i ↦ (w i).1}
  · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz]
  · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz, ENNReal.toReal_zero]

/-- Concrete hash-then-reconcile one-way protocol: Alice publishes a reconciliation digest
`enc X^m` together with (the index of) a uniformly chosen hash `h ∈ H` and keeps `h(X^m)`; Bob
decodes `X̂^m = dec(enc X^m, Y^m)` and outputs `h(X̂^m)`. -/
private def hashReconcileProtocol {m l κ : ℕ}
    (enc : (Fin m → X) → (Fin κ → Bool)) (dec : (Fin κ → Bool) → (Fin m → Y) → (Fin m → X))
    (H : Finset ((Fin m → X) → (Fin l → Bool))) [Nonempty ↥H] :
    OneWaySKAProtocol X Y m l where
  Msg := (Fin κ → Bool) × Fin (Fintype.card ↥H)
  alice x := (PMF.uniformFintype ↥H).map fun h ↦ (h.1 x, (enc x, Fintype.equivFin ↥H h))
  bob y μ := ((Fintype.equivFin ↥H).symm μ.2).1 (dec μ.1 y)

private lemma hashReconcile_errorProb_le [Fintype X] [Fintype Y] {m l κ : ℕ}
    (P : PMF (X × Y × Z)) (enc : (Fin m → X) → (Fin κ → Bool))
    (dec : (Fin κ → Bool) → (Fin m → Y) → (Fin m → X))
    (H : Finset ((Fin m → X) → (Fin l → Bool))) [Nonempty ↥H] :
    skaErrorProb P (hashReconcileProtocol (Y := Y) enc dec H) ≤
      reconciliationErrorProb (P.map fun t ↦ (t.1, t.2.1)) enc dec := by
  rw [reconciliationErrorProb_eq_toReal, skaErrorProb_def]
  set S' : Set (Fin m → X × Y) :=
    {w | dec (enc fun i ↦ (w i).1) (fun i ↦ (w i).2) ≠ fun i ↦ (w i).1}
  have h1 := toOuterMeasure_bind_le (PMF.pi fun _ : Fin m ↦ P)
    (fun w ↦ ((hashReconcileProtocol (Y := Y) enc dec H).alice fun i ↦ (w i).1).map
      fun km ↦ (w, km))
    {t | t.2.1 ≠ (hashReconcileProtocol (Y := Y) enc dec H).bob (fun i ↦ (t.1 i).2.1) t.2.2}
    ((fun w i ↦ ((w i).1, (w i).2.1)) ⁻¹' S') (fun w hw ↦ by
      rw [PMF.toOuterMeasure_apply_eq_zero_iff]
      refine Set.disjoint_left.2 ?_
      rintro ⟨w', k, μ⟩ hmem hbad
      simp only [Set.mem_preimage, S', Set.mem_ofPred_eq, not_not] at hw
      rw [PMF.mem_support_map_iff] at hmem
      obtain ⟨⟨k', μ'⟩, hk, hkeq⟩ := hmem
      simp only [Prod.mk.injEq] at hkeq
      obtain ⟨rfl, rfl, rfl⟩ := hkeq
      obtain ⟨h, -, hh⟩ := (PMF.mem_support_map_iff _ _ _).1 hk
      rw [← hh] at hbad
      apply hbad
      change h.1 (fun i ↦ (w i).1) = ((Fintype.equivFin ↥H).symm (Fintype.equivFin ↥H h)).1
        (dec (enc fun i ↦ (w i).1) fun i ↦ (w i).2.1)
      rw [Equiv.symm_apply_apply, hw])
  have h2 : (PMF.pi fun _ : Fin m ↦ P).toOuterMeasure
      ((fun w i ↦ ((w i).1, (w i).2.1)) ⁻¹' S') =
        (PMF.pi fun _ : Fin m ↦ P.map fun t ↦ (t.1, t.2.1)).toOuterMeasure S' := by
    rw [← PMF.toOuterMeasure_map_apply]
    exact congrArg (fun q ↦ PMF.toOuterMeasure q S')
      (map_coordTuple_pi (n := m) P fun t ↦ (t.1, t.2.1))
  rw [← h2]
  exact ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (toOuterMeasure_le_one _ _))
    (by rw [skaJointDist_def]; exact h1)

private lemma hashReconcile_secrecyDist_le [Fintype Z] {m l κ : ℕ}
    (P : PMF (X × Y × Z)) (enc : (Fin m → X) → (Fin κ → Bool))
    (dec : (Fin κ → Bool) → (Fin m → Y) → (Fin m → X))
    {H : Finset ((Fin m → X) → (Fin l → Bool))} [Nonempty ↥H]
    (hH : PaperLib.HashFamily.IsUniversalHashFamily H)
    (P_joint : PMF ((Fin m → X) × (Fin m → Z) × (Fin κ → Bool)))
    (hjoint : P_joint = (PMF.pi fun _ : Fin m ↦ P).map
      fun w ↦ (fun i ↦ (w i).1, fun i ↦ (w i).2.2, enc fun i ↦ (w i).1)) :
    skaStrongSecrecyDist P (hashReconcileProtocol (Y := Y) enc dec H) ≤
      Computability.statisticalDistance (privacyAmplificationRealView P_joint hH)
        (privacyAmplificationIdealView P_joint hH) := by
  set prot := hashReconcileProtocol (Y := Y) enc dec H
  let f' : (Fin m → Z) × (Fin κ → Bool) × ↥H → (Fin m → Z) × prot.Msg :=
    fun v ↦ (v.1, (v.2.1, Fintype.equivFin ↥H v.2.2))
  have hreal : skaEveRealView P prot =
      (privacyAmplificationRealView P_joint hH).map (Prod.map id f') := by
    rw [skaEveRealView_def, skaJointDist_def, privacyAmplificationRealView_def, hjoint]
    simp only [PMF.map_bind, PMF.bind_map, PMF.map_comp]
    congr 1
    funext w
    refine (PMF.map_comp _ _ _).trans ?_
    simp only [Function.comp_apply]
    rw [PMF.map_comp]
    rfl
  have hideal : skaEveIdealView P prot =
      (privacyAmplificationIdealView P_joint hH).map (Prod.map id f') := by
    rw [skaEveIdealView_def, privacyAmplificationIdealView_def, prod_map_right, hreal,
      PMF.map_comp, PMF.map_comp]
    rfl
  rw [skaStrongSecrecyDist_def, hreal, hideal]
  exact statisticalDistance_map_le _ _ _

/-- **One-way secret-key agreement achievability (Maurer 1993; Ahlswede–Csiszár 1993)**, with
strong secrecy: for a source `P : PMF (X × Y × Z)` on finite alphabets, every rate
`0 ≤ R < I₂(X; Y) - I₂(X; Z)` is one-way achievable. The protocol is Slepian–Wolf
information reconciliation by a universal-hash digest of rate `H₂(X | Y) + γ / 4` followed by
privacy amplification with a fresh $2$-universal hash, where `γ` is the rate slack. -/
theorem oneWaySKA_achievable [Fintype X] [Fintype Y] [Fintype Z] (P : PMF (X × Y × Z))
    {R : ℝ} (hR0 : 0 ≤ R)
    (hR : R < mutualInfo2 P Prod.fst (fun t ↦ t.2.1) - mutualInfo2 P Prod.fst (fun t ↦ t.2.2)) :
    IsOneWayAchievableRate P R := by
  classical
  obtain ⟨⟨x₀, y₀, z₀⟩, -⟩ := P.support_nonempty
  have : Nonempty X := ⟨x₀⟩
  have : Nonempty Z := ⟨z₀⟩
  obtain ⟨Pxy, hPxy⟩ : ∃ q : PMF (X × Y), q = P.map fun t ↦ (t.1, t.2.1) := ⟨_, rfl⟩
  obtain ⟨Pxz, hPxz⟩ : ∃ q : PMF (X × Z), q = P.map fun t ↦ (t.1, t.2.2) := ⟨_, rfl⟩
  have hgap := mutualInfo2_sub_eq_pmfCondEntropy2_sub P Prod.fst (fun t ↦ t.2.1)
    (fun t ↦ t.2.2)
  rw [← hPxy, ← hPxz] at hgap
  set Δ : ℝ := (pmfCondEntropy2 Pxz - pmfCondEntropy2 Pxy - R) / 4 with hΔdef
  have hΔ : 0 < Δ := by rw [hΔdef]; linarith
  refine ⟨hR0, fun ε hε δ hδ ↦ ?_⟩
  have hIR := exists_infoReconciliation_code Pxy hΔ hε
  have hPA := privacyAmplification_iid_le Pxz hΔ hδ
  obtain ⟨N, hN⟩ := exists_nat_gt (max (1 / ε) (1 / (2 * Δ)))
  filter_upwards [hIR, hPA, eventually_ge_atTop (max N 1)] with m hIRm hPAm hmN
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast le_trans (le_max_right N 1) hmN
  have hmN' : (max (1 / ε) (1 / (2 * Δ))) < m :=
    hN.trans_le (by exact_mod_cast le_trans (le_max_left N 1) hmN)
  have hmε : 1 < ε * m := by
    have := (div_lt_iff₀ hε).1 ((le_max_left _ _).trans_lt hmN'); linarith
  have hmΔ : 1 < 2 * Δ * m := by
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * Δ)).1
      ((le_max_right _ _).trans_lt hmN'); linarith
  obtain ⟨enc, dec, herr⟩ := hIRm
  set l := ⌊(m : ℝ) * R⌋₊ with hl
  have hH := isUniversalHashFamily_finiteBitUniversalHashFamily (Fin m → X) l
  have : Nonempty ↥(finiteBitUniversalHashFamily (Fin m → X) l) := hH.nonempty.to_subtype
  refine ⟨l, hashReconcileProtocol (Y := Y) enc dec (finiteBitUniversalHashFamily (Fin m → X) l),
    ?_, ?_, ?_⟩
  · -- rate
    have hfl : (m : ℝ) * R < l + 1 := Nat.lt_floor_add_one _
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  · -- reliability
    refine (hashReconcile_errorProb_le P enc dec _).trans ?_
    rw [← hPxy]; exact herr
  · -- secrecy
    have hH0 : 0 ≤ pmfCondEntropy2 Pxy := pmfCondEntropy2_nonneg _
    have hκ_lt : (⌈(m : ℝ) * (pmfCondEntropy2 Pxy + Δ)⌉₊ : ℝ) <
        m * (pmfCondEntropy2 Pxy + Δ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hl_le : (l : ℝ) ≤ m * R := Nat.floor_le (by positivity)
    have hrate : (l : ℝ) + Real.logb 2
        (Fintype.card (Fin ⌈(m : ℝ) * (pmfCondEntropy2 Pxy + Δ)⌉₊ → Bool)) ≤
        (m : ℝ) * (pmfCondEntropy2 Pxz - Δ) := by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
        Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
      have : pmfCondEntropy2 Pxz = pmfCondEntropy2 Pxy + R + 4 * Δ := by
        rw [hΔdef]; ring
      rw [this]; nlinarith
    have hsd := hPAm l hrate (fun xz ↦ PMF.pure (enc xz.1)) hH
    refine (hashReconcile_secrecyDist_le P enc dec hH _ ?_).trans hsd
    rw [hPxz, ← map_coordTuple_pi (n := m) P fun t ↦ (t.1, t.2.2), PMF.map_comp, PMF.bind_map]
    simp only [PMF.pure_map]
    rw [← PMF.bind_pure_comp]
    rfl

end Achievability

/-! ### 4. Trivial rate bound and the one-way capacity lower bound -/

section CapacityLowerBound

variable {X Y Z : Type*}

private lemma toOuterMeasure_toReal_eq_sum {α : Type*} [Fintype α] (p : PMF α) (s : Set α)
    [DecidablePred (· ∈ s)] :
    (p.toOuterMeasure s).toReal = ∑ x, if x ∈ s then (p x).toReal else 0 := by
  rw [PMF.toOuterMeasure_apply_fintype, ENNReal.toReal_sum fun x _ ↦ ?_]
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : x ∈ s
    · rw [Set.indicator_of_mem hx, ite_eq_left hx]
    · rw [Set.indicator_of_notMem hx, ite_eq_right hx, ENNReal.toReal_zero]
  · by_cases hx : x ∈ s
    · rw [Set.indicator_of_mem hx]; exact PMF.apply_ne_top _ _
    · rw [Set.indicator_of_notMem hx]; exact ENNReal.zero_ne_top

private lemma sum_sub_le_statisticalDistance {α : Type*} [Fintype α] (p q : PMF α)
    (E : Set α) [DecidablePred (· ∈ E)] :
    (∑ x, if x ∈ E then (p x).toReal - (q x).toReal else 0) ≤
      Computability.statisticalDistance p q := by
  classical
  rw [Computability.statisticalDistance_eq_sum_pos, ← Finset.sum_filter]
  set pos := fun x ↦ (q x).toReal ≤ (p x).toReal
  calc ∑ x ∈ Finset.univ.filter (· ∈ E), ((p x).toReal - (q x).toReal)
      ≤ ∑ x ∈ (Finset.univ.filter (· ∈ E)).filter pos, ((p x).toReal - (q x).toReal) := by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (· ∈ E)) pos]
        have : ∑ x ∈ (Finset.univ.filter (· ∈ E)).filter (fun x ↦ ¬ pos x),
            ((p x).toReal - (q x).toReal) ≤ 0 :=
          Finset.sum_nonpos fun x hx ↦ by
            simp only [Finset.mem_filter, pos, not_le] at hx; linarith [hx.2]
        linarith
    _ ≤ ∑ x ∈ Finset.univ.filter pos, ((p x).toReal - (q x).toReal) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun x hx ↦ by simp only [Finset.mem_filter] at hx ⊢; exact ⟨Finset.mem_univ _, hx.2⟩)
          (fun x hx _ ↦ by simp only [Finset.mem_filter, pos] at hx; linarith [hx.2])

/-- **Trivial converse** for one-way protocols: since Bob's key is a function of `(Y^m, M)` and
a strongly secret key is nearly independent of `M`,
$1 - |Y|^m / 2^l \le \Pr[K_A \ne K_B] + \mathrm{SD}$. -/
theorem one_sub_card_div_le_skaErrorProb_add [Finite X] [Fintype Y] [Fintype Z] {m l : ℕ}
    (P : PMF (X × Y × Z)) (prot : OneWaySKAProtocol X Y m l) :
    1 - (Fintype.card Y : ℝ) ^ m / 2 ^ l ≤ skaErrorProb P prot + skaStrongSecrecyDist P prot := by
  classical
  have := Fintype.ofFinite X
  set E : Set ((Fin l → Bool) × ((Fin m → Z) × prot.Msg)) :=
    {v | ∃ y : Fin m → Y, prot.bob y v.2.2 = v.1} with hE
  set q := (skaEveRealView P prot).map Prod.snd
  -- real probability of `E`
  have hreal : 1 - skaErrorProb P prot ≤
      ∑ v, if v ∈ E then (skaEveRealView P prot v).toReal else 0 := by
    rw [← toOuterMeasure_toReal_eq_sum, skaEveRealView_def, PMF.toOuterMeasure_map_apply,
      toOuterMeasure_toReal_eq_sum, skaErrorProb_def, toOuterMeasure_toReal_eq_sum,
      ← PMF.sum_toReal_eq_one (skaJointDist P prot), ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    by_cases hbad : t ∈ {t : (Fin m → X × Y × Z) × ((Fin l → Bool) × prot.Msg) |
        t.2.1 ≠ prot.bob (fun i ↦ (t.1 i).2.1) t.2.2}
    · rw [ite_eq_left hbad, sub_self]; split_ifs <;> simp
    · have hmem : t ∈ (fun t : (Fin m → X × Y × Z) × ((Fin l → Bool) × prot.Msg) ↦
          (t.2.1, (fun i ↦ (t.1 i).2.2, t.2.2))) ⁻¹' E := by
        simp only [Set.mem_ofPred_eq, not_not] at hbad
        exact ⟨_, hbad.symm⟩
      rw [ite_eq_right hbad, ite_eq_left hmem, sub_zero]
  -- ideal probability of `E`
  have hideal : (∑ v, if v ∈ E then (skaEveIdealView P prot v).toReal else 0) ≤
      (Fintype.card Y : ℝ) ^ m / 2 ^ l := by
    have hcard : ∀ e : (Fin m → Z) × prot.Msg,
        (Finset.univ.filter fun k : Fin l → Bool ↦ ((k, e) : _ × _) ∈ E).card ≤
          Fintype.card Y ^ m := by
      intro e
      calc (Finset.univ.filter fun k : Fin l → Bool ↦ ((k, e) : _ × _) ∈ E).card
          ≤ (Finset.univ.image fun y : Fin m → Y ↦ prot.bob y e.2).card := by
            refine Finset.card_le_card fun k hk ↦ ?_
            simp only [Finset.mem_filter, hE, Set.mem_ofPred_eq] at hk
            obtain ⟨y, hy⟩ := hk.2
            exact Finset.mem_image.2 ⟨y, Finset.mem_univ _, hy⟩
        _ ≤ (Finset.univ : Finset (Fin m → Y)).card := Finset.card_image_le
        _ = Fintype.card Y ^ m := by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    have hunif : ∀ k : Fin l → Bool,
        (PMF.uniformFintype (Fin l → Bool) k).toReal = 1 / 2 ^ l := by
      intro k
      rw [PMF.uniformFintype_apply, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        ENNReal.toReal_inv, Nat.cast_pow, ENNReal.toReal_pow, Nat.cast_ofNat,
        ENNReal.toReal_ofNat, one_div]
    calc (∑ v, if v ∈ E then (skaEveIdealView P prot v).toReal else 0)
        = ∑ e, (q e).toReal *
            (((Finset.univ.filter fun k : Fin l → Bool ↦ ((k, e) : _ × _) ∈ E).card : ℝ) /
              2 ^ l) := by
          rw [Fintype.sum_prod_type_right]
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          simp only [skaEveIdealView_def, PMF.prod_apply, ENNReal.toReal_mul, hunif]
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          ring
      _ ≤ ∑ e, (q e).toReal * ((Fintype.card Y : ℝ) ^ m / 2 ^ l) := by
          refine Finset.sum_le_sum fun e _ ↦ ?_
          refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          gcongr
          exact_mod_cast hcard e
      _ = (Fintype.card Y : ℝ) ^ m / 2 ^ l := by
          rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  have hsd := sum_sub_le_statisticalDistance (skaEveRealView P prot) (skaEveIdealView P prot) E
  have hsplit : (∑ v, if v ∈ E then (skaEveRealView P prot v).toReal -
      (skaEveIdealView P prot v).toReal else 0) =
      (∑ v, if v ∈ E then (skaEveRealView P prot v).toReal else 0) -
        ∑ v, if v ∈ E then (skaEveIdealView P prot v).toReal else 0 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs <;> simp
  rw [hsplit] at hsd
  rw [skaStrongSecrecyDist_def]
  linarith

/-- The trivial zero-length one-way protocol: Alice sends nothing and both keys are empty. -/
private def trivialOneWayProtocol (X Y : Type*) (m : ℕ) : OneWaySKAProtocol X Y m 0 where
  Msg := Unit
  alice _ := PMF.pure (fun i ↦ i.elim0, ())
  bob _ _ := fun i ↦ i.elim0

private lemma map_snd_apply_of_subsingleton {K E : Type*} [Subsingleton K] (r : PMF (K × E))
    (k : K) (e : E) : (r.map Prod.snd) e = r (k, e) := by
  classical
  rw [PMF.map_apply, tsum_eq_single (k, e)]
  · simp
  · intro t ht
    rw [ite_eq_right]
    intro h
    exact ht (Prod.ext (Subsingleton.elim _ _) h.symm)

/-- The rate `0` is one-way achievable for every source. -/
theorem isOneWayAchievableRate_zero [Fintype Z] (P : PMF (X × Y × Z)) :
    IsOneWayAchievableRate P 0 := by
  classical
  refine ⟨le_rfl, fun ε hε δ hδ ↦ Eventually.of_forall fun m ↦
    ⟨0, trivialOneWayProtocol X Y m, ?_, ?_, ?_⟩⟩
  · simp only [Nat.cast_zero, zero_div, zero_sub, neg_nonpos]; exact hε.le
  · have hempty : {t : (Fin m → X × Y × Z) × ((Fin 0 → Bool) × (trivialOneWayProtocol X Y m).Msg) |
        t.2.1 ≠ (trivialOneWayProtocol X Y m).bob (fun i ↦ (t.1 i).2.1) t.2.2} = ∅ :=
      Set.eq_empty_of_forall_notMem fun t ht ↦ ht (Subsingleton.elim _ _)
    rw [skaErrorProb_def, hempty,
      (PMF.toOuterMeasure_apply_eq_zero_iff _ _).2 (Set.disjoint_empty _), ENNReal.toReal_zero]
    exact hε.le
  · have heq : skaEveRealView P (trivialOneWayProtocol X Y m) =
        skaEveIdealView P (trivialOneWayProtocol X Y m) := by
      ext ⟨k, e⟩
      rw [skaEveIdealView_def, PMF.prod_apply, PMF.uniformFintype_apply,
        map_snd_apply_of_subsingleton _ k e]
      simp
    rw [skaStrongSecrecyDist_def, heq, Computability.statisticalDistance_self]
    exact hδ.le

/-- Every one-way achievable rate is at most `log₂ |Y| + 2` (from
`one_sub_card_div_le_skaErrorProb_add`). -/
theorem IsOneWayAchievableRate.le_logb_card [Finite X] [Fintype Y] [Fintype Z]
    {P : PMF (X × Y × Z)} {R : ℝ} (h : IsOneWayAchievableRate P R) :
    R ≤ Real.logb 2 (Fintype.card Y) + 2 := by
  obtain ⟨⟨x₀, y₀, z₀⟩, -⟩ := P.support_nonempty
  have hY : (1 : ℝ) ≤ Fintype.card Y := by
    exact_mod_cast Fintype.card_pos_iff.2 ⟨y₀⟩
  obtain ⟨m, ⟨l, prot, hrate, herr, hsec⟩, hm⟩ :=
    ((h.2 (1 / 4) (by norm_num) (1 / 4) (by norm_num)).and (eventually_ge_atTop 1)).exists
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have htriv := one_sub_card_div_le_skaErrorProb_add P prot
  have hpow : (2 : ℝ) ^ l ≤ 2 * (Fintype.card Y : ℝ) ^ m := by
    have h2l : (0 : ℝ) < 2 ^ l := by positivity
    have : (1 : ℝ) / 2 ≤ (Fintype.card Y : ℝ) ^ m / 2 ^ l := by linarith
    rw [le_div_iff₀ h2l] at this; linarith
  have hlog : (l : ℝ) ≤ 1 + m * Real.logb 2 (Fintype.card Y) := by
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hpow
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one,
      Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one (by norm_num),
      Real.logb_pow] at this
  have hlogY : 0 ≤ Real.logb 2 (Fintype.card Y) := Real.logb_nonneg (by norm_num) hY
  have hlm : (l : ℝ) / m ≤ 1 + Real.logb 2 (Fintype.card Y) := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  linarith

/-- The set of one-way achievable rates is bounded above. -/
theorem oneWaySKA_rate_bddAbove [Finite X] [Finite Y] [Fintype Z] (P : PMF (X × Y × Z)) :
    BddAbove {R | IsOneWayAchievableRate P R} := by
  have := Fintype.ofFinite Y
  exact ⟨Real.logb 2 (Fintype.card Y) + 2, fun _ hR ↦ IsOneWayAchievableRate.le_logb_card hR⟩

/-- **One-way secret-key capacity lower bound (Maurer 1993; Ahlswede–Csiszár 1993)**:
`max (I₂(X; Y) - I₂(X; Z)) 0 ≤ oneWaySecretKeyCapacity P`. -/
theorem oneWaySecretKeyCapacity_ge [Fintype X] [Fintype Y] [Fintype Z] (P : PMF (X × Y × Z)) :
    max (mutualInfo2 P Prod.fst (fun t ↦ t.2.1) - mutualInfo2 P Prod.fst (fun t ↦ t.2.2)) 0 ≤
      oneWaySecretKeyCapacity P := by
  rw [oneWaySecretKeyCapacity_def]
  have hbdd := oneWaySKA_rate_bddAbove P
  refine max_le ?_ (le_csSup hbdd (isOneWayAchievableRate_zero P))
  refine le_of_forall_lt_imp_le_of_dense fun R hR ↦ ?_
  rcases lt_or_ge R 0 with hR0 | hR0
  · exact hR0.le.trans (le_csSup hbdd (isOneWayAchievableRate_zero P))
  · exact le_csSup hbdd (oneWaySKA_achievable P hR0 hR)

end CapacityLowerBound

end PaperLib.InformationTheory.Cryptography.SecretKeyAgreement
