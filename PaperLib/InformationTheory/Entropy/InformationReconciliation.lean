module

public import PaperLib.Combinatorics.SetFamily.UniversalHash.Basic
public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import PaperLib.InformationTheory.Entropy.Conditional

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Base-$2$ Conditional Entropy, Universal Hashing, and Slepian–Wolf Reconciliation

Base-$2$ conditional Shannon entropy on finite alphabets, a canonical finite-domain $2$-universal
bitstring hash family transported from `PaperLib.HashFamily.f2LinearHashFamily`, conditional
surprisal concentration, and Slepian–Wolf information reconciliation with full receiver side
information under standard Lean axioms.

## Main declarations

- `InformationTheory.pmfCondEntropy2`, `InformationTheory.channelCondEntropy2`,
  `InformationTheory.pmfCondEntropy2_prod`, `InformationTheory.pmfCondEntropy2_chain_rule`,
  `InformationTheory.pmfCondEntropy2_equiv`: base-$2$ conditional Shannon entropy and its basic
  product, chain-rule, and equivalence-invariance identities.
- `InformationTheory.finiteBitUniversalHashFamily`,
  `InformationTheory.isUniversalHashFamily_finiteBitUniversalHashFamily`: canonical $2$-universal
  bitstring hash family on any finite domain `α`.
- `InformationTheory.condSurprisal2`, `InformationTheory.IsCondTypical`,
  `InformationTheory.prob_pi_atyp_condSurprisal2_le`,
  `InformationTheory.condTypicalHashDecoder`, `InformationTheory.reconciliationErrorProb`,
  `InformationTheory.infoReconciliation_expected_error_bound`,
  `InformationTheory.infoReconciliation_expected_error_le`,
  `InformationTheory.exists_infoReconciliation_code`,
  `InformationTheory.exists_bool_infoReconciliation_witness`.
-/

public section
noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

namespace InformationTheory

section ConditionalEntropy2
variable {X Y Z X' Y' : Type*} [Fintype X] [Fintype Y]

private lemma log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

private lemma log_two_ne_zero : Real.log (2 : ℝ) ≠ 0 := log_two_pos.ne'

/-- Base-$2$ conditional Shannon entropy $H_2(X \mid Y)$ (in bits) of `P : PMF (X × Y)`. -/
def pmfCondEntropy2 (P : PMF (X × Y)) : ℝ :=
  (@condEntropyReal X Y _ _ ⊤ ⊤
    (@PMF.toMeasure (X × Y) (@Prod.instMeasurableSpace X Y ⊤ ⊤) P)) / Real.log 2

/-- Definitional unfolding of `pmfCondEntropy2`. -/
lemma pmfCondEntropy2_def (P : PMF (X × Y)) :
    pmfCondEntropy2 P = (@condEntropyReal X Y _ _ ⊤ ⊤
      (@PMF.toMeasure (X × Y) (@Prod.instMeasurableSpace X Y ⊤ ⊤) P)) / Real.log 2 := by rfl

/-- Explicit base-$2$ finite-sum representation of `pmfCondEntropy2 P`. -/
theorem pmfCondEntropy2_eq_sum (P : PMF (X × Y)) :
    pmfCondEntropy2 P = ∑ y : Y, ∑ x : X,
      (P (x, y)).toReal * Real.logb 2 ((P.map Prod.snd y).toReal / (P (x, y)).toReal) := by
  let _ : MeasurableSpace X := ⊤; let _ : MeasurableSpace Y := ⊤
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  rw [pmfCondEntropy2_def, condEntropyReal_def, Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Finset.sum_div]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Measure.real, P.toMeasure_apply_singleton (x, y) (measurableSet_singleton _), Measure.snd,
    Measure.real, PMF.toMeasure_map _ _ measurable_snd,
    (P.map Prod.snd).toMeasure_apply_singleton y (measurableSet_singleton _), Real.logb,
    mul_div_assoc]

/-- Chain-rule difference formula $H_2(X \mid Y) = (H_{\mathbb{R}}(P) - H_{\mathbb{R}}(P_Y)) /
\log 2$ for `pmfCondEntropy2`. -/
theorem pmfCondEntropy2_eq_sub (P : PMF (X × Y)) :
    pmfCondEntropy2 P =
      (pmfShannonEntropyReal P - pmfShannonEntropyReal (P.map Prod.snd)) / Real.log 2 := by
  let _ : MeasurableSpace X := ⊤; let _ : MeasurableSpace Y := ⊤
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  have hsnd : shannonEntropyReal P.toMeasure.snd = pmfShannonEntropyReal (P.map Prod.snd) := by
    rw [Measure.snd, PMF.toMeasure_map _ _ measurable_snd, shannonEntropyReal_toMeasure]
  rw [pmfCondEntropy2_def]; congr 1
  linarith [shannonEntropyReal_eq_snd_add_condEntropyReal P.toMeasure,
    shannonEntropyReal_toMeasure P]

/-- Base-$2$ conditional Shannon entropy `pmfCondEntropy2 P` is nonnegative. -/
theorem pmfCondEntropy2_nonneg (P : PMF (X × Y)) : 0 ≤ pmfCondEntropy2 P := by
  let _ : MeasurableSpace X := ⊤; let _ : MeasurableSpace Y := ⊤
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  rw [pmfCondEntropy2_def]
  exact div_nonneg (condEntropyReal_nonneg P.toMeasure) log_two_pos.le

/-- Conditional entropy of an independent product `p.prod q` reduces to `pmfEntropyBase 2 p`. -/
theorem pmfCondEntropy2_prod (p : PMF X) (q : PMF Y) :
    pmfCondEntropy2 (p.prod q) = pmfEntropyBase 2 p := by
  have hsnd : (p.prod q).map Prod.snd = q := by
    have hp1 : ∑ x : X, p x = 1 := by rw [← p.tsum_coe, tsum_fintype]
    rw [PMF.map_snd_eq_iff_fintype]; intro y
    simp_rw [PMF.prod_apply, ← Finset.sum_mul, hp1, one_mul]
  have hprod : pmfShannonEntropyReal (p.prod q) =
      pmfShannonEntropyReal p + pmfShannonEntropyReal q := by
    have h1 := congrArg ENNReal.toReal (pmfRenyiEntropy_prod (1 : ℝ≥0∞) p q)
    rw [pmfRenyiEntropy_one, pmfRenyiEntropy_one, pmfRenyiEntropy_one,
      pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal p,
      pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal q,
      pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal (p.prod q),
      ← ENNReal.ofReal_add (pmfShannonEntropyReal_nonneg p) (pmfShannonEntropyReal_nonneg q),
      ENNReal.toReal_ofReal (pmfShannonEntropyReal_nonneg _),
      ENNReal.toReal_ofReal (add_nonneg (pmfShannonEntropyReal_nonneg p)
        (pmfShannonEntropyReal_nonneg q))] at h1
    exact h1
  rw [pmfCondEntropy2_eq_sub, hsnd, hprod, add_sub_cancel_right, pmfEntropyBase_def,
    Nat.cast_ofNat, ← pmfShannonEntropyReal_def]

/-- Additive chain rule for base-$2$ conditional Shannon entropy:
$H_2(X, Y \mid Z) = H_2(X \mid Z) + H_2(Y \mid X, Z)$. -/
theorem pmfCondEntropy2_chain_rule [Fintype Z] (P : PMF ((X × Y) × Z)) :
    pmfCondEntropy2 P = pmfCondEntropy2 (P.map fun t ↦ (t.1.1, t.2)) +
      pmfCondEntropy2 (P.map fun t ↦ (t.1.2, (t.1.1, t.2))) := by
  have hinj : Function.Injective (fun t : (X × Y) × Z ↦ (t.1.2, (t.1.1, t.2))) := by
    rintro ⟨⟨x₁, y₁⟩, z₁⟩ ⟨⟨x₂, y₂⟩, z₂⟩ h
    simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl
  have hm1 : (P.map fun t ↦ (t.1.1, t.2)).map Prod.snd = P.map Prod.snd := by
    rw [PMF.map_comp]; rfl
  have hm2 : (P.map fun t ↦ (t.1.2, (t.1.1, t.2))).map Prod.snd =
      P.map fun t ↦ (t.1.1, t.2) := by
    rw [PMF.map_comp]; rfl
  rw [pmfCondEntropy2_eq_sub, pmfCondEntropy2_eq_sub, pmfCondEntropy2_eq_sub, hm1, hm2,
    pmfShannonEntropyReal_map_of_injective P hinj]; ring

/-- Invariance of `pmfCondEntropy2` under product equivalences `Prod.map e₁ e₂`. -/
theorem pmfCondEntropy2_equiv [Fintype X'] [Fintype Y'] (e₁ : X ≃ X') (e₂ : Y ≃ Y')
    (P : PMF (X × Y)) : pmfCondEntropy2 (P.map (Prod.map e₁ e₂)) = pmfCondEntropy2 P := by
  have hsnd : (P.map (Prod.map e₁ e₂)).map Prod.snd = (P.map Prod.snd).map e₂ := by
    rw [PMF.map_comp, PMF.map_comp]; rfl
  rw [pmfCondEntropy2_eq_sub, pmfCondEntropy2_eq_sub, hsnd,
    pmfShannonEntropyReal_map_of_injective P (e₁.injective.prodMap e₂.injective),
    pmfShannonEntropyReal_map_of_injective (P.map Prod.snd) e₂.injective]

/-- Base-$2$ conditional Shannon entropy $H_2(X \mid Y)$ of $X \sim p$ across `W`. -/
def channelCondEntropy2 (p : PMF X) (W : DiscreteChannel X Y) : ℝ :=
  pmfCondEntropy2 (channelJointPMF p W)

/-- Definitional unfolding of `channelCondEntropy2`. -/
lemma channelCondEntropy2_def (p : PMF X) (W : DiscreteChannel X Y) :
    channelCondEntropy2 p W = pmfCondEntropy2 (channelJointPMF p W) := by rfl

/-- Mutual-information identity $H_2(X \mid Y) = H_2(p) - I(p, W)$ for `channelCondEntropy2`. -/
theorem channelCondEntropy2_eq_sub (p : PMF X) (W : DiscreteChannel X Y) :
    channelCondEntropy2 p W = pmfEntropyBase 2 p - channelMutualInfo p W := by
  rw [channelCondEntropy2_def, pmfCondEntropy2_eq_sub, map_snd_channelJointPMF,
    pmfShannonEntropyReal_channelJointPMF, pmfEntropyBase_def, Nat.cast_ofNat,
    ← pmfShannonEntropyReal_def, channelMutualInfo_def]; ring

/-- Explicit double-sum formula for `channelCondEntropy2 p W`. -/
theorem channelCondEntropy2_eq_sum (p : PMF X) (W : DiscreteChannel X Y) :
    channelCondEntropy2 p W = ∑ x : X, ∑ y : Y, (p x).toReal * (W x y).toReal *
      Real.logb 2 ((channelOutputPMF p W y).toReal / ((p x).toReal * (W x y).toReal)) := by
  rw [channelCondEntropy2_def, pmfCondEntropy2_eq_sum, Finset.sum_comm, map_snd_channelJointPMF]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  rw [channelJointPMF_apply, ENNReal.toReal_mul]

/-- Nonnegativity of `channelCondEntropy2`: $0 \le H_2(X \mid Y)$. -/
theorem channelCondEntropy2_nonneg (p : PMF X) (W : DiscreteChannel X Y) :
    0 ≤ channelCondEntropy2 p W := by
  rw [channelCondEntropy2_def]; exact pmfCondEntropy2_nonneg (channelJointPMF p W)

/-- Conditioning reduces entropy: `channelCondEntropy2 p W ≤ pmfEntropyBase 2 p`. -/
theorem channelCondEntropy2_le_pmfEntropyBase_two (p : PMF X) (W : DiscreteChannel X Y) :
    channelCondEntropy2 p W ≤ pmfEntropyBase 2 p := by
  rw [channelCondEntropy2_eq_sub]; linarith [channelMutualInfo_nonneg p W]

/-- Input-alphabet cardinality bound `channelCondEntropy2 p W ≤ Real.logb 2 (Fintype.card X)`. -/
theorem channelCondEntropy2_le_logb_card (p : PMF X) (W : DiscreteChannel X Y) :
    channelCondEntropy2 p W ≤ Real.logb 2 (Fintype.card X) := by
  refine (channelCondEntropy2_le_pmfEntropyBase_two p W).trans ?_
  rw [pmfEntropyBase_def, Nat.cast_ofNat, ← pmfShannonEntropyReal_def, Real.logb]
  exact div_le_div_of_nonneg_right (pmfShannonEntropyReal_le_log_card p) log_two_pos.le

/-- For uniform binary input across $\mathrm{BSC}(q)$, $H_2(X \mid Y) = H_2(q)$. -/
@[simp, grind =]
theorem channelCondEntropy2_uniform_binarySymmetricChannel {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    channelCondEntropy2 (PMF.uniformFintype Bool) (binarySymmetricChannel q hq0 hq1) =
      Real.qaryEntropyBase 2 q := by
  have hunif : pmfEntropyBase 2 (PMF.uniformFintype Bool) = 1 := by
    rw [pmfEntropyBase_def, Nat.cast_ofNat, ← pmfShannonEntropyReal_def,
      (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype Bool)).mpr rfl,
      Fintype.card_bool, Nat.cast_ofNat, div_self log_two_ne_zero]
  rw [channelCondEntropy2_eq_sub, hunif,
    channelMutualInfo_uniformFintype_binarySymmetricChannel q hq0 hq1]; ring

/-- For a constant channel `fun _ ↦ Q`,
`channelCondEntropy2 p (fun _ ↦ Q) = pmfEntropyBase 2 p`. -/
theorem channelCondEntropy2_const (p : PMF X) (Q : PMF Y) :
    channelCondEntropy2 p (fun _ ↦ Q) = pmfEntropyBase 2 p := by
  have hout : channelOutputPMF p (fun _ ↦ Q) = Q := by
    ext y; rw [channelOutputPMF_def, PMF.bind_const]
  have hmi : channelMutualInfo p (fun _ ↦ Q) = 0 := by
    rw [channelMutualInfo_def, hout, ← Finset.sum_mul, p.sum_toReal_eq_one, one_mul, sub_self,
      zero_div]
  rw [channelCondEntropy2_eq_sub, hmi, sub_zero]

/-- For uniform binary input and a constant channel `fun _ : Bool ↦ Q`,
$H_2(X \mid Y) = 1$ bit. -/
theorem channelCondEntropy2_uniform_bool_const (Q : PMF Y) :
    channelCondEntropy2 (PMF.uniformFintype Bool) (fun _ : Bool ↦ Q) = 1 := by
  rw [channelCondEntropy2_const, pmfEntropyBase_def, Nat.cast_ofNat, ← pmfShannonEntropyReal_def,
    (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype Bool)).mpr rfl,
    Fintype.card_bool, Nat.cast_ofNat, div_self log_two_ne_zero]

end ConditionalEntropy2

section UniversalHashConstructor

private def oneHotBool {α : Type*} [Fintype α] (x : α) : Fin (Fintype.card α) → Bool :=
  fun j ↦ decide (j = Fintype.equivFin α x)

private lemma oneHotBool_injective {α : Type*} [Fintype α] :
    Function.Injective (oneHotBool (α := α)) := fun x₁ x₂ h ↦ by
  have hx := congrFun h (Fintype.equivFin α x₁)
  simp only [oneHotBool] at hx
  have htrue : decide (Fintype.equivFin α x₁ = Fintype.equivFin α x₂) = true := by
    rw [← hx]; decide
  exact (Fintype.equivFin α).injective (of_decide_eq_true htrue)

/-- Canonical finite-domain $2$-universal hash family mapping any finite type `α` into `κ`-bit
strings `Fin κ → Bool`, obtained by evaluating `PaperLib.HashFamily.f2LinearHashFamily`
on indicator basis vectors indexed by `Fintype.equivFin α`. -/
def finiteBitUniversalHashFamily (α : Type*) [Fintype α] (κ : ℕ) :
    Finset (α → (Fin κ → Bool)) := by
  classical
  exact (PaperLib.HashFamily.f2LinearHashFamily (Fintype.card α) κ).image
    (fun h x ↦ h (fun j ↦ decide (j = Fintype.equivFin α x)))

/-- Definitional unfolding of `finiteBitUniversalHashFamily`. -/
lemma finiteBitUniversalHashFamily_def (α : Type*) [Fintype α] (κ : ℕ) :
    finiteBitUniversalHashFamily α κ = by
      classical
      exact (PaperLib.HashFamily.f2LinearHashFamily (Fintype.card α) κ).image
        (fun h x ↦ h (fun j ↦ decide (j = Fintype.equivFin α x))) := by rfl

/-- The canonical finite-domain bitstring hash family `finiteBitUniversalHashFamily α κ` is a
$2$-universal hash family. -/
theorem isUniversalHashFamily_finiteBitUniversalHashFamily (α : Type*) [Fintype α] (κ : ℕ) :
    PaperLib.HashFamily.IsUniversalHashFamily (finiteBitUniversalHashFamily α κ) := by
  classical
  set H₀ := PaperLib.HashFamily.f2LinearHashFamily (Fintype.card α) κ
  let φ : ((Fin (Fintype.card α) → Bool) → (Fin κ → Bool)) → (α → (Fin κ → Bool)) :=
    fun h x ↦ h (oneHotBool x)
  have hH₀ : PaperLib.HashFamily.IsUniversalHashFamily H₀ :=
    PaperLib.HashFamily.isUniversalHashFamily_f2LinearHashFamily (Fintype.card α) κ
  have hinj : Set.InjOn φ H₀ := by
    intro h₁ hh₁ h₂ hh₂ hEq
    dsimp only [H₀] at hh₁ hh₂
    rw [PaperLib.HashFamily.f2LinearHashFamily_def, PaperLib.HashFamily.linearHashFamily_def,
      Finset.mem_coe, Finset.mem_image] at hh₁ hh₂
    obtain ⟨g₁, hg₁, rfl⟩ := hh₁
    obtain ⟨g₂, hg₂, rfl⟩ := hh₂
    obtain ⟨M₁, _, rfl⟩ := Finset.mem_image.mp hg₁
    obtain ⟨M₂, _, rfl⟩ := Finset.mem_image.mp hg₂
    have hM : M₁ = M₂ := by
      ext i j
      have hx := congrFun (congrFun hEq ((Fintype.equivFin α).symm j)) i
      have hsingle : (fun k ↦ PaperLib.HashFamily.boolEquivZModTwo
          (oneHotBool ((Fintype.equivFin α).symm j) k)) = Pi.single j (1 : ZMod 2) := by
        funext k
        simp only [oneHotBool, Equiv.apply_symm_apply,
          PaperLib.HashFamily.boolEquivZModTwo_apply, Pi.single_apply]
        by_cases hk : k = j <;> simp [hk]
      have hzi := congrArg PaperLib.HashFamily.boolEquivZModTwo hx
      change PaperLib.HashFamily.boolEquivZModTwo (PaperLib.HashFamily.boolEquivZModTwo.symm
        (M₁.mulVec (fun k ↦ PaperLib.HashFamily.boolEquivZModTwo
          (oneHotBool ((Fintype.equivFin α).symm j) k)) i)) =
        PaperLib.HashFamily.boolEquivZModTwo (PaperLib.HashFamily.boolEquivZModTwo.symm
        (M₂.mulVec (fun k ↦ PaperLib.HashFamily.boolEquivZModTwo
          (oneHotBool ((Fintype.equivFin α).symm j) k)) i)) at hzi
      rw [hsingle, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
        Matrix.mulVec_single_one, Matrix.mulVec_single_one] at hzi
      exact hzi
    subst hM; rfl
  have himg_eq : finiteBitUniversalHashFamily α κ = H₀.image φ := by
    rw [finiteBitUniversalHashFamily_def]; ext g; simp only [Finset.mem_image]; rfl
  rw [himg_eq, PaperLib.HashFamily.isUniversalHashFamily_iff]
  refine ⟨hH₀.nonempty.image φ, ⟨fun _ ↦ false⟩, fun x₁ x₂ hx ↦ ?_⟩
  have hfilt : ((H₀.image φ).filter fun g ↦ g x₁ = g x₂) =
      (H₀.filter fun h ↦ h (oneHotBool x₁) = h (oneHotBool x₂)).image φ := by
    ext g; simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨h, hh, rfl⟩, hg⟩; exact ⟨h, ⟨hh, hg⟩, rfl⟩
    · rintro ⟨h, ⟨hh, hxy⟩, rfl⟩; exact ⟨⟨h, hh, rfl⟩, hxy⟩
  have hinj_filt : Set.InjOn φ ↑(H₀.filter fun h ↦ h (oneHotBool x₁) = h (oneHotBool x₂)) :=
    hinj.mono (by intro h hh; exact (Finset.mem_filter.mp hh).1)
  rw [hfilt, Finset.card_image_of_injOn hinj_filt, Finset.card_image_of_injOn hinj]
  exact hH₀.collision_prob_le (oneHotBool_injective.ne hx)

end UniversalHashConstructor

section InformationReconciliation
variable {X Y : Type*}

/-- Base-$2$ conditional surprisal $\log_2(P_Y(y) / P(x, y))$ of $z = (x, y) \in X \times Y$. -/
def condSurprisal2 (P : PMF (X × Y)) (z : X × Y) : ℝ :=
  Real.logb 2 ((P.map Prod.snd z.2).toReal / (P z).toReal)

/-- Definitional unfolding of `condSurprisal2`. -/
lemma condSurprisal2_def (P : PMF (X × Y)) :
    condSurprisal2 P = fun z ↦ Real.logb 2 ((P.map Prod.snd z.2).toReal / (P z).toReal) := by
  rfl

/-- Pointwise evaluation of `condSurprisal2 P (x, y)`. -/
@[simp, grind =] theorem condSurprisal2_apply (P : PMF (X × Y)) (x : X) (y : Y) :
    condSurprisal2 P (x, y) = Real.logb 2 ((P.map Prod.snd y).toReal / (P (x, y)).toReal) := by
  rfl

/-- Expectation of `condSurprisal2 P` under `P` equals `pmfCondEntropy2 P`. -/
theorem sum_condSurprisal2_eq_pmfCondEntropy2 [Fintype X] [Fintype Y] (P : PMF (X × Y)) :
    (∑ z : X × Y, (P z).toReal * condSurprisal2 P z) = pmfCondEntropy2 P := by
  rw [pmfCondEntropy2_eq_sum, Fintype.sum_prod_type_right]
  exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ by rw [condSurprisal2_apply]

/-- Upper conditional-typicality predicate for blocklength `m` and tolerance `δ`: every block
coordinate `(xVec i, yVec i)` has positive joint probability and the cumulative conditional
surprisal is at most `m * (pmfCondEntropy2 P + δ)`. -/
def IsCondTypical [Fintype X] [Fintype Y] (P : PMF (X × Y)) (δ : ℝ) {m : ℕ}
    (xVec : Fin m → X) (yVec : Fin m → Y) : Prop :=
  (∀ i : Fin m, P (xVec i, yVec i) ≠ 0) ∧
    (∑ i : Fin m, condSurprisal2 P (xVec i, yVec i)) ≤ (m : ℝ) * (pmfCondEntropy2 P + δ)

/-- Definitional unfolding of `IsCondTypical`. -/
lemma isCondTypical_def [Fintype X] [Fintype Y] (P : PMF (X × Y)) (δ : ℝ) {m : ℕ}
    (xVec : Fin m → X) (yVec : Fin m → Y) :
    IsCondTypical P δ xVec yVec = ((∀ i : Fin m, P (xVec i, yVec i) ≠ 0) ∧
      (∑ i : Fin m, condSurprisal2 P (xVec i, yVec i)) ≤ (m : ℝ) * (pmfCondEntropy2 P + δ)) := by
  rfl

/-- Characterization of `IsCondTypical`. -/
@[simp, grind =]
theorem isCondTypical_iff [Fintype X] [Fintype Y] (P : PMF (X × Y)) (δ : ℝ) {m : ℕ}
    (xVec : Fin m → X) (yVec : Fin m → Y) :
    IsCondTypical P δ xVec yVec ↔ (∀ i : Fin m, P (xVec i, yVec i) ≠ 0) ∧
      (∑ i : Fin m, condSurprisal2 P (xVec i, yVec i)) ≤ (m : ℝ) * (pmfCondEntropy2 P + δ) := by
  rfl

/-- Conditional-typical hash decoder for Slepian–Wolf information reconciliation: given hash
function `h : (Fin m → X) → β`, digest `c : β`, and side-information sequence `yVec : Fin m → Y`,
selects an `xVec` in the conditional-typical set matching `c` if one exists. -/
def condTypicalHashDecoder [Fintype X] [Nonempty X] [Fintype Y]
    (P : PMF (X × Y)) (δ : ℝ) {m : ℕ} {β : Type*} (h : (Fin m → X) → β)
    (c : β) (yVec : Fin m → Y) : Fin m → X := by
  classical
  exact if hex : ∃ xVec : Fin m → X, IsCondTypical P δ xVec yVec ∧ h xVec = c then
    Classical.choose hex else Classical.arbitrary (Fin m → X)

/-- Definitional unfolding of `condTypicalHashDecoder`. -/
lemma condTypicalHashDecoder_def [Fintype X] [Nonempty X] [Fintype Y]
    (P : PMF (X × Y)) (δ : ℝ) {m : ℕ} {β : Type*} (h : (Fin m → X) → β)
    (c : β) (yVec : Fin m → Y) :
    condTypicalHashDecoder P δ h c yVec = by
      classical
      exact if hex : ∃ xVec : Fin m → X, IsCondTypical P δ xVec yVec ∧ h xVec = c then
        Classical.choose hex else Classical.arbitrary (Fin m → X) := by rfl

/-- Block decoding error probability
$\Pr_{(X^m, Y^m) \sim P^{\otimes m}}(\mathrm{dec}(\mathrm{enc}(X^m), Y^m) \ne X^m)$
of an information reconciliation encoder `enc` and decoder `dec`. -/
def reconciliationErrorProb [Fintype X] [Fintype Y] {β : Type*} (P : PMF (X × Y)) {m : ℕ}
    (enc : (Fin m → X) → β) (dec : β → (Fin m → Y) → (Fin m → X)) : ℝ :=
  ∑ z : Fin m → X × Y,
    ({w : Fin m → X × Y | dec (enc (fun i ↦ (w i).1)) (fun i ↦ (w i).2) ≠
        fun i ↦ (w i).1}).indicator (fun w ↦ (PMF.pi (fun _ : Fin m ↦ P) w).toReal) z

/-- Definitional unfolding of `reconciliationErrorProb`. -/
lemma reconciliationErrorProb_def [Fintype X] [Fintype Y] {β : Type*} (P : PMF (X × Y)) {m : ℕ}
    (enc : (Fin m → X) → β) (dec : β → (Fin m → Y) → (Fin m → X)) :
    reconciliationErrorProb P enc dec = ∑ z : Fin m → X × Y,
      ({w : Fin m → X × Y | dec (enc (fun i ↦ (w i).1)) (fun i ↦ (w i).2) ≠
          fun i ↦ (w i).1}).indicator (fun w ↦ (PMF.pi (fun _ : Fin m ↦ P) w).toReal) z := by
  rfl

/-- Explicit `if`-sum formula for `reconciliationErrorProb` when `X` has decidable equality. -/
theorem reconciliationErrorProb_eq_sum [Fintype X] [DecidableEq X] [Fintype Y] {β : Type*}
    (P : PMF (X × Y)) {m : ℕ} (enc : (Fin m → X) → β)
    (dec : β → (Fin m → Y) → (Fin m → X)) :
    reconciliationErrorProb P enc dec = ∑ z : Fin m → X × Y,
      if dec (enc (fun i ↦ (z i).1)) (fun i ↦ (z i).2) ≠ (fun i ↦ (z i).1) then
        (PMF.pi (fun _ : Fin m ↦ P) z).toReal else 0 := by
  rw [reconciliationErrorProb_def]; refine Finset.sum_congr rfl fun z _ ↦ ?_
  by_cases h : dec (enc (fun i ↦ (z i).1)) (fun i ↦ (z i).2) ≠ (fun i ↦ (z i).1) <;>
    simp [Set.indicator, h]

private lemma condTypicalHashDecoder_eq_of_unique [Fintype X] [Nonempty X] [Fintype Y]
    {β : Type*} (P : PMF (X × Y)) (δ : ℝ) {m : ℕ} (h : (Fin m → X) → β)
    (xVec : Fin m → X) (yVec : Fin m → Y) (htyp : IsCondTypical P δ xVec yVec)
    (hno_coll : ∀ xVec' : Fin m → X, xVec' ≠ xVec →
      IsCondTypical P δ xVec' yVec → h xVec' ≠ h xVec) :
    condTypicalHashDecoder P δ h (h xVec) yVec = xVec := by
  rw [condTypicalHashDecoder_def]
  split_ifs with hex
  · obtain ⟨htyp', hfn'⟩ := Classical.choose_spec hex
    by_contra hne; exact hno_coll _ hne htyp' hfn'
  · exact (hex ⟨xVec, htyp, rfl⟩).elim

private lemma card_condTypical_fiber_le [Fintype X] [Fintype Y] (P : PMF (X × Y)) (δ : ℝ)
    {m : ℕ} (yVec : Fin m → Y) :
    (by classical exact
      ((Finset.univ.filter fun xVec : Fin m → X ↦ IsCondTypical P δ xVec yVec).card : ℝ)) ≤
      (2 : ℝ) ^ ((m : ℝ) * (pmfCondEntropy2 P + δ)) := by
  classical
  set T := Finset.univ.filter fun xVec : Fin m → X ↦ IsCondTypical P δ xVec yVec
  rcases T.eq_empty_or_nonempty with hT | ⟨x₀, hx₀⟩
  · rw [hT]; simp only [Finset.card_empty, Nat.cast_zero]; positivity
  · have hx₀_typ : IsCondTypical P δ x₀ yVec := (Finset.mem_filter.mp hx₀).2
    have hy_pos : ∀ i : Fin m, 0 < (P.map Prod.snd (yVec i)).toReal := fun i ↦
      (ENNReal.toReal_pos (hx₀_typ.1 i) (P.apply_ne_top _)).trans_le (by
        rw [P.map_snd_apply_fintype, ENNReal.toReal_sum fun _ _ ↦ P.apply_ne_top _]
        exact Finset.single_le_sum (f := fun a : X ↦ (P (a, yVec i)).toReal)
          (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ (x₀ i)))
    have hlow : ∀ xVec ∈ T, (2 : ℝ) ^ (-((m : ℝ) * (pmfCondEntropy2 P + δ))) ≤
        ∏ i : Fin m, ((P (xVec i, yVec i)).toReal / (P.map Prod.snd (yVec i)).toReal) := by
      intro xVec hxVec; obtain ⟨hsupp, hsum⟩ := (Finset.mem_filter.mp hxVec).2
      have hstep : ∀ s : Finset (Fin m),
          (∏ i ∈ s, ((P (xVec i, yVec i)).toReal / (P.map Prod.snd (yVec i)).toReal)) =
            (2 : ℝ) ^ (∑ i ∈ s, -condSurprisal2 P (xVec i, yVec i)) := fun s ↦ by
        induction s using Finset.cons_induction with
        | empty => simp
        | cons i s _ ih =>
          rw [Finset.prod_cons, Finset.sum_cons, Real.rpow_add (by norm_num), ← ih]; congr 1
          have hp_pos : 0 < (P (xVec i, yVec i)).toReal :=
            ENNReal.toReal_pos (hsupp i) (P.apply_ne_top _)
          rw [condSurprisal2_apply, Real.rpow_neg (by norm_num),
            Real.rpow_logb (by norm_num) (by norm_num) (div_pos (hy_pos i) hp_pos), inv_div]
      rw [hstep Finset.univ, Finset.sum_neg_distrib]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg hsum)
    have hsum_le_one : (∑ xVec ∈ T,
        ∏ i : Fin m, ((P (xVec i, yVec i)).toReal / (P.map Prod.snd (yVec i)).toReal)) ≤ 1 := by
      refine (Finset.sum_le_univ_sum_of_nonneg fun xVec ↦ Finset.prod_nonneg fun i _ ↦
        div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg).trans_eq ?_
      rw [← Fintype.prod_sum (fun (i : Fin m) (x : X) ↦
        (P (x, yVec i)).toReal / (P.map Prod.snd (yVec i)).toReal)]
      refine Finset.prod_eq_one fun i _ ↦ ?_
      rw [← Finset.sum_div, ← ENNReal.toReal_sum fun _ _ ↦ P.apply_ne_top _,
        ← P.map_snd_apply_fintype, div_self (hy_pos i).ne']
    have hcard_mul : (T.card : ℝ) * (2 : ℝ) ^ (-((m : ℝ) * (pmfCondEntropy2 P + δ))) ≤ 1 :=
      (by rw [Finset.sum_const, nsmul_eq_mul] : _ ≤ ∑ _ ∈ T, _).trans
        ((Finset.sum_le_sum hlow).trans hsum_le_one)
    calc (T.card : ℝ) = ((T.card : ℝ) * (2 : ℝ) ^ (-((m : ℝ) * (pmfCondEntropy2 P + δ)))) *
            (2 : ℝ) ^ ((m : ℝ) * (pmfCondEntropy2 P + δ)) := by
          rw [mul_assoc, ← Real.rpow_add (by norm_num), neg_add_cancel, Real.rpow_zero, mul_one]
      _ ≤ (2 : ℝ) ^ ((m : ℝ) * (pmfCondEntropy2 P + δ)) := by
          simpa using mul_le_mul_of_nonneg_right hcard_mul (by positivity)

private lemma pi_toReal_split (P : PMF (X × Y)) {m : ℕ} (i : Fin m) (a : X × Y)
    (r : {k : Fin m // k ≠ i} → X × Y) :
    (PMF.pi (fun _ : Fin m ↦ P)
        ((Equiv.piSplitAt i (fun _ : Fin m ↦ X × Y)).symm (a, r))).toReal =
      (P a).toReal * (PMF.pi (fun _ : {k : Fin m // k ≠ i} ↦ P) r).toReal := by
  let eqv := (Equiv.piSplitAt i (fun _ : Fin m ↦ X × Y)).symm
  rw [PMF.pi_apply, PMF.pi_apply, ENNReal.toReal_prod, ENNReal.toReal_prod,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    show eqv (a, r) i = a by simp [eqv]]
  congr 1; rw [← Finset.prod_coe_sort (Finset.univ.erase i)]
  let esub : ↥(Finset.univ.erase i) ≃ {k : Fin m // k ≠ i} :=
    { toFun := fun k ↦ ⟨k.1, (Finset.mem_erase.mp k.2).1⟩
      invFun := fun k ↦ ⟨k.1, Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [← esub.symm.prod_comp]; exact Finset.prod_congr rfl fun k _ ↦ by simp [esub, k.2]

private lemma pi_sum_coord [Fintype X] [Fintype Y] (P : PMF (X × Y)) {m : ℕ} (i : Fin m)
    (g : X × Y → ℝ) :
    (∑ z : Fin m → X × Y, (PMF.pi (fun _ : Fin m ↦ P) z).toReal * g (z i)) =
      ∑ a : X × Y, (P a).toReal * g a := by
  let eqv := (Equiv.piSplitAt i (fun _ : Fin m ↦ X × Y)).symm
  rw [← eqv.sum_comp, Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hterm : ∀ r : {j : Fin m // j ≠ i} → X × Y,
      (PMF.pi (fun _ : Fin m ↦ P) (eqv (a, r))).toReal * g (eqv (a, r) i) =
        (PMF.pi (fun _ : {j : Fin m // j ≠ i} ↦ P) r).toReal * ((P a).toReal * g a) := fun r ↦ by
    rw [pi_toReal_split P i a r, show eqv (a, r) i = a by simp [eqv]]; ring
  simp_rw [hterm, ← Finset.sum_mul, (PMF.pi fun _ : {j : Fin m // j ≠ i} ↦ P).sum_toReal_eq_one,
    one_mul]

private lemma pi_sum_pair_of_ne [Fintype X] [Fintype Y] (P : PMF (X × Y)) {m : ℕ}
    {i j : Fin m} (hij : i ≠ j) (g₁ g₂ : X × Y → ℝ) (h₁ : ∑ a : X × Y, (P a).toReal * g₁ a = 0) :
    (∑ z : Fin m → X × Y, (PMF.pi (fun _ : Fin m ↦ P) z).toReal * (g₁ (z i) * g₂ (z j))) = 0 := by
  let eqv := (Equiv.piSplitAt i (fun _ : Fin m ↦ X × Y)).symm
  rw [← eqv.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  have hterm : ∀ a : X × Y,
      (PMF.pi (fun _ : Fin m ↦ P) (eqv (a, r))).toReal * (g₁ (eqv (a, r) i) * g₂ (eqv (a, r) j)) =
      ((PMF.pi (fun _ : {k : Fin m // k ≠ i} ↦ P) r).toReal * g₂ (r ⟨j, hij.symm⟩)) *
        ((P a).toReal * g₁ a) := fun a ↦ by
    rw [pi_toReal_split P i a r, show eqv (a, r) i = a by simp [eqv],
      show eqv (a, r) j = r ⟨j, hij.symm⟩ by simp [eqv, hij.symm]]; ring
  simp_rw [hterm, ← Finset.mul_sum, h₁, mul_zero]

/-- Two-sided Chebyshev concentration bound for cumulative conditional surprisal under `PMF.pi`:
the probability that a block `z : Fin m → X × Y` leaves the positive-support `δ`-typical
band around `(m : ℝ) * pmfCondEntropy2 P` is at most `V / (m * δ ^ 2)`. -/
theorem prob_pi_atyp_condSurprisal2_le [Fintype X] [Fintype Y] (P : PMF (X × Y))
    {δ : ℝ} (hδ : 0 < δ) {m : ℕ} (hm : 1 ≤ m) :
    (∑ z : Fin m → X × Y,
      ({w : Fin m → X × Y | ¬ ((∀ i : Fin m, P (w i) ≠ 0) ∧
        |(∑ i : Fin m, condSurprisal2 P (w i)) - (m : ℝ) * pmfCondEntropy2 P| ≤
          (m : ℝ) * δ)}).indicator (fun w ↦ (PMF.pi (fun _ : Fin m ↦ P) w).toReal) z) ≤
      (∑ a : X × Y, (P a).toReal * (condSurprisal2 P a - pmfCondEntropy2 P) ^ 2) /
        ((m : ℝ) * δ ^ 2) := by
  let g : X × Y → ℝ := fun a ↦ condSurprisal2 P a - pmfCondEntropy2 P
  let V : ℝ := ∑ a : X × Y, (P a).toReal * (g a) ^ 2
  have hg_zero : ∑ a : X × Y, (P a).toReal * g a = 0 := by
    simp only [g, mul_sub, Finset.sum_sub_distrib, sum_condSurprisal2_eq_pmfCondEntropy2,
      ← Finset.sum_mul, P.sum_toReal_eq_one, one_mul, sub_self]
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hdenom_pos : 0 < ((m : ℝ) * δ) ^ 2 := by positivity
  have hpoint : ∀ z : Fin m → X × Y,
      ({w : Fin m → X × Y | ¬ ((∀ i : Fin m, P (w i) ≠ 0) ∧
        |(∑ i : Fin m, condSurprisal2 P (w i)) - (m : ℝ) * pmfCondEntropy2 P| ≤
          (m : ℝ) * δ)}).indicator (fun w ↦ (PMF.pi (fun _ : Fin m ↦ P) w).toReal) z ≤
      (PMF.pi (fun _ : Fin m ↦ P) z).toReal *
        ((∑ i : Fin m, g (z i)) ^ 2 / ((m : ℝ) * δ) ^ 2) := by
    intro z; by_cases hpi : PMF.pi (fun _ : Fin m ↦ P) z = 0
    · simp [Set.indicator, hpi]
    · have hsupp : ∀ i : Fin m, P (z i) ≠ 0 := by
        rw [PMF.pi_apply] at hpi
        exact fun i ↦ (Finset.prod_ne_zero_iff.mp hpi) i (Finset.mem_univ i)
      by_cases htyp : (∀ i : Fin m, P (z i) ≠ 0) ∧
          |(∑ i : Fin m, condSurprisal2 P (z i)) - (m : ℝ) * pmfCondEntropy2 P| ≤ (m : ℝ) * δ
      · rw [Set.indicator_of_notMem (by simp [htyp])]
        exact mul_nonneg ENNReal.toReal_nonneg (div_nonneg (sq_nonneg _) hdenom_pos.le)
      · rw [Set.indicator_of_mem (show z ∈ {w : Fin m → X × Y | ¬ ((∀ i : Fin m, P (w i) ≠ 0) ∧
            |(∑ i : Fin m, condSurprisal2 P (w i)) - (m : ℝ) * pmfCondEntropy2 P| ≤
              (m : ℝ) * δ)} from htyp)]
        have hgt : (m : ℝ) * δ <
            |(∑ i : Fin m, condSurprisal2 P (z i)) - (m : ℝ) * pmfCondEntropy2 P| := by
          by_contra hle; exact htyp ⟨fun i ↦ hsupp i, not_lt.mp hle⟩
        have hsum_g : (∑ i : Fin m, g (z i)) =
            (∑ i : Fin m, condSurprisal2 P (z i)) - (m : ℝ) * pmfCondEntropy2 P := by
          simp [g, Finset.sum_sub_distrib]
        have hsq : ((m : ℝ) * δ) ^ 2 ≤ (∑ i : Fin m, g (z i)) ^ 2 := by
          rw [hsum_g, ← sq_abs ((∑ i : Fin m, condSurprisal2 P (z i)) -
            (m : ℝ) * pmfCondEntropy2 P)]
          exact pow_le_pow_left₀ (mul_pos hm_pos hδ).le hgt.le 2
        exact le_mul_of_one_le_right ENNReal.toReal_nonneg ((one_le_div hdenom_pos).mpr hsq)
  have hvar : (∑ z : Fin m → X × Y,
      (PMF.pi (fun _ : Fin m ↦ P) z).toReal * (∑ i : Fin m, g (z i)) ^ 2) = (m : ℝ) * V := by
    simp_rw [sq (∑ _ : Fin m, _), Finset.sum_mul_sum, Finset.mul_sum]; rw [Finset.sum_comm]
    have hdiag : ∀ i : Fin m, (∑ z : Fin m → X × Y, ∑ j : Fin m,
        (PMF.pi (fun _ : Fin m ↦ P) z).toReal * (g (z i) * g (z j))) = V := fun i ↦ by
      rw [Finset.sum_comm, Finset.sum_eq_single i]
      · simp_rw [← sq]; exact pi_sum_coord P i (fun a ↦ (g a) ^ 2)
      · intro j _ hij; exact pi_sum_pair_of_ne P hij.symm g g hg_zero
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    rw [Finset.sum_congr rfl fun i _ ↦ hdiag i, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  calc (∑ z : Fin m → X × Y,
          ({w : Fin m → X × Y | ¬ ((∀ i : Fin m, P (w i) ≠ 0) ∧
            |(∑ i : Fin m, condSurprisal2 P (w i)) - (m : ℝ) * pmfCondEntropy2 P| ≤
              (m : ℝ) * δ)}).indicator
            (fun w ↦ (PMF.pi (fun _ : Fin m ↦ P) w).toReal) z)
      ≤ ∑ z : Fin m → X × Y, (PMF.pi (fun _ : Fin m ↦ P) z).toReal *
          ((∑ i : Fin m, g (z i)) ^ 2 / ((m : ℝ) * δ) ^ 2) := Finset.sum_le_sum fun z _ ↦ hpoint z
    _ = V / ((m : ℝ) * δ ^ 2) := by
        simp_rw [← mul_div_assoc, ← Finset.sum_div, hvar]; have := hm_pos.ne'; field_simp

/-- Finite-blocklength expected reconciliation error bound for an arbitrary $2$-universal hash
family `H : Finset ((Fin m → X) → β)`. -/
theorem infoReconciliation_expected_error_bound {X Y β : Type*}
    [Fintype X] [Nonempty X] [Fintype Y] [Fintype β] [DecidableEq β]
    (P : PMF (X × Y)) {δ : ℝ} (hδ : 0 < δ) {m : ℕ} (hm : 1 ≤ m)
    (H : Finset ((Fin m → X) → β)) (hH : PaperLib.HashFamily.IsUniversalHashFamily H) :
    (∑ h ∈ H, reconciliationErrorProb P h (condTypicalHashDecoder P δ h)) / (H.card : ℝ) ≤
      (∑ a : X × Y, (P a).toReal * (condSurprisal2 P a - pmfCondEntropy2 P) ^ 2) /
        ((m : ℝ) * δ ^ 2) +
      (2 : ℝ) ^ ((m : ℝ) * (pmfCondEntropy2 P + δ)) / (Fintype.card β : ℝ) := by
  classical
  have hcard_pos : (0 : ℝ) < H.card := Nat.cast_pos.mpr hH.nonempty.card_pos
  have : Nonempty β := hH.nonempty_codomain
  have hβ_pos : (0 : ℝ) < Fintype.card β := Nat.cast_pos.mpr Fintype.card_pos
  simp_rw [reconciliationErrorProb_eq_sum]; rw [Finset.sum_comm, Finset.sum_div]
  let A : Set (Fin m → X × Y) := {w : Fin m → X × Y | ¬ ((∀ i : Fin m, P (w i) ≠ 0) ∧
    |(∑ i : Fin m, condSurprisal2 P (w i)) - (m : ℝ) * pmfCondEntropy2 P| ≤ (m : ℝ) * δ)}
  have hsplit : ∀ z : Fin m → X × Y,
      (∑ h ∈ H, if condTypicalHashDecoder P δ h (h (fun i ↦ (z i).1))
          (fun i ↦ (z i).2) ≠ (fun i ↦ (z i).1) then
            (PMF.pi (fun _ : Fin m ↦ P) z).toReal else 0) / (H.card : ℝ) ≤
      A.indicator (fun w ↦ (PMF.pi (fun _ : Fin m ↦ P) w).toReal) z +
        (PMF.pi (fun _ : Fin m ↦ P) z).toReal *
          ((2 : ℝ) ^ ((m : ℝ) * (pmfCondEntropy2 P + δ)) / (Fintype.card β : ℝ)) := by
    intro z; set xVec : Fin m → X := fun i ↦ (z i).1; set yVec : Fin m → Y := fun i ↦ (z i).2
    by_cases htyp : IsCondTypical P δ xVec yVec
    · have h1 : (∑ h ∈ H, if condTypicalHashDecoder P δ h (h xVec) yVec ≠ xVec then
            (PMF.pi (fun _ : Fin m ↦ P) z).toReal else 0) / (H.card : ℝ) ≤
          (PMF.pi (fun _ : Fin m ↦ P) z).toReal *
            ((2 : ℝ) ^ ((m : ℝ) * (pmfCondEntropy2 P + δ)) / (Fintype.card β : ℝ)) := by
        let T' := (Finset.univ.filter fun x' : Fin m → X ↦ IsCondTypical P δ x' yVec).erase xVec
        have herr_sub : (H.filter fun h ↦ condTypicalHashDecoder P δ h (h xVec) yVec ≠ xVec) ⊆
            T'.biUnion fun x' ↦ H.filter fun h ↦ h x' = h xVec := by
          intro h hh; rw [Finset.mem_filter] at hh; by_contra hno
          simp only [Finset.mem_biUnion, Finset.mem_filter, not_exists, not_and] at hno
          exact hh.2 (condTypicalHashDecoder_eq_of_unique P δ h xVec yVec htyp fun x' hx' htyp' ↦
            hno x' (Finset.mem_erase.mpr ⟨hx', Finset.mem_filter.mpr ⟨Finset.mem_univ _, htyp'⟩⟩)
              hh.1)
        have hcard_err : ((H.filter fun h ↦
              condTypicalHashDecoder P δ h (h xVec) yVec ≠ xVec).card : ℝ) ≤
            (T'.card : ℝ) * ((H.card : ℝ) / (Fintype.card β : ℝ)) := by
          have hbi : ((H.filter fun h ↦
                condTypicalHashDecoder P δ h (h xVec) yVec ≠ xVec).card : ℝ) ≤
              ∑ x' ∈ T', ((H.filter fun h ↦ h x' = h xVec).card : ℝ) := by
            exact_mod_cast (Finset.card_le_card herr_sub).trans Finset.card_biUnion_le
          refine hbi.trans ((Finset.sum_le_sum fun x' hx' ↦ ?_).trans_eq (by
            rw [Finset.sum_const, nsmul_eq_mul]))
          have hcoll := hH.collision_prob_le (Finset.mem_erase.mp hx').1
          rw [div_le_div_iff₀ hcard_pos hβ_pos, one_mul] at hcoll
          exact (le_div_iff₀ hβ_pos).mpr hcoll
        have hT'_le : (T'.card : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) * (pmfCondEntropy2 P + δ)) :=
          (by exact_mod_cast Finset.card_erase_le :
            (T'.card : ℝ) ≤ _).trans (card_condTypical_fiber_le P δ yVec)
        have hdiv : ((H.filter fun h ↦
              condTypicalHashDecoder P δ h (h xVec) yVec ≠ xVec).card : ℝ) / (H.card : ℝ) ≤
            (2 : ℝ) ^ ((m : ℝ) * (pmfCondEntropy2 P + δ)) / (Fintype.card β : ℝ) :=
          ((div_le_div_of_nonneg_right hcard_err hcard_pos.le).trans_eq (by
            have := hcard_pos.ne'; field_simp)).trans
            (div_le_div_of_nonneg_right hT'_le hβ_pos.le)
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left hdiv ENNReal.toReal_nonneg
      refine h1.trans (le_add_of_nonneg_left ?_)
      exact Set.indicator_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg) z
    · have hzA : z ∈ A := by
        intro ⟨hsupp, habs⟩
        exact htyp ⟨hsupp, by linarith [(abs_le.mp habs).2]⟩
      rw [Set.indicator_of_mem hzA]
      have h1 : (∑ h ∈ H, if condTypicalHashDecoder P δ h (h xVec) yVec ≠ xVec then
            (PMF.pi (fun _ : Fin m ↦ P) z).toReal else 0) ≤
          (PMF.pi (fun _ : Fin m ↦ P) z).toReal * (H.card : ℝ) := by
        refine (Finset.sum_le_sum (g := fun _ ↦ (PMF.pi (fun _ : Fin m ↦ P) z).toReal)
          fun _ _ ↦ ?_).trans_eq ?_
        · split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
        · rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      exact ((div_le_iff₀ hcard_pos).mpr h1).trans
        (le_add_of_nonneg_right (mul_nonneg ENNReal.toReal_nonneg (by positivity)))
  refine (Finset.sum_le_sum fun z _ ↦ hsplit z).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, (PMF.pi fun _ : Fin m ↦ P).sum_toReal_eq_one,
    one_mul]
  exact add_le_add (prob_pi_atyp_condSurprisal2_le P hδ hm) le_rfl

universe v in
/-- **Slepian–Wolf Information Reconciliation (Universal Hash Ensemble Bound)**: for any joint
distribution `P : PMF (X × Y)` on finite alphabets (with `X` nonempty), `Δ > 0`, and `ε > 0`, for
sufficiently large `m : ℕ` and any $2$-universal hash family `H : Finset ((Fin m → X) → β)` whose
codomain satisfies $2^{m (H_2(X \mid Y) + \Delta)} \le |\beta|$, the average decoding error
probability over `h ∈ H` is at most `ε`. -/
theorem infoReconciliation_expected_error_le {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (P : PMF (X × Y)) {Δ ε : ℝ} (hΔ : 0 < Δ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in Filter.atTop,
      ∀ {β : Type v} [Fintype β] [DecidableEq β] (H : Finset ((Fin m → X) → β)),
        PaperLib.HashFamily.IsUniversalHashFamily H →
        (2 : ℝ) ^ ((m : ℝ) * (pmfCondEntropy2 P + Δ)) ≤ (Fintype.card β : ℝ) →
        ((∑ h ∈ H, reconciliationErrorProb P h (condTypicalHashDecoder P (Δ / 2) h)) /
          (H.card : ℝ)) ≤ ε := by
  let δ := Δ / 2; have hδ : 0 < δ := half_pos hΔ
  let V := ∑ a : X × Y, (P a).toReal * (condSurprisal2 P a - pmfCondEntropy2 P) ^ 2
  have hcheb_lim : Filter.Tendsto (fun m : ℕ ↦ V / ((m : ℝ) * δ ^ 2)) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun m : ℕ ↦ (V / δ ^ 2) * (1 / (m : ℝ))) Filter.atTop
        (nhds ((V / δ ^ 2) * 0)) := tendsto_const_nhds.mul tendsto_one_div_atTop_nhds_zero_nat
    rw [mul_zero] at h1; exact h1.congr fun m ↦ by ring
  have hexp_lim : Filter.Tendsto (fun m : ℕ ↦ ((1 / 2 : ℝ) ^ δ) ^ m) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (Real.rpow_lt_one (by norm_num) (by norm_num) hδ)
  filter_upwards [Filter.eventually_ge_atTop 1, hcheb_lim.eventually (ge_mem_nhds (half_pos hε)),
    hexp_lim.eventually (ge_mem_nhds (half_pos hε))] with m hm hV_le hexp_le
  intro β _ _ H hH hcard
  have : Nonempty β := hH.nonempty_codomain
  have hβ_pos : (0 : ℝ) < Fintype.card β := Nat.cast_pos.mpr Fintype.card_pos
  have hratio : (2 : ℝ) ^ ((m : ℝ) * (pmfCondEntropy2 P + δ)) / (Fintype.card β : ℝ) ≤
      ((1 / 2 : ℝ) ^ δ) ^ m := by
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hcard).trans ?_
    rw [← Real.rpow_sub (by norm_num), ← Real.rpow_natCast ((1 / 2 : ℝ) ^ δ) m,
      ← Real.rpow_mul (by norm_num), one_div, Real.inv_rpow (by norm_num),
      ← Real.rpow_neg (by norm_num)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by dsimp [δ]; linarith)
  exact ((infoReconciliation_expected_error_bound P hδ hm H hH).trans
    (add_le_add hV_le (hratio.trans hexp_le))).trans_eq (add_halves ε)

/-- **Deterministic Slepian–Wolf Information Reconciliation Code Existence**: for any
`P : PMF (X × Y)` on finite alphabets (with `X` nonempty), `Δ > 0`, and `ε > 0`, for sufficiently
large `m : ℕ`, there exist deterministic `(enc, dec)` of digest length
`κ = ⌈(m : ℝ) * (pmfCondEntropy2 P + Δ)⌉₊` achieving `reconciliationErrorProb P enc dec ≤ ε`. -/
theorem exists_infoReconciliation_code {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (P : PMF (X × Y)) {Δ ε : ℝ} (hΔ : 0 < Δ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in Filter.atTop,
      let κ := ⌈(m : ℝ) * (pmfCondEntropy2 P + Δ)⌉₊
      ∃ (enc : (Fin m → X) → (Fin κ → Bool))
        (dec : (Fin κ → Bool) → (Fin m → Y) → (Fin m → X)),
        reconciliationErrorProb P enc dec ≤ ε := by
  filter_upwards [infoReconciliation_expected_error_le P hΔ hε] with m hm
  intro κ
  let H := finiteBitUniversalHashFamily (Fin m → X) κ
  have hH : PaperLib.HashFamily.IsUniversalHashFamily H :=
    isUniversalHashFamily_finiteBitUniversalHashFamily (Fin m → X) κ
  have hcard : (2 : ℝ) ^ ((m : ℝ) * (pmfCondEntropy2 P + Δ)) ≤
      (Fintype.card (Fin κ → Bool) : ℝ) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
      ← Real.rpow_natCast 2 κ]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (Nat.le_ceil ((m : ℝ) * (pmfCondEntropy2 P + Δ)))
  have havg := (div_le_iff₀ (Nat.cast_pos.mpr hH.nonempty.card_pos)).mp (hm H hH hcard)
  by_contra! hgt
  have hsum_gt : ε * (H.card : ℝ) < ∑ h ∈ H,
      reconciliationErrorProb P h (condTypicalHashDecoder P (Δ / 2) h) := by
    refine (le_of_eq ?_).trans_lt (Finset.sum_lt_sum_of_nonempty hH.nonempty fun h _ ↦
      hgt h (condTypicalHashDecoder P (Δ / 2) h))
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  linarith

/-- Non-vacuity witness on `Bool × Bool`: for uniform input across $\mathrm{BSC}(1 / 4)$, the
conditional entropy satisfies $0 < H_2(X \mid Y) < 1$, and there exists a concrete finite
blocklength $m \ge 1$ admitting a deterministic reconciliation code of strictly sub-trivial length
$\kappa < m$ with decoding error probability at most $1 / 8$. -/
theorem exists_bool_infoReconciliation_witness :
    ∃ (P : PMF (Bool × Bool)) (m κ : ℕ) (enc : (Fin m → Bool) → (Fin κ → Bool))
      (dec : (Fin κ → Bool) → (Fin m → Bool) → (Fin m → Bool)),
      0 < pmfCondEntropy2 P ∧ pmfCondEntropy2 P < 1 ∧ 1 ≤ m ∧ κ < m ∧
        reconciliationErrorProb P enc dec ≤ 1 / 8 := by
  let P : PMF (Bool × Bool) := channelJointPMF (PMF.uniformFintype Bool)
    (binarySymmetricChannel (1 / 4) (by norm_num) (by norm_num))
  have hH_eq : pmfCondEntropy2 P = Real.qaryEntropyBase 2 (1 / 4) :=
    channelCondEntropy2_uniform_binarySymmetricChannel (q := 1 / 4) (by norm_num) (by norm_num)
  have hH_lt : pmfCondEntropy2 P < 1 := hH_eq ▸
    Real.qaryEntropyBase_lt_one (by decide) (by norm_num) (by norm_num) (by norm_num)
  have hH_pos : 0 < pmfCondEntropy2 P := by
    rw [hH_eq, Real.qaryEntropyBase_def, Nat.cast_ofNat, Real.qaryEntropy_two]
    exact div_pos (Real.binEntropy_pos (by norm_num) (by norm_num)) log_two_pos
  let Δ := (1 - pmfCondEntropy2 P) / 2
  have hΔ : 0 < Δ := half_pos (sub_pos.mpr hH_lt)
  have hlarge : ∀ᶠ m : ℕ in Filter.atTop, 1 ≤ m ∧ ⌈(m : ℝ) * (pmfCondEntropy2 P + Δ)⌉₊ < m := by
    have hgap : 0 < 1 - (pmfCondEntropy2 P + Δ) := by dsimp [Δ]; linarith
    obtain ⟨m₀, hm₀⟩ := exists_nat_gt (1 / (1 - (pmfCondEntropy2 P + Δ)))
    filter_upwards [Filter.eventually_ge_atTop (max 1 m₀)] with m hm
    refine ⟨le_trans (le_max_left _ _) hm, ?_⟩
    have hm_gt : 1 / (1 - (pmfCondEntropy2 P + Δ)) < (m : ℝ) :=
      hm₀.trans_le (by exact_mod_cast le_trans (le_max_right 1 m₀) hm)
    have hmul : 1 < (m : ℝ) * (1 - (pmfCondEntropy2 P + Δ)) := (div_lt_iff₀ hgap).mp hm_gt
    have hceil_lt : (⌈(m : ℝ) * (pmfCondEntropy2 P + Δ)⌉₊ : ℝ) < (m : ℝ) := by
      have := Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg m)
        (add_nonneg (pmfCondEntropy2_nonneg P) hΔ.le))
      linarith
    exact_mod_cast hceil_lt
  obtain ⟨m, ⟨enc, dec, herr⟩, hm1, hκ⟩ :=
    ((exists_infoReconciliation_code P hΔ (ε := 1 / 8) (by norm_num)).and hlarge).exists
  exact ⟨P, m, ⌈(m : ℝ) * (pmfCondEntropy2 P + Δ)⌉₊, enc, dec, hH_pos, hH_lt, hm1, hκ, herr⟩

end InformationReconciliation

end InformationTheory

end
