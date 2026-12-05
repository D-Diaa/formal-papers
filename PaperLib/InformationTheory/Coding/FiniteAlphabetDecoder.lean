module

public import PaperLib.InformationTheory.Coding.TannerGraph.BeliefPropagation
public import PaperLib.InformationTheory.Coding.TannerGraph.Regular
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.Data.ZMod.Basic
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Order.WithBot
public import TauCeti.Data.Sym.Basic
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.Matrix

import Mathlib.Tactic.FinCases

/-!
# Symmetric Finite Alphabet Iterative Decoders over the Binary Symmetric Channel

Formalizes symmetric finite alphabet iterative decoders (FAIDs) over the BSC under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`): `FAIDAlphabet`, threshold quantizer
`FAIDAlphabet.quantize`, min-sum check update `cnUpdate`, `bitLikelihood`, `faidHardDecision`,
Tanner-graph belief-propagation bridges (`bpMinSumCheckToVar_eq_cnUpdate`,
`bpOutput_eq_bitLikelihood`), `FAID` (symmetry and linearity), `FAIDDiversity`, `errorBall`, and
3-bit non-vacuity witnesses.

## Main declarations

* `InformationTheory.FAIDAlphabet`, `FAIDAlphabet.bBitBound`, `FAIDAlphabet.upperThreshold`,
  `FAIDAlphabet.messageSet`, `FAIDAlphabet.Message`, `FAIDAlphabet.sortedLevel`,
  `FAIDAlphabet.sortedMessage`, `FAIDAlphabet.ChannelVal`, `FAIDAlphabet.bipolarMap`,
  `FAIDAlphabet.quantize`.
* `InformationTheory.cnUpdate`, `InformationTheory.bpMinSumCheckToVar_eq_cnUpdate`,
  `InformationTheory.bitLikelihood`, `InformationTheory.bpOutput_eq_bitLikelihood`,
  `InformationTheory.faidHardDecision`.
* `InformationTheory.FAID`, `FAID.IsPermutationSymmetric`, `FAID.IsChannelSymmetric`,
  `FAID.IsSymmetric`, `FAID.ofWeights`, `FAID.IsLinear`, `FAID.isLinear_iff_of_isChannelSymmetric`.
* `InformationTheory.FAIDDiversity`, `FAIDDiversity.tail`, `FAIDDiversity.cons`,
  `InformationTheory.errorBall`, `InformationTheory.exists_bBitBound_messageSet_card_witness`,
  `InformationTheory.exists_nonlinear_symmetric_faid_witness`.
-/

public section

namespace InformationTheory

section Alphabet

/-- Alphabet and quantizer specification for a symmetric FAID over the BSC:
`ℳ = {0, ±L_1, ..., ±L_s}`, `𝒯 = {T_1, ..., T_s, ∞}`, and channel magnitude `C > 0`. -/
@[ext]
structure FAIDAlphabet where
  /-- Number `s ≥ 1` of positive magnitude levels. -/
  s : ℕ
  /-- Positivity `s > 0` ensuring at least one nonzero level and threshold `T_1`. -/
  s_pos : 0 < s
  /-- Strictly increasing positive message magnitudes `0 < L_1 < ... < L_s`. -/
  levels : Fin s → ℝ
  /-- Strictly increasing positive quantizer thresholds `0 < T_1 < ... < T_s`. -/
  thresholds : Fin s → ℝ
  /-- Positive bipolar channel magnitude `C > 0`. -/
  channelVal : ℝ
  /-- Positivity of every message magnitude level. -/
  levels_pos : ∀ i, 0 < levels i
  /-- Strict monotonicity of message magnitude levels. -/
  levels_strictMono : StrictMono levels
  /-- Positivity of every quantizer threshold. -/
  thresholds_pos : ∀ i, 0 < thresholds i
  /-- Strict monotonicity of quantizer thresholds. -/
  thresholds_strictMono : StrictMono thresholds
  /-- Positivity of the bipolar channel magnitude. -/
  channelVal_pos : 0 < channelVal

namespace FAIDAlphabet

variable (A : FAIDAlphabet)

/-- Bit-width constraint `s ≤ 2^(b - 1) - 1` for a `b`-bit FAID alphabet. -/
def bBitBound (b : ℕ) : Prop := A.s ≤ 2 ^ (b - 1) - 1

@[simp] theorem bBitBound_iff (b : ℕ) : A.bBitBound b ↔ A.s ≤ 2 ^ (b - 1) - 1 := Iff.rfl

/-- Upper threshold `T_{j+1}` in `WithTop ℝ`, taking value `⊤` when `j = s - 1`. -/
def upperThreshold (j : Fin A.s) : WithTop ℝ :=
  if h : j.1 + 1 < A.s then ↑(A.thresholds ⟨j.1 + 1, h⟩) else ⊤

/-- Definitional unfolding of `FAIDAlphabet.upperThreshold`. -/
theorem upperThreshold_def (j : Fin A.s) :
    A.upperThreshold j = if h : j.1 + 1 < A.s then ↑(A.thresholds ⟨j.1 + 1, h⟩) else ⊤ := by rfl

/-- Finite message alphabet `ℳ = {0, ±L_1, ..., ±L_s}`. -/
noncomputable def messageSet : Finset ℝ := by classical
  exact insert 0 (Finset.univ.image A.levels ∪ Finset.univ.image (fun i ↦ -A.levels i))

/-- Membership characterization for `FAIDAlphabet.messageSet`. -/
theorem mem_messageSet_iff (m : ℝ) :
    m ∈ A.messageSet ↔ m = 0 ∨ ∃ j : Fin A.s, m = A.levels j ∨ m = -A.levels j := by
  classical simp only [messageSet, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
    Finset.mem_univ, true_and]
  constructor
  · rintro (rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩)
    exacts [Or.inl rfl, Or.inr ⟨j, Or.inl rfl⟩, Or.inr ⟨j, Or.inr rfl⟩]
  · rintro (rfl | ⟨j, rfl | rfl⟩)
    exacts [Or.inl rfl, Or.inr (Or.inl ⟨j, rfl⟩), Or.inr (Or.inr ⟨j, rfl⟩)]

@[simp] theorem zero_mem_messageSet : (0 : ℝ) ∈ A.messageSet :=
  (A.mem_messageSet_iff 0).mpr (Or.inl rfl)

@[simp] theorem level_mem_messageSet (j : Fin A.s) : A.levels j ∈ A.messageSet :=
  (A.mem_messageSet_iff _).mpr (Or.inr ⟨j, Or.inl rfl⟩)

@[simp] theorem neg_level_mem_messageSet (j : Fin A.s) : -A.levels j ∈ A.messageSet :=
  (A.mem_messageSet_iff _).mpr (Or.inr ⟨j, Or.inr rfl⟩)

/-- Closure of `FAIDAlphabet.messageSet` under negation. -/
theorem neg_mem_messageSet {m : ℝ} (hm : m ∈ A.messageSet) : -m ∈ A.messageSet := by
  rcases (A.mem_messageSet_iff m).mp hm with rfl | ⟨j, rfl | rfl⟩ <;> simp

/-- Cardinality `|ℳ| = 2 * s + 1`. -/
@[simp] theorem messageSet_card : A.messageSet.card = 2 * A.s + 1 := by
  classical
  have hdisj : Disjoint (Finset.univ.image A.levels)
      (Finset.univ.image (fun i : Fin A.s ↦ -A.levels i)) := Finset.disjoint_left.mpr fun _ hx hy ↦
    by rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; rcases Finset.mem_image.mp hy with ⟨j, _, h⟩
       linarith [A.levels_pos i, A.levels_pos j]
  have hzero : (0 : ℝ) ∉ Finset.univ.image A.levels ∪
      Finset.univ.image (fun i : Fin A.s ↦ -A.levels i) := by
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, not_or, not_exists]
    exact ⟨fun i h ↦ (A.levels_pos i).ne' h, fun i h ↦ by linarith [A.levels_pos i]⟩
  unfold messageSet; rw [Finset.card_insert_of_notMem hzero, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ A.levels_strictMono.injective, Finset.card_image_of_injective
      _ (fun _ _ h ↦ A.levels_strictMono.injective (neg_inj.mp h)), Finset.card_fin]; omega

/-- A `b`-bit FAID alphabet with `1 ≤ b` has fewer than `2 ^ b` messages. -/
theorem messageSet_card_lt_two_pow {b : ℕ} (hb : 1 ≤ b) (hbound : A.bBitBound b) :
    A.messageSet.card < 2 ^ b := by
  rw [A.messageSet_card, A.bBitBound_iff] at *; have : 1 ≤ 2 ^ (b - 1) := Nat.one_le_two_pow
  have : 2 ^ b = 2 * 2 ^ (b - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hb, pow_succ']
  omega

/-- Subtype `{m : ℝ // m ∈ A.messageSet}` representing the finite message alphabet `ℳ`. -/
abbrev Message : Type := {m : ℝ // m ∈ A.messageSet}

/-- Sign inversion on `A.Message`. -/
instance instNegMessage : Neg A.Message where neg m := ⟨-m.1, A.neg_mem_messageSet m.2⟩

/-- Zero message in `A.Message`. -/
instance instZeroMessage : Zero A.Message where zero := ⟨0, A.zero_mem_messageSet⟩

@[simp] theorem coe_neg_message (m : A.Message) : ((-m : A.Message) : ℝ) = -m.1 := by rfl

@[simp] theorem coe_zero_message : ((0 : A.Message) : ℝ) = 0 := by rfl

/-- Cardinality of `A.Message` equals `2 * A.s + 1`. -/
theorem card_message : Fintype.card A.Message = 2 * A.s + 1 := by
  rw [Fintype.card_coe, A.messageSet_card]

/-- Ordered enumeration `-L_s < ... < -L_1 < 0 < L_1 < ... < L_s` of `ℳ`. -/
def sortedLevel (k : Fin (2 * A.s + 1)) : ℝ :=
  if hk : k.1 < A.s then -A.levels ⟨A.s - 1 - k.1, by omega⟩
  else if hk' : k.1 = A.s then 0 else A.levels ⟨k.1 - A.s - 1, by omega⟩

/-- Definitional unfolding of `FAIDAlphabet.sortedLevel`. -/
theorem sortedLevel_def (k : Fin (2 * A.s + 1)) :
    A.sortedLevel k = if hk : k.1 < A.s then -A.levels ⟨A.s - 1 - k.1, by omega⟩
      else if hk' : k.1 = A.s then 0 else A.levels ⟨k.1 - A.s - 1, by omega⟩ := by rfl

/-- Every value of `FAIDAlphabet.sortedLevel` belongs to `A.messageSet`. -/
theorem sortedLevel_mem_messageSet (k : Fin (2 * A.s + 1)) :
    A.sortedLevel k ∈ A.messageSet := by rw [sortedLevel_def]; split_ifs <;> simp

/-- Strict monotonicity of `FAIDAlphabet.sortedLevel`. -/
theorem sortedLevel_strictMono : StrictMono A.sortedLevel := by
  intro i j hij; rw [sortedLevel_def, sortedLevel_def]; split_ifs with hi hj hj' hi' hj'' <;>
    first
    | exact neg_lt_neg (A.levels_strictMono (Fin.lt_def.mpr (by dsimp; omega)))
    | exact neg_lt_zero.mpr (A.levels_pos _)
    | exact (neg_lt_zero.mpr (A.levels_pos _)).trans (A.levels_pos _)
    | exact A.levels_pos _ | exact A.levels_strictMono (Fin.lt_def.mpr (by dsimp; omega))
    | (exfalso; omega)

/-- Reversing the index negates `FAIDAlphabet.sortedLevel`. -/
theorem sortedLevel_rev (k : Fin (2 * A.s + 1)) : A.sortedLevel k.rev = -A.sortedLevel k := by
  have hrev : k.rev.1 = 2 * A.s - k.1 := by rw [Fin.val_rev]; omega
  rw [sortedLevel_def, sortedLevel_def]; split_ifs with hr hk hk' hr' hk'' <;> try (exfalso; omega)
  · congr 2; exact Fin.ext (by dsimp; omega)
  · simp
  · simp only [neg_neg]; congr 1; exact Fin.ext (by dsimp; omega)

/-- Order isomorphism between `Fin (2 * A.s + 1)` and `A.Message`. -/
noncomputable def sortedMessage : Fin (2 * A.s + 1) ≃o A.Message := by
  refine RelIso.ofSurjective (OrderEmbedding.ofStrictMono
    (fun k ↦ (⟨A.sortedLevel k, A.sortedLevel_mem_messageSet k⟩ : A.Message))
    fun _ _ h ↦ A.sortedLevel_strictMono h) fun ⟨m, hm⟩ ↦ ?_
  rcases (A.mem_messageSet_iff m).mp hm with rfl | ⟨j, rfl | rfl⟩
  · exact ⟨⟨A.s, by omega⟩, Subtype.ext (by simp [sortedLevel_def])⟩
  · exact ⟨⟨A.s + 1 + j.1, by omega⟩, Subtype.ext <| by
      simp [sortedLevel_def, show ¬ (A.s + 1 + j.1 < A.s) by omega, show A.s + 1 + j.1 ≠ A.s
        by omega, show (⟨A.s + 1 + j.1 - A.s - 1, by omega⟩ : Fin A.s) = j from
        Fin.ext (by dsimp; omega)]⟩
  · exact ⟨⟨A.s - 1 - j.1, by omega⟩, Subtype.ext <| by
      simp [sortedLevel_def, show A.s - 1 - j.1 < A.s by omega, show
        (⟨A.s - 1 - (A.s - 1 - j.1), by omega⟩ : Fin A.s) = j from Fin.ext (by dsimp; omega)]⟩

@[simp] theorem sortedMessage_apply_coe (k : Fin (2 * A.s + 1)) :
    (A.sortedMessage k : ℝ) = A.sortedLevel k := by unfold sortedMessage; rfl

/-- Reversing the index negates `FAIDAlphabet.sortedMessage`. -/
theorem sortedMessage_rev (k : Fin (2 * A.s + 1)) :
    A.sortedMessage k.rev = -A.sortedMessage k := by
  apply Subtype.ext; rw [A.sortedMessage_apply_coe, coe_neg_message, A.sortedMessage_apply_coe]
  exact A.sortedLevel_rev k

/-- Subtype `{z : ℝ // z = A.channelVal ∨ z = -A.channelVal}` representing `{±C}`. -/
abbrev ChannelVal : Type := {z : ℝ // z = A.channelVal ∨ z = -A.channelVal}

/-- Positive channel value `+C` corresponding to received bit `0`. -/
def posChannel : A.ChannelVal := ⟨A.channelVal, Or.inl rfl⟩

/-- Negative channel value `-C` corresponding to received bit `1`. -/
def negChannel : A.ChannelVal := ⟨-A.channelVal, Or.inr rfl⟩

@[simp] theorem coe_posChannel : (A.posChannel : ℝ) = A.channelVal := by rfl

@[simp] theorem coe_negChannel : (A.negChannel : ℝ) = -A.channelVal := by rfl

/-- Distinctness of `-C` and `+C`. -/
theorem negChannel_ne_posChannel : A.negChannel ≠ A.posChannel := fun h ↦ by
  have hv := congrArg Subtype.val h; rw [coe_negChannel, coe_posChannel] at hv
  linarith [A.channelVal_pos]

/-- Bipolar BSC mapping `y ↦ (-1)^y * C`: `0 ↦ +C`, `1 ↦ -C`. -/
def bipolarMap (y : ZMod 2) : A.ChannelVal := if y = 0 then A.posChannel else A.negChannel

@[simp] theorem bipolarMap_zero : A.bipolarMap 0 = A.posChannel := by simp [bipolarMap]

@[simp] theorem bipolarMap_one : A.bipolarMap 1 = A.negChannel := by simp [bipolarMap]

@[simp] theorem bipolarMap_add_one (y : ZMod 2) :
    (A.bipolarMap (y + 1) : ℝ) = -(A.bipolarMap y : ℝ) := by
  rcases (by fin_cases y <;> [exact Or.inl rfl; exact Or.inr rfl] : y = 0 ∨ y = 1) with rfl | rfl
  · rw [zero_add, bipolarMap_one, bipolarMap_zero, coe_negChannel, coe_posChannel]
  · rw [show (1 + 1 : ZMod 2) = 0 by decide, bipolarMap_zero, bipolarMap_one,
      coe_posChannel, coe_negChannel, neg_neg]

/-- Threshold quantizer `Q(x)` returning `sgn(x) L_i` when `T_i ≤ |x| < T_{i+1}`, and `0` when
`|x| < T_1`. -/
noncomputable def quantize (x : ℝ) : ℝ := by
  classical
  exact if hS : (Finset.univ.filter (fun j : Fin A.s ↦ A.thresholds j ≤ |x|)).Nonempty then
    Real.sign x * A.levels
      ((Finset.univ.filter (fun j : Fin A.s ↦ A.thresholds j ≤ |x|)).max' hS)
  else 0

private theorem quantize_active_iff (x : ℝ) :
    (Finset.univ.filter (fun j : Fin A.s ↦ A.thresholds j ≤ |x|)).Nonempty ↔
      A.thresholds ⟨0, A.s_pos⟩ ≤ |x| :=
  ⟨fun ⟨j, hj⟩ ↦ (A.thresholds_strictMono.monotone (Fin.le_def.mpr (Nat.zero_le j.1))).trans
      (Finset.mem_filter.mp hj).2,
   fun h0 ↦ ⟨⟨0, A.s_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩⟩

private theorem max'_mem_interval (x : ℝ)
    (hS : (Finset.univ.filter (fun j : Fin A.s ↦ A.thresholds j ≤ |x|)).Nonempty) :
    let j := (Finset.univ.filter (fun j : Fin A.s ↦ A.thresholds j ≤ |x|)).max' hS
    A.thresholds j ≤ |x| ∧ ∀ h : j.1 + 1 < A.s, |x| < A.thresholds ⟨j.1 + 1, h⟩ := by
  classical let S := Finset.univ.filter (fun j : Fin A.s ↦ A.thresholds j ≤ |x|)
  refine ⟨(Finset.mem_filter.mp (Finset.max'_mem S hS)).2, fun h ↦ not_le.mp fun hle ↦
    Nat.not_succ_le_self _ (Fin.le_def.mp <| Finset.le_max' S
      (⟨(S.max' hS).1 + 1, h⟩ : Fin A.s) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩))⟩

private theorem eq_max'_of_interval (x : ℝ)
    (hS : (Finset.univ.filter (fun j : Fin A.s ↦ A.thresholds j ≤ |x|)).Nonempty)
    {j : Fin A.s} (hj₁ : A.thresholds j ≤ |x|)
    (hj₂ : ∀ h : j.1 + 1 < A.s, |x| < A.thresholds ⟨j.1 + 1, h⟩) :
    (Finset.univ.filter (fun k : Fin A.s ↦ A.thresholds k ≤ |x|)).max' hS = j := by
  classical let S := Finset.univ.filter (fun k : Fin A.s ↦ A.thresholds k ≤ |x|)
  refine le_antisymm (Finset.max'_le S hS j fun k hk ↦ not_lt.mp fun hjk ↦ ?_)
    (Finset.le_max' S j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₁⟩))
  have hsucc : j.1 + 1 < A.s := Nat.lt_of_le_of_lt (Fin.lt_def.mp hjk) k.2
  linarith [(Finset.mem_filter.mp hk).2, hj₂ hsucc, A.thresholds_strictMono.monotone
    (Fin.le_def.mpr (Fin.lt_def.mp hjk) : (⟨j.1 + 1, hsucc⟩ : Fin A.s) ≤ k)]

/-- Every quantized output lies in `A.messageSet`. -/
theorem quantize_mem_messageSet (x : ℝ) : A.quantize x ∈ A.messageSet := by
  classical unfold quantize; split_ifs with hS
  · have hx_ne : x ≠ 0 := fun h ↦ by
      have h0 := (A.quantize_active_iff x).mp hS; rw [h, abs_zero] at h0
      linarith [A.thresholds_pos ⟨0, A.s_pos⟩]
    rcases Real.sign_apply_eq_of_ne_zero x hx_ne with hs | hs <;> simp [hs]
  · exact A.zero_mem_messageSet

/-- `Q(x) = 0` if and only if `|x| < T_1`. -/
theorem quantize_zero_iff (x : ℝ) : A.quantize x = 0 ↔ |x| < A.thresholds ⟨0, A.s_pos⟩ := by
  classical unfold quantize; split_ifs with hS
  · refine ⟨fun h0 ↦ ?_, fun hlt ↦ absurd ((A.quantize_active_iff x).mp hS) (not_le_of_gt hlt)⟩
    have hne : Real.sign x ≠ 0 := fun hs ↦ by
      have hle := (A.quantize_active_iff x).mp hS
      rw [Real.sign_eq_zero_iff.mp hs, abs_zero] at hle; linarith [A.thresholds_pos ⟨0, A.s_pos⟩]
    exact absurd h0 (mul_ne_zero hne (A.levels_pos _).ne')
  · exact ⟨fun _ ↦ not_le.mp fun hle ↦ hS ((A.quantize_active_iff x).mpr hle), fun _ ↦ rfl⟩

/-- `Q(x) = L_j` if and only if `0 < x` and `T_j ≤ x < T_{j+1}` (with `T_{s+1} = ∞`). -/
theorem quantize_eq_pos_level_iff (x : ℝ) (j : Fin A.s) :
    A.quantize x = A.levels j ↔
      0 < x ∧ A.thresholds j ≤ x ∧ (x : WithTop ℝ) < A.upperThreshold j := by
  classical constructor
  · intro hq; unfold quantize at hq; split_ifs at hq with hS
    · set k := (Finset.univ.filter (fun k : Fin A.s ↦ A.thresholds k ≤ |x|)).max' hS
      have hlt0 := (A.quantize_active_iff x).mp hS
      have hx_pos : 0 < x := by
        rcases lt_trichotomy x 0 with hneg | rfl | hpos
        · rw [Real.sign_of_neg hneg, neg_one_mul] at hq; linarith [A.levels_pos k, A.levels_pos j]
        · rw [abs_zero] at hlt0; linarith [A.thresholds_pos ⟨0, A.s_pos⟩]
        · exact hpos
      rw [Real.sign_of_pos hx_pos, one_mul] at hq
      have hint := A.max'_mem_interval x hS
      change A.thresholds k ≤ |x| ∧ ∀ h : k.1 + 1 < A.s, |x| < A.thresholds ⟨k.1 + 1, h⟩ at hint
      rw [A.levels_strictMono.injective hq, abs_of_pos hx_pos] at hint
      refine ⟨hx_pos, hint.1, ?_⟩; rw [upperThreshold_def]
      split_ifs with hs <;> [exact WithTop.coe_lt_coe.mpr (hint.2 hs); exact WithTop.coe_lt_top x]
    · exact absurd hq.symm (A.levels_pos j).ne'
  · rintro ⟨hx_pos, hlo, hhi⟩
    have hS := (A.quantize_active_iff x).mpr (by rw [abs_of_pos hx_pos]; exact
      (A.thresholds_strictMono.monotone (Fin.le_def.mpr (Nat.zero_le j.1))).trans hlo)
    have hint_hi : ∀ h : j.1 + 1 < A.s, |x| < A.thresholds ⟨j.1 + 1, h⟩ := fun h ↦ by
      rw [abs_of_pos hx_pos]; rw [upperThreshold_def] at hhi
      simpa only [h, ↓reduceDIte, WithTop.coe_lt_coe] using hhi
    unfold quantize; rw [dite_eq_left_of_eq_true (eq_true hS), A.eq_max'_of_interval x hS
      (by rw [abs_of_pos hx_pos]; exact hlo) hint_hi, Real.sign_of_pos hx_pos, one_mul]

/-- Odd symmetry of the threshold quantizer: `Q(-x) = -Q(x)`. -/
theorem quantize_neg (x : ℝ) : A.quantize (-x) = -A.quantize x := by
  classical unfold quantize; simp only [abs_neg, Real.sign_neg]; split_ifs <;> ring

/-- `Q(x) = -L_j` if and only if `x < 0` and `T_j ≤ -x < T_{j+1}` (with `T_{s+1} = ∞`). -/
theorem quantize_eq_neg_level_iff (x : ℝ) (j : Fin A.s) :
    A.quantize x = -A.levels j ↔
      x < 0 ∧ A.thresholds j ≤ -x ∧ ((-x : ℝ) : WithTop ℝ) < A.upperThreshold j := by
  rw [show A.quantize x = -A.levels j ↔ A.quantize (-x) = A.levels j by
    rw [A.quantize_neg, neg_eq_iff_eq_neg, eq_comm], A.quantize_eq_pos_level_iff]
  simp only [neg_pos]

end FAIDAlphabet

end Alphabet

section Rules

/-- Check-node min-sum update rule `Ψ(m) = (∏ i, sgn(m i)) * min_i |m i|`. -/
noncomputable def cnUpdate {k : ℕ} [NeZero k] (m : Fin k → ℝ) : ℝ :=
  (∏ i : Fin k, Real.sign (m i)) * Finset.univ.inf' Finset.univ_nonempty (fun i ↦ |m i|)

/-- Definitional unfolding of `cnUpdate`. -/
theorem cnUpdate_def {k : ℕ} [NeZero k] (m : Fin k → ℝ) : cnUpdate m =
    (∏ i : Fin k, Real.sign (m i)) * Finset.univ.inf' Finset.univ_nonempty (fun i ↦ |m i|) := by
  rfl

/-- Permutation invariance of `cnUpdate`. -/
theorem cnUpdate_perm {k : ℕ} [NeZero k] (m : Fin k → ℝ) (σ : Equiv.Perm (Fin k)) :
    cnUpdate (m ∘ σ) = cnUpdate m := by
  rw [cnUpdate_def, cnUpdate_def]; congr 1
  · exact Equiv.prod_comp σ (fun i ↦ Real.sign (m i))
  · exact le_antisymm (Finset.le_inf' _ _ fun i _ ↦ (Finset.inf'_le (fun j ↦ |m (σ j)|)
        (Finset.mem_univ (σ.symm i))).trans_eq (by simp))
      (Finset.le_inf' _ _ fun i _ ↦ Finset.inf'_le (fun j ↦ |m j|) (Finset.mem_univ (σ i)))

/-- Closure of `FAIDAlphabet.messageSet` under `cnUpdate`. -/
theorem cnUpdate_mem_messageSet (A : FAIDAlphabet) {k : ℕ} [NeZero k] (m : Fin k → ℝ)
    (hm : ∀ i, m i ∈ A.messageSet) : cnUpdate m ∈ A.messageSet := by
  rw [cnUpdate_def]
  rcases Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i ↦ |m i|) with ⟨i₀, -, hi₀⟩; rw [hi₀]
  have habs : |m i₀| ∈ A.messageSet := by
    rcases le_or_gt 0 (m i₀) with h | h <;> [rw [abs_of_nonneg h]; rw [abs_of_neg h]]
    exacts [hm i₀, A.neg_mem_messageSet (hm i₀)]
  have hprod : (∏ i : Fin k, Real.sign (m i)) = -1 ∨
      (∏ i : Fin k, Real.sign (m i)) = 0 ∨ (∏ i : Fin k, Real.sign (m i)) = 1 := by
    refine Finset.prod_induction _ (fun p : ℝ ↦ p = -1 ∨ p = 0 ∨ p = 1)
      (by rintro a b (rfl | rfl | rfl) (rfl | rfl | rfl) <;> simp) (by simp)
      fun i _ ↦ Real.sign_apply_eq (m i)
  rcases hprod with h | h | h <;> simp [h, habs, A.neg_mem_messageSet habs]

/-- Flipping signs of `m` by `s : Fin k → ZMod 2` scales `cnUpdate m` by `(-1) ^ (∑ i, s i).val`. -/
theorem cnUpdate_flip {k : ℕ} [NeZero k] (m : Fin k → ℝ) (s : Fin k → ZMod 2) :
    cnUpdate (fun i ↦ (-1 : ℝ) ^ (s i).val * m i) =
      (-1 : ℝ) ^ (∑ i, s i).val * cnUpdate m := by
  rw [cnUpdate_def, cnUpdate_def]
  have habs : (fun i ↦ |(-1 : ℝ) ^ (s i).val * m i|) = fun i ↦ |m i| := by
    ext i; rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have hsign : ∀ i, Real.sign ((-1 : ℝ) ^ (s i).val * m i) =
      (-1 : ℝ) ^ (s i).val * Real.sign (m i) := fun i ↦ by
    rcases (by have := ZMod.val_lt (s i); omega : (s i).val = 0 ∨ (s i).val = 1) with h0 | h1
    · simp [h0]
    · simp [h1, Real.sign_neg]
  have hpow : ∏ i : Fin k, (-1 : ℝ) ^ (s i).val = (-1 : ℝ) ^ (∑ i : Fin k, s i).val := by
    have hval (n : ℕ) : (-1 : ℝ) ^ n = (-1 : ℝ) ^ (n % 2) := by
      conv_lhs => rw [(Nat.div_add_mod n 2).symm, pow_add, pow_mul]; norm_num
    rw [Finset.prod_pow_eq_pow_sum, hval (∑ i : Fin k, (s i).val)]
    congr 1; rw [← ZMod.val_natCast (n := 2) (∑ i : Fin k, (s i).val)]; simp
  simp_rw [habs, hsign, Finset.prod_mul_distrib, hpow]; ring

/-- Extrinsic min-sum check-to-variable belief propagation
`PaperLib.InformationTheory.bpMinSumCheckToVar` on a Tanner graph agrees with `cnUpdate` under any
enumeration of the extrinsic edges at `e.chk`. -/
theorem bpMinSumCheckToVar_eq_cnUpdate {V C F : Type*} [Zero F] [DecidableEq F] [Fintype V]
    [Fintype C] [DecidableEq V] [DecidableEq C] (H : Matrix C V F)
    (mVC : PaperLib.InformationTheory.TannerEdge H → ℝ)
    (e : PaperLib.InformationTheory.TannerEdge H) {k : ℕ} [NeZero k]
    (enum : Fin k ≃ ((PaperLib.InformationTheory.chkTannerEdges H e.chk).erase e)) :
    PaperLib.InformationTheory.bpMinSumCheckToVar H mVC e =
      cnUpdate (fun i ↦ mVC (enum i).1) := by
  rw [PaperLib.InformationTheory.bpMinSumCheckToVar_def, cnUpdate_def]
  have hne : ((PaperLib.InformationTheory.chkTannerEdges H e.chk).erase e).Nonempty :=
    ⟨(enum 0).1, (enum 0).2⟩
  dsimp only; rw [dite_eq_left_of_eq_true (eq_true hne), mul_comm]; congr 1
  · exact ((Equiv.prod_comp enum (fun x ↦ Real.sign (mVC x.1))).trans
      (Finset.prod_coe_sort _ fun e' ↦ Real.sign (mVC e'))).symm
  · refine le_antisymm (Finset.le_inf' _ _ fun i _ ↦ Finset.inf'_le (fun y ↦ |mVC y|) (enum i).2)
      (Finset.le_inf' _ _ fun x hx ↦ (Finset.inf'_le (fun i : Fin k ↦ |mVC (enum i).1|)
        (Finset.mem_univ (enum.symm ⟨x, hx⟩))).trans_eq
        (congrArg (fun p ↦ |mVC p.1|) (Equiv.apply_symm_apply enum ⟨x, hx⟩)))

/-- Bit-likelihood estimate `Υ` at a variable node: sum of `dv` incoming messages plus channel
value `z`. -/
def bitLikelihood (z : ℝ) {dv : ℕ} (m : Fin dv → ℝ) : ℝ := (∑ i, m i) + z

@[simp] theorem bitLikelihood_def (z : ℝ) {dv : ℕ} (m : Fin dv → ℝ) :
    bitLikelihood z m = (∑ i, m i) + z := by rfl

/-- Marginal Tanner-graph readout `PaperLib.InformationTheory.bpOutput` agrees with `bitLikelihood`
under any enumeration of the incident variable-node edges
`PaperLib.InformationTheory.varTannerEdges H v`. -/
theorem bpOutput_eq_bitLikelihood {V C F : Type*} [Zero F] [DecidableEq F] [Fintype V]
    [Fintype C] [DecidableEq V] (H : Matrix C V F) (l : V → ℝ)
    (mCV : PaperLib.InformationTheory.TannerEdge H → ℝ) (v : V) {dv : ℕ}
    (enum : Fin dv ≃ PaperLib.InformationTheory.varTannerEdges H v) :
    PaperLib.InformationTheory.bpOutput H l mCV v =
      bitLikelihood (l v) (fun i ↦ mCV (enum i).1) := by
  rw [PaperLib.InformationTheory.bpOutput_def, bitLikelihood_def, add_comm]; congr 1
  exact ((Equiv.sum_comp enum (fun x ↦ mCV x.1)).trans (Finset.sum_coe_sort _ mCV)).symm

/-- Tie-preserving hard bit decision rule: `0` if `u > 0`, `1` if `u < 0`, and `y` if `u = 0`. -/
noncomputable def faidHardDecision (y : ZMod 2) (u : ℝ) : ZMod 2 :=
  if 0 < u then 0 else if u < 0 then 1 else y

/-- Definitional unfolding of `faidHardDecision`. -/
theorem faidHardDecision_def (y : ZMod 2) (u : ℝ) :
    faidHardDecision y u = if 0 < u then 0 else if u < 0 then 1 else y := by rfl

@[simp] theorem faidHardDecision_pos (y : ZMod 2) {u : ℝ} (hu : 0 < u) :
    faidHardDecision y u = 0 := by simp [faidHardDecision_def, hu]

@[simp] theorem faidHardDecision_neg_lt (y : ZMod 2) {u : ℝ} (hu : u < 0) :
    faidHardDecision y u = 1 := by simp [faidHardDecision_def, not_lt_of_gt hu, hu]

@[simp] theorem faidHardDecision_zero (y : ZMod 2) : faidHardDecision y 0 = y := by
  simp [faidHardDecision_def]

/-- Flipping both `y ↦ y + 1` and `u ↦ -u` flips `faidHardDecision` in `ZMod 2`. -/
theorem faidHardDecision_flip (y : ZMod 2) (u : ℝ) :
    faidHardDecision (y + 1) (-u) = faidHardDecision y u + 1 := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · simp only [faidHardDecision_def, not_lt_of_gt hu, ↓reduceIte, hu, neg_pos.mpr hu]; decide
  · simp [faidHardDecision_def]
  · have hneg : -u < 0 := neg_neg_of_pos hu
    simp only [faidHardDecision_def, not_lt_of_gt hneg, ↓reduceIte, hneg, hu]; decide

end Rules

section Decoders

/-- A finite alphabet iterative decoder (FAID) for regular variable-node degree `dv`, given by a
variable-node update map `Φ : 𝒴 × ℳ^{dv - 1} → ℳ`. -/
@[ext]
structure FAID (A : FAIDAlphabet) (dv : ℕ) where
  /-- Variable-node update mapping `Φ(z, n) ∈ ℳ`. -/
  phi : A.ChannelVal → (Fin (dv - 1) → A.Message) → A.Message

namespace FAID

variable {A : FAIDAlphabet} {dv : ℕ}

/-- Permutation symmetry of the variable-node update map `Φ`. -/
def IsPermutationSymmetric (D : FAID A dv) : Prop :=
  ∀ z (n : Fin (dv - 1) → A.Message) (σ : Equiv.Perm (Fin (dv - 1))), D.phi z (n ∘ σ) = D.phi z n

@[simp] theorem isPermutationSymmetric_iff (D : FAID A dv) : D.IsPermutationSymmetric ↔
    ∀ z (n : Fin (dv - 1) → A.Message) (σ : Equiv.Perm (Fin (dv - 1))),
      D.phi z (n ∘ σ) = D.phi z n := Iff.rfl

/-- Channel/sign symmetry `Φ(+C, n) = -Φ(-C, -n)`. -/
def IsChannelSymmetric (D : FAID A dv) : Prop :=
  ∀ n : Fin (dv - 1) → A.Message, D.phi A.posChannel n = -D.phi A.negChannel (fun i ↦ -n i)

@[simp] theorem isChannelSymmetric_iff (D : FAID A dv) : D.IsChannelSymmetric ↔
    ∀ n : Fin (dv - 1) → A.Message, D.phi A.posChannel n = -D.phi A.negChannel (fun i ↦ -n i) :=
  Iff.rfl

/-- A symmetric FAID satisfies both permutation symmetry and channel/sign symmetry. -/
def IsSymmetric (D : FAID A dv) : Prop := D.IsPermutationSymmetric ∧ D.IsChannelSymmetric

@[simp] theorem isSymmetric_iff (D : FAID A dv) :
    D.IsSymmetric ↔ D.IsPermutationSymmetric ∧ D.IsChannelSymmetric := Iff.rfl

/-- Construct a `FAID` from a weight function `ω(z, n)` via `Q(∑ n_i + ω(z, n) * z)`. -/
noncomputable def ofWeights (A : FAIDAlphabet) (dv : ℕ)
    (ω : A.ChannelVal → (Fin (dv - 1) → A.Message) → ℝ) : FAID A dv where
  phi z n := ⟨A.quantize ((∑ i, (n i).1) + ω z n * z.1), A.quantize_mem_messageSet _⟩

@[simp] theorem ofWeights_phi_coe (ω : A.ChannelVal → (Fin (dv - 1) → A.Message) → ℝ)
    (z : A.ChannelVal) (n : Fin (dv - 1) → A.Message) :
    ((ofWeights A dv ω).phi z n).1 = A.quantize ((∑ i, (n i).1) + ω z n * z.1) := by rfl

/-- Linear FAID predicate: realized by a constant channel weight `ω₀`. -/
def IsLinear (D : FAID A dv) : Prop := ∃ ω₀ : ℝ, D = ofWeights A dv (fun _ _ ↦ ω₀)

@[simp] theorem isLinear_iff (D : FAID A dv) :
    D.IsLinear ↔ ∃ ω₀ : ℝ, D = ofWeights A dv (fun _ _ ↦ ω₀) := Iff.rfl

/-- For a channel-symmetric FAID, linearity is equivalent to having a message-independent weight
function depending only on the channel value `z`. -/
theorem isLinear_iff_of_isChannelSymmetric (D : FAID A dv) (hD : D.IsChannelSymmetric) :
    D.IsLinear ↔ ∃ ω : A.ChannelVal → ℝ, D = ofWeights A dv (fun z _ ↦ ω z) := by
  refine ⟨fun ⟨ω₀, h⟩ ↦ ⟨fun _ ↦ ω₀, h⟩, fun ⟨ω, h⟩ ↦ ?_⟩; subst h; refine ⟨ω A.negChannel, ?_⟩
  ext z n; rcases z.2 with hz | hz
  · have hzpos : z = A.posChannel := Subtype.ext (hz.trans A.coe_posChannel.symm); subst hzpos
    have hchan := congrArg Subtype.val ((isChannelSymmetric_iff _).mp hD n)
    rw [ofWeights_phi_coe, A.coe_neg_message, ofWeights_phi_coe, A.coe_negChannel] at hchan
    rw [ofWeights_phi_coe, hchan, ofWeights_phi_coe, A.coe_posChannel, ← A.quantize_neg]
    congr 1; simp only [A.coe_neg_message, Finset.sum_neg_distrib]; ring
  · have hzneg : z = A.negChannel := Subtype.ext (hz.trans A.coe_negChannel.symm); subst hzneg; rfl

end FAID

/-- An ordered diversity ensemble of `n` FAIDs sharing alphabet `A` and column weight `dv`,
with per-decoder iteration budgets. -/
@[ext]
structure FAIDDiversity (A : FAIDAlphabet) (dv n : ℕ) where
  /-- Component FAID decoders in sequential execution order. -/
  decoders : Fin n → FAID A dv
  /-- Maximum iteration budget for each component FAID. -/
  maxIters : Fin n → ℕ

namespace FAIDDiversity

variable {A : FAIDAlphabet} {dv n : ℕ}

/-- Drop the first decoder from a non-empty `FAIDDiversity`. -/
def tail (div : FAIDDiversity A dv (n + 1)) : FAIDDiversity A dv n where
  decoders := div.decoders ∘ Fin.succ; maxIters := div.maxIters ∘ Fin.succ

@[simp] theorem tail_decoders (div : FAIDDiversity A dv (n + 1)) (j : Fin n) :
    div.tail.decoders j = div.decoders j.succ := by rfl

@[simp] theorem tail_maxIters (div : FAIDDiversity A dv (n + 1)) (j : Fin n) :
    div.tail.maxIters j = div.maxIters j.succ := by rfl

/-- Prepend a decoder `(D₁, I₁)` in front of an `n`-decoder diversity ensemble. -/
def cons (D₁ : FAID A dv) (I₁ : ℕ) (div : FAIDDiversity A dv n) : FAIDDiversity A dv (n + 1) where
  decoders := Fin.cases D₁ div.decoders; maxIters := Fin.cases I₁ div.maxIters

variable (D₁ : FAID A dv) (I₁ : ℕ) (div : FAIDDiversity A dv n)
@[simp] theorem cons_decoders_zero : (div.cons D₁ I₁).decoders 0 = D₁ := by rfl

@[simp] theorem cons_decoders_succ (j : Fin n) :
    (div.cons D₁ I₁).decoders j.succ = div.decoders j := by rfl

@[simp] theorem cons_maxIters_zero : (div.cons D₁ I₁).maxIters 0 = I₁ := by rfl

@[simp] theorem cons_maxIters_succ (j : Fin n) :
    (div.cons D₁ I₁).maxIters j.succ = div.maxIters j := by rfl

@[simp] theorem cons_tail : (div.cons D₁ I₁).tail = div := by ext j <;> rfl

end FAIDDiversity

end Decoders

section ErrorBalls

/-- Hamming error ball of radius `t` in `V → ZMod 2`, consisting of all binary error patterns
`e` with `hammingNorm e ≤ t`. -/
noncomputable def errorBall {V : Type*} [Fintype V] (t : ℕ) : Finset (V → ZMod 2) := by
  classical exact Finset.univ.filter fun e : V → ZMod 2 ↦ hammingNorm e ≤ t

/-- Definitional unfolding of `errorBall`. -/
theorem errorBall_def {V : Type*} [Fintype V] [DecidableEq V] (t : ℕ) : errorBall t =
    Finset.univ.filter fun e : V → ZMod 2 ↦ hammingNorm e ≤ t := by
      classical ext e; simp [errorBall]

/-- Membership characterization for `errorBall`. -/
@[simp, grind =] theorem mem_errorBall_iff {V : Type*} [Fintype V] (t : ℕ) (e : V → ZMod 2) :
    e ∈ errorBall t ↔ hammingNorm e ≤ t := by classical simp [errorBall]

/-- The all-zero error pattern belongs to `errorBall t` for every `t : ℕ`. -/
theorem zero_mem_errorBall {V : Type*} [Fintype V] (t : ℕ) :
    (0 : V → ZMod 2) ∈ errorBall t := by
      rw [mem_errorBall_iff, hammingNorm_zero]; exact Nat.zero_le t

end ErrorBalls

section Witnesses

private noncomputable def threeBitWitnessAlphabet : FAIDAlphabet :=
  { s := 3, s_pos := by decide, levels := ![1, 2, 3], thresholds := ![1 / 2, 3 / 2, 5 / 2],
    channelVal := 1, channelVal_pos := by norm_num,
    levels_pos := fun i ↦ by fin_cases i <;> norm_num,
    levels_strictMono := fun i j h ↦ by
      fin_cases i <;> fin_cases j <;> first | exact absurd h (by decide) | norm_num,
    thresholds_pos := fun i ↦ by fin_cases i <;> norm_num,
    thresholds_strictMono := fun i j h ↦ by
      fin_cases i <;> fin_cases j <;> first | exact absurd h (by decide) | norm_num }

private noncomputable def witnessNonlinFAID : FAID threeBitWitnessAlphabet 3 := by
  classical exact FAID.ofWeights threeBitWitnessAlphabet 3 fun _ n ↦ if n = 0 then 0 else 3

private lemma witnessNonlinFAID_isSymmetric : witnessNonlinFAID.IsSymmetric := by
  rw [FAID.isSymmetric_iff]; refine ⟨fun z n σ ↦ Subtype.ext ?_, fun n ↦ Subtype.ext ?_⟩
  · classical rw [witnessNonlinFAID, FAID.ofWeights_phi_coe, FAID.ofWeights_phi_coe]
    have hiff : (n ∘ σ = 0) ↔ n = 0 :=
      ⟨fun h ↦ funext fun i ↦ by simpa using congrFun h (σ.symm i), fun h ↦ by simp [h]⟩
    dsimp only [Function.comp_apply]; rw [Equiv.sum_comp σ (fun i ↦ (n i).1)]; simp only [hiff]
  · classical rw [witnessNonlinFAID, FAID.ofWeights_phi_coe,
      threeBitWitnessAlphabet.coe_neg_message, FAID.ofWeights_phi_coe,
      threeBitWitnessAlphabet.coe_posChannel, threeBitWitnessAlphabet.coe_negChannel,
      ← threeBitWitnessAlphabet.quantize_neg]
    have hneg : (fun i : Fin 2 ↦ -n i) = 0 ↔ n = 0 := by
      constructor <;> intro h <;> ext i <;> have hv := congrArg Subtype.val (congrFun h i) <;>
        simp only [Pi.zero_apply, threeBitWitnessAlphabet.coe_neg_message,
          threeBitWitnessAlphabet.coe_zero_message] at hv ⊢ <;> linarith
    simp only [hneg]; congr 1
    simp only [threeBitWitnessAlphabet.coe_neg_message, Finset.sum_neg_distrib]; ring

/-- Concrete non-vacuity witness for a 3-bit FAID alphabet (`b = 3`, `s = 3`, `|ℳ| = 7 < 8`). -/
theorem exists_bBitBound_messageSet_card_witness :
    ∃ A : FAIDAlphabet, A.s = 3 ∧ A.channelVal = 1 ∧ A.bBitBound 3 ∧
      A.messageSet.card = 7 ∧ A.messageSet.card < 2 ^ 3 := by
  have hb : threeBitWitnessAlphabet.bBitBound 3 := by
    rw [FAIDAlphabet.bBitBound_iff]; change 3 ≤ 2 ^ (3 - 1) - 1; decide
  exact ⟨threeBitWitnessAlphabet, rfl, rfl, hb,
    by rw [threeBitWitnessAlphabet.messageSet_card]; rfl,
    threeBitWitnessAlphabet.messageSet_card_lt_two_pow (by decide) hb⟩

/-- Concrete non-vacuity witness of a symmetric yet strictly nonlinear 3-bit FAID (`dv = 3`) over
the alphabet `L = (1, 2, 3)`, `T = (1/2, 3/2, 5/2)`, `C = 1`. -/
theorem exists_nonlinear_symmetric_faid_witness :
    ∃ (A : FAIDAlphabet) (D : FAID A 3) (hs : A.s = 3),
      (∀ i : Fin 3, A.levels (Fin.cast hs.symm i) = (![1, 2, 3] : Fin 3 → ℝ) i) ∧
      (∀ i : Fin 3, A.thresholds (Fin.cast hs.symm i) = (![1 / 2, 3 / 2, 5 / 2] : Fin 3 → ℝ) i) ∧
      A.channelVal = 1 ∧ D.IsSymmetric ∧ ¬ D.IsLinear := by
  refine ⟨threeBitWitnessAlphabet, witnessNonlinFAID, rfl, fun _ ↦ rfl, fun _ ↦ rfl, rfl,
    witnessNonlinFAID_isSymmetric, ?_⟩
  rw [FAID.isLinear_iff]; rintro ⟨ω₀, hEq⟩
  let m1 : threeBitWitnessAlphabet.Message := ⟨threeBitWitnessAlphabet.levels ⟨0, by decide⟩,
    threeBitWitnessAlphabet.level_mem_messageSet _⟩
  let nPair : Fin 2 → threeBitWitnessAlphabet.Message := ![m1, -m1]
  have hne : nPair ≠ 0 := fun h ↦ by
    have h0 := congrArg Subtype.val (congrFun h 0)
    simp only [Pi.zero_apply, threeBitWitnessAlphabet.coe_zero_message] at h0
    change (1 : ℝ) = 0 at h0; norm_num at h0
  have hphi0 := congrArg (fun d ↦ (d.phi threeBitWitnessAlphabet.negChannel 0 : ℝ)) hEq
  have hphi1 := congrArg (fun d ↦ (d.phi threeBitWitnessAlphabet.negChannel nPair : ℝ)) hEq
  have hq0 : threeBitWitnessAlphabet.quantize 0 = 0 := by
    rw [threeBitWitnessAlphabet.quantize_zero_iff]; change |(0 : ℝ)| < 1 / 2; norm_num
  have hq3 : threeBitWitnessAlphabet.quantize (-3) = -3 := by
    change threeBitWitnessAlphabet.quantize (-3) = -threeBitWitnessAlphabet.levels ⟨2, by decide⟩
    rw [threeBitWitnessAlphabet.quantize_eq_neg_level_iff,
      threeBitWitnessAlphabet.upperThreshold_def]
    refine ⟨by norm_num, by change 5 / 2 ≤ -(-3 : ℝ); norm_num, ?_⟩
    split_ifs with h
    · exact absurd (lt_of_lt_of_eq h rfl) (by decide)
    · exact WithTop.coe_lt_top _
  have hC : threeBitWitnessAlphabet.channelVal = 1 := rfl
  classical simp only [witnessNonlinFAID, FAID.ofWeights_phi_coe,
    threeBitWitnessAlphabet.coe_negChannel, hC, ↓reduceIte, Pi.zero_apply,
    threeBitWitnessAlphabet.coe_zero_message, Finset.sum_const_zero, zero_mul, add_zero,
    hq0] at hphi0
  classical simp only [witnessNonlinFAID, FAID.ofWeights_phi_coe,
    threeBitWitnessAlphabet.coe_negChannel, hC, hne, ↓reduceIte] at hphi1
  rw [show (∑ i : Fin 2, (nPair i).1) = 0 by
      rw [Fin.sum_univ_two]; change (m1 : ℝ) + (-m1 : threeBitWitnessAlphabet.Message).1 = 0
      rw [threeBitWitnessAlphabet.coe_neg_message]; change (1 : ℝ) + -1 = 0; norm_num,
    show (0 : ℝ) + 3 * -1 = -3 by norm_num, hq3] at hphi1; linarith

end Witnesses

end InformationTheory
