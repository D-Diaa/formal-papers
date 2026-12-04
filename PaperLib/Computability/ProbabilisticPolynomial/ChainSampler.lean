module

public import PaperLib.Computability.ProbabilisticPolynomial.RandCircuit
public import PaperLib.Computability.ProbabilisticPolynomial.ThresholdSymmetric

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fair-Coin-Flip Subsampling Multiplexers and One-Hot Chain Decoders

This module constructs polynomial-size straight-line De Morgan circuits for symmetric weight
functions, one-hot subsampling multiplexers, and modular fair-coin reduction decoders for
recursive subsampling chains, establishing uniform-core total-variation distortion bounds.

## Main declarations

- `Computability.prefixBoolVec`, `Computability.exactWeightIndicators`,
  `Computability.weightFuncCircuit`: canonical weight vectors and $O((n + 1)^2)$-gate De Morgan
  evaluators for arbitrary symmetric Boolean predicates.
- `Computability.muxSubsampleCircuit`: $5 m n$-gate one-hot subsampling multiplexer.
- `Computability.hornerCoinVal`, `Computability.modCoinCircuit`: $11 B L^2$-gate one-hot modular
  reduction automaton for fair coin bits.
- `Computability.decodeChainCoins`, `Computability.chainCoinOneHotCircuit`,
  `Computability.IsChainOneHot`, `Computability.card_bad_decodeChainCoins_le`: fair-coin chain
  decoder, one-hot circuit encoder, and total-variation probability distortion bound.
-/

@[expose] public section

namespace Computability

/-! ### Symmetric Weight Circuits and One-Hot Subsampling Multiplexers -/

/-- Canonical hypercube vector of Hamming weight `w.val` on `Fin n`, equal to `true` on the first
`w.val` coordinates. -/
def prefixBoolVec (n : ℕ) (w : Fin (n + 1)) : Fin n → Bool :=
  fun i ↦ decide (i.val < w.val)

/-- `prefixBoolVec n w` has Hamming weight `w.val`. -/
@[simp] lemma hammingWeight_prefixBoolVec (n : ℕ) (w : Fin (n + 1)) :
    BooleanCircuit.hammingWeight (prefixBoolVec n w) = w.val := by
  rw [← Finset.card_range w.val]
  refine Finset.card_bij (fun i _ ↦ i.val) ?_ ?_ ?_
  · intro i hi
    have hlt : i.val < w.val := of_decide_eq_true (Finset.mem_filter.mp hi).2
    exact Finset.mem_range.mpr hlt
  · intro i₁ _ i₂ _ h
    exact Fin.ext h
  · intro k hk
    have hkw : k < w.val := Finset.mem_range.mp hk
    have hkn : k < n := lt_of_lt_of_le hkw (Nat.le_of_lt_succ w.isLt)
    exact ⟨⟨k, hkn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, decide_eq_true hkw⟩, rfl⟩

/-- `evalCube` of `weightIntervalPoly` depends only on the input's Hamming weight. -/
lemma evalCube_weightIntervalPoly_congr_weight (R : Type*) [CommRing R] {ι : Type*} [Fintype ι]
    (k : ℤ) (r : ℕ) (c : ℤ → R) {x y : ι → Bool}
    (hw : BooleanCircuit.hammingWeight x = BooleanCircuit.hammingWeight y) :
    evalCube (weightIntervalPoly R ι k r c) x = evalCube (weightIntervalPoly R ι k r c) y := by
  rw [weightIntervalPoly_def, evalCube_finset_sum, evalCube_finset_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [evalCube_mul, evalCube_mul, evalCube_C, evalCube_C, evalCube_esymm, evalCube_esymm, hw]

/-- `evalCube` of `localThresholdPoly` depends only on the input's Hamming weight. -/
lemma evalCube_localThresholdPoly_congr_weight {n : ℕ} (θ : ℝ) (B : ℕ) {x y : Fin n → Bool}
    (hw : BooleanCircuit.hammingWeight x = BooleanCircuit.hammingWeight y) :
    evalCube (localThresholdPoly n θ B) x = evalCube (localThresholdPoly n θ B) y := by
  rw [localThresholdPoly_def]
  exact evalCube_weightIntervalPoly_congr_weight ℤ _ _ _ hw

/-- Converts cumulative threshold indicators `t_k = [k ≤ wt]` on `Fin (n + 1)` into exact-weight
one-hot indicators `w ↦ [wt = w]` in at most $2 (n + 1)$ De Morgan gates. -/
def exactWeightIndicators (n : ℕ) :
    BooleanCircuit.MultiCircuit (Fin (n + 1)) (Fin (n + 1)) :=
  BooleanCircuit.MultiCircuit.ofCircuitFamily fun w : Fin (n + 1) ↦
    if hw : w.val < n then
      (BooleanCircuit.Circuit.var w).inf
        (BooleanCircuit.Circuit.var ⟨w.val + 1, Nat.succ_lt_succ hw⟩).compl
    else
      BooleanCircuit.Circuit.var w

/-- `exactWeightIndicators n` has gate size at most $2 (n + 1)$. -/
lemma size_exactWeightIndicators_le (n : ℕ) :
    (exactWeightIndicators n).size ≤ 2 * (n + 1) := by
  rw [exactWeightIndicators, BooleanCircuit.MultiCircuit.size_ofCircuitFamily]
  calc ∑ w : Fin (n + 1), _ ≤ ∑ _w : Fin (n + 1), 2 := by
        refine Finset.sum_le_sum fun w _ ↦ ?_
        by_cases hw : w.val < n <;> simp [hw]
    _ = 2 * (n + 1) := by simp [mul_comm]

/-- Single-output De Morgan circuit evaluating any symmetric Boolean function
`z ↦ f ⟨hammingWeight z, _⟩` on `Fin n → Bool` in at most $8 (n + 1)^2$ gates. -/
def weightFuncCircuit (n : ℕ) (f : Fin (n + 1) → Bool) : BooleanCircuit.Circuit (Fin n) :=
  (((BooleanCircuit.atLeastTable n).comp (exactWeightIndicators n)).comp
    (BooleanCircuit.MultiCircuit.ofCircuit
      (zmodTwoDotCircuit (fun w : Fin (n + 1) ↦ boolBit (ZMod 2) (f w))))).toCircuit ()

/-- `weightFuncCircuit n f` has gate size at most $8 (n + 1)^2$. -/
lemma size_weightFuncCircuit_le (n : ℕ) (f : Fin (n + 1) → Bool) :
    (weightFuncCircuit n f).size ≤ 8 * (n + 1) ^ 2 := by
  simp only [weightFuncCircuit, BooleanCircuit.MultiCircuit.size_toCircuit,
    BooleanCircuit.MultiCircuit.size_comp, BooleanCircuit.MultiCircuit.size_ofCircuit]
  have h1 := BooleanCircuit.size_atLeastTable_le n
  have h2 := size_exactWeightIndicators_le n
  have h3 := size_zmodTwoDotCircuit_le (fun w : Fin (n + 1) ↦ boolBit (ZMod 2) (f w))
  nlinarith

/-- `weightFuncCircuit n f` evaluates at `z : Fin n → Bool` to `f ⟨hammingWeight z, _⟩`. -/
lemma eval_weightFuncCircuit (n : ℕ) (f : Fin (n + 1) → Bool) (z : Fin n → Bool) :
    (weightFuncCircuit n f).eval z =
      f ⟨BooleanCircuit.hammingWeight z,
        Nat.lt_succ_of_le (by simpa using BooleanCircuit.hammingWeight_le_card z)⟩ := by
  rw [weightFuncCircuit, BooleanCircuit.MultiCircuit.eval_toCircuit,
    BooleanCircuit.MultiCircuit.eval_comp, BooleanCircuit.MultiCircuit.eval_ofCircuit,
    eval_zmodTwoDotCircuit]
  simp only [BooleanCircuit.MultiCircuit.eval_comp]
  let wt : Fin (n + 1) := ⟨BooleanCircuit.hammingWeight z,
    Nat.lt_succ_of_le (by simpa using BooleanCircuit.hammingWeight_le_card z)⟩
  have hwt_val : wt.val = BooleanCircuit.hammingWeight z := rfl
  have hexact : ∀ w : Fin (n + 1),
      (exactWeightIndicators n).eval ((BooleanCircuit.atLeastTable n).eval z) w =
        decide (w = wt) := by
    intro w
    simp only [exactWeightIndicators, BooleanCircuit.MultiCircuit.eval_ofCircuitFamily]
    have hge : ∀ k : Fin (n + 1),
        (BooleanCircuit.atLeastTable n).eval z k = decide (k.val ≤ wt.val) := by
      intro k
      rw [Bool.eq_iff_iff, BooleanCircuit.eval_atLeastTable_eq_true_iff, decide_eq_true_eq,
        hwt_val]
    by_cases hw : w.val < n
    · simp only [hw, ↓reduceDIte, BooleanCircuit.Circuit.eval_inf, Bool.inf_eq_band,
        BooleanCircuit.Circuit.eval_compl, BooleanCircuit.Circuit.eval_var, hge]
      by_cases heq : w = wt
      · subst heq; simp
      · have hne_val : w.val ≠ wt.val := fun hv ↦ heq (Fin.ext hv)
        rw [decide_eq_false heq, Bool.and_eq_false_iff]
        by_cases hle : w.val ≤ wt.val
        · right
          have hlt : w.val + 1 ≤ wt.val := by omega
          simp [hlt]
        · left; simp [hle]
    · simp only [hw, ↓reduceDIte, BooleanCircuit.Circuit.eval_var, hge]
      have hwn : w.val = n := by have := w.isLt; omega
      by_cases heq : w = wt
      · subst heq; simp
      · have hne_val : w.val ≠ wt.val := fun hv ↦ heq (Fin.ext hv)
        have hnot_le : ¬ (w.val ≤ wt.val) := by omega
        rw [decide_eq_false hnot_le, decide_eq_false heq]
  rw [Finset.sum_eq_single wt]
  · rw [hexact wt, decide_eq_true rfl, boolBit_true, mul_one, zmod2ToBool_boolBit]
  · intro w _ hne
    rw [hexact w, decide_eq_false hne, boolBit_false, mul_zero]
  · intro hm; exact False.elim (hm (Finset.mem_univ wt))

/-- One-hot subsampling multiplexer: given `m × n` one-hot wires `e (j, i) = [π j = i]` and vector
wires `z : Fin n → Bool`, outputs `j ↦ z (π j)` in at most $5 m n$ De Morgan gates. -/
def muxSubsampleCircuit (n m : ℕ) :
    BooleanCircuit.MultiCircuit ((Fin m × Fin n) ⊕ Fin n) (Fin m) :=
  let eqMN : Fin m × Fin n ≃ Fin (m * n) := finProdFinEquiv
  let andLayer : BooleanCircuit.MultiCircuit ((Fin m × Fin n) ⊕ Fin n) (Fin m × Fin n) :=
    (BooleanCircuit.MultiCircuit.ofCircuitFamily fun idx : Fin (m * n) ↦
      let ji := eqMN.symm idx
      (BooleanCircuit.Circuit.var (Sum.inl ji)).inf
        (BooleanCircuit.Circuit.var (Sum.inr ji.2))).mapOutput eqMN
  let xorLayer : BooleanCircuit.MultiCircuit (Fin m × Fin n) (Fin m) :=
    BooleanCircuit.MultiCircuit.ofCircuitFamily fun j : Fin m ↦
      (zmodTwoDotCircuit (fun _ : Fin n ↦ (1 : ZMod 2))).mapInput fun i : Fin n ↦ (j, i)
  andLayer.comp xorLayer

/-- `muxSubsampleCircuit n m` has gate size at most $5 m n$. -/
lemma size_muxSubsampleCircuit_le (n m : ℕ) :
    (muxSubsampleCircuit n m).size ≤ 5 * m * n := by
  simp only [muxSubsampleCircuit, BooleanCircuit.MultiCircuit.size_comp,
    BooleanCircuit.MultiCircuit.size_mapOutput, BooleanCircuit.MultiCircuit.size_ofCircuitFamily,
    BooleanCircuit.Circuit.size_mapInput, BooleanCircuit.Circuit.size_inf,
    BooleanCircuit.Circuit.size_var, add_zero, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]
  have hd := size_zmodTwoDotCircuit_le (fun _ : Fin n ↦ (1 : ZMod 2))
  nlinarith

/-- `muxSubsampleCircuit n m` outputs `z (π j)` when `oneHot` is the one-hot encoding of `π`. -/
lemma eval_muxSubsampleCircuit {n m : ℕ} (π : Fin m → Fin n)
    (oneHot : Fin m × Fin n → Bool)
    (hone : ∀ j i, oneHot (j, i) = decide (π j = i))
    (z : Fin n → Bool) (j : Fin m) :
    (muxSubsampleCircuit n m).eval (Sum.elim oneHot z) j = z (π j) := by
  simp only [muxSubsampleCircuit, BooleanCircuit.MultiCircuit.eval_comp,
    BooleanCircuit.MultiCircuit.eval_ofCircuitFamily, BooleanCircuit.Circuit.eval_mapInput,
    eval_zmodTwoDotCircuit]
  have hand : ∀ i : Fin n,
      (((BooleanCircuit.MultiCircuit.ofCircuitFamily fun idx : Fin (m * n) ↦
          (BooleanCircuit.Circuit.var (Sum.inl (finProdFinEquiv.symm idx))).inf
            (BooleanCircuit.Circuit.var (Sum.inr (finProdFinEquiv.symm idx).2))).mapOutput
          finProdFinEquiv).eval (Sum.elim oneHot z) (j, i)) =
        (decide (π j = i) && z i) := by
    intro i
    simp only [BooleanCircuit.MultiCircuit.eval_mapOutput,
      BooleanCircuit.MultiCircuit.eval_ofCircuitFamily, finProdFinEquiv.symm_apply_apply,
      BooleanCircuit.Circuit.eval_inf, BooleanCircuit.Circuit.eval_var, Sum.elim_inl,
      Sum.elim_inr, hone, Bool.inf_eq_band]
  rw [Finset.sum_eq_single (π j)]
  · dsimp only [Function.comp_apply]
    rw [hand (π j)]
    simp [zmod2ToBool_boolBit]
  · intro i _ hne
    dsimp only [Function.comp_apply]
    rw [hand i, decide_eq_false hne.symm, Bool.false_and, boolBit_false, mul_zero]
  · intro hm; exact False.elim (hm (Finset.mem_univ (π j)))

/-! ### Horner Fair-Coin Decoding and One-Hot Modular Reduction Automaton -/

/-- Horner binary integer value in `{0, …, 2^B - 1}` of `B` fair coin bits. -/
def hornerCoinVal : (B : ℕ) → (Fin B → Bool) → ℕ
  | 0, _ => 0
  | B + 1, c => 2 * hornerCoinVal B (c ∘ Fin.castSucc) + if c (Fin.last B) then 1 else 0

/-- `hornerCoinVal B c < 2 ^ B` for every `c : Fin B → Bool`. -/
lemma hornerCoinVal_lt : (B : ℕ) → (c : Fin B → Bool) → hornerCoinVal B c < 2 ^ B
  | 0, _ => by simp [hornerCoinVal]
  | B + 1, c => by
    have ih := hornerCoinVal_lt B (c ∘ Fin.castSucc)
    dsimp only [hornerCoinVal]
    rw [pow_succ']
    have hb : (if c (Fin.last B) then 1 else 0) < 2 := by cases c (Fin.last B) <;> norm_num
    omega

/-- `hornerCoinVal B` is injective on `Fin B → Bool`. -/
lemma hornerCoinVal_injective : (B : ℕ) → Function.Injective (hornerCoinVal B)
  | 0, c₁, c₂, _ => funext fun i ↦ Fin.elim0 i
  | B + 1, c₁, c₂, h => by
    dsimp only [hornerCoinVal] at h
    have hb1 : (if c₁ (Fin.last B) then 1 else 0) < 2 := by cases c₁ (Fin.last B) <;> norm_num
    have hb2 : (if c₂ (Fin.last B) then 1 else 0) < 2 := by cases c₂ (Fin.last B) <;> norm_num
    have hdiv : hornerCoinVal B (c₁ ∘ Fin.castSucc) = hornerCoinVal B (c₂ ∘ Fin.castSucc) := by
      omega
    have hrem : (if c₁ (Fin.last B) then 1 else 0) = (if c₂ (Fin.last B) then 1 else 0) := by
      omega
    have hpre := hornerCoinVal_injective B hdiv
    have hlast : c₁ (Fin.last B) = c₂ (Fin.last B) := by
      rw [Bool.eq_iff_iff]
      constructor <;> intro ht
      · by_contra hf
        have hf' : c₂ (Fin.last B) = false := Bool.eq_false_iff.mpr hf
        simp only [ht, hf', Bool.false_eq_true, ↓reduceIte] at hrem
        omega
      · by_contra hf
        have hf' : c₁ (Fin.last B) = false := Bool.eq_false_iff.mpr hf
        simp only [ht, hf', Bool.false_eq_true, ↓reduceIte] at hrem
        omega
    ext i
    refine Fin.lastCases hlast (fun j ↦ ?_) i
    exact congrFun hpre j

/-- One-bit transition circuit of the modulo-$L$ one-hot automaton, updating `rem` to
`(2 * rem + b) % L` in at most $12 L^2$ De Morgan gates. -/
def modOneHotStep (L : ℕ) : BooleanCircuit.MultiCircuit (Fin L ⊕ Unit) (Fin L) :=
  let eq2L : Fin L ⊕ Fin L ≃ Fin (L + L) := finSumFinEquiv
  let splitLayer : BooleanCircuit.MultiCircuit (Fin L ⊕ Unit) (Fin (L + L)) :=
    BooleanCircuit.MultiCircuit.ofCircuitFamily fun idx : Fin (L + L) ↦
      match eq2L.symm idx with
      | Sum.inl r =>
        (BooleanCircuit.Circuit.var (Sum.inl r)).inf
          (BooleanCircuit.Circuit.var (Sum.inr ())).compl
      | Sum.inr r =>
        (BooleanCircuit.Circuit.var (Sum.inl r)).inf
          (BooleanCircuit.Circuit.var (Sum.inr ()))
  let M : Matrix (Fin L) (Fin (L + L)) (ZMod 2) :=
    Matrix.of fun r' idx ↦
      match eq2L.symm idx with
      | Sum.inl r => if (2 * r.val) % L = r'.val then 1 else 0
      | Sum.inr r => if (2 * r.val + 1) % L = r'.val then 1 else 0
  splitLayer.comp (zmodTwoLinearCircuit M)

/-- `modOneHotStep L` has gate size at most $12 L^2$. -/
lemma size_modOneHotStep_le (L : ℕ) : (modOneHotStep L).size ≤ 12 * L ^ 2 := by
  simp only [modOneHotStep, BooleanCircuit.MultiCircuit.size_comp,
    BooleanCircuit.MultiCircuit.size_ofCircuitFamily]
  have hlin := size_zmodTwoLinearCircuit_le (Matrix.of fun (r' : Fin L) (idx : Fin (L + L)) ↦
    match finSumFinEquiv.symm idx with
    | Sum.inl r => if (2 * r.val) % L = r'.val then (1 : ZMod 2) else 0
    | Sum.inr r => if (2 * r.val + 1) % L = r'.val then (1 : ZMod 2) else 0)
  have hsplit : (∑ idx : Fin (L + L),
      (match finSumFinEquiv.symm idx with
        | Sum.inl r =>
          (BooleanCircuit.Circuit.var (Sum.inl r)).inf
            (BooleanCircuit.Circuit.var (Sum.inr ())).compl
        | Sum.inr r =>
          (BooleanCircuit.Circuit.var (Sum.inl r)).inf
            (BooleanCircuit.Circuit.var (Sum.inr ()))).size) ≤ 4 * L := by
    calc ∑ idx : Fin (L + L), _ ≤ ∑ _idx : Fin (L + L), 2 := by
          refine Finset.sum_le_sum fun idx _ ↦ ?_
          cases finSumFinEquiv.symm idx <;> simp
      _ = 4 * L := by simp; ring
  by_cases hL0 : L = 0
  · subst hL0; simp at hlin hsplit ⊢; omega
  · have hL1 : 1 ≤ L := Nat.pos_of_ne_zero hL0
    have hLL : 4 * L * (L + L) = 8 * L ^ 2 := by ring
    rw [hLL] at hlin
    nlinarith

/-- One-hot modular reduction circuit reading `B` fair coin bits and outputting
`r' ↦ decide (hornerCoinVal B c % L = r'.val)`. -/
def modCoinCircuit (L : ℕ) : (B : ℕ) → BooleanCircuit.MultiCircuit (Fin B) (Fin L)
  | 0 => BooleanCircuit.MultiCircuit.constBool (fun r' : Fin L ↦ decide (0 = r'.val))
  | B + 1 =>
    (((modCoinCircuit L B).mapInput Fin.castSucc).pair
        (BooleanCircuit.MultiCircuit.relabel (fun _ : Unit ↦ Fin.last B))).comp
      (modOneHotStep L)

/-- `modCoinCircuit L B` has gate size at most $12 B L^2$. -/
lemma size_modCoinCircuit_le (L : ℕ) : (B : ℕ) → (modCoinCircuit L B).size ≤ 12 * B * L ^ 2
  | 0 => by simp [modCoinCircuit]
  | B + 1 => by
    simp only [modCoinCircuit, BooleanCircuit.MultiCircuit.size_comp,
      BooleanCircuit.MultiCircuit.size_pair, BooleanCircuit.MultiCircuit.size_mapInput,
      BooleanCircuit.MultiCircuit.size_relabel, add_zero]
    have hstep := size_modOneHotStep_le L
    have hprev := size_modCoinCircuit_le L B
    nlinarith

/-- For $1 \le L$, `modCoinCircuit L B` outputs the exact one-hot encoding of
`hornerCoinVal B c % L`. -/
lemma eval_modCoinCircuit {L : ℕ} (hL : 1 ≤ L) :
    (B : ℕ) → (c : Fin B → Bool) → (r' : Fin L) →
    (modCoinCircuit L B).eval c r' = decide (hornerCoinVal B c % L = r'.val)
  | 0, _, r' => by
    simp only [modCoinCircuit, BooleanCircuit.MultiCircuit.eval_constBool, hornerCoinVal,
      Nat.zero_mod]
    rfl
  | B + 1, c, r' => by
    simp only [modCoinCircuit, BooleanCircuit.MultiCircuit.eval_comp]
    have hih := eval_modCoinCircuit hL B (c ∘ Fin.castSucc)
    let rem : Fin L := ⟨hornerCoinVal B (c ∘ Fin.castSucc) % L, Nat.mod_lt _ hL⟩
    have hrem_mod : hornerCoinVal (B + 1) c % L =
        (2 * rem.val + if c (Fin.last B) then 1 else 0) % L := by
      dsimp only [hornerCoinVal, rem]
      conv_lhs => rw [Nat.add_mod, Nat.mul_mod]
      simp [Nat.add_mod, Nat.mul_mod]
    rw [hrem_mod]
    simp only [modOneHotStep, BooleanCircuit.MultiCircuit.eval_comp, eval_zmodTwoLinearCircuit,
      Matrix.of_apply, BooleanCircuit.MultiCircuit.eval_ofCircuitFamily]
    cases hb : c (Fin.last B)
    · -- Active index is finSumFinEquiv (Sum.inl rem)
      let act : Fin (L + L) := finSumFinEquiv (Sum.inl rem)
      rw [Finset.sum_eq_single act]
      · have hsymm : finSumFinEquiv.symm act = Sum.inl rem := finSumFinEquiv.symm_apply_apply _
        rw [hsymm]
        simp only [BooleanCircuit.Circuit.eval_inf, BooleanCircuit.Circuit.eval_compl,
          BooleanCircuit.Circuit.eval_var, BooleanCircuit.MultiCircuit.eval_pair, Sum.elim_inl,
          BooleanCircuit.MultiCircuit.eval_mapInput, Sum.elim_inr,
          BooleanCircuit.MultiCircuit.eval_relabel, Function.comp_apply, hih, hb]
        have hrem_eq : decide (hornerCoinVal B (c ∘ Fin.castSucc) % L = rem.val) = true :=
          decide_eq_true rfl
        rw [hrem_eq]
        by_cases hhit : (2 * rem.val) % L = r'.val <;> simp [hhit]
      · intro idx _ hne
        cases hcase : finSumFinEquiv.symm idx with
        | inl r =>
          have hr_ne : r ≠ rem := fun hr ↦ hne (by
            dsimp only [act]
            rw [← hr, ← hcase, finSumFinEquiv.apply_symm_apply])
          have hr_val_ne : hornerCoinVal B (c ∘ Fin.castSucc) % L ≠ r.val := fun hv ↦
            hr_ne (Fin.ext hv.symm)
          simp [BooleanCircuit.MultiCircuit.eval_pair, Sum.elim_inl,
            BooleanCircuit.MultiCircuit.eval_mapInput, hih, hr_val_ne]
        | inr r =>
          simp [BooleanCircuit.MultiCircuit.eval_pair, Sum.elim_inr,
            BooleanCircuit.MultiCircuit.eval_relabel, hb]
      · intro hm; exact False.elim (hm (Finset.mem_univ act))
    · -- Active index is finSumFinEquiv (Sum.inr rem)
      let act : Fin (L + L) := finSumFinEquiv (Sum.inr rem)
      rw [Finset.sum_eq_single act]
      · have hsymm : finSumFinEquiv.symm act = Sum.inr rem := finSumFinEquiv.symm_apply_apply _
        rw [hsymm]
        simp only [BooleanCircuit.Circuit.eval_inf, BooleanCircuit.Circuit.eval_var,
          BooleanCircuit.MultiCircuit.eval_pair, Sum.elim_inl,
          BooleanCircuit.MultiCircuit.eval_mapInput, Sum.elim_inr,
          BooleanCircuit.MultiCircuit.eval_relabel, Function.comp_apply, hih, hb]
        have hrem_eq : decide (hornerCoinVal B (c ∘ Fin.castSucc) % L = rem.val) = true :=
          decide_eq_true rfl
        rw [hrem_eq]
        by_cases hhit : (2 * rem.val + 1) % L = r'.val <;> simp [hhit]
      · intro idx _ hne
        cases hcase : finSumFinEquiv.symm idx with
        | inl r =>
          simp [BooleanCircuit.MultiCircuit.eval_pair, Sum.elim_inr,
            BooleanCircuit.MultiCircuit.eval_relabel, hb]
        | inr r =>
          have hr_ne : r ≠ rem := fun hr ↦ hne (by
            dsimp only [act]
            rw [← hr, ← hcase, finSumFinEquiv.apply_symm_apply])
          have hr_val_ne : hornerCoinVal B (c ∘ Fin.castSucc) % L ≠ r.val := fun hv ↦
            hr_ne (Fin.ext hv.symm)
          simp [BooleanCircuit.MultiCircuit.eval_pair, Sum.elim_inl,
            BooleanCircuit.MultiCircuit.eval_mapInput, hih, hr_val_ne]
      · intro hm; exact False.elim (hm (Finset.mem_univ act))

/-! ### Uniform-Core Coin-Modulus Distortion Bounds -/

/-- Decodes `m * B` fair coin bits into a function `Fin m → Fin n` via `hornerCoinVal % n`. -/
def decodeStepCoins {n : ℕ} (hn : 1 ≤ n) (m B : ℕ) (c : Fin m → Fin B → Bool) : Fin m → Fin n :=
  fun j ↦ ⟨hornerCoinVal B (c j) % n, Nat.mod_lt _ hn⟩

private lemma card_single_mod_fiber_le {n : ℕ} (hn : 1 ≤ n) (B : ℕ) (r₀ : Fin n) :
    (Finset.univ.filter fun c : Fin B → Bool ↦
      hornerCoinVal B c < (2 ^ B / n) * n ∧ hornerCoinVal B c % n = r₀.val).card ≤ 2 ^ B / n := by
  let q := 2 ^ B / n
  have hinj : ∀ c₁ ∈ Finset.univ.filter (fun c : Fin B → Bool ↦
        hornerCoinVal B c < q * n ∧ hornerCoinVal B c % n = r₀.val),
      ∀ c₂ ∈ Finset.univ.filter (fun c : Fin B → Bool ↦
        hornerCoinVal B c < q * n ∧ hornerCoinVal B c % n = r₀.val),
      hornerCoinVal B c₁ / n = hornerCoinVal B c₂ / n → c₁ = c₂ := by
    intro c₁ h₁ c₂ h₂ hdiv
    rcases (Finset.mem_filter.mp h₁).2 with ⟨_, hm1⟩
    rcases (Finset.mem_filter.mp h₂).2 with ⟨_, hm2⟩
    have hv : hornerCoinVal B c₁ = hornerCoinVal B c₂ := by
      rw [← Nat.div_add_mod (hornerCoinVal B c₁) n, ← Nat.div_add_mod (hornerCoinVal B c₂) n,
        hdiv, hm1, hm2]
    exact hornerCoinVal_injective B hv
  have hmaps : ∀ c ∈ Finset.univ.filter (fun c : Fin B → Bool ↦
        hornerCoinVal B c < q * n ∧ hornerCoinVal B c % n = r₀.val),
      hornerCoinVal B c / n ∈ Finset.range q := by
    intro c hc
    have hlt := (Finset.mem_filter.mp hc).2.1
    exact Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hn).mpr hlt)
  exact (Finset.card_le_card_of_injOn (fun c ↦ hornerCoinVal B c / n) hmaps hinj).trans_eq
    (Finset.card_range q)

private lemma card_single_mod_tail_le {n : ℕ} (hn : 1 ≤ n) (B : ℕ) :
    (Finset.univ.filter fun c : Fin B → Bool ↦
      ¬ hornerCoinVal B c < (2 ^ B / n) * n).card ≤ n := by
  let q := 2 ^ B / n
  have hmaps : ∀ c ∈ Finset.univ.filter (fun c : Fin B → Bool ↦ ¬ hornerCoinVal B c < q * n),
      hornerCoinVal B c - q * n ∈ Finset.range n := by
    intro c hc
    have hge : q * n ≤ hornerCoinVal B c := not_lt.mp (Finset.mem_filter.mp hc).2
    have hlt : hornerCoinVal B c < 2 ^ B := hornerCoinVal_lt B c
    have hrem : 2 ^ B - q * n < n := by
      have hd := Nat.div_add_mod (2 ^ B) n
      have hm := Nat.mod_lt (2 ^ B) hn
      have hcomm : q * n = n * (2 ^ B / n) := Nat.mul_comm q n
      rw [hcomm]
      omega
    exact Finset.mem_range.mpr (by omega)
  have hinj : ∀ c₁ ∈ Finset.univ.filter (fun c : Fin B → Bool ↦ ¬ hornerCoinVal B c < q * n),
      ∀ c₂ ∈ Finset.univ.filter (fun c : Fin B → Bool ↦ ¬ hornerCoinVal B c < q * n),
      hornerCoinVal B c₁ - q * n = hornerCoinVal B c₂ - q * n → c₁ = c₂ := by
    intro c₁ h₁ c₂ h₂ hsub
    have hg1 : q * n ≤ hornerCoinVal B c₁ := not_lt.mp (Finset.mem_filter.mp h₁).2
    have hg2 : q * n ≤ hornerCoinVal B c₂ := not_lt.mp (Finset.mem_filter.mp h₂).2
    have hv : hornerCoinVal B c₁ = hornerCoinVal B c₂ := by omega
    exact hornerCoinVal_injective B hv
  exact (Finset.card_le_card_of_injOn (fun c ↦ hornerCoinVal B c - q * n) hmaps hinj).trans_eq
    (Finset.card_range n)

private lemma card_hit_decodeStepCoins_succ_le {n : ℕ} (hn : 1 ≤ n) (m B : ℕ)
    (Bad : Finset (Fin (m + 1) → Fin n)) :
    (Finset.univ.filter fun c : Fin (m + 1) → Fin B → Bool ↦
      decodeStepCoins hn (m + 1) B c ∈ Bad).card ≤
      (Finset.univ.filter fun c₀ : Fin B → Bool ↦ ¬ hornerCoinVal B c₀ < (2 ^ B / n) * n).card *
        Fintype.card (Fin m → Fin B → Bool) +
      ∑ r₀ : Fin n,
        (Finset.univ.filter fun c₀ : Fin B → Bool ↦
          hornerCoinVal B c₀ < (2 ^ B / n) * n ∧ hornerCoinVal B c₀ % n = r₀.val).card *
        (Finset.univ.filter fun rest : Fin m → Fin B → Bool ↦
          decodeStepCoins hn m B rest ∈
            Finset.univ.filter (fun π : Fin m → Fin n ↦ Fin.cons r₀ π ∈ Bad)).card := by
  classical
  let q := 2 ^ B / n
  let eqCons := Fin.consEquiv (fun _ : Fin (m + 1) ↦ Fin B → Bool)
  let Tail0 : Finset (Fin B → Bool) :=
    Finset.univ.filter fun c₀ ↦ ¬ hornerCoinVal B c₀ < q * n
  let Fiber0 (r₀ : Fin n) : Finset (Fin B → Bool) :=
    Finset.univ.filter fun c₀ ↦ hornerCoinVal B c₀ < q * n ∧ hornerCoinVal B c₀ % n = r₀.val
  let BadSlice (r₀ : Fin n) : Finset (Fin m → Fin n) :=
    Finset.univ.filter fun π ↦ Fin.cons r₀ π ∈ Bad
  let HitSlice (r₀ : Fin n) : Finset (Fin m → Fin B → Bool) :=
    Finset.univ.filter fun rest ↦ decodeStepCoins hn m B rest ∈ BadSlice r₀
  let Mapped : Finset ((Fin B → Bool) × (Fin m → Fin B → Bool)) :=
    (Tail0 ×ˢ (Finset.univ : Finset (Fin m → Fin B → Bool))) ∪
      (Finset.univ : Finset (Fin n)).biUnion (fun r₀ ↦ Fiber0 r₀ ×ˢ HitSlice r₀)
  have hmaps : ∀ c ∈ Finset.univ.filter (fun c : Fin (m + 1) → Fin B → Bool ↦
        decodeStepCoins hn (m + 1) B c ∈ Bad), eqCons.symm c ∈ Mapped := by
    intro c hc
    have hmemBad : decodeStepCoins hn (m + 1) B c ∈ Bad := (Finset.mem_filter.mp hc).2
    by_cases hlt : hornerCoinVal B (c 0) < q * n
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨decodeStepCoins hn (m + 1) B c 0, Finset.mem_univ _, Finset.mem_product.mpr ⟨?_, ?_⟩⟩)
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, rfl⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        have hcons : Fin.cons (decodeStepCoins hn (m + 1) B c 0)
            (decodeStepCoins hn m B (Fin.tail c)) = decodeStepCoins hn (m + 1) B c := by
          ext j; refine Fin.cases rfl (fun i ↦ rfl) j
        simpa [eqCons, Fin.consEquiv, hcons] using hmemBad
    · exact Finset.mem_union_left _ (Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, Finset.mem_univ _⟩)
  have hcard_le : (Finset.univ.filter fun c : Fin (m + 1) → Fin B → Bool ↦
      decodeStepCoins hn (m + 1) B c ∈ Bad).card ≤ Mapped.card :=
    Finset.card_le_card_of_injOn eqCons.symm hmaps (fun _ _ _ _ h ↦ eqCons.symm.injective h)
  refine hcard_le.trans ((Finset.card_union_le _ _).trans ?_)
  rw [Finset.card_product, Finset.card_univ]
  refine Nat.add_le_add_left (Finset.card_biUnion_le.trans ?_) _
  exact Finset.sum_le_sum fun r₀ _ ↦ by rw [Finset.card_product]

/-- Uniform-core probability distortion bound for `decodeStepCoins`: for any `Bad` subset of
`Fin m → Fin n`, the coin-sampled probability exceeds the uniform probability by at most
`m * n / 2^B`. -/
lemma card_bad_decodeStepCoins_le {n : ℕ} (hn : 1 ≤ n) :
    (m B : ℕ) → (Bad : Finset (Fin m → Fin n)) →
    ((Finset.univ.filter fun c : Fin m → Fin B → Bool ↦
        decodeStepCoins hn m B c ∈ Bad).card : ℝ) /
      (Fintype.card (Fin m → Fin B → Bool) : ℝ) ≤
      (Bad.card : ℝ) / (Fintype.card (Fin m → Fin n) : ℝ) + ((m * n : ℕ) : ℝ) / (2 : ℝ) ^ B
  | 0, B, Bad => by
    simp only [Nat.zero_mul, Nat.cast_zero, zero_div, add_zero]
    by_cases hemp : Bad = ∅
    · subst hemp; simp
    · rcases Finset.nonempty_iff_ne_empty.mpr hemp with ⟨x₀, hx₀⟩
      have hcard_fn : Fintype.card (Fin 0 → Fin n) = 1 := by simp
      have hbad1 : Bad.card = 1 := by
        have hle : Bad.card ≤ 1 := (Finset.card_le_univ Bad).trans_eq hcard_fn
        have hge : 1 ≤ Bad.card := Finset.one_le_card.mpr ⟨x₀, hx₀⟩
        omega
      rw [hbad1, hcard_fn, Nat.cast_one, div_one]
      have hle_u : (Finset.univ.filter fun c : Fin 0 → Fin B → Bool ↦
          decodeStepCoins hn 0 B c ∈ Bad).card ≤ Fintype.card (Fin 0 → Fin B → Bool) :=
        Finset.card_le_univ _
      exact (div_le_one (Nat.cast_pos.mpr Fintype.card_pos)).mpr (by exact_mod_cast hle_u)
  | m + 1, B, Bad => by
    classical
    let q := 2 ^ B / n
    let Tail0 : Finset (Fin B → Bool) :=
      Finset.univ.filter fun c₀ ↦ ¬ hornerCoinVal B c₀ < q * n
    let Fiber0 (r₀ : Fin n) : Finset (Fin B → Bool) :=
      Finset.univ.filter fun c₀ ↦ hornerCoinVal B c₀ < q * n ∧ hornerCoinVal B c₀ % n = r₀.val
    let BadSlice (r₀ : Fin n) : Finset (Fin m → Fin n) :=
      Finset.univ.filter fun π ↦ Fin.cons r₀ π ∈ Bad
    let HitSlice (r₀ : Fin n) : Finset (Fin m → Fin B → Bool) :=
      Finset.univ.filter fun rest ↦ decodeStepCoins hn m B rest ∈ BadSlice r₀
    have hsplit_card :
        (Finset.univ.filter fun c : Fin (m + 1) → Fin B → Bool ↦
          decodeStepCoins hn (m + 1) B c ∈ Bad).card ≤
          Tail0.card * Fintype.card (Fin m → Fin B → Bool) +
            ∑ r₀ : Fin n, (Fiber0 r₀).card * (HitSlice r₀).card :=
      card_hit_decodeStepCoins_succ_le hn m B Bad
    have hbad_sum : (∑ r₀ : Fin n, (BadSlice r₀).card) = Bad.card := by
      have hbij : Bad = ((Finset.univ : Finset (Fin n)).sigma BadSlice).map
          ⟨fun p ↦ Fin.cons p.1 p.2, fun p₁ p₂ h ↦ by
            rcases p₁ with ⟨a₁, b₁⟩; rcases p₂ with ⟨a₂, b₂⟩
            have h0 : a₁ = a₂ := by simpa using congrFun h 0
            subst h0
            have ht : b₁ = b₂ := by funext i; simpa using congrFun h i.succ
            subst ht; rfl⟩ := by
        ext π
        simp only [Finset.mem_map, Finset.mem_sigma, Finset.mem_univ, true_and, BadSlice,
          Finset.mem_filter]
        exact ⟨fun h ↦ ⟨⟨π 0, Fin.tail π⟩, by simpa using h, Fin.cons_self_tail π⟩,
          fun ⟨⟨_, _⟩, hab, heq⟩ ↦ heq ▸ hab⟩
      rw [hbij, Finset.card_map, Finset.card_sigma]
    have h2B_pos : (0 : ℝ) < (2 : ℝ) ^ B := by positivity
    have hcard_m : (Fintype.card (Fin m → Fin B → Bool) : ℝ) = ((2 : ℝ) ^ B) ^ m := by
      have hc : Fintype.card (Fin m → Fin B → Bool) = (2 ^ B) ^ m := by
        simp [Fintype.card_fin]
      exact_mod_cast hc
    have hcard_m1 : (Fintype.card (Fin (m + 1) → Fin B → Bool) : ℝ) =
        (2 : ℝ) ^ B * (Fintype.card (Fin m → Fin B → Bool) : ℝ) := by
      rw [hcard_m]
      have hc : Fintype.card (Fin (m + 1) → Fin B → Bool) = 2 ^ B * (2 ^ B) ^ m := by
        simp [Fintype.card_fin, pow_succ']
      exact_mod_cast hc
    have htail_r : (Tail0.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast card_single_mod_tail_le hn B
    have hfib_r : ∀ r₀ : Fin n, ((Fiber0 r₀).card : ℝ) ≤ (q : ℝ) :=
      fun r₀ ↦ by exact_mod_cast card_single_mod_fiber_le hn B r₀
    have hqn_le : (q : ℝ) * (n : ℝ) ≤ (2 : ℝ) ^ B := by
      have hnat : q * n ≤ 2 ^ B := Nat.div_mul_le_self (2 ^ B) n
      exact_mod_cast hnat
    have hn_pos_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hq_div_le : (q : ℝ) / (2 : ℝ) ^ B ≤ 1 / (n : ℝ) := by
      rw [div_le_div_iff₀ h2B_pos hn_pos_r, one_mul]
      exact hqn_le
    have hM_pos : (0 : ℝ) < (Fintype.card (Fin m → Fin B → Bool) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    have hsplit_r : ((Finset.univ.filter fun c : Fin (m + 1) → Fin B → Bool ↦
        decodeStepCoins hn (m + 1) B c ∈ Bad).card : ℝ) ≤
        (Tail0.card : ℝ) * (Fintype.card (Fin m → Fin B → Bool) : ℝ) +
          ∑ r₀ : Fin n, ((Fiber0 r₀).card : ℝ) * ((HitSlice r₀).card : ℝ) := by
      exact_mod_cast hsplit_card
    calc ((Finset.univ.filter fun c : Fin (m + 1) → Fin B → Bool ↦
            decodeStepCoins hn (m + 1) B c ∈ Bad).card : ℝ) /
          (Fintype.card (Fin (m + 1) → Fin B → Bool) : ℝ)
        ≤ ((Tail0.card : ℝ) * (Fintype.card (Fin m → Fin B → Bool) : ℝ) +
            ∑ r₀ : Fin n, ((Fiber0 r₀).card : ℝ) * ((HitSlice r₀).card : ℝ)) /
            ((2 : ℝ) ^ B * (Fintype.card (Fin m → Fin B → Bool) : ℝ)) := by
          rw [← hcard_m1]
          exact div_le_div_of_nonneg_right hsplit_r (Nat.cast_nonneg _)
      _ = (Tail0.card : ℝ) / (2 : ℝ) ^ B +
            ∑ r₀ : Fin n, (((Fiber0 r₀).card : ℝ) / (2 : ℝ) ^ B) *
              (((HitSlice r₀).card : ℝ) / (Fintype.card (Fin m → Fin B → Bool) : ℝ)) := by
          rw [add_div, mul_div_mul_right _ _ hM_pos.ne', Finset.sum_div]
          congr 1
          refine Finset.sum_congr rfl fun r₀ _ ↦ ?_
          field_simp [h2B_pos.ne', hM_pos.ne']
      _ ≤ (n : ℝ) / (2 : ℝ) ^ B +
            ∑ r₀ : Fin n, ((q : ℝ) / (2 : ℝ) ^ B) *
              (((BadSlice r₀).card : ℝ) / (Fintype.card (Fin m → Fin n) : ℝ) +
                ((m * n : ℕ) : ℝ) / (2 : ℝ) ^ B) := by
          refine add_le_add (div_le_div_of_nonneg_right htail_r h2B_pos.le)
            (Finset.sum_le_sum fun r₀ _ ↦ ?_)
          have hih := card_bad_decodeStepCoins_le hn m B (BadSlice r₀)
          exact mul_le_mul (div_le_div_of_nonneg_right (hfib_r r₀) h2B_pos.le) hih
            (by positivity) (by positivity)
      _ ≤ (n : ℝ) / (2 : ℝ) ^ B +
            ∑ r₀ : Fin n, ((1 / (n : ℝ)) *
              (((BadSlice r₀).card : ℝ) / (Fintype.card (Fin m → Fin n) : ℝ)) +
              ((q : ℝ) / (2 : ℝ) ^ B) * (((m * n : ℕ) : ℝ) / (2 : ℝ) ^ B)) := by
          refine add_le_add_right (Finset.sum_le_sum fun r₀ _ ↦ ?_) _
          rw [mul_add]
          exact add_le_add
            (mul_le_mul_of_nonneg_right hq_div_le (by positivity)) le_rfl
      _ ≤ (Bad.card : ℝ) / (Fintype.card (Fin (m + 1) → Fin n) : ℝ) +
            (((m + 1) * n : ℕ) : ℝ) / (2 : ℝ) ^ B := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]
          have hbs : (∑ r₀ : Fin n, ((BadSlice r₀).card : ℝ)) = (Bad.card : ℝ) := by
            exact_mod_cast hbad_sum
          have hcard_fn1 : (Fintype.card (Fin (m + 1) → Fin n) : ℝ) =
              (n : ℝ) * (Fintype.card (Fin m → Fin n) : ℝ) := by
            have hc : Fintype.card (Fin (m + 1) → Fin n) = n * Fintype.card (Fin m → Fin n) := by
              simp [Fintype.card_fin, pow_succ']
            exact_mod_cast hc
          have hsum_q : (∑ _r₀ : Fin n, ((q : ℝ) / (2 : ℝ) ^ B) *
              (((m * n : ℕ) : ℝ) / (2 : ℝ) ^ B)) ≤ ((m * n : ℕ) : ℝ) / (2 : ℝ) ^ B := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
            have hnq1 : (n : ℝ) * ((q : ℝ) / (2 : ℝ) ^ B) ≤ 1 := by
              rw [mul_div_assoc', div_le_one h2B_pos, mul_comm]; exact hqn_le
            exact mul_le_of_le_one_left (by positivity) hnq1
          rw [hbs, hcard_fn1]
          have hdiv_eq : 1 / (n : ℝ) * ((Bad.card : ℝ) / (Fintype.card (Fin m → Fin n) : ℝ)) =
              (Bad.card : ℝ) / ((n : ℝ) * (Fintype.card (Fin m → Fin n) : ℝ)) := by
            field_simp [hn_pos_r.ne']
          rw [hdiv_eq]
          have hcast_mn : (((m + 1) * n : ℕ) : ℝ) / (2 : ℝ) ^ B =
              (n : ℝ) / (2 : ℝ) ^ B + ((m * n : ℕ) : ℝ) / (2 : ℝ) ^ B := by
            push_cast; ring
          linarith

/-! ### Recursive Chain Coin Decoding and One-Hot Encoders -/

/-- Number of fair coin bits used to sample `ChainSpace L n` at `B` bits per coordinate. -/
def chainCoinCount : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | L + 1, n, B => subsampleNextLen n * B + chainCoinCount L (subsampleNextLen n) B

/-- Number of one-hot indicator wires encoding `ChainSpace L n`. -/
def chainOneHotCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | L + 1, n => subsampleNextLen n * n + chainOneHotCount L (subsampleNextLen n)

/-- Sum of moduli across all subsampling steps of `ChainSpace L n`. -/
def chainModulusSum : ℕ → ℕ → ℕ
  | 0, _ => 0
  | L + 1, n => subsampleNextLen n * n + chainModulusSum L (subsampleNextLen n)

/-- `subsampleNextLen n` never exceeds `n`. -/
lemma subsampleNextLen_le_self (n : ℕ) : subsampleNextLen n ≤ n := by
  rw [subsampleNextLen_def]; omega

/-- `chainCoinCount L n B ≤ L * n * B` for all `L, n, B`. -/
lemma chainCoinCount_le : (L n B : ℕ) → chainCoinCount L n B ≤ L * n * B
  | 0, _, _ => Nat.zero_le _
  | L + 1, n, B => by
    dsimp only [chainCoinCount]
    have hih := chainCoinCount_le L (subsampleNextLen n) B
    have hm := subsampleNextLen_le_self n
    calc subsampleNextLen n * B + chainCoinCount L (subsampleNextLen n) B
        ≤ n * B + L * subsampleNextLen n * B := add_le_add (Nat.mul_le_mul_right B hm) hih
      _ ≤ n * B + L * n * B :=
          Nat.add_le_add_left (Nat.mul_le_mul_right B (Nat.mul_le_mul_left L hm)) _
      _ = (L + 1) * n * B := by ring

/-- `chainModulusSum L n ≤ L * n ^ 2` and `chainOneHotCount L n = chainModulusSum L n`. -/
lemma chainModulusSum_le : (L n : ℕ) →
    chainOneHotCount L n = chainModulusSum L n ∧ chainModulusSum L n ≤ L * n ^ 2
  | 0, _ => ⟨rfl, Nat.zero_le _⟩
  | L + 1, n => by
    rcases chainModulusSum_le L (subsampleNextLen n) with ⟨heq, hle⟩
    dsimp only [chainOneHotCount, chainModulusSum]
    refine ⟨by rw [heq], ?_⟩
    have hm := subsampleNextLen_le_self n
    have hsq : (subsampleNextLen n) ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hm 2
    calc subsampleNextLen n * n + chainModulusSum L (subsampleNextLen n)
        ≤ n * n + L * (subsampleNextLen n) ^ 2 := add_le_add (Nat.mul_le_mul_right n hm) hle
      _ ≤ n * n + L * n ^ 2 := Nat.add_le_add_left (Nat.mul_le_mul_left L hsq) _
      _ = (L + 1) * n ^ 2 := by ring

/-- Decodes `m * B` fair coin bits into `Fin m → Fin n` whenever `n = 0 → m = 0`. -/
def decodeStepCoinsAny (n m B : ℕ) (hm0 : n = 0 → m = 0)
    (c : Fin m → Fin B → Bool) : Fin m → Fin n :=
  fun j ↦
    if hn : 1 ≤ n then
      ⟨hornerCoinVal B (c j) % n, Nat.mod_lt _ hn⟩
    else
      False.elim (Nat.not_lt_zero j.val ((hm0 (by omega)) ▸ j.isLt))

private lemma decodeStepCoinsAny_of_pos {n : ℕ} (hn : 1 ≤ n) (m B : ℕ) (hm0 : n = 0 → m = 0)
    (c : Fin m → Fin B → Bool) :
    decodeStepCoinsAny n m B hm0 c = decodeStepCoins hn m B c := by
  funext j; simp [decodeStepCoinsAny, hn, decodeStepCoins]

/-- Decodes `chainCoinCount L n B` fair coin bits into `ChainSpace L n`. -/
def decodeChainCoins : (L n B : ℕ) → (Fin (chainCoinCount L n B) → Bool) → ChainSpace L n
  | 0, _, _, _ => ()
  | L + 1, n, B, c =>
    (decodeStepCoinsAny n (subsampleNextLen n) B (fun h ↦ h ▸ subsampleNextLen_zero)
      (fun j b ↦ c (finSumFinEquiv (Sum.inl (finProdFinEquiv (j, b))))),
     decodeChainCoins L (subsampleNextLen n) B (fun u ↦ c (finSumFinEquiv (Sum.inr u))))

/-- Multi-output circuit computing the one-hot representation of `decodeChainCoins L n B`. -/
def chainCoinOneHotCircuit : (L n B : ℕ) →
    BooleanCircuit.MultiCircuit (Fin (chainCoinCount L n B)) (Fin (chainOneHotCount L n))
  | 0, _, _ => BooleanCircuit.MultiCircuit.constBool Fin.elim0
  | L + 1, n, B =>
    let m := subsampleNextLen n
    let stepCirc : BooleanCircuit.MultiCircuit (Fin (m * B)) (Fin (m * n)) :=
      (BooleanCircuit.MultiCircuit.finTuple fun j : Fin m ↦
        (modCoinCircuit n B).mapInput fun b : Fin B ↦ finProdFinEquiv (j, b)).mapOutput
        finProdFinEquiv.symm
    let restCirc := chainCoinOneHotCircuit L m B
    ((stepCirc.mapInput fun u ↦ finSumFinEquiv (Sum.inl u)).pair
      (restCirc.mapInput fun u ↦ finSumFinEquiv (Sum.inr u))).mapOutput finSumFinEquiv.symm

/-- `chainCoinOneHotCircuit L n B` has gate size at most $12 L B n^3$. -/
lemma size_chainCoinOneHotCircuit_le : (L n B : ℕ) →
    (chainCoinOneHotCircuit L n B).size ≤ 12 * L * B * n ^ 3
  | 0, _, _ => by
    dsimp only [chainCoinOneHotCircuit, chainCoinCount, chainOneHotCount]
    simp
  | L + 1, n, B => by
    dsimp only [chainCoinOneHotCircuit, chainCoinCount, chainOneHotCount]
    simp only [BooleanCircuit.MultiCircuit.size_mapOutput,
      BooleanCircuit.MultiCircuit.size_pair, BooleanCircuit.MultiCircuit.size_mapInput,
      BooleanCircuit.MultiCircuit.size_finTuple, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    have hmod := size_modCoinCircuit_le n B
    have hih := size_chainCoinOneHotCircuit_le L (subsampleNextLen n) B
    have hm := subsampleNextLen_le_self n
    have hm_cube : (subsampleNextLen n) ^ 3 ≤ n ^ 3 := Nat.pow_le_pow_left hm 3
    calc subsampleNextLen n * (modCoinCircuit n B).size +
          (chainCoinOneHotCircuit L (subsampleNextLen n) B).size
        ≤ subsampleNextLen n * (12 * B * n ^ 2) + 12 * L * B * (subsampleNextLen n) ^ 3 :=
          add_le_add (Nat.mul_le_mul_left _ hmod) hih
      _ ≤ n * (12 * B * n ^ 2) + 12 * L * B * n ^ 3 :=
          add_le_add (Nat.mul_le_mul_right _ hm) (Nat.mul_le_mul_left (12 * L * B) hm_cube)
      _ = 12 * (L + 1) * B * n ^ 3 := by ring

private def chainCoinsSplitEquiv (L n B : ℕ) :
    (Fin (chainCoinCount (L + 1) n B) → Bool) ≃
      (Fin (subsampleNextLen n) → Fin B → Bool) ×
        (Fin (chainCoinCount L (subsampleNextLen n) B) → Bool) where
  toFun c :=
    (fun j b ↦ c (finSumFinEquiv (Sum.inl (finProdFinEquiv (j, b)))),
     fun u ↦ c (finSumFinEquiv (Sum.inr u)))
  invFun p idx :=
    match finSumFinEquiv.symm idx with
    | Sum.inl jb => p.1 (finProdFinEquiv.symm jb).1 (finProdFinEquiv.symm jb).2
    | Sum.inr u => p.2 u
  left_inv c := by
    dsimp only [chainCoinCount] at c ⊢
    ext idx
    cases h : finSumFinEquiv.symm idx with
    | inl jb =>
      have hidx : finSumFinEquiv (Sum.inl jb) = idx := by
        rw [← h, finSumFinEquiv.apply_symm_apply]
      simp only [Prod.mk.eta, finProdFinEquiv.apply_symm_apply, hidx]
    | inr u =>
      have hidx : finSumFinEquiv (Sum.inr u) = idx := by
        rw [← h, finSumFinEquiv.apply_symm_apply]
      simp only [hidx]
  right_inv := fun ⟨p1, p2⟩ ↦ by
    apply Prod.ext
    · ext j b; simp
    · ext u; simp

private lemma card_chainSpace_zero_len : (L : ℕ) → Fintype.card (ChainSpace L 0) = 1
  | 0 => by simp [ChainSpace]
  | L + 1 => by
    have hm0 : subsampleNextLen 0 = 0 := by rw [subsampleNextLen_def]
    change Fintype.card ((Fin (subsampleNextLen 0) → Fin 0) ×
      ChainSpace L (subsampleNextLen 0)) = 1
    rw [Fintype.card_prod, hm0, card_chainSpace_zero_len L]
    simp

private lemma card_bad_decodeChainCoins_zero_len (L B : ℕ) (Bad : Finset (ChainSpace L 0)) :
    ((Finset.univ.filter fun c : Fin (chainCoinCount L 0 B) → Bool ↦
        decodeChainCoins L 0 B c ∈ Bad).card : ℝ) /
      (Fintype.card (Fin (chainCoinCount L 0 B) → Bool) : ℝ) ≤
      (Bad.card : ℝ) / (Fintype.card (ChainSpace L 0) : ℝ) +
        (chainModulusSum L 0 : ℝ) / (2 : ℝ) ^ B := by
  by_cases hemp : Bad = ∅
  · subst hemp
    have hfilt : (Finset.univ.filter
        fun c : Fin (chainCoinCount L 0 B) → Bool ↦
          decodeChainCoins L 0 B c ∈ (∅ : Finset (ChainSpace L 0))) = ∅ := by
      classical
      exact Finset.filter_false_of_mem (fun _ _ ↦ Finset.notMem_empty _)
    rw [hfilt, Finset.card_empty, Nat.cast_zero, zero_div]
    positivity
  · rcases Finset.nonempty_iff_ne_empty.mpr hemp with ⟨x₀, hx₀⟩
    have hc0 := card_chainSpace_zero_len L
    have hbad1 : Bad.card = 1 := by
      have hle : Bad.card ≤ 1 := (Finset.card_le_univ Bad).trans_eq hc0
      have hge : 1 ≤ Bad.card := Finset.one_le_card.mpr ⟨x₀, hx₀⟩
      omega
    rw [hbad1, hc0, Nat.cast_one, div_one]
    have hle1 : ((Finset.univ.filter
        fun c : Fin (chainCoinCount L 0 B) → Bool ↦
          decodeChainCoins L 0 B c ∈ Bad).card : ℝ) /
        (Fintype.card (Fin (chainCoinCount L 0 B) → Bool) : ℝ) ≤ 1 :=
      (div_le_one (Nat.cast_pos.mpr Fintype.card_pos)).mpr
        (by exact_mod_cast Finset.card_le_univ _)
    have hnn : (0 : ℝ) ≤ (chainModulusSum L 0 : ℝ) / (2 : ℝ) ^ B := by positivity
    linarith

private lemma card_hit_decodeChainCoins_eq {L n B : ℕ} (hn1 : 1 ≤ n)
    (Bad : Finset (ChainSpace (L + 1) n)) :
    (Finset.univ.filter fun c : Fin (chainCoinCount (L + 1) n B) → Bool ↦
      decodeChainCoins (L + 1) n B c ∈ Bad).card =
    ∑ cs : Fin (subsampleNextLen n) → Fin B → Bool,
      (Finset.univ.filter
        fun cr : Fin (chainCoinCount L (subsampleNextLen n) B) → Bool ↦
          (decodeStepCoins hn1 (subsampleNextLen n) B cs,
           decodeChainCoins L (subsampleNextLen n) B cr) ∈ Bad).card := by
  classical
  let eqCoins := chainCoinsSplitEquiv L n B
  let HitRest (π : Fin (subsampleNextLen n) → Fin n) :
      Finset (Fin (chainCoinCount L (subsampleNextLen n) B) → Bool) :=
    Finset.univ.filter fun cr ↦ (π, decodeChainCoins L (subsampleNextLen n) B cr) ∈ Bad
  have h1_eq : (Finset.univ.filter
      fun c : Fin (chainCoinCount (L + 1) n B) → Bool ↦
        decodeChainCoins (L + 1) n B c ∈ Bad) =
      Finset.univ.filter (fun c ↦ decodeChainCoins (L + 1) n B c ∈ Bad) :=
    Finset.filter_congr fun _ _ ↦ Iff.rfl
  have h2_eq : ∀ cs : Fin (subsampleNextLen n) → Fin B → Bool,
      (Finset.univ.filter
        fun cr : Fin (chainCoinCount L (subsampleNextLen n) B) → Bool ↦
          (decodeStepCoins hn1 (subsampleNextLen n) B cs,
           decodeChainCoins L (subsampleNextLen n) B cr) ∈ Bad) =
      HitRest (decodeStepCoins hn1 (subsampleNextLen n) B cs) :=
    fun _ ↦ Finset.filter_congr fun _ _ ↦ Iff.rfl
  rw [h1_eq, Finset.sum_congr rfl fun cs _ ↦ congrArg Finset.card (h2_eq cs), ← Finset.card_sigma]
  refine Finset.card_bij (fun c _ ↦ ⟨(eqCoins c).1, (eqCoins c).2⟩) ?_ ?_ ?_
  · intro c hc
    have hmBad := (Finset.mem_filter.mp hc).2
    dsimp only [decodeChainCoins] at hmBad
    rw [decodeStepCoinsAny_of_pos hn1] at hmBad
    exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmBad⟩⟩
  · intro c₁ _ c₂ _ h
    rcases Sigma.mk.inj h with ⟨h1, h2⟩
    exact eqCoins.injective (Prod.ext h1 (eq_of_heq h2))
  · intro ⟨cs, cr⟩ hscr
    have hcr := (Finset.mem_filter.mp (Finset.mem_sigma.mp hscr).2).2
    refine ⟨eqCoins.symm (cs, cr), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · have happly := eqCoins.right_inv (cs, cr)
      have h1 : (fun j b ↦ eqCoins.symm (cs, cr)
          (finSumFinEquiv (Sum.inl (finProdFinEquiv (j, b))))) = cs :=
        congrArg Prod.fst happly
      have h2 : (fun u ↦ eqCoins.symm (cs, cr) (finSumFinEquiv (Sum.inr u))) = cr :=
        congrArg Prod.snd happly
      dsimp only [decodeChainCoins]
      rw [h1, h2, decodeStepCoinsAny_of_pos hn1]
      exact hcr
    · have happly := eqCoins.right_inv (cs, cr)
      exact Sigma.ext (congrArg Prod.fst happly) (heq_of_eq (congrArg Prod.snd happly))

private lemma card_filter_congr_inst {α : Type*} (s : Finset α) (p : α → Prop)
    {inst₁ inst₂ : DecidablePred p} :
    (@Finset.filter α p inst₁ s).card = (@Finset.filter α p inst₂ s).card := by
  congr 1
  ext x
  simp only [@Finset.mem_filter _ _ inst₁, @Finset.mem_filter _ _ inst₂]

private lemma sum_card_slice_eq {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (Bad : Finset (α × β)) :
    (∑ a : α, (Finset.univ.filter fun b : β ↦ (a, b) ∈ Bad).card) = Bad.card := by
  rw [← Finset.card_sigma]
  refine Finset.card_bij (fun p _ ↦ (p.1, p.2)) ?_ ?_ ?_
  · intro p hp
    exact (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2
  · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
    rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl
  · intro ⟨a, b⟩ hab
    exact ⟨⟨a, b⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ a,
      Finset.mem_filter.mpr ⟨Finset.mem_univ b, hab⟩⟩, rfl⟩

private lemma sum_card_hitFirst_decodeChainCoins_eq {L n : ℕ} (hn1 : 1 ≤ n) (B : ℕ)
    (Bad : Finset (ChainSpace (L + 1) n)) :
    (∑ cs : Fin (subsampleNextLen n) → Fin B → Bool,
      (Finset.univ.filter
        fun cr : Fin (chainCoinCount L (subsampleNextLen n) B) → Bool ↦
          (decodeStepCoins hn1 (subsampleNextLen n) B cs,
           decodeChainCoins L (subsampleNextLen n) B cr) ∈ Bad).card) =
    ∑ cr : Fin (chainCoinCount L (subsampleNextLen n) B) → Bool,
      (Finset.univ.filter
        fun cs : Fin (subsampleNextLen n) → Fin B → Bool ↦
          (decodeStepCoins hn1 (subsampleNextLen n) B cs,
           decodeChainCoins L (subsampleNextLen n) B cr) ∈ Bad).card := by
  classical
  have hl : ∀ cs : Fin (subsampleNextLen n) → Fin B → Bool,
      (Finset.univ.filter
        fun cr : Fin (chainCoinCount L (subsampleNextLen n) B) → Bool ↦
          (decodeStepCoins hn1 (subsampleNextLen n) B cs,
           decodeChainCoins L (subsampleNextLen n) B cr) ∈ Bad) =
      Finset.univ.filter (fun cr ↦
        (decodeStepCoins hn1 (subsampleNextLen n) B cs,
         decodeChainCoins L (subsampleNextLen n) B cr) ∈ Bad) :=
    fun _ ↦ Finset.filter_congr fun _ _ ↦ Iff.rfl
  have hr : ∀ cr : Fin (chainCoinCount L (subsampleNextLen n) B) → Bool,
      (Finset.univ.filter
        fun cs : Fin (subsampleNextLen n) → Fin B → Bool ↦
          (decodeStepCoins hn1 (subsampleNextLen n) B cs,
           decodeChainCoins L (subsampleNextLen n) B cr) ∈ Bad) =
      Finset.univ.filter (fun cs ↦
        (decodeStepCoins hn1 (subsampleNextLen n) B cs,
         decodeChainCoins L (subsampleNextLen n) B cr) ∈ Bad) :=
    fun _ ↦ Finset.filter_congr fun _ _ ↦ Iff.rfl
  rw [Finset.sum_congr rfl fun cs _ ↦ congrArg Finset.card (hl cs),
    Finset.sum_congr rfl fun cr _ ↦ congrArg Finset.card (hr cr)]
  simp only [Finset.card_filter]
  exact Finset.sum_comm

/-- Uniform-core probability distortion bound for `decodeChainCoins`. -/
lemma card_bad_decodeChainCoins_le :
    (L n B : ℕ) → (Bad : Finset (ChainSpace L n)) →
    ((Finset.univ.filter fun c : Fin (chainCoinCount L n B) → Bool ↦
        decodeChainCoins L n B c ∈ Bad).card : ℝ) /
      (Fintype.card (Fin (chainCoinCount L n B) → Bool) : ℝ) ≤
      (Bad.card : ℝ) / (Fintype.card (ChainSpace L n) : ℝ) +
        (chainModulusSum L n : ℝ) / (2 : ℝ) ^ B
  | 0, n, B, Bad => by
    simp only [chainModulusSum, Nat.cast_zero, zero_div, add_zero]
    by_cases hemp : Bad = ∅
    · subst hemp; simp
    · rcases Finset.nonempty_iff_ne_empty.mpr hemp with ⟨x₀, hx₀⟩
      have hbad1 : Bad.card = 1 := by
        have hle : Bad.card ≤ 1 := (Finset.card_le_univ Bad).trans_eq (card_chainSpace_zero_depth n)
        have hge : 1 ≤ Bad.card := Finset.one_le_card.mpr ⟨x₀, hx₀⟩
        omega
      rw [hbad1, card_chainSpace_zero_depth n, Nat.cast_one, div_one]
      exact (div_le_one (Nat.cast_pos.mpr Fintype.card_pos)).mpr
        (by exact_mod_cast Finset.card_le_univ _)
  | L + 1, n, B, Bad => by
    by_cases hn0 : n = 0
    · subst hn0; exact card_bad_decodeChainCoins_zero_len (L + 1) B Bad
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
      have hcard_eq := card_hit_decodeChainCoins_eq hn1 (B := B) Bad
      classical
      let eqCoins := chainCoinsSplitEquiv L n B
      let BadSlice (π : Fin (subsampleNextLen n) → Fin n) :
          Finset (ChainSpace L (subsampleNextLen n)) :=
        Finset.univ.filter fun rest ↦ (π, rest) ∈ Bad
      let HitRest (π : Fin (subsampleNextLen n) → Fin n) :
          Finset (Fin (chainCoinCount L (subsampleNextLen n) B) → Bool) :=
        Finset.univ.filter fun cr ↦ decodeChainCoins L (subsampleNextLen n) B cr ∈ BadSlice π
      let BadFirst (ω₂ : ChainSpace L (subsampleNextLen n)) :
          Finset (Fin (subsampleNextLen n) → Fin n) :=
        Finset.univ.filter fun π ↦ (π, ω₂) ∈ Bad
      let HitFirst (ω₂ : ChainSpace L (subsampleNextLen n)) :
          Finset (Fin (subsampleNextLen n) → Fin B → Bool) :=
        Finset.univ.filter fun cs ↦ decodeStepCoins hn1 (subsampleNextLen n) B cs ∈ BadFirst ω₂
      have hswap :
          (∑ cs : Fin (subsampleNextLen n) → Fin B → Bool,
            (Finset.univ.filter
              fun cr : Fin (chainCoinCount L (subsampleNextLen n) B) → Bool ↦
                (decodeStepCoins hn1 (subsampleNextLen n) B cs,
                 decodeChainCoins L (subsampleNextLen n) B cr) ∈ Bad).card) =
          ∑ cr : Fin (chainCoinCount L (subsampleNextLen n) B) → Bool,
            (HitFirst (decodeChainCoins L (subsampleNextLen n) B cr)).card := by
        refine (sum_card_hitFirst_decodeChainCoins_eq hn1 B Bad).trans
          (Finset.sum_congr rfl fun cr _ ↦ congrArg Finset.card ?_)
        ext cs; simp [HitFirst, BadFirst]
      have hcard_prod_c : (Fintype.card (Fin (chainCoinCount (L + 1) n B) → Bool) : ℝ) =
          (Fintype.card (Fin (subsampleNextLen n) → Fin B → Bool) : ℝ) *
            (Fintype.card (Fin (chainCoinCount L (subsampleNextLen n) B) → Bool) : ℝ) := by
        have hc := Fintype.card_congr eqCoins
        rw [Fintype.card_prod] at hc
        exact_mod_cast hc
      have hC2_pos :
          (0 : ℝ) < (Fintype.card (Fin (chainCoinCount L (subsampleNextLen n) B) → Bool) : ℝ) :=
        Nat.cast_pos.mpr Fintype.card_pos
      refine le_of_eq_of_le
        (b := (∑ cr : Fin (chainCoinCount L (subsampleNextLen n) B) → Bool,
          ((HitFirst (decodeChainCoins L (subsampleNextLen n) B cr)).card : ℝ) /
            (Fintype.card (Fin (subsampleNextLen n) → Fin B → Bool) : ℝ)) /
          (Fintype.card (Fin (chainCoinCount L (subsampleNextLen n) B) → Bool) : ℝ))
        (by
          refine (congrArg (fun x : ℕ ↦
              (x : ℝ) / (Fintype.card (Fin (chainCoinCount (L + 1) n B) → Bool) : ℝ))
              ((card_filter_congr_inst Finset.univ _).trans (hcard_eq.trans hswap))).trans ?_
          rw [Nat.cast_sum, hcard_prod_c, ← div_div, Finset.sum_div]) ?_
      have hstep_each : ∀ cr : Fin (chainCoinCount L (subsampleNextLen n) B) → Bool,
          ((HitFirst (decodeChainCoins L (subsampleNextLen n) B cr)).card : ℝ) /
            (Fintype.card (Fin (subsampleNextLen n) → Fin B → Bool) : ℝ) ≤
          ((BadFirst (decodeChainCoins L (subsampleNextLen n) B cr)).card : ℝ) /
            (Fintype.card (Fin (subsampleNextLen n) → Fin n) : ℝ) +
            ((subsampleNextLen n * n : ℕ) : ℝ) / (2 : ℝ) ^ B :=
        fun cr ↦ card_bad_decodeStepCoins_le hn1 (subsampleNextLen n) B
          (BadFirst (decodeChainCoins L (subsampleNextLen n) B cr))
      have hsum1 :
          (∑ cr : Fin (chainCoinCount L (subsampleNextLen n) B) → Bool,
            ((HitFirst (decodeChainCoins L (subsampleNextLen n) B cr)).card : ℝ) /
              (Fintype.card (Fin (subsampleNextLen n) → Fin B → Bool) : ℝ)) /
            (Fintype.card (Fin (chainCoinCount L (subsampleNextLen n) B) → Bool) : ℝ) ≤
          (∑ cr : Fin (chainCoinCount L (subsampleNextLen n) B) → Bool,
            ((BadFirst (decodeChainCoins L (subsampleNextLen n) B cr)).card : ℝ)) /
            ((Fintype.card (Fin (subsampleNextLen n) → Fin n) : ℝ) *
              (Fintype.card (Fin (chainCoinCount L (subsampleNextLen n) B) → Bool) : ℝ)) +
            ((subsampleNextLen n * n : ℕ) : ℝ) / (2 : ℝ) ^ B := by
        calc _ ≤ (∑ cr : Fin (chainCoinCount L (subsampleNextLen n) B) → Bool,
                (((BadFirst (decodeChainCoins L (subsampleNextLen n) B cr)).card : ℝ) /
                  (Fintype.card (Fin (subsampleNextLen n) → Fin n) : ℝ) +
                  ((subsampleNextLen n * n : ℕ) : ℝ) / (2 : ℝ) ^ B)) /
                (Fintype.card (Fin (chainCoinCount L (subsampleNextLen n) B) → Bool) : ℝ) :=
              div_le_div_of_nonneg_right (Finset.sum_le_sum fun cr _ ↦ hstep_each cr) hC2_pos.le
          _ = _ := by
              rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
                nsmul_eq_mul, add_div, div_div, mul_div_cancel_left₀ _ hC2_pos.ne']
      have hswap2 : (∑ cr : Fin (chainCoinCount L (subsampleNextLen n) B) → Bool,
            ((BadFirst (decodeChainCoins L (subsampleNextLen n) B cr)).card : ℝ)) =
          ∑ π : Fin (subsampleNextLen n) → Fin n, ((HitRest π).card : ℝ) := by
        have hnat : (∑ cr : Fin (chainCoinCount L (subsampleNextLen n) B) → Bool,
              (BadFirst (decodeChainCoins L (subsampleNextLen n) B cr)).card) =
            ∑ π : Fin (subsampleNextLen n) → Fin n, (HitRest π).card := by
          simp only [BadFirst, HitRest, BadSlice, Finset.card_filter, Finset.mem_filter,
            Finset.mem_univ, true_and]
          exact Finset.sum_comm
        exact_mod_cast hnat
      have hih_each : ∀ π : Fin (subsampleNextLen n) → Fin n,
          ((HitRest π).card : ℝ) /
            (Fintype.card (Fin (chainCoinCount L (subsampleNextLen n) B) → Bool) : ℝ) ≤
            ((BadSlice π).card : ℝ) / (Fintype.card (ChainSpace L (subsampleNextLen n)) : ℝ) +
              (chainModulusSum L (subsampleNextLen n) : ℝ) / (2 : ℝ) ^ B := by
        intro π
        have heq_f : HitRest π = (Finset.univ.filter
            fun cr : Fin (chainCoinCount L (subsampleNextLen n) B) → Bool ↦
              decodeChainCoins L (subsampleNextLen n) B cr ∈ BadSlice π) :=
          Finset.filter_congr fun _ _ ↦ Iff.rfl
        rw [heq_f]
        exact card_bad_decodeChainCoins_le L (subsampleNextLen n) B (BadSlice π)
      have hF1_pos : (0 : ℝ) < (Fintype.card (Fin (subsampleNextLen n) → Fin n) : ℝ) :=
        Nat.cast_pos.mpr (by rw [Fintype.card_fun, Fintype.card_fin]; exact Nat.pow_pos hn1)
      have hbad_tot :
          (∑ π : Fin (subsampleNextLen n) → Fin n, ((BadSlice π).card : ℝ)) = (Bad.card : ℝ) := by
        exact_mod_cast sum_card_slice_eq Bad
      refine hsum1.trans ?_
      rw [hswap2, show (∑ π : Fin (subsampleNextLen n) → Fin n, ((HitRest π).card : ℝ)) /
          ((Fintype.card (Fin (subsampleNextLen n) → Fin n) : ℝ) *
            (Fintype.card (Fin (chainCoinCount L (subsampleNextLen n) B) → Bool) : ℝ)) =
        (∑ π : Fin (subsampleNextLen n) → Fin n, ((HitRest π).card : ℝ) /
            (Fintype.card (Fin (chainCoinCount L (subsampleNextLen n) B) → Bool) : ℝ)) /
          (Fintype.card (Fin (subsampleNextLen n) → Fin n) : ℝ) by
        rw [← Finset.sum_div, div_div, mul_comm]]
      calc (∑ π : Fin (subsampleNextLen n) → Fin n, ((HitRest π).card : ℝ) /
              (Fintype.card (Fin (chainCoinCount L (subsampleNextLen n) B) → Bool) : ℝ)) /
            (Fintype.card (Fin (subsampleNextLen n) → Fin n) : ℝ) +
            ((subsampleNextLen n * n : ℕ) : ℝ) / (2 : ℝ) ^ B
          ≤ (∑ π : Fin (subsampleNextLen n) → Fin n,
              (((BadSlice π).card : ℝ) / (Fintype.card (ChainSpace L (subsampleNextLen n)) : ℝ) +
                (chainModulusSum L (subsampleNextLen n) : ℝ) / (2 : ℝ) ^ B)) /
            (Fintype.card (Fin (subsampleNextLen n) → Fin n) : ℝ) +
            ((subsampleNextLen n * n : ℕ) : ℝ) / (2 : ℝ) ^ B :=
            add_le_add (div_le_div_of_nonneg_right
              (Finset.sum_le_sum fun π _ ↦ hih_each π) hF1_pos.le) le_rfl
        _ = (Bad.card : ℝ) / (Fintype.card (ChainSpace (L + 1) n) : ℝ) +
              (chainModulusSum (L + 1) n : ℝ) / (2 : ℝ) ^ B := by
            rw [Finset.sum_add_distrib, ← Finset.sum_div, hbad_tot, Finset.sum_const,
              Finset.card_univ, nsmul_eq_mul, add_div, div_div,
              mul_div_cancel_left₀ _ hF1_pos.ne']
            have hcard_ch : (Fintype.card (ChainSpace (L + 1) n) : ℝ) =
                (Fintype.card (Fin (subsampleNextLen n) → Fin n) : ℝ) *
                  (Fintype.card (ChainSpace L (subsampleNextLen n)) : ℝ) := by
              exact_mod_cast Fintype.card_prod
                (Fin (subsampleNextLen n) → Fin n) (ChainSpace L (subsampleNextLen n))
            rw [hcard_ch, mul_comm (Fintype.card (ChainSpace L (subsampleNextLen n)) : ℝ),
              chainModulusSum]
            push_cast
            ring

/-- Predicate stating that `oneHot : Fin (chainOneHotCount L n) → Bool` is the valid one-hot
encoding of `ω : ChainSpace L n`. -/
def IsChainOneHot : (L n : ℕ) → ChainSpace L n → (Fin (chainOneHotCount L n) → Bool) → Prop
  | 0, _, _, _ => True
  | L + 1, n, ω, e =>
    let m := subsampleNextLen n
    (∀ (j : Fin m) (i : Fin n),
      e (finSumFinEquiv (Sum.inl (finProdFinEquiv (j, i)))) = decide (ω.1 j = i)) ∧
    IsChainOneHot L m ω.2 (fun u ↦ e (finSumFinEquiv (Sum.inr u)))

/-- `chainCoinOneHotCircuit L n B` outputs a valid one-hot encoding of `decodeChainCoins L n B`. -/
lemma isChainOneHot_chainCoinOneHotCircuit :
    (L n B : ℕ) → (c : Fin (chainCoinCount L n B) → Bool) →
    IsChainOneHot L n (decodeChainCoins L n B c) ((chainCoinOneHotCircuit L n B).eval c)
  | 0, _, _, _ => trivial
  | L + 1, n, B, c => by
    dsimp only [IsChainOneHot, chainCoinOneHotCircuit, chainCoinCount, chainOneHotCount,
      decodeChainCoins] at c ⊢
    constructor
    · intro j i
      by_cases hn0 : n = 0
      · subst hn0; exact Fin.elim0 i
      · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
        rw [decodeStepCoinsAny_of_pos hn1]
        simp only [BooleanCircuit.MultiCircuit.eval_mapOutput, finSumFinEquiv.symm_apply_apply,
          BooleanCircuit.MultiCircuit.eval_pair, Sum.elim_inl,
          BooleanCircuit.MultiCircuit.eval_mapInput, BooleanCircuit.MultiCircuit.eval_finTuple,
          finProdFinEquiv.symm_apply_apply]
        rw [eval_modCoinCircuit hn1, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
        dsimp only [decodeStepCoins]
        exact ⟨fun h ↦ Fin.ext h, fun h ↦ congrArg Fin.val h⟩
    · simp only [BooleanCircuit.MultiCircuit.eval_mapOutput, finSumFinEquiv.symm_apply_apply,
        BooleanCircuit.MultiCircuit.eval_pair, Sum.elim_inr,
        BooleanCircuit.MultiCircuit.eval_mapInput]
      exact isChainOneHot_chainCoinOneHotCircuit L (subsampleNextLen n) B _

end Computability
