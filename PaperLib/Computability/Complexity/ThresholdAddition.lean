module

public import PaperLib.Computability.Circuit.ThresholdCircuit

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Constant-Depth Polynomial-Size Threshold Circuits for Iterated Addition

Little-endian unsigned and signed-magnitude bit-vector encodings (`bitVecToNat`, `natToBitVec`,
`bitVecToInt`, `signedInput`), constant-depth carry-lookahead binary addition (`addTwoCircuit`),
lexicographic magnitude comparison (`leCircuit`), absolute difference (`subMagCircuit`), signed
binary addition (`intAddTwoSignCircuit`, `intAddTwoMagCircuit`), unary-duplication block
summation (`blockSumCircuit`), constant-fan-in folded addition (`addConstManyCircuit`), and
uniform constant-depth polynomial-size (`TC0`-style) iterated addition for polynomial counts of
polynomial-width unsigned and signed integers (`Computability.exists_tc0_iteratedAdd`,
`Computability.exists_tc0_intIteratedAdd`), under standard Lean axioms.
-/

public section

namespace BooleanCircuit

/-! ### 1. Little-endian unsigned and signed bit-vector encodings -/

section BitVectorEncodings

/-- Little-endian natural number value of a `w`-bit Boolean vector `bs : Fin w → Bool`. -/
def bitVecToNat {w : ℕ} (bs : Fin w → Bool) : ℕ :=
  ∑ k : Fin w, (bs k).toNat * 2 ^ k.val

/-- Definitional unfolding of `bitVecToNat`. -/
theorem bitVecToNat_def {w : ℕ} (bs : Fin w → Bool) :
    bitVecToNat bs = ∑ k : Fin w, (bs k).toNat * 2 ^ k.val := by rfl

/-- The empty `0`-bit vector evaluates to `0`. -/
@[simp, grind =] theorem bitVecToNat_zero (bs : Fin 0 → Bool) : bitVecToNat bs = 0 := by
  simp [bitVecToNat_def]

/-- Inductive little-endian recurrence for `bitVecToNat` on `w + 1` bits. -/
@[simp, grind =] theorem bitVecToNat_succ {w : ℕ} (bs : Fin (w + 1) → Bool) :
    bitVecToNat bs = (bs 0).toNat + 2 * bitVecToNat (fun k : Fin w ↦ bs k.succ) := by
  rw [bitVecToNat_def, bitVecToNat_def, Fin.sum_univ_succ, Finset.mul_sum]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ']
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- The all-`false` bit vector evaluates to `0`. -/
@[simp, grind =] theorem bitVecToNat_const_false (w : ℕ) :
    bitVecToNat (fun _ : Fin w ↦ false) = 0 := by simp [bitVecToNat_def]

/-- Zero-extending a `w`-bit vector to `W ≥ w` bits preserves `bitVecToNat`. -/
theorem bitVecToNat_zeroExtend {w W : ℕ} (hw : w ≤ W) (bs : Fin w → Bool) :
    bitVecToNat (fun k : Fin W ↦ if hk : k.val < w then bs ⟨k.val, hk⟩ else false) =
      bitVecToNat bs := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hw
  rw [bitVecToNat_def, bitVecToNat_def, Fin.sum_univ_add,
    add_eq_left.mpr (Finset.sum_eq_zero fun j _ ↦ by simp [show ¬ (w + j.val < w) by omega])]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [i.isLt]

/-- Every `w`-bit vector represents a natural number strictly less than `2 ^ w`. -/
theorem bitVecToNat_lt_two_pow {w : ℕ} (bs : Fin w → Bool) : bitVecToNat bs < 2 ^ w := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [bitVecToNat_succ, pow_succ']; have := ih (fun k : Fin w ↦ bs k.succ)
    cases bs 0 <;> simp <;> omega

/-- Little-endian `w`-bit encoding of `m : ℕ` taking its low `w` bits `m.testBit k.val`. -/
def natToBitVec (w m : ℕ) : Fin w → Bool := fun k ↦ m.testBit k.val

/-- Definitional unfolding of `natToBitVec`. -/
theorem natToBitVec_def (w m : ℕ) : natToBitVec w m = fun k : Fin w ↦ m.testBit k.val := by rfl

/-- Coordinate projection of `natToBitVec`. -/
@[simp, grind =] theorem natToBitVec_apply (w m : ℕ) (k : Fin w) :
    natToBitVec w m k = m.testBit k.val := by rfl

/-- Encoding `bitVecToNat bs` back to `w` bits recovers `bs`. -/
@[simp, grind =] theorem natToBitVec_bitVecToNat {w : ℕ} (bs : Fin w → Bool) :
    natToBitVec w (bitVecToNat bs) = bs := by
  ext k; induction w with
  | zero => exact k.elim0
  | succ w ih =>
    refine Fin.cases ?_ (fun j ↦ ?_) k
    · rw [natToBitVec_apply, Fin.val_zero, Nat.testBit_zero, bitVecToNat_succ]
      cases bs 0 <;> simp
    · rw [natToBitVec_apply, Fin.val_succ, Nat.testBit_succ, bitVecToNat_succ]
      have hdiv : ((bs 0).toNat + 2 * bitVecToNat (fun r : Fin w ↦ bs r.succ)) / 2 =
          bitVecToNat (fun r : Fin w ↦ bs r.succ) := by cases bs 0 <;> simp; omega
      rw [hdiv]; exact ih (fun r : Fin w ↦ bs r.succ) j

/-- Decoding `natToBitVec w m` evaluates to `m % 2 ^ w`. -/
theorem bitVecToNat_natToBitVec (w m : ℕ) : bitVecToNat (natToBitVec w m) = m % 2 ^ w := by
  induction w generalizing m with
  | zero => simp [Nat.mod_one]
  | succ w ih =>
    rw [bitVecToNat_succ, natToBitVec_apply, Fin.val_zero, Nat.testBit_zero]
    have hs : (fun k : Fin w ↦ natToBitVec (w + 1) m k.succ) = natToBitVec w (m / 2) := by
      ext k; simp [Nat.testBit_succ]
    rw [hs, ih (m / 2), pow_succ']
    have hdiv : m % (2 * 2 ^ w) = m % 2 + 2 * ((m / 2) % 2 ^ w) := by
      have hm := Nat.div_add_mod m 2; have hq := Nat.div_add_mod (m / 2) (2 ^ w)
      have hlt : m % 2 + 2 * ((m / 2) % 2 ^ w) < 2 * 2 ^ w := by
        have := Nat.mod_lt m (by decide : 0 < 2)
        have := Nat.mod_lt (m / 2) (Nat.two_pow_pos w); omega
      conv_lhs =>
        rw [show m = 2 * 2 ^ w * ((m / 2) / 2 ^ w) + (m % 2 + 2 * ((m / 2) % 2 ^ w)) by linarith,
          Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [h] <;> omega

/-- Decoding `natToBitVec w m` recovers `m` whenever `m < 2 ^ w`. -/
@[simp, grind =] theorem bitVecToNat_natToBitVec_of_lt {w m : ℕ} (hm : m < 2 ^ w) :
    bitVecToNat (natToBitVec w m) = m :=
  (bitVecToNat_natToBitVec w m).trans (Nat.mod_eq_of_lt hm)

/-- Two `w`-bit vectors represent the same natural number if and only if they are equal. -/
theorem bitVecToNat_eq_iff {w : ℕ} {a b : Fin w → Bool} :
    bitVecToNat a = bitVecToNat b ↔ a = b :=
  ⟨fun h ↦ by simpa using congrArg (natToBitVec w) h, fun h ↦ h ▸ rfl⟩

/-- Decomposition of a `(B * b)`-bit vector into `B` contiguous `b`-bit blocks. -/
theorem bitVecToNat_eq_sum_blocks (B b : ℕ) (bs : Fin (B * b) → Bool) :
    bitVecToNat bs = ∑ q : Fin B, bitVecToNat (fun r : Fin b ↦
      bs ⟨q.val * b + r.val, by nlinarith [q.isLt, r.isLt]⟩) * 2 ^ (q.val * b) := by
  induction B with
  | zero => rw [bitVecToNat_def]; simp
  | succ B ih =>
    have hmul : (B + 1) * b = B * b + b := Nat.succ_mul B b
    let bs' : Fin (B * b + b) → Bool := fun k ↦ bs (Fin.cast hmul.symm k)
    let e : Fin ((B + 1) * b) ≃ Fin (B * b + b) :=
      ⟨Fin.cast hmul, Fin.cast hmul.symm, fun _ ↦ rfl, fun _ ↦ rfl⟩
    have hsplit : bitVecToNat bs = bitVecToNat bs' := by
      rw [bitVecToNat_def, bitVecToNat_def]
      exact Fintype.sum_equiv e _ _ fun k ↦ by simp [bs', e]
    rw [hsplit, bitVecToNat_def, Fin.sum_univ_add, Fin.sum_univ_castSucc]
    have hL : (∑ i : Fin (B * b), (bs' (i.castAdd b)).toNat * 2 ^ (i.castAdd b).val) =
        ∑ q : Fin B, bitVecToNat (fun r : Fin b ↦ bs ⟨q.castSucc.val * b + r.val,
          by nlinarith [q.castSucc.isLt, r.isLt]⟩) * 2 ^ (q.castSucc.val * b) := by
      simpa [bs', bitVecToNat_def] using ih (fun i : Fin (B * b) ↦ bs' (i.castAdd b))
    rw [hL]; congr 1; rw [bitVecToNat_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hix : Fin.cast hmul.symm (Fin.natAdd (B * b) r) =
        ⟨(Fin.last B).val * b + r.val, by nlinarith [(Fin.last B).isLt, r.isLt]⟩ :=
      Fin.ext (by simp)
    simp only [bs', hix, Fin.val_natAdd, Fin.val_last, pow_add]; ring

/-- Zero-padded block decomposition of a `w`-bit vector into `B` blocks of width `b` when
`w ≤ B * b`. -/
theorem bitVecToNat_eq_sum_blocks_pad {w B b : ℕ} (hw : w ≤ B * b) (bs : Fin w → Bool) :
    bitVecToNat bs = ∑ q : Fin B, bitVecToNat (fun r : Fin b ↦
      if h : q.val * b + r.val < w then bs ⟨q.val * b + r.val, h⟩
      else false) * 2 ^ (q.val * b) := by
  rw [← bitVecToNat_zeroExtend hw bs, bitVecToNat_eq_sum_blocks]

/-- Signed-magnitude integer value of `(sign, mag)` with `sign = true` denoting negation. -/
def bitVecToInt {w : ℕ} (sign : Bool) (mag : Fin w → Bool) : ℤ :=
  if sign then -(bitVecToNat mag : ℤ) else (bitVecToNat mag : ℤ)
/-- Definitional unfolding of `bitVecToInt`. -/
theorem bitVecToInt_def {w : ℕ} (sign : Bool) (mag : Fin w → Bool) :
    bitVecToInt sign mag =
      if sign then -(bitVecToNat mag : ℤ) else (bitVecToNat mag : ℤ) := by rfl
/-- Nonnegative sign bit evaluates `bitVecToInt` to `bitVecToNat mag`. -/
@[simp, grind =] theorem bitVecToInt_false {w : ℕ} (mag : Fin w → Bool) :
    bitVecToInt false mag = (bitVecToNat mag : ℤ) := by rfl
/-- Negative sign bit evaluates `bitVecToInt` to `-(bitVecToNat mag : ℤ)`. -/
@[simp, grind =] theorem bitVecToInt_true {w : ℕ} (mag : Fin w → Bool) :
    bitVecToInt true mag = -(bitVecToNat mag : ℤ) := by rfl
/-- Input assignment encoder pairing a sign bit `s` with a `w`-bit magnitude vector `mag`. -/
def signedInput {w : ℕ} (s : Bool) (mag : Fin w → Bool) : Unit ⊕ Fin w → Bool
  | .inl () => s
  | .inr k => mag k
/-- Definitional unfolding of `signedInput`. -/
theorem signedInput_def {w : ℕ} (s : Bool) (mag : Fin w → Bool) (u : Unit ⊕ Fin w) :
    signedInput s mag u = match u with | .inl () => s | .inr k => mag k := by cases u <;> rfl
/-- `signedInput` evaluates `.inl ()` to the sign bit `s`. -/
@[simp, grind =] theorem signedInput_inl {w : ℕ} (s : Bool) (mag : Fin w → Bool) :
    signedInput s mag (.inl ()) = s := by rfl
/-- `signedInput` evaluates `.inr k` to the `k`-th magnitude bit `mag k`. -/
@[simp, grind =] theorem signedInput_inr {w : ℕ} (s : Bool) (mag : Fin w → Bool) (k : Fin w) :
    signedInput s mag (.inr k) = mag k := by rfl
end BitVectorEncodings

/-! ### 2. Private threshold-circuit combinators -/

section PrivateCombinators

private lemma list_sum_map_finRange {m : ℕ} (f : Fin m → ℕ) :
    ((List.finRange m).map f).sum = ∑ i : Fin m, f i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map, ih,
      Fin.sum_univ_succ]; rfl
private lemma foldr_max_zero {α : Type*} (l : List α) : (l.map (fun _ ↦ 0)).foldr max 0 = 0 := by
  induction l with
  | nil => rfl
  | cons _ t ih => simp only [List.map_cons, List.foldr_cons]; rw [ih]; rfl
private def inputCircuit {α : Type*} (x : α) : ThresholdCircuit α :=
  ⟨0, fun k ↦ Fin.elim0 k, .input x⟩
@[simp] private lemma eval_inputCircuit {α : Type*} (x : α) (v : α → Bool) :
    (inputCircuit x).eval v = v x := by
  rw [ThresholdCircuit.eval_def, inputCircuit, ThresholdCircuit.wireVal_input]
@[simp] private lemma depth_inputCircuit {α : Type*} (x : α) : (inputCircuit x).depth = 0 := by
  rw [ThresholdCircuit.depth_def, inputCircuit, ThresholdCircuit.wireDepth_input]
@[simp] private lemma totalSize_inputCircuit {α : Type*} (x : α) :
    (inputCircuit x).totalSize = 0 := by
  simp [inputCircuit, ThresholdCircuit.totalSize_def, ThresholdCircuit.wireCount_def]
private def notInputCircuit {α : Type*} (x : α) : ThresholdCircuit α := (inputCircuit x).compl
@[simp] private lemma eval_notInputCircuit {α : Type*} (x : α) (v : α → Bool) :
    (notInputCircuit x).eval v = !(v x) := by simp [notInputCircuit]
@[simp] private lemma depth_notInputCircuit {α : Type*} (x : α) :
    (notInputCircuit x).depth = 1 := by simp [notInputCircuit]
@[simp] private lemma totalSize_notInputCircuit {α : Type*} (x : α) :
    (notInputCircuit x).totalSize = 2 := by simp [notInputCircuit]
private def gate1 {α : Type*} (g : ThresholdGate α 0) : ThresholdCircuit α :=
  ⟨1, fun k ↦ Fin.val_eq_zero k ▸ g, .gate ⟨0, Nat.zero_lt_one⟩⟩
private lemma eval_gate1 {α : Type*} (g : ThresholdGate α 0) (v : α → Bool) :
    (gate1 g).eval v = g.evalVal v Fin.elim0 := by
  rw [ThresholdCircuit.eval_def, gate1, ThresholdCircuit.wireVal_gate,
    ThresholdCircuit.gateVal_eq]; congr 1; ext j; exact j.elim0
private lemma depth_gate1 {α : Type*} (g : ThresholdGate α 0) :
    (gate1 g).depth = g.depthVal Fin.elim0 := by
  rw [ThresholdCircuit.depth_def, gate1, ThresholdCircuit.wireDepth_gate,
    ThresholdCircuit.gateDepth_eq]; congr 1; ext j; exact j.elim0
private lemma totalSize_gate1 {α : Type*} (g : ThresholdGate α 0) :
    (gate1 g).totalSize = 1 + g.arity := by
  simp [gate1, ThresholdCircuit.totalSize_def, ThresholdCircuit.wireCount_def]
private def atLeastList {α : Type*} (θ : ℕ) (cs : List (ThresholdCircuit α)) :
    ThresholdCircuit α :=
  ThresholdCircuit.composeFin
    (gate1 (.atLeast θ ((List.finRange cs.length).map .input))) (fun j ↦ cs[j])
private def conjList {α : Type*} (cs : List (ThresholdCircuit α)) : ThresholdCircuit α :=
  atLeastList cs.length cs
private def disjList {α : Type*} (cs : List (ThresholdCircuit α)) : ThresholdCircuit α :=
  atLeastList 1 cs
private lemma eval_conjList {α : Type*} (cs : List (ThresholdCircuit α)) (v : α → Bool) :
    (conjList cs).eval v = cs.all (fun C ↦ C.eval v) := by
  rw [conjList, atLeastList, ThresholdCircuit.eval_composeFin, eval_gate1,
    ThresholdGate.evalVal_atLeast, List.countP_map]
  apply Bool.eq_iff_iff.mpr; simp only [Function.comp_def, Wire.evalVal_input, List.all_eq_true]
  refine ⟨fun h C hC ↦ ?_, fun h ↦ ?_⟩
  · rcases List.mem_iff_getElem.mp hC with ⟨i, hi, rfl⟩
    exact (List.countP_eq_length.mp (Nat.le_antisymm List.countP_le_length (by
      simpa [List.length_finRange] using decide_eq_true_eq.mp h))) ⟨i, hi⟩ (List.mem_finRange _)
  · have heq : List.countP (fun j : Fin cs.length ↦ cs[j.val].eval v) (List.finRange cs.length) =
        (List.finRange cs.length).length :=
      List.countP_eq_length.mpr fun j _ ↦ h (cs[j.val]'j.isLt) (List.getElem_mem j.isLt)
    exact decide_eq_true_eq.mpr (by simpa [List.length_finRange] using heq.ge)
private lemma eval_disjList {α : Type*} (cs : List (ThresholdCircuit α)) (v : α → Bool) :
    (disjList cs).eval v = cs.any (fun C ↦ C.eval v) := by
  rw [disjList, atLeastList, ThresholdCircuit.eval_composeFin, eval_gate1,
    ThresholdGate.evalVal_atLeast, List.countP_map]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero,
    List.countP_pos_iff, Function.comp_def, Wire.evalVal_input, List.any_eq_true,
    List.mem_finRange, true_and]
  exact ⟨fun ⟨j, hj⟩ ↦ ⟨cs[j], List.getElem_mem j.isLt, hj⟩,
    fun ⟨C, hC, hv⟩ ↦ by rcases List.mem_iff_getElem.mp hC with ⟨i, hi, rfl⟩; exact ⟨⟨i, hi⟩, hv⟩⟩
private lemma depth_atLeastList_le {α : Type*} (θ : ℕ) (cs : List (ThresholdCircuit α)) {D : ℕ}
    (hD : ∀ C ∈ cs, C.depth ≤ D) : (atLeastList θ cs).depth ≤ D + 1 := by
  refine le_trans (ThresholdCircuit.depth_composeFin_le _ _) ?_
  have hd : (gate1 (.atLeast θ ((List.finRange cs.length).map .input))).depth ≤ 1 := by
    rw [depth_gate1, ThresholdGate.depthVal_atLeast, List.map_map]
    exact le_of_eq (by rw [show (Wire.depthVal (α := Fin cs.length) Fin.elim0 ∘ Wire.input) =
      (fun _ ↦ 0) from rfl, foldr_max_zero])
  have hs : Finset.univ.sup (fun j : Fin cs.length ↦ cs[j].depth) ≤ D :=
    Finset.sup_le fun j _ ↦ hD cs[j] (List.getElem_mem j.isLt)
  omega
private lemma totalSize_atLeastList_le {α : Type*} (θ : ℕ) (cs : List (ThresholdCircuit α))
    {S : ℕ} (hS : ∀ C ∈ cs, C.totalSize ≤ S) :
    (atLeastList θ cs).totalSize ≤ cs.length * S + cs.length + 1 := by
  rw [atLeastList, ThresholdCircuit.totalSize_composeFin, totalSize_gate1]
  simp only [ThresholdGate.arity_atLeast, List.length_map, List.length_finRange]
  have hsum : (∑ j : Fin cs.length, cs[j].totalSize) ≤ cs.length * S :=
    le_trans (Finset.sum_le_sum fun j _ ↦ hS cs[j] (List.getElem_mem j.isLt)) (by simp)
  omega
private def comp3 {α : Type*} (f : (Fin 3 → Bool) → Bool)
    (c0 c1 c2 : ThresholdCircuit α) : ThresholdCircuit α :=
  ThresholdCircuit.composeFin (lookupTableCircuit 3 f)
    (fun i : Fin 3 ↦ match i with | 0 => c0 | 1 => c1 | 2 => c2)
private lemma eval_comp3 {α : Type*} (f : (Fin 3 → Bool) → Bool)
    (c0 c1 c2 : ThresholdCircuit α) (v : α → Bool) : (comp3 f c0 c1 c2).eval v =
      f (fun i : Fin 3 ↦ match i with | 0 => c0.eval v | 1 => c1.eval v | 2 => c2.eval v) := by
  rw [comp3, ThresholdCircuit.eval_composeFin, eval_lookupTableCircuit]; congr 1; ext i
  rcases i with ⟨_ | _ | _ | _, hi⟩ <;> first | rfl | omega
private lemma depth_comp3_le {α : Type*} (f : (Fin 3 → Bool) → Bool)
    (c0 c1 c2 : ThresholdCircuit α) {D : ℕ}
    (h0 : c0.depth ≤ D) (h1 : c1.depth ≤ D) (h2 : c2.depth ≤ D) :
    (comp3 f c0 c1 c2).depth ≤ D + 3 := by
  refine le_trans (ThresholdCircuit.depth_composeFin_le _ _) ?_
  have hd := depth_lookupTableCircuit_le 3 f
  have hs : Finset.univ.sup (fun i : Fin 3 ↦
      (match i with | 0 => c0 | 1 => c1 | 2 => c2).depth) ≤ D := Finset.sup_le fun i _ ↦ by
    rcases i with ⟨_ | _ | _ | _, hi⟩ <;> first | exact h0 | exact h1 | exact h2 | omega
  omega
private lemma totalSize_comp3_le {α : Type*} (f : (Fin 3 → Bool) → Bool)
    (c0 c1 c2 : ThresholdCircuit α) :
    (comp3 f c0 c1 c2).totalSize ≤ c0.totalSize + c1.totalSize + c2.totalSize + 144 := by
  rw [comp3, ThresholdCircuit.totalSize_composeFin, Fin.sum_univ_three]
  have ht := totalSize_lookupTableCircuit_le 3 f
  have h144 : (3 + 2 ^ 3 + 1) ^ 2 = 144 := by decide
  change c0.totalSize + c1.totalSize + c2.totalSize + _ ≤ _; omega
private def composeSum {α : Type*} {m₁ m₂ : ℕ} (C : ThresholdCircuit (Fin m₁ ⊕ Fin m₂))
    (D₁ : Fin m₁ → ThresholdCircuit α) (D₂ : Fin m₂ → ThresholdCircuit α) :
    ThresholdCircuit α :=
  ThresholdCircuit.composeFin (C.mapInput finSumFinEquiv) (Sum.elim D₁ D₂ ∘ finSumFinEquiv.symm)
private lemma eval_composeSum {α : Type*} {m₁ m₂ : ℕ} (C : ThresholdCircuit (Fin m₁ ⊕ Fin m₂))
    (D₁ : Fin m₁ → ThresholdCircuit α) (D₂ : Fin m₂ → ThresholdCircuit α) (v : α → Bool) :
    (composeSum C D₁ D₂).eval v =
      C.eval (Sum.elim (fun i ↦ (D₁ i).eval v) (fun j ↦ (D₂ j).eval v)) := by
  rw [composeSum, ThresholdCircuit.eval_composeFin, ThresholdCircuit.eval_mapInput]
  congr 1; ext s; cases s <;> simp
private lemma depth_composeSum_le {α : Type*} {m₁ m₂ : ℕ} (C : ThresholdCircuit (Fin m₁ ⊕ Fin m₂))
    (D₁ : Fin m₁ → ThresholdCircuit α) (D₂ : Fin m₂ → ThresholdCircuit α) {d₁ d₂ : ℕ}
    (h₁ : ∀ i, (D₁ i).depth ≤ d₁) (h₂ : ∀ j, (D₂ j).depth ≤ d₂) :
    (composeSum C D₁ D₂).depth ≤ C.depth + max d₁ d₂ := by
  refine le_trans (ThresholdCircuit.depth_composeFin_le _ _) ?_
  rw [ThresholdCircuit.depth_mapInput]
  have hs : Finset.univ.sup (fun idx : Fin (m₁ + m₂) ↦
      ((Sum.elim D₁ D₂ ∘ finSumFinEquiv.symm) idx).depth) ≤ max d₁ d₂ :=
    Finset.sup_le fun idx _ ↦ by
      cases h : finSumFinEquiv.symm idx with
      | inl i => simpa [h] using le_trans (h₁ i) (le_max_left _ _)
      | inr j => simpa [h] using le_trans (h₂ j) (le_max_right _ _)
  omega
private lemma totalSize_composeSum {α : Type*} {m₁ m₂ : ℕ}
    (C : ThresholdCircuit (Fin m₁ ⊕ Fin m₂))
    (D₁ : Fin m₁ → ThresholdCircuit α) (D₂ : Fin m₂ → ThresholdCircuit α) :
    (composeSum C D₁ D₂).totalSize =
      (∑ i : Fin m₁, (D₁ i).totalSize) + (∑ j : Fin m₂, (D₂ j).totalSize) + C.totalSize := by
  rw [composeSum, ThresholdCircuit.totalSize_composeFin, ThresholdCircuit.totalSize_mapInput]
  dsimp only [Function.comp_def]
  rw [Fintype.sum_equiv finSumFinEquiv.symm _ (fun s ↦ (Sum.elim D₁ D₂ s).totalSize) fun _ ↦ rfl,
    Fintype.sum_sum_type]; rfl
private def composeProd {α : Type*} {m₁ m₂ : ℕ} (C : ThresholdCircuit (Fin m₁ × Fin m₂))
    (D : Fin m₁ → Fin m₂ → ThresholdCircuit α) : ThresholdCircuit α :=
  ThresholdCircuit.composeFin (C.mapInput finProdFinEquiv)
    (fun idx ↦ D (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2)
private lemma eval_composeProd {α : Type*} {m₁ m₂ : ℕ} (C : ThresholdCircuit (Fin m₁ × Fin m₂))
    (D : Fin m₁ → Fin m₂ → ThresholdCircuit α) (v : α → Bool) :
    (composeProd C D).eval v = C.eval (fun p ↦ (D p.1 p.2).eval v) := by
  rw [composeProd, ThresholdCircuit.eval_composeFin, ThresholdCircuit.eval_mapInput]
  congr 1; ext p; simp only [Function.comp_apply, Equiv.symm_apply_apply]
private lemma depth_composeProd_le {α : Type*} {m₁ m₂ : ℕ}
    (C : ThresholdCircuit (Fin m₁ × Fin m₂)) (D : Fin m₁ → Fin m₂ → ThresholdCircuit α) {d : ℕ}
    (hD : ∀ i j, (D i j).depth ≤ d) : (composeProd C D).depth ≤ C.depth + d := by
  refine le_trans (ThresholdCircuit.depth_composeFin_le _ _) ?_
  rw [ThresholdCircuit.depth_mapInput]
  exact Nat.add_le_add_left (Finset.sup_le fun _ _ ↦ hD _ _) _
private lemma totalSize_composeProd_le {α : Type*} {m₁ m₂ : ℕ}
    (C : ThresholdCircuit (Fin m₁ × Fin m₂)) (D : Fin m₁ → Fin m₂ → ThresholdCircuit α) {S : ℕ}
    (hS : ∀ i j, (D i j).totalSize ≤ S) :
    (composeProd C D).totalSize ≤ m₁ * m₂ * S + C.totalSize := by
  rw [composeProd, ThresholdCircuit.totalSize_composeFin, ThresholdCircuit.totalSize_mapInput]
  have hsum : (∑ idx : Fin (m₁ * m₂),
      (D (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2).totalSize) ≤ m₁ * m₂ * S :=
    le_trans (Finset.sum_le_sum fun _ _ ↦ hS _ _) (by simp)
  omega
private lemma poly_sum_le_pow {a b ca cb n : ℕ} (ha : a ≤ (n + 2) ^ ca) (hb : b ≤ (n + 2) ^ cb) :
    a + b ≤ (n + 2) ^ (max ca cb + 1) := by
  have h1 := Nat.pow_le_pow_right (by omega : 1 ≤ n + 2) (le_max_left ca cb)
  have h2 := Nat.pow_le_pow_right (by omega : 1 ≤ n + 2) (le_max_right ca cb)
  exact le_trans (by omega : a + b ≤ 2 * (n + 2) ^ max ca cb)
    (by rw [pow_succ']; exact Nat.mul_le_mul_right _ (by omega))
private lemma poly_const_le_pow (k n : ℕ) : k ≤ (n + 2) ^ k := by
  have h2 : k ≤ 2 ^ k := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ']; have := Nat.one_le_two_pow (n := k); omega
  exact le_trans h2 (Nat.pow_le_pow_left (by omega) k)
end PrivateCombinators

/-! ### 3. Two-operand carry-lookahead addition, comparison, and signed arithmetic -/

section TwoOperandArithmetic

private def carryBlockList (w k : ℕ) (hk : k ≤ w) (m : Fin k) :
    List (ThresholdCircuit (Fin w ⊕ Fin w)) :=
  gate1 (.conj [.input (.inl ⟨m.val, Nat.lt_of_lt_of_le m.isLt hk⟩),
      .input (.inr ⟨m.val, Nat.lt_of_lt_of_le m.isLt hk⟩)]) ::
    ((List.finRange k).filter (fun s ↦ decide (m.val < s.val))).map
      fun s ↦ gate1 (.disj [.input (.inl ⟨s.val, Nat.lt_of_lt_of_le s.isLt hk⟩),
        .input (.inr ⟨s.val, Nat.lt_of_lt_of_le s.isLt hk⟩)])

private def carryCircuit (w k : ℕ) (hk : k ≤ w) : ThresholdCircuit (Fin w ⊕ Fin w) :=
  disjList ((List.finRange k).map (fun m ↦ conjList (carryBlockList w k hk m)))

private def carryBool {w : ℕ} (a b : Fin w → Bool) (k : ℕ) : Bool :=
  decide (∃ m : Fin k, ∃ hm : m.val < w, (a ⟨m.val, hm⟩ && b ⟨m.val, hm⟩) ∧
    ∀ s : Fin k, m.val < s.val → ∃ hs : s.val < w, a ⟨s.val, hs⟩ || b ⟨s.val, hs⟩)

private lemma eval_carryCircuit {w k : ℕ} (hk : k ≤ w) (a b : Fin w → Bool) :
    (carryCircuit w k hk).eval (Sum.elim a b) = carryBool a b k := by
  rw [carryCircuit, eval_disjList, List.any_map]; apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_finRange, true_and, Function.comp_def, carryBool,
    decide_eq_true_eq, eval_conjList, carryBlockList, List.all_cons, List.all_map,
    List.all_nil, Bool.and_true, List.all_eq_true, List.mem_filter, Bool.and_eq_true,
    eval_gate1, ThresholdGate.evalVal_conj, ThresholdGate.evalVal_disj, List.any_cons,
    List.any_nil, Bool.or_false, Wire.evalVal_input, Sum.elim_inl, Sum.elim_inr]
  refine ⟨fun ⟨m, hm, hp⟩ ↦ ⟨m, Nat.lt_of_lt_of_le m.isLt hk, hm, fun s hms ↦
      ⟨Nat.lt_of_lt_of_le s.isLt hk, hp s hms⟩⟩,
    fun ⟨m, _, hm, hp⟩ ↦ ⟨m, hm, fun s hms ↦ (hp s hms).2⟩⟩

private lemma depth_carryCircuit_le (w k : ℕ) (hk : k ≤ w) : (carryCircuit w k hk).depth ≤ 3 := by
  rw [carryCircuit, disjList]
  refine le_trans (depth_atLeastList_le 1 _ (D := 2) fun C hC ↦ ?_) (by decide)
  rcases List.mem_map.mp hC with ⟨m, _, rfl⟩; rw [conjList]
  refine le_trans (depth_atLeastList_le _ _ (D := 1) fun B hB ↦ ?_) (by decide)
  rcases List.mem_cons.mp hB with rfl | hB
  · simp [depth_gate1]
  · rcases List.mem_map.mp hB with ⟨s, _, rfl⟩; simp [depth_gate1]

private lemma totalSize_carryCircuit_le (w k : ℕ) (hk : k ≤ w) :
    (carryCircuit w k hk).totalSize ≤ 4 * w ^ 2 + 6 * w + 1 := by
  rw [carryCircuit, disjList]
  have hblk : ∀ m : Fin k, (conjList (carryBlockList w k hk m)).totalSize ≤ 4 * k + 5 := by
    intro m; rw [conjList]
    have hS : ∀ B ∈ carryBlockList w k hk m, B.totalSize ≤ 3 := fun B hB ↦ by
      rcases List.mem_cons.mp hB with rfl | hB
      · simp [totalSize_gate1]
      · rcases List.mem_map.mp hB with ⟨s, _, rfl⟩; simp [totalSize_gate1]
    have hl : (carryBlockList w k hk m).length ≤ k + 1 := by
      simp only [carryBlockList, List.length_cons, List.length_map]
      have := List.length_filter_le (fun s : Fin k ↦ decide (m.val < s.val)) (List.finRange k)
      simp only [List.length_finRange] at this; omega
    have hts := totalSize_atLeastList_le (carryBlockList w k hk m).length _ hS; nlinarith
  have hdisj := totalSize_atLeastList_le 1 ((List.finRange k).map
      (fun m ↦ conjList (carryBlockList w k hk m))) fun C hC ↦ by
    rcases List.mem_map.mp hC with ⟨m, _, rfl⟩; exact hblk m
  simp only [List.length_map, List.length_finRange] at hdisj
  have hkw : k ^ 2 ≤ w ^ 2 := Nat.pow_le_pow_left hk 2
  have h4 : k * (4 * k + 5) + k + 1 = 4 * k ^ 2 + 6 * k + 1 := by ring
  nlinarith

/-- Constant-depth carry-lookahead threshold circuit computing the `k`-th bit of the `(w + 1)`-bit
sum of two `w`-bit unsigned integers `(a, b) : Fin w ⊕ Fin w`. -/
def addTwoCircuit (w : ℕ) (k : Fin (w + 1)) : ThresholdCircuit (Fin w ⊕ Fin w) :=
  if hk : k.val < w then
    comp3 (fun t ↦ xor (t 0) (xor (t 1) (t 2)))
      (inputCircuit (.inl ⟨k.val, hk⟩)) (inputCircuit (.inr ⟨k.val, hk⟩))
      (carryCircuit w k.val hk.le)
  else carryCircuit w w le_rfl

/-- Combinational depth of `addTwoCircuit w k` is at most `7`. -/
theorem depth_addTwoCircuit_le (w : ℕ) (k : Fin (w + 1)) : (addTwoCircuit w k).depth ≤ 7 := by
  rw [addTwoCircuit]; split_ifs with hk
  · refine le_trans
      (depth_comp3_le _ _ _ _ (by simp) (by simp) (depth_carryCircuit_le w k.val hk.le))
      (by decide)
  · exact le_trans (depth_carryCircuit_le w w le_rfl) (by decide)

/-- Total gate-and-wire size of `addTwoCircuit w k` is at most `2 * (w + 2) ^ 4`. -/
theorem totalSize_addTwoCircuit_le (w : ℕ) (k : Fin (w + 1)) :
    (addTwoCircuit w k).totalSize ≤ 2 * (w + 2) ^ 4 := by
  rw [addTwoCircuit]; split_ifs with hk
  · refine le_trans (totalSize_comp3_le _ _ _ _) ?_
    simp only [totalSize_inputCircuit, zero_add]
    have h1 := totalSize_carryCircuit_le w k.val hk.le; nlinarith [sq w, pow_succ w 3]
  · have h1 := totalSize_carryCircuit_le w w le_rfl; nlinarith [sq w]

private lemma carryBool_succ {w : ℕ} (a b : Fin w → Bool) {k : ℕ} (hk : k < w) :
    carryBool a b (k + 1) =
      ((a ⟨k, hk⟩ && b ⟨k, hk⟩) || ((a ⟨k, hk⟩ || b ⟨k, hk⟩) && carryBool a b k)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [carryBool, decide_eq_true_eq, Bool.or_eq_true, Bool.and_eq_true]
  refine ⟨fun ⟨m, hm, hmk, hps⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp m.isLt) with hlt | heq
    · right; exact ⟨(hps ⟨k, Nat.lt_succ_self k⟩ hlt).2,
        ⟨⟨m.val, hlt⟩, hm, hmk, fun s hms ↦ hps s.castSucc hms⟩⟩
    · left; simpa [heq] using hmk
  · rcases h with ⟨ha, hb⟩ | ⟨hor, ⟨m, hm, hmk, hps⟩⟩
    · exact ⟨⟨k, Nat.lt_succ_self k⟩, hk, ⟨ha, hb⟩, fun s hms ↦ by
        have := s.isLt; simp only at hms; omega⟩
    · refine ⟨m.castSucc, hm, hmk, fun s hms ↦ ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp s.isLt) with hslt | hseq
      · exact hps ⟨s.val, hslt⟩ hms
      · exact ⟨by omega, by
          simp only [show (⟨s.val, _⟩ : Fin w) = ⟨k, hk⟩ from Fin.ext hseq]; exact hor⟩

/-- Exact binary arithmetic correctness of `addTwoCircuit`: evaluating all `w + 1` output
circuits on `(a, b)` yields the little-endian encoding of `bitVecToNat a + bitVecToNat b`. -/
theorem bitVecToNat_eval_addTwoCircuit (w : ℕ) (a b : Fin w → Bool) :
    bitVecToNat (fun k ↦ (addTwoCircuit w k).eval (Sum.elim a b)) =
      bitVecToNat a + bitVecToNat b := by
  have heval : ∀ k : Fin (w + 1), (addTwoCircuit w k).eval (Sum.elim a b) =
      if hk : k.val < w then xor (a ⟨k.val, hk⟩) (xor (b ⟨k.val, hk⟩) (carryBool a b k.val))
      else carryBool a b w := fun k ↦ by
    rw [addTwoCircuit]; split_ifs with hk
    · rw [eval_comp3]; simp [eval_carryCircuit hk.le]
    · exact eval_carryCircuit le_rfl a b
  have hprefix : ∀ k : ℕ, (hk : k ≤ w) →
      bitVecToNat (fun i : Fin k ↦
        xor (a ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩)
          (xor (b ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩) (carryBool a b i.val))) +
        (carryBool a b k).toNat * 2 ^ k =
      ∑ i : Fin k, ((a ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩).toNat +
        (b ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩).toNat) * 2 ^ i.val := fun k hk ↦ by
    induction k with
    | zero => simp [carryBool]
    | succ k ih =>
      have ihk := ih (Nat.le_of_succ_le hk)
      rw [bitVecToNat_def, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [← bitVecToNat_def, carryBool_succ a b hk]
      have hbit : ∀ x y c : Bool, x.toNat + y.toNat + c.toNat =
          (xor x (xor y c)).toNat + 2 * ((x && y) || ((x || y) && c)).toNat := by
        intro x y c; cases x <;> cases y <;> cases c <;> rfl
      have hmul : ((a ⟨k, hk⟩).toNat + (b ⟨k, hk⟩).toNat + (carryBool a b k).toNat) * 2 ^ k =
          (xor (a ⟨k, hk⟩) (xor (b ⟨k, hk⟩) (carryBool a b k))).toNat * 2 ^ k +
            ((a ⟨k, hk⟩ && b ⟨k, hk⟩) || ((a ⟨k, hk⟩ || b ⟨k, hk⟩) && carryBool a b k)).toNat *
              2 ^ (k + 1) := by rw [hbit, pow_succ']; ring
      linarith
  have hsplit : bitVecToNat (fun k ↦ (addTwoCircuit w k).eval (Sum.elim a b)) =
      bitVecToNat (fun i : Fin w ↦ xor (a i) (xor (b i) (carryBool a b i.val))) +
        (carryBool a b w).toNat * 2 ^ w := by
    rw [bitVecToNat_def, Fin.sum_univ_castSucc, bitVecToNat_def]; congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [heval i.castSucc, Fin.val_castSucc, i.isLt, ↓reduceDIte]
    · simp only [heval (Fin.last w), Fin.val_last, lt_irrefl, ↓reduceDIte]
  rw [hsplit, hprefix w le_rfl]; simp only [add_mul, Finset.sum_add_distrib, bitVecToNat_def]

private def eqBitCircuit {w : ℕ} (s : Fin w) : ThresholdCircuit (Fin w ⊕ Fin w) :=
  comp3 (fun t ↦ t 0 == t 1) (inputCircuit (.inl s)) (inputCircuit (.inr s))
    (ThresholdCircuit.const false)

/-- Depth-`≤ 5` lexicographic threshold circuit deciding `bitVecToNat a ≤ bitVecToNat b`. -/
def leCircuit (w : ℕ) : ThresholdCircuit (Fin w ⊕ Fin w) :=
  disjList (conjList ((List.finRange w).map eqBitCircuit) ::
    (List.finRange w).map fun m ↦ conjList (notInputCircuit (.inl m) :: inputCircuit (.inr m) ::
      ((List.finRange w).filter (fun s ↦ decide (m.val < s.val))).map eqBitCircuit))

private lemma le_iff_lexicographic : ∀ {w : ℕ} (a b : Fin w → Bool),
    bitVecToNat a ≤ bitVecToNat b ↔
      (∀ s : Fin w, a s = b s) ∨
        ∃ m : Fin w, a m = false ∧ b m = true ∧ ∀ s : Fin w, m.val < s.val → a s = b s
  | 0, a, b => by simp
  | w + 1, a, b => by
    let a' : Fin w → Bool := fun i ↦ a i.castSucc; let b' : Fin w → Bool := fun i ↦ b i.castSucc
    have ha : bitVecToNat a = bitVecToNat a' + (a (Fin.last w)).toNat * 2 ^ w := by
      rw [bitVecToNat_def, Fin.sum_univ_castSucc, bitVecToNat_def]; rfl
    have hb : bitVecToNat b = bitVecToNat b' + (b (Fin.last w)).toNat * 2 ^ w := by
      rw [bitVecToNat_def, Fin.sum_univ_castSucc, bitVecToNat_def]; rfl
    have ha' := bitVecToNat_lt_two_pow a'; have hb' := bitVecToNat_lt_two_pow b'
    by_cases htop : a (Fin.last w) = b (Fin.last w)
    · rw [ha, hb, htop, add_le_add_iff_right, le_iff_lexicographic]
      refine ⟨fun h ↦ h.elim (fun heq ↦ Or.inl (Fin.lastCases htop heq))
          (fun ⟨m, hma, hmb, hms⟩ ↦ Or.inr ⟨m.castSucc, hma, hmb,
            Fin.lastCases (fun _ ↦ htop) (fun s hs ↦ hms s hs)⟩),
        fun h ↦ h.elim (fun heq ↦ Or.inl fun s ↦ heq s.castSucc)
          (fun ⟨m, hma, hmb, hms⟩ ↦ Fin.lastCases
            (fun h1 h2 _ ↦ absurd (h1.symm.trans (htop.trans h2)) (by decide))
            (fun m' hma' hmb' hms' ↦ Or.inr ⟨m', hma', hmb', fun s hs ↦ hms' s.castSucc hs⟩)
            m hma hmb hms)⟩
    · cases hla : a (Fin.last w) <;> cases hlb : b (Fin.last w)
      · exact absurd (hla.trans hlb.symm) htop
      · exact ⟨fun _ ↦ Or.inr ⟨Fin.last w, hla, hlb, fun s hs ↦ by
            have := s.isLt; simp only [Fin.val_last] at hs; omega⟩,
          fun _ ↦ by rw [ha, hb, hla, hlb]; simp; omega⟩
      · refine ⟨fun h ↦ by rw [ha, hb, hla, hlb] at h; simp at h; omega, ?_⟩
        rintro (heq | ⟨m, hma, hmb, hms⟩)
        · exact absurd (heq (Fin.last w)) (by rw [hla, hlb]; decide)
        · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp m.isLt) with hlt | heq
          · exact absurd (hms (Fin.last w) (by simp [hlt])) (by rw [hla, hlb]; decide)
          · have : a (Fin.last w) = false := by rw [← hma]; congr 1; exact Fin.ext heq.symm
            rw [hla] at this; exact absurd this (by decide)
      · exact absurd (hla.trans hlb.symm) htop

/-- `leCircuit w` computes `decide (bitVecToNat a ≤ bitVecToNat b)` on `(a, b)`. -/
@[simp, grind =] theorem eval_leCircuit (w : ℕ) (a b : Fin w → Bool) :
    (leCircuit w).eval (Sum.elim a b) = decide (bitVecToNat a ≤ bitVecToNat b) := by
  have heq : ∀ s : Fin w, (eqBitCircuit s).eval (Sum.elim a b) = decide (a s = b s) := fun s ↦ by
    rw [eqBitCircuit, eval_comp3]; simp; cases a s <;> cases b s <;> rfl
  rw [leCircuit, eval_disjList, List.any_cons, List.any_map]
  simp only [eval_conjList, List.all_cons, List.all_map, Function.comp_def, heq,
    eval_notInputCircuit, eval_inputCircuit, Sum.elim_inl, Sum.elim_inr]
  apply Bool.eq_iff_iff.mpr; rw [decide_eq_true_eq, le_iff_lexicographic]
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
    List.mem_finRange, List.mem_filter, decide_eq_true_eq, true_implies, List.any_eq_true,
    true_and]

/-- Combinational depth of `leCircuit w` is at most `5`. -/
theorem depth_leCircuit_le (w : ℕ) : (leCircuit w).depth ≤ 5 := by
  have heqb : ∀ s : Fin w, (eqBitCircuit s).depth ≤ 3 := fun s ↦
    depth_comp3_le _ _ _ _ (by simp) (by simp) (by simp)
  rw [leCircuit, disjList]
  refine le_trans (depth_atLeastList_le 1 _ (D := 4) fun C hC ↦ ?_) (by decide)
  rcases List.mem_cons.mp hC with rfl | hC
  · rw [conjList]; exact depth_atLeastList_le _ _ (D := 3) fun B hB ↦ by
      rcases List.mem_map.mp hB with ⟨s, _, rfl⟩; exact heqb s
  · rcases List.mem_map.mp hC with ⟨m, _, rfl⟩
    rw [conjList]; refine depth_atLeastList_le _ _ (D := 3) fun B hB ↦ ?_
    rcases List.mem_cons.mp hB with rfl | hB
    · simp
    · rcases List.mem_cons.mp hB with rfl | hB
      · simp
      · rcases List.mem_map.mp hB with ⟨s, _, rfl⟩; exact heqb s

/-- Total gate-and-wire size of `leCircuit w` is at most `40 * (w + 2) ^ 3`. -/
theorem totalSize_leCircuit_le (w : ℕ) : (leCircuit w).totalSize ≤ 40 * (w + 2) ^ 3 := by
  have heqb : ∀ s : Fin w, (eqBitCircuit s).totalSize ≤ 144 := fun s ↦
    le_trans (totalSize_comp3_le _ _ _ _) (by simp)
  have hall : (conjList ((List.finRange w).map eqBitCircuit)).totalSize ≤ 145 * w + 1 := by
    rw [conjList]
    refine le_trans (totalSize_atLeastList_le _ _ (S := 144) fun B hB ↦ ?_) (by simp; omega)
    rcases List.mem_map.mp hB with ⟨s, _, rfl⟩; exact heqb s
  have hlt : ∀ m : Fin w, (conjList (notInputCircuit (.inl m) :: inputCircuit (.inr m) ::
      ((List.finRange w).filter (fun s ↦ decide (m.val < s.val))).map eqBitCircuit)).totalSize ≤
      145 * w + 291 := fun m ↦ by
    rw [conjList]
    refine le_trans (totalSize_atLeastList_le _ _ (S := 144) fun B hB ↦ ?_) ?_
    · rcases List.mem_cons.mp hB with rfl | hB
      · simp only [totalSize_notInputCircuit]; decide
      · rcases List.mem_cons.mp hB with rfl | hB
        · simp
        · rcases List.mem_map.mp hB with ⟨s, _, rfl⟩; exact heqb s
    · have hf := List.length_filter_le (fun s : Fin w ↦ decide (m.val < s.val)) (List.finRange w)
      simp only [List.length_cons, List.length_map, List.length_finRange] at hf ⊢; nlinarith
  rw [leCircuit, disjList]
  refine le_trans (totalSize_atLeastList_le 1 _ (S := 145 * w + 291) fun C hC ↦ ?_) ?_
  · rcases List.mem_cons.mp hC with rfl | hC
    · exact le_trans hall (by omega)
    · rcases List.mem_map.mp hC with ⟨m, _, rfl⟩; exact hlt m
  · simp only [List.length_cons, List.length_map, List.length_finRange]
    nlinarith [sq w, pow_succ w 2]

private def subOrderedBit (w : ℕ) (k : Fin w) : ThresholdCircuit (Fin w ⊕ Fin w) :=
  let sumNot : Fin w → ThresholdCircuit (Fin w ⊕ Fin w) := fun i ↦
    composeSum (addTwoCircuit w i.castSucc) (fun j ↦ inputCircuit (.inl j))
      (fun j ↦ notInputCircuit (.inr j))
  composeSum (addTwoCircuit w k.castSucc) sumNot (fun j ↦ ThresholdCircuit.const (j.val = 0))

/-- Constant-depth threshold circuit computing the `k`-th bit of the unsigned absolute
difference `|bitVecToNat a - bitVecToNat b|` for `a, b : Fin w → Bool`. -/
def subMagCircuit (w : ℕ) (k : Fin w) : ThresholdCircuit (Fin w ⊕ Fin w) :=
  comp3 (fun t ↦ if t 0 then t 1 else t 2)
    (leCircuit w) ((subOrderedBit w k).mapInput Sum.swap) (subOrderedBit w k)

private lemma eval_subOrderedBit {w : ℕ} (a b : Fin w → Bool)
    (hb : bitVecToNat b ≤ bitVecToNat a) :
    bitVecToNat (fun k : Fin w ↦ (subOrderedBit w k).eval (Sum.elim a b)) =
      bitVecToNat a - bitVecToNat b := by
  cases w with
  | zero => simp
  | succ w =>
    have hsum : ∀ u : ℕ, ∀ f : Fin u → Bool,
        bitVecToNat (fun j ↦ !(f j)) + bitVecToNat f = 2 ^ u - 1 := fun u f ↦ by
      induction u with
      | zero => simp
      | succ u ih =>
        rw [bitVecToNat_succ, bitVecToNat_succ, pow_succ']
        have h1 := ih (fun j ↦ f j.succ); have h2 : 1 ≤ 2 ^ u := Nat.one_le_two_pow
        cases f 0 <;> simp <;> omega
    have hone : bitVecToNat (fun j : Fin (w + 1) ↦ decide (j.val = 0)) = 1 := by
      rw [bitVecToNat_succ]
      have hrest : (fun k : Fin w ↦ decide (k.succ.val = 0)) = fun _ ↦ false := by ext k; simp
      rw [hrest, bitVecToNat_const_false]; rfl
    let s1 : Fin (w + 2) → Bool := fun k ↦
      (addTwoCircuit (w + 1) k).eval (Sum.elim a (fun j ↦ !(b j)))
    let s1Lo : Fin (w + 1) → Bool := fun j ↦ s1 j.castSucc
    let s2 : Fin (w + 2) → Bool := fun k ↦
      (addTwoCircuit (w + 1) k).eval (Sum.elim s1Lo (fun j ↦ decide (j.val = 0)))
    have hs1Lo :
        bitVecToNat s1Lo = (bitVecToNat a + bitVecToNat (fun j ↦ !(b j))) % 2 ^ (w + 1) := by
      have : s1Lo = natToBitVec (w + 1) (bitVecToNat s1) := funext fun j ↦
        congrFun (natToBitVec_bitVecToNat s1).symm j.castSucc
      rw [this, bitVecToNat_natToBitVec, bitVecToNat_eval_addTwoCircuit]
    have hlow : bitVecToNat (fun k : Fin (w + 1) ↦
        (subOrderedBit (w + 1) k).eval (Sum.elim a b)) = (bitVecToNat s2) % 2 ^ (w + 1) := by
      have hsub : ∀ k : Fin (w + 1),
          (subOrderedBit (w + 1) k).eval (Sum.elim a b) = s2 k.castSucc := fun k ↦ by
          rw [subOrderedBit, eval_composeSum]; dsimp only [s2]; congr 1; ext s
          cases s with | inl i => simp [s1Lo, s1, eval_composeSum] | inr j => simp
      have heq : (fun k : Fin (w + 1) ↦ (subOrderedBit (w + 1) k).eval (Sum.elim a b)) =
          natToBitVec (w + 1) (bitVecToNat s2) := funext fun k ↦ by
        rw [hsub k]; exact congrFun (natToBitVec_bitVecToNat s2).symm k.castSucc
      rw [heq, bitVecToNat_natToBitVec]
    rw [hlow, bitVecToNat_eval_addTwoCircuit, hone, hs1Lo,
      Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hcomp := hsum (w + 1) b; have h2w : 1 ≤ 2 ^ (w + 1) := Nat.one_le_two_pow
    have ha_lt := bitVecToNat_lt_two_pow a; have hb_lt := bitVecToNat_lt_two_pow b
    have hid : bitVecToNat a + bitVecToNat (fun j ↦ !(b j)) + 1 =
        2 ^ (w + 1) + (bitVecToNat a - bitVecToNat b) := by omega
    rw [hid, Nat.add_mod_left]; exact Nat.mod_eq_of_lt (by omega)

/-- Exact arithmetic correctness of `subMagCircuit`: evaluating all `w` output circuits on
`(a, b)` computes `|bitVecToNat a - bitVecToNat b|`. -/
theorem bitVecToNat_eval_subMagCircuit (w : ℕ) (a b : Fin w → Bool) :
    bitVecToNat (fun k ↦ (subMagCircuit w k).eval (Sum.elim a b)) =
      Int.natAbs ((bitVecToNat a : ℤ) - (bitVecToNat b : ℤ)) := by
  have hev : ∀ k : Fin w, (subMagCircuit w k).eval (Sum.elim a b) =
      if bitVecToNat a ≤ bitVecToNat b then (subOrderedBit w k).eval (Sum.elim b a)
      else (subOrderedBit w k).eval (Sum.elim a b) := fun k ↦ by
    rw [subMagCircuit, eval_comp3]; simp [ThresholdCircuit.eval_mapInput, eval_leCircuit]
  by_cases hle : bitVecToNat a ≤ bitVecToNat b
  · have : (fun k : Fin w ↦ (subMagCircuit w k).eval (Sum.elim a b)) =
        fun k ↦ (subOrderedBit w k).eval (Sum.elim b a) := funext fun k ↦ by
      rw [hev, ite_eq_left_iff.mpr (fun h ↦ absurd hle h)]
    rw [this, eval_subOrderedBit b a hle]; omega
  · have : (fun k : Fin w ↦ (subMagCircuit w k).eval (Sum.elim a b)) =
        fun k ↦ (subOrderedBit w k).eval (Sum.elim a b) := funext fun k ↦ by
      rw [hev, ite_eq_right_iff.mpr (fun h ↦ absurd h hle)]
    rw [this, eval_subOrderedBit a b (le_of_not_ge hle)]; omega

private lemma depth_subOrderedBit_le (w : ℕ) (k : Fin w) : (subOrderedBit w k).depth ≤ 15 := by
  rw [subOrderedBit]
  refine le_trans (depth_composeSum_le _ _ _ (d₁ := 8) (d₂ := 0) (fun i ↦ ?_) (by simp)) ?_
  · exact le_trans (depth_composeSum_le _ _ _ (d₁ := 0) (d₂ := 1) (by simp) (by simp))
      (by have := depth_addTwoCircuit_le w i.castSucc; omega)
  · have := depth_addTwoCircuit_le w k.castSucc; omega

/-- Combinational depth of `subMagCircuit w k` is at most `18`. -/
theorem depth_subMagCircuit_le (w : ℕ) (k : Fin w) : (subMagCircuit w k).depth ≤ 18 :=
  depth_comp3_le _ _ _ _ (le_trans (depth_leCircuit_le w) (by decide))
    (by rw [ThresholdCircuit.depth_mapInput]; exact depth_subOrderedBit_le w k)
    (depth_subOrderedBit_le w k)

/-- Total gate-and-wire size of `subMagCircuit w k` is at most `40 * (w + 2) ^ 6`. -/
theorem totalSize_subMagCircuit_le (w : ℕ) (k : Fin w) :
    (subMagCircuit w k).totalSize ≤ 40 * (w + 2) ^ 6 := by
  have hord : ∀ m : Fin w, (subOrderedBit w m).totalSize ≤ 4 * (w + 2) ^ 5 := fun m ↦ by
    rw [subOrderedBit, totalSize_composeSum]
    have hL : (∑ i : Fin w, (composeSum (addTwoCircuit w i.castSucc)
        (fun j ↦ inputCircuit (.inl j : Fin w ⊕ Fin w))
        (fun j ↦ notInputCircuit (.inr j : Fin w ⊕ Fin w))).totalSize) ≤
        w * (2 * w + 2 * (w + 2) ^ 4) := by
      refine le_trans (Finset.sum_le_card_nsmul _ _ (2 * w + 2 * (w + 2) ^ 4) fun i _ ↦ ?_)
        (by simp)
      rw [totalSize_composeSum]
      have h0 : (∑ j : Fin w, (inputCircuit (.inl j : Fin w ⊕ Fin w)).totalSize) = 0 := by simp
      have h2 : (∑ j : Fin w, (notInputCircuit (.inr j : Fin w ⊕ Fin w)).totalSize) = 2 * w := by
        simp only [totalSize_notInputCircuit, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul, mul_comm]
      have ha := totalSize_addTwoCircuit_le w i.castSucc; rw [h0, h2]; omega
    have hR : (∑ j : Fin w, (ThresholdCircuit.const (j.val = 0) :
        ThresholdCircuit (Fin w ⊕ Fin w)).totalSize) = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ ThresholdCircuit.totalSize_const _
    have ha := totalSize_addTwoCircuit_le w m.castSucc; rw [hR]; nlinarith [sq w, pow_succ w 4]
  refine le_trans (totalSize_comp3_le _ _ _ _) ?_
  rw [ThresholdCircuit.totalSize_mapInput]
  have h1 := totalSize_leCircuit_le w; have h2 := hord k; nlinarith [sq w, pow_succ w 5]

/-- Threshold circuit computing the output sign bit of signed binary addition on `(sa, ma)` and
`(sb, mb)`. -/
def intAddTwoSignCircuit (w : ℕ) : ThresholdCircuit ((Unit ⊕ Fin w) ⊕ (Unit ⊕ Fin w)) :=
  comp3 (fun t ↦ (t 0 && t 1) || (t 0 && !(t 2)) || (t 1 && t 2))
    (inputCircuit (.inl (.inl ()))) (inputCircuit (.inr (.inl ())))
    ((leCircuit w).mapInput (Sum.map Sum.inr Sum.inr))

/-- Threshold circuit computing the `k`-th bit of the `(w + 1)`-bit output magnitude of signed
binary addition on `(sa, ma)` and `(sb, mb)`. -/
def intAddTwoMagCircuit (w : ℕ) (k : Fin (w + 1)) :
    ThresholdCircuit ((Unit ⊕ Fin w) ⊕ (Unit ⊕ Fin w)) :=
  let eqSign : ThresholdCircuit ((Unit ⊕ Fin w) ⊕ (Unit ⊕ Fin w)) :=
    comp3 (fun t ↦ t 0 == t 1) (inputCircuit (.inl (.inl ()))) (inputCircuit (.inr (.inl ())))
      (ThresholdCircuit.const false)
  let addBit := (addTwoCircuit w k).mapInput (Sum.map Sum.inr Sum.inr)
  let subBit : ThresholdCircuit ((Unit ⊕ Fin w) ⊕ (Unit ⊕ Fin w)) :=
    if hk : k.val < w then (subMagCircuit w ⟨k.val, hk⟩).mapInput (Sum.map Sum.inr Sum.inr)
    else ThresholdCircuit.const false
  comp3 (fun t ↦ if t 0 then t 1 else t 2) eqSign addBit subBit

/-- Combinational depth of `intAddTwoSignCircuit w` is at most `8`. -/
theorem depth_intAddTwoSignCircuit_le (w : ℕ) : (intAddTwoSignCircuit w).depth ≤ 8 :=
  depth_comp3_le _ _ _ _ (by simp) (by simp)
    (by rw [ThresholdCircuit.depth_mapInput]; exact depth_leCircuit_le w)

/-- Combinational depth of `intAddTwoMagCircuit w k` is at most `21`. -/
theorem depth_intAddTwoMagCircuit_le (w : ℕ) (k : Fin (w + 1)) :
    (intAddTwoMagCircuit w k).depth ≤ 21 := by
  refine depth_comp3_le _ _ _ _
    (le_trans (depth_comp3_le _ _ _ _ (D := 0) (by simp) (by simp) (by simp)) (by decide))
    (by rw [ThresholdCircuit.depth_mapInput]
        exact le_trans (depth_addTwoCircuit_le w k) (by decide)) ?_
  split_ifs with hk
  · rw [ThresholdCircuit.depth_mapInput]; exact depth_subMagCircuit_le w ⟨k.val, hk⟩
  · simp

/-- Total size of `intAddTwoSignCircuit w` is at most `58 * (w + 2) ^ 3`. -/
theorem totalSize_intAddTwoSignCircuit_le (w : ℕ) :
    (intAddTwoSignCircuit w).totalSize ≤ 58 * (w + 2) ^ 3 := by
  refine le_trans (totalSize_comp3_le _ _ _ _) ?_
  simp only [totalSize_inputCircuit, ThresholdCircuit.totalSize_mapInput, zero_add]
  have h1 := totalSize_leCircuit_le w; nlinarith [sq w, pow_succ w 2]

/-- Total size of `intAddTwoMagCircuit w k` is at most `45 * (w + 2) ^ 6`. -/
theorem totalSize_intAddTwoMagCircuit_le (w : ℕ) (k : Fin (w + 1)) :
    (intAddTwoMagCircuit w k).totalSize ≤ 45 * (w + 2) ^ 6 := by
  refine le_trans (totalSize_comp3_le _ _ _ _) ?_
  have heq : (comp3 (fun t ↦ t 0 == t 1) (inputCircuit (.inl (.inl ())))
      (inputCircuit (.inr (.inl ()))) (ThresholdCircuit.const false) :
      ThresholdCircuit ((Unit ⊕ Fin w) ⊕ (Unit ⊕ Fin w))).totalSize ≤ 144 :=
    le_trans (totalSize_comp3_le _ _ _ _) (by simp)
  have hadd : ((addTwoCircuit w k).mapInput (Sum.map Sum.inr Sum.inr) :
      ThresholdCircuit ((Unit ⊕ Fin w) ⊕ (Unit ⊕ Fin w))).totalSize ≤ 2 * (w + 2) ^ 4 := by
    rw [ThresholdCircuit.totalSize_mapInput]; exact totalSize_addTwoCircuit_le w k
  have hsub : (if hk : k.val < w then ((subMagCircuit w ⟨k.val, hk⟩).mapInput
      (Sum.map Sum.inr Sum.inr) : ThresholdCircuit ((Unit ⊕ Fin w) ⊕ (Unit ⊕ Fin w)))
      else ThresholdCircuit.const false).totalSize ≤ 40 * (w + 2) ^ 6 := by
    split_ifs with hk
    · rw [ThresholdCircuit.totalSize_mapInput]; exact totalSize_subMagCircuit_le w ⟨k.val, hk⟩
    · simp
  nlinarith [sq w, pow_succ w 5]

/-- Exact signed arithmetic correctness of `(intAddTwoSignCircuit w, intAddTwoMagCircuit w)`. -/
theorem bitVecToInt_eval_intAddTwoCircuit (w : ℕ) (sa sb : Bool) (ma mb : Fin w → Bool) :
    let v := Sum.elim (signedInput sa ma) (signedInput sb mb)
    bitVecToInt ((intAddTwoSignCircuit w).eval v) (fun k ↦ (intAddTwoMagCircuit w k).eval v) =
      bitVecToInt sa ma + bitVecToInt sb mb := by
  intro v
  have hcomp : v ∘ Sum.map Sum.inr Sum.inr = Sum.elim ma mb := by ext s; cases s <;> simp [v]
  have hsgn : (intAddTwoSignCircuit w).eval v =
      if sa == sb then sa else if bitVecToNat ma ≤ bitVecToNat mb then sb else sa := by
    rw [intAddTwoSignCircuit, eval_comp3]
    simp only [eval_inputCircuit, ThresholdCircuit.eval_mapInput, hcomp, eval_leCircuit,
      v, Sum.elim_inl, Sum.elim_inr, signedInput_inl]
    cases sa <;> cases sb <;> by_cases hle : bitVecToNat ma ≤ bitVecToNat mb <;> simp [hle]
  have hmag : ∀ k : Fin (w + 1), (intAddTwoMagCircuit w k).eval v =
      if sa == sb then (addTwoCircuit w k).eval (Sum.elim ma mb)
      else if hk : k.val < w then (subMagCircuit w ⟨k.val, hk⟩).eval (Sum.elim ma mb)
      else false := by
    intro k; rw [intAddTwoMagCircuit, eval_comp3]
    have heq : (comp3 (fun t ↦ t 0 == t 1) (inputCircuit (.inl (.inl ())))
        (inputCircuit (.inr (.inl ()))) (ThresholdCircuit.const false) :
        ThresholdCircuit ((Unit ⊕ Fin w) ⊕ (Unit ⊕ Fin w))).eval v = (sa == sb) := by
      rw [eval_comp3]; simp [v]
    simp only [heq, ThresholdCircuit.eval_mapInput, hcomp]
    split_ifs <;> simp [ThresholdCircuit.eval_mapInput, hcomp]
  have hm_sub : sa ≠ sb → bitVecToNat (fun k ↦ (intAddTwoMagCircuit w k).eval v) =
      Int.natAbs ((bitVecToNat ma : ℤ) - (bitVecToNat mb : ℤ)) := fun hne ↦ by
    let f : Fin w → Bool := fun j ↦ (subMagCircuit w j).eval (Sum.elim ma mb)
    have hev : (fun k : Fin (w + 1) ↦ (intAddTwoMagCircuit w k).eval v) =
        fun k ↦ if hk : k.val < w then f ⟨k.val, hk⟩ else false := funext fun k ↦ by
      simp [hmag, show (sa == sb) = false by cases sa <;> cases sb <;> simp_all, f]
    rw [hev, bitVecToNat_zeroExtend (Nat.le_succ w) f, bitVecToNat_eval_subMagCircuit]
  rw [hsgn]; cases hsa : sa <;> cases hsb : sb
  · have hm : (fun k ↦ (intAddTwoMagCircuit w k).eval v) =
        fun k ↦ (addTwoCircuit w k).eval (Sum.elim ma mb) := funext fun k ↦ by
      simp [hmag, hsa, hsb]
    rw [hm]; simp only [beq_self_eq_true, ↓reduceIte, bitVecToInt_false,
      bitVecToNat_eval_addTwoCircuit, Nat.cast_add]
  · have hm := hm_sub (by simp [hsa, hsb])
    rw [bitVecToInt_def, hm, bitVecToInt_false, bitVecToInt_true, Int.natCast_natAbs]
    by_cases hle : bitVecToNat ma ≤ bitVecToNat mb
    · simp only [show (false == true) = false by decide, Bool.false_eq_true, ↓reduceIte, hle,
        abs_of_nonpos (by omega : (bitVecToNat ma : ℤ) - bitVecToNat mb ≤ 0)]; ring
    · simp only [show (false == true) = false by decide, Bool.false_eq_true, ↓reduceIte, hle,
        abs_of_nonneg (by omega : 0 ≤ (bitVecToNat ma : ℤ) - bitVecToNat mb)]; ring
  · have hm := hm_sub (by simp [hsa, hsb])
    rw [bitVecToInt_def, hm, bitVecToInt_true, bitVecToInt_false, Int.natCast_natAbs]
    by_cases hle : bitVecToNat ma ≤ bitVecToNat mb
    · simp only [show (true == false) = false by decide, Bool.false_eq_true, ↓reduceIte, hle,
        abs_of_nonpos (by omega : (bitVecToNat ma : ℤ) - bitVecToNat mb ≤ 0)]; ring
    · simp only [show (true == false) = false by decide, Bool.false_eq_true, ↓reduceIte, hle,
        abs_of_nonneg (by omega : 0 ≤ (bitVecToNat ma : ℤ) - bitVecToNat mb)]; ring
  · have hm : (fun k ↦ (intAddTwoMagCircuit w k).eval v) =
        fun k ↦ (addTwoCircuit w k).eval (Sum.elim ma mb) := funext fun k ↦ by
      simp [hmag, hsa, hsb]
    rw [hm]; simp only [beq_self_eq_true, ↓reduceIte, bitVecToInt_true,
      bitVecToNat_eval_addTwoCircuit, Nat.cast_add]; omega

end TwoOperandArithmetic

/-! ### 4. Unary block-sum, folded iterated addition, `TC0` bounds, and witnesses -/

section IteratedAddition

private def weightedWires (r b : ℕ) : List (Wire (Fin r × Fin b) 0) :=
  (List.finRange r).flatMap fun i ↦
    (List.finRange b).flatMap fun k ↦ List.replicate (2 ^ k.val) (.input (i, k))

private lemma length_weightedWires_le (r b : ℕ) : (weightedWires r b).length ≤ r * 2 ^ b := by
  have hb : (∑ k : Fin b, 2 ^ k.val) ≤ 2 ^ b := by
    clear r; induction b with
    | zero => simp
    | succ b ih =>
      rw [Fin.sum_univ_castSucc, pow_succ']; simp only [Fin.val_castSucc, Fin.val_last]; omega
  have hlen : (weightedWires r b).length = r * ∑ k : Fin b, 2 ^ k.val := by
    simp [weightedWires, List.length_flatMap, List.length_replicate, list_sum_map_finRange]
  rw [hlen]; exact Nat.mul_le_mul_left r hb

private lemma countP_weightedWires (r b : ℕ) (X : Fin r × Fin b → Bool) :
    (weightedWires r b).countP (fun w ↦ w.evalVal X Fin.elim0) =
      ∑ i : Fin r, bitVecToNat (fun k : Fin b ↦ X (i, k)) := by
  simp only [weightedWires, List.countP_flatMap, list_sum_map_finRange, bitVecToNat_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only [Function.comp_def]; rw [List.countP_flatMap, list_sum_map_finRange]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only [Function.comp_def]; rw [List.countP_replicate]; cases h : X (i, k) <;> simp [h]

private def geWeightedCircuit (r b v : ℕ) : ThresholdCircuit (Fin r × Fin b) :=
  gate1 (.atLeast v (weightedWires r b))

private lemma depth_geWeightedCircuit_le (r b v : ℕ) : (geWeightedCircuit r b v).depth ≤ 1 := by
  rw [geWeightedCircuit, depth_gate1, ThresholdGate.depthVal_atLeast]
  have hf : ∀ ws : List (Wire (Fin r × Fin b) 0), (∀ w ∈ ws, w.depthVal Fin.elim0 = 0) →
      (ws.map (Wire.depthVal Fin.elim0)).foldr max 0 = 0 := fun ws hw ↦ by
    induction ws with
    | nil => rfl
    | cons w ws ih =>
      simp only [List.map_cons, List.foldr_cons]
      rw [hw w List.mem_cons_self, ih fun u hu ↦ hw u (List.mem_cons_of_mem _ hu)]; rfl
  rw [hf (weightedWires r b) fun w hw ↦ by
    rcases List.mem_flatMap.mp hw with ⟨_, _, hw'⟩
    rcases List.mem_flatMap.mp hw' with ⟨_, _, hw''⟩
    rcases List.mem_replicate.mp hw'' with ⟨_, rfl⟩; rfl]

private def eqWeightedCircuit (r b v : ℕ) : ThresholdCircuit (Fin r × Fin b) :=
  conjList [geWeightedCircuit r b v, (geWeightedCircuit r b (v + 1)).compl]

/-- Depth-`≤ 4` threshold circuit computing bit `m` of `∑ i : Fin r, bitVecToNat (X i)`
of `r` `b`-bit numbers via unary `2^k` wire duplication. -/
def blockSumCircuit (r b : ℕ) (m : Fin (b + Nat.clog 2 (r + 1))) :
    ThresholdCircuit (Fin r × Fin b) :=
  disjList (((List.range (r * 2 ^ b + 1)).filter (·.testBit m.val)).map (eqWeightedCircuit r b))

/-- Combinational depth of `blockSumCircuit r b m` is at most `4`. -/
theorem depth_blockSumCircuit_le (r b : ℕ) (m : Fin (b + Nat.clog 2 (r + 1))) :
    (blockSumCircuit r b m).depth ≤ 4 := by
  rw [blockSumCircuit, disjList]
  refine le_trans (depth_atLeastList_le 1 _ (D := 3) fun C hC ↦ ?_) (by decide)
  rcases List.mem_map.mp hC with ⟨v, _, rfl⟩; rw [eqWeightedCircuit, conjList]
  refine le_trans (depth_atLeastList_le _ _ (D := 2) fun B hB ↦ ?_) (by decide)
  rcases List.mem_cons.mp hB with rfl | hB
  · exact le_trans (depth_geWeightedCircuit_le r b v) (by decide)
  · rcases List.mem_cons.mp hB with rfl | hB
    · rw [ThresholdCircuit.depth_compl]
      exact Nat.add_le_add_right (depth_geWeightedCircuit_le r b _) 1
    · exact absurd hB List.not_mem_nil

/-- Total gate-and-wire size of `blockSumCircuit r b m` is at most `4 * (r * 2 ^ b + 2) ^ 2`. -/
theorem totalSize_blockSumCircuit_le (r b : ℕ) (m : Fin (b + Nat.clog 2 (r + 1))) :
    (blockSumCircuit r b m).totalSize ≤ 4 * (r * 2 ^ b + 2) ^ 2 := by
  have hge : ∀ u : ℕ, (geWeightedCircuit r b u).totalSize ≤ 1 + r * 2 ^ b := fun u ↦ by
    rw [geWeightedCircuit, totalSize_gate1, ThresholdGate.arity_atLeast]
    exact Nat.add_le_add_left (length_weightedWires_le r b) 1
  have heq : ∀ v : ℕ, (eqWeightedCircuit r b v).totalSize ≤ 2 * (r * 2 ^ b) + 9 := fun v ↦ by
    rw [eqWeightedCircuit, conjList]
    refine le_trans (totalSize_atLeastList_le _ _ (S := 1 + r * 2 ^ b + 2) fun B hB ↦ ?_)
      (by simp; omega)
    rcases List.mem_cons.mp hB with rfl | hB
    · exact le_trans (hge v) (by omega)
    · rcases List.mem_cons.mp hB with rfl | hB
      · rw [ThresholdCircuit.totalSize_compl]; exact Nat.add_le_add_right (hge _) 2
      · exact absurd hB List.not_mem_nil
  have hlen : (((List.range (r * 2 ^ b + 1)).filter (·.testBit m.val)).map
      (eqWeightedCircuit r b)).length ≤ r * 2 ^ b + 1 := by
    rw [List.length_map]; exact le_trans (List.length_filter_le _ _) (by simp)
  rw [blockSumCircuit, disjList]
  refine le_trans (totalSize_atLeastList_le 1 _ (S := 2 * (r * 2 ^ b) + 9) fun C hC ↦ ?_) ?_
  · rcases List.mem_map.mp hC with ⟨v, _, rfl⟩; exact heq v
  · set M := r * 2 ^ b
    have hm := Nat.mul_le_mul_right (2 * M + 9) hlen
    nlinarith

/-- Exact arithmetic correctness of `blockSumCircuit`. -/
theorem bitVecToNat_eval_blockSumCircuit (r b : ℕ) (X : Fin r × Fin b → Bool) :
    bitVecToNat (fun m ↦ (blockSumCircuit r b m).eval X) =
      ∑ i : Fin r, bitVecToNat (fun k : Fin b ↦ X (i, k)) := by
  let S := ∑ i : Fin r, bitVecToNat (fun k : Fin b ↦ X (i, k))
  have hS_ub : S ≤ r * 2 ^ b :=
    le_trans (Finset.sum_le_sum fun i _ ↦ (bitVecToNat_lt_two_pow _).le) (by simp)
  have hS_lt : S < 2 ^ (b + Nat.clog 2 (r + 1)) := by
    have hpow : r + 1 ≤ 2 ^ Nat.clog 2 (r + 1) := Nat.le_pow_clog (by decide) (r + 1)
    have h2b : 0 < 2 ^ b := Nat.two_pow_pos b
    rw [pow_add, mul_comm (2 ^ b)]
    exact lt_of_le_of_lt hS_ub (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (by omega) h2b)
      (Nat.mul_le_mul_right (2 ^ b) hpow))
  have heq_eval : ∀ v : ℕ, (eqWeightedCircuit r b v).eval X = decide (S = v) := fun v ↦ by
    rw [eqWeightedCircuit, eval_conjList]
    simp only [List.all_cons, List.all_nil, Bool.and_true, ThresholdCircuit.eval_compl,
      geWeightedCircuit, eval_gate1, ThresholdGate.evalVal_atLeast, countP_weightedWires]
    apply Bool.eq_iff_iff.mpr; simp [S]; omega
  have hbit : ∀ m : Fin (b + Nat.clog 2 (r + 1)),
      (blockSumCircuit r b m).eval X = S.testBit m.val := fun m ↦ by
    rw [blockSumCircuit, eval_disjList, List.any_map]; apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.mem_filter, List.mem_range, Function.comp_def, heq_eval,
      decide_eq_true_eq]
    exact ⟨fun ⟨v, ⟨_, hv⟩, hSv⟩ ↦ hSv ▸ hv, fun h ↦ ⟨S, ⟨Nat.lt_succ_of_le hS_ub, h⟩, rfl⟩⟩
  have heq : (fun m ↦ (blockSumCircuit r b m).eval X) = natToBitVec (b + Nat.clog 2 (r + 1)) S :=
    funext fun m ↦ by rw [hbit m, natToBitVec_apply]
  rw [heq, bitVecToNat_natToBitVec_of_lt hS_lt]

/-- Folded constant-depth threshold circuit adding `K` `w`-bit unsigned integers into `(w + K)`
bits by iterating `addTwoCircuit`. -/
def addConstManyCircuit : (K w : ℕ) → Fin (w + K) → ThresholdCircuit (Fin K × Fin w)
  | 0, _, _ => ThresholdCircuit.const false
  | K + 1, w, k =>
    let prev : Fin (w + K) → ThresholdCircuit (Fin (K + 1) × Fin w) :=
      fun j ↦ (addConstManyCircuit K w j).mapInput (fun p ↦ (p.1.castSucc, p.2))
    let lastPad : Fin (w + K) → ThresholdCircuit (Fin (K + 1) × Fin w) := fun j ↦
      if hj : j.val < w then inputCircuit (Fin.last K, ⟨j.val, hj⟩)
      else ThresholdCircuit.const false
    composeSum (addTwoCircuit (w + K) k) prev lastPad

/-- Combinational depth of `addConstManyCircuit K w k` is at most `7 * K`. -/
theorem depth_addConstManyCircuit_le (K w : ℕ) (k : Fin (w + K)) :
    (addConstManyCircuit K w k).depth ≤ 7 * K := by
  induction K with
  | zero => simp [addConstManyCircuit]
  | succ K ih =>
    rw [addConstManyCircuit]
    have h1 : ∀ j : Fin (w + K),
        ((addConstManyCircuit K w j).mapInput (fun p ↦ (p.1.castSucc, p.2))).depth ≤ 7 * K :=
      fun j ↦ by rw [ThresholdCircuit.depth_mapInput]; exact ih j
    have h2 : ∀ j : Fin (w + K), (if hj : j.val < w then inputCircuit (Fin.last K, ⟨j.val, hj⟩)
        else ThresholdCircuit.const false :
        ThresholdCircuit (Fin (K + 1) × Fin w)).depth ≤ 0 := fun j ↦ by split_ifs <;> simp
    have h3 := depth_composeSum_le (addTwoCircuit (w + K) k) _ _ h1 h2
    have h4 := depth_addTwoCircuit_le (w + K) k; simp only [Nat.max_zero] at h3; omega

/-- Total gate-and-wire size of `addConstManyCircuit K w k` is at most `(w + K + 2) ^ (K + 4)`. -/
theorem totalSize_addConstManyCircuit_le (K w : ℕ) (k : Fin (w + K)) :
    (addConstManyCircuit K w k).totalSize ≤ (w + K + 2) ^ (K + 4) := by
  induction K with
  | zero => simp [addConstManyCircuit]
  | succ K ih =>
    rw [addConstManyCircuit, totalSize_composeSum]
    have hL : (∑ j : Fin (w + K), ((addConstManyCircuit K w j).mapInput
        (fun p ↦ (p.1.castSucc, p.2))).totalSize) ≤ (w + K) * (w + K + 2) ^ (K + 4) := by
      refine le_trans (Finset.sum_le_card_nsmul _ _ ((w + K + 2) ^ (K + 4)) fun j _ ↦ ?_)
        (by simp)
      rw [ThresholdCircuit.totalSize_mapInput]; exact ih j
    have hR : (∑ j : Fin (w + K), (if hj : j.val < w then
        inputCircuit (Fin.last K, ⟨j.val, hj⟩) else ThresholdCircuit.const false :
        ThresholdCircuit (Fin (K + 1) × Fin w)).totalSize) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by split_ifs <;> simp
    have hadd := totalSize_addTwoCircuit_le (w + K) k
    have hpow : (w + K + 2) ^ 4 ≤ (w + K + 2) ^ (K + 4) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hstep : (w + K) * (w + K + 2) ^ (K + 4) + 2 * (w + K + 2) ^ (K + 4) =
        (w + K + 2) ^ (K + 5) := by rw [pow_succ']; ring
    have hinc : (w + K + 2) ^ (K + 5) ≤ (w + (K + 1) + 2) ^ (K + 1 + 4) :=
      Nat.pow_le_pow_left (by omega) (K + 5)
    omega

/-- Exact arithmetic correctness of `addConstManyCircuit`. -/
theorem bitVecToNat_eval_addConstManyCircuit (K w : ℕ) (X : Fin K × Fin w → Bool) :
    bitVecToNat (fun k ↦ (addConstManyCircuit K w k).eval X) =
      ∑ q : Fin K, bitVecToNat (fun r ↦ X (q, r)) := by
  induction K with
  | zero => simp [addConstManyCircuit]
  | succ K ih =>
    have heval : ∀ k : Fin (w + (K + 1)), (addConstManyCircuit (K + 1) w k).eval X =
        (addTwoCircuit (w + K) k).eval (Sum.elim
          (fun j ↦ (addConstManyCircuit K w j).eval (fun p ↦ X (p.1.castSucc, p.2)))
          (fun j ↦ if hj : j.val < w then X (Fin.last K, ⟨j.val, hj⟩) else false)) := fun k ↦ by
      rw [addConstManyCircuit, eval_composeSum]; congr 1; ext s; cases s with
      | inl j => simp [Function.comp_def]
      | inr j => simp only [Sum.elim_inr]; split_ifs <;> simp
    have hfn : (fun k ↦ (addConstManyCircuit (K + 1) w k).eval X) = fun k ↦
        (addTwoCircuit (w + K) k).eval (Sum.elim
          (fun j ↦ (addConstManyCircuit K w j).eval (fun p ↦ X (p.1.castSucc, p.2)))
          (fun j ↦ if hj : j.val < w then X (Fin.last K, ⟨j.val, hj⟩) else false)) :=
      funext heval
    rw [hfn, bitVecToNat_eval_addTwoCircuit, ih (fun p ↦ X (p.1.castSucc, p.2)),
      bitVecToNat_zeroExtend (Nat.le_add_right w K) (fun r : Fin w ↦ X (Fin.last K, r)),
      Fin.sum_univ_castSucc]

private lemma sum_shiftBlock_eq (B K₀ b : ℕ) (hb : 0 < b) (S : Fin B → Fin (K₀ * b) → Bool) :
    (∑ s : Fin K₀, bitVecToNat (fun j : Fin ((B + K₀) * b) ↦
      if h : s.val ≤ j.val / b ∧ j.val / b - s.val < B then
        S ⟨j.val / b - s.val, h.2⟩
          ⟨s.val * b + j.val % b, by nlinarith [s.isLt, Nat.mod_lt j.val hb]⟩
      else false)) =
      ∑ q : Fin B, bitVecToNat (S q) * 2 ^ (q.val * b) := by
  have hs_eq : ∀ s : Fin K₀, bitVecToNat (fun j : Fin ((B + K₀) * b) ↦
      if h : s.val ≤ j.val / b ∧ j.val / b - s.val < B then
        S ⟨j.val / b - s.val, h.2⟩
          ⟨s.val * b + j.val % b, by nlinarith [s.isLt, Nat.mod_lt j.val hb]⟩
      else false) =
      ∑ q : Fin B, bitVecToNat (fun r : Fin b ↦ S q ⟨s.val * b + r.val, by
        nlinarith [s.isLt, r.isLt]⟩) * 2 ^ (s.val * b) * 2 ^ (q.val * b) := fun s ↦ by
    rw [bitVecToNat_eq_sum_blocks (B + K₀) b]
    have hblk : ∀ p : Fin (B + K₀), bitVecToNat (fun r : Fin b ↦
        if h : s.val ≤ (p.val * b + r.val) / b ∧ (p.val * b + r.val) / b - s.val < B then
          S ⟨(p.val * b + r.val) / b - s.val, h.2⟩
            ⟨s.val * b + (p.val * b + r.val) % b, by
              nlinarith [s.isLt, Nat.mod_lt (p.val * b + r.val) hb]⟩
        else false) * 2 ^ (p.val * b) =
        if h : s.val ≤ p.val ∧ p.val - s.val < B then
          bitVecToNat (fun r : Fin b ↦ S ⟨p.val - s.val, h.2⟩
            ⟨s.val * b + r.val, by nlinarith [s.isLt, r.isLt]⟩) * 2 ^ (p.val * b)
        else 0 := fun p ↦ by
      have hdiv : ∀ r : Fin b, (p.val * b + r.val) / b = p.val := fun r ↦ by
        rw [mul_comm, Nat.mul_add_div hb, Nat.div_eq_of_lt r.isLt, add_zero]
      have hmod : ∀ r : Fin b, (p.val * b + r.val) % b = r.val := fun r ↦ by
        rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
      by_cases h : s.val ≤ p.val ∧ p.val - s.val < B
      · split_ifs; congr 1; rw [bitVecToNat_def, bitVecToNat_def]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp only [hdiv r, hmod r]; split_ifs; rfl
      · split_ifs; convert zero_mul (2 ^ (p.val * b))
        rw [← bitVecToNat_const_false b]; congr 1; ext r
        simp only [hdiv r]; split_ifs; rfl
    simp_rw [hblk]
    let T : Finset (Fin (B + K₀)) := Finset.univ.filter fun p ↦ s.val ≤ p.val ∧ p.val - s.val < B
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Fin (B + K₀) ↦
      s.val ≤ p.val ∧ p.val - s.val < B),
      Finset.sum_eq_zero (s := Finset.univ.filter fun p : Fin (B + K₀) ↦
        ¬ (s.val ≤ p.val ∧ p.val - s.val < B)) fun p hp ↦ by
        have hp' := (Finset.mem_filter.mp hp).2; split_ifs; rfl, add_zero]
    refine (Finset.sum_bij' (s := Finset.univ) (t := T)
      (fun q _ ↦ ⟨q.val + s.val, by omega⟩)
      (fun p hp ↦ ⟨p.val - s.val, (Finset.mem_filter.mp hp).2.2⟩)
      (fun q _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [q.isLt]⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun q _ ↦ Fin.ext (by simp))
      (fun p hp ↦ Fin.ext (by have := (Finset.mem_filter.mp hp).2.1; simp only; omega))
      (fun q _ ↦ by
        have h : s.val ≤ (⟨q.val + s.val, by omega⟩ : Fin (B + K₀)).val ∧
            (⟨q.val + s.val, by omega⟩ : Fin (B + K₀)).val - s.val < B := by simp [q.isLt]
        split_ifs; rw [mul_assoc]; congr 1
        · exact congrArg (fun q' ↦ bitVecToNat fun r : Fin b ↦
              S q' ⟨s.val * b + r.val, by nlinarith [s.isLt, r.isLt]⟩)
            (Fin.ext (by simp))
        · simp only [add_mul, pow_add]; ring)).symm
  simp_rw [hs_eq]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp_rw [← Finset.sum_mul, ← bitVecToNat_eq_sum_blocks K₀ b (S q)]

end IteratedAddition

end BooleanCircuit

namespace Computability

open BooleanCircuit

/-- Uniform constant-depth polynomial-size (`TC0`) iterated addition for `r(n) ≤ (n + 2)^cr`
unsigned `w(n)`-bit integers with `w(n) ≤ (n + 2)^cw`. -/
theorem exists_tc0_iteratedAdd (r w : ℕ → ℕ) (cr cw : ℕ)
    (hr : ∀ n, r n ≤ (n + 2) ^ cr) (hw : ∀ n, w n ≤ (n + 2) ^ cw) :
    ∃ (d C : ℕ) (SumC : ∀ n, Fin (w n + Nat.clog 2 (r n + 1)) →
      ThresholdCircuit (Fin (r n) × Fin (w n))),
      (∀ n k, (SumC n k).depth ≤ d) ∧
      (∀ n k, (SumC n k).totalSize ≤ (n + 2) ^ C) ∧
      (∀ n (X : Fin (r n) × Fin (w n) → Bool),
        bitVecToNat (fun k ↦ (SumC n k).eval X) =
          ∑ i : Fin (r n), bitVecToNat (fun k ↦ X (i, k))) := by
  let K₀ := cr + 2
  have hK₀ : 0 < K₀ := by omega
  let b : ℕ → ℕ := fun n ↦ Nat.clog 2 (n + 2)
  have hb : ∀ n, 0 < b n := fun n ↦ by
    by_contra h0; have h0' : b n = 0 := Nat.eq_zero_of_not_pos h0
    have hle : n + 2 ≤ 2 ^ b n := Nat.le_pow_clog (by decide : 1 < 2) (n + 2)
    rw [h0', pow_zero] at hle; omega
  let B : ℕ → ℕ := fun n ↦ w n / b n + 1
  have hw_le_Bb : ∀ n, w n ≤ B n * b n := fun n ↦ by
    have := Nat.lt_mul_div_succ (w n) (hb n); dsimp only [B]; rw [mul_comm]; omega
  let L : ℕ → ℕ := fun n ↦ Nat.clog 2 (r n + 1)
  have hL_le : ∀ n, L n ≤ (cr + 1) * b n := fun n ↦ by
    have h1 : n + 2 ≤ 2 ^ b n := Nat.le_pow_clog (by decide) (n + 2)
    have h2 : r n ≤ 2 ^ (cr * b n) :=
      le_trans (hr n) (le_trans (Nat.pow_le_pow_left h1 cr) (by rw [← pow_mul, mul_comm]))
    have h3 : r n + 1 ≤ 2 ^ ((cr + 1) * b n) := by
      have h4 : 1 ≤ 2 ^ (cr * b n) := Nat.one_le_two_pow
      have h5 : cr * b n + 1 ≤ (cr + 1) * b n := by have := hb n; nlinarith
      exact le_trans (by omega : r n + 1 ≤ 2 * 2 ^ (cr * b n))
        (by rw [← pow_succ']; exact Nat.pow_le_pow_right (by decide) h5)
    exact Nat.clog_le_of_le_pow h3
  have hbL_le : ∀ n, b n + L n ≤ K₀ * b n := fun n ↦ by
    have := hL_le n; dsimp only [K₀]; nlinarith
  let W : ℕ → ℕ := fun n ↦ (B n + K₀) * b n
  have hout_le : ∀ n, w n + L n ≤ W n + K₀ := fun n ↦ by
    have h1 := hw_le_Bb n; have h2 := hL_le n; dsimp only [W, K₀]; nlinarith
  let blkSum : ∀ n, Fin (B n) → Fin (K₀ * b n) → ThresholdCircuit (Fin (r n) × Fin (w n)) :=
    fun n q u ↦
      if hu : u.val < b n + L n then
        composeProd (blockSumCircuit (r n) (b n) ⟨u.val, hu⟩) fun i r_idx ↦
          if h : q.val * b n + r_idx.val < w n then inputCircuit (i, ⟨q.val * b n + r_idx.val, h⟩)
          else ThresholdCircuit.const false
      else ThresholdCircuit.const false
  let shiftBlk : ∀ n, Fin K₀ → Fin (W n) → ThresholdCircuit (Fin (r n) × Fin (w n)) :=
    fun n s j ↦
      if h : s.val ≤ j.val / b n ∧ j.val / b n - s.val < B n then
        blkSum n ⟨j.val / b n - s.val, h.2⟩
          ⟨s.val * b n + j.val % b n, by nlinarith [s.isLt, Nat.mod_lt j.val (hb n)]⟩
      else ThresholdCircuit.const false
  let rawOut : ∀ n, Fin (W n + K₀) → ThresholdCircuit (Fin (r n) × Fin (w n)) := fun n k ↦
    composeProd (addConstManyCircuit K₀ (W n) k) (shiftBlk n)
  let SumC : ∀ n, Fin (w n + L n) → ThresholdCircuit (Fin (r n) × Fin (w n)) := fun n k ↦
    rawOut n ⟨k.val, lt_of_lt_of_le k.isLt (hout_le n)⟩
  let cBK := max cw (K₀ + 1) + 1; let cW := cBK + 1; let cW2 := max cW (K₀ + 2) + 1
  let Cblk := 2 * cr + 8; let C := max (K₀ + cW + Cblk) (cW2 * (K₀ + 4)) + 1
  refine ⟨7 * K₀ + 4, C, SumC, fun n k ↦ ?_, fun n k ↦ ?_, fun n X ↦ ?_⟩
  · have hblkD : ∀ q u, (blkSum n q u).depth ≤ 4 := fun q u ↦ by
      dsimp only [blkSum]; split_ifs with hu
      · refine le_trans (depth_composeProd_le _ _ (d := 0) fun _ _ ↦ by split_ifs <;> simp)
          (Nat.add_le_add_right (depth_blockSumCircuit_le _ _ _) 0)
      · simp
    have hsD : ∀ s j, (shiftBlk n s j).depth ≤ 4 := fun s j ↦ by
      dsimp only [shiftBlk]; split_ifs <;> simp [hblkD]
    exact le_trans (depth_composeProd_le _ _ hsD)
      (Nat.add_le_add_right (depth_addConstManyCircuit_le K₀ (W n) _) 4)
  · have h2b : 2 ^ b n ≤ (n + 2) ^ 2 := by simpa using two_pow_clog_sq_bound 1 0 n
    have hbn : b n ≤ n + 2 :=
      Nat.clog_le_of_le_pow (by have := Nat.lt_two_pow_self (n := n + 2); omega)
    have hBn : B n ≤ (n + 2) ^ cw + 1 := by
      have hdiv := Nat.div_le_self (w n) (b n); have hwn := hw n; change w n / b n + 1 ≤ _; omega
    have hBK : B n + K₀ ≤ (n + 2) ^ cBK :=
      le_trans (by omega : B n + K₀ ≤ (n + 2) ^ cw + (K₀ + 1))
        (poly_sum_le_pow (le_refl _) (poly_const_le_pow (K₀ + 1) n))
    have hW_poly : W n ≤ (n + 2) ^ cW := by
      change (B n + K₀) * b n ≤ (n + 2) ^ (cBK + 1); rw [pow_succ]; exact Nat.mul_le_mul hBK hbn
    have hW2_poly : W n + K₀ + 2 ≤ (n + 2) ^ cW2 :=
      le_trans (by omega : W n + K₀ + 2 ≤ (n + 2) ^ cW + (K₀ + 2))
        (poly_sum_le_pow (le_refl _) (poly_const_le_pow (K₀ + 2) n))
    have hadd_sz : (addConstManyCircuit K₀ (W n)
        ⟨k.val, lt_of_lt_of_le k.isLt (hout_le n)⟩).totalSize ≤ (n + 2) ^ (cW2 * (K₀ + 4)) := by
      refine le_trans (totalSize_addConstManyCircuit_le K₀ (W n) _) ?_
      rw [pow_mul]; exact Nat.pow_le_pow_left hW2_poly (K₀ + 4)
    have hblk_sz : ∀ q u, (blkSum n q u).totalSize ≤ (n + 2) ^ Cblk := fun q u ↦ by
      dsimp only [blkSum]; split_ifs with hu
      · refine le_trans (totalSize_composeProd_le _ _ (S := 0) fun _ _ ↦ by
          split_ifs <;> simp) ?_
        simp only [mul_zero, zero_add]
        refine le_trans (totalSize_blockSumCircuit_le (r n) (b n) _) ?_
        have hrb : r n * 2 ^ b n ≤ (n + 2) ^ (cr + 2) := by
          rw [pow_add]; exact Nat.mul_le_mul (hr n) h2b
        have hrb2 : r n * 2 ^ b n + 2 ≤ (n + 2) ^ (cr + 3) := by
          have := poly_sum_le_pow hrb (by rw [pow_one]; omega : 2 ≤ (n + 2) ^ 1)
          rwa [show max (cr + 2) 1 + 1 = cr + 3 by omega] at this
        have hsq : (r n * 2 ^ b n + 2) ^ 2 ≤ (n + 2) ^ (2 * (cr + 3)) := by
          rw [mul_comm 2 (cr + 3), pow_mul]; exact Nat.pow_le_pow_left hrb2 2
        have hm := Nat.mul_le_mul (Nat.pow_le_pow_left (by omega : 2 ≤ n + 2) 2) hsq
        rwa [show 2 ^ 2 = 4 by decide, ← pow_add, show 2 + 2 * (cr + 3) = Cblk by omega] at hm
      · simp
    have hs_sz : ∀ s j, (shiftBlk n s j).totalSize ≤ (n + 2) ^ Cblk := fun s j ↦ by
      dsimp only [shiftBlk]; split_ifs <;> simp [hblk_sz]
    refine le_trans (totalSize_composeProd_le _ _ hs_sz) ?_
    have hKW : K₀ * W n * (n + 2) ^ Cblk ≤ (n + 2) ^ (K₀ + cW + Cblk) := by
      have h1 : K₀ * W n ≤ (n + 2) ^ (K₀ + cW) := by
        rw [pow_add]; exact Nat.mul_le_mul (poly_const_le_pow K₀ n) hW_poly
      have h2 := Nat.mul_le_mul_right ((n + 2) ^ Cblk) h1; rwa [← pow_add] at h2
    exact le_trans (Nat.add_le_add hKW hadd_sz) (poly_sum_le_pow (le_refl _) (le_refl _))
  · let slice : Fin (r n) → Fin (B n) → Fin (b n) → Bool := fun i q r_idx ↦
      if h : q.val * b n + r_idx.val < w n then X (i, ⟨q.val * b n + r_idx.val, h⟩) else false
    let S : Fin (B n) → Fin (K₀ * b n) → Bool := fun q u ↦ (blkSum n q u).eval X
    have hSq : ∀ q : Fin (B n), bitVecToNat (S q) = ∑ i : Fin (r n), bitVecToNat (slice i q) :=
      fun q ↦ by
        let Sshort : Fin (b n + L n) → Bool := fun m ↦
          (blockSumCircuit (r n) (b n) m).eval (fun p ↦ slice p.1 q p.2)
        have hSeq : S q = fun u ↦
            if hu : u.val < b n + L n then Sshort ⟨u.val, hu⟩ else false := by
          ext u; dsimp only [S, blkSum]; split_ifs with hu
          · rw [eval_composeProd]; congr 1; ext p; rcases p with ⟨i, r_idx⟩
            dsimp only [slice]; split_ifs <;> simp
          · simp
        rw [hSeq, bitVecToNat_zeroExtend (hbL_le n) Sshort, bitVecToNat_eval_blockSumCircuit]
    have hraw : bitVecToNat (fun k : Fin (W n + K₀) ↦ (rawOut n k).eval X) =
        ∑ i : Fin (r n), bitVecToNat (fun k ↦ X (i, k)) := by
      have hev : (fun k : Fin (W n + K₀) ↦ (rawOut n k).eval X) = fun k ↦
          (addConstManyCircuit K₀ (W n) k).eval (fun p ↦
            if h : p.1.val ≤ p.2.val / b n ∧ p.2.val / b n - p.1.val < B n then
              S ⟨p.2.val / b n - p.1.val, h.2⟩
                ⟨p.1.val * b n + p.2.val % b n,
                  by nlinarith [p.1.isLt, Nat.mod_lt p.2.val (hb n)]⟩
            else false) := by
        ext k; rw [eval_composeProd]; congr 1; ext p
        dsimp only [shiftBlk, S]; split_ifs <;> simp
      rw [hev, bitVecToNat_eval_addConstManyCircuit, sum_shiftBlock_eq (B n) K₀ (b n) (hb n) S]
      simp_rw [hSq, Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact (bitVecToNat_eq_sum_blocks_pad (hw_le_Bb n) (fun k ↦ X (i, k))).symm
    let tot := ∑ i : Fin (r n), bitVecToNat (fun k ↦ X (i, k))
    have htot_lt : tot < 2 ^ (w n + L n) := by
      have hle_i : ∀ i : Fin (r n), bitVecToNat (fun k ↦ X (i, k)) ≤ 2 ^ w n - 1 := fun i ↦ by
        have := bitVecToNat_lt_two_pow (fun k ↦ X (i, k)); omega
      have hsum_le : tot ≤ r n * (2 ^ w n - 1) :=
        le_trans (Finset.sum_le_sum fun i _ ↦ hle_i i) (by simp)
      have h2w : 1 ≤ 2 ^ w n := Nat.one_le_two_pow
      have hlt_r : r n * (2 ^ w n - 1) < (r n + 1) * 2 ^ w n := by
        rw [Nat.mul_sub_left_distrib, mul_one, add_mul, one_mul]
        have : r n ≤ r n * 2 ^ w n := Nat.le_mul_of_pos_right _ h2w; omega
      have hpow : r n + 1 ≤ 2 ^ L n := Nat.le_pow_clog (by decide) (r n + 1)
      rw [pow_add, mul_comm (2 ^ w n)]
      exact lt_of_le_of_lt hsum_le (lt_of_lt_of_le hlt_r (Nat.mul_le_mul_right _ hpow))
    have hSumC_eq : (fun k : Fin (w n + L n) ↦ (SumC n k).eval X) =
        natToBitVec (w n + L n) tot := by
      ext k
      have hk := congrFun (natToBitVec_bitVecToNat (fun m : Fin (W n + K₀) ↦ (rawOut n m).eval X))
        ⟨k.val, lt_of_lt_of_le k.isLt (hout_le n)⟩
      rw [hraw] at hk; exact hk.symm
    rw [hSumC_eq, bitVecToNat_natToBitVec_of_lt htot_lt]

/-- Uniform constant-depth polynomial-size (`TC0`) iterated addition for `r(n) ≤ (n + 2)^cr`
signed-magnitude `w(n)`-bit integers with `w(n) ≤ (n + 2)^cw`. -/
theorem exists_tc0_intIteratedAdd (r w : ℕ → ℕ) (cr cw : ℕ)
    (hr : ∀ n, r n ≤ (n + 2) ^ cr) (hw : ∀ n, w n ≤ (n + 2) ^ cw) :
    ∃ (d C : ℕ)
      (SignC : ∀ n, ThresholdCircuit (Fin (r n) × (Unit ⊕ Fin (w n))))
      (MagC : ∀ n, Fin (w n + Nat.clog 2 (r n + 1)) →
        ThresholdCircuit (Fin (r n) × (Unit ⊕ Fin (w n)))),
      (∀ n, (SignC n).depth ≤ d) ∧
      (∀ n k, (MagC n k).depth ≤ d) ∧
      (∀ n, (SignC n).totalSize ≤ (n + 2) ^ C) ∧
      (∀ n k, (MagC n k).totalSize ≤ (n + 2) ^ C) ∧
      (∀ n (s : Fin (r n) → Bool) (mag : Fin (r n) → Fin (w n) → Bool),
        let X : Fin (r n) × (Unit ⊕ Fin (w n)) → Bool := fun p ↦ signedInput (s p.1) (mag p.1) p.2
        bitVecToInt ((SignC n).eval X) (fun k ↦ (MagC n k).eval X) =
          ∑ i : Fin (r n), bitVecToInt (s i) (mag i)) := by
  obtain ⟨d₀, C₀, SumC, hdep₀, hsz₀, heval₀⟩ := exists_tc0_iteratedAdd r w cr cw hr hw
  let W : ℕ → ℕ := fun n ↦ w n + Nat.clog 2 (r n + 1)
  let posMask : ∀ n, Fin (r n) → Fin (w n) →
      ThresholdCircuit (Fin (r n) × (Unit ⊕ Fin (w n))) := fun n i k ↦
    comp3 (fun t ↦ !(t 0) && t 1)
      (inputCircuit (i, .inl ())) (inputCircuit (i, .inr k)) (ThresholdCircuit.const false)
  let negMask : ∀ n, Fin (r n) → Fin (w n) →
      ThresholdCircuit (Fin (r n) × (Unit ⊕ Fin (w n))) := fun n i k ↦
    comp3 (fun t ↦ t 0 && t 1)
      (inputCircuit (i, .inl ())) (inputCircuit (i, .inr k)) (ThresholdCircuit.const false)
  let PosC : ∀ n, Fin (W n) → ThresholdCircuit (Fin (r n) × (Unit ⊕ Fin (w n))) := fun n q ↦
    composeProd (SumC n q) (posMask n)
  let NegC : ∀ n, Fin (W n) → ThresholdCircuit (Fin (r n) × (Unit ⊕ Fin (w n))) := fun n q ↦
    composeProd (SumC n q) (negMask n)
  let SignC : ∀ n, ThresholdCircuit (Fin (r n) × (Unit ⊕ Fin (w n))) := fun n ↦
    (composeSum (leCircuit (W n)) (NegC n) (PosC n)).compl
  let MagC : ∀ n, Fin (W n) → ThresholdCircuit (Fin (r n) × (Unit ⊕ Fin (w n))) := fun n k ↦
    composeSum (subMagCircuit (W n) k) (PosC n) (NegC n)
  let cW := max cw (cr + 1) + 1; let C₁ := max (cr + cw + 8) C₀ + 1
  let cW2 := max cW 1 + 1; let C := max (cW + C₁ + 1) (6 * cW2 + 6) + 2
  have hmaskD : ∀ (f : (Fin 3 → Bool) → Bool) n q, (composeProd (SumC n q) fun i k ↦
      comp3 f (inputCircuit (i, Sum.inl ())) (inputCircuit (i, Sum.inr k))
        (ThresholdCircuit.const false)).depth ≤ d₀ + 3 := fun f n q ↦
    le_trans (depth_composeProd_le _ _ (d := 3) fun i k ↦
      depth_comp3_le _ _ _ _ (by simp) (by simp) (by simp)) (Nat.add_le_add_right (hdep₀ n q) 3)
  have hW_poly : ∀ n, W n ≤ (n + 2) ^ cW := fun n ↦ by
    have hclog := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := r n + 1)).le
    have hr1 : r n + 1 ≤ (n + 2) ^ (cr + 1) := by
      have := poly_sum_le_pow (hr n) (by simp : 1 ≤ (n + 2) ^ 0); rwa [Nat.max_zero] at this
    exact le_trans (Nat.add_le_add (hw n) (le_trans hclog hr1))
      (poly_sum_le_pow (le_refl _) (le_refl _))
  have hW2_poly : ∀ n, W n + 2 ≤ (n + 2) ^ cW2 := fun n ↦
    poly_sum_le_pow (hW_poly n) (by rw [pow_one]; omega : 2 ≤ (n + 2) ^ 1)
  have hmask_sz : ∀ n (M : Fin (W n) → ThresholdCircuit (Fin (r n) × (Unit ⊕ Fin (w n)))),
      (∀ q, ∃ f, M q = composeProd (SumC n q) fun i k ↦ comp3 f (inputCircuit (i, .inl ()))
        (inputCircuit (i, .inr k)) (ThresholdCircuit.const false)) →
      ∀ q, (M q).totalSize ≤ (n + 2) ^ C₁ := fun n M hM q ↦ by
    rcases hM q with ⟨f, hEq⟩; rw [hEq]
    refine le_trans (totalSize_composeProd_le _ _ (S := 144) fun i k ↦
      le_trans (totalSize_comp3_le _ _ _ _) (by simp)) ?_
    have h144 : 144 ≤ (n + 2) ^ 8 :=
      le_trans (by decide : 144 ≤ 2 ^ 8) (Nat.pow_le_pow_left (by omega) 8)
    have hmul : r n * w n * 144 ≤ (n + 2) ^ (cr + cw + 8) := by
      have := Nat.mul_le_mul (Nat.mul_le_mul (hr n) (hw n)) h144
      rwa [← pow_add, ← pow_add] at this
    exact le_trans (Nat.add_le_add hmul (hsz₀ n q)) (poly_sum_le_pow (le_refl _) (le_refl _))
  have hsum_sz : ∀ n, (∑ q : Fin (W n), (PosC n q).totalSize) +
      (∑ q : Fin (W n), (NegC n q).totalSize) ≤ (n + 2) ^ (cW + C₁ + 1) := fun n ↦ by
    have hp := hmask_sz n (PosC n) fun q ↦ ⟨fun t ↦ !(t 0) && t 1, rfl⟩
    have hn := hmask_sz n (NegC n) fun q ↦ ⟨fun t ↦ t 0 && t 1, rfl⟩
    have s1 : (∑ q : Fin (W n), (PosC n q).totalSize) ≤ W n * (n + 2) ^ C₁ :=
      le_trans (Finset.sum_le_sum fun q _ ↦ hp q) (by simp)
    have s2 : (∑ q : Fin (W n), (NegC n q).totalSize) ≤ W n * (n + 2) ^ C₁ :=
      le_trans (Finset.sum_le_sum fun q _ ↦ hn q) (by simp)
    have hW1 : W n * (n + 2) ^ C₁ ≤ (n + 2) ^ (cW + C₁) := by
      have := Nat.mul_le_mul_right ((n + 2) ^ C₁) (hW_poly n); rwa [← pow_add] at this
    have hsum2 : (n + 2) ^ (cW + C₁) + (n + 2) ^ (cW + C₁) ≤ (n + 2) ^ (cW + C₁ + 1) := by
      have := poly_sum_le_pow (le_refl ((n + 2) ^ (cW + C₁))) (le_refl ((n + 2) ^ (cW + C₁)))
      rwa [max_self] at this
    omega
  have h40 : ∀ n, 40 ≤ (n + 2) ^ 6 := fun n ↦
    le_trans (by decide : 40 ≤ 2 ^ 6) (Nat.pow_le_pow_left (by omega) 6)
  refine ⟨d₀ + 21, C, SignC, MagC, fun n ↦ ?_, fun n k ↦ ?_, fun n ↦ ?_, fun n k ↦ ?_,
    fun n s mag ↦ ?_⟩
  · dsimp only [SignC]; rw [ThresholdCircuit.depth_compl]
    have hd := depth_composeSum_le (leCircuit (W n)) (NegC n) (PosC n)
      (hmaskD _ n) (hmaskD _ n)
    have hle := depth_leCircuit_le (W n); simp only [max_self] at hd; omega
  · dsimp only [MagC]
    have hd := depth_composeSum_le (subMagCircuit (W n) k) (PosC n) (NegC n)
      (hmaskD _ n) (hmaskD _ n)
    have hsub := depth_subMagCircuit_le (W n) k; simp only [max_self] at hd; omega
  · dsimp only [SignC]; rw [ThresholdCircuit.totalSize_compl, totalSize_composeSum]
    have h3 : (W n + 2) ^ 3 ≤ (n + 2) ^ (6 * cW2) := by
      have : (W n + 2) ^ 3 ≤ (W n + 2) ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
      rw [mul_comm 6 cW2, pow_mul]; exact le_trans this (Nat.pow_le_pow_left (hW2_poly n) 6)
    have hle_sz : (leCircuit (W n)).totalSize ≤ (n + 2) ^ (6 * cW2 + 6) := by
      have hm := Nat.mul_le_mul (h40 n) h3; rw [← pow_add, add_comm 6 (6 * cW2)] at hm
      exact le_trans (totalSize_leCircuit_le (W n)) hm
    have hsum_comm : (∑ q : Fin (W n), (NegC n q).totalSize) +
        (∑ q : Fin (W n), (PosC n q).totalSize) ≤ (n + 2) ^ (cW + C₁ + 1) := by
      rw [add_comm (∑ q, (NegC n q).totalSize)]; exact hsum_sz n
    have h12 := poly_sum_le_pow hsum_comm hle_sz
    have hadd2 : (n + 2) ^ (max (cW + C₁ + 1) (6 * cW2 + 6) + 1) + 2 ≤ (n + 2) ^ C :=
      (poly_sum_le_pow (le_refl _) (by rw [pow_one]; omega : 2 ≤ (n + 2) ^ 1)).trans
        (Nat.pow_le_pow_right (by omega) (by omega))
    exact le_trans (Nat.add_le_add_right h12 2) hadd2
  · dsimp only [MagC]; rw [totalSize_composeSum]
    have h6 : (W n + 2) ^ 6 ≤ (n + 2) ^ (6 * cW2) := by
      rw [mul_comm 6 cW2, pow_mul]; exact Nat.pow_le_pow_left (hW2_poly n) 6
    have hsub_sz : (subMagCircuit (W n) k).totalSize ≤ (n + 2) ^ (6 * cW2 + 6) := by
      have hm := Nat.mul_le_mul (h40 n) h6; rw [← pow_add, add_comm 6 (6 * cW2)] at hm
      exact le_trans (totalSize_subMagCircuit_le (W n) k) hm
    exact (poly_sum_le_pow (hsum_sz n) hsub_sz).trans (Nat.pow_le_pow_right (by omega) (by omega))
  · dsimp only
    let X : Fin (r n) × (Unit ⊕ Fin (w n)) → Bool := fun p ↦ signedInput (s p.1) (mag p.1) p.2
    let posV : Fin (W n) → Bool := fun q ↦ (PosC n q).eval X
    let negV : Fin (W n) → Bool := fun q ↦ (NegC n q).eval X
    have hpos : bitVecToNat posV =
        ∑ i : Fin (r n), if !(s i) then bitVecToNat (mag i) else 0 := by
      have hev : posV = fun q ↦ (SumC n q).eval (fun p ↦ !(s p.1) && mag p.1 p.2) := by
        ext q; dsimp only [posV, PosC]; rw [eval_composeProd]; congr 1; ext ⟨i, j⟩
        simp [posMask, eval_comp3, X]
      rw [hev, heval₀]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; cases hsi : s i <;> simp [hsi]
    have hneg : bitVecToNat negV = ∑ i : Fin (r n), if s i then bitVecToNat (mag i) else 0 := by
      have hev : negV = fun q ↦ (SumC n q).eval (fun p ↦ s p.1 && mag p.1 p.2) := by
        ext q; dsimp only [negV, NegC]; rw [eval_composeProd]; congr 1; ext ⟨i, j⟩
        simp [negMask, eval_comp3, X]
      rw [hev, heval₀]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; cases hsi : s i <;> simp [hsi]
    have hsgn : (SignC n).eval X = decide (bitVecToNat posV < bitVecToNat negV) := by
      dsimp only [SignC]; rw [ThresholdCircuit.eval_compl, eval_composeSum, eval_leCircuit]
      change (!decide (bitVecToNat negV ≤ bitVecToNat posV)) =
        decide (bitVecToNat posV < bitVecToNat negV)
      by_cases h : bitVecToNat negV ≤ bitVecToNat posV <;> simp [h]; omega
    have hmag : bitVecToNat (fun k ↦ (MagC n k).eval X) =
        Int.natAbs ((bitVecToNat posV : ℤ) - (bitVecToNat negV : ℤ)) := by
      have hev : (fun k ↦ (MagC n k).eval X) = fun k ↦
          (subMagCircuit (W n) k).eval (Sum.elim posV negV) := by
        ext k; dsimp only [MagC]; rw [eval_composeSum]
      rw [hev, bitVecToNat_eval_subMagCircuit]
    have hsum : (bitVecToNat posV : ℤ) - (bitVecToNat negV : ℤ) =
        ∑ i : Fin (r n), bitVecToInt (s i) (mag i) := by
      rw [hpos, hneg, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; cases s i <;> simp [bitVecToInt_def]
    rw [← hsum, hsgn, bitVecToInt_def, hmag]
    clear hsum hpos hneg
    by_cases hlt : bitVecToNat posV < bitVecToNat negV
    · simp only [hlt, decide_true, ↓reduceIte, Int.natCast_natAbs,
        abs_of_neg (by omega : (bitVecToNat posV : ℤ) - bitVecToNat negV < 0)]; exact neg_neg _
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, Int.natCast_natAbs,
        abs_of_nonneg (by omega : 0 ≤ (bitVecToNat posV : ℤ) - bitVecToNat negV)]

/-- Concrete witness: `addTwoCircuit 3` sums `5` and `6` to `11` in combinational depth `≤ 7`. -/
theorem addTwo_threeBit_witness :
    let a : Fin 3 → Bool := fun k ↦ k.val ≠ 1
    let b : Fin 3 → Bool := fun k ↦ k.val ≠ 0
    bitVecToNat (fun k ↦ (addTwoCircuit 3 k).eval (Sum.elim a b)) = 11 ∧
      ∀ k, (addTwoCircuit 3 k).depth ≤ 7 := by
  refine ⟨?_, depth_addTwoCircuit_le 3⟩
  rw [bitVecToNat_eval_addTwoCircuit]; decide

/-- Concrete witness: `blockSumCircuit 4 3` sums four `3`-bit numbers (`3 + 5 + 6 + 7 = 21`) in
combinational depth `≤ 4`. -/
theorem blockSum_four_threeBit_witness :
    let xs : Fin 4 → Fin 3 → Bool := fun i k ↦ match i.val with
      | 0 => k.val < 2 | 1 => k.val ≠ 1 | 2 => k.val ≠ 0 | _ => true
    bitVecToNat (fun m ↦ (blockSumCircuit 4 3 m).eval (fun p ↦ xs p.1 p.2)) = 21 ∧
      ∀ m, (blockSumCircuit 4 3 m).depth ≤ 4 := by
  refine ⟨?_, depth_blockSumCircuit_le 4 3⟩
  rw [bitVecToNat_eval_blockSumCircuit]; decide

end Computability
