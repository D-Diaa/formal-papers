module

public import PaperLib.Computability.Complexity.RatPoly.Encoding

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Binary Natural and Signed Integer Arithmetic

This module constructs polynomial-time LSB-first binary arithmetic on `List Bool`
(`Computability.decodeBinaryBits`,
`Computability.addBinaryNatBits`, `Computability.subBinaryNatBits`,
`Computability.leBinaryNatBits`, `Computability.mulBinaryNatBits`) together with polynomial-time
combinators for integer-valued functions into `Computability.encodeBinaryRat` (`(z x : ℚ)`),
division of integers by `2` (`(z x : ℚ) / 2`), and bounded sums and products.

## Main declarations

- `Computability.decodeBinaryBits`, `Computability.decodeBinaryBits_encodeBinaryNat`,
  `Computability.length_encodeBinaryNat_le_of_lt_pow_two`.
- `Computability.addBinaryNatBits`, `Computability.subBinaryNatBits`,
  `Computability.leBinaryNatBits`, `Computability.mulBinaryNatBits`, and their
  `ComputableInPolyTime` theorems.
- `Computability.unpairBinaryNatBits`, `Computability.computableInPolyTime_rat_isNeg`,
  `Computability.computableInPolyTime_rat_numAbsBits`,
  `Computability.computableInPolyTime_rat_denBits`,
  `Computability.computableInPolyTime_encodeBinaryNat_sum_range`,
  `Computability.computableInPolyTime_encodeBinaryNat_prod_range`.
- `Computability.signedBitsToRat`, `Computability.computableInPolyTime_signedBitsToRat`,
  `Computability.computableInPolyTime_intCast_const`,
  `Computability.computableInPolyTime_intCast_of_natBits`,
  `Computability.computableInPolyTime_intCast_neg`,
  `Computability.computableInPolyTime_intCast_add`,
  `Computability.computableInPolyTime_intCast_sub`,
  `Computability.computableInPolyTime_intCast_mul`,
  `Computability.computableInPolyTime_intCast_half`,
  `Computability.computableInPolyTime_intCast_sum_range`.
-/

public section

namespace Computability

private lemma pfst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma psnd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma pconst {α β αΓ βΓ : Type} [Finite αΓ] {ea : α → List αΓ} {eb : β → List βΓ}
    (b : β) : ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

/-! ### Section 1: LSB-First Binary Decoding and Trailing-Zero Stripping -/

/-- LSB-first natural-number evaluation of a bit-list `bs : List Bool`. -/
def decodeBinaryBits : List Bool → ℕ
  | [] => 0
  | b :: bs => cond b 1 0 + 2 * decodeBinaryBits bs

/-- Definitional equality for `decodeBinaryBits`. -/
lemma decodeBinaryBits_def (bs : List Bool) : decodeBinaryBits bs =
    match bs with
    | [] => 0
    | b :: rest => cond b 1 0 + 2 * decodeBinaryBits rest := by
  cases bs <;> rfl

@[simp, grind =] lemma decodeBinaryBits_nil : decodeBinaryBits [] = 0 := by rfl

@[simp, grind =] lemma decodeBinaryBits_cons (b : Bool) (bs : List Bool) :
    decodeBinaryBits (b :: bs) = cond b 1 0 + 2 * decodeBinaryBits bs := by rfl

@[simp, grind =] lemma decodeBinaryBits_append (a b : List Bool) :
    decodeBinaryBits (a ++ b) = decodeBinaryBits a + 2 ^ a.length * decodeBinaryBits b := by
  induction a with
  | nil => simp
  | cons bit rest ih => simp [ih, pow_succ']; ring

@[simp, grind =] lemma decodeBinaryBits_replicate_false (k : ℕ) :
    decodeBinaryBits (List.replicate k false) = 0 := by
  induction k with | zero => rfl | succ _ ih => simp [List.replicate_succ, ih]

/-- `decodeBinaryBits bs` is strictly bounded by `2 ^ bs.length`. -/
theorem decodeBinaryBits_lt_pow_two (bs : List Bool) : decodeBinaryBits bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp
  | cons b rest ih => cases b <;> (simp [pow_succ']; omega)

/-- `decodeBinaryBits` is a left inverse to `encodeBinaryNat`. -/
@[simp, grind =] theorem decodeBinaryBits_encodeBinaryNat (n : ℕ) :
    decodeBinaryBits (encodeBinaryNat n) = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp [encodeBinaryNat_def]
    · rw [encodeBinaryNat_eq_cons_of_ne n hn, decodeBinaryBits_cons,
        ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide))]
      by_cases hmod : n % 2 = 1 <;> [simp [hmod]; simp [hmod]] <;> omega

/-- If `n < 2 ^ k`, then `(encodeBinaryNat n).length ≤ k`. -/
theorem length_encodeBinaryNat_le_of_lt_pow_two {n k : ℕ} (h : n < 2 ^ k) :
    (encodeBinaryNat n).length ≤ k := by
  induction k generalizing n with
  | zero =>
    have hn0 : n = 0 := by omega
    subst hn0; simp [encodeBinaryNat_def]
  | succ k ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp [encodeBinaryNat_def]
    · rw [encodeBinaryNat_eq_cons_of_ne n hn, List.length_cons]
      have hdiv : n / 2 < 2 ^ k := by rw [pow_succ'] at h; omega
      exact Nat.succ_le_succ (ih hdiv)

private lemma encodeBinaryNat_decode_append_true (bs : List Bool) :
    encodeBinaryNat (decodeBinaryBits (bs ++ [true])) = bs ++ [true] := by
  induction bs with
  | nil => simp [encodeBinaryNat_def, Nat.one_bits]
  | cons b rest ih =>
    have hpos : 0 < decodeBinaryBits (rest ++ [true]) := by
      rw [decodeBinaryBits_append]; simp
    have hne : decodeBinaryBits (b :: (rest ++ [true])) ≠ 0 := by
      simp only [decodeBinaryBits_cons]; cases b <;> omega
    rw [List.cons_append, encodeBinaryNat_eq_cons_of_ne _ hne]
    cases b
    · simp only [decodeBinaryBits_cons, Bool.cond_false, zero_add]
      rw [show (2 * decodeBinaryBits (rest ++ [true])) % 2 = 0 by omega,
        show 2 * decodeBinaryBits (rest ++ [true]) / 2 = decodeBinaryBits (rest ++ [true]) by omega,
        ih]
      rfl
    · simp only [decodeBinaryBits_cons, Bool.cond_true]
      rw [show (1 + 2 * decodeBinaryBits (rest ++ [true])) % 2 = 1 by omega,
        show (1 + 2 * decodeBinaryBits (rest ++ [true])) / 2 =
          decodeBinaryBits (rest ++ [true]) by omega, ih]
      rfl

/-- Strips trailing `false` bits from `bs : List Bool`, producing `encodeBinaryNat` normal form. -/
private def stripTrailingFalse (bs : List Bool) : List Bool :=
  let L := ((List.range bs.length).filter fun j ↦
    (List.range bs.length).any fun k ↦ decide (j ≤ k) && bs.getD k false).length
  (List.range L).map fun j ↦ bs.getD j false

/-- Definitional equality for `stripTrailingFalse`. -/
private lemma stripTrailingFalse_def (bs : List Bool) : stripTrailingFalse bs =
    let L := ((List.range bs.length).filter fun j ↦
      (List.range bs.length).any fun k ↦ decide (j ≤ k) && bs.getD k false).length
    (List.range L).map fun j ↦ bs.getD j false := by rfl

/-- `stripTrailingFalse bs` equals `encodeBinaryNat (decodeBinaryBits bs)` for every `bs`. -/
private theorem stripTrailingFalse_eq_encodeBinaryNat (bs : List Bool) :
    stripTrailingFalse bs = encodeBinaryNat (decodeBinaryBits bs) := by
  induction bs using List.reverseRecOn with
  | nil => simp [stripTrailingFalse_def, encodeBinaryNat_def]
  | append_singleton bs b ih =>
    cases b
    · have hany : ∀ j < bs.length,
          ((List.range (bs ++ [false]).length).any fun k ↦
            decide (j ≤ k) && (bs ++ [false]).getD k false) =
          ((List.range bs.length).any fun k ↦ decide (j ≤ k) && bs.getD k false) := fun j hj ↦ by
        rw [List.length_append, List.length_singleton, List.range_succ, List.any_append]
        simp only [List.any_cons, List.any_nil, Bool.or_false]
        have hlast : (decide (j ≤ bs.length) && (bs ++ [false]).getD bs.length false) = false := by
          simp [List.getD_eq_getElem?_getD]
        rw [hlast, Bool.or_false, Bool.eq_iff_iff]
        simp only [List.any_eq_true, List.mem_range]
        refine exists_congr fun k ↦ and_congr_right fun hk ↦ ?_
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]
      have hlast0 : ((List.range (bs ++ [false]).length).any fun k ↦
          decide (bs.length ≤ k) && (bs ++ [false]).getD k false) = false := by
        simp only [List.length_append, List.length_singleton, List.any_eq_false, List.mem_range,
          Bool.and_eq_true, decide_eq_true_eq, not_and]
        intro k hk hle; have hkeq : k = bs.length := by omega
        subst hkeq; simp [List.getD_eq_getElem?_getD]
      have hL : ((List.range (bs ++ [false]).length).filter fun j ↦
            (List.range (bs ++ [false]).length).any fun k ↦
              decide (j ≤ k) && (bs ++ [false]).getD k false).length =
          ((List.range bs.length).filter fun j ↦
            (List.range bs.length).any fun k ↦ decide (j ≤ k) && bs.getD k false).length := by
        let p1 : ℕ → Bool := fun j ↦
          (List.range (bs ++ [false]).length).any fun k ↦
            decide (j ≤ k) && (bs ++ [false]).getD k false
        have hp1_last : p1 bs.length = false := hlast0
        change ((List.range (bs ++ [false]).length).filter p1).length = _
        rw [List.length_append, List.length_singleton, List.range_succ, List.filter_append]
        simp only [List.filter_cons, List.filter_nil, hp1_last, Bool.false_eq_true, ↓reduceIte,
          List.append_nil]
        exact congrArg List.length (List.filter_congr fun j hj ↦ hany j (List.mem_range.mp hj))
      have hL_le : ((List.range bs.length).filter fun j ↦
          (List.range bs.length).any fun k ↦ decide (j ≤ k) && bs.getD k false).length ≤
          bs.length := (List.length_filter_le _ _).trans (by simp)
      have hstrip : stripTrailingFalse (bs ++ [false]) = stripTrailingFalse bs := by
        simp only [stripTrailingFalse_def, hL]
        refine List.map_congr_left fun j hj ↦ ?_
        have hjlt : j < bs.length := lt_of_lt_of_le (List.mem_range.mp hj) hL_le
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hjlt]
      rw [hstrip, ih, decodeBinaryBits_append]; simp
    · have hall : ∀ j ∈ List.range (bs ++ [true]).length,
          ((List.range (bs ++ [true]).length).any fun k ↦
            decide (j ≤ k) && (bs ++ [true]).getD k false) = true := fun j hj ↦ by
        rw [List.mem_range, List.length_append, List.length_singleton] at hj
        rw [List.any_eq_true]
        exact ⟨bs.length, by simp,
          by simp [show j ≤ bs.length by omega, List.getD_eq_getElem?_getD]⟩
      have hL : ((List.range (bs ++ [true]).length).filter fun j ↦
            (List.range (bs ++ [true]).length).any fun k ↦
              decide (j ≤ k) && (bs ++ [true]).getD k false).length =
          (bs ++ [true]).length := by
        rw [List.filter_eq_self.mpr hall, List.length_range]
      rw [stripTrailingFalse_def]; dsimp only; rw [hL, encodeBinaryNat_decode_append_true]
      refine List.ext_getElem (by simp) fun j hj hj2 ↦ ?_
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj2]

/-- `stripTrailingFalse` is computable in polynomial time on `List Bool`. -/
private theorem computableInPolyTime_stripTrailingFalse :
    ComputableInPolyTime (id : List Bool → List Bool)
      (id : List Bool → List Bool) stripTrailingFalse := by
  let enc0 := (id : List Bool → List Bool)
  let enc1 := encodeProdList enc0 unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have hlen := computableInPolyTime_length enc0
  have hpred : ComputableInPolyTime enc2 encodeBool
      (fun q : (List Bool × ℕ) × ℕ ↦ decide (q.1.2 ≤ q.2) && q.1.1.getD q.2 false) :=
    (((pfst.comp psnd).prodMk psnd).comp computableInPolyTime_le_unary).and
      (((pfst.comp pfst).prodMk psnd).comp computableInPolyTime_list_getD)
  have hany : ComputableInPolyTime enc1 encodeBool
      (fun p : List Bool × ℕ ↦
        (List.range p.1.length).any fun k ↦ decide (p.2 ≤ k) && p.1.getD k false) :=
    (pfst.comp hlen).exists_lt hpred
  have hL : ComputableInPolyTime enc0 unaryUnit
      (fun bs : List Bool ↦ ((List.range bs.length).filter fun j ↦
        (List.range bs.length).any fun k ↦ decide (j ≤ k) && bs.getD k false).length) :=
    hlen.count_lt hany
  exact (hL.build_bool_list computableInPolyTime_list_getD).of_eq fun _ ↦ rfl

/-! ### Section 2: Polynomial-Time Binary Addition, Subtraction, Comparison, and Multiplication -/

private def prefixBitsVal (a : List Bool) (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, 2 ^ j * cond (a.getD j false) 1 0

private lemma prefixBitsVal_zero (a : List Bool) : prefixBitsVal a 0 = 0 := by simp [prefixBitsVal]

private lemma prefixBitsVal_succ (a : List Bool) (k : ℕ) :
    prefixBitsVal a (k + 1) = prefixBitsVal a k + 2 ^ k * cond (a.getD k false) 1 0 := by
  simp [prefixBitsVal, Finset.sum_range_succ]

private lemma prefixBitsVal_eq_decode_of_le (a : List Bool) {N : ℕ} (hN : a.length ≤ N) :
    prefixBitsVal a N = decodeBinaryBits a := by
  induction a generalizing N with
  | nil =>
    simp only [prefixBitsVal, List.getD_nil, Bool.cond_false, mul_zero, Finset.sum_const_zero,
      decodeBinaryBits_nil]
  | cons b rest ih =>
    rcases N with _ | N
    · simp at hN
    · simp only [List.length_cons] at hN
      have hsplit : prefixBitsVal (b :: rest) (N + 1) =
          cond b 1 0 + 2 * prefixBitsVal rest N := by
        simp only [prefixBitsVal]
        rw [Finset.sum_range_succ', pow_zero, one_mul, List.getD_cons_zero, add_comm,
          Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [List.getD_cons_succ, pow_succ']; ring
      rw [hsplit, ih (by omega), decodeBinaryBits_cons]

private def addBitStep (p : ((List Bool × List Bool) × ℕ) × List Bool) : List Bool :=
  let a := p.1.1.1; let b := p.1.1.2; let k := p.1.2; let st := p.2
  let c := st.headD false
  let ak := a.getD k false; let bk := b.getD k false
  let sBit := xor (xor ak bk) c
  let cNext := (ak && bk) || (ak && c) || (bk && c)
  cNext :: (st.tail ++ [sBit])

/-- LSB-first binary addition on bit-lists, returning `encodeBinaryNat` normal form. -/
def addBinaryNatBits (a b : List Bool) : List Bool :=
  stripTrailingFalse
    (iterUnary addBitStep (fun _ ↦ [false]) (a, b) (a.length + b.length + 1)).tail

private lemma addBinaryNatBits_def (a b : List Bool) : addBinaryNatBits a b =
    stripTrailingFalse
      (iterUnary addBitStep (fun _ ↦ [false]) (a, b) (a.length + b.length + 1)).tail := rfl

private lemma addBitStep_inv (a b : List Bool) (k : ℕ) :
    let st := iterUnary addBitStep (fun _ ↦ [false]) (a, b) k
    st.tail.length = k ∧ st.length = k + 1 ∧
      decodeBinaryBits st.tail + 2 ^ k * cond (st.headD false) 1 0 =
        prefixBitsVal a k + prefixBitsVal b k := by
  induction k with
  | zero => simp [prefixBitsVal_zero]
  | succ k ih =>
    rcases ih with ⟨htlen, _, hval⟩
    rw [iterUnary_succ]
    dsimp only [addBitStep]
    simp only [List.tail_cons, List.length_append, List.length_cons, List.length_nil,
      List.headD_cons, decodeBinaryBits_append, decodeBinaryBits_cons, decodeBinaryBits_nil,
      mul_zero, add_zero, prefixBitsVal_succ]
    rw [htlen]
    refine ⟨rfl, rfl, ?_⟩
    have hbit : ∀ x y z : Bool,
        cond (xor (xor x y) z) 1 0 + 2 * cond ((x && y) || (x && z) || (y && z)) 1 0 =
          cond x 1 0 + cond y 1 0 + cond z 1 0 := by decide
    have hmul := congrArg (2 ^ k * ·) (hbit (a.getD k false) (b.getD k false)
      ((iterUnary addBitStep (fun _ ↦ [false]) (a, b) k).headD false))
    rw [pow_succ']; linarith

/-- `addBinaryNatBits` computes `decodeBinaryBits a + decodeBinaryBits b` in `encodeBinaryNat`
normal form. -/
theorem addBinaryNatBits_eq_encodeBinaryNat (a b : List Bool) :
    addBinaryNatBits a b = encodeBinaryNat (decodeBinaryBits a + decodeBinaryBits b) := by
  let N := a.length + b.length + 1
  obtain ⟨_, _, hval⟩ := addBitStep_inv a b N
  rw [prefixBitsVal_eq_decode_of_le a (by omega), prefixBitsVal_eq_decode_of_le b (by omega)]
    at hval
  have ha := decodeBinaryBits_lt_pow_two a
  have hb := decodeBinaryBits_lt_pow_two b
  have haN : 2 ^ a.length ≤ 2 ^ (a.length + b.length) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hbN : 2 ^ b.length ≤ 2 ^ (a.length + b.length) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hsum_lt : decodeBinaryBits a + decodeBinaryBits b < 2 ^ N := by
    change decodeBinaryBits a + decodeBinaryBits b < 2 ^ ((a.length + b.length) + 1)
    rw [pow_succ']; omega
  have hc0 : (iterUnary addBitStep (fun _ ↦ [false]) (a, b) N).headD false = false := by
    cases hc : (iterUnary addBitStep (fun _ ↦ [false]) (a, b) N).headD false
    · rfl
    · rw [hc, Bool.cond_true, mul_one] at hval; omega
  rw [hc0, Bool.cond_false, mul_zero, add_zero] at hval
  rw [addBinaryNatBits_def, stripTrailingFalse_eq_encodeBinaryNat, hval]

@[simp, grind =] theorem addBinaryNatBits_encodeBinaryNat (m n : ℕ) :
    addBinaryNatBits (encodeBinaryNat m) (encodeBinaryNat n) = encodeBinaryNat (m + n) := by
  rw [addBinaryNatBits_eq_encodeBinaryNat, decodeBinaryBits_encodeBinaryNat,
    decodeBinaryBits_encodeBinaryNat]

/-- `addBinaryNatBits` is computable in polynomial time. -/
theorem computableInPolyTime_addBinaryNatBits :
    ComputableInPolyTime
      (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
      (id : List Bool → List Bool) (fun p ↦ addBinaryNatBits p.1 p.2) := by
  let enc0 := (id : List Bool → List Bool)
  let encP := encodeProdList enc0 enc0
  let encS := encodeProdList (encodeProdList encP unaryUnit) enc0
  have hN : ComputableInPolyTime encP unaryUnit (fun p ↦ p.1.length + p.2.length + 1) :=
    (((pfst.comp (computableInPolyTime_length enc0)).prodMk
      (psnd.comp (computableInPolyTime_length enc0))).comp computableInPolyTime_add_unary).comp
      computableInPolyTime_succ_unary
  have hak : ComputableInPolyTime encS encodeBool (fun q ↦ q.1.1.1.getD q.1.2 false) :=
    (((pfst.comp pfst).comp pfst).prodMk (pfst.comp psnd)).comp computableInPolyTime_list_getD
  have hbk : ComputableInPolyTime encS encodeBool (fun q ↦ q.1.1.2.getD q.1.2 false) :=
    (((pfst.comp pfst).comp psnd).prodMk (pfst.comp psnd)).comp computableInPolyTime_list_getD
  have hc : ComputableInPolyTime encS encodeBool (fun q ↦ q.2.headD false) :=
    psnd.comp computableInPolyTime_list_headD
  have hxor1 := (hak.and hbk.not).or (hak.not.and hbk)
  have hsBit := (hxor1.and hc.not).or (hxor1.not.and hc)
  have hcNext := ((hak.and hbk).or (hak.and hc)).or (hbk.and hc)
  have hstep : ComputableInPolyTime encS enc0 addBitStep :=
    (hcNext.prodMk (((psnd.comp computableInPolyTime_list_tail).prodMk
      (hsBit.comp computableInPolyTime_list_encodeBool_to_list)).comp
        computableInPolyTime_list_append)).comp computableInPolyTime_list_cons
    |>.of_eq fun ⟨⟨⟨a, b⟩, k⟩, st⟩ ↦ by
      dsimp only [Function.comp_apply, addBitStep]
      cases a.getD k false <;> cases b.getD k false <;> cases st.headD false <;> rfl
  have hiter := hN.iterate_unary (pconst [false]) hstep (Polynomial.X + Polynomial.C 2)
    fun ⟨a, b⟩ j hj ↦ by
      change (iterUnary addBitStep (fun _ ↦ [false]) (a, b) j).length ≤
        (Polynomial.X + Polynomial.C 2).eval (encP (a, b)).length
      rw [(addBitStep_inv a b j).2.1]
      have hlenP : a.length + b.length = (encP (a, b)).length := by
        simp [encP, enc0, encodeProdList_apply]
      dsimp only at hj
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]; omega
  exact ((hiter.comp computableInPolyTime_list_tail).comp
    computableInPolyTime_stripTrailingFalse).of_eq fun ⟨a, b⟩ ↦ (addBinaryNatBits_def a b).symm

private def subBitStep (p : ((List Bool × List Bool) × ℕ) × List Bool) : List Bool :=
  let b := p.1.1.1; let a := p.1.1.2; let k := p.1.2; let st := p.2
  let br := st.headD false
  let bk := b.getD k false; let ak := a.getD k false
  let dBit := xor (xor bk ak) br
  let brNext := (!bk && (ak || br)) || (bk && ak && br)
  brNext :: (st.tail ++ [dBit])

private lemma subBitStep_inv (b a : List Bool) (k : ℕ) :
    let st := iterUnary subBitStep (fun _ ↦ [false]) (b, a) k
    st.tail.length = k ∧ st.length = k + 1 ∧
      decodeBinaryBits st.tail + prefixBitsVal a k =
        prefixBitsVal b k + 2 ^ k * cond (st.headD false) 1 0 := by
  induction k with
  | zero => simp [prefixBitsVal_zero]
  | succ k ih =>
    rcases ih with ⟨htlen, _, hval⟩
    rw [iterUnary_succ]
    dsimp only [subBitStep]
    simp only [List.tail_cons, List.length_append, List.length_cons, List.length_nil,
      List.headD_cons, decodeBinaryBits_append, decodeBinaryBits_cons, decodeBinaryBits_nil,
      mul_zero, add_zero, prefixBitsVal_succ]
    rw [htlen]
    refine ⟨rfl, rfl, ?_⟩
    have hbit : ∀ x y z : Bool,
        cond x 1 0 + 2 * cond ((!x && (y || z)) || (x && y && z)) 1 0 =
          cond (xor (xor x y) z) 1 0 + cond y 1 0 + cond z 1 0 := by decide
    have hmul := congrArg (2 ^ k * ·) (hbit (b.getD k false) (a.getD k false)
      ((iterUnary subBitStep (fun _ ↦ [false]) (b, a) k).headD false))
    rw [pow_succ']; linarith

/-- LSB-first binary comparison `decide (decodeBinaryBits a ≤ decodeBinaryBits b)`. -/
def leBinaryNatBits (a b : List Bool) : Bool :=
  !((iterUnary subBitStep (fun _ ↦ [false]) (b, a) (b.length + a.length + 1)).headD false)

private lemma leBinaryNatBits_def (a b : List Bool) : leBinaryNatBits a b =
    !((iterUnary subBitStep (fun _ ↦ [false]) (b, a) (b.length + a.length + 1)).headD false) := rfl

/-- LSB-first binary subtraction `decodeBinaryBits b - decodeBinaryBits a` (returning `[]` when
`decodeBinaryBits b < decodeBinaryBits a`). -/
def subBinaryNatBits (b a : List Bool) : List Bool :=
  if leBinaryNatBits a b then
    stripTrailingFalse
      (iterUnary subBitStep (fun _ ↦ [false]) (b, a) (b.length + a.length + 1)).tail
  else []

private lemma subBinaryNatBits_def (b a : List Bool) : subBinaryNatBits b a =
    if leBinaryNatBits a b then
      stripTrailingFalse
        (iterUnary subBitStep (fun _ ↦ [false]) (b, a) (b.length + a.length + 1)).tail
    else [] := rfl

/-- `leBinaryNatBits a b` decides `decodeBinaryBits a ≤ decodeBinaryBits b` for all bit-lists. -/
@[simp, grind =] theorem leBinaryNatBits_eq_decide (a b : List Bool) :
    leBinaryNatBits a b = decide (decodeBinaryBits a ≤ decodeBinaryBits b) := by
  let N := b.length + a.length + 1
  obtain ⟨htlen, _, hval⟩ := subBitStep_inv b a N
  rw [prefixBitsVal_eq_decode_of_le a (by omega), prefixBitsVal_eq_decode_of_le b (by omega)]
    at hval
  set st := iterUnary subBitStep (fun _ ↦ [false]) (b, a) N
  have hrest_lt : decodeBinaryBits st.tail < 2 ^ N := by
    simpa [htlen] using decodeBinaryBits_lt_pow_two st.tail
  have hb_lt : decodeBinaryBits b < 2 ^ N :=
    (decodeBinaryBits_lt_pow_two b).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  rw [leBinaryNatBits_def]
  change (!st.headD false) = decide (decodeBinaryBits a ≤ decodeBinaryBits b)
  cases hbr : st.headD false
  · rw [hbr, Bool.cond_false, mul_zero, add_zero] at hval
    simp [show decodeBinaryBits a ≤ decodeBinaryBits b by omega]
  · rw [hbr, Bool.cond_true, mul_one] at hval
    simp [show ¬ decodeBinaryBits a ≤ decodeBinaryBits b by omega]

@[grind =] theorem leBinaryNatBits_encodeBinaryNat (m n : ℕ) :
    leBinaryNatBits (encodeBinaryNat m) (encodeBinaryNat n) = decide (m ≤ n) := by
  simp

/-- `subBinaryNatBits b a` computes `encodeBinaryNat (decodeBinaryBits b - decodeBinaryBits a)`
for all bit-lists `a, b`. -/
@[simp, grind =] theorem subBinaryNatBits_eq_encodeBinaryNat (b a : List Bool) :
    subBinaryNatBits b a = encodeBinaryNat (decodeBinaryBits b - decodeBinaryBits a) := by
  rw [subBinaryNatBits_def, leBinaryNatBits_eq_decide]
  by_cases hle : decodeBinaryBits a ≤ decodeBinaryBits b
  · simp only [hle, decide_true, ↓reduceIte]
    let N := b.length + a.length + 1
    obtain ⟨_, _, hval⟩ := subBitStep_inv b a N
    rw [prefixBitsVal_eq_decode_of_le a (by omega), prefixBitsVal_eq_decode_of_le b (by omega)]
      at hval
    have hbr : (iterUnary subBitStep (fun _ ↦ [false]) (b, a) N).headD false = false := by
      have h := leBinaryNatBits_eq_decide a b
      rw [leBinaryNatBits_def, decide_eq_true hle] at h
      exact Bool.not_inj (by rwa [Bool.not_false])
    rw [hbr, Bool.cond_false, mul_zero, add_zero] at hval
    rw [stripTrailingFalse_eq_encodeBinaryNat, show decodeBinaryBits
      (iterUnary subBitStep (fun _ ↦ [false]) (b, a) N).tail =
      decodeBinaryBits b - decodeBinaryBits a by omega]
  · simp [hle, Nat.sub_eq_zero_of_le (le_of_not_ge hle), encodeBinaryNat_def]

@[grind =] theorem subBinaryNatBits_encodeBinaryNat (n m : ℕ) :
    subBinaryNatBits (encodeBinaryNat n) (encodeBinaryNat m) = encodeBinaryNat (n - m) := by
  simp

private lemma computableInPolyTime_subRaw :
    ComputableInPolyTime
      (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
      (id : List Bool → List Bool)
      (fun p ↦ iterUnary subBitStep (fun _ ↦ [false])
        (p.1, p.2) (p.1.length + p.2.length + 1)) := by
  let enc0 := (id : List Bool → List Bool)
  let encP := encodeProdList enc0 enc0
  let encS := encodeProdList (encodeProdList encP unaryUnit) enc0
  have hN : ComputableInPolyTime encP unaryUnit (fun p ↦ p.1.length + p.2.length + 1) :=
    (((pfst.comp (computableInPolyTime_length enc0)).prodMk
      (psnd.comp (computableInPolyTime_length enc0))).comp computableInPolyTime_add_unary).comp
      computableInPolyTime_succ_unary
  have hbk : ComputableInPolyTime encS encodeBool (fun q ↦ q.1.1.1.getD q.1.2 false) :=
    (((pfst.comp pfst).comp pfst).prodMk (pfst.comp psnd)).comp computableInPolyTime_list_getD
  have hak : ComputableInPolyTime encS encodeBool (fun q ↦ q.1.1.2.getD q.1.2 false) :=
    (((pfst.comp pfst).comp psnd).prodMk (pfst.comp psnd)).comp computableInPolyTime_list_getD
  have hbr : ComputableInPolyTime encS encodeBool (fun q ↦ q.2.headD false) :=
    psnd.comp computableInPolyTime_list_headD
  have hxor1 := (hbk.and hak.not).or (hbk.not.and hak)
  have hdBit := (hxor1.and hbr.not).or (hxor1.not.and hbr)
  have hbrNext := (hbk.not.and (hak.or hbr)).or ((hbk.and hak).and hbr)
  have hstep : ComputableInPolyTime encS enc0 subBitStep :=
    (hbrNext.prodMk (((psnd.comp computableInPolyTime_list_tail).prodMk
      (hdBit.comp computableInPolyTime_list_encodeBool_to_list)).comp
        computableInPolyTime_list_append)).comp computableInPolyTime_list_cons
    |>.of_eq fun ⟨⟨⟨b, a⟩, k⟩, st⟩ ↦ by
      dsimp only [Function.comp_apply, subBitStep]
      cases b.getD k false <;> cases a.getD k false <;> cases st.headD false <;> rfl
  exact hN.iterate_unary (pconst [false]) hstep (Polynomial.X + Polynomial.C 2)
    fun ⟨b, a⟩ j hj ↦ by
      change (iterUnary subBitStep (fun _ ↦ [false]) (b, a) j).length ≤
        (Polynomial.X + Polynomial.C 2).eval (encP (b, a)).length
      rw [(subBitStep_inv b a j).2.1]
      have hlenP : b.length + a.length = (encP (b, a)).length := by
        simp [encP, enc0, encodeProdList_apply]
      dsimp only at hj
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]; omega

/-- `leBinaryNatBits` is computable in polynomial time. -/
theorem computableInPolyTime_leBinaryNatBits :
    ComputableInPolyTime
      (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
      encodeBool (fun p ↦ leBinaryNatBits p.1 p.2) :=
  (((psnd.prodMk pfst).comp computableInPolyTime_subRaw).comp
    computableInPolyTime_list_headD).not.of_eq fun ⟨a, b⟩ ↦ (leBinaryNatBits_def a b).symm

/-- `subBinaryNatBits` is computable in polynomial time. -/
theorem computableInPolyTime_subBinaryNatBits :
    ComputableInPolyTime
      (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
      (id : List Bool → List Bool) (fun p ↦ subBinaryNatBits p.1 p.2) := by
  let enc0 := (id : List Bool → List Bool)
  let encP := encodeProdList enc0 enc0
  have hle := (psnd (ea := enc0).prodMk pfst).comp computableInPolyTime_leBinaryNatBits
  have hbody := (computableInPolyTime_subRaw.comp computableInPolyTime_list_tail).comp
    computableInPolyTime_stripTrailingFalse
  refine (ComputableInPolyTime.ite hle hbody (pconst (ea := encP) [])).of_eq fun ⟨b, a⟩ ↦ ?_
  rw [subBinaryNatBits_def]; rfl

private def mulBitStep (p : ((List Bool × List Bool) × ℕ) × List Bool) : List Bool :=
  if p.1.1.1.getD p.1.2 false then
    addBinaryNatBits p.2 (List.replicate p.1.2 false ++ p.1.1.2)
  else p.2

/-- LSB-first binary multiplication on bit-lists, returning `encodeBinaryNat` normal form. -/
def mulBinaryNatBits (a b : List Bool) : List Bool :=
  iterUnary mulBitStep (fun _ ↦ []) (a, b) a.length

private lemma mulBinaryNatBits_def (a b : List Bool) :
    mulBinaryNatBits a b = iterUnary mulBitStep (fun _ ↦ []) (a, b) a.length := rfl

private lemma mulBitStep_inv (a b : List Bool) (k : ℕ) :
    iterUnary mulBitStep (fun _ ↦ []) (a, b) k =
      encodeBinaryNat (prefixBitsVal a k * decodeBinaryBits b) := by
  induction k with
  | zero => simp [prefixBitsVal_zero, encodeBinaryNat_def]
  | succ k ih =>
    rw [iterUnary_succ]; dsimp only [mulBitStep]
    rw [ih, prefixBitsVal_succ]
    cases hak : a.getD k false
    · simp
    · simp only [↓reduceIte, Bool.cond_true, mul_one, addBinaryNatBits_eq_encodeBinaryNat,
        decodeBinaryBits_encodeBinaryNat, decodeBinaryBits_append,
        decodeBinaryBits_replicate_false, List.length_replicate, zero_add]
      congr 1; ring

/-- `mulBinaryNatBits a b` computes `encodeBinaryNat (decodeBinaryBits a * decodeBinaryBits b)`. -/
@[simp, grind =] theorem mulBinaryNatBits_eq_encodeBinaryNat (a b : List Bool) :
    mulBinaryNatBits a b = encodeBinaryNat (decodeBinaryBits a * decodeBinaryBits b) := by
  rw [mulBinaryNatBits_def, mulBitStep_inv, prefixBitsVal_eq_decode_of_le a le_rfl]

@[grind =] theorem mulBinaryNatBits_encodeBinaryNat (m n : ℕ) :
    mulBinaryNatBits (encodeBinaryNat m) (encodeBinaryNat n) = encodeBinaryNat (m * n) := by
  simp

/-- `mulBinaryNatBits` is computable in polynomial time. -/
theorem computableInPolyTime_mulBinaryNatBits :
    ComputableInPolyTime
      (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
      (id : List Bool → List Bool) (fun p ↦ mulBinaryNatBits p.1 p.2) := by
  let enc0 := (id : List Bool → List Bool)
  let encP := encodeProdList enc0 enc0
  let encS := encodeProdList (encodeProdList encP unaryUnit) enc0
  have ha_len : ComputableInPolyTime encP unaryUnit (fun p ↦ p.1.length) :=
    pfst.comp (computableInPolyTime_length enc0)
  have hak : ComputableInPolyTime encS encodeBool (fun q ↦ q.1.1.1.getD q.1.2 false) :=
    (((pfst.comp pfst).comp pfst).prodMk (pfst.comp psnd)).comp computableInPolyTime_list_getD
  have hshift := ((((pfst.comp psnd).prodMk (pconst (ea := encS) false)).comp
    computableInPolyTime_list_replicate).prodMk ((pfst.comp pfst).comp psnd)).comp
      computableInPolyTime_list_append
  have hstep : ComputableInPolyTime encS enc0 mulBitStep :=
    ComputableInPolyTime.ite hak ((psnd.prodMk hshift).comp computableInPolyTime_addBinaryNatBits)
      psnd
  exact (ha_len.iterate_unary (pconst []) hstep Polynomial.X fun ⟨a, b⟩ j _ ↦ by
    change (iterUnary mulBitStep (fun _ ↦ []) (a, b) j).length ≤
      Polynomial.X.eval (encP (a, b)).length
    rw [Polynomial.eval_X, mulBitStep_inv]
    have hpre : prefixBitsVal a j < 2 ^ a.length := by
      have hmono : prefixBitsVal a j ≤ prefixBitsVal a (max j a.length) :=
        Finset.sum_le_sum_of_subset (Finset.range_mono (le_max_left j a.length))
      rw [prefixBitsVal_eq_decode_of_le a (le_max_right j a.length)] at hmono
      exact lt_of_le_of_lt hmono (decodeBinaryBits_lt_pow_two a)
    have hmul_lt : prefixBitsVal a j * decodeBinaryBits b < 2 ^ (a.length + b.length) := by
      rw [pow_add]; exact Nat.mul_lt_mul'' hpre (decodeBinaryBits_lt_pow_two b)
    have hlen_le := length_encodeBinaryNat_le_of_lt_pow_two hmul_lt
    have hlenP : a.length + b.length = (encP (a, b)).length := by
      simp [encP, enc0, encodeProdList_apply]
    omega).of_eq fun ⟨a, b⟩ ↦ (mulBinaryNatBits_def a b).symm

/-! ### Section 3: Unpairing `encodeBinaryRat` and Bounded Natural Sums & Products -/

/-- Extracts the raw LSB-first `encodeBinaryNat d` bit-list from `encodeBinaryNatList [d]`. -/
def unpairBinaryNatBits (L : List Bool) : List Bool :=
  (List.range (L.length / 2 - 1)).map fun p ↦ L.getD (2 * p + 1) false

/-- Definitional equality for `unpairBinaryNatBits`. -/
lemma unpairBinaryNatBits_def (L : List Bool) : unpairBinaryNatBits L =
    (List.range (L.length / 2 - 1)).map fun p ↦ L.getD (2 * p + 1) false := by rfl

@[grind =] theorem unpairBinaryNatBits_encodeBinaryNatList_singleton (d : ℕ) :
    unpairBinaryNatBits (encodeBinaryNatList [d]) = encodeBinaryNat d := by
  have hfm : ∀ bs : List Bool, (bs.flatMap fun b ↦ [true, b]).length = 2 * bs.length := fun bs ↦ by
    induction bs with | nil => rfl | cons _ _ ih => simp; omega
  have hget : ∀ (bs : List Bool) (p : ℕ) (hp : p < bs.length),
      (bs.flatMap (fun b ↦ [true, b]) ++ [false, false]).getD (2 * p + 1) false = bs[p]'hp := by
    intro bs; induction bs with
    | nil => intro p hp; simp at hp
    | cons b rest ih =>
      intro p hp; cases p with
      | zero => simp
      | succ p' =>
        simpa [show 2 * (p' + 1) + 1 = (2 * p' + 1) + 2 by omega] using
          ih p' (Nat.lt_of_succ_lt_succ hp)
  rw [unpairBinaryNatBits_def, encodeBinaryNatList_cons, encodeBinaryNatList_nil, List.append_nil]
  have hlen : ((encodeBinaryNat d).flatMap (fun b ↦ [true, b]) ++ [false, false]).length / 2 - 1 =
      (encodeBinaryNat d).length := by
    rw [List.length_append, hfm]; simp
  rw [hlen]
  refine List.ext_getElem (by simp) fun p hp hp2 ↦ ?_
  rw [List.getElem_map, List.getElem_range, hget (encodeBinaryNat d) p hp2]

/-- `unpairBinaryNatBits` is computable in polynomial time. -/
theorem computableInPolyTime_unpairBinaryNatBits :
    ComputableInPolyTime (id : List Bool → List Bool)
      (id : List Bool → List Bool) unpairBinaryNatBits := by
  let enc0 := (id : List Bool → List Bool)
  let enc1 := encodeProdList enc0 unaryUnit
  have hcnt := (((computableInPolyTime_length enc0).prodMk (pconst (ea := enc0) 2)).comp
    computableInPolyTime_div_unary).prodMk (pconst (ea := enc0) 1)
    |>.comp computableInPolyTime_sub_unary
  have hidx := ((((pconst (ea := enc1) 2).prodMk psnd).comp computableInPolyTime_mul_unary).comp
    computableInPolyTime_succ_unary)
  exact (hcnt.build_bool_list ((pfst.prodMk hidx).comp computableInPolyTime_list_getD)).of_eq
    fun _ ↦ rfl

/-- Sign-bit extraction `x ↦ decide (q x < 0)` from `ComputableInPolyTime ea encodeBinaryRat q`. -/
theorem computableInPolyTime_rat_isNeg {α αΓ : Type} {ea : α → List αΓ} {q : α → ℚ}
    (hq : ComputableInPolyTime ea encodeBinaryRat q) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (q x < 0)) := by
  refine ((hq.comp ((computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl))
    |>.comp computableInPolyTime_list_headD).of_eq fun x ↦ ?_
  dsimp only [Function.comp_apply, id_eq]; rw [encodeBinaryRat_def, ratTriple_def]
  cases decide (q x < 0) <;> simp [encodeBinaryNat_def, Nat.one_bits]

/-- Numerator-magnitude extraction `x ↦ encodeBinaryNat (q x).num.natAbs` from `q`. -/
theorem computableInPolyTime_rat_numAbsBits {α αΓ : Type} {ea : α → List αΓ} {q : α → ℚ}
    (hq : ComputableInPolyTime ea encodeBinaryRat q) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ encodeBinaryNat (q x).num.natAbs) := by
  rcases computableInPolyTime_iff.mp hq with ⟨Mq⟩
  let _ := Mq.tm.Γk₀Fin; let _ : Fintype αΓ := Fintype.ofEquiv _ Mq.inputAlphabet
  let enc0 := (id : List Bool → List Bool)
  have hbits : ComputableInPolyTime ea enc0 (fun x ↦ encodeBinaryRat (q x)) :=
    hq.comp ((computableInPolyTime_id enc0).reencode fun _ ↦ rfl)
  refine (((hbits.prodMk (pconst (ea := ea) 1)).comp computableInPolyTime_extractNatEntryBits).comp
    computableInPolyTime_unpairBinaryNatBits).of_eq fun x ↦ ?_
  dsimp only [Function.comp_apply]
  rw [encodeBinaryRat_def, extractNatEntryBits_encodeBinaryNatList (ratTriple (q x)) 1 (by simp)]
  dsimp only [ratTriple_def, List.getElem_cons_succ, List.getElem_cons_zero]
  exact unpairBinaryNatBits_encodeBinaryNatList_singleton _

/-- Denominator extraction `x ↦ encodeBinaryNat (q x).den` from `q`. -/
theorem computableInPolyTime_rat_denBits {α αΓ : Type} {ea : α → List αΓ} {q : α → ℚ}
    (hq : ComputableInPolyTime ea encodeBinaryRat q) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ encodeBinaryNat (q x).den) := by
  rcases computableInPolyTime_iff.mp hq with ⟨Mq⟩
  let _ := Mq.tm.Γk₀Fin; let _ : Fintype αΓ := Fintype.ofEquiv _ Mq.inputAlphabet
  let enc0 := (id : List Bool → List Bool)
  have hbits : ComputableInPolyTime ea enc0 (fun x ↦ encodeBinaryRat (q x)) :=
    hq.comp ((computableInPolyTime_id enc0).reencode fun _ ↦ rfl)
  refine (((hbits.prodMk (pconst (ea := ea) 2)).comp computableInPolyTime_extractNatEntryBits).comp
    computableInPolyTime_unpairBinaryNatBits).of_eq fun x ↦ ?_
  dsimp only [Function.comp_apply]
  rw [encodeBinaryRat_def, extractNatEntryBits_encodeBinaryNatList (ratTriple (q x)) 2 (by simp)]
  dsimp only [ratTriple_def, List.getElem_cons_succ, List.getElem_cons_zero]
  exact unpairBinaryNatBits_encodeBinaryNatList_singleton _

/-- Bounded natural-number sum `a ↦ encodeBinaryNat (∑ r ∈ Finset.range (L a), F (a, r))` is
computable in polynomial time when `L` is unary poly-time and `F` is binary poly-time. -/
theorem computableInPolyTime_encodeBinaryNat_sum_range {α αΓ : Type} {ea : α → List αΓ}
    (L : α → ℕ) (F : α × ℕ → ℕ)
    (hL : ComputableInPolyTime ea unaryUnit L)
    (hF : ComputableInPolyTime (encodeProdList ea unaryUnit) (id : List Bool → List Bool)
      (fun p ↦ encodeBinaryNat (F p))) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun a ↦ encodeBinaryNat (∑ r ∈ Finset.range (L a), F (a, r))) := by
  rcases computableInPolyTime_iff.mp hL with ⟨ML⟩
  rcases computableInPolyTime_iff.mp hF with ⟨MF⟩
  let _ := ML.tm.Γk₀Fin; let _ : Fintype αΓ := Fintype.ofEquiv _ ML.inputAlphabet
  let enc0 := (id : List Bool → List Bool)
  let encS := encodeProdList (encodeProdList ea unaryUnit) enc0
  let step : (α × ℕ) × List Bool → List Bool := fun q ↦
    addBinaryNatBits q.2 (encodeBinaryNat (F q.1))
  have hinv : ∀ a j, iterUnary step (fun _ ↦ []) a j =
      encodeBinaryNat (∑ r ∈ Finset.range j, F (a, r)) := fun a j ↦ by
    induction j with
    | zero => simp [encodeBinaryNat_def]
    | succ j ih =>
      rw [iterUnary_succ]; dsimp only [step]
      rw [ih, addBinaryNatBits_encodeBinaryNat, Finset.sum_range_succ]
  have hstep : ComputableInPolyTime encS enc0 step :=
    (psnd.prodMk (pfst.comp hF)).comp computableInPolyTime_addBinaryNatBits
  let BL := ML.outputBoundPoly
  let BF := MF.outputBoundPoly.comp (Polynomial.C 2 * (Polynomial.X + BL) + Polynomial.C 2)
  let pBound := BL + BF + Polynomial.C 1
  refine (hL.iterate_unary (pconst []) hstep pBound fun a j hj ↦ ?_).of_eq fun a ↦ hinv a (L a)
  change (iterUnary step (fun _ ↦ []) a j).length ≤ pBound.eval (ea a).length
  rw [hinv a j]
  have hL_le : L a ≤ BL.eval (ea a).length := by
    have h := ML.length_output_le a; rwa [length_unaryUnit] at h
  have hj_le : j ≤ BL.eval (ea a).length := hj.trans hL_le
  have hfac_lt : ∀ r < j, F (a, r) < 2 ^ (BF.eval (ea a).length) := fun r hr ↦ by
    have hr_len := MF.length_output_le (a, r)
    have hinp_le : (encodeProdList ea unaryUnit (a, r)).length ≤
        2 * ((ea a).length + BL.eval (ea a).length) + 2 := by
      simp only [encodeProdList_apply, List.length_append, List.length_map, length_unaryUnit]
      omega
    have hBF : MF.outputBoundPoly.eval (encodeProdList ea unaryUnit (a, r)).length ≤
        BF.eval (ea a).length := by
      simp only [BF, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X]
      exact MF.outputBoundPoly.monotone_eval_nat hinp_le
    have hlt := decodeBinaryBits_lt_pow_two (encodeBinaryNat (F (a, r)))
    rw [decodeBinaryBits_encodeBinaryNat] at hlt
    exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (hr_len.trans hBF))
  have hsum_lt : ∑ r ∈ Finset.range j, F (a, r) < 2 ^ (j + BF.eval (ea a).length) :=
    calc ∑ r ∈ Finset.range j, F (a, r)
        ≤ ∑ _ ∈ Finset.range j, 2 ^ (BF.eval (ea a).length) :=
          Finset.sum_le_sum fun r hr ↦ (hfac_lt r (Finset.mem_range.mp hr)).le
      _ = j * 2 ^ (BF.eval (ea a).length) := by simp
      _ < 2 ^ j * 2 ^ (BF.eval (ea a).length) :=
          Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (by positivity)
      _ = 2 ^ (j + BF.eval (ea a).length) := (pow_add 2 j _).symm
  have hlen := length_encodeBinaryNat_le_of_lt_pow_two hsum_lt
  simp only [pBound, Polynomial.eval_add, Polynomial.eval_C]; omega

/-- Bounded natural-number product `a ↦ encodeBinaryNat (∏ r ∈ Finset.range (L a), F (a, r))` is
computable in polynomial time when `L` is unary poly-time and `F` is binary poly-time. -/
theorem computableInPolyTime_encodeBinaryNat_prod_range {α αΓ : Type} {ea : α → List αΓ}
    (L : α → ℕ) (F : α × ℕ → ℕ)
    (hL : ComputableInPolyTime ea unaryUnit L)
    (hF : ComputableInPolyTime (encodeProdList ea unaryUnit) (id : List Bool → List Bool)
      (fun p ↦ encodeBinaryNat (F p))) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun a ↦ encodeBinaryNat (∏ r ∈ Finset.range (L a), F (a, r))) := by
  rcases computableInPolyTime_iff.mp hL with ⟨ML⟩
  rcases computableInPolyTime_iff.mp hF with ⟨MF⟩
  let _ := ML.tm.Γk₀Fin; let _ : Fintype αΓ := Fintype.ofEquiv _ ML.inputAlphabet
  let enc0 := (id : List Bool → List Bool)
  let encS := encodeProdList (encodeProdList ea unaryUnit) enc0
  let step : (α × ℕ) × List Bool → List Bool := fun q ↦
    mulBinaryNatBits q.2 (encodeBinaryNat (F q.1))
  have hinv : ∀ a j, iterUnary step (fun _ ↦ [true]) a j =
      encodeBinaryNat (∏ r ∈ Finset.range j, F (a, r)) := fun a j ↦ by
    induction j with
    | zero => simp [encodeBinaryNat_def, Nat.one_bits]
    | succ j ih =>
      rw [iterUnary_succ]; dsimp only [step]
      rw [ih, mulBinaryNatBits_encodeBinaryNat, Finset.prod_range_succ]
  have hstep : ComputableInPolyTime encS enc0 step :=
    (psnd.prodMk (pfst.comp hF)).comp computableInPolyTime_mulBinaryNatBits
  let BL := ML.outputBoundPoly
  let BF := MF.outputBoundPoly.comp (Polynomial.C 2 * (Polynomial.X + BL) + Polynomial.C 2)
  let pBound := BL * BF + Polynomial.C 1
  refine (hL.iterate_unary (pconst [true]) hstep pBound fun a j hj ↦ ?_).of_eq
    fun a ↦ hinv a (L a)
  change (iterUnary step (fun _ ↦ [true]) a j).length ≤ pBound.eval (ea a).length
  rw [hinv a j]
  have hL_le : L a ≤ BL.eval (ea a).length := by
    have h := ML.length_output_le a; rwa [length_unaryUnit] at h
  have hj_le : j ≤ BL.eval (ea a).length := hj.trans hL_le
  have hfac_lt : ∀ r < j, F (a, r) < 2 ^ (BF.eval (ea a).length) := fun r hr ↦ by
    have hr_len := MF.length_output_le (a, r)
    have hinp_le : (encodeProdList ea unaryUnit (a, r)).length ≤
        2 * ((ea a).length + BL.eval (ea a).length) + 2 := by
      simp only [encodeProdList_apply, List.length_append, List.length_map, length_unaryUnit]
      omega
    have hBF : MF.outputBoundPoly.eval (encodeProdList ea unaryUnit (a, r)).length ≤
        BF.eval (ea a).length := by
      simp only [BF, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X]
      exact MF.outputBoundPoly.monotone_eval_nat hinp_le
    have hlt := decodeBinaryBits_lt_pow_two (encodeBinaryNat (F (a, r)))
    rw [decodeBinaryBits_encodeBinaryNat] at hlt
    exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (hr_len.trans hBF))
  have hprod_lt : ∀ m, (∀ r < m, F (a, r) < 2 ^ (BF.eval (ea a).length)) →
      ∏ r ∈ Finset.range m, F (a, r) < 2 ^ (m * BF.eval (ea a).length + 1) := by
    intro m; induction m with
    | zero => intro _; simp
    | succ k ih =>
      intro hlt_m
      rw [Finset.prod_range_succ, Nat.succ_mul, show k * BF.eval (ea a).length +
        BF.eval (ea a).length + 1 = (k * BF.eval (ea a).length + 1) + BF.eval (ea a).length
          by omega, pow_add]
      exact Nat.mul_lt_mul'' (ih fun r hr ↦ hlt_m r (by omega)) (hlt_m k (Nat.lt_succ_self k))
  have hlen := length_encodeBinaryNat_le_of_lt_pow_two (hprod_lt j hfac_lt)
  have hmul_le : j * BF.eval (ea a).length ≤ BL.eval (ea a).length * BF.eval (ea a).length :=
    Nat.mul_le_mul_right _ hj_le
  simp only [pBound, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]; omega

/-! ### Section 4: Polynomial-Time Signed Integer Arithmetic into `encodeBinaryRat` -/

private lemma rat_intCast_num_natAbs (z : ℤ) : (z : ℚ).num.natAbs = z.natAbs := by
  rw [Rat.num_intCast]

private lemma rat_intCast_den (z : ℤ) : (z : ℚ).den = 1 := Rat.den_intCast z

/-- Constant integer `(c : ℚ)` is polynomial-time computable in `encodeBinaryRat`. -/
theorem computableInPolyTime_intCast_const {α αΓ : Type} [Finite αΓ] (ea : α → List αΓ) (c : ℤ) :
    ComputableInPolyTime ea encodeBinaryRat (fun _ ↦ (c : ℚ)) :=
  pconst (c : ℚ)

/-- Casting a natural number `x ↦ ((f x : ℕ) : ℚ)` from `encodeBinaryNat (f x)` into
`encodeBinaryRat` is computable in polynomial time. -/
theorem computableInPolyTime_intCast_of_natBits {α αΓ : Type} {ea : α → List αΓ} {f : α → ℕ}
    (hf : ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ encodeBinaryNat (f x))) :
    ComputableInPolyTime ea encodeBinaryRat (fun x ↦ ((f x : ℕ) : ℚ)) := by
  rcases computableInPolyTime_iff.mp hf with ⟨Mf⟩
  let _ := Mf.tm.Γk₀Fin; let _ : Fintype αΓ := Fintype.ofEquiv _ Mf.inputAlphabet
  exact (computableInPolyTime_encodeBinaryRat_int (fun _ ↦ false) f (pconst false) hf).of_eq
    fun _ ↦ by simp

/-- Integer negation `x ↦ ((-f x : ℤ) : ℚ)` is polynomial-time computable in `encodeBinaryRat`. -/
theorem computableInPolyTime_intCast_neg {α αΓ : Type} {ea : α → List αΓ} {f : α → ℤ}
    (hf : ComputableInPolyTime ea encodeBinaryRat (fun x ↦ (f x : ℚ))) :
    ComputableInPolyTime ea encodeBinaryRat (fun x ↦ ((-f x : ℤ) : ℚ)) := by
  have hsgn := (computableInPolyTime_rat_isNeg hf).not
  have hmag : ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ encodeBinaryNat (f x).natAbs) :=
    (computableInPolyTime_rat_numAbsBits hf).of_eq fun x ↦ by rw [rat_intCast_num_natAbs]
  refine (computableInPolyTime_encodeBinaryRat_int (fun x ↦ !decide ((f x : ℚ) < 0))
    (fun x ↦ (f x).natAbs) hsgn hmag).of_eq fun x ↦ ?_
  by_cases h0 : f x = 0
  · simp [h0]
  · by_cases hlt : f x < 0
    · have hltQ : ((f x : ℤ) : ℚ) < 0 := Int.cast_lt_zero.mpr hlt
      have hcast : ((f x).natAbs : ℚ) = -(f x : ℚ) := by
        simpa [Int.cast_natCast, Int.cast_neg] using
          congrArg (Int.cast : ℤ → ℚ) (Int.ofNat_natAbs_of_nonpos hlt.le)
      simp [hltQ, Int.cast_neg, hcast]
    · have hgt : 0 < f x := by omega
      have hnotlt : ¬ ((f x : ℤ) : ℚ) < 0 := not_lt.mpr (by exact_mod_cast hgt.le)
      have hcast : ((f x).natAbs : ℚ) = (f x : ℚ) := by
        simpa [Int.cast_natCast] using
          congrArg (Int.cast : ℤ → ℚ) (Int.ofNat_natAbs_of_nonneg hgt.le)
      simp [hnotlt, Int.cast_neg, hcast]

/-- Signed integer helper reconstructing `(if neg then -(mag : ℤ) else (mag : ℤ) : ℚ)` from
arbitrary bit-lists `(neg, bs)` via `decodeBinaryBits bs`. -/
def signedBitsToRat (neg : Bool) (bs : List Bool) : ℚ :=
  if neg then -(decodeBinaryBits bs : ℚ) else (decodeBinaryBits bs : ℚ)

/-- Definitional equality for `signedBitsToRat`. -/
lemma signedBitsToRat_def (neg : Bool) (bs : List Bool) :
    signedBitsToRat neg bs =
      if neg then -(decodeBinaryBits bs : ℚ) else (decodeBinaryBits bs : ℚ) := by rfl

private lemma signedBitsToRat_int (z : ℤ) :
    signedBitsToRat (decide ((z : ℚ) < 0)) (encodeBinaryNat z.natAbs) = (z : ℚ) := by
  rw [signedBitsToRat_def, decodeBinaryBits_encodeBinaryNat]
  by_cases hlt : z < 0
  · have hltQ : (z : ℚ) < 0 := Int.cast_lt_zero.mpr hlt
    have hcast : (z.natAbs : ℚ) = -(z : ℚ) := by
      simpa [Int.cast_natCast, Int.cast_neg] using
        congrArg (Int.cast : ℤ → ℚ) (Int.ofNat_natAbs_of_nonpos hlt.le)
    simp [hltQ, hcast]
  · have hge : 0 ≤ z := not_lt.mp hlt
    have hnotQ : ¬ (z : ℚ) < 0 := not_lt.mpr (by exact_mod_cast hge)
    have hcast : (z.natAbs : ℚ) = (z : ℚ) := by
      simpa [Int.cast_natCast] using
        congrArg (Int.cast : ℤ → ℚ) (Int.ofNat_natAbs_of_nonneg hge)
    simp [hnotQ, hcast]

/-- `signedBitsToRat` is polynomial-time computable from `(encodeBool, List Bool)` into
`encodeBinaryRat`. -/
theorem computableInPolyTime_signedBitsToRat :
    ComputableInPolyTime (encodeProdList encodeBool (id : List Bool → List Bool))
      encodeBinaryRat (fun p ↦ signedBitsToRat p.1 p.2) := by
  have hmag : ComputableInPolyTime (encodeProdList encodeBool (id : List Bool → List Bool))
      (id : List Bool → List Bool) (fun p ↦ encodeBinaryNat (decodeBinaryBits p.2)) :=
    (psnd.comp computableInPolyTime_stripTrailingFalse).of_eq
      fun ⟨_, bs⟩ ↦ stripTrailingFalse_eq_encodeBinaryNat bs
  exact computableInPolyTime_encodeBinaryRat_int Prod.fst (fun p ↦ decodeBinaryBits p.2) pfst hmag

/-- Binary addition of two integers `(f x + g x : ℚ)` represented in `encodeBinaryRat`. -/
theorem computableInPolyTime_intCast_add {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℤ}
    (hf : ComputableInPolyTime ea encodeBinaryRat (fun x ↦ (f x : ℚ)))
    (hg : ComputableInPolyTime ea encodeBinaryRat (fun x ↦ (g x : ℚ))) :
    ComputableInPolyTime ea encodeBinaryRat (fun x ↦ ((f x + g x : ℤ) : ℚ)) := by
  have hsf := computableInPolyTime_rat_isNeg hf
  have hsg := computableInPolyTime_rat_isNeg hg
  have hmf := computableInPolyTime_rat_numAbsBits hf
  have hmg := computableInPolyTime_rat_numAbsBits hg
  have hsame := (hsf.and hsg).or (hsf.not.and hsg.not)
  have hle := (hmf.prodMk hmg).comp computableInPolyTime_leBinaryNatBits
  have hsum := (hmf.prodMk hmg).comp computableInPolyTime_addBinaryNatBits
  have hsub_gf := (hmg.prodMk hmf).comp computableInPolyTime_subBinaryNatBits
  have hsub_fg := (hmf.prodMk hmg).comp computableInPolyTime_subBinaryNatBits
  have hsgn_out := ComputableInPolyTime.ite hsame hsf (ComputableInPolyTime.ite hle hsg hsf)
  have hmag_out := ComputableInPolyTime.ite hsame hsum
    (ComputableInPolyTime.ite hle hsub_gf hsub_fg)
  refine ((hsgn_out.prodMk hmag_out).comp computableInPolyTime_signedBitsToRat).of_eq fun x ↦ ?_
  have hf_eq := signedBitsToRat_int (f x)
  have hg_eq := signedBitsToRat_int (g x)
  simp only [Function.comp_apply, rat_intCast_num_natAbs]
  by_cases hsf0 : ((f x : ℚ) < 0) <;> by_cases hsg0 : ((g x : ℚ) < 0)
  · simp only [signedBitsToRat_def, hsf0, decide_true, ↓reduceIte,
      decodeBinaryBits_encodeBinaryNat] at hf_eq
    simp only [signedBitsToRat_def, hsg0, decide_true, ↓reduceIte,
      decodeBinaryBits_encodeBinaryNat] at hg_eq
    simp only [hsf0, hsg0, decide_true, Bool.and_self, Bool.not_true, Bool.or_false, ↓reduceIte,
      addBinaryNatBits_encodeBinaryNat, signedBitsToRat_def, decodeBinaryBits_encodeBinaryNat,
      Nat.cast_add, Int.cast_add]; linarith
  · simp only [signedBitsToRat_def, hsf0, decide_true, ↓reduceIte,
      decodeBinaryBits_encodeBinaryNat] at hf_eq
    simp only [signedBitsToRat_def, hsg0, decide_false, Bool.false_eq_true, ↓reduceIte,
      decodeBinaryBits_encodeBinaryNat] at hg_eq
    simp only [hsf0, hsg0, decide_true, decide_false, Bool.and_false, Bool.not_true, Bool.not_false,
      Bool.false_and, Bool.or_self, Bool.false_eq_true, ↓reduceIte, leBinaryNatBits_encodeBinaryNat]
    by_cases hle0 : (f x).natAbs ≤ (g x).natAbs
    · simp only [hle0, decide_true, ↓reduceIte, subBinaryNatBits_encodeBinaryNat,
        signedBitsToRat_def, Bool.false_eq_true, decodeBinaryBits_encodeBinaryNat,
        Nat.cast_sub hle0, Int.cast_add]; linarith
    · simp only [hle0, decide_false, Bool.false_eq_true, ↓reduceIte,
        subBinaryNatBits_encodeBinaryNat, signedBitsToRat_def, decodeBinaryBits_encodeBinaryNat,
        Nat.cast_sub (le_of_not_ge hle0), Int.cast_add]; linarith
  · simp only [signedBitsToRat_def, hsf0, decide_false, Bool.false_eq_true, ↓reduceIte,
      decodeBinaryBits_encodeBinaryNat] at hf_eq
    simp only [signedBitsToRat_def, hsg0, decide_true, ↓reduceIte,
      decodeBinaryBits_encodeBinaryNat] at hg_eq
    simp only [hsf0, hsg0, decide_false, decide_true, Bool.false_and, Bool.not_false, Bool.not_true,
      Bool.and_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, leBinaryNatBits_encodeBinaryNat]
    by_cases hle0 : (f x).natAbs ≤ (g x).natAbs
    · simp only [hle0, decide_true, ↓reduceIte, subBinaryNatBits_encodeBinaryNat,
        signedBitsToRat_def, decodeBinaryBits_encodeBinaryNat, Nat.cast_sub hle0,
        Int.cast_add]; linarith
    · simp only [hle0, decide_false, Bool.false_eq_true, ↓reduceIte,
        subBinaryNatBits_encodeBinaryNat, signedBitsToRat_def, Bool.false_eq_true,
        decodeBinaryBits_encodeBinaryNat, Nat.cast_sub (le_of_not_ge hle0), Int.cast_add]; linarith
  · simp only [signedBitsToRat_def, hsf0, decide_false, Bool.false_eq_true, ↓reduceIte,
      decodeBinaryBits_encodeBinaryNat] at hf_eq
    simp only [signedBitsToRat_def, hsg0, decide_false, Bool.false_eq_true, ↓reduceIte,
      decodeBinaryBits_encodeBinaryNat] at hg_eq
    simp only [hsf0, hsg0, decide_false, Bool.and_self, Bool.not_false, Bool.false_or, ↓reduceIte,
      addBinaryNatBits_encodeBinaryNat, signedBitsToRat_def, Bool.false_eq_true,
      decodeBinaryBits_encodeBinaryNat, Nat.cast_add, Int.cast_add]; linarith

/-- Binary subtraction of two integers `(f x - g x : ℚ)` represented in `encodeBinaryRat`. -/
theorem computableInPolyTime_intCast_sub {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℤ}
    (hf : ComputableInPolyTime ea encodeBinaryRat (fun x ↦ (f x : ℚ)))
    (hg : ComputableInPolyTime ea encodeBinaryRat (fun x ↦ (g x : ℚ))) :
    ComputableInPolyTime ea encodeBinaryRat (fun x ↦ ((f x - g x : ℤ) : ℚ)) :=
  (computableInPolyTime_intCast_add hf (computableInPolyTime_intCast_neg hg)).of_eq fun x ↦ by
    simp [sub_eq_add_neg]

/-- Binary multiplication of two integers `(f x * g x : ℚ)` represented in `encodeBinaryRat`. -/
theorem computableInPolyTime_intCast_mul {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℤ}
    (hf : ComputableInPolyTime ea encodeBinaryRat (fun x ↦ (f x : ℚ)))
    (hg : ComputableInPolyTime ea encodeBinaryRat (fun x ↦ (g x : ℚ))) :
    ComputableInPolyTime ea encodeBinaryRat (fun x ↦ ((f x * g x : ℤ) : ℚ)) := by
  have hsf := computableInPolyTime_rat_isNeg hf
  have hsg := computableInPolyTime_rat_isNeg hg
  have hmf := computableInPolyTime_rat_numAbsBits hf
  have hmg := computableInPolyTime_rat_numAbsBits hg
  have hsgn := (hsf.and hsg.not).or (hsf.not.and hsg)
  have hmag := (hmf.prodMk hmg).comp computableInPolyTime_mulBinaryNatBits
  refine ((hsgn.prodMk hmag).comp computableInPolyTime_signedBitsToRat).of_eq fun x ↦ ?_
  have hf_eq := signedBitsToRat_int (f x)
  have hg_eq := signedBitsToRat_int (g x)
  simp only [Function.comp_apply, rat_intCast_num_natAbs, mulBinaryNatBits_encodeBinaryNat,
    signedBitsToRat_def, decodeBinaryBits_encodeBinaryNat, Nat.cast_mul]
  by_cases hsf0 : ((f x : ℚ) < 0) <;> by_cases hsg0 : ((g x : ℚ) < 0)
  · simp only [signedBitsToRat_def, hsf0, decide_true, ↓reduceIte,
      decodeBinaryBits_encodeBinaryNat] at hf_eq
    simp only [signedBitsToRat_def, hsg0, decide_true, ↓reduceIte,
      decodeBinaryBits_encodeBinaryNat] at hg_eq
    simp only [hsf0, hsg0, decide_true, Bool.not_true, Bool.and_false, Bool.false_and, Bool.or_self,
      Bool.false_eq_true, ↓reduceIte, Int.cast_mul]; nlinarith
  · simp only [signedBitsToRat_def, hsf0, decide_true, ↓reduceIte,
      decodeBinaryBits_encodeBinaryNat] at hf_eq
    simp only [signedBitsToRat_def, hsg0, decide_false, Bool.false_eq_true, ↓reduceIte,
      decodeBinaryBits_encodeBinaryNat] at hg_eq
    simp only [hsf0, hsg0, decide_true, decide_false, Bool.not_false, Bool.and_true, Bool.not_true,
      Bool.false_and, Bool.or_false, ↓reduceIte, Int.cast_mul]; nlinarith
  · simp only [signedBitsToRat_def, hsf0, decide_false, Bool.false_eq_true, ↓reduceIte,
      decodeBinaryBits_encodeBinaryNat] at hf_eq
    simp only [signedBitsToRat_def, hsg0, decide_true, ↓reduceIte,
      decodeBinaryBits_encodeBinaryNat] at hg_eq
    simp only [hsf0, hsg0, decide_false, decide_true, Bool.false_and, Bool.not_false, Bool.and_self,
      Bool.false_or, ↓reduceIte, Int.cast_mul]; nlinarith
  · simp only [signedBitsToRat_def, hsf0, decide_false, Bool.false_eq_true, ↓reduceIte,
      decodeBinaryBits_encodeBinaryNat] at hf_eq
    simp only [signedBitsToRat_def, hsg0, decide_false, Bool.false_eq_true, ↓reduceIte,
      decodeBinaryBits_encodeBinaryNat] at hg_eq
    simp only [hsf0, hsg0, decide_false, Bool.false_and, Bool.and_false, Bool.or_self,
      Bool.false_eq_true, ↓reduceIte, Int.cast_mul]; nlinarith

private lemma odd_int_div_two_num_den (k : ℤ) :
    let q : ℚ := ((2 * k + 1 : ℤ) : ℚ) / 2
    q.num = 2 * k + 1 ∧ q.den = 2 := by
  set q : ℚ := ((2 * k + 1 : ℤ) : ℚ) / 2
  have h2q : (2 : ℚ) * q = ((2 * k + 1 : ℤ) : ℚ) := mul_div_cancel₀ _ two_ne_zero
  have hnum_den := Rat.num_div_den q
  have hden_pos : (0 : ℚ) < q.den := Nat.cast_pos.mpr q.den_pos
  have hcrossQ : (2 * q.num : ℚ) = ((2 * k + 1) * (q.den : ℤ) : ℚ) := by
    have : (2 : ℚ) * (q.num / q.den) = ((2 * k + 1 : ℤ) : ℚ) := by rwa [hnum_den]
    rw [mul_div_assoc', div_eq_iff hden_pos.ne'] at this
    exact_mod_cast this
  have hcross : 2 * q.num = (2 * k + 1) * (q.den : ℤ) := by exact_mod_cast hcrossQ
  have habs_cross : 2 * q.num.natAbs = (2 * k + 1).natAbs * q.den := by
    simpa [Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs hcross
  have hdvd_mul : (2 : ℕ) ∣ (2 * k + 1).natAbs * q.den := ⟨q.num.natAbs, habs_cross.symm⟩
  have hcop_odd : Nat.Coprime 2 (2 * k + 1).natAbs := by
    refine (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr fun hd ↦ ?_
    rcases hd with ⟨m, hm⟩
    have h1 : (2 * k + 1) % 2 = 1 := by omega
    have h2 : (2 : ℤ) ∣ 2 * k + 1 :=
      Int.natCast_dvd.mpr (by simpa using Dvd.intro m hm.symm)
    omega
  have h2_dvd_den : 2 ∣ q.den := hcop_odd.dvd_of_dvd_mul_left hdvd_mul
  have hden_dvd_mul : q.den ∣ 2 * q.num.natAbs := ⟨(2 * k + 1).natAbs, by linarith⟩
  have hden_dvd_2 : q.den ∣ 2 := q.reduced.symm.dvd_of_dvd_mul_right hden_dvd_mul
  have hden : q.den = 2 := Nat.dvd_antisymm hden_dvd_2 h2_dvd_den
  exact ⟨by rw [hden] at hcross; omega, hden⟩

/-- Halving an integer `x ↦ (f x : ℚ) / 2` is computable in polynomial time in `encodeBinaryRat`. -/
theorem computableInPolyTime_intCast_half {α αΓ : Type} {ea : α → List αΓ} {f : α → ℤ}
    (hf : ComputableInPolyTime ea encodeBinaryRat (fun x ↦ (f x : ℚ))) :
    ComputableInPolyTime ea encodeBinaryRat (fun x ↦ (f x : ℚ) / 2) := by
  rcases computableInPolyTime_iff.mp hf with ⟨Mf⟩
  let _ := Mf.tm.Γk₀Fin; let _ : Fintype αΓ := Fintype.ofEquiv _ Mf.inputAlphabet
  let enc0 := (id : List Bool → List Bool)
  have hsgn := computableInPolyTime_rat_isNeg hf
  have hmag := computableInPolyTime_rat_numAbsBits hf
  have hodd := hmag.comp computableInPolyTime_list_headD
  have hnum := ComputableInPolyTime.ite hodd hmag (hmag.comp computableInPolyTime_list_tail)
  have hden := ComputableInPolyTime.ite hodd
    (pconst (ea := ea) (eb := enc0) [false, true]) (pconst (ea := ea) (eb := enc0) [true])
  refine computableInPolyTime_encodeBinaryRat_of_parts (fun x ↦ (f x : ℚ) / 2)
    (fun x ↦ decide ((f x : ℚ) < 0))
    (fun x ↦ if ((fun L ↦ L.headD false) ∘ fun x ↦ encodeBinaryNat (f x : ℚ).num.natAbs) x then
      encodeBinaryNat (f x : ℚ).num.natAbs
      else (List.tail ∘ fun x ↦ encodeBinaryNat (f x : ℚ).num.natAbs) x)
    (fun x ↦ if ((fun L ↦ L.headD false) ∘ fun x ↦ encodeBinaryNat (f x : ℚ).num.natAbs) x then
      [false, true] else [true])
    hsgn hnum hden
    (fun x ↦ Bool.eq_iff_iff.mpr ⟨fun h ↦ div_neg_of_neg_of_pos (of_decide_eq_true h) (by norm_num),
      fun h ↦ decide_eq_true (by linarith [of_decide_eq_true h])⟩)
    (fun x ↦ ?_) (fun x ↦ ?_)
  · simp only [Function.comp_apply, rat_intCast_num_natAbs]
    rcases Int.even_or_odd' (f x) with ⟨k, hfk | hfk⟩
    · rw [hfk]
      have hq : (((2 * k : ℤ) : ℚ) / 2) = (k : ℚ) := by push_cast; ring
      rw [hq, rat_intCast_num_natAbs]
      rcases eq_or_ne k 0 with rfl | hk0
      · simp [encodeBinaryNat_def]
      · have hne2 : (2 * k).natAbs ≠ 0 := by simp [hk0]
        have habs2 : (2 * k).natAbs = 2 * k.natAbs := by simp [Int.natAbs_mul]
        rw [encodeBinaryNat_eq_cons_of_ne _ hne2, habs2,
          show (2 * k.natAbs) % 2 = 0 by omega, show (2 * k.natAbs) / 2 = k.natAbs by omega]
        simp
    · rw [hfk]
      obtain ⟨hq_num, _⟩ := odd_int_div_two_num_den k
      have hne : (2 * k + 1).natAbs ≠ 0 := by omega
      have hmod : (2 * k + 1).natAbs % 2 = 1 := by omega
      have hhd : (encodeBinaryNat (2 * k + 1).natAbs).headD false = true := by
        rw [encodeBinaryNat_eq_cons_of_ne _ hne]; simp [hmod]
      simp only [hhd, ↓reduceIte, hq_num]
  · simp only [Function.comp_apply, rat_intCast_num_natAbs]
    rcases Int.even_or_odd' (f x) with ⟨k, hfk | hfk⟩
    · rw [hfk]
      have hq : (((2 * k : ℤ) : ℚ) / 2) = (k : ℚ) := by push_cast; ring
      rw [hq, rat_intCast_den]
      rcases eq_or_ne k 0 with rfl | hk0
      · simp [encodeBinaryNat_def, Nat.one_bits]
      · have hne2 : (2 * k).natAbs ≠ 0 := by simp [hk0]
        have habs2 : (2 * k).natAbs = 2 * k.natAbs := by simp [Int.natAbs_mul]
        rw [encodeBinaryNat_eq_cons_of_ne _ hne2, habs2, show (2 * k.natAbs) % 2 = 0 by omega]
        simp [encodeBinaryNat_def, Nat.one_bits]
    · rw [hfk]
      obtain ⟨_, hq_den⟩ := odd_int_div_two_num_den k
      have hne : (2 * k + 1).natAbs ≠ 0 := by omega
      have hmod : (2 * k + 1).natAbs % 2 = 1 := by omega
      have hhd : (encodeBinaryNat (2 * k + 1).natAbs).headD false = true := by
        rw [encodeBinaryNat_eq_cons_of_ne _ hne]; simp [hmod]
      simp only [hhd, ↓reduceIte, hq_den]
      rw [encodeBinaryNat_eq_cons_of_ne 2 (by decide)]
      simp [encodeBinaryNat_def, Nat.one_bits]

/-- Bounded integer sum `a ↦ ((∑ r ∈ Finset.range (L a), h (a, r) : ℤ) : ℚ)` is computable in
polynomial time whenever `L` is unary poly-time and `(a, r) ↦ (h (a, r) : ℚ)` is poly-time in
`encodeBinaryRat`. -/
theorem computableInPolyTime_intCast_sum_range {α αΓ : Type} {ea : α → List αΓ}
    (L : α → ℕ) (h : α × ℕ → ℤ)
    (hL : ComputableInPolyTime ea unaryUnit L)
    (hh : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBinaryRat
      (fun p ↦ (h p : ℚ))) :
    ComputableInPolyTime ea encodeBinaryRat
      (fun a ↦ ((∑ r ∈ Finset.range (L a), h (a, r) : ℤ) : ℚ)) := by
  rcases computableInPolyTime_iff.mp hL with ⟨ML⟩
  let _ := ML.tm.Γk₀Fin; let _ : Fintype αΓ := Fintype.ofEquiv _ ML.inputAlphabet
  let enc0 := (id : List Bool → List Bool)
  let posTerm : α × ℕ → ℕ := fun p ↦ if 0 ≤ h p then (h p).natAbs else 0
  let negTerm : α × ℕ → ℕ := fun p ↦ if h p < 0 then (h p).natAbs else 0
  have hposTerm : ComputableInPolyTime (encodeProdList ea unaryUnit) enc0
      (fun p ↦ encodeBinaryNat (posTerm p)) :=
    (ComputableInPolyTime.ite (computableInPolyTime_rat_isNeg hh)
      (pconst (ea := encodeProdList ea unaryUnit) [])
      (computableInPolyTime_rat_numAbsBits hh)).of_eq fun p ↦ by
        dsimp only [posTerm]
        by_cases hlt : h p < 0
        · have hltQ : (h p : ℚ) < 0 := Int.cast_lt_zero.mpr hlt
          simp [hltQ, not_le.mpr hlt, encodeBinaryNat_def]
        · have hge : 0 ≤ h p := not_lt.mp hlt
          have hnotQ : ¬ (h p : ℚ) < 0 := not_lt.mpr (by exact_mod_cast hge)
          simp [hnotQ, hge]
  have hnegTerm : ComputableInPolyTime (encodeProdList ea unaryUnit) enc0
      (fun p ↦ encodeBinaryNat (negTerm p)) :=
    (ComputableInPolyTime.ite (computableInPolyTime_rat_isNeg hh)
      (computableInPolyTime_rat_numAbsBits hh)
      (pconst (ea := encodeProdList ea unaryUnit) [])).of_eq fun p ↦ by
        dsimp only [negTerm]
        by_cases hlt : h p < 0
        · have hltQ : (h p : ℚ) < 0 := Int.cast_lt_zero.mpr hlt
          simp [hltQ, hlt]
        · have hnotQ : ¬ (h p : ℚ) < 0 := not_lt.mpr (by exact_mod_cast not_lt.mp hlt)
          simp [hnotQ, hlt, encodeBinaryNat_def]
  have hpos := computableInPolyTime_intCast_of_natBits
    (computableInPolyTime_encodeBinaryNat_sum_range L posTerm hL hposTerm)
  have hneg := computableInPolyTime_intCast_of_natBits
    (computableInPolyTime_encodeBinaryNat_sum_range L negTerm hL hnegTerm)
  refine (computableInPolyTime_intCast_sub hpos hneg).of_eq fun a ↦ ?_
  congr 1; push_cast
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  dsimp only [posTerm, negTerm]
  by_cases hlt : h (a, r) < 0
  · simp [hlt, not_le.mpr hlt, Int.ofNat_natAbs_of_nonpos hlt.le]
  · have hge : 0 ≤ h (a, r) := not_lt.mp hlt
    simp [hlt, hge, Int.ofNat_natAbs_of_nonneg hge]

end Computability
