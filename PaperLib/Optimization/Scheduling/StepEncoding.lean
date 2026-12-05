module

public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
public import PaperLib.Optimization.Scheduling.StepDeterioration

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Data.Nat.Digits.Lemmas

/-!
# Binary `ArrayMachine` Arithmetic and `StepDetSymbol` Polynomial-Time Decoding

Polynomial-time LSB-first unsigned and signed-magnitude binary integer arithmetic over `List Bool`
together with a 3-bit `FinTM2` symbol-triplet decoder for `Scheduling.StepDetSymbol`. These
primitives underpin both the polynomial-time certificate verifiers in
`PaperLib.Optimization.Scheduling.StepVerification` and the Cheng–Ding Karp reduction in
`PaperLib.Optimization.Scheduling.StepComplexity`.

## Main declarations

- **Unsigned LSB-first binary `ArrayMachine` arithmetic**: `Scheduling.binVal`,
  `Scheduling.binAdd`, `Scheduling.binLe`, `Scheduling.binSub`, `Scheduling.binMul`,
  `Scheduling.binOfUnary`, `Scheduling.binTrim`, with `@[simp]` evaluation laws, length bounds, and
  `ComputableInPolyTime` proofs.
- **Signed magnitude-and-sign binary `ArrayMachine` arithmetic**: `Scheduling.sgnVal`,
  `Scheduling.sgnMk`, `Scheduling.sgnAdd`, `Scheduling.sgnNeg`, `Scheduling.sgnSub`,
  `Scheduling.sgnNonneg`, `Scheduling.sgnLe`, `Scheduling.sgnMaxZero`, with `@[simp]` evaluation
  laws, length bounds, and `ComputableInPolyTime` proofs.
- **`StepDetSymbol` 3-bit `FinTM2` triplet encoding and decoding**:
  `Scheduling.symToRevTriplet`, `Scheduling.revDecode`,
  `Scheduling.binEncodeNatRevTriplets`, `Scheduling.revDecode_flatMap_reverse`,
  `Scheduling.computableInPolyTime_revDecode`, and
  `Scheduling.computableInPolyTime_binEncodeNatRevTriplets`.
-/

public section

namespace Scheduling

open Computability Turing

section Combinators

private abbrev idB : List Bool → List Bool := id

private lemma pfst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma psnd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma pconst {α β αΓ βΓ : Type} [Finite αΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

private lemma ple {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary

private lemma pmax {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ max (f x) (g x)) :=
  (ComputableInPolyTime.ite (ple hf hg) hg hf).of_eq fun x ↦ by
    by_cases h : f x ≤ g x
    · simp [h]
    · simp [h, Nat.le_of_not_le h]

private lemma pgetD {α αΓ : Type} {ea : α → List αΓ} {f : α → List Bool} {g : α → ℕ}
    (hf : ComputableInPolyTime ea idB f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD

private lemma pcons {α αΓ : Type} {ea : α → List αΓ} {b : α → Bool} {f : α → List Bool}
    (hb : ComputableInPolyTime ea encodeBool b) (hf : ComputableInPolyTime ea idB f) :
    ComputableInPolyTime ea idB (fun x ↦ b x :: f x) :=
  (hb.prodMk hf).comp computableInPolyTime_list_cons

private lemma pappend {α αΓ : Type} {ea : α → List αΓ} {f g : α → List Bool}
    (hf : ComputableInPolyTime ea idB f) (hg : ComputableInPolyTime ea idB g) :
    ComputableInPolyTime ea idB (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append

private lemma plen {α αΓ : Type} {ea : α → List αΓ} {f : α → List Bool}
    (hf : ComputableInPolyTime ea idB f) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ (f x).length) :=
  hf.comp (computableInPolyTime_length idB)

private abbrev binStepEnc :=
  encodeProdList (encodeProdList (encodeProdList idB idB) unaryUnit) idB

private lemma pbinStep_ak :
    ComputableInPolyTime binStepEnc encodeBool (fun p ↦ p.1.1.1.getD p.1.2 false) := by
  have hp1 : ComputableInPolyTime binStepEnc
      (encodeProdList (encodeProdList idB idB) unaryUnit) Prod.fst := pfst
  exact pgetD ((hp1.comp pfst).comp pfst) (hp1.comp psnd)

private lemma pbinStep_bk :
    ComputableInPolyTime binStepEnc encodeBool (fun p ↦ p.1.1.2.getD p.1.2 false) := by
  have hp1 : ComputableInPolyTime binStepEnc
      (encodeProdList (encodeProdList idB idB) unaryUnit) Prod.fst := pfst
  exact pgetD ((hp1.comp pfst).comp psnd) (hp1.comp psnd)

private lemma pxor {α αΓ : Type} {ea : α → List αΓ} {x y : α → Bool}
    (hx : ComputableInPolyTime ea encodeBool x) (hy : ComputableInPolyTime ea encodeBool y) :
    ComputableInPolyTime ea encodeBool (fun z ↦ xor (x z) (y z)) :=
  (hx.beq_bool hy).not.of_eq fun z ↦ by cases x z <;> cases y z <;> rfl

end Combinators

/-! ### Unsigned LSB-First Binary `ArrayMachine` Arithmetic -/

section UnsignedBinary

/-- Unsigned natural-number value of an LSB-first bit list. -/
def binVal : List Bool → ℕ
  | [] => 0
  | b :: bs => b.toNat + 2 * binVal bs

@[simp, grind =] theorem binVal_nil : binVal [] = 0 := by rfl

@[simp, grind =] theorem binVal_cons (b : Bool) (bs : List Bool) :
    binVal (b :: bs) = b.toNat + 2 * binVal bs := by rfl

/-- Dropping the least-significant bit divides `binVal` by `2`. -/
theorem binVal_tail (bs : List Bool) : binVal bs.tail = binVal bs / 2 := by
  cases bs with
  | nil => rfl
  | cons b bs =>
    cases b
    · simp [binVal_cons]
    · simp [binVal_cons]; omega

/-- The least-significant bit `bs.headD false` decides parity `binVal bs % 2 = 1`. -/
theorem headD_eq_decide_mod_two (bs : List Bool) :
    bs.headD false = decide (binVal bs % 2 = 1) := by
  cases bs with
  | nil => rfl
  | cons b bs => cases b <;> simp [binVal_cons]

/-- Value of concatenated LSB-first bit lists. -/
theorem binVal_append (xs ys : List Bool) :
    binVal (xs ++ ys) = binVal xs + 2 ^ xs.length * binVal ys := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, pow_succ]; ring

/-- Every LSB-first bit list `bs` represents a natural number strictly below `2 ^ bs.length`. -/
theorem binVal_lt_two_pow (bs : List Bool) : binVal bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp
  | cons b bs ih => cases b <;> simp [pow_succ] <;> omega

private lemma binVal_replicate_false (k : ℕ) : binVal (List.replicate k false) = 0 := by
  induction k with | zero => rfl | succ k ih => simp [List.replicate_succ, ih]

private lemma binVal_take_succ (bs : List Bool) (k : ℕ) :
    binVal (bs.take (k + 1)) = binVal (bs.take k) + 2 ^ k * (bs.getD k false).toNat := by
  induction bs generalizing k with
  | nil => simp
  | cons b bs ih =>
    cases k with
    | zero => simp
    | succ k => simp [ih k, pow_succ]; ring

private lemma binVal_take_of_le (bs : List Bool) {n : ℕ} (hn : bs.length ≤ n) :
    binVal (bs.take n) = binVal bs := by rw [List.take_of_length_le hn]

private def binAddStep (p : ((List Bool × List Bool) × ℕ) × List Bool) : List Bool :=
  let ak := p.1.1.1.getD p.1.2 false
  let bk := p.1.1.2.getD p.1.2 false
  let c := p.2.headD false
  let s := xor (xor ak bk) c
  let c' := (ak && bk) || (ak && c) || (bk && c)
  c' :: s :: p.2.tail

/-- LSB-first ripple-carry binary addition on `List Bool`. -/
def binAdd (a b : List Bool) : List Bool :=
  (iterUnary binAddStep (fun _ ↦ [false]) (a, b) (max a.length b.length)).reverse

private lemma binAdd_bit_eq : ∀ ak bk c : Bool,
    (xor (xor ak bk) c).toNat + 2 * ((ak && bk) || (ak && c) || (bk && c)).toNat =
      ak.toNat + bk.toNat + c.toNat := by decide

private lemma binAdd_iter_inv (a b : List Bool) (j : ℕ) :
    ∃ (c : Bool) (out : List Bool),
      iterUnary binAddStep (fun _ ↦ [false]) (a, b) j = c :: out.reverse ∧
      out.length = j ∧
      binVal out + 2 ^ j * c.toNat = binVal (a.take j) + binVal (b.take j) := by
  induction j with
  | zero => exact ⟨false, [], iterUnary_zero _ _ _, rfl, by simp⟩
  | succ j ih =>
    obtain ⟨c, out, hst, hlen, hval⟩ := ih
    let ak := a.getD j false
    let bk := b.getD j false
    let s := xor (xor ak bk) c
    let c' := (ak && bk) || (ak && c) || (bk && c)
    have hbit : s.toNat + 2 * c'.toNat = ak.toNat + bk.toNat + c.toNat := binAdd_bit_eq ak bk c
    refine ⟨c', out ++ [s], ?_, by simp [hlen], ?_⟩
    · rw [iterUnary_succ, hst]; simp [binAddStep, ak, bk, s, c']
    · rw [binVal_append, hlen, binVal_cons, binVal_nil, mul_zero, add_zero,
        binVal_take_succ, binVal_take_succ, pow_succ]
      calc binVal out + 2 ^ j * s.toNat + 2 ^ j * 2 * c'.toNat
          = binVal out + 2 ^ j * (s.toNat + 2 * c'.toNat) := by ring
        _ = (binVal out + 2 ^ j * c.toNat) + 2 ^ j * ak.toNat + 2 ^ j * bk.toNat := by
            rw [hbit]; ring
        _ = binVal (a.take j) + 2 ^ j * ak.toNat + (binVal (b.take j) + 2 ^ j * bk.toNat) := by
            rw [hval]; ring

@[simp, grind =] theorem binVal_binAdd (a b : List Bool) :
    binVal (binAdd a b) = binVal a + binVal b := by
  let n := max a.length b.length
  obtain ⟨c, out, hst, hlen, hval⟩ := binAdd_iter_inv a b n
  simp only [binAdd, n, hst, List.reverse_cons, List.reverse_reverse, binVal_append, hlen,
    binVal_cons, binVal_nil, mul_zero, add_zero]
  rwa [binVal_take_of_le a (le_max_left _ _), binVal_take_of_le b (le_max_right _ _)] at hval

/-- Bit-length of `binAdd a b`. -/
theorem length_binAdd (a b : List Bool) :
    (binAdd a b).length = max a.length b.length + 1 := by
  obtain ⟨c, out, hst, hlen, _⟩ := binAdd_iter_inv a b (max a.length b.length)
  simp [binAdd, hst, hlen]

/-- `binAdd` is computable in deterministic polynomial time. -/
theorem computableInPolyTime_binAdd :
    ComputableInPolyTime (encodeProdList id id) id (fun p ↦ binAdd p.1 p.2) := by
  have hc : ComputableInPolyTime binStepEnc encodeBool (fun p ↦ p.2.headD false) :=
    psnd.comp computableInPolyTime_list_headD
  have hs := pxor (pxor pbinStep_ak pbinStep_bk) hc
  have hc' := ((pbinStep_ak.and pbinStep_bk).or (pbinStep_ak.and hc)).or (pbinStep_bk.and hc)
  have hstep : ComputableInPolyTime binStepEnc idB binAddStep :=
    pcons hc' (pcons hs (psnd.comp computableInPolyTime_list_tail))
  have hiter := (pmax (plen (pfst (ea := idB) (eb := idB)))
    (plen (psnd (ea := idB) (eb := idB)))).iterate_unary
    (pconst [false]) hstep (Polynomial.X + Polynomial.C 1) fun ⟨a, b⟩ j hj ↦ by
      dsimp only at hj
      obtain ⟨c, out, hst, hlen, _⟩ := binAdd_iter_inv a b j
      rw [hst]; simp only [List.length_cons, List.length_reverse, hlen,
        length_encodeProdList, id_eq, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      omega
  exact (hiter.comp computableInPolyTime_list_reverse).of_eq fun _ ↦ rfl

private def binLeStep (p : ((List Bool × List Bool) × ℕ) × List Bool) : List Bool :=
  let ak := p.1.1.1.getD p.1.2 false
  let bk := p.1.1.2.getD p.1.2 false
  [if ak == bk then p.2.headD false else bk]

/-- LSB-first unsigned binary comparison `binVal a ≤ binVal b`. -/
def binLe (a b : List Bool) : Bool :=
  (iterUnary binLeStep (fun _ ↦ [true]) (a, b) (max a.length b.length)).headD false

private lemma binLe_iter_inv (a b : List Bool) (j : ℕ) :
    iterUnary binLeStep (fun _ ↦ [true]) (a, b) j =
      [decide (binVal (a.take j) ≤ binVal (b.take j))] := by
  induction j with
  | zero => rw [iterUnary_zero]; simp
  | succ j ih =>
    rw [iterUnary_succ, ih]
    have ha' : binVal (a.take j) < 2 ^ j :=
      lt_of_lt_of_le (binVal_lt_two_pow (a.take j))
        (Nat.pow_le_pow_right (by decide) (List.length_take_le j a))
    have hb' : binVal (b.take j) < 2 ^ j :=
      lt_of_lt_of_le (binVal_lt_two_pow (b.take j))
        (Nat.pow_le_pow_right (by decide) (List.length_take_le j b))
    dsimp only [binLeStep, List.headD_cons]
    rw [binVal_take_succ, binVal_take_succ]
    cases hak : a.getD j false <;> cases hbk : b.getD j false
    · simp
    · simp only [Bool.false_beq, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Bool.toNat_false, Bool.toNat_true, mul_zero, mul_one, add_zero, List.cons.injEq, and_true]
      symm; exact decide_eq_true (by omega)
    · simp only [Bool.true_beq, Bool.false_eq_true, ↓reduceIte,
        Bool.toNat_false, Bool.toNat_true, mul_zero, mul_one, add_zero, List.cons.injEq, and_true]
      symm; exact decide_eq_false (by omega)
    · simp only [BEq.rfl, ↓reduceIte, Bool.toNat_true, mul_one, List.cons.injEq, and_true]
      exact decide_eq_decide.mpr ⟨fun h ↦ by omega, fun h ↦ by omega⟩

@[simp, grind =] theorem binLe_eq_decide (a b : List Bool) :
    binLe a b = decide (binVal a ≤ binVal b) := by
  simp only [binLe, binLe_iter_inv, List.headD_cons,
    binVal_take_of_le a (le_max_left _ _), binVal_take_of_le b (le_max_right _ _)]

/-- `binLe` is computable in deterministic polynomial time. -/
theorem computableInPolyTime_binLe :
    ComputableInPolyTime (encodeProdList id id) encodeBool (fun p ↦ binLe p.1 p.2) := by
  have hstep : ComputableInPolyTime binStepEnc idB binLeStep :=
    (ComputableInPolyTime.ite (pbinStep_ak.beq_bool pbinStep_bk)
      (psnd.comp computableInPolyTime_list_headD) pbinStep_bk).comp
      computableInPolyTime_list_encodeBool_to_list
  have hiter := (pmax (plen (pfst (ea := idB) (eb := idB)))
    (plen (psnd (ea := idB) (eb := idB)))).iterate_unary
    (pconst [true]) hstep (Polynomial.C 1) fun ⟨a, b⟩ j _ ↦ by
      rw [binLe_iter_inv]; simp
  exact (hiter.comp computableInPolyTime_list_headD).of_eq fun _ ↦ rfl

private def binSubStep (p : ((List Bool × List Bool) × ℕ) × List Bool) : List Bool :=
  let ak := p.1.1.1.getD p.1.2 false
  let bk := p.1.1.2.getD p.1.2 false
  let br := p.2.headD false
  let d := xor (xor ak bk) br
  let br' := (!ak && (bk || br)) || (ak && bk && br)
  br' :: d :: p.2.tail

/-- LSB-first saturating binary subtraction on `List Bool`. -/
def binSub (a b : List Bool) : List Bool :=
  if binLe b a then (iterUnary binSubStep (fun _ ↦ [false]) (a, b) a.length).tail.reverse else []

private lemma binSub_bit_eq : ∀ ak bk br : Bool,
    (xor (xor ak bk) br).toNat + bk.toNat + br.toNat =
      ak.toNat + 2 * ((!ak && (bk || br)) || (ak && bk && br)).toNat := by decide

private lemma binSub_iter_inv (a b : List Bool) (j : ℕ) :
    ∃ (br : Bool) (out : List Bool),
      iterUnary binSubStep (fun _ ↦ [false]) (a, b) j = br :: out.reverse ∧
      out.length = j ∧
      binVal out + binVal (b.take j) = binVal (a.take j) + 2 ^ j * br.toNat := by
  induction j with
  | zero => exact ⟨false, [], iterUnary_zero _ _ _, rfl, by simp⟩
  | succ j ih =>
    obtain ⟨br, out, hst, hlen, hval⟩ := ih
    let ak := a.getD j false
    let bk := b.getD j false
    let d := xor (xor ak bk) br
    let br' := (!ak && (bk || br)) || (ak && bk && br)
    have hbit : d.toNat + bk.toNat + br.toNat = ak.toNat + 2 * br'.toNat := binSub_bit_eq ak bk br
    refine ⟨br', out ++ [d], ?_, by simp [hlen], ?_⟩
    · rw [iterUnary_succ, hst]; simp [binSubStep, ak, bk, d, br']
    · rw [binVal_append, hlen, binVal_cons, binVal_nil, mul_zero, add_zero,
        binVal_take_succ, binVal_take_succ, pow_succ]
      calc binVal out + 2 ^ j * d.toNat + (binVal (b.take j) + 2 ^ j * bk.toNat)
          = (binVal out + binVal (b.take j)) + 2 ^ j * (d.toNat + bk.toNat) := by ring
        _ = binVal (a.take j) + 2 ^ j * (d.toNat + bk.toNat + br.toNat) := by rw [hval]; ring
        _ = binVal (a.take j) + 2 ^ j * ak.toNat + 2 ^ j * 2 * br'.toNat := by rw [hbit]; ring

private lemma binVal_take_le (bs : List Bool) (j : ℕ) : binVal (bs.take j) ≤ binVal bs := by
  have h := binVal_append (bs.take j) (bs.drop j)
  rw [List.take_append_drop] at h; omega

private lemma binVal_eq_take_of_lt_pow (bs : List Bool) {j : ℕ} (h : binVal bs < 2 ^ j) :
    binVal (bs.take j) = binVal bs := by
  by_cases hj : bs.length ≤ j
  · exact binVal_take_of_le bs hj
  · have hsp := binVal_append (bs.take j) (bs.drop j)
    rw [List.take_append_drop, List.length_take_of_le (by omega)] at hsp
    have hzero : binVal (bs.drop j) = 0 := by
      by_contra hne
      have h1 : 1 ≤ binVal (bs.drop j) := Nat.pos_of_ne_zero hne
      have h2 : 2 ^ j ≤ 2 ^ j * binVal (bs.drop j) :=
        by simpa using Nat.mul_le_mul_left (2 ^ j) h1
      omega
    rw [hzero, mul_zero, add_zero] at hsp; exact hsp.symm

@[simp, grind =] theorem binVal_binSub (a b : List Bool) :
    binVal (binSub a b) = binVal a - binVal b := by
  dsimp only [binSub]; rw [binLe_eq_decide]
  split_ifs with hle
  · have hle' : binVal b ≤ binVal a := of_decide_eq_true hle
    obtain ⟨br, out, hst, hlen, hval⟩ := binSub_iter_inv a b a.length
    rw [hst, List.tail_cons, List.reverse_reverse]
    have ha := binVal_take_of_le a le_rfl
    have hb_lt : binVal b < 2 ^ a.length := lt_of_le_of_lt hle' (binVal_lt_two_pow a)
    have hb := binVal_eq_take_of_lt_pow b hb_lt
    rw [ha, hb] at hval
    have hout_lt : binVal out < 2 ^ a.length := hlen ▸ binVal_lt_two_pow out
    have hbr : br = false := by
      cases br
      · rfl
      · simp only [Bool.toNat_true, mul_one] at hval; omega
    subst hbr; simp only [Bool.toNat_false, mul_zero, add_zero] at hval; omega
  · have hgt : ¬ binVal b ≤ binVal a := by simpa using hle
    rw [binVal_nil]; omega

/-- Bit-length bound for `binSub a b`. -/
theorem length_binSub_le (a b : List Bool) : (binSub a b).length ≤ a.length := by
  dsimp only [binSub]; split_ifs
  · obtain ⟨br, out, hst, hlen, _⟩ := binSub_iter_inv a b a.length
    simp [hst, hlen]
  · simp

/-- `binSub` is computable in deterministic polynomial time. -/
theorem computableInPolyTime_binSub :
    ComputableInPolyTime (encodeProdList id id) id (fun p ↦ binSub p.1 p.2) := by
  have hbr : ComputableInPolyTime binStepEnc encodeBool (fun p ↦ p.2.headD false) :=
    psnd.comp computableInPolyTime_list_headD
  have hd := pxor (pxor pbinStep_ak pbinStep_bk) hbr
  have hbr' := (pbinStep_ak.not.and (pbinStep_bk.or hbr)).or ((pbinStep_ak.and pbinStep_bk).and hbr)
  have hstep : ComputableInPolyTime binStepEnc idB binSubStep :=
    pcons hbr' (pcons hd (psnd.comp computableInPolyTime_list_tail))
  have hiter := (plen (pfst (ea := idB) (eb := idB))).iterate_unary
    (pconst [false]) hstep (Polynomial.X + Polynomial.C 1) fun ⟨a, b⟩ j hj ↦ by
      dsimp only at hj
      obtain ⟨br, out, hst, hlen, _⟩ := binSub_iter_inv a b j
      rw [hst]; simp only [List.length_cons, List.length_reverse, hlen,
        length_encodeProdList, id_eq, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      omega
  have hp_ba : ComputableInPolyTime (encodeProdList idB idB) (encodeProdList idB idB)
      (fun p ↦ (p.2, p.1)) :=
    (psnd (ea := idB) (eb := idB)).prodMk (pfst (ea := idB) (eb := idB))
  exact (ComputableInPolyTime.ite (hp_ba.comp computableInPolyTime_binLe)
    ((hiter.comp computableInPolyTime_list_tail).comp computableInPolyTime_list_reverse)
    (pconst [])).of_eq fun _ ↦ rfl

private def binMulStep (p : ((List Bool × List Bool) × ℕ) × List Bool) : List Bool :=
  if p.1.1.2.getD p.1.2 false then
    binAdd p.2 (List.replicate p.1.2 false ++ p.1.1.1)
  else p.2

/-- LSB-first shift-and-add binary multiplication on `List Bool`. -/
def binMul (a b : List Bool) : List Bool :=
  iterUnary binMulStep (fun _ ↦ []) (a, b) b.length

private lemma binMul_iter_inv (a b : List Bool) (j : ℕ) :
    binVal (iterUnary binMulStep (fun _ ↦ []) (a, b) j) = binVal a * binVal (b.take j) ∧
      (iterUnary binMulStep (fun _ ↦ []) (a, b) j).length ≤ a.length + 2 * j := by
  induction j with
  | zero => rw [iterUnary_zero]; simp
  | succ j ih =>
    rw [iterUnary_succ]; dsimp only [binMulStep]
    rw [binVal_take_succ]
    cases hbk : b.getD j false
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, mul_zero, add_zero]
      exact ⟨ih.1, by omega⟩
    · simp only [↓reduceIte, Bool.toNat_true, mul_one]
      refine ⟨?_, ?_⟩
      · rw [binVal_binAdd, ih.1, binVal_append, binVal_replicate_false, List.length_replicate,
          zero_add]; ring
      · rw [length_binAdd, List.length_append, List.length_replicate]; omega

@[simp, grind =] theorem binVal_binMul (a b : List Bool) :
    binVal (binMul a b) = binVal a * binVal b := by
  simpa [binMul, binVal_take_of_le b le_rfl] using (binMul_iter_inv a b b.length).1

/-- Bit-length bound for `binMul a b`. -/
theorem length_binMul_le (a b : List Bool) :
    (binMul a b).length ≤ a.length + 2 * b.length := by
  exact (binMul_iter_inv a b b.length).2

/-- `binMul` is computable in deterministic polynomial time. -/
theorem computableInPolyTime_binMul :
    ComputableInPolyTime (encodeProdList id id) id (fun p ↦ binMul p.1 p.2) := by
  have hp1 : ComputableInPolyTime binStepEnc
      (encodeProdList (encodeProdList idB idB) unaryUnit) Prod.fst := pfst
  have hk : ComputableInPolyTime binStepEnc unaryUnit (fun p ↦ p.1.2) := hp1.comp psnd
  have hrep := (hk.prodMk (pconst false)).comp computableInPolyTime_list_replicate
  have hshift := pappend hrep ((hp1.comp pfst).comp pfst)
  have hst_cur : ComputableInPolyTime binStepEnc idB Prod.snd := psnd
  have hstep : ComputableInPolyTime binStepEnc idB binMulStep :=
    ComputableInPolyTime.ite pbinStep_bk
      ((hst_cur.prodMk hshift).comp computableInPolyTime_binAdd) hst_cur
  exact ((plen (psnd (ea := idB) (eb := idB))).iterate_unary
    (pconst []) hstep (Polynomial.C 2 * Polynomial.X) fun ⟨a, b⟩ j hj ↦ by
      dsimp only at hj
      have hlen := (binMul_iter_inv a b j).2
      simp only [length_encodeProdList, id_eq, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X]; omega).of_eq fun _ ↦ rfl

/-- Conversion from unary `ℕ` (`unaryUnit`) to LSB-first binary `List Bool`. -/
def binOfUnary (n : ℕ) : List Bool :=
  iterUnary (fun p ↦ binAdd p.2 [true]) (fun _ ↦ []) n n

private lemma binOfUnary_iter_inv (n j : ℕ) :
    binVal (iterUnary (fun p : (ℕ × ℕ) × List Bool ↦ binAdd p.2 [true]) (fun _ ↦ []) n j) = j ∧
      (iterUnary (fun p : (ℕ × ℕ) × List Bool ↦ binAdd p.2 [true]) (fun _ ↦ []) n j).length ≤
        2 * j := by
  induction j with
  | zero => rw [iterUnary_zero]; simp
  | succ j ih =>
    rw [iterUnary_succ, binVal_binAdd, length_binAdd, ih.1]
    have h2 := ih.2
    exact ⟨by simp, by simp only [List.length_singleton]; omega⟩

@[simp, grind =] theorem binVal_binOfUnary (n : ℕ) : binVal (binOfUnary n) = n := by
  exact (binOfUnary_iter_inv n n).1

/-- Bit-length bound for `binOfUnary n`. -/
theorem length_binOfUnary_le (n : ℕ) : (binOfUnary n).length ≤ 2 * n := by
  exact (binOfUnary_iter_inv n n).2

/-- `binOfUnary` is computable in deterministic polynomial time from `unaryUnit`. -/
theorem computableInPolyTime_binOfUnary :
    ComputableInPolyTime unaryUnit id binOfUnary := by
  let enc1 := encodeProdList unaryUnit unaryUnit
  let enc2 := encodeProdList enc1 idB
  have hstep : ComputableInPolyTime enc2 idB (fun p ↦ binAdd p.2 [true]) :=
    ((psnd (ea := enc1) (eb := idB)).prodMk (pconst [true])).comp computableInPolyTime_binAdd
  exact ((computableInPolyTime_id unaryUnit).iterate_unary (pconst []) hstep
    (Polynomial.C 2 * Polynomial.X) fun n j hj ↦ by
      dsimp only [id_eq] at hj
      have hlen := (binOfUnary_iter_inv n j).2
      rw [length_unaryUnit]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega).of_eq fun _ ↦ rfl

private def binTrimLen (bs : List Bool) : ℕ :=
  ((List.range bs.length).filter fun i ↦
    (List.range bs.length).any fun j ↦ decide (i ≤ j) && bs.getD j false).length

/-- Strips trailing `false` high-order bits from an LSB-first bit list to canonical `Nat.digits 2`
form. -/
def binTrim (bs : List Bool) : List Bool :=
  (List.range (binTrimLen bs)).map fun i ↦ bs.getD i false

/-- `binTrim bs` has length at most `bs.length`. -/
theorem length_binTrim_le (bs : List Bool) : (binTrim bs).length ≤ bs.length := by
  dsimp only [binTrim, binTrimLen]
  rw [List.length_map, List.length_range]
  exact (List.length_filter_le _ _).trans (by simp)

/-- `binTrim` is computable in deterministic polynomial time. -/
theorem computableInPolyTime_binTrim : ComputableInPolyTime id id binTrim := by
  let enc1 := encodeProdList idB unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have hp1 : ComputableInPolyTime enc2 enc1 Prod.fst := pfst
  have hlen1 : ComputableInPolyTime enc1 unaryUnit (fun q : List Bool × ℕ ↦ q.1.length) :=
    plen pfst
  have hany : ComputableInPolyTime enc1 encodeBool
      (fun q : List Bool × ℕ ↦ (List.range q.1.length).any
        fun j ↦ decide (q.2 ≤ j) && q.1.getD j false) :=
    hlen1.exists_lt ((ple (hp1.comp psnd) psnd).and (pgetD (hp1.comp pfst) psnd))
  have htlen : ComputableInPolyTime idB unaryUnit binTrimLen :=
    (plen (computableInPolyTime_id idB)).count_lt hany
  exact (htlen.build_bool_list (pgetD pfst psnd)).of_eq fun _ ↦ rfl

private lemma binTrim_eq_take (bs : List Bool) : binTrim bs = bs.take (binTrimLen bs) := by
  have hle : binTrimLen bs ≤ bs.length := (List.length_filter_le _ _).trans (by simp)
  refine List.ext_getElem (by simp [binTrim, Nat.min_eq_left hle]) fun i hi1 _ ↦ ?_
  simp only [binTrim, List.length_map, List.length_range] at hi1
  simp [binTrim, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (lt_of_lt_of_le hi1 hle)]

/-- `binTrim bs` equals the canonical LSB-first base-2 digit list of `binVal bs`. -/
theorem binTrim_eq_digits (bs : List Bool) :
    binTrim bs = (Nat.digits 2 (binVal bs)).map (fun d ↦ decide (d = 1)) := by
  induction bs with
  | nil => simp [binTrim, binTrimLen]
  | cons b bs ih =>
    have hex_zero : (∃ j < (b :: bs).length, (b :: bs).getD j false = true) ↔
        binVal (b :: bs) ≠ 0 := by
      constructor
      · rintro ⟨j, hj, htrue⟩ h0
        have ht := binVal_take_succ (b :: bs) j
        have hle := binVal_take_le (b :: bs) (j + 1)
        rw [htrue, Bool.toNat_true, mul_one] at ht
        have hpow : 0 < 2 ^ j := Nat.two_pow_pos j
        omega
      · intro hne
        by_contra hall; push Not at hall
        have htake_all : ∀ k ≤ (b :: bs).length, binVal ((b :: bs).take k) = 0 := fun k hk ↦ by
          induction k with
          | zero => rfl
          | succ k ihk =>
            rw [binVal_take_succ, ihk (by omega)]
            have hg : (b :: bs).getD k false = false := by
              cases h : (b :: bs).getD k false
              · rfl
              · exact (hall k (by omega) h).elim
            rw [hg]; simp
        exact hne (by simpa using htake_all (b :: bs).length le_rfl)
    by_cases h0 : binVal (b :: bs) = 0
    · have hlen0 : binTrimLen (b :: bs) = 0 := by
        simp only [binTrimLen, List.length_eq_zero_iff, List.filter_eq_nil_iff, List.mem_range,
          Bool.not_eq_true, List.any_eq_false, Bool.and_eq_true, decide_eq_true_eq, not_and]
        intro i _ j hj _
        cases hg : (b :: bs).getD j false
        · rfl
        · exact ((hex_zero.mp ⟨j, hj, hg⟩) h0).elim
      simp [binTrim, hlen0, h0]
    · have htlen_succ : binTrimLen (b :: bs) = binTrimLen bs + 1 := by
        obtain ⟨j₀, hj₀, hgj₀⟩ := hex_zero.mpr h0
        have hhead : ((List.range (b :: bs).length).any fun j ↦
            decide (0 ≤ j) && (b :: bs).getD j false) = true := by
          rw [List.any_eq_true]
          exact ⟨j₀, List.mem_range.mpr hj₀, by rw [hgj₀]; simp⟩
        dsimp only [binTrimLen]
        conv_lhs => enter [1, 2]; rw [List.length_cons, List.range_succ_eq_map]
        rw [List.filter_cons, hhead]
        simp only [↓reduceIte, List.length_cons, List.filter_map, List.length_map]
        congr 2; refine List.filter_congr fun i _ ↦ ?_
        simp only [Function.comp_apply, List.range_succ_eq_map, List.any_cons,
          List.any_map, show decide (i + 1 ≤ 0) = false by simp, Bool.false_and, Bool.false_or]
        congr 1
      rw [binTrim_eq_take, htlen_succ, List.take_succ_cons, ← binTrim_eq_take, ih,
        Nat.digits_eq_cons_digits_div (by decide) h0, List.map_cons]
      cases b
      · have hmod : binVal (false :: bs) % 2 = 0 := by simp [binVal_cons]
        have hdiv : binVal (false :: bs) / 2 = binVal bs := by simp [binVal_cons]
        rw [List.cons.injEq, hmod, hdiv]; simp
      · have hmod : binVal (true :: bs) % 2 = 1 := by simp [binVal_cons]
        have hdiv : binVal (true :: bs) / 2 = binVal bs := by simp [binVal_cons]; omega
        rw [List.cons.injEq, hmod, hdiv]; simp

end UnsignedBinary

/-! ### Signed Magnitude-and-Sign Binary `ArrayMachine` Arithmetic -/

section SignedBinary

/-- Signed integer value of a sign-prefixed LSB-first bit list `isNeg :: magBits`. -/
def sgnVal (s : List Bool) : ℤ :=
  if s.headD false then -(binVal s.tail : ℤ) else (binVal s.tail : ℤ)

@[simp, grind =] theorem sgnVal_nil : sgnVal [] = 0 := by rfl

/-- Canonical normalized sign-and-magnitude constructor avoiding `-0`. -/
def sgnMk (neg : Bool) (mag : List Bool) : List Bool :=
  (neg && !binLe mag []) :: mag

@[simp, grind =] theorem sgnVal_sgnMk (neg : Bool) (mag : List Bool) :
    sgnVal (sgnMk neg mag) = if neg then -(binVal mag : ℤ) else (binVal mag : ℤ) := by
  simp only [sgnVal, sgnMk, List.headD_cons, List.tail_cons, binLe_eq_decide, binVal_nil,
    Nat.le_zero]
  cases neg
  · simp
  · by_cases hm : binVal mag = 0 <;> simp [hm]

/-- Bit-length of `sgnMk neg mag`. -/
theorem length_sgnMk (neg : Bool) (mag : List Bool) :
    (sgnMk neg mag).length = mag.length + 1 := by rfl

/-- `sgnMk` is computable in deterministic polynomial time. -/
theorem computableInPolyTime_sgnMk :
    ComputableInPolyTime (encodeProdList encodeBool id) id (fun p ↦ sgnMk p.1 p.2) := by
  let enc := encodeProdList encodeBool idB
  have hzero : ComputableInPolyTime enc encodeBool (fun p : Bool × List Bool ↦ binLe p.2 []) :=
    ((psnd (ea := encodeBool) (eb := idB)).prodMk (pconst [])).comp computableInPolyTime_binLe
  exact (pcons ((pfst (ea := encodeBool) (eb := idB)).and hzero.not)
    (psnd (ea := encodeBool) (eb := idB))).of_eq fun _ ↦ rfl

/-- Signed binary addition on `List Bool`. -/
def sgnAdd (x y : List Bool) : List Bool :=
  let sx := x.headD false
  let mx := x.tail
  let sy := y.headD false
  let my := y.tail
  if sx == sy then sgnMk sx (binAdd mx my)
  else if binLe my mx then sgnMk sx (binSub mx my)
  else sgnMk sy (binSub my mx)

@[simp, grind =] theorem sgnVal_sgnAdd (x y : List Bool) :
    sgnVal (sgnAdd x y) = sgnVal x + sgnVal y := by
  have hx : sgnVal x = if x.headD false then -(binVal x.tail : ℤ) else (binVal x.tail : ℤ) := rfl
  have hy : sgnVal y = if y.headD false then -(binVal y.tail : ℤ) else (binVal y.tail : ℤ) := rfl
  rw [hx, hy]
  dsimp only [sgnAdd]
  cases hsx : x.headD false <;> cases hsy : y.headD false
  · change sgnVal (sgnMk false (binAdd x.tail y.tail)) =
      (if false = true then _ else _) + (if false = true then _ else _)
    rw [sgnVal_sgnMk, binVal_binAdd]; simp
  · change sgnVal (if binLe y.tail x.tail then sgnMk false (binSub x.tail y.tail)
      else sgnMk true (binSub y.tail x.tail)) =
      (if false = true then _ else _) + (if true = true then _ else _)
    cases hle : binLe y.tail x.tail
    · have hgt : binVal x.tail ≤ binVal y.tail := by
        rw [binLe_eq_decide] at hle; have h' := of_decide_eq_false hle; omega
      simp only [Bool.false_eq_true, ↓reduceIte, sgnVal_sgnMk, binVal_binSub]
      omega
    · have hle' : binVal y.tail ≤ binVal x.tail := by
        rw [binLe_eq_decide] at hle; exact of_decide_eq_true hle
      simp only [Bool.false_eq_true, ↓reduceIte, sgnVal_sgnMk, binVal_binSub]
      omega
  · change sgnVal (if binLe y.tail x.tail then sgnMk true (binSub x.tail y.tail)
      else sgnMk false (binSub y.tail x.tail)) =
      (if true = true then _ else _) + (if false = true then _ else _)
    cases hle : binLe y.tail x.tail
    · have hgt : binVal x.tail ≤ binVal y.tail := by
        rw [binLe_eq_decide] at hle; have h' := of_decide_eq_false hle; omega
      simp only [Bool.false_eq_true, ↓reduceIte, sgnVal_sgnMk, binVal_binSub]
      omega
    · have hle' : binVal y.tail ≤ binVal x.tail := by
        rw [binLe_eq_decide] at hle; exact of_decide_eq_true hle
      simp only [Bool.false_eq_true, ↓reduceIte, sgnVal_sgnMk, binVal_binSub]
      omega
  · change sgnVal (sgnMk true (binAdd x.tail y.tail)) =
      (if true = true then _ else _) + (if true = true then _ else _)
    rw [sgnVal_sgnMk, binVal_binAdd]; simp; ring

/-- Bit-length bound for `sgnAdd x y`. -/
theorem length_sgnAdd_le (x y : List Bool) :
    (sgnAdd x y).length ≤ max x.length y.length + 2 := by
  dsimp only [sgnAdd]
  have hx : x.tail.length ≤ x.length := by simp
  have hy : y.tail.length ≤ y.length := by simp
  split_ifs
  · rw [length_sgnMk, length_binAdd]; omega
  · rw [length_sgnMk]; have h := length_binSub_le x.tail y.tail; omega
  · rw [length_sgnMk]; have h := length_binSub_le y.tail x.tail; omega

/-- `sgnAdd` is computable in deterministic polynomial time. -/
theorem computableInPolyTime_sgnAdd :
    ComputableInPolyTime (encodeProdList id id) id (fun p ↦ sgnAdd p.1 p.2) := by
  have hsx := (pfst (ea := idB) (eb := idB)).comp computableInPolyTime_list_headD
  have hmx := (pfst (ea := idB) (eb := idB)).comp computableInPolyTime_list_tail
  have hsy := (psnd (ea := idB) (eb := idB)).comp computableInPolyTime_list_headD
  have hmy := (psnd (ea := idB) (eb := idB)).comp computableInPolyTime_list_tail
  have hb1 := (hsx.prodMk ((hmx.prodMk hmy).comp computableInPolyTime_binAdd)).comp
    computableInPolyTime_sgnMk
  have hb2 := (hsx.prodMk ((hmx.prodMk hmy).comp computableInPolyTime_binSub)).comp
    computableInPolyTime_sgnMk
  have hb3 := (hsy.prodMk ((hmy.prodMk hmx).comp computableInPolyTime_binSub)).comp
    computableInPolyTime_sgnMk
  exact (ComputableInPolyTime.ite (hsx.beq_bool hsy) hb1
    (ComputableInPolyTime.ite ((hmy.prodMk hmx).comp computableInPolyTime_binLe) hb2 hb3)).of_eq
    fun _ ↦ rfl

/-- Signed binary negation on `List Bool`. -/
def sgnNeg (y : List Bool) : List Bool := sgnMk (!(y.headD false)) y.tail

@[simp, grind =] theorem sgnVal_sgnNeg (y : List Bool) : sgnVal (sgnNeg y) = -sgnVal y := by
  have hy : sgnVal y = if y.headD false then -(binVal y.tail : ℤ) else (binVal y.tail : ℤ) := rfl
  rw [sgnNeg, sgnVal_sgnMk, hy]
  cases y.headD false <;> simp

/-- Bit-length bound for `sgnNeg y`. -/
theorem length_sgnNeg_le (y : List Bool) : (sgnNeg y).length ≤ y.length + 1 := by
  rw [sgnNeg, length_sgnMk]; simp

/-- `sgnNeg` is computable in deterministic polynomial time. -/
theorem computableInPolyTime_sgnNeg : ComputableInPolyTime id id sgnNeg := by
  exact (((computableInPolyTime_list_headD.not).prodMk computableInPolyTime_list_tail).comp
    computableInPolyTime_sgnMk).of_eq fun _ ↦ rfl

/-- Signed binary subtraction on `List Bool`. -/
def sgnSub (x y : List Bool) : List Bool := sgnAdd x (sgnNeg y)

@[simp, grind =] theorem sgnVal_sgnSub (x y : List Bool) :
    sgnVal (sgnSub x y) = sgnVal x - sgnVal y := by
  rw [sgnSub, sgnVal_sgnAdd, sgnVal_sgnNeg, sub_eq_add_neg]

/-- Bit-length bound for `sgnSub x y`. -/
theorem length_sgnSub_le (x y : List Bool) :
    (sgnSub x y).length ≤ max x.length (y.length + 1) + 2 := by
  rw [sgnSub]
  have h1 := length_sgnAdd_le x (sgnNeg y)
  have h2 := length_sgnNeg_le y
  omega

/-- `sgnSub` is computable in deterministic polynomial time. -/
theorem computableInPolyTime_sgnSub :
    ComputableInPolyTime (encodeProdList id id) id (fun p ↦ sgnSub p.1 p.2) := by
  exact (((pfst (ea := idB) (eb := idB)).prodMk
    ((psnd (ea := idB) (eb := idB)).comp computableInPolyTime_sgnNeg)).comp
    computableInPolyTime_sgnAdd).of_eq fun _ ↦ rfl

/-- Nonnegativity test `0 ≤ sgnVal z` on signed binary `List Bool`. -/
def sgnNonneg (z : List Bool) : Bool := !(z.headD false) || binLe z.tail []

@[simp, grind =] theorem sgnNonneg_eq_decide (z : List Bool) :
    sgnNonneg z = decide (0 ≤ sgnVal z) := by
  have hz : sgnVal z = if z.headD false then -(binVal z.tail : ℤ) else (binVal z.tail : ℤ) := rfl
  rw [sgnNonneg, hz, binLe_eq_decide, binVal_nil]
  cases z.headD false
  · simp
  · simp only [Bool.not_true, Bool.false_or, Nat.le_zero, ↓reduceIte]
    exact decide_eq_decide.mpr ⟨fun h ↦ by omega, fun h ↦ by omega⟩

/-- `sgnNonneg` is computable in deterministic polynomial time. -/
theorem computableInPolyTime_sgnNonneg :
    ComputableInPolyTime id encodeBool sgnNonneg := by
  exact ((computableInPolyTime_list_headD.not).or
    ((computableInPolyTime_list_tail.prodMk (pconst [])).comp computableInPolyTime_binLe)).of_eq
    fun _ ↦ rfl

/-- Signed binary comparison `sgnVal x ≤ sgnVal y`. -/
def sgnLe (x y : List Bool) : Bool := sgnNonneg (sgnSub y x)

@[simp, grind =] theorem sgnLe_eq_decide (x y : List Bool) :
    sgnLe x y = decide (sgnVal x ≤ sgnVal y) := by
  rw [sgnLe, sgnNonneg_eq_decide, sgnVal_sgnSub]
  exact decide_eq_decide.mpr ⟨fun h ↦ by omega, fun h ↦ by omega⟩

/-- `sgnLe` is computable in deterministic polynomial time. -/
theorem computableInPolyTime_sgnLe :
    ComputableInPolyTime (encodeProdList id id) encodeBool (fun p ↦ sgnLe p.1 p.2) := by
  exact ((((psnd (ea := idB) (eb := idB)).prodMk (pfst (ea := idB) (eb := idB))).comp
    computableInPolyTime_sgnSub).comp computableInPolyTime_sgnNonneg).of_eq fun _ ↦ rfl

/-- Positive-part clamping `max 0 (sgnVal z)` on signed binary `List Bool`. -/
def sgnMaxZero (z : List Bool) : List Bool := if z.headD false then [] else z

@[simp, grind =] theorem sgnVal_sgnMaxZero (z : List Bool) :
    sgnVal (sgnMaxZero z) = max 0 (sgnVal z) := by
  have hz : sgnVal z = if z.headD false then -(binVal z.tail : ℤ) else (binVal z.tail : ℤ) := rfl
  dsimp only [sgnMaxZero]
  cases h : z.headD false
  · simp only [Bool.false_eq_true, ↓reduceIte, hz, h]
    symm; exact max_eq_right (Nat.cast_nonneg _)
  · simp only [h, ↓reduceIte, sgnVal, List.headD_nil, Bool.false_eq_true, List.tail_nil,
      binVal_nil, Nat.cast_zero]
    symm; exact max_eq_left (by omega)

/-- Bit-length bound for `sgnMaxZero z`. -/
theorem length_sgnMaxZero_le (z : List Bool) : (sgnMaxZero z).length ≤ z.length := by
  dsimp only [sgnMaxZero]; split_ifs <;> simp

/-- `sgnMaxZero` is computable in deterministic polynomial time. -/
theorem computableInPolyTime_sgnMaxZero :
    ComputableInPolyTime id id sgnMaxZero := by
  exact (ComputableInPolyTime.ite computableInPolyTime_list_headD (pconst [])
    (computableInPolyTime_id idB)).of_eq fun _ ↦ rfl

end SignedBinary

/-! ### 3-Bit `FinTM2` Triplet Encoding and Decoding for `StepDetSymbol` -/

section TripletDecoder

private def symToTriplet : StepDetSymbol → List Bool
  | .bit0 => [false, false, false]
  | .bit1 => [false, false, true]
  | .negSign => [false, true, false]
  | .fieldSep => [false, true, true]
  | .jobSep => [true, false, false]
  | .threshSep => [true, false, true]

/-- Reversed 3-bit code of a `StepDetSymbol`, paired with `revDecode` for linear-time `FinTM2`
output emission. -/
def symToRevTriplet (s : StepDetSymbol) : List Bool := (symToTriplet s).reverse

@[simp, grind =] theorem symToRevTriplet_bit0 : symToRevTriplet .bit0 = [false, false, false] := by
  rfl

@[simp, grind =] theorem symToRevTriplet_bit1 : symToRevTriplet .bit1 = [true, false, false] := by
  rfl

@[simp, grind =] theorem symToRevTriplet_negSign :
    symToRevTriplet .negSign = [false, true, false] := by rfl

@[simp, grind =] theorem symToRevTriplet_fieldSep :
    symToRevTriplet .fieldSep = [true, true, false] := by rfl

@[simp, grind =] theorem symToRevTriplet_jobSep :
    symToRevTriplet .jobSep = [false, false, true] := by rfl

@[simp, grind =] theorem symToRevTriplet_threshSep :
    symToRevTriplet .threshSep = [true, false, true] := by rfl

private def tripletToSym : Bool → Bool → Bool → StepDetSymbol
  | false, false, false => .bit0
  | false, false, true => .bit1
  | false, true, false => .negSign
  | false, true, true => .fieldSep
  | true, false, false => .jobSep
  | _, _, _ => .threshSep

private def revDecodeAux : List Bool → List StepDetSymbol → List StepDetSymbol
  | b₀ :: b₁ :: b₂ :: rest, acc => revDecodeAux rest (tripletToSym b₀ b₁ b₂ :: acc)
  | _, acc => acc

/-- Decodes a reversed stream of 3-bit triplets into a `List StepDetSymbol`. -/
def revDecode (bs : List Bool) : List StepDetSymbol := revDecodeAux bs []

private lemma revDecodeAux_flatMap_symToTriplet (M acc : List StepDetSymbol) :
    revDecodeAux (M.flatMap symToTriplet) acc = M.reverse ++ acc := by
  induction M generalizing acc with
  | nil => rfl
  | cons s ms ih =>
    have hs : ∀ rest, revDecodeAux (symToTriplet s ++ rest) acc = revDecodeAux rest (s :: acc) := by
      cases s <;> intro _ <;> rfl
    rw [List.flatMap_cons, hs, ih, List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma reverse_flatMap_symToRevTriplet (L : List StepDetSymbol) :
    (L.flatMap symToRevTriplet).reverse = L.reverse.flatMap symToTriplet := by
  induction L with
  | nil => rfl
  | cons s xs ih =>
    rw [List.flatMap_cons, List.reverse_append, ih, List.reverse_cons, List.flatMap_append,
      List.flatMap_singleton]
    cases s <;> rfl

/-- Decoding the reversed `symToRevTriplet` bitstring via `revDecode` recovers the original symbol
list `L`. -/
@[simp, grind =] theorem revDecode_flatMap_reverse (L : List StepDetSymbol) :
    revDecode (L.flatMap symToRevTriplet).reverse = L := by
  rw [revDecode, reverse_flatMap_symToRevTriplet, revDecodeAux_flatMap_symToTriplet,
    List.reverse_reverse, List.append_nil]

private def revΓ : Bool → Type
  | false => Bool
  | true => StepDetSymbol

private instance : ∀ k, Fintype (revΓ k)
  | false => inferInstanceAs (Fintype Bool)
  | true => inferInstanceAs (Fintype StepDetSymbol)

private abbrev RevVar := Option Bool × Option Bool × Option Bool

private def revStmt : Unit → TM2.Stmt revΓ Unit RevVar
  | () =>
    .pop false (fun _ x ↦ (x, none, none)) <|
    .pop false (fun s x ↦ (s.1, x, none)) <|
    .pop false (fun s x ↦ (s.1, s.2.1, x)) <|
    .branch (fun s ↦ s.2.2.isSome)
      (.push true (fun s ↦ tripletToSym (s.1.getD false) (s.2.1.getD false) (s.2.2.getD false)) <|
        .load (fun _ ↦ (none, none, none)) <|
        .goto fun _ ↦ ())
      (.load (fun _ ↦ (none, none, none)) .halt)

private def revDecTM : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ := revΓ
  Λ := Unit
  main := ()
  σ := RevVar
  initialState := (none, none, none)
  m := revStmt

private def revCfg (l : Option Unit) (bs : List Bool) (acc : List StepDetSymbol) :
    TM2.Cfg revΓ Unit RevVar where
  l := l
  var := (none, none, none)
  stk := fun | false => bs | true => acc

private lemma revCfg_eq {c : TM2.Cfg revΓ Unit RevVar} {l : Option Unit}
    {bs : List Bool} {acc : List StepDetSymbol}
    (hl : c.l = l) (hv : c.var = (none, none, none))
    (hf : c.stk false = bs) (ht : c.stk true = acc) : c = revCfg l bs acc := by
  cases c; simp only [revCfg, TM2.Cfg.mk.injEq] at *
  exact ⟨hl, hv, funext fun k ↦ by cases k <;> assumption⟩

private def revDecSteps : List Bool → ℕ
  | _ :: _ :: _ :: rest => revDecSteps rest + 1
  | _ => 1

private lemma revDecSteps_le (bs : List Bool) : revDecSteps bs ≤ bs.length + 1 := by
  induction bs using revDecSteps.induct with
  | case1 _ _ _ rest ih => simp only [revDecSteps, List.length_cons]; omega
  | case2 _ _ => simp [revDecSteps]

private lemma revDecTM_eval (bs : List Bool) (acc : List StepDetSymbol) :
    (flip bind (TM2.step revStmt))^[revDecSteps bs] (some (revCfg (some ()) bs acc)) =
      some (revCfg none [] (revDecodeAux bs acc)) := by
  induction bs using revDecSteps.induct generalizing acc with
  | case1 b₀ b₁ b₂ rest ih =>
    have hstep : flip bind (TM2.step revStmt)
        (some (revCfg (some ()) (b₀ :: b₁ :: b₂ :: rest) acc)) =
        some (revCfg (some ()) rest (tripletToSym b₀ b₁ b₂ :: acc)) :=
      congrArg some (revCfg_eq rfl rfl rfl rfl)
    rw [revDecSteps, revDecodeAux, Function.iterate_succ_apply, hstep, ih]
  | case2 xs hnot =>
    have h1 : revDecSteps xs = 1 := by
      cases xs with
      | nil => rfl
      | cons a xs => cases xs with
        | nil => rfl
        | cons b xs => cases xs with
          | nil => rfl
          | cons c rest => exact (hnot a b c rest rfl).elim
    rw [h1, Function.iterate_one, flip, Option.bind_eq_bind, Option.bind_some]
    cases xs with
    | nil => exact congrArg some (revCfg_eq rfl rfl rfl rfl)
    | cons a xs => cases xs with
      | nil => exact congrArg some (revCfg_eq rfl rfl rfl rfl)
      | cons b xs => cases xs with
        | nil => exact congrArg some (revCfg_eq rfl rfl rfl rfl)
        | cons c rest => exact (hnot a b c rest rfl).elim

/-- `revDecode` is computable in deterministic linear (hence polynomial) time by a `FinTM2`
machine. -/
theorem computableInPolyTime_revDecode :
    ComputableInPolyTime id id revDecode := by
  refine computableInPolyTime_iff.mpr ⟨{
    tm := revDecTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl StepDetSymbol
    time := Polynomial.X + Polynomial.C 1
    outputsFun := fun bs ↦ ?_
  }⟩
  dsimp only [id_eq]
  have hinit : initList revDecTM (bs.map (Equiv.refl Bool).invFun) = revCfg (some ()) bs [] :=
    revCfg_eq rfl rfl (List.map_id bs) rfl
  have hhalt : haltList revDecTM ((revDecode bs).map (Equiv.refl StepDetSymbol).invFun) =
      revCfg none [] (revDecode bs) :=
    revCfg_eq rfl rfl rfl (List.map_id _)
  refine ⟨⟨revDecSteps bs, ?_⟩, ?_⟩
  · change (flip bind (TM2.step revStmt))^[revDecSteps bs]
        (some (initList revDecTM (bs.map (Equiv.refl Bool).invFun))) =
      some (haltList revDecTM ((revDecode bs).map (Equiv.refl StepDetSymbol).invFun))
    rw [hinit, hhalt, revDecode, revDecTM_eval]; rfl
  · simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    exact revDecSteps_le bs

private lemma list_flatMap_eq_range_getD {α β : Type*} (L : List α) (d : α) (g : α → List β) :
    L.flatMap g = (List.range L.length).flatMap fun p ↦ g (L.getD p d) := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_cons, List.range_succ_eq_map, List.flatMap_cons,
      List.getD_cons_zero, List.flatMap_map, ih]
    rfl

/-- Emits the reversed 3-bit triplet encoding `(encodeNatBin (binVal bs)).flatMap symToRevTriplet`
of an LSB-first unsigned bit list `bs`. -/
def binEncodeNatRevTriplets (bs : List Bool) : List Bool :=
  if binLe bs [] then symToRevTriplet .bit0
  else
    let t := binTrim bs
    (List.range t.length).flatMap fun i ↦
      if t.getD i false then symToRevTriplet .bit1 else symToRevTriplet .bit0

/-- `binEncodeNatRevTriplets bs` equals `(encodeNatBin (binVal bs)).flatMap symToRevTriplet`. -/
theorem binEncodeNatRevTriplets_eq (bs : List Bool) :
    binEncodeNatRevTriplets bs = (encodeNatBin (binVal bs)).flatMap symToRevTriplet := by
  dsimp only [binEncodeNatRevTriplets]
  rw [binLe_eq_decide, binVal_nil]
  by_cases h0 : binVal bs = 0
  · simp [h0, encodeNatBin_zero]
  · have hnot : ¬ binVal bs ≤ 0 := by omega
    rw [decide_eq_false hnot]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← list_flatMap_eq_range_getD (binTrim bs) false
      (fun b : Bool ↦ if b then symToRevTriplet .bit1 else symToRevTriplet .bit0),
      binTrim_eq_digits, encodeNatBin_def]
    simp only [h0, ↓reduceIte, List.flatMap_map]
    refine List.flatMap_congr fun d hd ↦ ?_
    have hlt : d < 2 := Nat.digits_lt_base (by decide) hd
    match d, hlt with
    | 0, _ => rfl
    | 1, _ => rfl

/-- Bit-length bound for `binEncodeNatRevTriplets bs`. -/
theorem length_binEncodeNatRevTriplets_le (bs : List Bool) :
    (binEncodeNatRevTriplets bs).length ≤ 3 * bs.length + 3 := by
  dsimp only [binEncodeNatRevTriplets]
  split_ifs
  · simp [symToRevTriplet, symToTriplet]
  · rw [← list_flatMap_eq_range_getD (binTrim bs) false
      (fun b : Bool ↦ if b then symToRevTriplet .bit1 else symToRevTriplet .bit0)]
    have haux : ∀ xs : List Bool,
        (xs.flatMap fun b ↦ if b then symToRevTriplet .bit1 else symToRevTriplet .bit0).length =
          3 * xs.length := fun xs ↦ by
      induction xs with
      | nil => rfl
      | cons b xs ih =>
        rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
        cases b <;> (simp [symToRevTriplet, symToTriplet]; omega)
    rw [haux]; have hle := length_binTrim_le bs; omega

/-- `binEncodeNatRevTriplets` is computable in deterministic polynomial time. -/
theorem computableInPolyTime_binEncodeNatRevTriplets :
    ComputableInPolyTime id id binEncodeNatRevTriplets := by
  have hz : ComputableInPolyTime idB encodeBool (fun bs ↦ binLe bs []) :=
    ((computableInPolyTime_id idB).prodMk (pconst [])).comp computableInPolyTime_binLe
  let enc1 := encodeProdList idB unaryUnit
  have ht1 : ComputableInPolyTime enc1 idB (fun q ↦ binTrim q.1) :=
    (pfst (ea := idB) (eb := unaryUnit)).comp computableInPolyTime_binTrim
  have hbody : ComputableInPolyTime enc1 idB
      (fun q ↦ if (binTrim q.1).getD q.2 false then symToRevTriplet .bit1
        else symToRevTriplet .bit0) :=
    ComputableInPolyTime.ite (pgetD ht1 psnd)
      (pconst (symToRevTriplet .bit1)) (pconst (symToRevTriplet .bit0))
  have hpos := (plen computableInPolyTime_binTrim).build_flatMap_bool hbody
  exact (ComputableInPolyTime.ite hz (pconst (symToRevTriplet .bit0)) hpos).of_eq fun _ ↦ rfl

end TripletDecoder

end Scheduling
