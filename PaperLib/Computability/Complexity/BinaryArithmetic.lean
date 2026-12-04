module

public import PaperLib.Computability.Complexity.KarpReduction.Basic
public import PaperLib.Computability.Complexity.Partition
public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.Ring

/-!
# LSB-First Binary Arithmetic and Fixed-Width DP Table Combinators

Formalizes least-significant-bit-first (`List Bool`) natural-number arithmetic, comparisons,
unary-to-binary conversion, and fixed-width dynamic-programming table combinators, together with
deterministic polynomial-time computability (`Computability.ComputableInPolyTime`) over
multi-stack Turing machines (`Turing.FinTM2`) strictly in Lean with standard axioms.

## Main declarations

- **Binary value & prefix lemmas**: `Computability.binVal`, `Computability.binVal_def`,
  `Computability.binVal_nil`, `Computability.binVal_cons`, `Computability.binVal_append`,
  `Computability.binVal_replicate_false`, `Computability.binVal_lt_two_pow`,
  `Computability.binVal_take_succ`, `Computability.binVal_take_of_le`,
  `Computability.binVal_take_of_lt`, `Computability.binVal_encodeBinaryNat`.
- **Fixed-width DP cell & table combinators**: `Computability.padBitsRight`,
  `Computability.padBitsRight_def`, `Computability.length_padBitsRight`,
  `Computability.binVal_padBitsRight`, `Computability.computableInPolyTime_padBitsRight`,
  `Computability.readSlice`, `Computability.readSlice_def`,
  `Computability.length_readSlice`, `Computability.readSlice_getElem?`,
  `Computability.computableInPolyTime_readSlice`,
  `Computability.ComputableInPolyTime.iterate_unary_bounded`, `Computability.iterTableDP`,
  `Computability.iterTableDP_def`, `Computability.ComputableInPolyTime.fixedWidthTableDP`.
- **Arithmetic & comparison operations**:
  - Addition: `Computability.binAdd`, `Computability.binVal_binAdd`, `Computability.length_binAdd`,
    `Computability.computableInPolyTime_binAdd`.
  - Comparison: `Computability.binLe`, `Computability.binLe_eq_decide`,
    `Computability.computableInPolyTime_binLe`.
  - Subtraction: `Computability.binSub`, `Computability.binVal_binSub`,
    `Computability.length_binSub_le`, `Computability.computableInPolyTime_binSub`.
  - Multiplication: `Computability.binMul`, `Computability.binVal_binMul`,
    `Computability.length_binMul_le`, `Computability.computableInPolyTime_binMul`.
  - Division: `Computability.binDiv`, `Computability.binVal_binDiv`,
    `Computability.length_binDiv_le`, `Computability.computableInPolyTime_binDiv`.
  - Unary-to-binary conversion: `Computability.binOfUnary`, `Computability.binVal_binOfUnary`,
    `Computability.length_binOfUnary_le`, `Computability.computableInPolyTime_binOfUnary`.
- **Non-vacuity benchmark**: `Computability.binaryArithmetic_witness`.
-/

public section

namespace Computability

section PolyTimeHelpers

private lemma pfst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst :=
  computableInPolyTime_fst ea eb

private lemma psnd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd :=
  computableInPolyTime_snd ea eb

private lemma pconst {α β αΓ βΓ : Type} [Finite αΓ] {ea : α → List αΓ} {eb : β → List βΓ}
    (b : β) : ComputableInPolyTime ea eb (fun _ ↦ b) :=
  computableInPolyTime_const ea eb b

private lemma padd {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma psub {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

private lemma ple {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary

private lemma pmax {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ max (f x) (g x)) :=
  (ComputableInPolyTime.ite (ple hf hg) hg hf).of_eq fun x ↦ by
    by_cases h : f x ≤ g x <;> simp [max_def, h]

private lemma pmin {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ min (f x) (g x)) :=
  (ComputableInPolyTime.ite (ple hf hg) hf hg).of_eq fun x ↦ by
    by_cases h : f x ≤ g x <;> simp [min_def, h]

private lemma pgetD {α αΓ : Type} {ea : α → List αΓ} {f : α → List Bool} {g : α → ℕ}
    (hf : ComputableInPolyTime ea id f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD

private lemma pheadD {α αΓ : Type} {ea : α → List αΓ} {f : α → List Bool}
    (hf : ComputableInPolyTime ea id f) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).headD false) :=
  hf.comp computableInPolyTime_list_headD

private lemma ptail {α αΓ : Type} {ea : α → List αΓ} {f : α → List Bool}
    (hf : ComputableInPolyTime ea id f) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ (f x).tail) :=
  hf.comp computableInPolyTime_list_tail

private lemma pcons {α αΓ : Type} {ea : α → List αΓ} {b : α → Bool} {f : α → List Bool}
    (hb : ComputableInPolyTime ea encodeBool b) (hf : ComputableInPolyTime ea id f) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ b x :: f x) :=
  (hb.prodMk hf).comp computableInPolyTime_list_cons

private lemma pappend {α αΓ : Type} {ea : α → List αΓ} {f g : α → List Bool}
    (hf : ComputableInPolyTime ea id f) (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append

private lemma pxor {α αΓ : Type} {ea : α → List αΓ} {f g : α → Bool}
    (hf : ComputableInPolyTime ea encodeBool f) (hg : ComputableInPolyTime ea encodeBool g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ Bool.xor (f x) (g x)) :=
  ((hf.beq_bool hg).not).of_eq fun x ↦ by cases f x <;> cases g x <;> rfl

end PolyTimeHelpers

/-! ### Section 1: LSB-First Binary Value and Prefix Lemmas -/

/-- Value of an LSB-first bit list `bs : List Bool` as a natural number. -/
def binVal : List Bool → ℕ
  | [] => 0
  | b :: bs => b.toNat + 2 * binVal bs

/-- Definitional unfolding of `Computability.binVal`. -/
lemma binVal_def (bs : List Bool) :
    binVal bs = match bs with | [] => 0 | b :: bs' => b.toNat + 2 * binVal bs' := by
  cases bs <;> rfl

/-- Evaluation of `binVal` on the empty bit list. -/
@[simp, grind =]
lemma binVal_nil : binVal [] = 0 := by rfl

/-- Evaluation of `binVal` on a cons bit list `b :: bs`. -/
@[simp, grind =]
lemma binVal_cons (b : Bool) (bs : List Bool) :
    binVal (b :: bs) = b.toNat + 2 * binVal bs := by rfl

/-- Value of a concatenated LSB-first bit list `bs₁ ++ bs₂`. -/
theorem binVal_append (bs₁ bs₂ : List Bool) :
    binVal (bs₁ ++ bs₂) = binVal bs₁ + 2 ^ bs₁.length * binVal bs₂ := by
  induction bs₁ with
  | nil => simp
  | cons b bs₁ ih =>
    simp only [List.cons_append, binVal_cons, ih, List.length_cons, pow_succ']
    ring

/-- A list of `false` bits has binary value `0`. -/
@[simp]
theorem binVal_replicate_false (n : ℕ) : binVal (List.replicate n false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

/-- Strict `2 ^ bs.length` upper bound on the binary value of `bs : List Bool`. -/
theorem binVal_lt_two_pow (bs : List Bool) : binVal bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    simp only [binVal_cons, List.length_cons, pow_succ']
    cases b <;> simp <;> omega

/-- Step recurrence for `binVal (bs.take (i + 1))`. -/
theorem binVal_take_succ (bs : List Bool) (i : ℕ) :
    binVal (bs.take (i + 1)) = binVal (bs.take i) + (bs.getD i false).toNat * 2 ^ i := by
  induction bs generalizing i with
  | nil => simp
  | cons b bs ih =>
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.take_succ_cons, binVal_cons, List.getD_cons_succ, ih i, pow_succ']
      ring

/-- Taking `W ≥ bs.length` bits preserves `binVal bs`. -/
theorem binVal_take_of_le {bs : List Bool} {W : ℕ} (h : bs.length ≤ W) :
    binVal (bs.take W) = binVal bs := by
  rw [List.take_of_length_le h]

/-- Taking `W` bits preserves `binVal bs` whenever `binVal bs < 2 ^ W`. -/
theorem binVal_take_of_lt {bs : List Bool} {W : ℕ} (h : binVal bs < 2 ^ W) :
    binVal (bs.take W) = binVal bs := by
  rcases le_total bs.length W with hle | hle
  · exact binVal_take_of_le hle
  · have happ := congrArg binVal (List.take_append_drop W bs)
    rw [binVal_append, List.length_take_of_le hle] at happ
    have h0 : binVal (bs.drop W) = 0 := by
      by_contra hne
      have hpos : 0 < binVal (bs.drop W) := Nat.pos_of_ne_zero hne
      have hmul : 2 ^ W ≤ 2 ^ W * binVal (bs.drop W) := Nat.le_mul_of_pos_right _ hpos
      omega
    rw [h0, mul_zero, add_zero] at happ
    exact happ

/-- `binVal` is a left inverse to `encodeBinaryNat`. -/
@[simp, grind =]
theorem binVal_encodeBinaryNat : ∀ n, binVal (encodeBinaryNat n) = n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
      · have hk0 : k ≠ 0 := by omega
        rw [encodeBinaryNat_def, Nat.bit0_bits k hk0, ← encodeBinaryNat_def, binVal_cons,
          ih k (by omega)]
        simp
      · rw [encodeBinaryNat_def, Nat.bit1_bits k, ← encodeBinaryNat_def, binVal_cons,
          ih k (by omega)]
        simp
        omega

/-! ### Section 2: Fixed-Width Cell Padding, Slice Reading, and DP Table Combinators -/

/-- Pads or truncates an LSB-first bit list `bs` to exact width `W` by appending `false`
bits. -/
def padBitsRight (W : ℕ) (bs : List Bool) : List Bool :=
  (bs.take W) ++ List.replicate (W - bs.length) false

/-- Definitional unfolding of `Computability.padBitsRight`. -/
lemma padBitsRight_def (W : ℕ) (bs : List Bool) :
    padBitsRight W bs = (bs.take W) ++ List.replicate (W - bs.length) false := by rfl

/-- Exact length `W` of `padBitsRight W bs`. -/
@[simp, grind =]
theorem length_padBitsRight (W : ℕ) (bs : List Bool) : (padBitsRight W bs).length = W := by
  simp only [padBitsRight, List.length_append, List.length_take, List.length_replicate]
  omega

/-- Value preservation of `padBitsRight W bs` whenever `binVal bs < 2 ^ W`. -/
theorem binVal_padBitsRight {W : ℕ} {bs : List Bool} (h : binVal bs < 2 ^ W) :
    binVal (padBitsRight W bs) = binVal bs := by
  rw [padBitsRight, binVal_append, binVal_replicate_false, mul_zero, add_zero]
  exact binVal_take_of_lt h

private lemma padBitsRight_zero (xs : List Bool) : padBitsRight 0 xs = [] := by
  simp [padBitsRight]

private lemma padBitsRight_succ (k : ℕ) (xs : List Bool) :
    padBitsRight (k + 1) xs = padBitsRight k xs ++ [xs.getD k false] := by
  by_cases hk : k < xs.length
  · have h1 : k + 1 - xs.length = 0 := by omega
    have h2 : k - xs.length = 0 := by omega
    simp only [padBitsRight, h1, h2, List.replicate_zero, List.append_nil,
      List.take_succ_eq_append_getElem hk, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hk, Option.getD_some]
  · have h1 : xs.take (k + 1) = xs := List.take_of_length_le (by omega)
    have h2 : xs.take k = xs := List.take_of_length_le (by omega)
    have h3 : k + 1 - xs.length = (k - xs.length) + 1 := by omega
    have h4 : xs.getD k false = false := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      rfl
    rw [padBitsRight, padBitsRight, h1, h2, h3, h4, List.replicate_succ', List.append_assoc]

/-- Extracts a slice of length `len` starting at `start` from `L : List Bool`, padding
out-of-range positions with `false`. -/
def readSlice (L : List Bool) (start len : ℕ) : List Bool :=
  (List.range len).map fun i ↦ L.getD (start + i) false

/-- Definitional unfolding of `Computability.readSlice`. -/
lemma readSlice_def (L : List Bool) (start len : ℕ) :
    readSlice L start len = (List.range len).map fun i ↦ L.getD (start + i) false := by rfl

/-- Exact length `len` of `readSlice L start len`. -/
@[simp, grind =]
theorem length_readSlice (L : List Bool) (start len : ℕ) :
    (readSlice L start len).length = len := by
  simp [readSlice]

/-- Optional indexed bit lookup on `readSlice L start len`. -/
@[simp, grind =]
theorem readSlice_getElem? (L : List Bool) (start len i : ℕ) :
    (readSlice L start len)[i]? =
      if i < len then some (L.getD (start + i) false) else none := by
  by_cases hi : i < len
  · have h : (readSlice L start len)[i]'(by simp [hi]) = L.getD (start + i) false := by
      simp [readSlice_def]
    rw [ite_eq_left hi, List.getElem?_eq_getElem (by simp [hi]), h]
  · rw [ite_eq_right hi, List.getElem?_eq_none (by simp; omega)]

/-- Indexed bit lookup on `readSlice L start len`. -/
theorem getD_readSlice (L : List Bool) (start len i : ℕ) :
    (readSlice L start len).getD i false =
      if i < len then L.getD (start + i) false else false := by
  rw [List.getD_eq_getElem?_getD, readSlice_getElem?]
  by_cases hi : i < len <;> simp [hi]

private lemma readSlice_append_left (L₁ L₂ : List Bool) :
    readSlice (L₁ ++ L₂) 0 L₁.length = L₁ := by
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  simp only [length_readSlice] at hi
  simp only [readSlice, List.getElem_map, List.getElem_range, zero_add,
    List.getD_eq_getElem?_getD, List.getElem?_append_left hi, List.getElem?_eq_getElem hi,
    Option.getD_some]

private lemma readSlice_append_right (L₁ L₂ : List Bool) :
    readSlice (L₁ ++ L₂) L₁.length L₂.length = L₂ := by
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  simp only [length_readSlice] at hi
  simp only [readSlice, List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by omega : L₁.length ≤ L₁.length + i),
    show L₁.length + i - L₁.length = i by omega, List.getElem?_eq_getElem hi,
    Option.getD_some]

/-- `readSlice` is computable in polynomial time under left-associated product encoding. -/
theorem computableInPolyTime_readSlice :
    ComputableInPolyTime
      (encodeProdList (encodeProdList (id : List Bool → List Bool) unaryUnit) unaryUnit)
      (id : List Bool → List Bool) (fun p ↦ readSlice p.1.1 p.1.2 p.2) := by
  refine (psnd.build_bool_list (pgetD ((pfst.comp pfst).comp pfst)
    (padd ((pfst.comp pfst).comp psnd) psnd))).of_eq fun ⟨⟨_, _⟩, _⟩ ↦ rfl

private lemma computableInPolyTime_list_take :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit)
      (id : List Bool → List Bool) (fun p ↦ p.1.take p.2) := by
  let lenFn : List Bool × ℕ → ℕ := fun p ↦ min p.2 p.1.length
  have hlen : ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit)
      unaryUnit lenFn :=
    pmin psnd (pfst.comp (computableInPolyTime_length id))
  refine (((pfst.prodMk (pconst 0)).prodMk hlen).comp computableInPolyTime_readSlice).of_eq
    fun ⟨L, n⟩ ↦ ?_
  refine List.ext_getElem (by simp [lenFn]) fun i hi _ ↦ ?_
  simp only [Function.comp_apply, length_readSlice, lenFn, lt_min_iff] at hi
  simp only [Function.comp_apply, readSlice, List.getElem_map, List.getElem_range, zero_add,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi.2, Option.getD_some,
    List.getElem_take]

/-- `padBitsRight` is computable in polynomial time under `encodeProdList unaryUnit id`. -/
theorem computableInPolyTime_padBitsRight :
    ComputableInPolyTime (encodeProdList unaryUnit (id : List Bool → List Bool))
      (id : List Bool → List Bool) (fun p ↦ padBitsRight p.1 p.2) := by
  have htake : ComputableInPolyTime (encodeProdList unaryUnit (id : List Bool → List Bool))
      (id : List Bool → List Bool) (fun p ↦ p.2.take p.1) :=
    (psnd.prodMk pfst).comp computableInPolyTime_list_take
  have hrep : ComputableInPolyTime (encodeProdList unaryUnit (id : List Bool → List Bool))
      (id : List Bool → List Bool) (fun p ↦ List.replicate (p.1 - p.2.length) false) :=
    ((psub pfst (psnd.comp (computableInPolyTime_length id))).prodMk
      (pconst false)).comp computableInPolyTime_list_replicate
  exact (pappend htake hrep).of_eq fun ⟨_, _⟩ ↦ rfl

/-- Bounded unary iteration with a polynomial-time computable state-length bound `maxLen`. -/
theorem ComputableInPolyTime.iterate_unary_bounded {α αΓ : Type} {ea : α → List αΓ}
    {bound maxLen : α → ℕ} {init : α → List Bool} {step : (α × ℕ) × List Bool → List Bool}
    (hbound : ComputableInPolyTime ea unaryUnit bound)
    (hinit : ComputableInPolyTime ea (id : List Bool → List Bool) init)
    (hstep : ComputableInPolyTime
      (encodeProdList (encodeProdList ea unaryUnit) (id : List Bool → List Bool))
      (id : List Bool → List Bool) step)
    (hmax : ComputableInPolyTime ea unaryUnit maxLen)
    (hlen : ∀ x j, j ≤ bound x → (iterUnary step init x j).length ≤ maxLen x) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ iterUnary step init x (bound x)) := by
  rcases hmax.exists_output_length_poly with ⟨S, hS⟩
  refine hbound.iterate_unary hinit hstep S fun x j hj ↦ (hlen x j hj).trans ?_
  simpa [length_unaryUnit] using hS x

/-- Runs `rounds x` steps of a fixed-width DP table update `step` starting from `init x`. -/
def iterTableDP {α : Type} (rounds : α → ℕ) (init : α → List Bool)
    (step : (α × ℕ) × List Bool → List Bool) (x : α) : List Bool :=
  iterUnary step init x (rounds x)

/-- Definitional unfolding of `Computability.iterTableDP`. -/
lemma iterTableDP_def {α : Type} (rounds : α → ℕ) (init : α → List Bool)
    (step : (α × ℕ) × List Bool → List Bool) (x : α) :
    iterTableDP rounds init step x = iterUnary step init x (rounds x) := by rfl

/-- Fixed-width DP table iteration combinator: if `rounds`, `init`, `step`, and `maxLen` are
computable in polynomial time and every update step `j < rounds x` produces a table of length at
most `maxLen x`, then `iterTableDP rounds init step` is computable in polynomial time. -/
theorem ComputableInPolyTime.fixedWidthTableDP {α αΓ : Type} {ea : α → List αΓ}
    {rounds maxLen : α → ℕ} {init : α → List Bool} {step : (α × ℕ) × List Bool → List Bool}
    (hrounds : ComputableInPolyTime ea unaryUnit rounds)
    (hinit : ComputableInPolyTime ea (id : List Bool → List Bool) init)
    (hstep : ComputableInPolyTime
      (encodeProdList (encodeProdList ea unaryUnit) (id : List Bool → List Bool))
      (id : List Bool → List Bool) step)
    (hmax : ComputableInPolyTime ea unaryUnit maxLen)
    (hlen : ∀ x j, j < rounds x → (step ((x, j), iterUnary step init x j)).length ≤ maxLen x) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (iterTableDP rounds init step) := by
  rcases hinit.exists_output_length_poly with ⟨S₀, hS₀⟩
  rcases hmax.exists_output_length_poly with ⟨S₁, hS₁⟩
  refine (hrounds.iterate_unary hinit hstep (S₀ + S₁) fun x j hj ↦ ?_).of_eq fun _ ↦ rfl
  cases j with
  | zero =>
    simp only [iterUnary_zero, Polynomial.eval_add]
    exact (hS₀ x).trans (Nat.le_add_right _ _)
  | succ k =>
    rw [iterUnary_succ]
    simp only [Polynomial.eval_add]
    have hk : maxLen x ≤ S₁.eval (ea x).length := by
      simpa [length_unaryUnit] using hS₁ x
    exact ((hlen x k (by omega)).trans hk).trans (Nat.le_add_left _ _)

/-! ### Section 3: Binary Addition (`binAdd`) -/

private def binAddCarry : List Bool → List Bool → Bool → List Bool × Bool
  | [], [], c => ([], c)
  | a :: as, [], c =>
    let r := binAddCarry as [] (a && c)
    (Bool.xor a c :: r.1, r.2)
  | [], b :: bs, c =>
    let r := binAddCarry [] bs (b && c)
    (Bool.xor b c :: r.1, r.2)
  | a :: as, b :: bs, c =>
    let r := binAddCarry as bs ((a && b) || ((a || b) && c))
    (Bool.xor (Bool.xor a b) c :: r.1, r.2)

/-- Ripple-carry addition of two LSB-first binary numbers. -/
def binAdd (a b : List Bool) : List Bool :=
  let r := binAddCarry a b false
  r.1 ++ [r.2]

private lemma binVal_binAddCarry (a b : List Bool) (c : Bool) :
    binVal (binAddCarry a b c).1 + 2 ^ max a.length b.length * (binAddCarry a b c).2.toNat =
      binVal a + binVal b + c.toNat := by
  induction a generalizing b c with
  | nil =>
    induction b generalizing c with
    | nil => simp [binAddCarry]
    | cons b bs ih =>
      simp only [binAddCarry, binVal_cons, binVal_nil, List.length_nil, List.length_cons,
        Nat.zero_max, pow_succ']
      have h := ih (b && c)
      simp only [binVal_nil, List.length_nil, Nat.zero_max, zero_add] at h
      have hbit : (Bool.xor b c).toNat + 2 * (b && c).toNat = b.toNat + c.toNat := by
        cases b <;> cases c <;> rfl
      have hassoc : 2 * 2 ^ bs.length * (binAddCarry [] bs (b && c)).2.toNat =
          2 * (2 ^ bs.length * (binAddCarry [] bs (b && c)).2.toNat) := by ring
      omega
  | cons a as iha =>
    cases b with
    | nil =>
      simp only [binAddCarry, binVal_cons, binVal_nil, List.length_cons, List.length_nil,
        Nat.max_zero, pow_succ']
      have h := iha [] (a && c)
      simp only [binVal_nil, List.length_nil, Nat.max_zero, add_zero] at h
      have hbit : (Bool.xor a c).toNat + 2 * (a && c).toNat = a.toNat + c.toNat := by
        cases a <;> cases c <;> rfl
      have hassoc : 2 * 2 ^ as.length * (binAddCarry as [] (a && c)).2.toNat =
          2 * (2 ^ as.length * (binAddCarry as [] (a && c)).2.toNat) := by ring
      omega
    | cons b bs =>
      simp only [binAddCarry, binVal_cons, List.length_cons, Nat.add_max_add_right, pow_succ']
      have h := iha bs ((a && b) || ((a || b) && c))
      have hbit : (Bool.xor (Bool.xor a b) c).toNat +
          2 * ((a && b) || ((a || b) && c)).toNat = a.toNat + b.toNat + c.toNat := by
        cases a <;> cases b <;> cases c <;> rfl
      have hassoc : 2 * 2 ^ max as.length bs.length *
          (binAddCarry as bs ((a && b) || ((a || b) && c))).2.toNat =
          2 * (2 ^ max as.length bs.length *
          (binAddCarry as bs ((a && b) || ((a || b) && c))).2.toNat) := by ring
      omega

private lemma length_binAddCarry (a b : List Bool) (c : Bool) :
    (binAddCarry a b c).1.length = max a.length b.length := by
  induction a generalizing b c with
  | nil =>
    induction b generalizing c with
    | nil => simp [binAddCarry]
    | cons b bs ih => simp [binAddCarry, ih]
  | cons a as iha =>
    cases b with
    | nil => simp [binAddCarry, iha]
    | cons b bs => simp [binAddCarry, iha]

/-- Value preservation of `binAdd`: `binVal (binAdd a b) = binVal a + binVal b`. -/
@[simp, grind =]
theorem binVal_binAdd (a b : List Bool) : binVal (binAdd a b) = binVal a + binVal b := by
  rw [binAdd, binVal_append, length_binAddCarry]
  simpa using binVal_binAddCarry a b false

/-- Exact output bit-length of `binAdd a b`. -/
theorem length_binAdd (a b : List Bool) : (binAdd a b).length = max a.length b.length + 1 := by
  simp [binAdd, length_binAddCarry]

private lemma binAddCarry_nil_left (bs : List Bool) (c : Bool) :
    binAddCarry (List.replicate bs.length false) bs c = binAddCarry [] bs c := by
  induction bs generalizing c with
  | nil => rfl
  | cons b bs ih => simp [List.replicate_succ, binAddCarry, ih]

private lemma binAddCarry_nil_right (as : List Bool) (c : Bool) :
    binAddCarry as (List.replicate as.length false) c = binAddCarry as [] c := by
  induction as generalizing c with
  | nil => rfl
  | cons a as ih => simp [List.replicate_succ, binAddCarry, ih]

private lemma binAddCarry_padBitsRight_max (a b : List Bool) (c : Bool) :
    binAddCarry (padBitsRight (max a.length b.length) a)
      (padBitsRight (max a.length b.length) b) c = binAddCarry a b c := by
  induction a generalizing b c with
  | nil =>
    cases b with
    | nil => simp [padBitsRight_zero]
    | cons b bs => simp [padBitsRight, List.replicate_succ, binAddCarry, binAddCarry_nil_left]
  | cons a as iha =>
    cases b with
    | nil => simp [padBitsRight, List.replicate_succ, binAddCarry, binAddCarry_nil_right]
    | cons b bs =>
      simp only [List.length_cons, Nat.add_max_add_right]
      have ha : padBitsRight (max as.length bs.length + 1) (a :: as) =
          a :: padBitsRight (max as.length bs.length) as := by
        simp [padBitsRight, Nat.add_sub_add_right]
      have hb : padBitsRight (max as.length bs.length + 1) (b :: bs) =
          b :: padBitsRight (max as.length bs.length) bs := by
        simp [padBitsRight, Nat.add_sub_add_right]
      rw [ha, hb, binAddCarry, binAddCarry, iha bs ((a && b) || ((a || b) && c))]

private lemma binAddCarry_append_singleton (u v : List Bool) (hlen : u.length = v.length)
    (x y c : Bool) :
    binAddCarry (u ++ [x]) (v ++ [y]) c =
      ((binAddCarry u v c).1 ++ [Bool.xor (Bool.xor x y) (binAddCarry u v c).2],
        (x && y) || ((x || y) && (binAddCarry u v c).2)) := by
  induction u generalizing v c with
  | nil =>
    cases v with
    | nil => simp [binAddCarry]
    | cons _ _ => simp at hlen
  | cons u₀ us ih =>
    cases v with
    | nil => simp at hlen
    | cons v₀ vs =>
      simp only [List.cons_append, binAddCarry]
      rw [ih vs (by simpa using hlen) ((u₀ && v₀) || ((u₀ || v₀) && c))]

/-- Binary addition `binAdd` is computable in polynomial time. -/
theorem computableInPolyTime_binAdd :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
      (id : List Bool → List Bool) (fun p ↦ binAdd p.1 p.2) := by
  let enc := encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool)
  let encStep := encodeProdList (encodeProdList enc unaryUnit) (id : List Bool → List Bool)
  let bound : List Bool × List Bool → ℕ := fun p ↦ max p.1.length p.2.length
  let maxLen : List Bool × List Bool → ℕ := fun p ↦ p.1.length + p.2.length + 1
  let step : ((List Bool × List Bool) × ℕ) × List Bool → List Bool := fun q ↦
    let x := q.1.1.1.getD q.1.2 false
    let y := q.1.1.2.getD q.1.2 false
    let c := q.2.headD false
    ((x && y) || ((x || y) && c)) :: Bool.xor (Bool.xor x y) c :: q.2.tail
  have hbound : ComputableInPolyTime enc unaryUnit bound :=
    pmax (pfst.comp (computableInPolyTime_length id)) (psnd.comp (computableInPolyTime_length id))
  have hmax : ComputableInPolyTime enc unaryUnit maxLen :=
    padd (padd (pfst.comp (computableInPolyTime_length id))
      (psnd.comp (computableInPolyTime_length id))) (pconst 1)
  have hx : ComputableInPolyTime encStep encodeBool (fun q ↦ q.1.1.1.getD q.1.2 false) :=
    pgetD ((pfst.comp pfst).comp pfst) (pfst.comp psnd)
  have hy : ComputableInPolyTime encStep encodeBool (fun q ↦ q.1.1.2.getD q.1.2 false) :=
    pgetD ((pfst.comp pfst).comp psnd) (pfst.comp psnd)
  have hc : ComputableInPolyTime encStep encodeBool (fun q ↦ q.2.headD false) := pheadD psnd
  have hstep : ComputableInPolyTime encStep (id : List Bool → List Bool) step :=
    pcons ((hx.and hy).or ((hx.or hy).and hc)) (pcons (pxor (pxor hx hy) hc) (ptail psnd))
  have hinv : ∀ a b k, iterUnary step (fun _ ↦ [false]) (a, b) k =
      (binAddCarry (padBitsRight k a) (padBitsRight k b) false).2 ::
        (binAddCarry (padBitsRight k a) (padBitsRight k b) false).1.reverse := fun a b k ↦ by
    induction k with
    | zero => simp [padBitsRight_zero, binAddCarry]
    | succ k ih =>
      rw [iterUnary_succ, ih]
      dsimp only [step]
      simp only [List.headD_cons, List.tail_cons]
      rw [padBitsRight_succ k a, padBitsRight_succ k b,
        binAddCarry_append_singleton (padBitsRight k a) (padBitsRight k b) (by simp)]
      simp
  have hiter := hbound.iterate_unary_bounded (pconst [false]) hstep hmax fun ⟨a, b⟩ j hj ↦ by
    rw [hinv a b j]
    simp only [List.length_cons, List.length_reverse, length_binAddCarry, length_padBitsRight]
    dsimp only [bound] at hj
    dsimp only [maxLen]
    omega
  refine (hiter.comp computableInPolyTime_list_reverse).of_eq fun ⟨a, b⟩ ↦ ?_
  dsimp only [Function.comp_apply]
  rw [hinv a b (bound (a, b))]
  dsimp only [bound]
  rw [binAddCarry_padBitsRight_max a b false]
  simp [binAdd]

/-! ### Section 4: Binary Comparison (`binLe`) -/

private def binLeAux : List Bool → List Bool → Bool → Bool
  | [], [], acc => acc
  | [], b :: bs, acc => binLeAux [] bs (if b then true else acc)
  | a :: as, [], acc => binLeAux as [] (if a then false else acc)
  | a :: as, b :: bs, acc => binLeAux as bs (if a == b then acc else b)

/-- Less-or-equal comparison `binVal a ≤ binVal b` on LSB-first bit lists. -/
def binLe (a b : List Bool) : Bool :=
  binLeAux a b true

private lemma binLeAux_eq (a b : List Bool) (acc : Bool) :
    binLeAux a b acc =
      if binVal a < binVal b then true else if binVal b < binVal a then false else acc := by
  induction a generalizing b acc with
  | nil =>
    induction b generalizing acc with
    | nil => simp [binLeAux]
    | cons b bs ih =>
      simp only [binLeAux, binVal_nil, binVal_cons]
      rw [ih (if b then true else acc)]
      rcases Nat.eq_zero_or_pos (binVal bs) with h0 | _
      · cases b <;> simp [h0]
      · cases b <;> simp
  | cons a as iha =>
    cases b with
    | nil =>
      simp only [binLeAux, binVal_cons, binVal_nil]
      rw [iha [] (if a then false else acc)]
      rcases Nat.eq_zero_or_pos (binVal as) with h0 | _
      · cases a <;> simp [h0]
      · cases a <;> simp
    | cons b bs =>
      simp only [binLeAux, binVal_cons]
      rw [iha bs (if a == b then acc else b)]
      rcases lt_trichotomy (binVal as) (binVal bs) with hlt | heq | hgt
      · have h1 : a.toNat + 2 * binVal as < b.toNat + 2 * binVal bs := by
          cases a <;> cases b <;> simp <;> omega
        simp [hlt, h1]
      · cases a <;> cases b <;> simp [heq]
      · have h1 : b.toNat + 2 * binVal bs < a.toNat + 2 * binVal as := by
          cases a <;> cases b <;> simp <;> omega
        have h2 : ¬ (a.toNat + 2 * binVal as < b.toNat + 2 * binVal bs) := by omega
        have h3 : ¬ (binVal as < binVal bs) := by omega
        simp [h1, h2, h3, hgt]

/-- Characterization of `binLe a b` as `decide (binVal a ≤ binVal b)`. -/
@[simp, grind =]
theorem binLe_eq_decide (a b : List Bool) : binLe a b = decide (binVal a ≤ binVal b) := by
  rw [binLe, binLeAux_eq]
  rcases lt_trichotomy (binVal a) (binVal b) with hlt | heq | hgt
  · simp [hlt, show binVal a ≤ binVal b by omega]
  · simp [heq]
  · simp [hgt, show ¬ (binVal a < binVal b) by omega, show ¬ (binVal a ≤ binVal b) by omega]

/-- Binary less-or-equal comparison `binLe` is computable in polynomial time. -/
theorem computableInPolyTime_binLe :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
      encodeBool (fun p ↦ binLe p.1 p.2) := by
  let enc := encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool)
  let encStep := encodeProdList (encodeProdList enc unaryUnit) (id : List Bool → List Bool)
  let bound : List Bool × List Bool → ℕ := fun p ↦ max p.1.length p.2.length
  let step : ((List Bool × List Bool) × ℕ) × List Bool → List Bool := fun q ↦
    let x := q.1.1.1.getD q.1.2 false
    let y := q.1.1.2.getD q.1.2 false
    [if x == y then q.2.headD false else y]
  have hbound : ComputableInPolyTime enc unaryUnit bound :=
    pmax (pfst.comp (computableInPolyTime_length id)) (psnd.comp (computableInPolyTime_length id))
  have hx : ComputableInPolyTime encStep encodeBool (fun q ↦ q.1.1.1.getD q.1.2 false) :=
    pgetD ((pfst.comp pfst).comp pfst) (pfst.comp psnd)
  have hy : ComputableInPolyTime encStep encodeBool (fun q ↦ q.1.1.2.getD q.1.2 false) :=
    pgetD ((pfst.comp pfst).comp psnd) (pfst.comp psnd)
  have hstep : ComputableInPolyTime encStep (id : List Bool → List Bool) step :=
    (ComputableInPolyTime.ite (hx.beq_bool hy) (pheadD psnd) hy).comp
      computableInPolyTime_list_encodeBool_to_list
  have hinv : ∀ a b k, iterUnary step (fun _ ↦ [true]) (a, b) k =
      [decide (binVal (a.take k) ≤ binVal (b.take k))] := fun a b k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [iterUnary_succ, ih]
      dsimp only [step]
      simp only [List.headD_cons, List.cons.injEq, and_true]
      have ha : binVal (a.take k) < 2 ^ k :=
        (binVal_lt_two_pow (a.take k)).trans_le (Nat.pow_le_pow_right (by decide) (by simp))
      have hb : binVal (b.take k) < 2 ^ k :=
        (binVal_lt_two_pow (b.take k)).trans_le (Nat.pow_le_pow_right (by decide) (by simp))
      rw [binVal_take_succ a k, binVal_take_succ b k]
      cases a.getD k false <;> cases b.getD k false <;> simp <;> omega
  have hiter := hbound.iterate_unary_bounded (pconst [true]) hstep (pconst 1) fun q j _ ↦ by
    rw [hinv q.1 q.2 j]
    simp
  exact (hiter.comp computableInPolyTime_list_headD).of_eq fun ⟨a, b⟩ ↦ by
    dsimp only [Function.comp_apply]
    rw [hinv a b (bound (a, b))]
    dsimp only [bound]
    rw [List.headD_cons, binVal_take_of_le (le_max_left a.length b.length),
      binVal_take_of_le (le_max_right a.length b.length), binLe_eq_decide]

/-! ### Section 5: Binary Truncated Subtraction (`binSub`) -/

private def binSubBorrow : List Bool → List Bool → Bool → List Bool × Bool
  | [], [], bw => ([], bw)
  | a :: as, [], bw =>
    let r := binSubBorrow as [] (!a && bw)
    (Bool.xor a bw :: r.1, r.2)
  | [], b :: bs, bw =>
    let r := binSubBorrow [] bs (b || bw)
    (Bool.xor b bw :: r.1, r.2)
  | a :: as, b :: bs, bw =>
    let r := binSubBorrow as bs ((!a && (b || bw)) || (a && b && bw))
    (Bool.xor (Bool.xor a b) bw :: r.1, r.2)

/-- Truncated subtraction `binVal a - binVal b` on LSB-first bit lists. -/
def binSub (a b : List Bool) : List Bool :=
  let r := binSubBorrow a b false
  if r.2 then [] else r.1.take a.length

private lemma binVal_binSubBorrow (a b : List Bool) (bw : Bool) :
    binVal (binSubBorrow a b bw).1 + binVal b + bw.toNat =
      binVal a + 2 ^ max a.length b.length * (binSubBorrow a b bw).2.toNat := by
  induction a generalizing b bw with
  | nil =>
    induction b generalizing bw with
    | nil => simp [binSubBorrow]
    | cons b bs ih =>
      simp only [binSubBorrow, binVal_cons, binVal_nil, List.length_nil, List.length_cons,
        Nat.zero_max, pow_succ']
      have h := ih (b || bw)
      simp only [binVal_nil, List.length_nil, Nat.zero_max, zero_add] at h
      have hbit : (Bool.xor b bw).toNat + b.toNat + bw.toNat = 2 * (b || bw).toNat := by
        cases b <;> cases bw <;> rfl
      have hassoc : 2 * 2 ^ bs.length * (binSubBorrow [] bs (b || bw)).2.toNat =
          2 * (2 ^ bs.length * (binSubBorrow [] bs (b || bw)).2.toNat) := by ring
      omega
  | cons a as iha =>
    cases b with
    | nil =>
      simp only [binSubBorrow, binVal_cons, binVal_nil, List.length_cons, List.length_nil,
        Nat.max_zero, pow_succ']
      have h := iha [] (!a && bw)
      simp only [binVal_nil, List.length_nil, Nat.max_zero, add_zero] at h
      have hbit : (Bool.xor a bw).toNat + bw.toNat = a.toNat + 2 * (!a && bw).toNat := by
        cases a <;> cases bw <;> rfl
      have hassoc : 2 * 2 ^ as.length * (binSubBorrow as [] (!a && bw)).2.toNat =
          2 * (2 ^ as.length * (binSubBorrow as [] (!a && bw)).2.toNat) := by ring
      omega
    | cons b bs =>
      simp only [binSubBorrow, binVal_cons, List.length_cons, Nat.add_max_add_right, pow_succ']
      have h := iha bs ((!a && (b || bw)) || (a && b && bw))
      have hbit : (Bool.xor (Bool.xor a b) bw).toNat + b.toNat + bw.toNat =
          a.toNat + 2 * ((!a && (b || bw)) || (a && b && bw)).toNat := by
        cases a <;> cases b <;> cases bw <;> rfl
      have hassoc : 2 * 2 ^ max as.length bs.length *
          (binSubBorrow as bs ((!a && (b || bw)) || (a && b && bw))).2.toNat =
          2 * (2 ^ max as.length bs.length *
          (binSubBorrow as bs ((!a && (b || bw)) || (a && b && bw))).2.toNat) := by ring
      omega

private lemma length_binSubBorrow (a b : List Bool) (bw : Bool) :
    (binSubBorrow a b bw).1.length = max a.length b.length := by
  induction a generalizing b bw with
  | nil =>
    induction b generalizing bw with
    | nil => simp [binSubBorrow]
    | cons b bs ih => simp [binSubBorrow, ih]
  | cons a as iha =>
    cases b with
    | nil => simp [binSubBorrow, iha]
    | cons b bs => simp [binSubBorrow, iha]

/-- Value preservation of `binSub`: `binVal (binSub a b) = binVal a - binVal b`. -/
@[simp, grind =]
theorem binVal_binSub (a b : List Bool) : binVal (binSub a b) = binVal a - binVal b := by
  dsimp only [binSub]
  have heq := binVal_binSubBorrow a b false
  simp only [Bool.toNat_false, add_zero] at heq
  rcases hbw : (binSubBorrow a b false).2 with _ | _
  · rw [hbw] at heq
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, mul_zero, add_zero] at heq ⊢
    have hlt : binVal (binSubBorrow a b false).1 < 2 ^ a.length := by
      have ha : binVal a < 2 ^ a.length := binVal_lt_two_pow a
      omega
    rw [binVal_take_of_lt hlt]
    omega
  · rw [hbw] at heq
    simp only [↓reduceIte, Bool.toNat_true, mul_one, binVal_nil] at heq ⊢
    have h1 : binVal (binSubBorrow a b false).1 < 2 ^ max a.length b.length := by
      simpa [length_binSubBorrow] using binVal_lt_two_pow (binSubBorrow a b false).1
    have hb : binVal b < 2 ^ max a.length b.length :=
      (binVal_lt_two_pow b).trans_le (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
    omega

/-- Upper bound `a.length` on the output bit-length of `binSub a b`. -/
theorem length_binSub_le (a b : List Bool) : (binSub a b).length ≤ a.length := by
  dsimp only [binSub]
  split_ifs <;> simp

private lemma binSubBorrow_nil_left (bs : List Bool) (bw : Bool) :
    binSubBorrow (List.replicate bs.length false) bs bw = binSubBorrow [] bs bw := by
  induction bs generalizing bw with
  | nil => rfl
  | cons b bs ih => simp [List.replicate_succ, binSubBorrow, ih]

private lemma binSubBorrow_nil_right (as : List Bool) (bw : Bool) :
    binSubBorrow as (List.replicate as.length false) bw = binSubBorrow as [] bw := by
  induction as generalizing bw with
  | nil => rfl
  | cons a as ih => simp [List.replicate_succ, binSubBorrow, ih]

private lemma binSubBorrow_padBitsRight_max (a b : List Bool) (bw : Bool) :
    binSubBorrow (padBitsRight (max a.length b.length) a)
      (padBitsRight (max a.length b.length) b) bw = binSubBorrow a b bw := by
  induction a generalizing b bw with
  | nil =>
    cases b with
    | nil => simp [padBitsRight_zero]
    | cons b bs => simp [padBitsRight, List.replicate_succ, binSubBorrow, binSubBorrow_nil_left]
  | cons a as iha =>
    cases b with
    | nil => simp [padBitsRight, List.replicate_succ, binSubBorrow, binSubBorrow_nil_right]
    | cons b bs =>
      simp only [List.length_cons, Nat.add_max_add_right]
      have ha : padBitsRight (max as.length bs.length + 1) (a :: as) =
          a :: padBitsRight (max as.length bs.length) as := by
        simp [padBitsRight, Nat.add_sub_add_right]
      have hb : padBitsRight (max as.length bs.length + 1) (b :: bs) =
          b :: padBitsRight (max as.length bs.length) bs := by
        simp [padBitsRight, Nat.add_sub_add_right]
      rw [ha, hb, binSubBorrow, binSubBorrow, iha bs ((!a && (b || bw)) || (a && b && bw))]

private lemma binSubBorrow_append_singleton (u v : List Bool) (hlen : u.length = v.length)
    (x y bw : Bool) :
    binSubBorrow (u ++ [x]) (v ++ [y]) bw =
      ((binSubBorrow u v bw).1 ++ [Bool.xor (Bool.xor x y) (binSubBorrow u v bw).2],
        (!x && (y || (binSubBorrow u v bw).2)) || (x && y && (binSubBorrow u v bw).2)) := by
  induction u generalizing v bw with
  | nil =>
    cases v with
    | nil => simp [binSubBorrow]
    | cons _ _ => simp at hlen
  | cons u₀ us ih =>
    cases v with
    | nil => simp at hlen
    | cons v₀ vs =>
      simp only [List.cons_append, binSubBorrow]
      rw [ih vs (by simpa using hlen) ((!u₀ && (v₀ || bw)) || (u₀ && v₀ && bw))]

/-- Binary truncated subtraction `binSub` is computable in polynomial time. -/
theorem computableInPolyTime_binSub :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
      (id : List Bool → List Bool) (fun p ↦ binSub p.1 p.2) := by
  let enc := encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool)
  let encStep := encodeProdList (encodeProdList enc unaryUnit) (id : List Bool → List Bool)
  let bound : List Bool × List Bool → ℕ := fun p ↦ max p.1.length p.2.length
  let maxLen : List Bool × List Bool → ℕ := fun p ↦ p.1.length + p.2.length + 1
  let step : ((List Bool × List Bool) × ℕ) × List Bool → List Bool := fun q ↦
    let x := q.1.1.1.getD q.1.2 false
    let y := q.1.1.2.getD q.1.2 false
    let bw := q.2.headD false
    ((!x && (y || bw)) || (x && y && bw)) :: Bool.xor (Bool.xor x y) bw :: q.2.tail
  have hbound : ComputableInPolyTime enc unaryUnit bound :=
    pmax (pfst.comp (computableInPolyTime_length id)) (psnd.comp (computableInPolyTime_length id))
  have hmax : ComputableInPolyTime enc unaryUnit maxLen :=
    padd (padd (pfst.comp (computableInPolyTime_length id))
      (psnd.comp (computableInPolyTime_length id))) (pconst 1)
  have hx : ComputableInPolyTime encStep encodeBool (fun q ↦ q.1.1.1.getD q.1.2 false) :=
    pgetD ((pfst.comp pfst).comp pfst) (pfst.comp psnd)
  have hy : ComputableInPolyTime encStep encodeBool (fun q ↦ q.1.1.2.getD q.1.2 false) :=
    pgetD ((pfst.comp pfst).comp psnd) (pfst.comp psnd)
  have hbw : ComputableInPolyTime encStep encodeBool (fun q ↦ q.2.headD false) := pheadD psnd
  have hstep : ComputableInPolyTime encStep (id : List Bool → List Bool) step :=
    pcons ((hx.not.and (hy.or hbw)).or ((hx.and hy).and hbw))
      (pcons (pxor (pxor hx hy) hbw) (ptail psnd))
  have hinv : ∀ a b k, iterUnary step (fun _ ↦ [false]) (a, b) k =
      (binSubBorrow (padBitsRight k a) (padBitsRight k b) false).2 ::
        (binSubBorrow (padBitsRight k a) (padBitsRight k b) false).1.reverse := fun a b k ↦ by
    induction k with
    | zero => simp [padBitsRight_zero, binSubBorrow]
    | succ k ih =>
      rw [iterUnary_succ, ih]
      dsimp only [step]
      simp only [List.headD_cons, List.tail_cons]
      rw [padBitsRight_succ k a, padBitsRight_succ k b,
        binSubBorrow_append_singleton (padBitsRight k a) (padBitsRight k b) (by simp)]
      simp
  have hiter := hbound.iterate_unary_bounded (pconst [false]) hstep hmax fun ⟨a, b⟩ j hj ↦ by
    rw [hinv a b j]
    simp only [List.length_cons, List.length_reverse, length_binSubBorrow, length_padBitsRight]
    dsimp only [bound] at hj
    dsimp only [maxLen]
    omega
  have htake : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p ↦ (iterUnary step (fun _ ↦ [false]) p (bound p)).tail.reverse.take p.1.length) :=
    ((ptail hiter).comp computableInPolyTime_list_reverse |>.prodMk
      (pfst.comp (computableInPolyTime_length id))).comp computableInPolyTime_list_take
  refine (ComputableInPolyTime.ite (pheadD hiter) (pconst []) htake).of_eq fun ⟨a, b⟩ ↦ ?_
  dsimp only [Function.comp_apply, binSub]
  rw [hinv a b (bound (a, b))]
  dsimp only [bound]
  rw [binSubBorrow_padBitsRight_max a b false]
  simp

/-! ### Section 6: Binary Multiplication (`binMul`) -/

/-- Grade-school shift-and-add multiplication of two LSB-first binary numbers. -/
def binMul : List Bool → List Bool → List Bool
  | [], _ => []
  | a :: as, b =>
    let rest := false :: binMul as b
    if a then binAdd b rest else rest

/-- Value preservation of `binMul`: `binVal (binMul a b) = binVal a * binVal b`. -/
@[simp, grind =]
theorem binVal_binMul (a b : List Bool) : binVal (binMul a b) = binVal a * binVal b := by
  induction a with
  | nil => simp [binMul]
  | cons a as ih =>
    dsimp only [binMul]
    cases a
    · simp only [Bool.false_eq_true, ↓reduceIte, binVal_cons, ih, Bool.toNat_false, zero_add]
      ring
    · simp only [↓reduceIte, binVal_binAdd, binVal_cons, ih, Bool.toNat_true, Bool.toNat_false,
        zero_add]
      ring

/-- Linear bit-length upper bound `2 * a.length + b.length` for `binMul a b`. -/
theorem length_binMul_le (a b : List Bool) : (binMul a b).length ≤ 2 * a.length + b.length := by
  induction a with
  | nil => simp [binMul]
  | cons a as ih =>
    dsimp only [binMul]
    cases a
    · simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
      omega
    · simp only [↓reduceIte, length_binAdd, List.length_cons]
      omega

/-- Binary multiplication `binMul` is computable in polynomial time. -/
theorem computableInPolyTime_binMul :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
      (id : List Bool → List Bool) (fun p ↦ binMul p.1 p.2) := by
  let enc := encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool)
  let encStep := encodeProdList (encodeProdList enc unaryUnit) (id : List Bool → List Bool)
  let bound : List Bool × List Bool → ℕ := fun p ↦ p.1.length
  let maxLen : List Bool × List Bool → ℕ := fun p ↦ 2 * p.1.length + p.2.length
  let step : ((List Bool × List Bool) × ℕ) × List Bool → List Bool := fun q ↦
    let bit := q.1.1.1.getD (q.1.1.1.length - 1 - q.1.2) false
    let rest := false :: q.2
    if bit then binAdd q.1.1.2 rest else rest
  have hbound : ComputableInPolyTime enc unaryUnit bound :=
    pfst.comp (computableInPolyTime_length id)
  have hmax : ComputableInPolyTime enc unaryUnit maxLen :=
    (padd (padd (pfst.comp (computableInPolyTime_length id))
      (pfst.comp (computableInPolyTime_length id)))
      (psnd.comp (computableInPolyTime_length id))).of_eq fun p ↦ by simp [maxLen]; omega
  have ha : ComputableInPolyTime encStep (id : List Bool → List Bool) (fun q ↦ q.1.1.1) :=
    (pfst.comp pfst).comp pfst
  have hb : ComputableInPolyTime encStep (id : List Bool → List Bool) (fun q ↦ q.1.1.2) :=
    (pfst.comp pfst).comp psnd
  have hk : ComputableInPolyTime encStep unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have hbit : ComputableInPolyTime encStep encodeBool
      (fun q ↦ q.1.1.1.getD (q.1.1.1.length - 1 - q.1.2) false) :=
    pgetD ha (psub (psub (ha.comp (computableInPolyTime_length id)) (pconst 1)) hk)
  have hrest : ComputableInPolyTime encStep (id : List Bool → List Bool)
      (fun q ↦ false :: q.2) := pcons (pconst false) psnd
  have hstep : ComputableInPolyTime encStep (id : List Bool → List Bool) step :=
    ComputableInPolyTime.ite hbit ((hb.prodMk hrest).comp computableInPolyTime_binAdd) hrest
  have hinv : ∀ a b k, k ≤ a.length →
      iterUnary step (fun _ ↦ []) (a, b) k = binMul (a.drop (a.length - k)) b := by
    intro a b k hk
    induction k with
    | zero => simp [binMul]
    | succ k ih =>
      rw [iterUnary_succ, ih (by omega)]
      dsimp only [step]
      have hlt : a.length - (k + 1) < a.length := by omega
      have hdrop : a.drop (a.length - (k + 1)) =
          a[a.length - (k + 1)] :: a.drop (a.length - k) := by
        simpa [show a.length - (k + 1) + 1 = a.length - k by omega] using
          List.drop_eq_getElem_cons hlt
      have hget : a.getD (a.length - 1 - k) false = a[a.length - (k + 1)] := by
        rw [show a.length - 1 - k = a.length - (k + 1) by omega,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
        rfl
      rw [hdrop, hget]
      rfl
  have hiter := hbound.iterate_unary_bounded (pconst []) hstep hmax fun ⟨a, b⟩ j hj ↦ by
    rw [hinv a b j hj]
    exact (length_binMul_le _ b).trans (by simp [maxLen])
  exact hiter.of_eq fun ⟨a, b⟩ ↦ by simpa using hinv a b a.length le_rfl

/-! ### Section 7: Binary Integer Division (`binDiv`) -/

private def binDivStep (a b : List Bool) (k : ℕ) (qr : List Bool × List Bool) :
    List Bool × List Bool :=
  let bit := a.getD (a.length - 1 - k) false
  let r' := bit :: qr.2
  if binLe b r' then
    (true :: qr.1, padBitsRight b.length (binSub r' b))
  else
    (false :: qr.1, padBitsRight b.length r')

private def binDivLoop (a b : List Bool) : ℕ → List Bool × List Bool
  | 0 => ([], List.replicate b.length false)
  | k + 1 => binDivStep a b k (binDivLoop a b k)

/-- Quotient `binVal a / binVal b` of two LSB-first binary numbers (returning `[]` when
`binVal b = 0`). -/
def binDiv (a b : List Bool) : List Bool :=
  if binLe b [] then [] else (binDivLoop a b a.length).1

private lemma binDivLoop_inv (a b : List Bool) (hb : 0 < binVal b) :
    ∀ k ≤ a.length,
      (binDivLoop a b k).1.length = k ∧
      (binDivLoop a b k).2.length = b.length ∧
      binVal (binDivLoop a b k).2 < binVal b ∧
      binVal (a.drop (a.length - k)) =
        binVal (binDivLoop a b k).1 * binVal b + binVal (binDivLoop a b k).2 := by
  intro k hk
  induction k with
  | zero => simp [binDivLoop, hb]
  | succ k ih =>
    obtain ⟨hqlen, hrlen, hrlt, heq⟩ := ih (by omega)
    rw [binDivLoop, binDivStep]
    set q := (binDivLoop a b k).1
    set r := (binDivLoop a b k).2
    set bit := a.getD (a.length - 1 - k) false
    set r' := bit :: r
    have hlt : a.length - (k + 1) < a.length := by omega
    have hdrop : a.drop (a.length - (k + 1)) =
        a[a.length - (k + 1)] :: a.drop (a.length - k) := by
      simpa [show a.length - (k + 1) + 1 = a.length - k by omega] using
        List.drop_eq_getElem_cons hlt
    have hget : bit = a[a.length - (k + 1)] := by
      dsimp only [bit]
      rw [show a.length - 1 - k = a.length - (k + 1) by omega,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
      rfl
    have hr'val : binVal r' = bit.toNat + 2 * binVal r := rfl
    have hr'lt2 : binVal r' < 2 * binVal b := by
      rw [hr'val]
      cases bit <;> simp <;> omega
    have hbpow : binVal b < 2 ^ b.length := binVal_lt_two_pow b
    have hdropval : binVal (a.drop (a.length - (k + 1))) =
        bit.toNat + 2 * (binVal q * binVal b + binVal r) := by
      rw [hdrop, ← hget, binVal_cons, heq]
    by_cases hle : binVal b ≤ binVal r'
    · have hcond : binLe b r' = true := by simp [hle]
      rw [ite_eq_left hcond]
      have hsub_lt : binVal (binSub r' b) < 2 ^ b.length := by
        rw [binVal_binSub]
        omega
      refine ⟨by simp [hqlen], by simp, ?_, ?_⟩
      · rw [binVal_padBitsRight hsub_lt, binVal_binSub]
        omega
      · rw [binVal_padBitsRight hsub_lt, binVal_binSub, binVal_cons, Bool.toNat_true, hdropval]
        have hsub_eq : binVal r' - binVal b + binVal b = binVal r' := by omega
        have hring : (1 + 2 * binVal q) * binVal b + (binVal r' - binVal b) =
            2 * (binVal q * binVal b) + ((binVal r' - binVal b) + binVal b) := by ring
        rw [hring, hsub_eq, hr'val]
        ring
    · have hcond : ¬ (binLe b r' = true) := by simp; omega
      rw [ite_eq_right hcond]
      have hr'_lt : binVal r' < 2 ^ b.length := by omega
      refine ⟨by simp [hqlen], by simp, ?_, ?_⟩
      · rw [binVal_padBitsRight hr'_lt]
        omega
      · rw [binVal_padBitsRight hr'_lt, binVal_cons, Bool.toNat_false, hdropval, hr'val]
        ring

/-- Value preservation of `binDiv`: `binVal (binDiv a b) = binVal a / binVal b`. -/
@[simp, grind =]
theorem binVal_binDiv : ∀ a b, binVal (binDiv a b) = binVal a / binVal b := by
  intro a b
  dsimp only [binDiv]
  by_cases hb0 : binVal b = 0
  · have hcond : binLe b [] = true := by simp [hb0]
    rw [ite_eq_left hcond, hb0, Nat.div_zero, binVal_nil]
  · have hbpos : 0 < binVal b := Nat.pos_of_ne_zero hb0
    have hcond : ¬ (binLe b [] = true) := by simp; omega
    rw [ite_eq_right hcond]
    obtain ⟨_, _, hrlt, heq⟩ := binDivLoop_inv a b hbpos a.length le_rfl
    rw [Nat.sub_self, List.drop_zero] at heq
    rw [heq, mul_comm (binVal _), Nat.mul_add_div hbpos, Nat.div_eq_of_lt hrlt, add_zero]

/-- Upper bound `a.length` on the output bit-length of `binDiv a b`. -/
theorem length_binDiv_le (a b : List Bool) : (binDiv a b).length ≤ a.length := by
  dsimp only [binDiv]
  by_cases hb0 : binVal b = 0
  · have hcond : binLe b [] = true := by simp [hb0]
    rw [ite_eq_left hcond]
    simp
  · have hbpos : 0 < binVal b := Nat.pos_of_ne_zero hb0
    have hcond : ¬ (binLe b [] = true) := by simp; omega
    rw [ite_eq_right hcond]
    exact le_of_eq (binDivLoop_inv a b hbpos a.length le_rfl).1

/-- Binary integer division `binDiv` is computable in polynomial time. -/
theorem computableInPolyTime_binDiv :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
      (id : List Bool → List Bool) (fun p ↦ binDiv p.1 p.2) := by
  let enc := encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool)
  let encStep := encodeProdList (encodeProdList enc unaryUnit) (id : List Bool → List Bool)
  let bound : List Bool × List Bool → ℕ := fun p ↦ p.1.length
  let maxLen : List Bool × List Bool → ℕ := fun p ↦ p.1.length + p.2.length
  let init : List Bool × List Bool → List Bool := fun p ↦ List.replicate p.2.length false
  let step : ((List Bool × List Bool) × ℕ) × List Bool → List Bool := fun q ↦
    let r := readSlice q.2 0 q.1.1.2.length
    let quot := readSlice q.2 q.1.1.2.length q.1.2
    let bit := q.1.1.1.getD (q.1.1.1.length - 1 - q.1.2) false
    let r' := bit :: r
    if binLe q.1.1.2 r' then
      padBitsRight q.1.1.2.length (binSub r' q.1.1.2) ++ (true :: quot)
    else
      padBitsRight q.1.1.2.length r' ++ (false :: quot)
  have hbound : ComputableInPolyTime enc unaryUnit bound :=
    pfst.comp (computableInPolyTime_length id)
  have hmax : ComputableInPolyTime enc unaryUnit maxLen :=
    padd (pfst.comp (computableInPolyTime_length id)) (psnd.comp (computableInPolyTime_length id))
  have hinit : ComputableInPolyTime enc (id : List Bool → List Bool) init :=
    ((psnd.comp (computableInPolyTime_length id)).prodMk (pconst false)).comp
      computableInPolyTime_list_replicate
  have ha : ComputableInPolyTime encStep (id : List Bool → List Bool) (fun q ↦ q.1.1.1) :=
    (pfst.comp pfst).comp pfst
  have hb : ComputableInPolyTime encStep (id : List Bool → List Bool) (fun q ↦ q.1.1.2) :=
    (pfst.comp pfst).comp psnd
  have hblen : ComputableInPolyTime encStep unaryUnit (fun q ↦ q.1.1.2.length) :=
    hb.comp (computableInPolyTime_length id)
  have hk : ComputableInPolyTime encStep unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have hr : ComputableInPolyTime encStep (id : List Bool → List Bool)
      (fun q ↦ readSlice q.2 0 q.1.1.2.length) :=
    ((psnd.prodMk (pconst 0)).prodMk hblen).comp computableInPolyTime_readSlice
  have hquot : ComputableInPolyTime encStep (id : List Bool → List Bool)
      (fun q ↦ readSlice q.2 q.1.1.2.length q.1.2) :=
    ((psnd.prodMk hblen).prodMk hk).comp computableInPolyTime_readSlice
  have hbit : ComputableInPolyTime encStep encodeBool
      (fun q ↦ q.1.1.1.getD (q.1.1.1.length - 1 - q.1.2) false) :=
    pgetD ha (psub (psub (ha.comp (computableInPolyTime_length id)) (pconst 1)) hk)
  have hr' : ComputableInPolyTime encStep (id : List Bool → List Bool)
      (fun q ↦ q.1.1.1.getD (q.1.1.1.length - 1 - q.1.2) false ::
        readSlice q.2 0 q.1.1.2.length) := pcons hbit hr
  have hcond : ComputableInPolyTime encStep encodeBool
      (fun q ↦ binLe q.1.1.2 (q.1.1.1.getD (q.1.1.1.length - 1 - q.1.2) false ::
        readSlice q.2 0 q.1.1.2.length)) :=
    (hb.prodMk hr').comp computableInPolyTime_binLe
  have hsub : ComputableInPolyTime encStep (id : List Bool → List Bool)
      (fun q ↦ binSub (q.1.1.1.getD (q.1.1.1.length - 1 - q.1.2) false ::
        readSlice q.2 0 q.1.1.2.length) q.1.1.2) :=
    (hr'.prodMk hb).comp computableInPolyTime_binSub
  have hstep : ComputableInPolyTime encStep (id : List Bool → List Bool) step :=
    ComputableInPolyTime.ite hcond
      (pappend ((hblen.prodMk hsub).comp computableInPolyTime_padBitsRight)
        (pcons (pconst true) hquot))
      (pappend ((hblen.prodMk hr').comp computableInPolyTime_padBitsRight)
        (pcons (pconst false) hquot))
  have hinv : ∀ a b k, iterUnary step init (a, b) k =
      (binDivLoop a b k).2 ++ (binDivLoop a b k).1 ∧
      (binDivLoop a b k).2.length = b.length ∧
      (binDivLoop a b k).1.length = k := fun a b k ↦ by
    induction k with
    | zero => simp [init, binDivLoop]
    | succ k ih =>
      obtain ⟨hst, hrlen, hqlen⟩ := ih
      rw [iterUnary_succ, hst]
      dsimp only [step]
      have hr_eq : readSlice ((binDivLoop a b k).2 ++ (binDivLoop a b k).1) 0 b.length =
          (binDivLoop a b k).2 := by
        simpa [hrlen] using readSlice_append_left (binDivLoop a b k).2 (binDivLoop a b k).1
      have hq_eq : readSlice ((binDivLoop a b k).2 ++ (binDivLoop a b k).1) b.length k =
          (binDivLoop a b k).1 := by
        simpa [hrlen, hqlen] using
          readSlice_append_right (binDivLoop a b k).2 (binDivLoop a b k).1
      rw [hr_eq, hq_eq, binDivLoop, binDivStep]
      split_ifs <;> simp [hqlen]
  have hiter := hbound.iterate_unary_bounded hinit hstep hmax fun ⟨a, b⟩ j hj ↦ by
    obtain ⟨hst, hrlen, hqlen⟩ := hinv a b j
    rw [hst, List.length_append, hrlen, hqlen]
    dsimp only [bound] at hj
    dsimp only [maxLen]
    omega
  have hquotOut : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p ↦ readSlice (iterUnary step init p (bound p)) p.2.length p.1.length) :=
    ((hiter.prodMk (psnd.comp (computableInPolyTime_length id))).prodMk hbound).comp
      computableInPolyTime_readSlice
  have hzero : ComputableInPolyTime enc encodeBool (fun p ↦ binLe p.2 []) :=
    (psnd.prodMk (pconst [])).comp computableInPolyTime_binLe
  refine (ComputableInPolyTime.ite hzero (pconst []) hquotOut).of_eq fun ⟨a, b⟩ ↦ ?_
  dsimp only [binDiv]
  split_ifs
  · rfl
  · obtain ⟨hst, hrlen, hqlen⟩ := hinv a b a.length
    dsimp only [bound]
    rw [hst]
    simpa [hrlen, hqlen] using readSlice_append_right (binDivLoop a b a.length).2
      (binDivLoop a b a.length).1

/-! ### Section 8: Unary-to-Binary Conversion (`binOfUnary`) -/

private def binInc : List Bool → List Bool
  | [] => [true]
  | false :: bs => true :: bs
  | true :: bs => false :: binInc bs

/-- Converts a natural number `n : ℕ` (encoded in unary) to its canonical LSB-first binary
representation. -/
def binOfUnary : ℕ → List Bool
  | 0 => []
  | n + 1 => binInc (binOfUnary n)

private lemma binVal_binInc (bs : List Bool) : binVal (binInc bs) = binVal bs + 1 := by
  induction bs with
  | nil => simp [binInc]
  | cons b bs ih => cases b <;> simp [binInc, ih] <;> omega

private lemma length_binInc_le (bs : List Bool) : (binInc bs).length ≤ bs.length + 1 := by
  induction bs with
  | nil => simp [binInc]
  | cons b bs ih =>
    cases b <;> simp [binInc]
    omega

/-- Value preservation of `binOfUnary`: `binVal (binOfUnary n) = n`. -/
@[simp, grind =]
theorem binVal_binOfUnary (n : ℕ) : binVal (binOfUnary n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [binOfUnary, binVal_binInc, ih]

/-- Linear bit-length upper bound `(binOfUnary n).length ≤ n`. -/
theorem length_binOfUnary_le (n : ℕ) : (binOfUnary n).length ≤ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [binOfUnary]
    exact (length_binInc_le (binOfUnary n)).trans (by omega)

private lemma binAdd_nil_right_false (bs : List Bool) :
    binAddCarry bs [] false = (bs, false) := by
  induction bs with
  | nil => simp [binAddCarry]
  | cons b bs ih => simp [binAddCarry, ih]

private lemma binAdd_singleton_true_eq (bs : List Bool) (hbs : bs ≠ []) :
    binAdd bs [true] = (binAddCarry bs [] true).1 ++ [(binAddCarry bs [] true).2] := by
  cases bs with
  | nil => exact absurd rfl hbs
  | cons b bs =>
    simp only [binAdd, binAddCarry, Bool.xor_true]
    cases b <;> simp [binAdd_nil_right_false]

private lemma binInc_eq_ite (bs : List Bool) :
    binInc bs =
      if (List.range bs.length).all (fun i ↦ bs.getD i false) then
        List.replicate bs.length false ++ [true]
      else
        (binAdd bs [true]).take bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have hall : (List.range (b :: bs).length).all (fun i ↦ (b :: bs).getD i false) =
        (b && (List.range bs.length).all (fun i ↦ bs.getD i false)) := by
      clear ih
      suffices h : ∀ k, (List.range (k + 1)).all (fun i ↦ (b :: bs).getD i false) =
          (b && (List.range k).all (fun i ↦ bs.getD i false)) from h bs.length
      intro k
      induction k with
      | zero => simp
      | succ k ihk =>
        rw [List.range_succ, List.all_append, ihk, List.range_succ, List.all_append]
        simp [Bool.and_assoc]
    rw [hall]
    cases b
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, binInc]
      have hadd : binAdd (false :: bs) [true] = true :: (bs ++ [false]) := by
        simp [binAdd, binAddCarry, binAdd_nil_right_false]
      rw [hadd, List.length_cons, List.take_succ_cons,
        List.take_append_of_le_length (le_refl bs.length), List.take_length]
    · simp only [Bool.true_and]
      by_cases h : (List.range bs.length).all (fun i ↦ bs.getD i false) = true
      · rw [ite_eq_left h]
        rw [ite_eq_left h] at ih
        simp [binInc, ih, List.replicate_succ]
      · rw [ite_eq_right h]
        rw [ite_eq_right h] at ih
        have hbs : bs ≠ [] := by
          rintro rfl
          simp at h
        rw [binInc, ih, binAdd_singleton_true_eq (true :: bs) (by simp), binAddCarry]
        simp only [Bool.xor_true, Bool.not_true, Bool.true_and, List.length_cons]
        rw [binAdd_singleton_true_eq bs hbs,
          List.take_append_of_le_length (by simp [length_binAddCarry]),
          List.take_append_of_le_length (by simp [length_binAddCarry]),
          List.take_succ_cons]

/-- Unary-to-binary conversion `binOfUnary` is computable in polynomial time. -/
theorem computableInPolyTime_binOfUnary :
    ComputableInPolyTime unaryUnit (id : List Bool → List Bool) binOfUnary := by
  have hall : ComputableInPolyTime (id : List Bool → List Bool) encodeBool
      (fun bs ↦ (List.range bs.length).all (fun i ↦ bs.getD i false)) :=
    (computableInPolyTime_length id).forall_lt computableInPolyTime_list_getD
  have htrue : ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      (fun bs ↦ List.replicate bs.length false ++ [true]) :=
    pappend (((computableInPolyTime_length id).prodMk (pconst false)).comp
      computableInPolyTime_list_replicate) (pconst [true])
  have hfalse : ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      (fun bs ↦ (binAdd bs [true]).take bs.length) :=
    ((((computableInPolyTime_id id).prodMk (pconst [true])).comp
      computableInPolyTime_binAdd).prodMk (computableInPolyTime_length id)).comp
      computableInPolyTime_list_take
  have hinc : ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      binInc :=
    (ComputableInPolyTime.ite hall htrue hfalse).of_eq fun bs ↦ (binInc_eq_ite bs).symm
  have hinv : ∀ n k, iterUnary (binInc ∘ Prod.snd : (ℕ × ℕ) × List Bool → List Bool)
      (fun _ ↦ []) n k = binOfUnary k := by
    intro n k
    induction k with
    | zero => simp [binOfUnary]
    | succ k ih => rw [iterUnary_succ, Function.comp_apply, ih, binOfUnary]
  have hiter := (computableInPolyTime_id unaryUnit).iterate_unary_bounded (pconst [])
    (psnd.comp hinc) (computableInPolyTime_id unaryUnit) fun n j hj ↦ by
      rw [hinv n j]
      exact (length_binOfUnary_le j).trans hj
  exact hiter.of_eq fun n ↦ hinv n n

/-! ### Section 9: Non-Vacuity Benchmark Witness -/

/-- Concrete multi-bit non-vacuity witness verifying `binVal`, `binAdd`, `binSub`, `binMul`,
`binDiv`, `binLe`, `binOfUnary`, and `padBitsRight` on `11` (`[true, true, false, true]`) and
`5` (`[true, false, true]`). -/
theorem binaryArithmetic_witness :
    let a : List Bool := [true, true, false, true]
    let b : List Bool := [true, false, true]
    binVal a = 11 ∧ binVal b = 5 ∧
    binVal (binAdd a b) = 16 ∧
    binVal (binSub a b) = 6 ∧ binVal (binSub b a) = 0 ∧
    binVal (binMul a b) = 55 ∧
    binVal (binDiv a b) = 2 ∧ binVal (binDiv b a) = 0 ∧ binVal (binDiv a []) = 0 ∧
    binLe b a = true ∧ binLe a b = false ∧
    binOfUnary 11 = a ∧ binVal (padBitsRight 6 b) = 5 := by
  dsimp only
  simp only [binVal_binAdd, binVal_binSub, binVal_binMul, binVal_binDiv, binLe_eq_decide,
    binVal_padBitsRight (by decide : binVal [true, false, true] < 2 ^ 6),
    binVal_cons, binVal_nil]
  decide

end Computability
