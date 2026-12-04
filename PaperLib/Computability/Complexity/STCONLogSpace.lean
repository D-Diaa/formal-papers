module

public import CslibFrontier.Computability.Complexity.Problems.STCON
public import PaperLib.Computability.Complexity.SmallSpaceList
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.Transducer
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith

/-!
# Logarithmic-Space Directed-Graph Accessors and Block-Savitch Parameters

Logarithmic-space accessors for directed `s`–`t` connectivity instances
(`Cslib.Complexity.STCONInstance`) and block-Savitch recursion parameters
`r(n) = ⌊√(log₂ n)⌋`, `b(n) = 2 ^ r(n)`, and `q(n) = ⌈n / b(n)⌉`, proved under standard Lean
axioms.

## Main definitions

* `PaperLib.Computability.stconEdge`: totalized Boolean adjacency test on natural-number vertex
  indices.
* `PaperLib.Computability.bbrsDepth`: recursion depth `r(n) = ⌊√(log₂ n)⌋`.
* `PaperLib.Computability.bbrsBlocks`: block count and short-path horizon `b(n) = 2 ^ r(n)`.
* `PaperLib.Computability.bbrsBlockSize`: block size `q(n) = ⌈n / b(n)⌉`.

## Main results

* `PaperLib.Computability.computableInLogSpace_stconNumVerts`,
  `PaperLib.Computability.computableInLogSpace_stconSrc`,
  `PaperLib.Computability.computableInLogSpace_stconTgt`,
  `PaperLib.Computability.computableInLogSpace_stconEdge`: logarithmic-space graph accessors on
  `Cslib.Complexity.encSTCON`.
* `PaperLib.Computability.bbrsDepth_le_log2`, `PaperLib.Computability.bbrsBlocks_pos`,
  `PaperLib.Computability.bbrsBlocks_le_self`, `PaperLib.Computability.bbrsBlockSize_pos`,
  `PaperLib.Computability.le_bbrsBlocks_mul_bbrsBlockSize`,
  `PaperLib.Computability.bbrsBlockSize_le_div_add_one`,
  `PaperLib.Computability.bbrsBlockSize_le_self`: arithmetic bounds on the block parameters.
* `PaperLib.Computability.computableInLogSpace_bbrsDepth`,
  `PaperLib.Computability.computableInLogSpace_bbrsBlocks`,
  `PaperLib.Computability.computableInLogSpace_bbrsBlockSize`: logarithmic-space unary
  computability of the block parameters.

## References

* G. Barnes, J. F. Buss, W. L. Ruzzo, and B. Schieber, "A sublinear space, polynomial time
  algorithm for directed s-t connectivity", *SIAM Journal on Computing* 27 (1998), no. 5,
  1273–1282, Section 2 (`doi:10.1137/S0097539793256272`).
-/

public section

noncomputable section

namespace PaperLib.Computability

open Cslib Cslib.Complexity Turing Turing.MultiTapeTM

/-! ### 1. `STCONInstance` Logarithmic-Space Accessors -/

/-- Totalized Boolean adjacency test on natural-number vertex indices of an `STCONInstance`. -/
def stconEdge (I : STCONInstance) (u v : ℕ) : Bool :=
  if hu : u < I.n then
    if hv : v < I.n then I.adj ⟨u, hu⟩ ⟨v, hv⟩ else false
  else false

theorem stconEdge_of_lt {I : STCONInstance} {u v : ℕ} (hu : u < I.n) (hv : v < I.n) :
    stconEdge I u v = I.adj ⟨u, hu⟩ ⟨v, hv⟩ := by
  simp [stconEdge, hu, hv]

private def countLeadingTrue : List Bool → ℕ
  | [] => 0
  | true :: xs => countLeadingTrue xs + 1
  | false :: _ => 0

private lemma countLeadingTrue_replicate_append_false (k : ℕ) (xs : List Bool) :
    countLeadingTrue (List.replicate k true ++ false :: xs) = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, countLeadingTrue, ih]

private def countLeadingTrueTransducer : Transducer Bool Bool where
  q₀ := true
  step q b := if q && b then (true, [true]) else (false, [])
  final _ := []
  length_step_le q b := by cases q <;> cases b <;> simp
  length_final_le _ := by simp

private lemma countLeadingTrueTransducer_run_false (xs : List Bool) :
    countLeadingTrueTransducer.run false xs = [] := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    rw [Transducer.run_cons]
    exact ih

private lemma countLeadingTrueTransducer_run_true (xs : List Bool) :
    countLeadingTrueTransducer.run true xs = List.replicate (countLeadingTrue xs) true := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    rw [Transducer.run_cons]
    cases b
    · exact countLeadingTrueTransducer_run_false xs
    · change true :: countLeadingTrueTransducer.run true xs = _
      rw [ih]; rfl

private lemma computableInLogSpace_countLeadingTrue :
    ComputableInLogSpace countLeadingTrue encBits encUnary :=
  countLeadingTrueTransducer.computableInLogSpace fun xs ↦
    (countLeadingTrueTransducer_run_true xs).symm

private def dropLeadingTrueAndFalse : List Bool → List Bool
  | [] => []
  | true :: xs => dropLeadingTrueAndFalse xs
  | false :: xs => xs

private lemma dropLeadingTrueAndFalse_replicate_append_false (k : ℕ) (xs : List Bool) :
    dropLeadingTrueAndFalse (List.replicate k true ++ false :: xs) = xs := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, dropLeadingTrueAndFalse, ih]

private def dropLeadingTrueAndFalseTransducer : Transducer Bool Bool where
  q₀ := true
  step q b :=
    if q then
      if b then (true, []) else (false, [])
    else (false, [b])
  final _ := []
  length_step_le q b := by cases q <;> cases b <;> simp
  length_final_le _ := by simp

private lemma dropLeadingTrueAndFalseTransducer_run_false (xs : List Bool) :
    dropLeadingTrueAndFalseTransducer.run false xs = xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    rw [Transducer.run_cons]
    change b :: dropLeadingTrueAndFalseTransducer.run false xs = b :: xs
    rw [ih]

private lemma dropLeadingTrueAndFalseTransducer_run_true (xs : List Bool) :
    dropLeadingTrueAndFalseTransducer.run true xs = dropLeadingTrueAndFalse xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    rw [Transducer.run_cons]
    cases b
    · exact dropLeadingTrueAndFalseTransducer_run_false xs
    · exact ih

private lemma computableInLogSpace_dropLeadingTrueAndFalse :
    ComputableInLogSpace dropLeadingTrueAndFalse encBits encBits :=
  dropLeadingTrueAndFalseTransducer.computableInLogSpace fun xs ↦
    (dropLeadingTrueAndFalseTransducer_run_true xs).symm

/-- Extracting the vertex count `I.n` from `encSTCON I` in logarithmic space (unary output). -/
theorem computableInLogSpace_stconNumVerts :
    ComputableInLogSpace (fun I : STCONInstance ↦ I.n) encSTCON encUnary := by
  refine (computableInLogSpace_countLeadingTrue.comp
    ((ComputableInLogSpace.id (encIn := encSTCON)).encoding_comp)).congr_fun fun I ↦ ?_
  exact (countLeadingTrue_replicate_append_false I.n _).symm

/-- Extracting the source vertex `(I.s : ℕ)` from `encSTCON I` in logarithmic space. -/
theorem computableInLogSpace_stconSrc :
    ComputableInLogSpace (fun I : STCONInstance ↦ (I.s : ℕ)) encSTCON encUnary := by
  refine (computableInLogSpace_countLeadingTrue.comp
    (computableInLogSpace_dropLeadingTrueAndFalse.comp
      ((ComputableInLogSpace.id (encIn := encSTCON)).encoding_comp))).congr_fun fun I ↦ ?_
  change (I.s : ℕ) = countLeadingTrue (dropLeadingTrueAndFalse I.encode)
  rw [STCONInstance.encode, dropLeadingTrueAndFalse_replicate_append_false,
    countLeadingTrue_replicate_append_false]

/-- Extracting the target vertex `(I.t : ℕ)` from `encSTCON I` in logarithmic space. -/
theorem computableInLogSpace_stconTgt :
    ComputableInLogSpace (fun I : STCONInstance ↦ (I.t : ℕ)) encSTCON encUnary := by
  refine (computableInLogSpace_countLeadingTrue.comp
    (computableInLogSpace_dropLeadingTrueAndFalse.comp
      (computableInLogSpace_dropLeadingTrueAndFalse.comp
        ((ComputableInLogSpace.id (encIn := encSTCON)).encoding_comp)))).congr_fun fun I ↦ ?_
  change (I.t : ℕ) = countLeadingTrue (dropLeadingTrueAndFalse (dropLeadingTrueAndFalse I.encode))
  rw [STCONInstance.encode, dropLeadingTrueAndFalse_replicate_append_false,
    dropLeadingTrueAndFalse_replicate_append_false, countLeadingTrue_replicate_append_false]

/-- Evaluating `stconEdge I u v` in logarithmic space on unary vertex indices. -/
theorem computableInLogSpace_stconEdge :
    ComputableInLogSpace (fun p : STCONInstance × ℕ × ℕ ↦ stconEdge p.1 p.2.1 p.2.2)
      (encPair encSTCON (encPair encUnary encUnary)) encBool := by
  let encP := encPair encSTCON (encPair encUnary encUnary)
  have hI : ComputableInLogSpace (fun p : STCONInstance × ℕ × ℕ ↦ p.1) encP encSTCON :=
    ComputableInLogSpace.fst encSTCON (encPair encUnary encUnary)
  have hu : ComputableInLogSpace (fun p : STCONInstance × ℕ × ℕ ↦ p.2.1) encP encUnary :=
    (ComputableInLogSpace.fst encUnary encUnary).comp
      (ComputableInLogSpace.snd encSTCON (encPair encUnary encUnary))
  have hv : ComputableInLogSpace (fun p : STCONInstance × ℕ × ℕ ↦ p.2.2) encP encUnary :=
    (ComputableInLogSpace.snd encUnary encUnary).comp
      (ComputableInLogSpace.snd encSTCON (encPair encUnary encUnary))
  have hn := computableInLogSpace_stconNumVerts.comp hI
  have hs := computableInLogSpace_stconSrc.comp hI
  have ht := computableInLogSpace_stconTgt.comp hI
  have hvalid : ComputableInLogSpace
      (fun p : STCONInstance × ℕ × ℕ ↦ decide (p.2.1 < p.1.n) && decide (p.2.2 < p.1.n))
      encP encBool :=
    ComputableInLogSpace.bool_and
      (ComputableInLogSpace.unaryLt hu hn)
      (ComputableInLogSpace.unaryLt hv hn)
  have hidx_u : ComputableInLogSpace
      (fun p : STCONInstance × ℕ × ℕ ↦
        p.1.n + (p.1.s : ℕ) + (p.1.t : ℕ) + 3 + (p.2.1 * p.1.n + p.2.2)) encP encUnary :=
    ComputableInLogSpace.unaryAdd
      (ComputableInLogSpace.unaryAdd
        (ComputableInLogSpace.unaryAdd (ComputableInLogSpace.unaryAdd hn hs) ht)
        (ComputableInLogSpace.const 3))
      (ComputableInLogSpace.unaryAdd (ComputableInLogSpace.unaryMul hu hn) hv)
  have hbit : ComputableInLogSpace
      (fun p : STCONInstance × ℕ × ℕ ↦
        ((encSTCON p.1)[p.1.n + (p.1.s : ℕ) + (p.1.t : ℕ) + 3 +
          (p.2.1 * p.1.n + p.2.2)]?).getD false) encP encBool :=
    (ComputableInLogSpace.optionGetD false).comp
      (computableInLogSpace_bitsGetElem?.comp
        (ComputableInLogSpace.pair hI.encoding_comp (ComputableInLogSpace.unaryToBinary hidx_u)))
  refine (ComputableInLogSpace.bool_and hvalid hbit).congr_fun fun ⟨I, u, v⟩ ↦ ?_
  dsimp only [Function.comp_apply, stconEdge]
  by_cases hu' : u < I.n
  · by_cases hv' : v < I.n
    · simp only [hu', hv', decide_true, Bool.true_and, ↓reduceDIte]
      rw [encSTCON_apply, I.getElem?_encode_matrix hu' hv']
      rfl
    · simp [hu', hv']
  · simp [hu']

/-! ### 2. Block-Savitch Parameters and Logarithmic-Space Computability -/

/-- Recursion depth `r = ⌊√(log₂ n)⌋` for block-Savitch short-path reachability. -/
def bbrsDepth (n : ℕ) : ℕ := Nat.sqrt (Nat.log2 n)

/-- Block count and short-path horizon `b = 2 ^ bbrsDepth n`. -/
def bbrsBlocks (n : ℕ) : ℕ := 2 ^ bbrsDepth n

/-- Block size `q = ⌈n / bbrsBlocks n⌉`. -/
def bbrsBlockSize (n : ℕ) : ℕ := (n + bbrsBlocks n - 1) / bbrsBlocks n

theorem bbrsDepth_le_log2 (n : ℕ) : bbrsDepth n ≤ Nat.log2 n :=
  Nat.sqrt_le_self (Nat.log2 n)

theorem bbrsDepth_sq_le (n : ℕ) : bbrsDepth n * bbrsDepth n ≤ Nat.log2 n :=
  Nat.sqrt_le (Nat.log2 n)

theorem lt_succ_bbrsDepth_sq (n : ℕ) :
    Nat.log2 n < (bbrsDepth n + 1) * (bbrsDepth n + 1) :=
  Nat.lt_succ_sqrt (Nat.log2 n)

theorem bbrsBlocks_eq (n : ℕ) : bbrsBlocks n = 2 ^ bbrsDepth n := by rfl

@[simp] theorem bbrsDepth_zero : bbrsDepth 0 = 0 := by simp [bbrsDepth]

@[simp] theorem bbrsDepth_one : bbrsDepth 1 = 0 := by simp [bbrsDepth]

@[simp] theorem bbrsBlocks_zero : bbrsBlocks 0 = 1 := by simp [bbrsBlocks]

@[simp] theorem bbrsBlocks_one : bbrsBlocks 1 = 1 := by simp [bbrsBlocks]

@[simp] theorem bbrsBlockSize_one : bbrsBlockSize 1 = 1 := by simp [bbrsBlockSize]

theorem bbrsDepth_le_bbrsBlocks (n : ℕ) : bbrsDepth n ≤ bbrsBlocks n :=
  Nat.lt_two_pow_self.le

theorem bbrsBlocks_pos (n : ℕ) : 1 ≤ bbrsBlocks n :=
  Nat.one_le_two_pow

theorem bbrsBlocks_le_self {n : ℕ} (hn : 1 ≤ n) : bbrsBlocks n ≤ n := by
  calc bbrsBlocks n = 2 ^ bbrsDepth n := rfl
    _ ≤ 2 ^ Nat.log2 n := Nat.pow_le_pow_right (by decide) (bbrsDepth_le_log2 n)
    _ ≤ n := Nat.log2_self_le (by omega)

theorem bbrsBlockSize_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ bbrsBlockSize n := by
  have hb := bbrsBlocks_pos n
  dsimp only [bbrsBlockSize]
  exact Nat.div_pos (by omega) hb

theorem le_bbrsBlocks_mul_bbrsBlockSize (n : ℕ) :
    n ≤ bbrsBlocks n * bbrsBlockSize n := by
  have hb := bbrsBlocks_pos n
  dsimp only [bbrsBlockSize]
  have hmod := Nat.div_add_mod (n + bbrsBlocks n - 1) (bbrsBlocks n)
  have hlt := Nat.mod_lt (n + bbrsBlocks n - 1) hb
  omega

theorem bbrsBlockSize_le_div_add_one (n : ℕ) :
    bbrsBlockSize n ≤ n / bbrsBlocks n + 1 := by
  have hb := bbrsBlocks_pos n
  dsimp only [bbrsBlockSize]
  calc (n + bbrsBlocks n - 1) / bbrsBlocks n
      ≤ (n + bbrsBlocks n) / bbrsBlocks n := Nat.div_le_div_right (by omega)
    _ = n / bbrsBlocks n + 1 := Nat.add_div_right n hb

theorem bbrsBlockSize_le_self {n : ℕ} (hn : 1 ≤ n) : bbrsBlockSize n ≤ n := by
  have hb := bbrsBlocks_pos n
  dsimp only [bbrsBlockSize]
  have hmul : n + bbrsBlocks n ≤ bbrsBlocks n * n + 1 := by nlinarith
  exact Nat.div_le_of_le_mul (by omega)

private lemma countP_range_sq_le (m : ℕ) :
    (List.range m).countP (fun k ↦ decide ((k + 1) * (k + 1) ≤ m)) = Nat.sqrt m := by
  have hsq_le : Nat.sqrt m ≤ m := Nat.sqrt_le_self m
  have hfilt : (List.range m).filter (fun k ↦ decide ((k + 1) * (k + 1) ≤ m)) =
      List.range (Nat.sqrt m) := by
    have hsplit : List.range m = List.range (Nat.sqrt m) ++
        (List.range (m - Nat.sqrt m)).map (Nat.sqrt m + ·) := by
      conv_lhs => rw [show m = Nat.sqrt m + (m - Nat.sqrt m) by omega, List.range_add]
    rw [hsplit, List.filter_append]
    have h1 : (List.range (Nat.sqrt m)).filter (fun k ↦ decide ((k + 1) * (k + 1) ≤ m)) =
        List.range (Nat.sqrt m) := by
      rw [List.filter_eq_self]
      intro k hk
      rw [List.mem_range] at hk
      rw [decide_eq_true_eq]
      exact (Nat.mul_le_mul hk hk).trans (Nat.sqrt_le m)
    have h2 : ((List.range (m - Nat.sqrt m)).map (Nat.sqrt m + ·)).filter
        (fun k ↦ decide ((k + 1) * (k + 1) ≤ m)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro k hk
      rw [List.mem_map] at hk
      obtain ⟨j, _, rfl⟩ := hk
      simp only [decide_eq_true_eq, not_le]
      have hlt : m < (Nat.sqrt m + 1) * (Nat.sqrt m + 1) := Nat.lt_succ_sqrt m
      have hge : Nat.sqrt m + 1 ≤ Nat.sqrt m + j + 1 := by omega
      exact lt_of_lt_of_le hlt (Nat.mul_le_mul hge hge)
    rw [h1, h2, List.append_nil]
  rw [List.countP_eq_length_filter, hfilt, List.length_range]

private lemma countP_range_log2_lt {n r : ℕ} (hr : 1 ≤ r) (hpow : 2 ^ r ≤ n) :
    (List.range (n + 1)).countP (fun x ↦ decide (Nat.log2 x < r)) = 2 ^ r := by
  have hfilt : (List.range (n + 1)).filter (fun x ↦ decide (Nat.log2 x < r)) =
      List.range (2 ^ r) := by
    have hsplit : List.range (n + 1) = List.range (2 ^ r) ++
        (List.range (n + 1 - 2 ^ r)).map (2 ^ r + ·) := by
      conv_lhs => rw [show n + 1 = 2 ^ r + (n + 1 - 2 ^ r) by omega, List.range_add]
    rw [hsplit, List.filter_append]
    have h1 : (List.range (2 ^ r)).filter (fun x ↦ decide (Nat.log2 x < r)) =
        List.range (2 ^ r) := by
      rw [List.filter_eq_self]
      intro x hx
      rw [List.mem_range] at hx
      rw [decide_eq_true_eq]
      by_cases hx0 : x = 0
      · subst hx0; simp; omega
      · exact (Nat.log2_lt hx0).mpr hx
    have h2 : ((List.range (n + 1 - 2 ^ r)).map (2 ^ r + ·)).filter
        (fun x ↦ decide (Nat.log2 x < r)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨j, _, rfl⟩ := hx
      simp only [decide_eq_true_eq, not_lt]
      have hpos : 0 < 2 ^ r := Nat.one_le_two_pow
      exact (Nat.le_log2 (by omega)).mpr (Nat.le_add_right _ _)
    rw [h1, h2, List.append_nil]
  rw [List.countP_eq_length_filter, hfilt, List.length_range]

/-- Logarithmic-space computability of `bbrsDepth (f a)` for any unary logspace `f`. -/
theorem computableInLogSpace_bbrsDepth {α : Type} {encA : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInLogSpace f encA encUnary) :
    ComputableInLogSpace (fun a ↦ bbrsDepth (f a)) encA encUnary := by
  have hlog : ComputableInLogSpace (fun a ↦ Nat.log2 (f a)) encA encUnary :=
    ComputableInLogSpace.unaryLog2 hf
  have hpred : ComputableInLogSpace
      (fun p : α × ℕ ↦ decide ((p.2 + 1) * (p.2 + 1) ≤ Nat.log2 (f p.1)))
      (encPair encA encUnary) encBool := by
    have hk : ComputableInLogSpace (fun p : α × ℕ ↦ p.2 + 1) (encPair encA encUnary) encUnary :=
      ComputableInLogSpace.unaryAdd (ComputableInLogSpace.snd encA encUnary)
        (ComputableInLogSpace.const 1)
    exact ComputableInLogSpace.unaryLe (ComputableInLogSpace.unaryMul hk hk)
      (hlog.comp (ComputableInLogSpace.fst encA encUnary))
  refine (computableInLogSpace_countP_range hlog hpred).congr_fun fun a ↦ ?_
  exact (countP_range_sq_le (Nat.log2 (f a))).symm

/-- Logarithmic-space computability of `bbrsBlocks (f a)` for any positive unary logspace `f`. -/
theorem computableInLogSpace_bbrsBlocks {α : Type} {encA : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInLogSpace f encA encUnary) (hpos : ∀ a, 1 ≤ f a) :
    ComputableInLogSpace (fun a ↦ bbrsBlocks (f a)) encA encUnary := by
  have hr := computableInLogSpace_bbrsDepth hf
  have hzero : ComputableInLogSpace (fun a ↦ decide (bbrsDepth (f a) = 0)) encA encBool :=
    ComputableInLogSpace.unaryEq hr (ComputableInLogSpace.const 0)
  have hrange : ComputableInLogSpace (fun a ↦ f a + 1) encA encUnary :=
    ComputableInLogSpace.unaryAdd hf (ComputableInLogSpace.const 1)
  have hpred : ComputableInLogSpace
      (fun p : α × ℕ ↦ decide (Nat.log2 p.2 < bbrsDepth (f p.1)))
      (encPair encA encUnary) encBool :=
    ComputableInLogSpace.unaryLt
      (ComputableInLogSpace.unaryLog2 (ComputableInLogSpace.snd encA encUnary))
      (hr.comp (ComputableInLogSpace.fst encA encUnary))
  have hcnt := computableInLogSpace_countP_range hrange hpred
  refine (ComputableInLogSpace.ite hzero (ComputableInLogSpace.const 1) hcnt).congr_fun fun a ↦ ?_
  by_cases h0 : bbrsDepth (f a) = 0
  · simp [bbrsBlocks, h0]
  · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact (countP_range_log2_lt (Nat.pos_of_ne_zero h0) (bbrsBlocks_le_self (hpos a))).symm

/-- Logarithmic-space computability of `bbrsBlockSize (f a)` for any positive unary logspace `f`. -/
theorem computableInLogSpace_bbrsBlockSize {α : Type} {encA : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInLogSpace f encA encUnary) (hpos : ∀ a, 1 ≤ f a) :
    ComputableInLogSpace (fun a ↦ bbrsBlockSize (f a)) encA encUnary := by
  have hb := computableInLogSpace_bbrsBlocks hf hpos
  exact ComputableInLogSpace.unaryDiv
    (ComputableInLogSpace.unarySub
      (ComputableInLogSpace.unaryAdd hf hb)
      (ComputableInLogSpace.const 1))
    hb

end PaperLib.Computability
