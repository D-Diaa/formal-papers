/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.ConfigurationGraph.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Run
public import CslibFrontier.Logics.FirstOrder.Encoding
public import CslibFrontier.Logics.FirstOrder.Ordered.QFNumeric
public import CslibFrontier.Logics.FirstOrder.Ordered.Query
public import CslibFrontier.Logics.FirstOrder.Ordered.Tuple
import CslibFrontier.Computability.Machines.Turing.MultiTape.InputAt
import CslibFrontier.Logics.FirstOrder.Encoding.Layout
import CslibFrontier.Logics.FirstOrder.Ordered.QFNumeric.Tuple
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi

/-!
# Quantifier-Free `BIT`-Free Input Cursor over `qfNumericLanguage`

This module constructs a quantifier-free, `BIT`-free input cursor over
`L.sum FO.Ordered.qfNumericLanguage` (`≤`, successor, `0`, `max`) for canonically encoded finite
relational structures `encStructure (FO.Ordered.encode v M)`. Every input-tape head position
`0 ≤ p ≤ w.length + 1` is uniquely represented by a finite tag `CursorTag v` and a `K`-tuple
`pos : Fin K → Fin M.size` (`1 ≤ K`, `∀ m, v.arity m ≤ K`), such that:

* Moving the cursor by `-1`, `0`, or `+1` (`inputMove`) is expressed by a quantifier-free formula
  `cursorMoveQF` using only `0`, `max`, equality, and carry successor (`QFNumeric.onFullTuple`).
* Reading the input symbol (`inputAt`) is expressed by a quantifier-free formula `cursorReadsQF`
  using only atomic relation lookups in `L`.

## Main definitions

* `PaperLib.Logic.SecondOrder.QFInputCursor.QFLang`: `L.sum FO.Ordered.qfNumericLanguage`.
* `PaperLib.Logic.SecondOrder.QFInputCursor.qfTupleEq`,
  `PaperLib.Logic.SecondOrder.QFInputCursor.qfTupleSucc`: quantifier-free `K`-tuple equality and
  carry successor.
* `PaperLib.Logic.SecondOrder.QFInputCursor.CursorTag`,
  `PaperLib.Logic.SecondOrder.QFInputCursor.cursorValid`,
  `PaperLib.Logic.SecondOrder.QFInputCursor.cursorPos`: finite cursor tags, validity, and exact
  position semantics.
* `PaperLib.Logic.SecondOrder.QFInputCursor.cursorValidQF`,
  `PaperLib.Logic.SecondOrder.QFInputCursor.cursorMoveQF`,
  `PaperLib.Logic.SecondOrder.QFInputCursor.cursorReadsQF`: quantifier-free cursor formulas.

## Main results

* `PaperLib.Logic.SecondOrder.QFInputCursor.cursorPos_eq_iff`: injectivity of `cursorPos` on valid
  cursors.
* `PaperLib.Logic.SecondOrder.QFInputCursor.exists_cursor_of_le_length_succ`: surjectivity of
  `cursorPos` onto `{0, …, w.length + 1}`.
* `PaperLib.Logic.SecondOrder.QFInputCursor.realize_cursorMoveQF`: exact `inputMove` semantics.
* `PaperLib.Logic.SecondOrder.QFInputCursor.realize_cursorReadsQF`: exact `inputAt` semantics.

## References

* E. Grädel, *Capturing complexity classes by fragments of second-order logic*, Theoretical
  Computer Science 101 (1992), 35–57. DOI: `10.1016/0304-3975(92)90149-A`.
-/

public section

namespace PaperLib.Logic.SecondOrder.QFInputCursor

open FirstOrder Language Structure
open Cslib.Logic
open Cslib.Logic.FO.Ordered
open Turing Turing.MultiTapeTM Turing.MultiTapeNTM.ConfigurationGraph

/-! ### Quantifier-free `K'`-tuple formulas over `L.sum qfNumericLanguage` -/

section QFTuple

variable {L : Language}

/-- The base relational language `L` extended with quantifier-free numeric arithmetic symbols. -/
abbrev QFLang (L : Language) : Language := L.sum qfNumericLanguage

private theorem isQF_top {L₁ : Language} {α : Type*} {m : ℕ} :
    (⊤ : L₁.BoundedFormula α m).IsQF :=
  BoundedFormula.isQF_bot.not

/-- The constant term `0` of the numeric extension inside `QFLang L`. -/
def qfZero {α : Type*} : (QFLang L).Term α :=
  (LHom.sumInr : qfNumericLanguage →ᴸ QFLang L).onTerm QFNumeric.zero

/-- The maximum-element constant term `n - 1` of the numeric extension inside `QFLang L`. -/
def qfMax {α : Type*} : (QFLang L).Term α :=
  (LHom.sumInr : qfNumericLanguage →ᴸ QFLang L).onTerm QFNumeric.max

theorem realize_qfZero_val {α : Type*} {n : ℕ} [Fact (2 ≤ n)] [L.Structure (Fin n)]
    (x : α → Fin n) : ((qfZero (L := L)).realize x).val = 0 := by
  simp only [qfZero, LHom.realize_onTerm, QFNumeric.realize_zero_val]

theorem realize_qfMax_val {α : Type*} {n : ℕ} [Fact (2 ≤ n)] [L.Structure (Fin n)]
    (x : α → Fin n) : ((qfMax (L := L)).realize x).val = n - 1 := by
  simp only [qfMax, LHom.realize_onTerm, QFNumeric.realize_max_val]

private noncomputable def qfListAnd {α : Type*} :
    List ((QFLang L).Formula α) → (QFLang L).Formula α
  | [] => ⊤
  | φ :: φs => φ ⊓ qfListAnd φs

private theorem isQF_qfListAnd {α : Type*} (φs : List ((QFLang L).Formula α))
    (h : ∀ φ ∈ φs, φ.IsQF) : (qfListAnd φs).IsQF := by
  induction φs with
  | nil => exact isQF_top
  | cons φ φs ih =>
    exact (h φ (List.mem_cons_self ..)).inf (ih fun ψ hψ => h ψ (List.mem_cons_of_mem _ hψ))

private theorem realize_qfListAnd {α : Type*} {n : ℕ} [Fact (2 ≤ n)] [L.Structure (Fin n)]
    (φs : List ((QFLang L).Formula α)) (x : α → Fin n) :
    (qfListAnd φs).Realize x ↔ ∀ φ ∈ φs, φ.Realize x := by
  induction φs with
  | nil => simp [qfListAnd]
  | cons φ φs ih => simp [qfListAnd, ih]

private theorem isQF_onFormula {L₁ L₂ : Language} (f : L₁ →ᴸ L₂) {α : Type*} {m : ℕ}
    {φ : L₁.BoundedFormula α m} (h : φ.IsQF) : (f.onBoundedFormula φ).IsQF := by
  induction h with
  | falsum => exact BoundedFormula.isQF_bot
  | of_isAtomic ha =>
    cases ha with
    | equal _ _ => exact (BoundedFormula.IsAtomic.equal _ _).isQF
    | rel _ _ => exact (BoundedFormula.IsAtomic.rel _ _).isQF
  | imp _ _ ih₁ ih₂ => exact ih₁.imp ih₂

private theorem isQF_subst {L₁ : Language} {α β : Type*} {m : ℕ} {φ : L₁.BoundedFormula β m}
    (h : φ.IsQF) (f : β → L₁.Term α) : (φ.subst f).IsQF :=
  BoundedFormula.IsQF.recOn h BoundedFormula.isQF_bot
    (fun ha => BoundedFormula.IsAtomic.isQF <|
      BoundedFormula.IsAtomic.recOn ha (fun _ _ => .equal _ _) fun _ _ => .rel _ _)
    fun _ _ h₁ h₂ => h₁.imp h₂

/-- Quantifier-free formula expressing coordinatewise equality of two `K`-tuples of terms. -/
noncomputable def qfTupleEq {α : Type*} {K : ℕ}
    (s t : Fin K → (QFLang L).Term α) : (QFLang L).Formula α :=
  qfListAnd (List.ofFn fun i : Fin K => (s i).equal (t i))

@[simp]
theorem isQF_qfTupleEq {α : Type*} {K : ℕ}
    (s t : Fin K → (QFLang L).Term α) : (qfTupleEq s t).IsQF :=
  isQF_qfListAnd _ fun φ hφ => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hφ
    exact (BoundedFormula.IsAtomic.equal _ _).isQF

theorem realize_qfTupleEq {α : Type*} {K n : ℕ} [Fact (2 ≤ n)] [L.Structure (Fin n)]
    (s t : Fin K → (QFLang L).Term α) (x : α → Fin n) :
    (qfTupleEq s t).Realize x ↔ (fun i => (s i).realize x) = fun i => (t i).realize x := by
  simp only [qfTupleEq, realize_qfListAnd, List.mem_ofFn, forall_exists_index,
    forall_apply_eq_imp_iff, Formula.realize_equal, funext_iff]

/-- Quantifier-free formula asserting that tuple `t` is the lexicographic successor of `s`. -/
noncomputable def qfTupleSucc {α : Type*} {K : ℕ}
    (s t : Fin K → (QFLang L).Term α) : (QFLang L).Formula α :=
  ((LHom.sumInr : qfNumericLanguage →ᴸ QFLang L).onFormula
    (QFNumeric.onFullTuple K (QFNumeric.succ (.var false) (.var true)))).subst
      (fun p : Bool × Fin K => if p.1 then t p.2 else s p.2)

@[simp]
theorem isQF_qfTupleSucc {α : Type*} {K : ℕ}
    (s t : Fin K → (QFLang L).Term α) : (qfTupleSucc s t).IsQF :=
  isQF_subst (isQF_onFormula _ (QFNumeric.isQF_onFullTuple (QFNumeric.isAtomic_succ _ _).isQF)) _

theorem realize_qfTupleSucc {α : Type*} {K n : ℕ} (hK : 0 < K) [Fact (2 ≤ n)]
    [L.Structure (Fin n)] (s t : Fin K → (QFLang L).Term α) (x : α → Fin n) :
    (qfTupleSucc s t).Realize x ↔
      lexRank (fun i => (s i).realize x) + 1 = lexRank (fun i => (t i).realize x) := by
  rw [qfTupleSucc, Formula.Realize, BoundedFormula.realize_subst]
  change (LHom.sumInr.onFormula
    (QFNumeric.onFullTuple K (QFNumeric.succ (.var false) (.var true)))).Realize
      (fun p : Bool × Fin K => (if p.1 then t p.2 else s p.2).realize x) ↔ _
  rw [LHom.realize_onFormula]
  let f : Bool → Fin K → Fin n := fun b i => if b then (t i).realize x else (s i).realize x
  have hreal : (fun p : Bool × Fin K =>
      (if p.1 then t p.2 else s p.2).realize x) = fun p => f p.1 p.2 := by
    funext ⟨b, i⟩; cases b <;> rfl
  rw [hreal, QFNumeric.realize_onFullTuple (QFNumeric.isAtomic_succ _ _).isQF f hK]
  let _ : Fact (2 ≤ n ^ K) := ⟨(Fact.out : 2 ≤ n).trans (Nat.le_pow hK)⟩
  rw [QFNumeric.realize_succ]
  rfl

private noncomputable def qfPrefixZero {α : Type*} {K : ℕ} (d : ℕ)
    (s : Fin K → (QFLang L).Term α) : (QFLang L).Formula α :=
  qfListAnd (List.ofFn fun i : Fin K => if i.val < K - d then (s i).equal qfZero else ⊤)

private theorem isQF_qfPrefixZero {α : Type*} {K : ℕ} (d : ℕ)
    (s : Fin K → (QFLang L).Term α) : (qfPrefixZero d s).IsQF :=
  isQF_qfListAnd _ fun φ hφ => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hφ
    split_ifs
    · exact (BoundedFormula.IsAtomic.equal _ _).isQF
    · exact isQF_top

private theorem realize_qfPrefixZero {α : Type*} {K n : ℕ} [Fact (2 ≤ n)] [L.Structure (Fin n)]
    (d : ℕ) (s : Fin K → (QFLang L).Term α) (x : α → Fin n) :
    (qfPrefixZero d s).Realize x ↔ ∀ i : Fin K, i.val < K - d → ((s i).realize x).val = 0 := by
  simp only [qfPrefixZero, realize_qfListAnd, List.mem_ofFn, forall_exists_index,
    forall_apply_eq_imp_iff]
  refine forall_congr' fun i => ?_
  split_ifs with hi
  · simp [hi, Fin.ext_iff, realize_qfZero_val]
  · simp [hi]

private noncomputable def qfSuffixMax {α : Type*} {K : ℕ} (d : ℕ)
    (s : Fin K → (QFLang L).Term α) : (QFLang L).Formula α :=
  qfListAnd (List.ofFn fun i : Fin K => if K - d ≤ i.val then (s i).equal qfMax else ⊤)

private theorem isQF_qfSuffixMax {α : Type*} {K : ℕ} (d : ℕ)
    (s : Fin K → (QFLang L).Term α) : (qfSuffixMax d s).IsQF :=
  isQF_qfListAnd _ fun φ hφ => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hφ
    split_ifs
    · exact (BoundedFormula.IsAtomic.equal _ _).isQF
    · exact isQF_top

private theorem realize_qfSuffixMax {α : Type*} {K n : ℕ} [Fact (2 ≤ n)] [L.Structure (Fin n)]
    (d : ℕ) (s : Fin K → (QFLang L).Term α) (x : α → Fin n) :
    (qfSuffixMax d s).Realize x ↔ ∀ i : Fin K, K - d ≤ i.val → ((s i).realize x).val = n - 1 := by
  simp only [qfSuffixMax, realize_qfListAnd, List.mem_ofFn, forall_exists_index,
    forall_apply_eq_imp_iff]
  refine forall_congr' fun i => ?_
  split_ifs with hi
  · simp [hi, Fin.ext_iff, realize_qfMax_val]
  · simp [hi]

/-! ### Base-`n` prefix/suffix rank identities -/

private def extractTuple {K n : ℕ} (d : ℕ) (hd : d ≤ K) (s : Fin K → Fin n) : Fin d → Fin n :=
  fun r => s ⟨K - 1 - r.val, by omega⟩

private theorem tupleIndex_extractTuple {K n d : ℕ} (hd : d ≤ K) (s : Fin K → Fin n)
    (hpre : ∀ i : Fin K, i.val < K - d → (s i).val = 0) :
    tupleIndex (extractTuple d hd s) = lexRank s := by
  rw [lexRank_apply, tupleIndex_apply]
  have hsplit : ∑ i : Fin K, (s i).val * n ^ i.rev.val =
      ∑ i ∈ Finset.univ.filter (fun i : Fin K => K - d ≤ i.val), (s i).val * n ^ i.rev.val := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi
    simp [hpre i hi]
  rw [hsplit]
  refine Finset.sum_bij (fun (r : Fin d) _ => (⟨K - 1 - r.val, by have := r.isLt; omega⟩ : Fin K))
    (fun r _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; have := r.isLt; omega⟩)
    (fun r₁ _ r₂ _ h => by
      have := r₁.isLt; have := r₂.isLt
      have hv := congrArg Fin.val h; dsimp only at hv; exact Fin.ext (by omega))
    (fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have := i.isLt
      exact ⟨⟨K - 1 - i.val, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩)
    (fun r _ => by
      dsimp only [extractTuple]
      have hrev : (⟨K - 1 - r.val, by have := r.isLt; omega⟩ : Fin K).rev.val = r.val := by
        simp only [Fin.val_rev]; have := r.isLt; omega
      rw [hrev])

private theorem lexRank_lt_pow_iff {K n d : ℕ} [Fact (2 ≤ n)] (hd : d ≤ K) (s : Fin K → Fin n) :
    lexRank s < n ^ d ↔ ∀ i : Fin K, i.val < K - d → (s i).val = 0 := by
  have hn : 0 < n := by have := (Fact.out : 2 ≤ n); omega
  constructor
  · intro hlt i hi
    by_contra hne
    have hpos : 1 ≤ (s i).val := Nat.pos_of_ne_zero hne
    have hterm : (s i).val * n ^ i.rev.val ≤ lexRank s := by
      rw [lexRank_apply]
      exact Finset.single_le_sum (f := fun j : Fin K => (s j).val * n ^ j.rev.val)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have hpow : n ^ d ≤ n ^ i.rev.val := Nat.pow_le_pow_right hn (by simp [Fin.val_rev]; omega)
    have hge : n ^ d ≤ (s i).val * n ^ i.rev.val :=
      hpow.trans (Nat.le_mul_of_pos_left _ hpos)
    omega
  · intro hpre
    rw [← tupleIndex_extractTuple hd s hpre]
    exact tupleIndex_lt _

private theorem sum_max_digits (n d : ℕ) (hn : 0 < n) :
    ∑ r : Fin d, (n - 1) * n ^ r.val = n ^ d - 1 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    have h1 : 1 ≤ n ^ d := Nat.one_le_pow _ _ hn
    have h2 : n ^ (d + 1) = n ^ d + (n - 1) * n ^ d := by
      rw [pow_succ']
      cases n with
      | zero => omega
      | succ m => simp [Nat.succ_mul, Nat.add_comm]
    omega

private theorem lexRank_eq_pow_sub_one_iff {K n d : ℕ} [Fact (2 ≤ n)] (hd : d ≤ K)
    (s : Fin K → Fin n) :
    lexRank s = n ^ d - 1 ↔
      (∀ i : Fin K, i.val < K - d → (s i).val = 0) ∧
      (∀ i : Fin K, K - d ≤ i.val → (s i).val = n - 1) := by
  have hn : 0 < n := by have := (Fact.out : 2 ≤ n); omega
  have hpd : 1 ≤ n ^ d := Nat.one_le_pow _ _ hn
  constructor
  · intro heq
    have hpre : ∀ i : Fin K, i.val < K - d → (s i).val = 0 :=
      (lexRank_lt_pow_iff hd s).mp (by omega)
    refine ⟨hpre, fun i hi => ?_⟩
    by_contra hne
    have hlt : (s i).val < n - 1 := by have := (s i).isLt; omega
    let r₀ : Fin d := ⟨K - 1 - i.val, by omega⟩
    have hsum : lexRank s < ∑ r : Fin d, (n - 1) * n ^ r.val := by
      rw [← tupleIndex_extractTuple hd s hpre, tupleIndex_apply]
      refine Finset.sum_lt_sum (fun r _ =>
          Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt (extractTuple d hd s r).isLt))
        ⟨r₀, Finset.mem_univ r₀, Nat.mul_lt_mul_of_pos_right ?_ (pow_pos hn _)⟩
      have heq_i : (⟨K - 1 - r₀.val, by omega⟩ : Fin K) = i := Fin.ext (by dsimp [r₀]; omega)
      simpa [extractTuple, heq_i] using hlt
    rw [sum_max_digits n d hn] at hsum
    omega
  · rintro ⟨hpre, hsuf⟩
    rw [← tupleIndex_extractTuple hd s hpre, tupleIndex_apply]
    have hcongr : ∀ r : Fin d, (extractTuple d hd s r).val * n ^ r.val = (n - 1) * n ^ r.val := by
      intro r
      rw [extractTuple, hsuf ⟨K - 1 - r.val, by have := r.isLt; omega⟩
        (by dsimp only; have := r.isLt; omega)]
    rw [Finset.sum_congr rfl fun r _ => hcongr r, sum_max_digits n d hn]

private theorem lexRank_eq_zero_iff {K n : ℕ} [Fact (2 ≤ n)] (s : Fin K → Fin n) :
    lexRank s = 0 ↔ s = tupleZero := by
  constructor
  · intro h
    exact lexRank_injective (h.trans lexRank_tupleZero.symm)
  · rintro rfl; exact lexRank_tupleZero

/-! ### Structured input cursor (`CursorTag`) without `BIT` -/

/-- Region tags indexing the segments of an encoded structure on the input tape. -/
inductive CursorTag {L : Language} (v : Vocabulary L) where
  | leftEnd
  | card (phase : Bool)
  | cardDelim
  | table (m : Fin v.count) (phase : Bool)
  | tableDelim (m : Fin v.count)
  | rightEnd
  deriving DecidableEq

instance instFintypeCursorTag {L : Language} (v : Vocabulary L) :
    Fintype (CursorTag v) :=
  let e : CursorTag v ≃ Unit ⊕ Bool ⊕ Unit ⊕ (Fin v.count × Bool) ⊕ Fin v.count ⊕ Unit :=
    { toFun := fun
        | .leftEnd => .inl ()
        | .card b => .inr (.inl b)
        | .cardDelim => .inr (.inr (.inl ()))
        | .table m b => .inr (.inr (.inr (.inl (m, b))))
        | .tableDelim m => .inr (.inr (.inr (.inr (.inl m))))
        | .rightEnd => .inr (.inr (.inr (.inr (.inr ()))))
      invFun := fun
        | .inl () => .leftEnd
        | .inr (.inl b) => .card b
        | .inr (.inr (.inl ())) => .cardDelim
        | .inr (.inr (.inr (.inl (m, b)))) => .table m b
        | .inr (.inr (.inr (.inr (.inl m)))) => .tableDelim m
        | .inr (.inr (.inr (.inr (.inr ())))) => .rightEnd
      left_inv := fun c => by cases c <;> rfl
      right_inv := fun x => by rcases x with ⟨⟩ | _ | ⟨⟩ | ⟨_, _⟩ | _ | ⟨⟩ <;> rfl }
  Fintype.ofEquiv _ e.symm

/-- Number of domain coordinates indexed within the input-tape region `tag`. -/
def cursorArity {L : Language} (v : Vocabulary L) : CursorTag v → ℕ
  | .leftEnd | .cardDelim | .tableDelim _ | .rightEnd => 0
  | .card _ => 1
  | .table m _ => v.arity m

@[simp]
theorem cursorArity_leftEnd {L : Language} (v : Vocabulary L) :
    cursorArity v .leftEnd = 0 := by rfl

@[simp]
theorem cursorArity_card {L : Language} (v : Vocabulary L) (b : Bool) :
    cursorArity v (.card b) = 1 := by rfl

@[simp]
theorem cursorArity_cardDelim {L : Language} (v : Vocabulary L) :
    cursorArity v .cardDelim = 0 := by rfl

@[simp]
theorem cursorArity_table {L : Language} (v : Vocabulary L) (m : Fin v.count) (b : Bool) :
    cursorArity v (.table m b) = v.arity m := by rfl

@[simp]
theorem cursorArity_tableDelim {L : Language} (v : Vocabulary L) (m : Fin v.count) :
    cursorArity v (.tableDelim m) = 0 := by rfl

@[simp]
theorem cursorArity_rightEnd {L : Language} (v : Vocabulary L) :
    cursorArity v .rightEnd = 0 := by rfl

private theorem cursorArity_le {L : Language} (v : Vocabulary L) {K : ℕ} (hK : 1 ≤ K)
    (har : ∀ m : Fin v.count, v.arity m ≤ K) (tag : CursorTag v) : cursorArity v tag ≤ K := by
  cases tag with
  | leftEnd | cardDelim | tableDelim _ | rightEnd => exact Nat.zero_le K
  | card _ => exact hK
  | table m _ => exact har m

/-- Validity of a `K`-tuple offset within input-tape region `tag` over an `n`-element domain. -/
def cursorValid {L : Language} (v : Vocabulary L) {K n : ℕ}
    (tag : CursorTag v) (pos : Fin K → Fin n) : Prop :=
  lexRank pos < n ^ cursorArity v tag

/-- Quantifier-free formula expressing `cursorValid v tag pos`. -/
noncomputable def cursorValidQF {L : Language} (v : Vocabulary L) {α : Type*} {K : ℕ}
    (tag : CursorTag v) (pos : Fin K → (QFLang L).Term α) : (QFLang L).Formula α :=
  qfPrefixZero (cursorArity v tag) pos

@[simp]
theorem isQF_cursorValidQF {L : Language} (v : Vocabulary L) {α : Type*} {K : ℕ}
    (tag : CursorTag v) (pos : Fin K → (QFLang L).Term α) : (cursorValidQF v tag pos).IsQF :=
  isQF_qfPrefixZero _ _

theorem realize_cursorValidQF {L : Language} (v : Vocabulary L) {α : Type*} {K n : ℕ}
    (hK : 1 ≤ K) (har : ∀ m : Fin v.count, v.arity m ≤ K) [Fact (2 ≤ n)] [L.Structure (Fin n)]
    (tag : CursorTag v) (pos : Fin K → (QFLang L).Term α) (x : α → Fin n) :
    (cursorValidQF v tag pos).Realize x ↔ cursorValid v tag (fun i => (pos i).realize x) := by
  rw [cursorValidQF, realize_qfPrefixZero, cursorValid,
    lexRank_lt_pow_iff (cursorArity_le v hK har tag)]

/-- Tape position (0 for left endmarker, `len + 1` for right endmarker) of cursor `(tag, pos)`. -/
def cursorPos {L : Language} (v : Vocabulary L) (a : EncodedStructure) {K n : ℕ}
    (tag : CursorTag v) (pos : Fin K → Fin n) : ℕ :=
  match tag with
  | .leftEnd => 0
  | .card false => 1 + 2 * lexRank pos
  | .card true => 1 + 2 * lexRank pos + 1
  | .cardDelim => 1 + 2 * n
  | .table m false => 1 + tableStart a m.val + 2 * lexRank pos
  | .table m true => 1 + tableStart a m.val + 2 * lexRank pos + 1
  | .tableDelim m => 1 + tableStart a m.val + 2 * n ^ v.arity m
  | .rightEnd => (encStructure a).length + 1

@[simp]
theorem cursorPos_leftEnd {L : Language} (v : Vocabulary L) (a : EncodedStructure) {K n : ℕ}
    (pos : Fin K → Fin n) : cursorPos v a .leftEnd pos = 0 := by rfl

@[simp]
theorem cursorPos_rightEnd {L : Language} (v : Vocabulary L) (a : EncodedStructure) {K n : ℕ}
    (pos : Fin K → Fin n) :
    cursorPos v a .rightEnd pos = (encStructure a).length + 1 := by rfl

theorem cursorValid_card_false {L : Language} (v : Vocabulary L) {K n : ℕ} [Fact (2 ≤ n)] :
    cursorValid v (.card false) (tupleZero (k := K) (n := n)) := by
  simp [cursorValid, cursorArity, lexRank_tupleZero]
  have := (Fact.out : 2 ≤ n); omega

theorem cursorPos_card_false {L : Language} (v : Vocabulary L) (a : EncodedStructure) {K n : ℕ}
    [Fact (2 ≤ n)] : cursorPos v a (.card false) (tupleZero (k := K) (n := n)) = 1 := by
  simp [cursorPos, lexRank_tupleZero]

theorem cursorPos_le_length_succ {L : Language} (v : Vocabulary L)
    (M : FO.Ordered.Structure L) {K : ℕ} (tag : CursorTag v) (pos : Fin K → Fin M.size)
    (hv : cursorValid v tag pos) :
    cursorPos v (FO.Ordered.encode v M) tag pos ≤
      (encStructure (FO.Ordered.encode v M)).length + 1 := by
  set a := FO.Ordered.encode v M
  have ha : v.WellFormed a := v.wellFormed_encode M (Equiv.refl _)
  have ha1 : a.1 = M.size := rfl
  have ha2 : a.2.length = v.count := ha.1
  have h2n : 2 * M.size + 1 ≤ (encStructure a).length := by
    have := two_mul_card_add_one_le_length a; rwa [ha1] at this
  cases tag with
  | leftEnd => exact Nat.zero_le _
  | card b =>
    have hlt : lexRank pos < M.size := by simpa [cursorValid, cursorArity] using hv
    cases b <;> dsimp only [cursorPos] <;> omega
  | cardDelim => dsimp only [cursorPos]; omega
  | table m b =>
    have hlt : lexRank pos < M.size ^ v.arity m := by simpa [cursorValid, cursorArity] using hv
    have hm : m.val < a.2.length := by rw [ha2]; exact m.isLt
    have hlen : a.2[m.val].length = M.size ^ v.arity m := by
      have := ha.2 m
      rwa [List.getD_eq_getElem _ _ hm] at this
    have hts : tableStart a (m.val + 1) ≤ (encStructure a).length := tableStart_le_length a _
    rw [tableStart_succ hm, hlen] at hts
    cases b <;> dsimp only [cursorPos] <;> omega
  | tableDelim m =>
    have hm : m.val < a.2.length := by rw [ha2]; exact m.isLt
    have hlen : a.2[m.val].length = M.size ^ v.arity m := by
      have := ha.2 m
      rwa [List.getD_eq_getElem _ _ hm] at this
    have hts : tableStart a (m.val + 1) ≤ (encStructure a).length := tableStart_le_length a _
    rw [tableStart_succ hm, hlen] at hts
    dsimp only [cursorPos]; omega
  | rightEnd => exact le_rfl

private def blockIdx {L : Language} {v : Vocabulary L} : CursorTag v → ℕ
  | .leftEnd => 0
  | .card _ => 1
  | .cardDelim => 2
  | .table m _ => 3 + 2 * m.val
  | .tableDelim m => 4 + 2 * m.val
  | .rightEnd => 3 + 2 * v.count

theorem cursorPos_eq_iff {L : Language} (v : Vocabulary L)
    (M : FO.Ordered.Structure L) {K : ℕ} {t₁ t₂ : CursorTag v} {p₁ p₂ : Fin K → Fin M.size}
    (hv₁ : cursorValid v t₁ p₁) (hv₂ : cursorValid v t₂ p₂) :
    cursorPos v (FO.Ordered.encode v M) t₁ p₁ = cursorPos v (FO.Ordered.encode v M) t₂ p₂ ↔
      t₁ = t₂ ∧ p₁ = p₂ := by
  refine ⟨fun heq => ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  set a := FO.Ordered.encode v M
  have ha : v.WellFormed a := v.wellFormed_encode M (Equiv.refl _)
  have ha1 : a.1 = M.size := rfl
  have ha2 : a.2.length = v.count := ha.1
  have hts0 : tableStart a 0 = 2 * M.size + 1 := by simp [tableStart, ha1]
  have hts_succ : ∀ m : Fin v.count,
      tableStart a (m.val + 1) = tableStart a m.val + 2 * M.size ^ v.arity m + 1 := fun m => by
    have hm : m.val < a.2.length := by rw [ha2]; exact m.isLt
    have hlen : a.2[m.val].length = M.size ^ v.arity m := by
      have := ha.2 m; rwa [List.getD_eq_getElem _ _ hm] at this
    rw [tableStart_succ hm, hlen]
  have hlen_eq : (encStructure a).length = tableStart a v.count := by
    rw [length_encStructure, ha2]
  let lo : CursorTag v → ℕ
    | .leftEnd => 0
    | .card _ => 1
    | .cardDelim => 2 * M.size + 1
    | .table m _ => tableStart a m.val + 1
    | .tableDelim m => tableStart a (m.val + 1)
    | .rightEnd => (encStructure a).length + 1
  let hi : CursorTag v → ℕ
    | .leftEnd => 0
    | .card _ => 2 * M.size
    | .cardDelim => 2 * M.size + 1
    | .table m _ => tableStart a (m.val + 1) - 1
    | .tableDelim m => tableStart a (m.val + 1)
    | .rightEnd => (encStructure a).length + 1
  have hbounds : ∀ (t : CursorTag v) (p : Fin K → Fin M.size), cursorValid v t p →
      lo t ≤ cursorPos v a t p ∧ cursorPos v a t p ≤ hi t := fun t p hv => by
    cases t with
    | leftEnd => exact ⟨le_rfl, le_rfl⟩
    | card b =>
      have hlt : lexRank p < M.size := by simpa [cursorValid, cursorArity] using hv
      cases b <;> dsimp only [lo, hi, cursorPos] <;> omega
    | cardDelim => dsimp only [lo, hi, cursorPos]; omega
    | table m b =>
      have hlt : lexRank p < M.size ^ v.arity m := by simpa [cursorValid, cursorArity] using hv
      have hs := hts_succ m
      cases b <;> dsimp only [lo, hi, cursorPos] <;> omega
    | tableDelim m => have hs := hts_succ m; dsimp only [lo, hi, cursorPos]; omega
    | rightEnd => exact ⟨le_rfl, le_rfl⟩
  have hsep : ∀ u₁ u₂ : CursorTag v, blockIdx u₁ < blockIdx u₂ → hi u₁ < lo u₂ := by
    intro u₁ u₂ hlt
    have hmono : ∀ i j, i ≤ j → tableStart a i ≤ tableStart a j := fun _ _ h => tableStart_mono a h
    have hM : 2 ≤ M.size := M.size_ge_two
    have hlen_le : ∀ i, tableStart a i ≤ (encStructure a).length := tableStart_le_length a
    have h0_le : ∀ i, 2 * M.size + 1 ≤ tableStart a i := fun i => by
      have := hmono 0 i (Nat.zero_le _); rwa [hts0] at this
    match u₁, u₂ with
    | .leftEnd, .card _ | .leftEnd, .cardDelim => dsimp only [hi, lo]; omega
    | .leftEnd, .table m _ => have := h0_le m.val; dsimp only [hi, lo]; omega
    | .leftEnd, .tableDelim m =>
        have := h0_le (m.val + 1); dsimp only [hi, lo]; omega
    | .leftEnd, .rightEnd => dsimp only [hi, lo]; omega
    | .card _, .cardDelim => dsimp only [hi, lo]; omega
    | .card _, .table m _ => have := h0_le m.val; dsimp only [hi, lo]; omega
    | .card _, .tableDelim m =>
        have := h0_le (m.val + 1); dsimp only [hi, lo]; omega
    | .card _, .rightEnd =>
        have := h0_le v.count; rw [← hlen_eq] at this; dsimp only [hi, lo]; omega
    | .cardDelim, .table m _ => have := h0_le m.val; dsimp only [hi, lo]; omega
    | .cardDelim, .tableDelim m =>
        have := hts_succ m; have := h0_le m.val; dsimp only [hi, lo]; omega
    | .cardDelim, .rightEnd =>
        have := h0_le v.count; rw [← hlen_eq] at this; dsimp only [hi, lo]; omega
    | .table m₁ _, .table m₂ _ =>
        simp only [blockIdx] at hlt
        have := hmono (m₁.val + 1) m₂.val (by omega); dsimp only [hi, lo]; omega
    | .table m₁ _, .tableDelim m₂ =>
        simp only [blockIdx] at hlt
        have := hmono (m₁.val + 1) (m₂.val + 1) (by omega)
        have := hts_succ m₁; dsimp only [hi, lo]; omega
    | .table m₁ _, .rightEnd =>
        have := hlen_le (m₁.val + 1); dsimp only [hi, lo]; omega
    | .tableDelim m₁, .table m₂ _ =>
        simp only [blockIdx] at hlt
        have := hmono (m₁.val + 1) m₂.val (by omega); dsimp only [hi, lo]; omega
    | .tableDelim m₁, .tableDelim m₂ =>
        simp only [blockIdx] at hlt
        have := hmono (m₁.val + 1) m₂.val (by omega)
        have := hts_succ m₂; dsimp only [hi, lo]; omega
    | .tableDelim m₁, .rightEnd =>
        have := hlen_le (m₁.val + 1); dsimp only [hi, lo]; omega
    | .leftEnd, .leftEnd | .card _, .leftEnd | .card _, .card _
    | .cardDelim, .leftEnd | .cardDelim, .card _ | .cardDelim, .cardDelim
    | .table _ _, .leftEnd | .table _ _, .card _ | .table _ _, .cardDelim
    | .tableDelim _, .leftEnd | .tableDelim _, .card _ | .tableDelim _, .cardDelim
    | .rightEnd, u₂ =>
        cases u₂ with
        | leftEnd | card _ | cardDelim | rightEnd => simp only [blockIdx] at hlt; omega
        | table m _ | tableDelim m => simp only [blockIdx] at hlt; have := m.isLt; omega
  have hb₁ := hbounds t₁ p₁ hv₁
  have hb₂ := hbounds t₂ p₂ hv₂
  have hblk : blockIdx t₁ = blockIdx t₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hsep t₁ t₂ hlt; omega
    · have := hsep t₂ t₁ hgt; omega
  have htag : t₁ = t₂ := by
    cases t₁ <;> cases t₂ <;> simp only [blockIdx] at hblk
    all_goals try omega
    all_goals try rfl
    · rename_i b₁ b₂
      cases b₁ <;> cases b₂
      · rfl
      · dsimp only [cursorPos] at heq; omega
      · dsimp only [cursorPos] at heq; omega
      · rfl
    · rename_i m₁ b₁ m₂ b₂
      have hm : m₁ = m₂ := Fin.ext (by omega)
      subst hm
      cases b₁ <;> cases b₂
      · rfl
      · dsimp only [cursorPos] at heq; omega
      · dsimp only [cursorPos] at heq; omega
      · rfl
    · rename_i m₁ m₂; exact congrArg CursorTag.tableDelim (Fin.ext (by omega))
  subst htag
  refine ⟨rfl, lexRank_injective ?_⟩
  cases t₁ with
  | leftEnd | cardDelim | tableDelim _ | rightEnd =>
    have h1 : lexRank p₁ = 0 := by simpa [cursorValid, cursorArity] using hv₁
    have h2 : lexRank p₂ = 0 := by simpa [cursorValid, cursorArity] using hv₂
    exact h1.trans h2.symm
  | card b => cases b <;> dsimp only [cursorPos] at heq <;> omega
  | table m b => cases b <;> dsimp only [cursorPos] at heq <;> omega

/-- Quantifier-free formula asserting that `(tag', pos')` is the strict `+1` successor of
`(tag, pos)` in the input encoding layout (valid whenever `cursorValid v tag pos`). -/
private noncomputable def cursorStepQF {L : Language} (v : Vocabulary L) {α : Type*} {K : ℕ}
    (tag tag' : CursorTag v) (pos pos' : Fin K → (QFLang L).Term α) : (QFLang L).Formula α :=
  match tag, tag' with
  | .leftEnd, .card false => qfTupleEq pos (fun _ => qfZero) ⊓ qfTupleEq pos' (fun _ => qfZero)
  | .card false, .card true => cursorValidQF v (.card false) pos ⊓ qfTupleEq pos pos'
  | .card true, .card false =>
      cursorValidQF v (.card true) pos ⊓ (qfSuffixMax 1 pos).not ⊓ qfTupleSucc pos pos'
  | .card true, .cardDelim =>
      cursorValidQF v (.card true) pos ⊓ qfSuffixMax 1 pos ⊓ qfTupleEq pos' (fun _ => qfZero)
  | .cardDelim, .table m false =>
      if m.val = 0 then qfTupleEq pos (fun _ => qfZero) ⊓ qfTupleEq pos' (fun _ => qfZero)
      else ⊥
  | .cardDelim, .rightEnd =>
      if v.count = 0 then qfTupleEq pos (fun _ => qfZero) ⊓ qfTupleEq pos' (fun _ => qfZero)
      else ⊥
  | .table m false, .table m' true =>
      if m = m' then cursorValidQF v (.table m false) pos ⊓ qfTupleEq pos pos' else ⊥
  | .table m true, .table m' false =>
      if m = m' then
        cursorValidQF v (.table m true) pos ⊓ (qfSuffixMax (v.arity m) pos).not ⊓
          qfTupleSucc pos pos'
      else ⊥
  | .table m true, .tableDelim m' =>
      if m = m' then
        cursorValidQF v (.table m true) pos ⊓ qfSuffixMax (v.arity m) pos ⊓
          qfTupleEq pos' (fun _ => qfZero)
      else ⊥
  | .tableDelim m, .table m' false =>
      if m.val + 1 = m'.val then
        qfTupleEq pos (fun _ => qfZero) ⊓ qfTupleEq pos' (fun _ => qfZero)
      else ⊥
  | .tableDelim m, .rightEnd =>
      if m.val + 1 = v.count then
        qfTupleEq pos (fun _ => qfZero) ⊓ qfTupleEq pos' (fun _ => qfZero)
      else ⊥
  | _, _ => ⊥

private theorem isQF_cursorStepQF {L : Language} (v : Vocabulary L) {α : Type*} {K : ℕ}
    (tag tag' : CursorTag v) (pos pos' : Fin K → (QFLang L).Term α) :
    (cursorStepQF v tag tag' pos pos').IsQF := by
  match tag, tag' with
  | .leftEnd, .card false =>
      exact (isQF_qfTupleEq _ _).inf (isQF_qfTupleEq _ _)
  | .card false, .card true =>
      exact (isQF_cursorValidQF _ _ _).inf (isQF_qfTupleEq _ _)
  | .card true, .card false =>
      exact ((isQF_cursorValidQF _ _ _).inf (isQF_qfSuffixMax _ _).not).inf (isQF_qfTupleSucc _ _)
  | .card true, .cardDelim =>
      exact ((isQF_cursorValidQF _ _ _).inf (isQF_qfSuffixMax _ _)).inf (isQF_qfTupleEq _ _)
  | .cardDelim, .table m false =>
      dsimp only [cursorStepQF]; split_ifs
      · exact (isQF_qfTupleEq _ _).inf (isQF_qfTupleEq _ _)
      · exact BoundedFormula.isQF_bot
  | .cardDelim, .rightEnd =>
      dsimp only [cursorStepQF]; split_ifs
      · exact (isQF_qfTupleEq _ _).inf (isQF_qfTupleEq _ _)
      · exact BoundedFormula.isQF_bot
  | .table m false, .table m' true =>
      dsimp only [cursorStepQF]; split_ifs
      · exact (isQF_cursorValidQF _ _ _).inf (isQF_qfTupleEq _ _)
      · exact BoundedFormula.isQF_bot
  | .table m true, .table m' false =>
      dsimp only [cursorStepQF]; split_ifs
      · exact ((isQF_cursorValidQF _ _ _).inf (isQF_qfSuffixMax _ _).not).inf
          (isQF_qfTupleSucc _ _)
      · exact BoundedFormula.isQF_bot
  | .table m true, .tableDelim m' =>
      dsimp only [cursorStepQF]; split_ifs
      · exact ((isQF_cursorValidQF _ _ _).inf (isQF_qfSuffixMax _ _)).inf (isQF_qfTupleEq _ _)
      · exact BoundedFormula.isQF_bot
  | .tableDelim m, .table m' false =>
      dsimp only [cursorStepQF]; split_ifs
      · exact (isQF_qfTupleEq _ _).inf (isQF_qfTupleEq _ _)
      · exact BoundedFormula.isQF_bot
  | .tableDelim m, .rightEnd =>
      dsimp only [cursorStepQF]; split_ifs
      · exact (isQF_qfTupleEq _ _).inf (isQF_qfTupleEq _ _)
      · exact BoundedFormula.isQF_bot
  | .leftEnd, .leftEnd | .leftEnd, .card true | .leftEnd, .cardDelim | .leftEnd, .table _ _
  | .leftEnd, .tableDelim _ | .leftEnd, .rightEnd
  | .card false, .leftEnd | .card false, .card false | .card false, .cardDelim
  | .card false, .table _ _ | .card false, .tableDelim _ | .card false, .rightEnd
  | .card true, .leftEnd | .card true, .card true | .card true, .table _ _
  | .card true, .tableDelim _ | .card true, .rightEnd
  | .cardDelim, .leftEnd | .cardDelim, .card _ | .cardDelim, .cardDelim
  | .cardDelim, .table _ true | .cardDelim, .tableDelim _
  | .table _ false, .leftEnd | .table _ false, .card _ | .table _ false, .cardDelim
  | .table _ false, .table _ false | .table _ false, .tableDelim _ | .table _ false, .rightEnd
  | .table _ true, .leftEnd | .table _ true, .card _ | .table _ true, .cardDelim
  | .table _ true, .table _ true | .table _ true, .rightEnd
  | .tableDelim _, .leftEnd | .tableDelim _, .card _ | .tableDelim _, .cardDelim
  | .tableDelim _, .table _ true | .tableDelim _, .tableDelim _
  | .rightEnd, _ => exact BoundedFormula.isQF_bot

private theorem realize_cursorStepQF {L : Language} (v : Vocabulary L)
    {α : Type*} {K : ℕ} (hK : 1 ≤ K) (har : ∀ m : Fin v.count, v.arity m ≤ K)
    (M : FO.Ordered.Structure L) (tag tag' : CursorTag v)
    (pos pos' : Fin K → (QFLang L).Term α) (x : α → Fin M.size) :
    (cursorStepQF v tag tag' pos pos').Realize x ↔
      cursorValid v tag (fun i => (pos i).realize x) ∧
      cursorValid v tag' (fun i => (pos' i).realize x) ∧
      cursorPos v (FO.Ordered.encode v M) tag' (fun i => (pos' i).realize x) =
        cursorPos v (FO.Ordered.encode v M) tag (fun i => (pos i).realize x) + 1 := by
  set a := FO.Ordered.encode v M
  have ha : v.WellFormed a := v.wellFormed_encode M (Equiv.refl _)
  have ha1 : a.1 = M.size := rfl
  have ha2 : a.2.length = v.count := ha.1
  have hKpos : 0 < K := by omega
  have hzero : (fun _ : Fin K => (qfZero (L := L)).realize x) = tupleZero :=
    funext fun _ => Fin.ext (realize_qfZero_val x)
  have hpow_pos : ∀ d, 0 < M.size ^ d := fun d => pow_pos (by have := M.size_ge_two; omega) d
  have hts0 : tableStart a 0 = 2 * M.size + 1 := by simp [tableStart, ha1]
  have hts_succ : ∀ m : Fin v.count,
      tableStart a (m.val + 1) = tableStart a m.val + 2 * M.size ^ v.arity m + 1 := fun m => by
    have hm : m.val < a.2.length := by rw [ha2]; exact m.isLt
    have hlen : a.2[m.val].length = M.size ^ v.arity m := by
      have := ha.2 m; rwa [List.getD_eq_getElem _ _ hm] at this
    rw [tableStart_succ hm, hlen]
  have hlen_eq : (encStructure a).length = tableStart a v.count := by
    rw [length_encStructure, ha2]
  let p := fun i => (pos i).realize x
  let p' := fun i => (pos' i).realize x
  constructor
  · intro h
    match tag, tag' with
    | .leftEnd, .card false =>
      simp only [cursorStepQF, Formula.realize_inf, realize_qfTupleEq, hzero] at h
      refine ⟨by simpa [cursorValid, cursorArity, lexRank_eq_zero_iff] using h.1,
        by simp [cursorValid, cursorArity, h.2, lexRank_tupleZero]; have := M.size_ge_two; omega,
        ?_⟩
      simp [cursorPos, h.2, lexRank_tupleZero]
    | .card false, .card true =>
      simp only [cursorStepQF, Formula.realize_inf, realize_cursorValidQF v hK har,
        realize_qfTupleEq] at h
      exact ⟨h.1, by simpa [cursorValid, cursorArity, h.2] using h.1, by simp [cursorPos, h.2]⟩
    | .card true, .card false =>
      simp only [cursorStepQF, Formula.realize_inf, Formula.realize_not,
        realize_cursorValidQF v hK har, realize_qfSuffixMax, realize_qfTupleSucc hKpos] at h
      have hne : lexRank p ≠ M.size - 1 := fun heq =>
        h.1.2 ((lexRank_eq_pow_sub_one_iff hK p).mp (by simpa using heq)).2
      have hlt : lexRank p < M.size := by simpa [cursorValid, cursorArity] using h.1.1
      refine ⟨h.1.1, ?_, ?_⟩
      · change lexRank p' < M.size ^ 1
        dsimp only [p, p'] at hlt hne ⊢
        rw [← h.2, pow_one]; omega
      · dsimp only [cursorPos, p, p'] at h ⊢; omega
    | .card true, .cardDelim =>
      simp only [cursorStepQF, Formula.realize_inf, realize_cursorValidQF v hK har,
        realize_qfSuffixMax, realize_qfTupleEq, hzero] at h
      have hpre := (lexRank_lt_pow_iff (d := 1) hK p).mp h.1.1
      have heq : lexRank p = M.size - 1 := by
        simpa using (lexRank_eq_pow_sub_one_iff hK p).mpr ⟨hpre, h.1.2⟩
      refine ⟨h.1.1, by simp [cursorValid, cursorArity, h.2, lexRank_tupleZero], ?_⟩
      dsimp only [p] at heq
      dsimp only [cursorPos]; have := M.size_ge_two; omega
    | .cardDelim, .table m false =>
      dsimp only [cursorStepQF] at h; split_ifs at h with hm0
      · simp only [Formula.realize_inf, realize_qfTupleEq, hzero] at h
        refine ⟨by simp [cursorValid, cursorArity, h.1, lexRank_tupleZero],
          by simp [cursorValid, cursorArity, h.2, lexRank_tupleZero, hpow_pos], ?_⟩
        simp [cursorPos, h.2, lexRank_tupleZero, hm0, hts0]; omega
      · simp at h
    | .cardDelim, .rightEnd =>
      dsimp only [cursorStepQF] at h; split_ifs at h with hv0
      · simp only [Formula.realize_inf, realize_qfTupleEq, hzero] at h
        refine ⟨by simp [cursorValid, cursorArity, h.1, lexRank_tupleZero],
          by simp [cursorValid, cursorArity, h.2, lexRank_tupleZero], ?_⟩
        dsimp only [cursorPos]; rw [hlen_eq, hv0, hts0]; omega
      · simp at h
    | .table m false, .table m' true =>
      dsimp only [cursorStepQF] at h; split_ifs at h with hmm
      · subst hmm
        simp only [Formula.realize_inf, realize_cursorValidQF v hK har, realize_qfTupleEq] at h
        exact ⟨h.1, by simpa [cursorValid, cursorArity, h.2] using h.1, by simp [cursorPos, h.2]⟩
      · simp at h
    | .table m true, .table m' false =>
      dsimp only [cursorStepQF] at h; split_ifs at h with hmm
      · subst hmm
        simp only [Formula.realize_inf, Formula.realize_not, realize_cursorValidQF v hK har,
          realize_qfSuffixMax, realize_qfTupleSucc hKpos] at h
        have hne : lexRank p ≠ M.size ^ v.arity m - 1 := fun heq =>
          h.1.2 ((lexRank_eq_pow_sub_one_iff (har _) p).mp heq).2
        have hlt : lexRank p < M.size ^ v.arity m := by simpa [cursorValid, cursorArity] using h.1.1
        refine ⟨h.1.1, ?_, ?_⟩
        · change lexRank p' < M.size ^ v.arity m
          dsimp only [p, p'] at hlt hne ⊢
          rw [← h.2]; omega
        · dsimp only [cursorPos, p, p'] at h ⊢; omega
      · simp at h
    | .table m true, .tableDelim m' =>
      dsimp only [cursorStepQF] at h; split_ifs at h with hmm
      · subst hmm
        simp only [Formula.realize_inf, realize_cursorValidQF v hK har, realize_qfSuffixMax,
          realize_qfTupleEq, hzero] at h
        have hpre := (lexRank_lt_pow_iff (har _) p).mp h.1.1
        have heq : lexRank p = M.size ^ v.arity m - 1 :=
          (lexRank_eq_pow_sub_one_iff (har _) p).mpr ⟨hpre, h.1.2⟩
        refine ⟨h.1.1, by simp [cursorValid, cursorArity, h.2, lexRank_tupleZero], ?_⟩
        have hp1 := hpow_pos (v.arity m)
        dsimp only [p] at heq
        dsimp only [cursorPos]; omega
      · simp at h
    | .tableDelim m, .table m' false =>
      dsimp only [cursorStepQF] at h; split_ifs at h with hm1
      · simp only [Formula.realize_inf, realize_qfTupleEq, hzero] at h
        refine ⟨by simp [cursorValid, cursorArity, h.1, lexRank_tupleZero],
          by simp [cursorValid, cursorArity, h.2, lexRank_tupleZero, hpow_pos], ?_⟩
        have hs := hts_succ m
        simp only [cursorPos, h.2, lexRank_tupleZero, ← hm1, hs]
        omega
      · simp at h
    | .tableDelim m, .rightEnd =>
      dsimp only [cursorStepQF] at h; split_ifs at h with hm1
      · simp only [Formula.realize_inf, realize_qfTupleEq, hzero] at h
        refine ⟨by simp [cursorValid, cursorArity, h.1, lexRank_tupleZero],
          by simp [cursorValid, cursorArity, h.2, lexRank_tupleZero], ?_⟩
        have hts_end : tableStart a v.count =
            tableStart a m.val + 2 * M.size ^ v.arity m + 1 :=
          (congrArg (tableStart a) hm1.symm).trans (hts_succ m)
        dsimp only [cursorPos]
        rw [hlen_eq, hts_end]; omega
      · simp at h
    | .leftEnd, .leftEnd | .leftEnd, .card true | .leftEnd, .cardDelim | .leftEnd, .table _ _
    | .leftEnd, .tableDelim _ | .leftEnd, .rightEnd
    | .card false, .leftEnd | .card false, .card false | .card false, .cardDelim
    | .card false, .table _ _ | .card false, .tableDelim _ | .card false, .rightEnd
    | .card true, .leftEnd | .card true, .card true | .card true, .table _ _
    | .card true, .tableDelim _ | .card true, .rightEnd
    | .cardDelim, .leftEnd | .cardDelim, .card _ | .cardDelim, .cardDelim
    | .cardDelim, .table _ true | .cardDelim, .tableDelim _
    | .table _ false, .leftEnd | .table _ false, .card _ | .table _ false, .cardDelim
    | .table _ false, .table _ false | .table _ false, .tableDelim _ | .table _ false, .rightEnd
    | .table _ true, .leftEnd | .table _ true, .card _ | .table _ true, .cardDelim
    | .table _ true, .table _ true | .table _ true, .rightEnd
    | .tableDelim _, .leftEnd | .tableDelim _, .card _ | .tableDelim _, .cardDelim
    | .tableDelim _, .table _ true | .tableDelim _, .tableDelim _
    | .rightEnd, _ => simp only [cursorStepQF, Formula.realize_bot] at h
  · rintro ⟨hv, hv', heq⟩
    have hsucc : ∃ tag₂ p₂, cursorValid v tag₂ p₂ ∧
        cursorPos v a tag₂ p₂ = cursorPos v a tag p + 1 ∧
        ∀ q : Fin K → (QFLang L).Term α, (fun i => (q i).realize x) = p₂ →
          (cursorStepQF v tag tag₂ pos q).Realize x := by
      cases tag with
      | leftEnd =>
        refine ⟨.card false, tupleZero,
          by simp [cursorValid, cursorArity, lexRank_tupleZero]; have := M.size_ge_two; omega,
          by simp [cursorPos, lexRank_tupleZero], fun q hq => ?_⟩
        simp only [cursorStepQF, Formula.realize_inf, realize_qfTupleEq, hzero, hq]
        exact ⟨(lexRank_eq_zero_iff p).mp (by simpa [cursorValid, cursorArity] using hv), trivial⟩
      | card b =>
        cases b with
        | false =>
          refine ⟨.card true, p, hv, rfl, fun q hq => ?_⟩
          simp only [cursorStepQF, Formula.realize_inf, realize_cursorValidQF v hK har,
            realize_qfTupleEq, hq]
          exact ⟨hv, rfl⟩
        | true =>
          have hlt : lexRank p < M.size := by simpa [cursorValid, cursorArity] using hv
          by_cases hs : lexRank p + 1 < M.size
          · have hltK : lexRank p + 1 < M.size ^ K :=
              lt_of_lt_of_le hs (Nat.le_pow hKpos)
            let p₂ : Fin K → Fin M.size := lexEquiv.symm ⟨lexRank p + 1, hltK⟩
            have hr2 : lexRank p₂ = lexRank p + 1 := congrArg Fin.val (lexEquiv.apply_symm_apply _)
            refine ⟨.card false, p₂, by simpa [cursorValid, cursorArity, hr2] using hs,
              by dsimp only [cursorPos]; omega, fun q hq => ?_⟩
            simp only [cursorStepQF, Formula.realize_inf, Formula.realize_not,
              realize_cursorValidQF v hK har, realize_qfSuffixMax, realize_qfTupleSucc hKpos, hq]
            refine ⟨⟨hv, fun hmax => ?_⟩, hr2.symm⟩
            have := (lexRank_eq_pow_sub_one_iff hK p).mpr
              ⟨(lexRank_lt_pow_iff (d := 1) hK p).mp hv, hmax⟩
            simp at this; omega
          · have hmaxEq : lexRank p = M.size - 1 := by omega
            refine ⟨.cardDelim, tupleZero, by simp [cursorValid, cursorArity, lexRank_tupleZero],
              by dsimp only [cursorPos]; have := M.size_ge_two; omega, fun q hq => ?_⟩
            simp only [cursorStepQF, Formula.realize_inf, realize_cursorValidQF v hK har,
              realize_qfSuffixMax, realize_qfTupleEq, hzero, hq]
            exact ⟨⟨hv, ((lexRank_eq_pow_sub_one_iff hK p).mp (by simpa using hmaxEq)).2⟩, trivial⟩
      | cardDelim =>
        by_cases h0 : 0 < v.count
        · refine ⟨.table ⟨0, h0⟩ false, tupleZero,
            by simp [cursorValid, cursorArity, lexRank_tupleZero, hpow_pos],
            by simp [cursorPos, lexRank_tupleZero, hts0]; omega, fun q hq => ?_⟩
          simp only [cursorStepQF, ↓reduceIte, Formula.realize_inf, realize_qfTupleEq, hzero, hq]
          exact ⟨(lexRank_eq_zero_iff p).mp (by simpa [cursorValid, cursorArity] using hv), trivial⟩
        · have hv0 : v.count = 0 := by omega
          refine ⟨.rightEnd, tupleZero, by simp [cursorValid, cursorArity, lexRank_tupleZero],
            by dsimp only [cursorPos]; rw [hlen_eq, hv0, hts0]; omega, fun q hq => ?_⟩
          simp only [cursorStepQF, hv0, ↓reduceIte, Formula.realize_inf, realize_qfTupleEq, hzero,
            hq]
          exact ⟨(lexRank_eq_zero_iff p).mp (by simpa [cursorValid, cursorArity] using hv), trivial⟩
      | table m b =>
        cases b with
        | false =>
          refine ⟨.table m true, p, hv, rfl, fun q hq => ?_⟩
          simp only [cursorStepQF, ↓reduceIte, Formula.realize_inf, realize_cursorValidQF v hK har,
            realize_qfTupleEq, hq]
          exact ⟨hv, rfl⟩
        | true =>
          have hlt : lexRank p < M.size ^ v.arity m := by simpa [cursorValid, cursorArity] using hv
          by_cases hs : lexRank p + 1 < M.size ^ v.arity m
          · have hltK : lexRank p + 1 < M.size ^ K :=
              lt_of_lt_of_le hs (Nat.pow_le_pow_right (by have := M.size_ge_two; omega) (har m))
            let p₂ : Fin K → Fin M.size := lexEquiv.symm ⟨lexRank p + 1, hltK⟩
            have hr2 : lexRank p₂ = lexRank p + 1 := congrArg Fin.val (lexEquiv.apply_symm_apply _)
            refine ⟨.table m false, p₂, by simpa [cursorValid, cursorArity, hr2] using hs,
              by dsimp only [cursorPos]; omega, fun q hq => ?_⟩
            simp only [cursorStepQF, ↓reduceIte, Formula.realize_inf, Formula.realize_not,
              realize_cursorValidQF v hK har, realize_qfSuffixMax, realize_qfTupleSucc hKpos, hq]
            refine ⟨⟨hv, fun hmax => ?_⟩, hr2.symm⟩
            have := (lexRank_eq_pow_sub_one_iff (har m) p).mpr
              ⟨(lexRank_lt_pow_iff (har m) p).mp hv, hmax⟩
            omega
          · have hmaxEq : lexRank p = M.size ^ v.arity m - 1 := by omega
            have _ := hpow_pos (v.arity m)
            refine ⟨.tableDelim m, tupleZero, by simp [cursorValid, cursorArity, lexRank_tupleZero],
              by dsimp only [cursorPos]; omega, fun q hq => ?_⟩
            simp only [cursorStepQF, ↓reduceIte, Formula.realize_inf,
              realize_cursorValidQF v hK har,
              realize_qfSuffixMax, realize_qfTupleEq, hzero, hq]
            exact ⟨⟨hv, ((lexRank_eq_pow_sub_one_iff (har m) p).mp hmaxEq).2⟩, trivial⟩
      | tableDelim m =>
        by_cases h1 : m.val + 1 < v.count
        · refine ⟨.table ⟨m.val + 1, h1⟩ false, tupleZero,
            by simp [cursorValid, cursorArity, lexRank_tupleZero, hpow_pos],
            by simp [cursorPos, lexRank_tupleZero, hts_succ m]; omega, fun q hq => ?_⟩
          simp only [cursorStepQF, ↓reduceIte, Formula.realize_inf, realize_qfTupleEq, hzero, hq]
          exact ⟨(lexRank_eq_zero_iff p).mp (by simpa [cursorValid, cursorArity] using hv), trivial⟩
        · have hm1 : m.val + 1 = v.count := by have := m.isLt; omega
          have hts_end : tableStart a v.count =
              tableStart a m.val + 2 * M.size ^ v.arity m + 1 :=
            (congrArg (tableStart a) hm1.symm).trans (hts_succ m)
          refine ⟨.rightEnd, tupleZero, by simp [cursorValid, cursorArity, lexRank_tupleZero],
            by dsimp only [cursorPos]; rw [hlen_eq, hts_end]; omega, fun q hq => ?_⟩
          simp only [cursorStepQF, hm1, ↓reduceIte, Formula.realize_inf, realize_qfTupleEq, hzero,
            hq]
          exact ⟨(lexRank_eq_zero_iff p).mp (by simpa [cursorValid, cursorArity] using hv), trivial⟩
      | rightEnd =>
        have hle : cursorPos v a tag' p' ≤ (encStructure a).length + 1 :=
          cursorPos_le_length_succ v M tag' p' hv'
        dsimp only [p'] at hle
        change cursorPos v a tag' (fun i => (pos' i).realize x) =
          (encStructure a).length + 1 + 1 at heq
        omega
    obtain ⟨tag₂, p₂, hv₂, hpos₂, hstep₂⟩ := hsucc
    obtain ⟨rfl, hpEq⟩ := (cursorPos_eq_iff v M hv' hv₂).mp (heq.trans hpos₂.symm)
    exact hstep₂ pos' hpEq

theorem exists_cursor_of_le_length_succ {L : Language} (v : Vocabulary L)
    {K : ℕ} (hK : 1 ≤ K) (har : ∀ m : Fin v.count, v.arity m ≤ K) (M : FO.Ordered.Structure L)
    {m : ℕ} (hm : m ≤ (encStructure (FO.Ordered.encode v M)).length + 1) :
    ∃ (tag : CursorTag v) (p : Fin K → Fin M.size),
      cursorValid v tag p ∧ cursorPos v (FO.Ordered.encode v M) tag p = m := by
  induction m with
  | zero =>
    exact ⟨.leftEnd, tupleZero, by simp [cursorValid, cursorArity, lexRank_tupleZero], rfl⟩
  | succ m ih =>
    obtain ⟨tag, p, hv, hpos⟩ := ih (by omega)
    have hne : tag ≠ .rightEnd := by
      rintro rfl; dsimp only [cursorPos] at hpos; omega
    set a := FO.Ordered.encode v M
    have hKpos : 0 < K := by omega
    have hts0 : tableStart a 0 = 2 * M.size + 1 := by
      simp [tableStart, a, FO.Ordered.encode, Vocabulary.encode]
    have ha : v.WellFormed a := v.wellFormed_encode M (Equiv.refl _)
    have hts_succ : ∀ i : Fin v.count,
        tableStart a (i.val + 1) = tableStart a i.val + 2 * M.size ^ v.arity i + 1 := fun i => by
      have hi : i.val < a.2.length := by rw [ha.1]; exact i.isLt
      have hlen : a.2[i.val].length = M.size ^ v.arity i := by
        have := ha.2 i; rwa [List.getD_eq_getElem _ _ hi] at this
      rw [tableStart_succ hi, hlen]
    have hlen_eq : (encStructure a).length = tableStart a v.count := by
      rw [length_encStructure, ha.1]
    have hpow_pos : ∀ d, 0 < M.size ^ d := fun d => pow_pos (by have := M.size_ge_two; omega) d
    cases tag with
    | leftEnd =>
      exact ⟨.card false, tupleZero,
        by simp [cursorValid, cursorArity, lexRank_tupleZero]; have := M.size_ge_two; omega,
        by simp [cursorPos, lexRank_tupleZero, ← hpos]⟩
    | card b =>
      cases b with
      | false => exact ⟨.card true, p, hv, by dsimp only [cursorPos] at hpos ⊢; omega⟩
      | true =>
        have hlt : lexRank p < M.size := by simpa [cursorValid, cursorArity] using hv
        by_cases hs : lexRank p + 1 < M.size
        · let p₂ : Fin K → Fin M.size := lexEquiv.symm ⟨lexRank p + 1,
            lt_of_lt_of_le hs (Nat.le_pow hKpos)⟩
          have hr2 : lexRank p₂ = lexRank p + 1 := congrArg Fin.val (lexEquiv.apply_symm_apply _)
          exact ⟨.card false, p₂, by simpa [cursorValid, cursorArity, hr2] using hs,
            by dsimp only [cursorPos] at hpos ⊢; omega⟩
        · exact ⟨.cardDelim, tupleZero, by simp [cursorValid, cursorArity, lexRank_tupleZero],
            by dsimp only [cursorPos] at hpos ⊢; have := M.size_ge_two; omega⟩
    | cardDelim =>
      by_cases h0 : 0 < v.count
      · exact ⟨.table ⟨0, h0⟩ false, tupleZero,
          by simp [cursorValid, cursorArity, lexRank_tupleZero, hpow_pos],
          by dsimp only [cursorPos] at hpos ⊢; rw [lexRank_tupleZero, hts0]; omega⟩
      · have hv0 : v.count = 0 := by omega
        exact ⟨.rightEnd, tupleZero, by simp [cursorValid, cursorArity, lexRank_tupleZero],
          by dsimp only [cursorPos] at hpos ⊢; rw [hlen_eq, hv0, hts0]; omega⟩
    | table i b =>
      cases b with
      | false => exact ⟨.table i true, p, hv, by dsimp only [cursorPos] at hpos ⊢; omega⟩
      | true =>
        have hlt : lexRank p < M.size ^ v.arity i := by simpa [cursorValid, cursorArity] using hv
        by_cases hs : lexRank p + 1 < M.size ^ v.arity i
        · let p₂ : Fin K → Fin M.size := lexEquiv.symm ⟨lexRank p + 1,
            lt_of_lt_of_le hs (Nat.pow_le_pow_right (by have := M.size_ge_two; omega) (har i))⟩
          have hr2 : lexRank p₂ = lexRank p + 1 := congrArg Fin.val (lexEquiv.apply_symm_apply _)
          exact ⟨.table i false, p₂, by simpa [cursorValid, cursorArity, hr2] using hs,
            by dsimp only [cursorPos] at hpos ⊢; omega⟩
        · exact ⟨.tableDelim i, tupleZero, by simp [cursorValid, cursorArity, lexRank_tupleZero],
            by dsimp only [cursorPos] at hpos ⊢; have := hpow_pos (v.arity i); omega⟩
    | tableDelim i =>
      by_cases h1 : i.val + 1 < v.count
      · exact ⟨.table ⟨i.val + 1, h1⟩ false, tupleZero,
          by simp [cursorValid, cursorArity, lexRank_tupleZero, hpow_pos],
          by
            have := hpow_pos (v.arity i)
            dsimp only [cursorPos] at hpos ⊢; rw [lexRank_tupleZero, hts_succ i]; omega⟩
      · have hi1 : i.val + 1 = v.count := by have := i.isLt; omega
        have hts_end : tableStart a v.count =
            tableStart a i.val + 2 * M.size ^ v.arity i + 1 :=
          (congrArg (tableStart a) hi1.symm).trans (hts_succ i)
        exact ⟨.rightEnd, tupleZero, by simp [cursorValid, cursorArity, lexRank_tupleZero],
          by
            have := hpow_pos (v.arity i)
            dsimp only [cursorPos] at hpos ⊢; rw [hlen_eq, hts_end]; omega⟩
    | rightEnd => exact absurd rfl hne

/-- Quantifier-free formula asserting that `(tag', pos')` is the `inputMove` successor of
`(tag, pos)` under direction `dir`. -/
noncomputable def cursorMoveQF {L : Language} (v : Vocabulary L) {α : Type*} {K : ℕ}
    (dir : SignType) (tag tag' : CursorTag v)
    (pos pos' : Fin K → (QFLang L).Term α) : (QFLang L).Formula α :=
  match dir with
  | .zero => if tag = tag' then cursorValidQF v tag pos ⊓ qfTupleEq pos pos' else ⊥
  | .pos =>
      if tag = .rightEnd then
        if tag' = .rightEnd then
          qfTupleEq pos (fun _ => qfZero) ⊓ qfTupleEq pos' (fun _ => qfZero)
        else ⊥
      else cursorStepQF v tag tag' pos pos'
  | .neg =>
      if tag = .leftEnd then
        if tag' = .leftEnd then
          qfTupleEq pos (fun _ => qfZero) ⊓ qfTupleEq pos' (fun _ => qfZero)
        else ⊥
      else cursorStepQF v tag' tag pos' pos

theorem isQF_cursorMoveQF {L : Language} (v : Vocabulary L) {α : Type*} {K : ℕ}
    (dir : SignType) (tag tag' : CursorTag v) (pos pos' : Fin K → (QFLang L).Term α) :
    (cursorMoveQF v dir tag tag' pos pos').IsQF := by
  cases dir <;> simp only [cursorMoveQF] <;>
    repeat (split_ifs <;> try exact BoundedFormula.isQF_bot)
  all_goals
    first
    | exact (isQF_qfTupleEq _ _).inf (isQF_qfTupleEq _ _)
    | exact (isQF_cursorValidQF _ _ _).inf (isQF_qfTupleEq _ _)
    | exact isQF_cursorStepQF _ _ _ _ _

theorem realize_cursorMoveQF {L : Language} (v : Vocabulary L)
    {α : Type*} {K : ℕ} (hK : 1 ≤ K) (har : ∀ m : Fin v.count, v.arity m ≤ K)
    (M : FO.Ordered.Structure L) (dir : SignType) (tag tag' : CursorTag v)
    (pos pos' : Fin K → (QFLang L).Term α) (x : α → Fin M.size) :
    (cursorMoveQF v dir tag tag' pos pos').Realize x ↔
      cursorValid v tag (fun i => (pos i).realize x) ∧
      cursorValid v tag' (fun i => (pos' i).realize x) ∧
      cursorPos v (FO.Ordered.encode v M) tag' (fun i => (pos' i).realize x) =
        inputMove (encStructure (FO.Ordered.encode v M)).length
          (cursorPos v (FO.Ordered.encode v M) tag (fun i => (pos i).realize x)) dir := by
  set a := FO.Ordered.encode v M
  let p := fun i => (pos i).realize x
  let p' := fun i => (pos' i).realize x
  have hzero : (fun _ : Fin K => (qfZero (L := L)).realize x) = tupleZero :=
    funext fun _ => Fin.ext (realize_qfZero_val x)
  cases dir with
  | zero =>
    simp only [cursorMoveQF, inputMove]
    split_ifs with htag
    · subst htag
      simp only [Formula.realize_inf, realize_cursorValidQF v hK har, realize_qfTupleEq]
      constructor
      · rintro ⟨hv, hp⟩; exact ⟨hv, by rwa [← hp], by rw [hp]⟩
      · rintro ⟨hv, hv', heq⟩
        exact ⟨hv, ((cursorPos_eq_iff v M hv' hv).mp heq).2.symm⟩
    · simp only [Formula.realize_bot, false_iff]
      rintro ⟨hv, hv', heq⟩
      exact htag ((cursorPos_eq_iff v M hv' hv).mp heq).1.symm
  | pos =>
    simp only [cursorMoveQF, inputMove]
    split_ifs with h1 h2
    · subst h1; subst h2
      simp only [Formula.realize_inf, realize_qfTupleEq, hzero]
      constructor
      · rintro ⟨hp, hp'⟩
        refine ⟨by simp [cursorValid, cursorArity, hp, lexRank_tupleZero],
          by simp [cursorValid, cursorArity, hp', lexRank_tupleZero], ?_⟩
        dsimp only [cursorPos]; omega
      · rintro ⟨hv, hv', _⟩
        exact ⟨(lexRank_eq_zero_iff p).mp (by simpa [cursorValid, cursorArity] using hv),
          (lexRank_eq_zero_iff p').mp (by simpa [cursorValid, cursorArity] using hv')⟩
    · simp only [Formula.realize_bot, false_iff]
      rintro ⟨hv, hv', heq⟩
      subst h1
      have hlen : cursorPos v a .rightEnd p = (encStructure a).length + 1 := rfl
      have heq' : cursorPos v a tag' p' = cursorPos v a .rightEnd p := by
        dsimp only [p, p'] at hlen ⊢; omega
      exact h2 ((cursorPos_eq_iff v M hv' hv).mp heq').1
    · have hstep := realize_cursorStepQF v hK har M tag tag' pos pos' x
      change _ ↔ cursorValid v tag p ∧ cursorValid v tag' p' ∧
        cursorPos v a tag' p' = cursorPos v a tag p + 1 at hstep
      rw [hstep]
      refine and_congr_right fun hv => and_congr_right fun _ => ?_
      have hlt : cursorPos v a tag p < (encStructure a).length + 1 := by
        have hle := cursorPos_le_length_succ v M tag p hv
        refine lt_of_le_of_ne hle fun heq => h1 ?_
        have hrv : cursorValid v .rightEnd (tupleZero (n := M.size) (k := K)) := by
          simp [cursorValid, cursorArity, lexRank_tupleZero]
        exact ((cursorPos_eq_iff v M hv hrv).mp heq).1
      dsimp only [p, p'] at hlt ⊢
      omega
  | neg =>
    simp only [cursorMoveQF, inputMove]
    split_ifs with h1 h2
    · subst h1; subst h2
      simp only [Formula.realize_inf, realize_qfTupleEq, hzero]
      constructor
      · rintro ⟨hp, hp'⟩
        refine ⟨by simp [cursorValid, cursorArity, hp, lexRank_tupleZero],
          by simp [cursorValid, cursorArity, hp', lexRank_tupleZero], rfl⟩
      · rintro ⟨hv, hv', _⟩
        exact ⟨(lexRank_eq_zero_iff p).mp (by simpa [cursorValid, cursorArity] using hv),
          (lexRank_eq_zero_iff p').mp (by simpa [cursorValid, cursorArity] using hv')⟩
    · simp only [Formula.realize_bot, false_iff]
      rintro ⟨hv, hv', heq⟩
      subst h1
      have h0 : cursorPos v a .leftEnd p = 0 := rfl
      have heq' : cursorPos v a tag' p' = cursorPos v a .leftEnd p := by
        dsimp only [p, p'] at h0 ⊢; omega
      exact h2 ((cursorPos_eq_iff v M hv' hv).mp heq').1
    · have hstep := realize_cursorStepQF v hK har M tag' tag pos' pos x
      change _ ↔ cursorValid v tag' p' ∧ cursorValid v tag p ∧
        cursorPos v a tag p = cursorPos v a tag' p' + 1 at hstep
      rw [hstep]
      constructor
      · rintro ⟨hv', hv, heq⟩
        exact ⟨hv, hv', by dsimp only [p, p'] at heq ⊢; omega⟩
      · rintro ⟨hv, hv', heq⟩
        have hpos : 0 < cursorPos v a tag p := by
          refine Nat.pos_of_ne_zero fun hz => h1 ?_
          have hlv : cursorValid v .leftEnd (tupleZero (n := M.size) (k := K)) := by
            simp [cursorValid, cursorArity, lexRank_tupleZero]
          exact ((cursorPos_eq_iff v M hv hlv).mp hz).1
        exact ⟨hv', hv, by dsimp only [p, p'] at hpos heq ⊢; omega⟩

/-- Quantifier-free formula asserting that the input tape at valid cursor `(tag, pos)` holds `s`. -/
noncomputable def cursorReadsQF {L : Language} (v : Vocabulary L) {α : Type*} {K : ℕ}
    (har : ∀ m : Fin v.count, v.arity m ≤ K) (tag : CursorTag v) (s : Option Bool)
    (pos : Fin K → (QFLang L).Term α) : (QFLang L).Formula α :=
  match tag with
  | .leftEnd | .rightEnd => if s = none then ⊤ else ⊥
  | .card _ => if s = some true then ⊤ else ⊥
  | .cardDelim | .tableDelim _ => if s = some false then ⊤ else ⊥
  | .table _ false => if s = some true then ⊤ else ⊥
  | .table m true =>
      let r : (QFLang L).Relations (v.symbol m).1 := Sum.inl (v.symbol m).2
      let atom : (QFLang L).Formula α :=
        Relations.formula r
          (fun k => pos ⟨K - 1 - k.val, by
            have hk := k.isLt; change k.val < v.arity m at hk; have := har m; omega⟩)
      match s with
      | none => ⊥
      | some true => atom
      | some false => atom.not

theorem isQF_cursorReadsQF {L : Language} (v : Vocabulary L) {α : Type*} {K : ℕ}
    (har : ∀ m : Fin v.count, v.arity m ≤ K) (tag : CursorTag v) (s : Option Bool)
    (pos : Fin K → (QFLang L).Term α) : (cursorReadsQF v har tag s pos).IsQF := by
  cases tag with
  | leftEnd | rightEnd | card _ | cardDelim | tableDelim _ =>
    dsimp only [cursorReadsQF]; split_ifs <;>
      [exact isQF_top; exact BoundedFormula.isQF_bot]
  | table m b =>
    cases b with
    | false =>
      dsimp only [cursorReadsQF]; split_ifs <;>
        [exact isQF_top; exact BoundedFormula.isQF_bot]
    | true =>
      cases s with
      | none => exact BoundedFormula.isQF_bot
      | some b' =>
        cases b'
        · exact (BoundedFormula.IsAtomic.rel _ _).isQF.not
        · exact (BoundedFormula.IsAtomic.rel _ _).isQF

theorem realize_cursorReadsQF {L : Language} [L.IsRelational] (v : Vocabulary L)
    {α : Type*} {K : ℕ} (har : ∀ m : Fin v.count, v.arity m ≤ K) (M : FO.Ordered.Structure L)
    (tag : CursorTag v) (s : Option Bool) (pos : Fin K → (QFLang L).Term α) (x : α → Fin M.size)
    (hv : cursorValid v tag (fun i => (pos i).realize x)) :
    (cursorReadsQF v har tag s pos).Realize x ↔
      inputAt (encStructure (FO.Ordered.encode v M))
        (cursorPos v (FO.Ordered.encode v M) tag (fun i => (pos i).realize x)) = s := by
  let a := FO.Ordered.encode v M
  let p := fun i => (pos i).realize x
  have ha : v.WellFormed a := v.wellFormed_encode M (Equiv.refl _)
  have ha1 : a.1 = M.size := rfl
  have ha2 : a.2.length = v.count := ha.1
  cases tag with
  | leftEnd =>
    simp only [cursorReadsQF, cursorPos, inputAt_zero]
    split_ifs with hs <;> simp [hs, eq_comm]
  | rightEnd =>
    simp only [cursorReadsQF, cursorPos]
    have hnone : inputAt (encStructure a) ((encStructure a).length + 1) = none :=
      (inputAt_eq_none_iff _ _).mpr (Or.inr (Nat.lt_succ_self _))
    rw [hnone]
    split_ifs with hs <;> simp [hs, eq_comm]
  | card b =>
    have hlt : lexRank p < M.size := by simpa [cursorValid, cursorArity] using hv
    cases b with
    | false =>
      simp only [cursorReadsQF, cursorPos]
      have hread : inputAt (encStructure a) (1 + 2 * lexRank p) = some true := by
        rw [Nat.add_comm, inputAt_succ]
        exact getElem?_encStructure_two_mul (a := a) hlt
      rw [hread]
      split_ifs with hs <;> simp [hs, eq_comm]
    | true =>
      simp only [cursorReadsQF, cursorPos]
      have hread : inputAt (encStructure a) (1 + 2 * lexRank p + 1) = some true := by
        have hpos : 1 + 2 * lexRank p + 1 = (2 * lexRank p + 1) + 1 := by omega
        have hlen_frame : 2 * lexRank p + 1 < (frame (List.replicate a.1 true)).length := by
          simp only [length_frame, List.length_replicate, ha1]; omega
        rw [hpos, inputAt_succ, encStructure_eq, List.getElem?_append_left hlen_frame,
          getElem?_frame_two_mul_add_one (by simpa [ha1] using hlt)]
        simp [ha1, hlt]
      rw [hread]
      split_ifs with hs <;> simp [hs, eq_comm]
  | cardDelim =>
    simp only [cursorReadsQF, cursorPos]
    have hread : inputAt (encStructure a) (1 + 2 * M.size) = some false := by
      rw [Nat.add_comm, inputAt_succ]
      exact getElem?_encStructure_two_mul_card a
    rw [hread]
    split_ifs with hs <;> simp [hs, eq_comm]
  | table m b =>
    have hm : m.val < a.2.length := by rw [ha2]; exact m.isLt
    have hlen : a.2[m.val].length = M.size ^ v.arity m := by
      have := ha.2 m; rwa [List.getD_eq_getElem _ _ hm] at this
    have hlt : lexRank p < a.2[m.val].length := by
      rw [hlen]; simpa [cursorValid, cursorArity] using hv
    cases b with
    | false =>
      simp only [cursorReadsQF, cursorPos]
      have hread : inputAt (encStructure a) (1 + tableStart a m.val + 2 * lexRank p) =
          some true := by
        have hpos : 1 + tableStart a m.val + 2 * lexRank p =
            (tableStart a m.val + 2 * lexRank p) + 1 := by omega
        rw [hpos, inputAt_succ]
        exact getElem?_encStructure_tableStart_two_mul hm hlt
      rw [hread]
      split_ifs with hs <;> simp [hs, eq_comm]
    | true =>
      have hread : inputAt (encStructure a) (1 + tableStart a m.val + 2 * lexRank p + 1) =
          some a.2[m.val][lexRank p] := by
        have hpos : 1 + tableStart a m.val + 2 * lexRank p + 1 =
            (tableStart a m.val + 2 * lexRank p + 1) + 1 := by omega
        rw [hpos, inputAt_succ]
        exact getElem?_encStructure_tableStart_two_mul_add_one hm hlt
      have hrel : RelMap (L :=
        QFLang L) (Sum.inl (v.symbol m).2) (extractTuple (v.arity m) (har m) p) ↔
          a.2[m.val][lexRank p] = true := by
        have hpre := (lexRank_lt_pow_iff (har m) p).mp (by simpa [cursorValid,
          cursorArity] using hv)
        have hdec := v.relMap_decode_encode M (Equiv.refl _) (v.symbol m).2
          (extractTuple (v.arity m) (har m) p)
        have htab : (v.decode a).RelMap (v.symbol m).2 (extractTuple (v.arity m) (har m) p) ↔
            a.2[m.val][lexRank p] = true := by
          change (v.table a (v.symbol m)).getD (tupleIndex (extractTuple (v.arity m) (har m) p))
            false = true ↔ _
          rw [tupleIndex_extractTuple (har m) p hpre, Vocabulary.table, Vocabulary.index,
            Equiv.symm_apply_apply, List.getD_eq_getElem _ _ hm, List.getD_eq_getElem _ _ hlt]
        exact hdec.symm.trans htab
      have hatom : (Relations.formula (L := QFLang L)
          (Sum.inl (v.symbol m).2 : (QFLang L).Relations (v.symbol m).1)
          (fun k => pos ⟨K - 1 - k.val, by
            have hk := k.isLt; change k.val < v.arity m at hk; have := har m; omega⟩)).Realize x ↔
          a.2[m.val][lexRank p] = true :=
        (Formula.realize_rel (L := QFLang L)).trans hrel
      dsimp only [a, p] at hread hatom
      cases s with
      | none =>
        simp only [cursorReadsQF, cursorPos]
        rw [hread]
        simp
      | some b' =>
        cases b'
        · simp only [cursorReadsQF, cursorPos, Formula.realize_not]
          rw [hread]
          refine (not_congr hatom).trans ?_
          cases (FO.Ordered.encode v M).2[m.val][lexRank fun i => (pos i).realize x] <;> simp
        · simp only [cursorReadsQF, cursorPos]
          rw [hread]
          refine hatom.trans ?_
          cases (FO.Ordered.encode v M).2[m.val][lexRank fun i => (pos i).realize x] <;> simp
  | tableDelim m =>
    have hm : m.val < a.2.length := by rw [ha2]; exact m.isLt
    have hlen : a.2[m.val].length = M.size ^ v.arity m := by
      have := ha.2 m; rwa [List.getD_eq_getElem _ _ hm] at this
    simp only [cursorReadsQF, cursorPos]
    have hread : inputAt (encStructure a) (1 + tableStart a m.val + 2 * M.size ^ v.arity m) =
        some false := by
      have hpos : 1 + tableStart a m.val + 2 * M.size ^ v.arity m =
          (tableStart a m.val + 2 * a.2[m.val].length) + 1 := by omega
      rw [hpos, inputAt_succ]
      exact getElem?_encStructure_tableStart_two_mul_length hm
    rw [hread]
    split_ifs with hs <;> simp [hs, eq_comm]

end QFTuple

/-! ### Non-vacuity witness -/

private example :
    let v : Vocabulary Language.empty :=
      ⟨0, ⟨Fin.elim0, fun x => Empty.elim x.2, fun i => i.elim0, fun x => Empty.elim x.2⟩⟩
    cursorValid v (K := 1) (n := 2) .leftEnd (fun _ => 0) := by
  simp [cursorValid, cursorArity, lexRank_apply]

end PaperLib.Logic.SecondOrder.QFInputCursor
