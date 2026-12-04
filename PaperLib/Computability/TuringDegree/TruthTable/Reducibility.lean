module

public import PaperLib.Computability.TuringDegree.TruthTable.Basic
public import PaperLib.Computability.AlgorithmicRandomness.Relativized.Basic
public import PaperLib.Computability.TuringDegree.SingleOracle.Use.Basic
public import Mathlib.Computability.Reduce
public import TauCeti.Computability.SingleOracle.Code

import PaperLib.Computability.TuringDegree.SingleOracle.Use.Compactness
import Mathlib.Computability.Primrec.List
import TauCeti.Computability.SingleOracle.Evaln
import TauCeti.Computability.SingleOracle.Primrec
import PaperLib.Computability.TuringDegree.SingleOracle.Substitution
import PaperLib.Computability.AlgorithmicRandomness.Basic

/-!
# Truth-Table Synthesis, Substitution, and Degtev's Reducibility Hierarchy

This module develops effective truth-table formula synthesis
(`PaperLib.Computability.truthTableFormula`, `PaperLib.Computability.primrec_truthTableFormula`,
`PaperLib.Computability.computable_truthTableFormula`), syntactic formula substitution and De Morgan
duality (`PropFormula.substFormula`, `PropFormula.dual`), and Degtev's hierarchy of sequence
reducibilities (`OneOneSeqReducible` through `TuringSeqReducible`), including `Set.oracle`
bridges, preorders, complement dualities, inclusions, and Nerode's total-oracle characterization
(`ttSeqReducible_iff_exists_total_code`).
-/

public section

open Encodable Denumerable
open TauCeti.Oracle.Single

/-! ### Private computability and single-oracle code combinators -/

section PrivateHelpers

private lemma computable_cond {α β : Type*} [Primcodable α] [Primcodable β]
    {c : α → Bool} {f g : α → β} (hc : Computable c) (hf : Computable f) (hg : Computable g) :
    Computable fun a ↦ if c a = true then f a else g a :=
  ((Primrec.cond Primrec.fst (Primrec.fst.comp Primrec.snd)
    (Primrec.snd.comp Primrec.snd)).to_comp.comp (hc.pair (hf.pair hg))).of_eq fun a ↦ by
    cases c a <;> rfl

private lemma list_take_filter_eq {α : Type*} (L : List α) (p : α → Bool) :
    ∀ k ≤ L.length,
      Nat.rec (motive := fun _ ↦ List α) []
        (fun i acc ↦ match L[i]? with
          | some b => if p b = true then acc ++ [b] else acc | none => acc) k =
        (L.take k).filter p := by
  intro k hk; induction k with
  | zero => simp
  | succ k ih =>
    have hk' : k < L.length := hk
    have htake : L.take (k + 1) = L.take k ++ [L[k]] := by
      refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
      simp only [List.length_take] at hi₁
      rw [List.getElem_take]
      by_cases h : i < (L.take k).length
      · rw [List.getElem_append_left h, List.getElem_take]
      · have hik : i = k := by simp only [List.length_take] at h; omega
        subst hik; rw [List.getElem_append_right (by simp)]; simp
    change (match L[k]? with
      | some b => if p b = true then
          Nat.rec [] (fun i acc ↦ match L[i]? with
            | some b => if p b = true then acc ++ [b] else acc | none => acc) k ++ [b]
        else Nat.rec [] (fun i acc ↦ match L[i]? with
            | some b => if p b = true then acc ++ [b] else acc | none => acc) k
      | none => _) = (L.take (k + 1)).filter p
    rw [ih (Nat.le_of_lt hk'), List.getElem?_eq_getElem hk', htake, List.filter_append]
    cases h : p L[k] <;> simp [h]

private lemma computable_list_filter {α β : Type*} [Primcodable α] [Primcodable β] [Inhabited β]
    {L : α → List β} {p : α → β → Bool} (hL : Computable L) (hp : Computable₂ p) :
    Computable fun a ↦ (L a).filter (p a) := by
  let o : α × ℕ × List β → Option β := fun x ↦ (L x.1)[x.2.1]?
  have ho : Computable o :=
    Primrec.list_getElem?.to_comp.comp (hL.comp Computable.fst)
      (Primrec.fst.comp (Primrec.snd (α := α) (β := ℕ × List β))).to_comp
  let acc : α × ℕ × List β → List β := fun x ↦ x.2.2
  have hacc : Computable acc :=
    (Primrec.snd.comp (Primrec.snd (α := α) (β := ℕ × List β))).to_comp
  let step : α → ℕ × List β → List β := fun a q ↦
    match (L a)[q.1]? with | some b => if p a b = true then q.2 ++ [b] else q.2 | none => q.2
  have hstep : Computable₂ step := by
    refine .mk <| (computable_cond (Primrec.option_isSome.to_comp.comp ho)
      (computable_cond
        (hp.comp Computable.fst
          ((Primrec.option_getD.comp Primrec.id (Primrec.const default)).to_comp.comp ho))
        (Primrec.list_concat.to_comp.comp hacc
          ((Primrec.option_getD.comp Primrec.id (Primrec.const default)).to_comp.comp ho))
        hacc)
      hacc).of_eq fun x ↦ ?_
    rcases hx : (L x.1)[x.2.1]? with _ | b <;> simp [step, o, acc, hx]
  refine (Computable.nat_rec (Primrec.list_length.to_comp.comp hL)
    (Computable.const ([] : List β)) hstep).of_eq fun a ↦ ?_
  simpa [step] using list_take_filter_eq (L a) (p a) (L a).length le_rfl

private def finsetUpperBound (s : Finset ℕ) : ℕ :=
  (s.sort (· ≤ ·)).foldr (fun v m ↦ max (v + 1) m) 0

private lemma primrec_finsetUpperBound : Primrec finsetUpperBound :=
  Primrec.list_foldr PaperLib.Computability.primrec_finsetSort (Primrec.const 0)
    (Primrec.nat_max.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂

private lemma lt_finsetUpperBound {s : Finset ℕ} {v : ℕ} (hv : v ∈ s) :
    v < finsetUpperBound s := by
  have hmem : v ∈ s.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).2 hv
  rw [finsetUpperBound]; generalize s.sort (· ≤ ·) = l at hmem ⊢
  induction l with
  | nil => simp at hmem
  | cons a l ih =>
    simp only [List.foldr_cons, List.mem_cons] at hmem ⊢
    rcases hmem with rfl | hmem
    · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self v) (le_max_left _ _)
    · exact (ih hmem).trans_le (le_max_right _ _)

private lemma computable_propFormulaEval {α : Type*} [Primcodable α]
    {X : α → ℕ → Bool} {φ : α → PropositionalLogic.PropFormula ℕ}
    (hX : Computable₂ X) (hφ : Computable φ) :
    Computable fun a ↦ PropositionalLogic.eval (X a) (φ a) := by
  let M : α → ℕ := fun a ↦ finsetUpperBound (PaperLib.PropositionalLogic.PropFormula.vars (φ a))
  have hM : Computable M :=
    (primrec_finsetUpperBound.comp
      PaperLib.Computability.primrec_propFormulaVars).to_comp.comp hφ
  let S : α → Finset ℕ := fun a ↦ ((List.range (M a)).filter (fun v ↦ X a v = true)).toFinset
  have hS : Computable S :=
    PaperLib.Computability.primrec_listToFinset.to_comp.comp <|
      computable_list_filter (Primrec.list_range.to_comp.comp hM)
        (Primrec.beq.to_comp.comp₂ hX (Computable.const true).to₂)
  refine (PaperLib.Computability.primrec₂_propFormulaEvalFinset.to_comp.comp hS hφ).of_eq fun a ↦ ?_
  refine PaperLib.PropositionalLogic.eval_eq_of_eqOn_vars fun v hv ↦ ?_
  have hvM : v < M a := lt_finsetUpperBound hv
  simp [S, hvM]

private def ofPartrecCode : Nat.Partrec.Code → Code
  | .zero => .zero | .succ => .succ | .left => .left | .right => .right
  | .pair cf cg => .pair (ofPartrecCode cf) (ofPartrecCode cg)
  | .comp cf cg => .comp (ofPartrecCode cf) (ofPartrecCode cg)
  | .prec cf cg => .prec (ofPartrecCode cf) (ofPartrecCode cg)
  | .rfind' cf => .rfind' (ofPartrecCode cf)

private lemma ofPartrecCode_isQueryFree (p : Nat.Partrec.Code) :
    PaperLib.Oracle.Single.Code.IsQueryFree (ofPartrecCode p) := by
  induction p <;> simp [ofPartrecCode, *]

private lemma toPartrecCode?_ofPartrecCode (p : Nat.Partrec.Code) :
    PaperLib.Oracle.Single.Code.toPartrecCode? (ofPartrecCode p) = some p := by
  induction p <;> simp [ofPartrecCode, *]

private lemma evalHalt_ofPartrecCode_of_eq_some {p : Nat.Partrec.Code}
    {O : ℕ →. ℕ} {n y : ℕ} (hy : p.eval n = Part.some y) :
    PaperLib.Oracle.Single.Code.evalHalt O (ofPartrecCode p) n = Part.some ⟨y, 0⟩ := by
  have hy' : y ∈ Code.eval O (ofPartrecCode p) n := by
    rw [PaperLib.Oracle.Single.Code.eval_eq_of_toPartrecCode?_eq_some
      (toPartrecCode?_ofPartrecCode p) O, hy]
    exact Part.mem_some y
  obtain ⟨k, d, hd, rfl⟩ :=
    (Code.mem_eval_iff_exists_evaln (O := O) (σ := PaperLib.Oracle.Single.Code.partAnswers O)
      (fun _ _ ↦ PaperLib.Oracle.Single.Code.partAnswers_eq_some_iff)).1 hy'
  have huse : d.use = 0 := (ofPartrecCode_isQueryFree p).use_eq_zero_of_evaln hd
  have hd0 : Code.evaln (PaperLib.Oracle.Single.Code.partAnswers O) k (ofPartrecCode p) n =
      some ⟨d.output, 0⟩ := by
    rcases d with ⟨out, use⟩; simp only at huse; subst huse; exact hd
  exact Part.eq_some_iff.2 (PaperLib.Oracle.Single.Code.mem_evalHalt_iff.2 ⟨k, hd0⟩)

private lemma exists_code_of_computable_nat {g : ℕ → ℕ} (hg : Computable g) :
    ∃ c : Code, ∀ (O : ℕ →. ℕ) (n : ℕ),
      PaperLib.Oracle.Single.Code.evalHalt O c n = Part.some ⟨g n, 0⟩ := by
  obtain ⟨p, hp⟩ := Nat.Partrec.Code.exists_code.1 (Partrec.nat_iff.1 hg.partrec)
  exact ⟨ofPartrecCode p, fun O n ↦
    evalHalt_ofPartrecCode_of_eq_some (by simpa using congrFun hp n)⟩

@[simp] private lemma evalHalt_prec_zero (O : ℕ →. ℕ) (cf cg : Code) (a : ℕ) :
    PaperLib.Oracle.Single.Code.evalHalt O (.prec cf cg) (Nat.pair a 0) =
      PaperLib.Oracle.Single.Code.evalHalt O cf a := by
  ext d; simp only [PaperLib.Oracle.Single.Code.mem_evalHalt_iff]
  refine ⟨fun ⟨m, hm⟩ ↦ ?_, fun ⟨m, hm⟩ ↦ ⟨max (Nat.pair a 0) m + 1,
    Code.evaln_succ_prec_zero_eq_some.2 ⟨by omega, Code.evaln_mono (by omega) hm⟩⟩⟩
  cases m with
  | zero => simp at hm
  | succ m => exact ⟨m + 1, (Code.evaln_succ_prec_zero_eq_some.1 hm).2⟩

@[simp] private lemma evalHalt_prec_succ (O : ℕ →. ℕ) (cf cg : Code) (a k : ℕ) :
    PaperLib.Oracle.Single.Code.evalHalt O (.prec cf cg) (Nat.pair a (k + 1)) =
      (PaperLib.Oracle.Single.Code.evalHalt O (.prec cf cg) (Nat.pair a k)).bind fun di ↦
        (PaperLib.Oracle.Single.Code.evalHalt O cg (Nat.pair a (Nat.pair k di.output))).map
          fun d' ↦ ⟨d'.output, max di.use d'.use⟩ := by
  ext d; simp only [PaperLib.Oracle.Single.Code.mem_evalHalt_iff, Part.mem_bind_iff,
    Part.mem_map_iff]
  refine ⟨fun ⟨m, hm⟩ ↦ ?_, ?_⟩
  · cases m with
    | zero => simp at hm
    | succ m =>
      obtain ⟨-, di, d', hdi, hd', rfl⟩ := Code.evaln_succ_prec_succ_eq_some.1 hm
      exact ⟨di, ⟨m, hdi⟩, d', ⟨m + 1, hd'⟩, rfl⟩
  · rintro ⟨di, ⟨m₁, hm₁⟩, d', ⟨m₂, hm₂⟩, rfl⟩
    exact ⟨max (Nat.pair a (k + 1)) (max m₁ m₂) + 1, Code.evaln_succ_prec_succ_eq_some.2
      ⟨by omega, di, d', Code.evaln_mono (by omega) hm₁,
        Code.evaln_mono (by omega) hm₂, rfl⟩⟩

private lemma exists_code_prefix_halt :
    ∃ ca : Code, ∀ (O : ℕ → ℕ) (a k : ℕ),
      PaperLib.Oracle.Single.Code.evalHalt (O : ℕ →. ℕ) ca (Nat.pair a k) =
        Part.some ⟨encode ((List.range k).map O), k⟩ := by
  have hstep : Computable fun m : ℕ ↦ encode (ofNat (List ℕ) m.unpair.1 ++ [m.unpair.2]) :=
    Primrec.encode.to_comp.comp <| Primrec.list_append.to_comp.comp
      ((Primrec.ofNat (List ℕ)).to_comp.comp (Primrec.fst.to_comp.comp Computable.unpair))
      (Primrec.list_cons.to_comp.comp (Primrec.snd.to_comp.comp Computable.unpair)
        (Computable.const []))
  obtain ⟨cs, hcs⟩ := exists_code_of_computable_nat hstep
  let ca : Code := .prec .zero
    (.comp cs (.pair (.comp .right .right) (.comp .oracle (.comp .left .right))))
  refine ⟨ca, fun O a k ↦ ?_⟩
  induction k with
  | zero => simp [ca]
  | succ k ih => simp [ca, ih, hcs, List.range_succ]

private lemma exists_code_of_computable_prefix {M : ℕ → ℕ} {g : ℕ → List ℕ → ℕ}
    (hM : Computable M) (hg : Computable₂ g) :
    ∃ c : Code, ∀ (O : ℕ → ℕ) (x : ℕ),
      PaperLib.Oracle.Single.Code.evalHalt (O : ℕ →. ℕ) c x =
        Part.some ⟨g x ((List.range (M x)).map O), M x⟩ := by
  obtain ⟨ca, hca⟩ := exists_code_prefix_halt
  obtain ⟨cM, hcM⟩ := exists_code_of_computable_nat hM
  have hg' : Computable fun m : ℕ ↦ g m.unpair.1 (ofNat (List ℕ) m.unpair.2) :=
    hg.comp (Primrec.fst.to_comp.comp Computable.unpair)
      ((Primrec.ofNat (List ℕ)).to_comp.comp (Primrec.snd.to_comp.comp Computable.unpair))
  obtain ⟨cg, hcg⟩ := exists_code_of_computable_nat hg'
  let idCode : Code := .pair .left .right
  refine ⟨.comp cg (.pair idCode (.comp ca (.pair idCode cM))), fun O x ↦ ?_⟩
  simp [idCode, hca, hcM, hcg]

private lemma limitSeq_block_eq_of_lt (m : ℕ) (hm : 0 < m)
    {step : ℕ → ℕ × (ℕ → Bool) → ℕ × (ℕ → Bool)}
    (h_lt : ∀ s N P, N < (step s (N, P)).1)
    (h_agree : ∀ s N P, ∀ z < m * N, (step s (N, P)).2 z = P z) :
    let seq : ℕ → ℕ × (ℕ → Bool) := Nat.rec (0, fun _ ↦ false) step
    let limit : ℕ → Bool := fun z ↦ (seq (z + 1)).2 z
    (∀ s, s ≤ (seq s).1) ∧ (∀ a b, a ≤ b → (seq a).1 ≤ (seq b).1) ∧
      ∀ s z, z < m * (seq s).1 → limit z = (seq s).2 z := by
  intro seq limit
  have hle : ∀ s, s ≤ (seq s).1 := fun s ↦ by
    induction s with
    | zero => exact le_rfl
    | succ s ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (h_lt s _ _))
  have hmono : ∀ a b, a ≤ b → (seq a).1 ≤ (seq b).1 := fun a b hab ↦ by
    induction b with
    | zero => obtain rfl := Nat.le_zero.1 hab; exact le_rfl
    | succ b ih =>
      rcases Nat.le_succ_iff.1 hab with hab | rfl
      · exact (ih hab).trans (Nat.le_of_lt (h_lt b _ _))
      · exact le_rfl
  have hstab : ∀ a b, a ≤ b → ∀ z < m * (seq a).1, (seq b).2 z = (seq a).2 z := fun a b hab ↦ by
    induction b with
    | zero => obtain rfl := Nat.le_zero.1 hab; intro _ _; rfl
    | succ b ih =>
      intro z hz; rcases Nat.le_succ_iff.1 hab with hab | rfl
      · have hle_m : z < m * (seq b).1 := lt_of_lt_of_le hz (Nat.mul_le_mul_left m (hmono a b hab))
        exact (h_agree b _ _ z hle_m).trans (ih hab z hz)
      · rfl
  refine ⟨hle, hmono, fun s z hz ↦ ?_⟩
  have hz1 : z < m * (seq (z + 1)).1 := by
    have := hle (z + 1); exact lt_of_lt_of_le (by nlinarith) (Nat.mul_le_mul_left m this)
  rcases le_total s (z + 1) with hle' | hle'
  · exact hstab s (z + 1) hle' z hz
  · exact (hstab (z + 1) s hle' z hz1).symm

end PrivateHelpers

/-! ### Syntactic formula substitution, De Morgan duality, and truth-table synthesis -/

namespace PaperLib.PropositionalLogic

open _root_.PropositionalLogic

section SubstitutionAndDual

namespace PropFormula

open _root_.PropositionalLogic.PropFormula

/-- Simultaneous substitution of `σ v : PropFormula ℕ` for each propositional variable `.var v`
in `φ : PropFormula ℕ`. -/
@[expose] def substFormula (σ : ℕ → PropFormula ℕ) : PropFormula ℕ → PropFormula ℕ
  | .var v => σ v | .top => .top | .bot => .bot
  | .neg φ => .neg (substFormula σ φ)
  | .and φ ψ => .and (substFormula σ φ) (substFormula σ ψ)
  | .or φ ψ => .or (substFormula σ φ) (substFormula σ ψ)

/-- Definitional unfolding of `PropFormula.substFormula`. -/
lemma substFormula_def (σ : ℕ → PropFormula ℕ) (φ : PropFormula ℕ) :
    substFormula σ φ = match φ with
      | .var v => σ v | .top => .top | .bot => .bot
      | .neg ψ => .neg (substFormula σ ψ)
      | .and ψ χ => .and (substFormula σ ψ) (substFormula σ χ)
      | .or ψ χ => .or (substFormula σ ψ) (substFormula σ χ) := by cases φ <;> rfl

/-- Substituting `σ` into `.var v` yields `σ v`. -/
@[simp, grind =] lemma substFormula_var (σ : ℕ → PropFormula ℕ) (v : ℕ) :
    substFormula σ (var v) = σ v := rfl
/-- Substituting `σ` into `.top` fixes `.top`. -/
@[simp, grind =] lemma substFormula_top (σ : ℕ → PropFormula ℕ) :
    substFormula σ (top : PropFormula ℕ) = top := rfl
/-- Substituting `σ` into `.bot` fixes `.bot`. -/
@[simp, grind =] lemma substFormula_bot (σ : ℕ → PropFormula ℕ) :
    substFormula σ (bot : PropFormula ℕ) = bot := rfl
/-- Substituting `σ` commutes with `.neg`. -/
@[simp, grind =] lemma substFormula_neg (σ : ℕ → PropFormula ℕ) (φ : PropFormula ℕ) :
    substFormula σ (neg φ) = neg (substFormula σ φ) := rfl
/-- Substituting `σ` distributes over `.and`. -/
@[simp, grind =] lemma substFormula_and (σ : ℕ → PropFormula ℕ) (φ ψ : PropFormula ℕ) :
    substFormula σ (and φ ψ) = and (substFormula σ φ) (substFormula σ ψ) := rfl
/-- Substituting `σ` distributes over `.or`. -/
@[simp, grind =] lemma substFormula_or (σ : ℕ → PropFormula ℕ) (φ ψ : PropFormula ℕ) :
    substFormula σ (or φ ψ) = or (substFormula σ φ) (substFormula σ ψ) := rfl

end PropFormula

/-- Semantic substitution law: evaluating `PropFormula.substFormula σ φ` under `X` equals
evaluating `φ` under `fun v ↦ eval X (σ v)`. -/
theorem eval_substFormula (X : ℕ → Bool) (σ : ℕ → PropFormula ℕ) (φ : PropFormula ℕ) :
    eval X (PropFormula.substFormula σ φ) = eval (fun v ↦ eval X (σ v)) φ := by
  induction φ <;> simp [*]

/-- Variable support of a substituted formula `PropFormula.substFormula σ φ`. -/
theorem vars_substFormula (σ : ℕ → PropFormula ℕ) (φ : PropFormula ℕ) :
    PropFormula.vars (PropFormula.substFormula σ φ) =
      (PropFormula.vars φ).biUnion (fun v ↦ PropFormula.vars (σ v)) := by
  induction φ <;> simp [*, Finset.union_biUnion]

/-- Conjunctive formulas are closed under substitution by conjunctive formulas. -/
theorem PropFormula.IsConjunctive.substFormula {φ : PropFormula ℕ} {σ : ℕ → PropFormula ℕ}
    (hφ : PropFormula.IsConjunctive φ) (hσ : ∀ v, PropFormula.IsConjunctive (σ v)) :
    PropFormula.IsConjunctive (PropFormula.substFormula σ φ) := by
  induction hφ with | var v => exact hσ v | and _ _ ih₁ ih₂ => exact .and ih₁ ih₂

/-- Disjunctive formulas are closed under substitution by disjunctive formulas. -/
theorem PropFormula.IsDisjunctive.substFormula {φ : PropFormula ℕ} {σ : ℕ → PropFormula ℕ}
    (hφ : PropFormula.IsDisjunctive φ) (hσ : ∀ v, PropFormula.IsDisjunctive (σ v)) :
    PropFormula.IsDisjunctive (PropFormula.substFormula σ φ) := by
  induction hφ with | var v => exact hσ v | or _ _ ih₁ ih₂ => exact .or ih₁ ih₂

/-- Positive formulas are closed under substitution by positive formulas. -/
theorem PropFormula.IsPositive.substFormula {φ : PropFormula ℕ} {σ : ℕ → PropFormula ℕ}
    (hφ : PropFormula.IsPositive φ) (hσ : ∀ v, PropFormula.IsPositive (σ v)) :
    PropFormula.IsPositive (PropFormula.substFormula σ φ) := by
  induction hφ with
  | var v => exact hσ v
  | and _ _ ih₁ ih₂ => exact .and ih₁ ih₂
  | or _ _ ih₁ ih₂ => exact .or ih₁ ih₂

/-- Linear formulas are closed under substitution by linear formulas. -/
theorem PropFormula.IsLinear.substFormula {φ : PropFormula ℕ} {σ : ℕ → PropFormula ℕ}
    (hφ : PropFormula.IsLinear φ) (hσ : ∀ v, PropFormula.IsLinear (σ v)) :
    PropFormula.IsLinear (PropFormula.substFormula σ φ) := by
  classical
  rcases hφ with ⟨c, S, hS, hSeval⟩; choose d T hT hTeval using hσ
  have hfold_erase : ∀ (s : Finset ℕ) (a : ℕ) (X : ℕ → Bool), a ∈ s →
      (s.erase a).fold xor false X = xor (X a) (s.fold xor false X) := fun s a X ha ↦ by
    conv_rhs => rw [← Finset.insert_erase ha, Finset.fold_insert (Finset.notMem_erase a s)]
    cases X a <;> cases (s.erase a).fold xor false X <;> rfl
  have hfold_symm : ∀ A B : Finset ℕ, ∀ X : ℕ → Bool,
      ((A ∪ B) \ (A ∩ B)).fold xor false X =
        xor (A.fold xor false X) (B.fold xor false X) := by
    intro A; induction A using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      intro B X; by_cases haB : a ∈ B
      · have hmem : a ∈ (s ∪ B) \ (s ∩ B) :=
          Finset.mem_sdiff.2 ⟨Finset.mem_union_right s haB, fun h ↦ ha (Finset.mem_inter.1 h).1⟩
        rw [Finset.insert_union, Finset.insert_eq_of_mem (Finset.mem_union_right s haB),
          Finset.insert_inter_of_mem haB, Finset.sdiff_insert, hfold_erase _ a X hmem, ih B X,
          Finset.fold_insert ha]
        cases X a <;> cases s.fold xor false X <;> cases B.fold xor false X <;> rfl
      · have hnot : a ∉ (s ∪ B) \ (s ∩ B) :=
          fun h ↦ (Finset.mem_union.1 (Finset.mem_sdiff.1 h).1).elim ha haB
        rw [Finset.insert_union, Finset.insert_inter_of_notMem haB,
          Finset.insert_sdiff_of_notMem _ (fun h ↦ haB (Finset.mem_inter.1 h).2),
          Finset.fold_insert hnot, ih B X, Finset.fold_insert ha]
        cases X a <;> cases s.fold xor false X <;> cases B.fold xor false X <;> rfl
  have hind : ∀ s : Finset ℕ, ∃ T' : Finset ℕ,
      T' ⊆ s.biUnion (fun v ↦ PropFormula.vars (σ v)) ∧
      ∀ X, s.fold xor false (fun v ↦ (T v).fold xor false X) = T'.fold xor false X := by
    intro s; induction s using Finset.induction_on with
    | empty => exact ⟨∅, Finset.empty_subset _, fun _ ↦ rfl⟩
    | insert v s hv ih =>
      rcases ih with ⟨T₁, hT₁, hev₁⟩
      refine ⟨(T₁ ∪ T v) \ (T₁ ∩ T v), fun u hu ↦ ?_, fun X ↦ ?_⟩
      · rcases Finset.mem_union.1 (Finset.mem_sdiff.1 hu).1 with hu | hu
        · obtain ⟨w, hws, hwu⟩ := Finset.mem_biUnion.1 (hT₁ hu)
          exact Finset.mem_biUnion.2 ⟨w, Finset.mem_insert_of_mem hws, hwu⟩
        · exact Finset.mem_biUnion.2 ⟨v, Finset.mem_insert_self v s, hT v hu⟩
      · rw [Finset.fold_insert hv, hev₁ X, hfold_symm T₁ (T v) X]
        cases (T v).fold xor false X <;> cases T₁.fold xor false X <;> rfl
  rcases hind S with ⟨T', hT', hev'⟩
  refine ⟨xor c (S.fold xor false d), T', fun u hu ↦ ?_, fun X ↦ ?_⟩
  · obtain ⟨w, hwS, hwu⟩ := Finset.mem_biUnion.1 (hT' hu)
    rw [vars_substFormula]
    exact Finset.mem_biUnion.2 ⟨w, hS hwS, hwu⟩
  · rw [eval_substFormula, hSeval]
    have h1 : S.fold xor false (fun v ↦ eval X (σ v)) =
        xor (S.fold xor false d) (S.fold xor false fun v ↦ (T v).fold xor false X) := by
      clear hind hev' hT' hS hSeval
      induction S using Finset.induction_on with
      | empty => rfl
      | insert v s hv ih =>
        rw [Finset.fold_insert hv, Finset.fold_insert hv, Finset.fold_insert hv, ih, hTeval v]
        cases d v <;> cases (T v).fold xor false X <;>
          cases s.fold xor false d <;>
          cases s.fold xor false (fun v ↦ (T v).fold xor false X) <;> rfl
    rw [h1, hev' X]
    cases c <;> cases S.fold xor false d <;> cases T'.fold xor false X <;> rfl

/-- Bounded truth-table formulas compose multiplicatively under formula substitution: if
`PropFormula.IsBTT k₁ φ` and every `σ v` for `v ∈ PropFormula.vars φ` satisfies
`PropFormula.IsBTT k₂ (σ v)`, then `PropFormula.IsBTT (k₁ * k₂) (PropFormula.substFormula σ φ)`. -/
theorem PropFormula.IsBTT.substFormula {k₁ k₂ : ℕ} {φ : PropFormula ℕ} {σ : ℕ → PropFormula ℕ}
    (hφ : PropFormula.IsBTT k₁ φ) (hσ : ∀ v ∈ PropFormula.vars φ, PropFormula.IsBTT k₂ (σ v)) :
    PropFormula.IsBTT (k₁ * k₂) (PropFormula.substFormula σ φ) := by
  rw [PropFormula.isBTT_iff, vars_substFormula]
  calc
    ((PropFormula.vars φ).biUnion fun v ↦ PropFormula.vars (σ v)).card
      ≤ ∑ v ∈ PropFormula.vars φ, (PropFormula.vars (σ v)).card := Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ PropFormula.vars φ, k₂ := Finset.sum_le_sum fun v hv ↦ hσ v hv
    _ = (PropFormula.vars φ).card * k₂ := Finset.sum_const_nat fun _ _ ↦ rfl
    _ ≤ k₁ * k₂ := Nat.mul_le_mul_right k₂ hφ

/-- De Morgan dual `PropFormula.dual φ : PropFormula ℕ`, swapping `.top ↔ .bot` and `.and ↔ .or`
while preserving variables and negations. -/
@[expose] def PropFormula.dual : PropFormula ℕ → PropFormula ℕ
  | .var v => .var v | .top => .bot | .bot => .top
  | .neg φ => .neg (PropFormula.dual φ)
  | .and φ ψ => .or (PropFormula.dual φ) (PropFormula.dual ψ)
  | .or φ ψ => .and (PropFormula.dual φ) (PropFormula.dual ψ)

/-- Definitional unfolding of `PropFormula.dual`. -/
lemma PropFormula.dual_def (φ : PropFormula ℕ) :
    PropFormula.dual φ = match φ with
      | .var v => .var v | .top => .bot | .bot => .top
      | .neg ψ => .neg (PropFormula.dual ψ)
      | .and ψ χ => .or (PropFormula.dual ψ) (PropFormula.dual χ)
      | .or ψ χ => .and (PropFormula.dual ψ) (PropFormula.dual χ) := by cases φ <;> rfl

/-- Involution law `PropFormula.dual (PropFormula.dual φ) = φ`. -/
@[simp, grind =] theorem PropFormula.dual_dual (φ : PropFormula ℕ) :
    PropFormula.dual (PropFormula.dual φ) = φ := by
  induction φ <;> simp_all [PropFormula.dual]

/-- De Morgan semantic duality: `eval X (PropFormula.dual φ) = !(eval (fun v ↦ !(X v)) φ)`. -/
theorem eval_dual (X : ℕ → Bool) (φ : PropFormula ℕ) :
    eval X (PropFormula.dual φ) = !(eval (fun v ↦ !(X v)) φ) := by
  induction φ with
  | var v => simp [PropFormula.dual]
  | top | bot => rfl
  | neg ψ ih => simp [PropFormula.dual, ih]
  | and ψ χ ihψ ihχ => simp [PropFormula.dual, ihψ, ihχ, Bool.not_and]
  | or ψ χ ihψ ihχ => simp [PropFormula.dual, ihψ, ihχ, Bool.not_or]

/-- `PropFormula.dual φ` is disjunctive if and only if `φ` is conjunctive. -/
@[simp, grind =] theorem PropFormula.isDisjunctive_dual_iff (φ : PropFormula ℕ) :
    PropFormula.IsDisjunctive (PropFormula.dual φ) ↔ PropFormula.IsConjunctive φ := by
  induction φ with
  | var v => simp [PropFormula.dual]
  | top | bot | neg | or => simp [PropFormula.dual]
  | and ψ χ ihψ ihχ => simp [PropFormula.dual, ihψ, ihχ]

/-- `PropFormula.dual φ` is conjunctive if and only if `φ` is disjunctive. -/
@[simp, grind =] theorem PropFormula.isConjunctive_dual_iff (φ : PropFormula ℕ) :
    PropFormula.IsConjunctive (PropFormula.dual φ) ↔ PropFormula.IsDisjunctive φ := by
  simpa using (PropFormula.isDisjunctive_dual_iff (PropFormula.dual φ)).symm

end SubstitutionAndDual

end PaperLib.PropositionalLogic

namespace PaperLib.Computability

open _root_.PropositionalLogic PaperLib.PropositionalLogic _root_.Computability

/-- `PropositionalLogic.PropFormula.dual` is primitive recursive. -/
theorem primrec_propFormulaDual : Primrec PropFormula.dual := by
  have hf₁ : Primrec fun p : PropFormula ℕ × PropFormula ℕ × PropFormula ℕ ×
      PropFormula ℕ × PropFormula ℕ ↦ p.2.2.2.1 :=
    Primrec.fst.comp <| Primrec.snd.comp <| Primrec.snd.comp Primrec.snd
  have hf₂ : Primrec fun p : PropFormula ℕ × PropFormula ℕ × PropFormula ℕ ×
      PropFormula ℕ × PropFormula ℕ ↦ p.2.2.2.2 :=
    Primrec.snd.comp <| Primrec.snd.comp <| Primrec.snd.comp Primrec.snd
  refine (primrec_propFormulaRecOn (φ := fun x : PropFormula ℕ ↦ x) Primrec.id
    (v := fun _ v ↦ .var v) (primrec_propFormulaVar.comp Primrec.snd).to₂
    (Primrec.const (PropFormula.bot : PropFormula ℕ))
    (Primrec.const (PropFormula.top : PropFormula ℕ))
    (n := fun _ _ ψ ↦ .neg ψ) (primrec_propFormulaNeg.comp (Primrec.snd.comp Primrec.snd))
    (a := fun _ _ _ ψ χ ↦ .or ψ χ) (primrec₂_propFormulaOr.comp hf₁ hf₂)
    (o := fun _ _ _ ψ χ ↦ .and ψ χ) (primrec₂_propFormulaAnd.comp hf₁ hf₂)).of_eq fun φ ↦ ?_
  induction φ <;> simp [PropFormula.dual, *]

/-- Formula substitution `fun a ↦ PropFormula.substFormula (σ a) (f a)` is computable whenever `f`
and `σ` are computable. -/
theorem computable_propFormulaSubstFormula {α : Type*} [Primcodable α]
    {f : α → PropFormula ℕ} {σ : α → ℕ → PropFormula ℕ}
    (hf : Computable f) (hσ : Computable₂ σ) :
    Computable fun a ↦ PropFormula.substFormula (σ a) (f a) := by
  let step : α → List (PropFormula ℕ) → PropFormula ℕ := fun a IH ↦
    let m := IH.length
    if m = 0 then .top else if m = 1 then .bot
    else let k := m - 2; let q := k / 4; let r := k % 4
      if r = 0 then σ a q else if r = 1 then .neg (IH.getD q .top)
      else if r = 2 then .and (IH.getD q.unpair.1 .top) (IH.getD q.unpair.2 .top)
      else .or (IH.getD q.unpair.1 .top) (IH.getD q.unpair.2 .top)
  have hstep : Computable₂ step := by
    refine .mk ?_
    have hm := Primrec.list_length.to_comp.comp
      (Computable.snd (α := α) (β := List (PropFormula ℕ)))
    have hk := Primrec.nat_sub.to_comp.comp hm (Computable.const 2)
    have hq := Primrec.nat_div.to_comp.comp hk (Computable.const 4)
    have hr := Primrec.nat_mod.to_comp.comp hk (Computable.const 4)
    have hget : Computable₂ fun (p : α × List (PropFormula ℕ)) (i : ℕ) ↦ p.2.getD i .top :=
      .mk <| (Primrec.list_getD (PropFormula.top : PropFormula ℕ)).to_comp.comp
        (Computable.snd.comp Computable.fst) Computable.snd
    have hq1 := hget.comp Computable.id (Primrec.fst.to_comp.comp (Computable.unpair.comp hq))
    have hq2 := hget.comp Computable.id (Primrec.snd.to_comp.comp (Computable.unpair.comp hq))
    refine (computable_cond (Primrec.beq.to_comp.comp hm (Computable.const 0))
      (Computable.const PropFormula.top) <|
      computable_cond (Primrec.beq.to_comp.comp hm (Computable.const 1))
        (Computable.const PropFormula.bot) <|
        computable_cond (Primrec.beq.to_comp.comp hr (Computable.const 0))
          (hσ.comp Computable.fst hq) <|
          computable_cond (Primrec.beq.to_comp.comp hr (Computable.const 1))
            (primrec_propFormulaNeg.to_comp.comp (hget.comp Computable.id hq)) <|
            computable_cond (Primrec.beq.to_comp.comp hr (Computable.const 2))
              (primrec₂_propFormulaAnd.to_comp.comp hq1 hq2)
              (primrec₂_propFormulaOr.to_comp.comp hq1 hq2)).of_eq fun p ↦ ?_
    dsimp only [step]
    by_cases h0 : p.2.length = 0; · simp [h0]
    by_cases h1 : p.2.length = 1; · simp [h1]
    by_cases hr0 : (p.2.length - 2) % 4 = 0; · simp [h0, h1, hr0]
    by_cases hr1 : (p.2.length - 2) % 4 = 1; · simp [h0, h1, hr1]
    by_cases hr2 : (p.2.length - 2) % 4 = 2 <;> simp [h0, h1, hr0, hr1, hr2]
  let step2 : α → ℕ × List (PropFormula ℕ) → List (PropFormula ℕ) := fun a q ↦ q.2 ++ [step a q.2]
  have hstep2 : Computable₂ step2 :=
    .mk <| Primrec.list_concat.to_comp.comp (Computable.snd.comp Computable.snd)
      (hstep.comp Computable.fst (Computable.snd.comp Computable.snd))
  let H : α → ℕ → List (PropFormula ℕ) := fun a n ↦ Nat.rec [] (fun y IH ↦ step2 a (y, IH)) n
  have hH : Computable₂ H :=
    .mk <| Computable.nat_rec Computable.snd (Computable.const ([] : List (PropFormula ℕ)))
      (hstep2.comp (Computable.fst.comp Computable.fst) Computable.snd)
  have hH_zero : ∀ a, H a 0 = [] := fun _ ↦ rfl
  have hH_succ : ∀ a n, H a (n + 1) = H a n ++ [step a (H a n)] := fun _ _ ↦ rfl
  have hofNat_enc : ∀ φ : PropFormula ℕ, ofNat (PropFormula ℕ) (encodePropFormula φ) = φ :=
    ofNatPropFormula_encodePropFormula
  have henc_ofNat : ∀ m : ℕ, encodePropFormula (ofNat (PropFormula ℕ) m) = m :=
    encodePropFormula_ofNatPropFormula
  have hH_eq : ∀ a n, H a n =
      (List.range n).map fun m ↦ PropFormula.substFormula (σ a) (ofNat (PropFormula ℕ) m) :=
    fun a n ↦ by
    induction n with
    | zero => rw [hH_zero, List.range_zero, List.map_nil]
    | succ n ih =>
      rw [hH_succ, ih, List.range_succ, List.map_append, List.map_singleton,
        List.append_cancel_left_eq, List.singleton_inj]
      rcases n with - | - | k
      · have h0 : ofNat (PropFormula ℕ) 0 = .top := by
          rw [← encodePropFormula_top]; exact hofNat_enc .top
        rw [h0]; simp [step]
      · have h1 : ofNat (PropFormula ℕ) 1 = .bot := by
          rw [← encodePropFormula_bot]; exact hofNat_enc .bot
        rw [h1]; simp [step]
      · have hq : k / 4 < k + 2 := by omega
        have hq1 : (k / 4).unpair.1 < k + 2 := (Nat.unpair_left_le _).trans_lt hq
        have hq2 : (k / 4).unpair.2 < k + 2 := (Nat.unpair_right_le _).trans_lt hq
        rw [show k + 1 + 1 = k + 2 from rfl]
        rcases (by omega : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3) with h | h | h | h
        · have hk2 : ofNat (PropFormula ℕ) (k + 2) = .var (k / 4) := by
            rw [show k + 2 = encodePropFormula (.var (k / 4)) from by simp; omega]
            exact hofNat_enc _
          rw [hk2]; simp [step, h]
        · have hk2 : ofNat (PropFormula ℕ) (k + 2) = .neg (ofNat (PropFormula ℕ) (k / 4)) := by
            rw [show k + 2 = encodePropFormula (.neg (ofNat (PropFormula ℕ) (k / 4))) from by
              simp [henc_ofNat]; omega]
            exact hofNat_enc _
          rw [hk2]; simp [step, h, List.getD_eq_getElem?_getD, hq]
        · have hk2 : ofNat (PropFormula ℕ) (k + 2) =
              .and (ofNat (PropFormula ℕ) (k / 4).unpair.1)
                (ofNat (PropFormula ℕ) (k / 4).unpair.2) := by
            rw [show k + 2 = encodePropFormula (.and (ofNat (PropFormula ℕ) (k / 4).unpair.1)
              (ofNat (PropFormula ℕ) (k / 4).unpair.2)) from by
              simp [henc_ofNat, Nat.pair_unpair]; omega]
            exact hofNat_enc _
          rw [hk2]; simp [step, h, List.getD_eq_getElem?_getD, hq1, hq2]
        · have hk2 : ofNat (PropFormula ℕ) (k + 2) =
              .or (ofNat (PropFormula ℕ) (k / 4).unpair.1)
                (ofNat (PropFormula ℕ) (k / 4).unpair.2) := by
            rw [show k + 2 = encodePropFormula (.or (ofNat (PropFormula ℕ) (k / 4).unpair.1)
              (ofNat (PropFormula ℕ) (k / 4).unpair.2)) from by
              simp [henc_ofNat, Nat.pair_unpair]; omega]
            exact hofNat_enc _
          rw [hk2]; simp [step, h, List.getD_eq_getElem?_getD, hq1, hq2]
  refine ((Primrec.list_getD (PropFormula.top : PropFormula ℕ)).to_comp.comp
    (hH.comp Computable.id (Primrec.succ.to_comp.comp (Computable.encode.comp hf)))
    (Computable.encode.comp hf)).of_eq fun a ↦ ?_
  change (H a (encode (f a) + 1)).getD (encode (f a)) PropFormula.top =
    PropFormula.substFormula (σ a) (f a)
  rw [hH_eq a (encode (f a) + 1), List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (Nat.lt_succ_self _)]; simp

/-! ### Truth-table synthesis from bounded-prefix Boolean functionals -/

section TruthTableSynthesis

/-- Conjunction of signed propositional literals `(if w[i] then var i else neg (var i))` over
`i < M`. -/
def wordConjunction (M : ℕ) (w : List Bool) : PropFormula ℕ :=
  conjList ((List.range M).map fun i ↦ if w.getD i false then .var i else .neg (.var i))

/-- Synthesize a propositional formula over variables `< M` whose truth table on prefixes of
length `M` equals `g : List Bool → Bool`. -/
@[expose] def truthTableFormula (M : ℕ) (g : List Bool → Bool) : PropFormula ℕ :=
  disjList (((wordsOfLength M).filter (fun w ↦ g w = true)).map (wordConjunction M))

/-- Definitional unfolding of `PaperLib.Computability.truthTableFormula`. -/
lemma truthTableFormula_def (M : ℕ) (g : List Bool → Bool) :
    truthTableFormula M g =
      disjList (((wordsOfLength M).filter (fun w ↦ g w = true)).map (wordConjunction M)) := rfl

private lemma vars_conjList_subset (L : List (PropFormula ℕ)) (M : ℕ)
    (hL : ∀ φ ∈ L, ∀ v ∈ PropFormula.vars φ, v < M) :
    ∀ v ∈ PropFormula.vars (conjList L), v < M := by
  induction L with
  | nil => simp
  | cons φ tl ih =>
    intro v hv; simp only [conjList_cons, PropFormula.vars_and, Finset.mem_union] at hv
    exact hv.elim (hL φ List.mem_cons_self v)
      (ih (fun ψ hψ ↦ hL ψ (List.mem_cons_of_mem φ hψ)) v)

private lemma vars_disjList_subset (L : List (PropFormula ℕ)) (M : ℕ)
    (hL : ∀ φ ∈ L, ∀ v ∈ PropFormula.vars φ, v < M) :
    ∀ v ∈ PropFormula.vars (disjList L), v < M := by
  induction L with
  | nil => simp
  | cons φ tl ih =>
    intro v hv; simp only [disjList_cons, PropFormula.vars_or, Finset.mem_union] at hv
    exact hv.elim (hL φ List.mem_cons_self v)
      (ih (fun ψ hψ ↦ hL ψ (List.mem_cons_of_mem φ hψ)) v)

/-- Every propositional variable occurring in `truthTableFormula M g` lies strictly below `M`. -/
theorem vars_truthTableFormula_subset (M : ℕ) (g : List Bool → Bool) :
    ∀ v ∈ PropFormula.vars (truthTableFormula M g), v < M := by
  refine vars_disjList_subset _ M fun φ hφ ↦ ?_
  rw [List.mem_map] at hφ; rcases hφ with ⟨w, -, rfl⟩
  refine vars_conjList_subset _ M fun ψ hψ ↦ ?_
  rw [List.mem_map] at hψ; rcases hψ with ⟨i, hi, rfl⟩
  rw [List.mem_range] at hi; split_ifs <;> simp [hi]

/-- Every synthesized formula `truthTableFormula M g` belongs to `PropFormula.IsBTT M`. -/
theorem isBTT_truthTableFormula (M : ℕ) (g : List Bool → Bool) :
    PropFormula.IsBTT M (truthTableFormula M g) := by
  rw [PropFormula.isBTT_iff]
  calc
    (PropFormula.vars (truthTableFormula M g)).card
      ≤ (Finset.range M).card := Finset.card_le_card fun v hv ↦
          Finset.mem_range.2 (vars_truthTableFormula_subset M g v hv)
    _ = M := Finset.card_range M

private lemma eval_wordConjunction_eq_true_iff {M : ℕ} {w : List Bool} (hw : w.length = M)
    (X : ℕ → Bool) :
    eval X (wordConjunction M w) = true ↔ w = prefixWord X M := by
  rw [wordConjunction, eval_conjList_eq_true_iff]
  constructor
  · intro h; refine List.ext_getElem (by simp [hw]) fun i hi₁ hi₂ ↦ ?_
    have hiM : i < M := by simpa [hw] using hi₁
    have hφ := h _ (List.mem_map.2 ⟨i, List.mem_range.2 hiM, rfl⟩)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₁, Option.getD_some] at hφ
    cases hwi : w[i] <;> simp_all
  · rintro rfl φ hφ; rw [List.mem_map] at hφ; rcases hφ with ⟨i, hi, rfl⟩
    rw [List.mem_range] at hi; rw [getD_prefixWord X hi]; cases hXi : X i <;> simp [hXi]

/-- Semantic adequacy of `truthTableFormula`: evaluating `truthTableFormula M g` under `X`
produces `g (prefixWord X M)`. -/
@[simp] theorem eval_truthTableFormula (M : ℕ) (g : List Bool → Bool) (X : ℕ → Bool) :
    eval X (truthTableFormula M g) = g (prefixWord X M) := by
  refine Bool.eq_iff_iff.2 ?_
  rw [truthTableFormula, eval_disjList_eq_true_iff]
  simp only [List.mem_map, List.mem_filter, mem_wordsOfLength]
  constructor
  · rintro ⟨_, ⟨w, ⟨hw, hgw⟩, rfl⟩, heval⟩
    obtain rfl := (eval_wordConjunction_eq_true_iff hw X).1 heval; exact hgw
  · intro hg
    exact ⟨wordConjunction M (prefixWord X M),
      ⟨prefixWord X M, ⟨length_prefixWord X M, hg⟩, rfl⟩,
      (eval_wordConjunction_eq_true_iff (length_prefixWord X M) X).2 rfl⟩

private def truthTableFormulaOfList (M : ℕ) (ws : List (List Bool)) : PropFormula ℕ :=
  disjList (ws.map (wordConjunction M))

private lemma primrec₂_wordConjunction : Primrec₂ wordConjunction := by
  have hconj : Primrec (conjList : List (PropFormula ℕ) → PropFormula ℕ) :=
    (Primrec.list_foldr Primrec.id (Primrec.const (PropFormula.top : PropFormula ℕ))
      (primrec₂_propFormulaAnd.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun L ↦ by
      dsimp only [id_eq]; induction L <;> simp [*]
  have hlit : Primrec₂ fun (w : List Bool) (i : ℕ) ↦
      if w.getD i false then PropFormula.var i else .neg (.var i) :=
    .mk <| Primrec.ite
      (Primrec.eq.comp
        ((Primrec.list_getD false).comp Primrec.fst Primrec.snd) (Primrec.const true))
      (primrec_propFormulaVar.comp Primrec.snd)
      (primrec_propFormulaNeg.comp (primrec_propFormulaVar.comp Primrec.snd))
  exact hconj.comp <| Primrec.list_map (Primrec.list_range.comp Primrec.fst)
    (hlit.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂

private lemma primrec₂_truthTableFormulaOfList : Primrec₂ truthTableFormulaOfList := by
  have hdisj : Primrec (disjList : List (PropFormula ℕ) → PropFormula ℕ) :=
    (Primrec.list_foldr Primrec.id (Primrec.const (PropFormula.bot : PropFormula ℕ))
      (primrec₂_propFormulaOr.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun L ↦ by
      dsimp only [id_eq]; induction L <;> simp [*]
  exact hdisj.comp <| Primrec.list_map Primrec.snd
    (primrec₂_wordConjunction.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂

/-- Primitive recursive truth-table synthesis: if `M : α → ℕ` and `g : α → List Bool → Bool` are
primitive recursive, then `fun a ↦ truthTableFormula (M a) (g a)` is primitive recursive. -/
theorem primrec_truthTableFormula {α : Type*} [Primcodable α]
    {M : α → ℕ} {g : α → List Bool → Bool} (hM : Primrec M) (hg : Primrec₂ g) :
    Primrec fun a ↦ truthTableFormula (M a) (g a) := by
  have hrel : PrimrecRel fun (w : List Bool) (a : α) ↦ g a w = true :=
    Primrec.eq.comp (hg.comp Primrec.snd Primrec.fst) (Primrec.const true)
  exact (primrec₂_truthTableFormulaOfList.comp hM
    (hrel.listFilter.comp (primrec_wordsOfLength.comp hM) Primrec.id)).of_eq fun _ ↦ rfl

/-- Computable truth-table synthesis: if `M : α → ℕ` and `g : α → List Bool → Bool` are
computable, then `fun a ↦ truthTableFormula (M a) (g a)` is computable. -/
theorem computable_truthTableFormula {α : Type*} [Primcodable α]
    {M : α → ℕ} {g : α → List Bool → Bool} (hM : Computable M) (hg : Computable₂ g) :
    Computable fun a ↦ truthTableFormula (M a) (g a) :=
  primrec₂_truthTableFormulaOfList.to_comp.comp hM
    (computable_list_filter (primrec_wordsOfLength.to_comp.comp hM) hg)

end TruthTableSynthesis

/-! ### Sequence reducibilities (`A B : ℕ → Bool`) and Degtev's hierarchy -/

section SequenceReducibilities

/-- Pointwise Boolean complement `complSeq A n = !(A n)` of a binary sequence `A : ℕ → Bool`. -/
@[expose] def complSeq (A : ℕ → Bool) : ℕ → Bool := fun n ↦ !(A n)
/-- Definitional unfolding of `PaperLib.Computability.complSeq`. -/
lemma complSeq_def (A : ℕ → Bool) (n : ℕ) : complSeq A n = !(A n) := rfl
/-- Involution law `complSeq (complSeq A) = A`. -/
@[simp, grind =] theorem complSeq_complSeq (A : ℕ → Bool) : complSeq (complSeq A) = A := by
  ext n; simp [complSeq]
/-- `complSeq` preserves primitive recursiveness. -/
theorem primrec_complSeq {A : ℕ → Bool} (hA : Primrec A) : Primrec (complSeq A) :=
  Primrec.not.comp hA
/-- `complSeq` preserves computability. -/
theorem computable_complSeq {A : ℕ → Bool} (hA : Computable A) : Computable (complSeq A) :=
  Primrec.not.to_comp.comp hA

/-- One-one reducibility `A ≤₁ B` on binary sequences `A B : ℕ → Bool`. -/
@[expose] def OneOneSeqReducible (A B : ℕ → Bool) : Prop :=
  ∃ f : ℕ → ℕ, Computable f ∧ Function.Injective f ∧ ∀ n, A n = B (f n)
/-- Many-one reducibility `A ≤_m B` on binary sequences `A B : ℕ → Bool`. -/
@[expose] def ManyOneSeqReducible (A B : ℕ → Bool) : Prop :=
  ∃ f : ℕ → ℕ, Computable f ∧ ∀ n, A n = B (f n)
/-- Parametric formula reducibility `A ≤_P B` on binary sequences via formulas in class `P`. -/
@[expose] def FormulaSeqReducible (P : PropFormula ℕ → Prop) (A B : ℕ → Bool) : Prop :=
  ∃ f : ℕ → PropFormula ℕ, Computable f ∧ (∀ n, P (f n)) ∧ ∀ n, A n = eval B (f n)
/-- Conjunctive truth-table reducibility `A ≤_c B` on binary sequences. -/
@[expose] def ConjunctiveSeqReducible (A B : ℕ → Bool) : Prop :=
  FormulaSeqReducible PropFormula.IsConjunctive A B
/-- Disjunctive truth-table reducibility `A ≤_d B` on binary sequences. -/
@[expose] def DisjunctiveSeqReducible (A B : ℕ → Bool) : Prop :=
  FormulaSeqReducible PropFormula.IsDisjunctive A B
/-- Positive truth-table reducibility `A ≤_p B` on binary sequences. -/
@[expose] def PositiveSeqReducible (A B : ℕ → Bool) : Prop :=
  FormulaSeqReducible PropFormula.IsPositive A B
/-- Linear (parity) truth-table reducibility `A ≤_ℓ B` on binary sequences. -/
@[expose] def LinearSeqReducible (A B : ℕ → Bool) : Prop :=
  FormulaSeqReducible PropFormula.IsLinear A B
/-- Bounded truth-table reducibility of norm `≤ k` (`A ≤_{btt(k)} B`) on binary sequences. -/
@[expose] def BTTKSeqReducible (k : ℕ) (A B : ℕ → Bool) : Prop :=
  FormulaSeqReducible (PropFormula.IsBTT k) A B
/-- Bounded truth-table reducibility `A ≤_{btt} B` on binary sequences. -/
@[expose] def BoundedTTSeqReducible (A B : ℕ → Bool) : Prop :=
  ∃ k : ℕ, BTTKSeqReducible k A B
/-- Truth-table reducibility `A ≤_{tt} B` on binary sequences. -/
@[expose] def TTSeqReducible (A B : ℕ → Bool) : Prop :=
  FormulaSeqReducible (fun _ ↦ True) A B
/-- Weak truth-table reducibility `A ≤_{wtt} B` on binary sequences via a single-oracle program
and a computable use bound `b : ℕ → ℕ`. -/
@[expose] def WTTSeqReducible (A B : ℕ → Bool) : Prop :=
  ∃ (c : Code) (b : ℕ → ℕ), Computable b ∧
    ∀ n : ℕ, Code.eval (seqOracle B) c n = Part.some (bif A n then 1 else 0) ∧
      ∀ u ∈ PaperLib.Oracle.Single.Code.evalUse (seqOracle B) c n, u ≤ b n
/-- Turing reducibility `A ≤_T B` on binary sequences via `seqOracle`. -/
@[expose] def TuringSeqReducible (A B : ℕ → Bool) : Prop :=
  seqOracle A ≤ᵀ seqOracle B

/-- Definitional unfolding of `OneOneSeqReducible`. -/
lemma oneOneSeqReducible_def (A B : ℕ → Bool) :
    OneOneSeqReducible A B =
      ∃ f : ℕ → ℕ, Computable f ∧ Function.Injective f ∧ ∀ n, A n = B (f n) := rfl
/-- Definitional unfolding of `ManyOneSeqReducible`. -/
lemma manyOneSeqReducible_def (A B : ℕ → Bool) :
    ManyOneSeqReducible A B = ∃ f : ℕ → ℕ, Computable f ∧ ∀ n, A n = B (f n) := rfl
/-- Definitional unfolding of `FormulaSeqReducible`. -/
lemma formulaSeqReducible_def (P : PropFormula ℕ → Prop) (A B : ℕ → Bool) :
    FormulaSeqReducible P A B =
      ∃ f : ℕ → PropFormula ℕ, Computable f ∧ (∀ n, P (f n)) ∧ ∀ n, A n = eval B (f n) := rfl
/-- Definitional unfolding of `ConjunctiveSeqReducible`. -/
lemma conjunctiveSeqReducible_def (A B : ℕ → Bool) :
    ConjunctiveSeqReducible A B = FormulaSeqReducible PropFormula.IsConjunctive A B := rfl
/-- Definitional unfolding of `DisjunctiveSeqReducible`. -/
lemma disjunctiveSeqReducible_def (A B : ℕ → Bool) :
    DisjunctiveSeqReducible A B = FormulaSeqReducible PropFormula.IsDisjunctive A B := rfl
/-- Definitional unfolding of `PositiveSeqReducible`. -/
lemma positiveSeqReducible_def (A B : ℕ → Bool) :
    PositiveSeqReducible A B = FormulaSeqReducible PropFormula.IsPositive A B := rfl
/-- Definitional unfolding of `LinearSeqReducible`. -/
lemma linearSeqReducible_def (A B : ℕ → Bool) :
    LinearSeqReducible A B = FormulaSeqReducible PropFormula.IsLinear A B := rfl
/-- Definitional unfolding of `BTTKSeqReducible`. -/
lemma bttkSeqReducible_def (k : ℕ) (A B : ℕ → Bool) :
    BTTKSeqReducible k A B = FormulaSeqReducible (PropFormula.IsBTT k) A B := rfl
/-- Definitional unfolding of `BoundedTTSeqReducible`. -/
lemma boundedTTSeqReducible_def (A B : ℕ → Bool) :
    BoundedTTSeqReducible A B = ∃ k : ℕ, BTTKSeqReducible k A B := rfl
/-- Definitional unfolding of `TTSeqReducible`. -/
lemma ttSeqReducible_def (A B : ℕ → Bool) :
    TTSeqReducible A B = FormulaSeqReducible (fun _ ↦ True) A B := rfl
/-- Definitional unfolding of `WTTSeqReducible`. -/
lemma wttSeqReducible_def (A B : ℕ → Bool) :
    WTTSeqReducible A B =
      ∃ (c : Code) (b : ℕ → ℕ), Computable b ∧
        ∀ n : ℕ, Code.eval (seqOracle B) c n = Part.some (bif A n then 1 else 0) ∧
          ∀ u ∈ PaperLib.Oracle.Single.Code.evalUse (seqOracle B) c n, u ≤ b n := rfl
/-- Definitional unfolding of `TuringSeqReducible`. -/
lemma turingSeqReducible_def (A B : ℕ → Bool) :
    TuringSeqReducible A B = (seqOracle A ≤ᵀ seqOracle B) := rfl

/-- Unfolding equivalence for `OneOneSeqReducible`. -/
@[grind =] theorem oneOneSeqReducible_iff {A B : ℕ → Bool} :
    OneOneSeqReducible A B ↔
      ∃ f : ℕ → ℕ, Computable f ∧ Function.Injective f ∧ ∀ n, A n = B (f n) := Iff.rfl
/-- Unfolding equivalence for `ManyOneSeqReducible`. -/
@[grind =] theorem manyOneSeqReducible_iff {A B : ℕ → Bool} :
    ManyOneSeqReducible A B ↔ ∃ f : ℕ → ℕ, Computable f ∧ ∀ n, A n = B (f n) := Iff.rfl
/-- Unfolding equivalence for `FormulaSeqReducible`. -/
@[grind =] theorem formulaSeqReducible_iff {P : PropFormula ℕ → Prop} {A B : ℕ → Bool} :
    FormulaSeqReducible P A B ↔
      ∃ f : ℕ → PropFormula ℕ, Computable f ∧ (∀ n, P (f n)) ∧ ∀ n, A n = eval B (f n) :=
  Iff.rfl
/-- Unfolding equivalence for `ConjunctiveSeqReducible`. -/
@[simp, grind =] theorem conjunctiveSeqReducible_iff {A B : ℕ → Bool} :
    ConjunctiveSeqReducible A B ↔ FormulaSeqReducible PropFormula.IsConjunctive A B := Iff.rfl
/-- Unfolding equivalence for `DisjunctiveSeqReducible`. -/
@[simp, grind =] theorem disjunctiveSeqReducible_iff {A B : ℕ → Bool} :
    DisjunctiveSeqReducible A B ↔ FormulaSeqReducible PropFormula.IsDisjunctive A B := Iff.rfl
/-- Unfolding equivalence for `PositiveSeqReducible`. -/
@[simp, grind =] theorem positiveSeqReducible_iff {A B : ℕ → Bool} :
    PositiveSeqReducible A B ↔ FormulaSeqReducible PropFormula.IsPositive A B := Iff.rfl
/-- Unfolding equivalence for `LinearSeqReducible`. -/
@[simp, grind =] theorem linearSeqReducible_iff {A B : ℕ → Bool} :
    LinearSeqReducible A B ↔ FormulaSeqReducible PropFormula.IsLinear A B := Iff.rfl
/-- Unfolding equivalence for `BTTKSeqReducible`. -/
@[simp, grind =] theorem bttkSeqReducible_iff {k : ℕ} {A B : ℕ → Bool} :
    BTTKSeqReducible k A B ↔ FormulaSeqReducible (PropFormula.IsBTT k) A B := Iff.rfl
/-- Unfolding equivalence for `BoundedTTSeqReducible`. -/
@[grind =] theorem boundedTTSeqReducible_iff {A B : ℕ → Bool} :
    BoundedTTSeqReducible A B ↔ ∃ k : ℕ, BTTKSeqReducible k A B := Iff.rfl
/-- Unfolding equivalence for `TTSeqReducible`. -/
@[simp, grind =] theorem ttSeqReducible_iff {A B : ℕ → Bool} :
    TTSeqReducible A B ↔ FormulaSeqReducible (fun _ ↦ True) A B := Iff.rfl
/-- Unfolding equivalence for `WTTSeqReducible`. -/
@[grind =] theorem wttSeqReducible_iff {A B : ℕ → Bool} :
    WTTSeqReducible A B ↔
      ∃ (c : Code) (b : ℕ → ℕ), Computable b ∧
        ∀ n : ℕ, Code.eval (seqOracle B) c n = Part.some (bif A n then 1 else 0) ∧
          ∀ u ∈ PaperLib.Oracle.Single.Code.evalUse (seqOracle B) c n, u ≤ b n := Iff.rfl
/-- Unfolding equivalence for `TuringSeqReducible`. -/
@[simp, grind =] theorem turingSeqReducible_iff {A B : ℕ → Bool} :
    TuringSeqReducible A B ↔ seqOracle A ≤ᵀ seqOracle B := Iff.rfl

/-- Bridge from `OneOneSeqReducible` to Mathlib's `OneOneReducible`. -/
theorem oneOneSeqReducible_iff_oneOneReducible {A B : ℕ → Bool} :
    OneOneSeqReducible A B ↔ (fun n ↦ A n = true) ≤₁ (fun n ↦ B n = true) :=
  exists_congr fun f ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall_congr' fun n ↦ by cases hA : A n <;> cases hB : B (f n) <;> simp [hA, hB]

/-- Bridge from `ManyOneSeqReducible` to Mathlib's `ManyOneReducible`. -/
theorem manyOneSeqReducible_iff_manyOneReducible {A B : ℕ → Bool} :
    ManyOneSeqReducible A B ↔ (fun n ↦ A n = true) ≤₀ (fun n ↦ B n = true) :=
  exists_congr fun f ↦ and_congr_right fun _ ↦
    forall_congr' fun n ↦ by cases hA : A n <;> cases hB : B (f n) <;> simp [hA, hB]

/-- Bridge from `TuringSeqReducible` to `Set.oracle` Turing reducibility via `seqToSet`. -/
theorem turingSeqReducible_iff_turingReducible {A B : ℕ → Bool} :
    TuringSeqReducible A B ↔ (seqToSet A).oracle ≤ᵀ (seqToSet B).oracle := by
  rw [turingSeqReducible_iff, seqOracle_def A, seqOracle_def B]

/-! #### Preorders, bounded composition, and complement dualities -/

/-- Monotonicity of `FormulaSeqReducible` with respect to formula predicates. -/
theorem FormulaSeqReducible.mono {P Q : PropFormula ℕ → Prop} (hPQ : ∀ φ, P φ → Q φ)
    {A B : ℕ → Bool} (h : FormulaSeqReducible P A B) : FormulaSeqReducible Q A B :=
  let ⟨f, hf, hP, hev⟩ := h; ⟨f, hf, fun n ↦ hPQ (f n) (hP n), hev⟩

/-- Reflexivity of `FormulaSeqReducible` whenever `P` contains all atomic variables `.var v`. -/
theorem FormulaSeqReducible.refl {P : PropFormula ℕ → Prop} (hvar : ∀ v, P (.var v))
    (A : ℕ → Bool) : FormulaSeqReducible P A A :=
  ⟨PropFormula.var, primrec_propFormulaVar.to_comp, hvar, fun _ ↦ rfl⟩

/-- Transitivity of `FormulaSeqReducible` whenever `P` is closed under substitution. -/
theorem FormulaSeqReducible.trans {P : PropFormula ℕ → Prop}
    (hsubst : ∀ φ σ, P φ → (∀ v, P (σ v)) → P (PropFormula.substFormula σ φ))
    {A B C : ℕ → Bool} (hAB : FormulaSeqReducible P A B) (hBC : FormulaSeqReducible P B C) :
    FormulaSeqReducible P A C := by
  rcases hAB with ⟨f, hf, hPf, hevAB⟩; rcases hBC with ⟨g, hg, hPg, hevBC⟩
  refine ⟨fun n ↦ PropFormula.substFormula g (f n),
    computable_propFormulaSubstFormula hf (hg.comp Computable.snd).to₂,
    fun n ↦ hsubst (f n) g (hPf n) hPg, fun n ↦ ?_⟩
  rw [eval_substFormula, hevAB n]; exact eval_eq_of_eqOn_vars fun v _ ↦ hevBC v

/-- Reflexivity of `OneOneSeqReducible`. -/
@[refl] theorem OneOneSeqReducible.refl (A : ℕ → Bool) : OneOneSeqReducible A A :=
  ⟨id, Computable.id, Function.injective_id, fun _ ↦ rfl⟩
/-- Transitivity of `OneOneSeqReducible`. -/
@[trans] theorem OneOneSeqReducible.trans {A B C : ℕ → Bool}
    (hAB : OneOneSeqReducible A B) (hBC : OneOneSeqReducible B C) : OneOneSeqReducible A C :=
  let ⟨f, hf, hfinj, hevAB⟩ := hAB; let ⟨g, hg, hginj, hevBC⟩ := hBC
  ⟨g ∘ f, hg.comp hf, hginj.comp hfinj, fun n ↦ (hevAB n).trans (hevBC (f n))⟩

/-- Reflexivity of `ManyOneSeqReducible`. -/
@[refl] theorem ManyOneSeqReducible.refl (A : ℕ → Bool) : ManyOneSeqReducible A A :=
  ⟨id, Computable.id, fun _ ↦ rfl⟩
/-- Transitivity of `ManyOneSeqReducible`. -/
@[trans] theorem ManyOneSeqReducible.trans {A B C : ℕ → Bool}
    (hAB : ManyOneSeqReducible A B) (hBC : ManyOneSeqReducible B C) : ManyOneSeqReducible A C :=
  let ⟨f, hf, hevAB⟩ := hAB; let ⟨g, hg, hevBC⟩ := hBC
  ⟨g ∘ f, hg.comp hf, fun n ↦ (hevAB n).trans (hevBC (f n))⟩

/-- Reflexivity of `ConjunctiveSeqReducible`. -/
@[refl] theorem ConjunctiveSeqReducible.refl (A : ℕ → Bool) : ConjunctiveSeqReducible A A :=
  FormulaSeqReducible.refl PropFormula.isConjunctive_var A
/-- Transitivity of `ConjunctiveSeqReducible`. -/
@[trans] theorem ConjunctiveSeqReducible.trans {A B C : ℕ → Bool}
    (hAB : ConjunctiveSeqReducible A B) (hBC : ConjunctiveSeqReducible B C) :
    ConjunctiveSeqReducible A C :=
  FormulaSeqReducible.trans (fun _ _ hφ hσ ↦ hφ.substFormula hσ) hAB hBC

/-- Reflexivity of `DisjunctiveSeqReducible`. -/
@[refl] theorem DisjunctiveSeqReducible.refl (A : ℕ → Bool) : DisjunctiveSeqReducible A A :=
  FormulaSeqReducible.refl PropFormula.isDisjunctive_var A
/-- Transitivity of `DisjunctiveSeqReducible`. -/
@[trans] theorem DisjunctiveSeqReducible.trans {A B C : ℕ → Bool}
    (hAB : DisjunctiveSeqReducible A B) (hBC : DisjunctiveSeqReducible B C) :
    DisjunctiveSeqReducible A C :=
  FormulaSeqReducible.trans (fun _ _ hφ hσ ↦ hφ.substFormula hσ) hAB hBC

/-- Reflexivity of `PositiveSeqReducible`. -/
@[refl] theorem PositiveSeqReducible.refl (A : ℕ → Bool) : PositiveSeqReducible A A :=
  FormulaSeqReducible.refl PropFormula.isPositive_var A
/-- Transitivity of `PositiveSeqReducible`. -/
@[trans] theorem PositiveSeqReducible.trans {A B C : ℕ → Bool}
    (hAB : PositiveSeqReducible A B) (hBC : PositiveSeqReducible B C) :
    PositiveSeqReducible A C :=
  FormulaSeqReducible.trans (fun _ _ hφ hσ ↦ hφ.substFormula hσ) hAB hBC

/-- Reflexivity of `LinearSeqReducible`. -/
@[refl] theorem LinearSeqReducible.refl (A : ℕ → Bool) : LinearSeqReducible A A :=
  FormulaSeqReducible.refl (fun v ↦ (PropFormula.isManyOne_iff.2 ⟨v, rfl⟩).isLinear) A
/-- Transitivity of `LinearSeqReducible`. -/
@[trans] theorem LinearSeqReducible.trans {A B C : ℕ → Bool}
    (hAB : LinearSeqReducible A B) (hBC : LinearSeqReducible B C) : LinearSeqReducible A C :=
  FormulaSeqReducible.trans (fun _ _ hφ hσ ↦ hφ.substFormula hσ) hAB hBC

/-- Norm monotonicity for `BTTKSeqReducible`. -/
theorem BTTKSeqReducible.mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {A B : ℕ → Bool}
    (h : BTTKSeqReducible k₁ A B) : BTTKSeqReducible k₂ A B :=
  FormulaSeqReducible.mono (fun _ hφ ↦ hφ.mono hk) h

/-- Reflexivity of `BTTKSeqReducible k` for every `k ≥ 1`. -/
theorem BTTKSeqReducible.refl {k : ℕ} (hk : 1 ≤ k) (A : ℕ → Bool) :
    BTTKSeqReducible k A A :=
  FormulaSeqReducible.refl (fun v ↦ by simp [PropFormula.isBTT_iff, hk]) A

/-- Multiplicative composition law for `BTTKSeqReducible`: `A ≤_{btt(k₁)} B` and
`B ≤_{btt(k₂)} C` imply `A ≤_{btt(k₁ * k₂)} C`. -/
theorem BTTKSeqReducible.trans {k₁ k₂ : ℕ} {A B C : ℕ → Bool}
    (hAB : BTTKSeqReducible k₁ A B) (hBC : BTTKSeqReducible k₂ B C) :
    BTTKSeqReducible (k₁ * k₂) A C := by
  rcases hAB with ⟨f, hf, hPf, hevAB⟩; rcases hBC with ⟨g, hg, hPg, hevBC⟩
  refine ⟨fun n ↦ PropFormula.substFormula g (f n),
    computable_propFormulaSubstFormula hf (hg.comp Computable.snd).to₂,
    fun n ↦ (hPf n).substFormula fun v _ ↦ hPg v, fun n ↦ ?_⟩
  rw [eval_substFormula, hevAB n]; exact eval_eq_of_eqOn_vars fun v _ ↦ hevBC v

/-- Reflexivity of `BoundedTTSeqReducible`. -/
@[refl] theorem BoundedTTSeqReducible.refl (A : ℕ → Bool) : BoundedTTSeqReducible A A :=
  ⟨1, BTTKSeqReducible.refl le_rfl A⟩
/-- Transitivity of `BoundedTTSeqReducible`. -/
@[trans] theorem BoundedTTSeqReducible.trans {A B C : ℕ → Bool}
    (hAB : BoundedTTSeqReducible A B) (hBC : BoundedTTSeqReducible B C) :
    BoundedTTSeqReducible A C :=
  let ⟨_, h₁⟩ := hAB; let ⟨_, h₂⟩ := hBC; ⟨_, h₁.trans h₂⟩

/-- Reflexivity of `TTSeqReducible`. -/
@[refl] theorem TTSeqReducible.refl (A : ℕ → Bool) : TTSeqReducible A A :=
  FormulaSeqReducible.refl (fun _ ↦ trivial) A
/-- Transitivity of `TTSeqReducible`. -/
@[trans] theorem TTSeqReducible.trans {A B C : ℕ → Bool}
    (hAB : TTSeqReducible A B) (hBC : TTSeqReducible B C) : TTSeqReducible A C :=
  FormulaSeqReducible.trans (fun _ _ _ _ ↦ trivial) hAB hBC

private lemma seqOracle_eq_coe (B : ℕ → Bool) :
    seqOracle B = ((fun n ↦ bif B n then (1 : ℕ) else 0 : ℕ → ℕ) : ℕ →. ℕ) := by
  funext n; rw [seqOracle_apply]; cases h : B n <;> simp [h]

private lemma wtt_code_trans {O₂ O₃ : ℕ →. ℕ} {c₁ c₂ : Code} {b₁ b₂ : ℕ → ℕ}
    (hb₁ : Computable b₁) (hb₂ : Computable b₂)
    (hc₂_eval : Code.eval O₃ c₂ = O₂)
    (hc₂_use : ∀ z y, y ∈ O₂ z →
      ∃ u ∈ PaperLib.Oracle.Single.Code.evalUse O₃ c₂ z, u ≤ b₂ z) :
    ∃ b : ℕ → ℕ, Computable b ∧
      Code.eval O₃ (PaperLib.Oracle.Single.Code.substOracle c₁ c₂) = Code.eval O₂ c₁ ∧
      ∀ n y u, y ∈ Code.eval O₂ c₁ n → u ∈ PaperLib.Oracle.Single.Code.evalUse O₂ c₁ n →
        u ≤ b₁ n →
        ∃ u' ∈ PaperLib.Oracle.Single.Code.evalUse O₃
          (PaperLib.Oracle.Single.Code.substOracle c₁ c₂) n, u' ≤ b n := by
  let step : Unit → ℕ × List ℕ → List ℕ := fun _ q ↦ q.2 ++ [b₂ q.1]
  have hstep : Computable₂ step :=
    .mk <| Primrec.list_concat.to_comp.comp (Computable.snd.comp Computable.snd)
      (hb₂.comp (Computable.fst.comp Computable.snd))
  let prefixB₂ : ℕ → List ℕ := fun m ↦ Nat.rec [] (fun i acc ↦ step () (i, acc)) m
  have hprefixB₂ : Computable prefixB₂ :=
    Computable.nat_rec Computable.id (Computable.const ([] : List ℕ))
      (hstep.comp (Computable.const ()) Computable.snd)
  have hprefixB₂_zero : prefixB₂ 0 = [] := rfl
  have hprefixB₂_succ : ∀ m, prefixB₂ (m + 1) = prefixB₂ m ++ [b₂ m] := fun _ ↦ rfl
  have hprefixB₂_eq : ∀ m, prefixB₂ m = (List.range m).map b₂ := fun m ↦ by
    induction m with
    | zero => rw [hprefixB₂_zero, List.range_zero, List.map_nil]
    | succ m ih => rw [hprefixB₂_succ, ih, List.range_succ, List.map_append, List.map_singleton]
  let maxList : List ℕ → ℕ := fun L ↦ L.foldr max 0
  have hmaxList : Primrec maxList :=
    (Primrec.list_foldr Primrec.id (Primrec.const 0)
      (Primrec.nat_max.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun L ↦ by
      induction L with | nil => rfl | cons a l ih => exact congrArg (max a) ih
  let b : ℕ → ℕ := fun n ↦ maxList ((List.range (b₁ n)).map b₂)
  have hb : Computable b :=
    (hmaxList.to_comp.comp (hprefixB₂.comp hb₁)).of_eq fun n ↦ by simp [b, hprefixB₂_eq]
  refine ⟨b, hb, by rw [PaperLib.Oracle.Single.Code.eval_substOracle, hc₂_eval],
    fun n y u hy hu hub ↦ ?_⟩
  obtain ⟨k₁, hk₁⟩ := PaperLib.Oracle.Single.Code.mem_evalHalt_iff.1
    (PaperLib.Oracle.Single.Code.mk_mem_evalHalt_iff.2 ⟨hy, hu⟩)
  have hd : ∀ z < u, ∀ w, PaperLib.Oracle.Single.Code.partAnswers O₂ z = some w →
      ∃ kz rz, Code.evaln (PaperLib.Oracle.Single.Code.partAnswers O₃) kz c₂ z = some rz ∧
        rz.output = w ∧ rz.use ≤ b n := by
    intro z hz w hw
    have hwO₂ : w ∈ O₂ z := PaperLib.Oracle.Single.Code.partAnswers_eq_some_iff.1 hw
    obtain ⟨uz, huz, huzb⟩ := hc₂_use z w hwO₂
    obtain ⟨kz, hkz⟩ := PaperLib.Oracle.Single.Code.mem_evalHalt_iff.1
      (PaperLib.Oracle.Single.Code.mk_mem_evalHalt_iff.2 ⟨hc₂_eval.symm ▸ hwO₂, huz⟩)
    have hle_b : b₂ z ≤ b n := by
      have hmem_map : b₂ z ∈ (List.range (b₁ n)).map b₂ :=
        List.mem_map.2 ⟨z, List.mem_range.2 (lt_of_lt_of_le hz hub), rfl⟩
      dsimp only [b, maxList]
      generalize (List.range (b₁ n)).map b₂ = L at hmem_map ⊢
      induction L with
      | nil => simp at hmem_map
      | cons a l ih =>
        rcases List.mem_cons.1 hmem_map with rfl | hmem_map
        · exact le_max_left _ _
        · exact (ih hmem_map).trans (le_max_right _ _)
    exact ⟨kz, ⟨w, uz⟩, hkz, rfl, huzb.trans hle_b⟩
  obtain ⟨k', r', hr', -, huse'⟩ :=
    PaperLib.Oracle.Single.Code.exists_evaln_substOracle_of_evaln hk₁ hd
  exact ⟨r'.use, PaperLib.Oracle.Single.Code.use_mem_evalUse
    (PaperLib.Oracle.Single.Code.mem_evalHalt_iff.2 ⟨k', hr'⟩), huse'⟩

/-- Reflexivity of `WTTSeqReducible`. -/
@[refl] theorem WTTSeqReducible.refl (A : ℕ → Bool) : WTTSeqReducible A A := by
  refine ⟨.oracle, fun n ↦ n + 1, Primrec.succ.to_comp, fun n ↦ ⟨?_, fun u hu ↦ ?_⟩⟩
  · rw [Code.eval_oracle, seqOracle_apply]
  · rw [PaperLib.Oracle.Single.Code.evalUse_oracle, seqOracle_apply, Part.map_some,
      Part.mem_some_iff] at hu
    subst hu; dsimp only; omega

/-- Weak truth-table reducibility implies Turing reducibility. -/
theorem WTTSeqReducible.turingSeqReducible {A B : ℕ → Bool} (h : WTTSeqReducible A B) :
    TuringSeqReducible A B := by
  rcases h with ⟨c, _, _, hc⟩
  refine Code.turingReducible_iff_exists_code.2 ⟨c, funext fun n ↦ ?_⟩
  rw [(hc n).1, seqOracle_apply]

/-- Transitivity of `WTTSeqReducible`. -/
@[trans] theorem WTTSeqReducible.trans {A B C : ℕ → Bool}
    (hAB : WTTSeqReducible A B) (hBC : WTTSeqReducible B C) : WTTSeqReducible A C := by
  rcases hAB with ⟨c₁, b₁, hb₁, h1⟩; rcases hBC with ⟨c₂, b₂, hb₂, h2⟩
  have hc₂_eval : Code.eval (seqOracle C) c₂ = seqOracle B := by
    funext z; rw [(h2 z).1, seqOracle_apply]
  have hc₂_use : ∀ z y, y ∈ seqOracle B z →
      ∃ u ∈ PaperLib.Oracle.Single.Code.evalUse (seqOracle C) c₂ z, u ≤ b₂ z := by
    intro z y hy
    have hdom : (PaperLib.Oracle.Single.Code.evalUse (seqOracle C) c₂ z).Dom :=
      PaperLib.Oracle.Single.Code.dom_evalUse_iff.2 (Part.dom_iff_mem.2 ⟨y, hc₂_eval.symm ▸ hy⟩)
    exact ⟨_, Part.get_mem hdom, (h2 z).2 _ (Part.get_mem hdom)⟩
  obtain ⟨b, hb, heval, huse⟩ := wtt_code_trans hb₁ hb₂ hc₂_eval hc₂_use
  refine ⟨PaperLib.Oracle.Single.Code.substOracle c₁ c₂, b, hb,
    fun n ↦ ⟨heval ▸ (h1 n).1, fun u hu ↦ ?_⟩⟩
  have h1n : (bif A n then 1 else 0) ∈ Code.eval (seqOracle B) c₁ n := by
    rw [(h1 n).1]; exact Part.mem_some _
  have hdom₁ : (PaperLib.Oracle.Single.Code.evalUse (seqOracle B) c₁ n).Dom :=
    PaperLib.Oracle.Single.Code.dom_evalUse_iff.2 (Part.dom_iff_mem.2 ⟨_, h1n⟩)
  obtain ⟨u', hu', hu'b⟩ :=
    huse n _ _ h1n (Part.get_mem hdom₁) ((h1 n).2 _ (Part.get_mem hdom₁))
  exact Part.mem_unique hu hu' ▸ hu'b

/-- Reflexivity of `TuringSeqReducible`. -/
@[refl] theorem TuringSeqReducible.refl (A : ℕ → Bool) : TuringSeqReducible A A :=
  TuringReducible.refl _
/-- Transitivity of `TuringSeqReducible`. -/
@[trans] theorem TuringSeqReducible.trans {A B C : ℕ → Bool}
    (hAB : TuringSeqReducible A B) (hBC : TuringSeqReducible B C) : TuringSeqReducible A C :=
  TuringReducible.trans hAB hBC

/-- Complement duality for `OneOneSeqReducible`. -/
theorem oneOneSeqReducible_complSeq_iff {A B : ℕ → Bool} :
    OneOneSeqReducible (complSeq A) (complSeq B) ↔ OneOneSeqReducible A B :=
  exists_congr fun f ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall_congr' fun n ↦ by simp [complSeq]

/-- Complement duality for `ManyOneSeqReducible`. -/
theorem manyOneSeqReducible_complSeq_iff {A B : ℕ → Bool} :
    ManyOneSeqReducible (complSeq A) (complSeq B) ↔ ManyOneSeqReducible A B :=
  exists_congr fun f ↦ and_congr_right fun _ ↦ forall_congr' fun n ↦ by simp [complSeq]

/-- Complement duality between `ConjunctiveSeqReducible` and `DisjunctiveSeqReducible`. -/
theorem conjunctiveSeqReducible_complSeq_iff {A B : ℕ → Bool} :
    ConjunctiveSeqReducible A B ↔ DisjunctiveSeqReducible (complSeq A) (complSeq B) := by
  constructor
  · rintro ⟨f, hf, hconj, hev⟩
    refine ⟨fun n ↦ PropFormula.dual (f n), primrec_propFormulaDual.to_comp.comp hf,
      fun n ↦ (PropFormula.isDisjunctive_dual_iff (f n)).2 (hconj n), fun n ↦ ?_⟩
    rw [eval_dual, complSeq_def, hev n]
    exact congrArg (! ·) (eval_eq_of_eqOn_vars fun v _ ↦ by simp [complSeq])
  · rintro ⟨f, hf, hdisj, hev⟩
    refine ⟨fun n ↦ PropFormula.dual (f n), primrec_propFormulaDual.to_comp.comp hf,
      fun n ↦ (PropFormula.isConjunctive_dual_iff (f n)).2 (hdisj n), fun n ↦ ?_⟩
    have h1 := congrArg (! ·) (hev n); rw [complSeq_def, Bool.not_not] at h1
    rw [h1, eval_dual]
    exact congrArg (! ·) (eval_eq_of_eqOn_vars fun v _ ↦ by simp [complSeq])

/-- Complement duality between `DisjunctiveSeqReducible` and `ConjunctiveSeqReducible`. -/
theorem disjunctiveSeqReducible_complSeq_iff {A B : ℕ → Bool} :
    DisjunctiveSeqReducible A B ↔ ConjunctiveSeqReducible (complSeq A) (complSeq B) := by
  simpa using (conjunctiveSeqReducible_complSeq_iff (A := complSeq A) (B := complSeq B)).symm

private theorem formulaSeqReducible_complSeq_left_iff {P : PropFormula ℕ → Prop}
    (hneg : ∀ φ, P φ → P (.neg φ)) {A B : ℕ → Bool} :
    FormulaSeqReducible P (complSeq A) B ↔ FormulaSeqReducible P A B := by
  constructor
  · rintro ⟨f, hf, hP, hev⟩
    exact ⟨fun n ↦ .neg (f n), primrec_propFormulaNeg.to_comp.comp hf,
      fun n ↦ hneg (f n) (hP n), fun n ↦ by simpa [complSeq] using congrArg (! ·) (hev n)⟩
  · rintro ⟨f, hf, hP, hev⟩
    exact ⟨fun n ↦ .neg (f n), primrec_propFormulaNeg.to_comp.comp hf,
      fun n ↦ hneg (f n) (hP n), fun n ↦ by simp [complSeq, hev n]⟩

private theorem formulaSeqReducible_complSeq_right_iff {P : PropFormula ℕ → Prop}
    (hsubst : ∀ φ, P φ → P (PropFormula.substFormula (fun v ↦ .neg (.var v)) φ))
    {A B : ℕ → Bool} :
    FormulaSeqReducible P A (complSeq B) ↔ FormulaSeqReducible P A B := by
  have haux : ∀ X Y : ℕ → Bool, FormulaSeqReducible P X Y →
      FormulaSeqReducible P X (complSeq Y) := by
    rintro X Y ⟨f, hf, hP, hev⟩
    have hσ : Computable₂ fun (_ : ℕ) (v : ℕ) ↦ PropFormula.neg (.var v) :=
      .mk <| primrec_propFormulaNeg.to_comp.comp
        (primrec_propFormulaVar.to_comp.comp Computable.snd)
    refine ⟨fun n ↦ PropFormula.substFormula (fun v ↦ .neg (.var v)) (f n),
      computable_propFormulaSubstFormula hf hσ,
      fun n ↦ hsubst (f n) (hP n), fun n ↦ ?_⟩
    rw [eval_substFormula, hev n]; exact eval_eq_of_eqOn_vars fun v _ ↦ by simp [complSeq]
  exact ⟨fun h ↦ complSeq_complSeq B ▸ haux A (complSeq B) h, haux A B⟩

private lemma isLinear_neg {φ : PropFormula ℕ} (h : PropFormula.IsLinear φ) :
    PropFormula.IsLinear (PropFormula.neg φ) := by
  rcases h with ⟨c, S, hS, hev⟩; refine ⟨!c, S, hS, fun X ↦ ?_⟩
  rw [eval_neg, hev X]; cases c <;> cases S.fold xor false X <;> rfl

/-- Complement invariance on the left for `LinearSeqReducible`. -/
theorem linearSeqReducible_complSeq_left_iff {A B : ℕ → Bool} :
    LinearSeqReducible (complSeq A) B ↔ LinearSeqReducible A B :=
  formulaSeqReducible_complSeq_left_iff (P := PropFormula.IsLinear) fun _ ↦ isLinear_neg

/-- Complement invariance on the right for `LinearSeqReducible`. -/
theorem linearSeqReducible_complSeq_right_iff {A B : ℕ → Bool} :
    LinearSeqReducible A (complSeq B) ↔ LinearSeqReducible A B :=
  formulaSeqReducible_complSeq_right_iff (P := PropFormula.IsLinear) fun _ h ↦
    h.substFormula fun v ↦ isLinear_neg (PropFormula.isManyOne_iff.2 ⟨v, rfl⟩).isLinear

/-- Complement invariance on the left for `BTTKSeqReducible k`. -/
theorem bttkSeqReducible_complSeq_left_iff {k : ℕ} {A B : ℕ → Bool} :
    BTTKSeqReducible k (complSeq A) B ↔ BTTKSeqReducible k A B :=
  formulaSeqReducible_complSeq_left_iff (P := PropFormula.IsBTT k) fun _ h ↦ by
    simpa [PropFormula.isBTT_iff] using h

/-- Complement invariance on the right for `BTTKSeqReducible k`. -/
theorem bttkSeqReducible_complSeq_right_iff {k : ℕ} {A B : ℕ → Bool} :
    BTTKSeqReducible k A (complSeq B) ↔ BTTKSeqReducible k A B :=
  formulaSeqReducible_complSeq_right_iff (P := PropFormula.IsBTT k) fun φ h ↦ by
    rw [PropFormula.isBTT_iff, vars_substFormula]; simpa using h

/-- Complement invariance on the left for `BoundedTTSeqReducible`. -/
theorem boundedTTSeqReducible_complSeq_left_iff {A B : ℕ → Bool} :
    BoundedTTSeqReducible (complSeq A) B ↔ BoundedTTSeqReducible A B :=
  exists_congr fun _ ↦ bttkSeqReducible_complSeq_left_iff

/-- Complement invariance on the right for `BoundedTTSeqReducible`. -/
theorem boundedTTSeqReducible_complSeq_right_iff {A B : ℕ → Bool} :
    BoundedTTSeqReducible A (complSeq B) ↔ BoundedTTSeqReducible A B :=
  exists_congr fun _ ↦ bttkSeqReducible_complSeq_right_iff

/-- Complement invariance on the left for `TTSeqReducible`. -/
theorem ttSeqReducible_complSeq_left_iff {A B : ℕ → Bool} :
    TTSeqReducible (complSeq A) B ↔ TTSeqReducible A B :=
  formulaSeqReducible_complSeq_left_iff (P := fun _ ↦ True) fun _ _ ↦ trivial

/-- Complement invariance on the right for `TTSeqReducible`. -/
theorem ttSeqReducible_complSeq_right_iff {A B : ℕ → Bool} :
    TTSeqReducible A (complSeq B) ↔ TTSeqReducible A B :=
  formulaSeqReducible_complSeq_right_iff (P := fun _ ↦ True) fun _ _ ↦ trivial

private lemma wttSeqReducible_complSeq_self (B : ℕ → Bool) : WTTSeqReducible (complSeq B) B := by
  let invBit : ℕ → List ℕ → ℕ := fun n L ↦ if L.getD n 0 == 1 then 0 else 1
  have hinvBit : Computable₂ invBit := .mk <|
    computable_cond
      (Primrec.beq.to_comp.comp
        ((Primrec.list_getD 0).to_comp.comp Computable.snd Computable.fst) (Computable.const 1))
      (Computable.const 0) (Computable.const 1)
  obtain ⟨c, hc⟩ := exists_code_of_computable_prefix Primrec.succ.to_comp hinvBit
  refine ⟨c, Nat.succ, Primrec.succ.to_comp, fun n ↦ ?_⟩
  have hhalt := hc (fun z ↦ bif B z then 1 else 0) n
  rw [← seqOracle_eq_coe B] at hhalt
  refine ⟨?_, fun u hu ↦ ?_⟩
  · rw [← PaperLib.Oracle.Single.Code.map_output_evalHalt, hhalt]
    cases h : B n <;> simp [invBit, complSeq, h, List.getD_eq_getElem?_getD]
  · rw [PaperLib.Oracle.Single.Code.evalUse_def, hhalt] at hu
    simp only [Part.map_some, Part.mem_some_iff] at hu; omega

/-- Complement invariance on the left for `WTTSeqReducible`. -/
theorem wttSeqReducible_complSeq_left_iff {A B : ℕ → Bool} :
    WTTSeqReducible (complSeq A) B ↔ WTTSeqReducible A B :=
  ⟨fun h ↦ complSeq_complSeq A ▸ (wttSeqReducible_complSeq_self (complSeq A)).trans h,
    fun h ↦ (wttSeqReducible_complSeq_self A).trans h⟩

/-- Complement invariance on the right for `WTTSeqReducible`. -/
theorem wttSeqReducible_complSeq_right_iff {A B : ℕ → Bool} :
    WTTSeqReducible A (complSeq B) ↔ WTTSeqReducible A B := by
  refine ⟨fun h ↦ h.trans (wttSeqReducible_complSeq_self B), fun h ↦ ?_⟩
  have hself : WTTSeqReducible (complSeq (complSeq B)) (complSeq B) :=
    wttSeqReducible_complSeq_self (complSeq B)
  rw [complSeq_complSeq B] at hself
  exact h.trans hself

private lemma turingSeqReducible_complSeq_self (B : ℕ → Bool) :
    TuringSeqReducible (complSeq B) B :=
  (wttSeqReducible_complSeq_self B).turingSeqReducible

/-- Complement invariance on the left for `TuringSeqReducible`. -/
theorem turingSeqReducible_complSeq_left_iff {A B : ℕ → Bool} :
    TuringSeqReducible (complSeq A) B ↔ TuringSeqReducible A B :=
  ⟨fun h ↦ complSeq_complSeq A ▸ (turingSeqReducible_complSeq_self (complSeq A)).trans h,
    fun h ↦ (turingSeqReducible_complSeq_self A).trans h⟩

/-- Complement invariance on the right for `TuringSeqReducible`. -/
theorem turingSeqReducible_complSeq_right_iff {A B : ℕ → Bool} :
    TuringSeqReducible A (complSeq B) ↔ TuringSeqReducible A B := by
  refine ⟨fun h ↦ h.trans (turingSeqReducible_complSeq_self B), fun h ↦ ?_⟩
  have hself : TuringSeqReducible (complSeq (complSeq B)) (complSeq B) :=
    turingSeqReducible_complSeq_self (complSeq B)
  rw [complSeq_complSeq B] at hself
  exact h.trans hself

/-! #### Inclusions in Degtev's hierarchy and total-oracle characterization -/

/-- One-one reducibility implies many-one reducibility. -/
theorem OneOneSeqReducible.manyOneSeqReducible {A B : ℕ → Bool}
    (h : OneOneSeqReducible A B) : ManyOneSeqReducible A B :=
  let ⟨f, hf, _, hev⟩ := h; ⟨f, hf, hev⟩
/-- Many-one reducibility implies conjunctive reducibility. -/
theorem ManyOneSeqReducible.conjunctiveSeqReducible {A B : ℕ → Bool}
    (h : ManyOneSeqReducible A B) : ConjunctiveSeqReducible A B :=
  let ⟨f, hf, hev⟩ := h
  ⟨fun n ↦ .var (f n), primrec_propFormulaVar.to_comp.comp hf,
    fun n ↦ PropFormula.isConjunctive_var (f n), hev⟩
/-- Many-one reducibility implies disjunctive reducibility. -/
theorem ManyOneSeqReducible.disjunctiveSeqReducible {A B : ℕ → Bool}
    (h : ManyOneSeqReducible A B) : DisjunctiveSeqReducible A B :=
  let ⟨f, hf, hev⟩ := h
  ⟨fun n ↦ .var (f n), primrec_propFormulaVar.to_comp.comp hf,
    fun n ↦ PropFormula.isDisjunctive_var (f n), hev⟩
/-- Conjunctive reducibility implies positive reducibility. -/
theorem ConjunctiveSeqReducible.positiveSeqReducible {A B : ℕ → Bool}
    (h : ConjunctiveSeqReducible A B) : PositiveSeqReducible A B :=
  FormulaSeqReducible.mono (fun _ hc ↦ hc.isPositive) h
/-- Disjunctive reducibility implies positive reducibility. -/
theorem DisjunctiveSeqReducible.positiveSeqReducible {A B : ℕ → Bool}
    (h : DisjunctiveSeqReducible A B) : PositiveSeqReducible A B :=
  FormulaSeqReducible.mono (fun _ hd ↦ hd.isPositive) h
/-- Positive reducibility implies truth-table reducibility. -/
theorem PositiveSeqReducible.ttSeqReducible {A B : ℕ → Bool}
    (h : PositiveSeqReducible A B) : TTSeqReducible A B :=
  FormulaSeqReducible.mono (fun _ _ ↦ trivial) h
/-- Many-one reducibility implies `1`-bounded truth-table reducibility. -/
theorem ManyOneSeqReducible.bttkSeqReducible_one {A B : ℕ → Bool}
    (h : ManyOneSeqReducible A B) : BTTKSeqReducible 1 A B :=
  let ⟨f, hf, hev⟩ := h
  ⟨fun n ↦ .var (f n), primrec_propFormulaVar.to_comp.comp hf,
    fun n ↦ (PropFormula.isManyOne_iff.2 ⟨f n, rfl⟩).isBTT_one, hev⟩
/-- `k`-bounded truth-table reducibility for `k ≤ 1` implies linear truth-table reducibility. -/
theorem BTTKSeqReducible.linearSeqReducible_of_le_one {k : ℕ} (hk : k ≤ 1) {A B : ℕ → Bool}
    (h : BTTKSeqReducible k A B) : LinearSeqReducible A B :=
  FormulaSeqReducible.mono (fun _ hφ ↦ (hφ.mono hk).isLinear_of_le_one) h
/-- Linear truth-table reducibility implies truth-table reducibility. -/
theorem LinearSeqReducible.ttSeqReducible {A B : ℕ → Bool}
    (h : LinearSeqReducible A B) : TTSeqReducible A B :=
  FormulaSeqReducible.mono (fun _ _ ↦ trivial) h
/-- `k`-bounded truth-table reducibility implies bounded truth-table reducibility. -/
theorem BTTKSeqReducible.boundedTTSeqReducible {k : ℕ} {A B : ℕ → Bool}
    (h : BTTKSeqReducible k A B) : BoundedTTSeqReducible A B := ⟨k, h⟩
/-- Bounded truth-table reducibility implies truth-table reducibility. -/
theorem BoundedTTSeqReducible.ttSeqReducible {A B : ℕ → Bool}
    (h : BoundedTTSeqReducible A B) : TTSeqReducible A B :=
  let ⟨_, hk⟩ := h; FormulaSeqReducible.mono (fun _ _ ↦ trivial) hk

private def formulaBound (f : ℕ → PropFormula ℕ) (n : ℕ) : ℕ :=
  finsetUpperBound (PropFormula.vars (f n))

private def evalFormulaList (f : ℕ → PropFormula ℕ) (n : ℕ) (L : List ℕ) : ℕ :=
  bif eval (fun v ↦ decide (L.getD v 0 = 1)) (f n) then 1 else 0

private lemma exists_total_code_of_formulaSeq {A B : ℕ → Bool} {f : ℕ → PropFormula ℕ}
    (hf : Computable f) (hev : ∀ n, A n = eval B (f n)) :
    ∃ (c : Code) (b : ℕ → ℕ), Computable b ∧
      (∀ (O : ℕ → ℕ) (n : ℕ), (Code.eval (O : ℕ →. ℕ) c n).Dom) ∧
      ∀ n : ℕ, Code.eval (seqOracle B) c n = Part.some (bif A n then 1 else 0) ∧
        ∀ u ∈ PaperLib.Oracle.Single.Code.evalUse (seqOracle B) c n, u ≤ b n := by
  have hb : Computable (formulaBound f) :=
    (primrec_finsetUpperBound.comp primrec_propFormulaVars).to_comp.comp hf
  have hget : Computable₂ fun (p : ℕ × List ℕ) (v : ℕ) ↦ decide (p.2.getD v 0 = 1) :=
    .mk <| (Primrec.eq.comp
      ((Primrec.list_getD (0 : ℕ)).comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
      (Primrec.const 1)).decide.to_comp
  have hevalList : Computable₂ (evalFormulaList f) := .mk <|
    (computable_cond (computable_propFormulaEval hget (hf.comp Computable.fst))
      (Computable.const 1) (Computable.const 0)).of_eq fun p ↦ by
        dsimp only [evalFormulaList]
        cases eval (fun v ↦ decide (p.2.getD v 0 = 1)) (f p.1) <;> rfl
  obtain ⟨c, hc⟩ := exists_code_of_computable_prefix hb hevalList
  refine ⟨c, formulaBound f, hb, fun O n ↦ ?_, fun n ↦ ⟨?_, ?_⟩⟩
  · rw [← PaperLib.Oracle.Single.Code.dom_evalHalt_iff, hc O n]; exact Part.some_dom _
  · have hhalt := hc (fun v ↦ bif B v then 1 else 0) n
    rw [← seqOracle_eq_coe B] at hhalt
    rw [← PaperLib.Oracle.Single.Code.map_output_evalHalt, hhalt, Part.map_some, Part.some_inj]
    have heq : eval (fun v ↦ decide (((List.range (formulaBound f n)).map
        (fun z ↦ bif B z then 1 else 0)).getD v 0 = 1)) (f n) = eval B (f n) := by
      refine eval_eq_of_eqOn_vars fun v hv ↦ ?_
      rw [show formulaBound f n = finsetUpperBound (PropFormula.vars (f n)) from rfl,
        List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range (lt_finsetUpperBound hv)]
      cases hBv : B v <;> simp [hBv]
    rw [evalFormulaList, heq, ← hev n]
  · intro u hu
    have hhalt := hc (fun v ↦ bif B v then 1 else 0) n
    rw [← seqOracle_eq_coe B] at hhalt
    rw [PaperLib.Oracle.Single.Code.evalUse_def, hhalt] at hu
    simp only [Part.map_some, Part.mem_some_iff] at hu; omega

/-- Truth-table reducibility implies weak truth-table reducibility. -/
theorem TTSeqReducible.wttSeqReducible {A B : ℕ → Bool} (h : TTSeqReducible A B) :
    WTTSeqReducible A B := by
  rcases h with ⟨f, hf, -, hev⟩
  obtain ⟨c, b, hb, -, hc⟩ := exists_total_code_of_formulaSeq hf hev
  exact ⟨c, b, hb, hc⟩

private lemma ttSeqReducible_of_total_binary_code {A B : ℕ → Bool} {c : Code}
    (hdom : ∀ (O : ℕ → Bool) (n : ℕ), (Code.eval (seqOracle O) c n).Dom)
    (heval : ∀ n : ℕ, Code.eval (seqOracle B) c n = Part.some (bif A n then 1 else 0)) :
    TTSeqReducible A B := by
  have hdomS : ∀ (S : Set ℕ) (n : ℕ), (Code.eval S.oracle c n).Dom := fun S n ↦ by
    have hS : seqOracle (setToSeq S) = S.oracle := by rw [seqOracle_def, seqToSet_setToSeq]
    exact hS ▸ hdom (setToSeq S) n
  let P : ℕ × ℕ → Prop := fun p ↦ ∀ m ∈ List.range (2 ^ p.2),
    (Code.evaln (Code.setAnswers (Finset.equivBitIndices m)) p.2 c p.1).isSome = true
  have hP_comp : ComputablePred P := by
    have hR : PrimrecRel fun (m : ℕ) (p : ℕ × ℕ) ↦
        (Code.evaln (Code.setAnswers (Finset.equivBitIndices m)) p.2 c p.1).isSome = true :=
      Primrec.eq.comp (Primrec.option_isSome.comp <|
        (Code.primrec_evaln Code.primrec₂_setAnswers_equivBitIndices).comp <|
          Primrec.fst.pair <| (Primrec.snd.comp Primrec.snd).pair <|
            (Primrec.const c).pair (Primrec.fst.comp Primrec.snd)) (Primrec.const true)
    exact (hR.forall_mem_list.comp
      (Primrec.list_range.comp (Primrec.nat_pow.comp (Primrec.const 2) Primrec.snd))
      Primrec.id).computablePred
  have hexP : ∀ n : ℕ, ∃ k : ℕ, P (n, k) := fun n ↦ by
    obtain ⟨k, hk⟩ :=
      PaperLib.Oracle.Single.Code.forall_dom_eval_oracle_iff_exists_uniform_fuel.1
        (fun S ↦ hdomS S n)
    exact ⟨k, fun m hm ↦ hk m (List.mem_range.1 hm)⟩
  let k : ℕ → ℕ := fun n ↦ Nat.find (hexP n)
  have hk_comp : Computable k := Computable.find hP_comp hexP
  let g : ℕ → List Bool → Bool := fun n w ↦
    match Code.evaln (fun z ↦ w[z]?.map fun b ↦ bif b then 1 else 0) (k n) c n with
    | some d => decide (d.output = 1) | none => false
  have hg_comp : Computable₂ g := by
    have hmap : Primrec fun w : List Bool ↦ w.map fun b : Bool ↦ bif b then (1 : ℕ) else 0 :=
      Primrec.list_map Primrec.id
        (Primrec.cond Primrec.snd (Primrec.const 1) (Primrec.const 0)).to₂
    have hev : Computable fun p : ℕ × List Bool ↦
        Code.evaln (fun z : ℕ ↦ (p.2.map fun b : Bool ↦ bif b then (1 : ℕ) else 0)[z]?)
          (k p.1) c p.1 :=
      Code.primrec_evaln_list.to_comp.comp <| (hmap.to_comp.comp Computable.snd).pair <|
        (hk_comp.comp Computable.fst).pair ((Computable.const c).pair Computable.fst)
    refine .mk <| (computable_cond (Primrec.option_isSome.to_comp.comp hev)
      ((Primrec.eq.comp
        (Code.Halt.primrec_output.comp
          (Primrec.option_getD.comp Primrec.id (Primrec.const (⟨0, 0⟩ : Code.Halt))))
        (Primrec.const 1)).decide.to_comp.comp hev)
      (Computable.const false)).of_eq fun p ↦ ?_
    have hget : (fun z : ℕ ↦ (p.2.map fun b : Bool ↦ bif b then (1 : ℕ) else 0)[z]?) =
        (fun z : ℕ ↦ p.2[z]?.map fun b ↦ bif b then 1 else 0) := by
      ext z; rw [List.getElem?_map]
    dsimp only [g]; rw [hget]
    rcases Code.evaln (fun z ↦ p.2[z]?.map fun b ↦ bif b then 1 else 0) (k p.1) c p.1 with
      _ | d <;> rfl
  refine ⟨fun n ↦ truthTableFormula (k n) (g n), computable_truthTableFormula hk_comp hg_comp,
    fun _ ↦ trivial, fun n ↦ ?_⟩
  rw [eval_truthTableFormula]
  let D : Finset ℕ := (Finset.range (k n)).filter (fun z ↦ B z = true)
  let m : ℕ := Finset.equivBitIndices.symm D
  have hm_lt : m < 2 ^ k n := by
    dsimp only [m]; rw [Finset.equivBitIndices_symm_apply]
    exact Nat.geomSum_lt (by decide : 2 ≤ 2) fun z hz ↦
      Finset.mem_range.1 (Finset.mem_filter.1 hz).1
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1
    (by simpa [m] using Nat.find_spec (hexP n) m (List.mem_range.2 hm_lt))
  have huse : d.use ≤ k n := Code.evaln_use_le hd
  have hagree : Set.EqOn (Code.setAnswers D)
      (fun z ↦ (prefixWord B (k n))[z]?.map fun b ↦ bif b then 1 else 0) (Set.Iio d.use) := by
    intro z hz; have hzk : z < k n := (Set.mem_Iio.1 hz).trans_le huse
    have hlen : z < (prefixWord B (k n)).length := by simpa using hzk
    dsimp only; rw [Code.setAnswers_apply, List.getElem?_eq_getElem hlen, getElem_prefixWord]
    cases hBz : B z <;> simp [D, hzk, hBz]
  have hd' := Code.evaln_eq_some_of_eqOn hd hagree
  have hsound : d.output ∈ Code.eval (seqOracle B) c n := by
    refine Code.evaln_sound hd fun z hz y hy ↦ ?_
    have hzk : z < k n := hz.trans_le huse
    rw [Code.setAnswers_apply, Option.some.injEq] at hy; subst hy
    rw [seqOracle_apply]
    by_cases hzD : z ∈ D
    · have hBz : B z = true := (Finset.mem_filter.1 hzD).2
      simp [hzD, hBz]
    · have hBz : B z = false := by
        cases h : B z
        · rfl
        · exact absurd (Finset.mem_filter.2 ⟨Finset.mem_range.2 hzk, h⟩) hzD
      simp [hzD, hBz]
  rw [heval n, Part.mem_some_iff] at hsound; dsimp only [g]; rw [hd']
  cases hAn : A n <;> simp [hsound, hAn]

/-- Nerode's theorem on binary sequences: `TTSeqReducible A B` holds if and only if some
single-oracle program `c` is total on all total oracles `O : ℕ → ℕ` and computes `A` from
`seqOracle B`. -/
theorem ttSeqReducible_iff_exists_total_code {A B : ℕ → Bool} :
    TTSeqReducible A B ↔
      ∃ c : Code, (∀ (O : ℕ → ℕ) (n : ℕ), (Code.eval (O : ℕ →. ℕ) c n).Dom) ∧
        ∀ n : ℕ, Code.eval (seqOracle B) c n = Part.some (bif A n then 1 else 0) := by
  constructor
  · rintro ⟨f, hf, -, hev⟩
    obtain ⟨c, _, _, hdom, hc⟩ := exists_total_code_of_formulaSeq hf hev
    exact ⟨c, hdom, fun n ↦ (hc n).1⟩
  · rintro ⟨c, hdom, hc⟩
    refine ttSeqReducible_of_total_binary_code (fun O n ↦ ?_) hc
    rw [seqOracle_eq_coe O]; exact hdom _ n

end SequenceReducibilities

end PaperLib.Computability
