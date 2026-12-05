module

public import PaperLib.Computability.ProofComplexity.RefutationSystem
public import CslibFrontier.Logics.Propositional.Frege
public import CslibFrontier.Logics.Propositional.Frege.Resolution
import Mathlib.Data.List.GetD
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold

/-!
# Extended Frege with Universal Reduction (`∀-Red` / `QBF-eFrege`)

This module formalizes the syntax, prefix-free token encoding, and polynomial-time Boolean
verifier for Extended Frege with Universal Reduction (`QBF-eFrege`; Beyersdorff, Bonacina, Chew,
and Pich, *JACM* 2020; Chew and Slivovsky, *STACS* 2022), built directly on
`Cslib.Logic.PL.Frege.Formula` (`Proposition ℕ`), all under standard Lean axioms. Refutational
soundness is proved in `PaperLib.Computability.ProofComplexity.ExtendedFrege.Imps`, and
completeness together with the Cook–Reckhow `QBFProofSystem` packaging (`qbfEFrege`) are
established via the Chew–Slivovsky simulation in
`PaperLib.Computability.ProofComplexity.ExtendedFrege.Systems`.

## Main definitions

* `PaperLib.PrenexQBF.FormulaTok`, `PaperLib.PrenexQBF.formulaToTokens`,
  `PaperLib.PrenexQBF.encFormula`, `PaperLib.PrenexQBF.formulaDecoder`: prefix-free
  token encoding and linear-time decoder for `Cslib.Logic.PL.Frege.Formula ℕ`.
* `PaperLib.PrenexQBF.FregeAxiomTag`, `PaperLib.PrenexQBF.QBFeFregeStep`: tagged Frege axiom
  schemes, hypotheses, modus ponens, fresh extension definitions, and universal reduction.
* `PaperLib.PrenexQBF.checkQBFeFregeDerivB`, `PaperLib.PrenexQBF.IsQBFeFregeDeriv`:
  polynomial-time Boolean verifier and linewise derivation predicate.

## Main results

* `PaperLib.PrenexQBF.computableInPolyTime_checkQBFeFregeDerivB`: polynomial-time
  computability of the `QBF-eFrege` refutation verifier.

## References

* S. A. Cook and R. A. Reckhow, "The relative efficiency of propositional proof systems",
  *Journal of Symbolic Logic* 44(1):36–50, 1979, doi:10.2307/2273702.
* O. Beyersdorff, I. Bonacina, L. Chew, and J. Pich, "Frege systems for quantified Boolean logic",
  *Journal of the ACM* 67(2):9:1–9:36, 2020, doi:10.1145/3381881.
* L. Chew and F. Slivovsky, "Towards uniform certification in QBF", *STACS 2022*, LIPIcs 219,
  pp. 22:1–22:23, 2022, doi:10.4230/LIPIcs.STACS.2022.22.
-/

public section

namespace PaperLib
namespace PrenexQBF

open Cslib.Complexity Cslib.Logic.PL Cslib.Logic.PL.Frege Cslib.Logic.PL.Frege.Formula
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Prefix-free token encoding and decoder for `Frege.Formula ℕ` -/

/-- Token alphabet for prefix-free serialization of `Frege.Formula ℕ`: `.inl x` encodes `.atom x`;
`.inr (false, false)` encodes `.falsum`; `.inr (false, true)` encodes `.and`; `.inr (true, false)`
encodes `.or`; `.inr (true, true)` encodes `.imp`. -/
abbrev FormulaTok : Type := ℕ ⊕ (Bool × Bool)

/-- Encoding of `FormulaTok`. -/
abbrev encFormulaTok : FormulaTok ↪ List Bool :=
  encSum encNat (encPair encBool encBool)

/-- Decoder for `FormulaTok`. -/
def formulaTokDecoder : Decoder encFormulaTok :=
  Decoder.nat.sum (Decoder.bool.pair Decoder.bool)

/-- Encoding length of an atom token `.inl x`. -/
theorem length_encFormulaTok_inl (x : ℕ) :
    (encFormulaTok (.inl x)).length = (encNat x).length + 1 := rfl

/-- Encoding length of an operator token `.inr (b₁, b₂)`. -/
theorem length_encFormulaTok_inr (b₁ b₂ : Bool) :
    (encFormulaTok (.inr (b₁, b₂))).length = 5 := by cases b₁ <;> cases b₂ <;> decide

/-- Prefix-order serialization of a `Frege.Formula ℕ`. -/
@[expose] def formulaToTokens : Formula ℕ → List FormulaTok
  | .atom x => [.inl x]
  | .falsum => [.inr (false, false)]
  | .and a b => .inr (false, true) :: (formulaToTokens a ++ formulaToTokens b)
  | .or a b => .inr (true, false) :: (formulaToTokens a ++ formulaToTokens b)
  | .imp a b => .inr (true, true) :: (formulaToTokens a ++ formulaToTokens b)

/-- `formulaToTokens` on `.atom`. -/
@[simp] theorem formulaToTokens_atom (x : ℕ) : formulaToTokens (.atom x) = [.inl x] := rfl

/-- `formulaToTokens` on `.falsum`. -/
@[simp] theorem formulaToTokens_falsum : formulaToTokens .falsum = [.inr (false, false)] := rfl

/-- `formulaToTokens` on `.and`. -/
@[simp] theorem formulaToTokens_and (a b : Formula ℕ) :
    formulaToTokens (.and a b) = .inr (false, true) :: (formulaToTokens a ++ formulaToTokens b) :=
  rfl

/-- `formulaToTokens` on `.or`. -/
@[simp] theorem formulaToTokens_or (a b : Formula ℕ) :
    formulaToTokens (.or a b) = .inr (true, false) :: (formulaToTokens a ++ formulaToTokens b) :=
  rfl

/-- `formulaToTokens` on `.imp`. -/
@[simp] theorem formulaToTokens_imp (a b : Formula ℕ) :
    formulaToTokens (.imp a b) = .inr (true, true) :: (formulaToTokens a ++ formulaToTokens b) :=
  rfl

/-- Single right-to-left stack parser step for prefix-order `FormulaTok` lists. -/
@[expose] def parseFormulaStep (t : FormulaTok) (st : List (Formula ℕ)) : List (Formula ℕ) :=
  match t, st with
  | .inl x, st => .atom x :: st
  | .inr (false, false), st => .falsum :: st
  | .inr (false, true), a :: b :: rest => .and a b :: rest
  | .inr (true, false), a :: b :: rest => .or a b :: rest
  | .inr (true, true), a :: b :: rest => .imp a b :: rest
  | _, _ => []

/-- Total stack-based prefix parser returning `.falsum` on malformed token lists. -/
@[expose] def parseFormula (ts : List FormulaTok) : Formula ℕ :=
  (ts.foldr parseFormulaStep []).headD .falsum

/-- Right-to-left stack parsing inverts `formulaToTokens` on any prefix. -/
theorem foldr_parseFormulaStep_formulaToTokens (φ : Formula ℕ) (st : List (Formula ℕ)) :
    (formulaToTokens φ).foldr parseFormulaStep st = φ :: st := by
  induction φ generalizing st with
  | atom _ | falsum => rfl
  | and _ _ iha ihb | or _ _ iha ihb | imp _ _ iha ihb =>
    simp only [formulaToTokens, List.foldr_cons, List.foldr_append, ihb, iha, parseFormulaStep]

/-- `parseFormula` is a left inverse to `formulaToTokens`. -/
theorem parseFormula_formulaToTokens (φ : Formula ℕ) :
    parseFormula (formulaToTokens φ) = φ := by
  unfold parseFormula
  rw [foldr_parseFormulaStep_formulaToTokens]
  rfl

/-- `formulaToTokens` is injective. -/
theorem formulaToTokens_injective : Function.Injective formulaToTokens := fun a b h ↦ by
  have := congrArg parseFormula h
  simpa only [parseFormula_formulaToTokens] using this

/-- Injective bit-string encoding of `Frege.Formula ℕ`. -/
@[expose] def encFormula : Formula ℕ ↪ List Bool :=
  (⟨formulaToTokens, formulaToTokens_injective⟩ : Formula ℕ ↪ List FormulaTok).trans
    (encList encFormulaTok)

/-- Token-level mirror of `parseFormulaStep` for proving polynomial-time decoding. -/
private def parseFormulaTokStep (st : List (List FormulaTok)) (t : FormulaTok) :
    List (List FormulaTok) :=
  match t, st with
  | .inl x, st => [.inl x] :: st
  | .inr (false, false), st => [.inr (false, false)] :: st
  | .inr op, a :: b :: rest => (.inr op :: (a ++ b)) :: rest
  | _, _ => []

private theorem parseFormulaTokStep_eq (t : FormulaTok) (st : List (Formula ℕ)) :
    parseFormulaTokStep (st.map formulaToTokens) t =
      (parseFormulaStep t st).map formulaToTokens := by
  rcases t with x | ⟨b₁, b₂⟩; · rfl
  · cases b₁ <;> cases b₂
    · rfl
    all_goals rcases st with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;> rfl

private theorem foldl_parseFormulaTokStep_eq (ts : List FormulaTok) :
    ts.reverse.foldl parseFormulaTokStep [] =
      (ts.foldr parseFormulaStep []).map formulaToTokens := by
  rw [List.foldl_reverse]
  induction ts with
  | nil => rfl
  | cons t tl ih => simp only [List.foldr_cons, ih]; exact parseFormulaTokStep_eq t _

private theorem length_encList_append {α : Type*} (enc : α ↪ List Bool) (u v : List α) :
    (encList enc (u ++ v)).length = (encList enc u).length + (encList enc v).length := by
  induction u with
  | nil => simp
  | cons x tl ih => simp only [List.cons_append, encList_cons, List.length_append, ih]; omega

private theorem length_encList_take_le {α : Type*} (enc : α ↪ List Bool) (l : List α) (k : ℕ) :
    (encList enc (l.take k)).length ≤ (encList enc l).length := by
  induction l generalizing k with
  | nil => simp
  | cons x tl ih =>
    cases k with
    | zero => simp
    | succ k =>
      simp only [List.take_succ_cons, encList_cons, List.length_append]
      have := ih k; omega

private theorem length_encList_reverse {α : Type*} (enc : α ↪ List Bool) (l : List α) :
    (encList enc l.reverse).length = (encList enc l).length := by
  induction l with
  | nil => simp
  | cons x tl ih =>
    simp only [List.reverse_cons, length_encList_append, encList_cons, encList_nil,
      List.length_append, List.length_nil, ih]; omega

private theorem length_le_encList {α : Type*} (enc : α ↪ List Bool) (l : List α) :
    l.length ≤ (encList enc l).length := by
  induction l with
  | nil => simp
  | cons x tl ih =>
    simp only [List.length_cons, encList_cons, List.length_append, length_frame]; omega

private theorem length_mem_le_encList {α : Type*} (enc : α ↪ List Bool) {l : List α} {a : α}
    (ha : a ∈ l) : (enc a).length ≤ (encList enc l).length := by
  induction l with
  | nil => simp at ha
  | cons x tl ih =>
    simp only [encList_cons, List.length_append, length_frame]
    rcases List.mem_cons.1 ha with rfl | htl; · omega
    · have := ih htl; omega

private theorem encList_sum_parseFormulaTokStep_le (st : List (List FormulaTok)) (t : FormulaTok) :
    (encList (encList encFormulaTok) (parseFormulaTokStep st t)).length ≤
      (encList (encList encFormulaTok) st).length + 4 * (encFormulaTok t).length + 4 := by
  have h2 : ∀ (op : Bool × Bool) (a b : List FormulaTok) (rest : List (List FormulaTok)),
      (encList (encList encFormulaTok) ((.inr op :: (a ++ b)) :: rest)).length ≤
        (encList (encList encFormulaTok) (a :: b :: rest)).length +
          4 * (encFormulaTok (.inr op)).length + 4 := fun op a b rest ↦ by
    simp only [encList_cons, List.length_append, length_frame, length_encList_append]; omega
  rcases t with x | ⟨b₁, b₂⟩
  · simp only [parseFormulaTokStep, encList_cons, encList_nil, List.length_append, length_frame,
      List.length_nil]; omega
  · cases b₁ <;> cases b₂
    · simp only [parseFormulaTokStep, encList_cons, encList_nil, List.length_append, length_frame,
        List.length_nil]; omega
    all_goals rcases st with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;> [simp [parseFormulaTokStep];
        simp [parseFormulaTokStep]; exact h2 _ a b rest]

private theorem computableInPolyTime_parseFormula :
    ComputableInPolyTime parseFormula (encList encFormulaTok) encFormula := by
  let encToks := encList encFormulaTok; let encStack := encList encToks
  have hstep : ComputableInPolyTime
      (fun p : List (List FormulaTok) × FormulaTok ↦ parseFormulaTokStep p.1 p.2)
      (encPair encStack encFormulaTok) encStack := by
    have hbin (op : Bool × Bool) : ComputableInPolyTime (fun st : List (List FormulaTok) ↦
          match st with | a :: b :: rest => (.inr op :: (a ++ b)) :: rest | _ => [])
        encStack encStack :=
      ((bool_or' (listIsEmpty' encToks) ((listIsEmpty' encToks).comp (listTail encToks))).ite'
        (const []) (((cons encToks).comp (((cons encFormulaTok).comp ((const (.inr op)).prod
          ((listAppend encFormulaTok).comp ((headD (encA := encToks) []).prod
            ((headD (encA := encToks) []).comp (listTail encToks)))))).prod
          ((listTail encToks).comp (listTail encToks)))).of_enc_eq fun _ ↦ rfl)).of_enc_eq
        fun st ↦ by rcases st with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> rfl
    have hL : ComputableInPolyTime (fun q : (List (List FormulaTok) × FormulaTok) × ℕ ↦
          [.inl q.2] :: q.1.1) (encPair (encPair encStack encFormulaTok) encNat) encStack :=
      (cons encToks).comp (((cons encFormulaTok).comp
        (((sumInl encNat (encPair encBool encBool)).comp (snd _ _)).prod (const []))).prod
        (fst _ _).fst')
    have hR : ComputableInPolyTime (fun q : (List (List FormulaTok) × FormulaTok) × (Bool × Bool) ↦
          parseFormulaTokStep q.1.1 (.inr q.2))
        (encPair (encPair encStack encFormulaTok) (encPair encBool encBool)) encStack :=
      ((snd _ _).fst'.ite'
        ((snd _ _).snd'.ite' ((hbin (true, true)).comp (fst _ _).fst')
          ((hbin (true, false)).comp (fst _ _).fst'))
        ((snd _ _).snd'.ite' ((hbin (false, true)).comp (fst _ _).fst')
          ((cons encToks).comp ((const [.inr (false, false)]).prod (fst _ _).fst')))).of_enc_eq
        fun q ↦ by
          rcases q with ⟨⟨st, _⟩, ⟨b₁, b₂⟩⟩
          cases b₁ <;> cases b₂ <;> rcases st with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> rfl
    have hsum' : ComputableInPolyTime (fun p : List (List FormulaTok) × FormulaTok ↦
          p.2.elim (fun x ↦ [.inl x] :: p.1) (fun c ↦ parseFormulaTokStep p.1 (.inr c)))
        (encPair encStack encFormulaTok) encStack :=
      sumElimWithInput (ed := encStack) (snd _ _) hL hR
    exact hsum'.of_enc_eq fun p ↦ by rcases p with ⟨_, _ | ⟨_, _⟩⟩ <;> rfl
  have hfold : ComputableInPolyTime (fun ts : List FormulaTok ↦
      ts.reverse.foldl parseFormulaTokStep []) encToks encStack := by
    have hlen : ∀ (ts : List FormulaTok), ∀ i ≤ ts.reverse.length,
        (encStack ((ts.reverse.take i).foldl parseFormulaTokStep [])).length ≤
          4 * (encToks ts).length + 4 * ts.length := fun ts i _ ↦ by
      have hsum : ∀ (l : List FormulaTok) (init : List (List FormulaTok)),
          (encStack (l.foldl parseFormulaTokStep init)).length ≤
            (encStack init).length + 4 * (encToks l).length + 4 * l.length := fun l ↦ by
        induction l with
        | nil => intro init; simp
        | cons t tl ih =>
          intro init; simp only [List.foldl_cons, encToks, encStack, encList_cons,
            List.length_append, length_frame, List.length_cons]
          have h1 := ih (parseFormulaTokStep init t)
          have h2 := encList_sum_parseFormulaTokStep_le init t
          dsimp only [encToks, encStack] at h1; omega
      have hrevEnc : (encToks (ts.reverse.take i)).length ≤ (encToks ts).length :=
        (length_encList_take_le encFormulaTok ts.reverse i).trans_eq
          (length_encList_reverse encFormulaTok ts)
      have htakeLen : (ts.reverse.take i).length ≤ ts.length := by simp [List.length_reverse]
      have h := hsum (ts.reverse.take i) []
      simp only [encStack, encList_nil, List.length_nil, zero_add] at h
      dsimp only [encStack]; omega
    exact foldl' (listReverse encFormulaTok) (const []) hstep
      (((PolyBounded.const 8).mul .self).mono fun ts ↦ by
        dsimp only [encToks]; have := length_le_encList encFormulaTok ts; omega) hlen
  exact ((headD (encA := encToks) (formulaToTokens .falsum)).comp hfold).of_enc_eq fun ts ↦ by
    change encToks (formulaToTokens (parseFormula ts)) = _
    unfold parseFormula; dsimp only [Function.comp_def]; rw [foldl_parseFormulaTokStep_eq]
    cases ts.foldr parseFormulaStep [] <;> rfl

/-- Total polynomial-degree decoder for `encFormula`. -/
def formulaDecoder : Decoder encFormula where
  decode bs := parseFormula ((Decoder.list formulaTokDecoder).decode bs)
  decode_enc φ := by
    change parseFormula ((Decoder.list formulaTokDecoder).decode
      (encList encFormulaTok (formulaToTokens φ))) = φ
    rw [(Decoder.list formulaTokDecoder).decode_enc, parseFormula_formulaToTokens]
  computable :=
    (computableInPolyTime_parseFormula.comp
      (Decoder.list formulaTokDecoder).computableInPolyTime).exists_degree

/-! ### Formula operations, clauses, and quantifier-prefix levels -/

/-- Biconditional `(a → b) ∧ (b → a)`. -/
@[expose] def formulaIff (a b : Formula ℕ) : Formula ℕ :=
  .and (.imp a b) (.imp b a)

/-- `formulaToTokens` on `formulaIff`. -/
@[simp] theorem formulaToTokens_formulaIff (a b : Formula ℕ) :
    formulaToTokens (formulaIff a b) =
      .inr (false, true) :: (.inr (true, true) :: (formulaToTokens a ++ formulaToTokens b) ++
        .inr (true, true) :: (formulaToTokens b ++ formulaToTokens a)) := rfl

/-- Evaluation of `formulaIff`. -/
@[simp] theorem eval_formulaIff (σ : ℕ → Bool) (a b : Formula ℕ) :
    (formulaIff a b).eval σ = (a.eval σ == b.eval σ) := by
  simp only [formulaIff, Proposition.eval_and_bool, Proposition.eval_imp_bool]
  cases a.eval σ <;> cases b.eval σ <;> rfl

/-- Boolean constant formula (`true ↦ ⊥ → ⊥`, `false ↦ ⊥`). -/
@[expose] def formulaBool (b : Bool) : Formula ℕ :=
  if b then Proposition.verum else .falsum

/-- `formulaBool true` is `Proposition.verum`. -/
@[simp] theorem formulaBool_true : formulaBool true = Proposition.verum := rfl

/-- `formulaBool false` is `.falsum`. -/
@[simp] theorem formulaBool_false : formulaBool false = .falsum := rfl

/-- Substitute every occurrence of atom `u` in `φ` by `formulaBool b`. -/
@[expose] def substAtomBool (φ : Formula ℕ) (u : ℕ) (b : Bool) : Formula ℕ :=
  φ.subst fun v ↦ if v == u then formulaBool b else .atom v

/-- `substAtomBool` on `.atom`. -/
@[simp] theorem substAtomBool_atom (x u : ℕ) (b : Bool) :
    substAtomBool (.atom x) u b = if x == u then formulaBool b else .atom x := rfl

/-- `substAtomBool` on `.falsum`. -/
@[simp] theorem substAtomBool_falsum (u : ℕ) (b : Bool) :
    substAtomBool .falsum u b = .falsum := rfl

/-- `substAtomBool` on `.and`. -/
@[simp] theorem substAtomBool_and (a c : Formula ℕ) (u : ℕ) (b : Bool) :
    substAtomBool (.and a c) u b = .and (substAtomBool a u b) (substAtomBool c u b) := rfl

/-- `substAtomBool` on `.or`. -/
@[simp] theorem substAtomBool_or (a c : Formula ℕ) (u : ℕ) (b : Bool) :
    substAtomBool (.or a c) u b = .or (substAtomBool a u b) (substAtomBool c u b) := rfl

/-- `substAtomBool` on `.imp`. -/
@[simp] theorem substAtomBool_imp (a c : Formula ℕ) (u : ℕ) (b : Bool) :
    substAtomBool (.imp a c) u b = .imp (substAtomBool a u b) (substAtomBool c u b) := rfl

/-- `substAtomBool` on `formulaIff`. -/
@[simp] theorem substAtomBool_formulaIff (a c : Formula ℕ) (u : ℕ) (b : Bool) :
    substAtomBool (formulaIff a c) u b = formulaIff (substAtomBool a u b) (substAtomBool c u b) :=
  rfl

/-- Collect all atoms occurring in `φ` (in prefix order, with multiplicity). -/
@[expose] def formulaVars : Formula ℕ → List ℕ
  | .atom x => [x]
  | .falsum => []
  | .and a b => formulaVars a ++ formulaVars b
  | .or a b => formulaVars a ++ formulaVars b
  | .imp a b => formulaVars a ++ formulaVars b

/-- `formulaVars` on `.atom`. -/
@[simp] theorem formulaVars_atom (x : ℕ) : formulaVars (.atom x) = [x] := rfl

/-- `formulaVars` on `.falsum`. -/
@[simp] theorem formulaVars_falsum : formulaVars .falsum = [] := rfl

/-- `formulaVars` on `.and`. -/
@[simp] theorem formulaVars_and (a b : Formula ℕ) :
    formulaVars (.and a b) = formulaVars a ++ formulaVars b := rfl

/-- `formulaVars` on `.or`. -/
@[simp] theorem formulaVars_or (a b : Formula ℕ) :
    formulaVars (.or a b) = formulaVars a ++ formulaVars b := rfl

/-- `formulaVars` on `.imp`. -/
@[simp] theorem formulaVars_imp (a b : Formula ℕ) :
    formulaVars (.imp a b) = formulaVars a ++ formulaVars b := rfl

/-- `formulaVars` on `Proposition.neg`. -/
theorem formulaVars_neg (a : Formula ℕ) :
    formulaVars (Proposition.neg a) = formulaVars a := List.append_nil _

/-- `formulaVars` on `Proposition.verum`. -/
@[simp] theorem formulaVars_verum : formulaVars Proposition.verum = [] := rfl

/-- `formulaVars` on `formulaIff`. -/
@[simp] theorem formulaVars_formulaIff (a b : Formula ℕ) :
    formulaVars (formulaIff a b) =
      formulaVars a ++ formulaVars b ++ (formulaVars b ++ formulaVars a) := rfl

/-- `formulaVars` on `formulaBool`. -/
@[simp] theorem formulaVars_formulaBool (b : Bool) : formulaVars (formulaBool b) = [] := by
  cases b <;> rfl

/-- `formulaVars` expressed directly on `formulaToTokens`. -/
theorem formulaVars_eq_filterMap (φ : Formula ℕ) :
    formulaVars φ = (formulaToTokens φ).filterMap (fun t ↦
      match t with | .inl x => some x | .inr _ => none) := by
  induction φ with
  | atom _ | falsum => rfl
  | and _ _ iha ihb | or _ _ iha ihb | imp _ _ iha ihb =>
    simp [formulaVars, formulaToTokens, iha, ihb]

/-- `substAtomBool` expressed directly on `formulaToTokens`. -/
theorem formulaToTokens_substAtomBool (φ : Formula ℕ) (u : ℕ) (b : Bool) :
    formulaToTokens (substAtomBool φ u b) =
      (formulaToTokens φ).flatMap fun t ↦
        match t with
        | .inl x => if x == u then formulaToTokens (formulaBool b) else [.inl x]
        | .inr c => [.inr c] := by
  induction φ with
  | atom x =>
    unfold substAtomBool Proposition.subst
    by_cases hxu : x = u <;> simp [formulaToTokens, hxu]
  | falsum => rfl
  | and _ _ iha ihb | or _ _ iha ihb | imp _ _ iha ihb => simp [iha, ihb]

/-- Semantics of `substAtomBool`: evaluating `substAtomBool φ u b` under `σ` equals evaluating
`φ` under `Function.update σ u b`. -/
theorem eval_substAtomBool (σ : ℕ → Bool) (φ : Formula ℕ) (u : ℕ) (b : Bool) :
    (substAtomBool φ u b).eval σ = φ.eval (Function.update σ u b) := by
  induction φ with
  | atom x =>
    unfold substAtomBool Proposition.subst
    by_cases hxu : x = u
    · subst hxu; cases b <;> simp [formulaBool, Proposition.verum]
    · simp [hxu]
  | falsum => rfl
  | and _ _ iha ihb | or _ _ iha ihb | imp _ _ iha ihb => simp [iha, ihb]

/-- Evaluation of `φ` depends only on atoms in `formulaVars φ`. -/
theorem eval_congr_formulaVars {φ : Formula ℕ} {σ₁ σ₂ : ℕ → Bool}
    (h : ∀ v ∈ formulaVars φ, σ₁ v = σ₂ v) : φ.eval σ₁ = φ.eval σ₂ := by
  induction φ with
  | atom x => exact h x (by simp)
  | falsum => rfl
  | and _ _ iha ihb | or _ _ iha ihb | imp _ _ iha ihb =>
    simp [iha (fun v hv ↦ h v (by simp [hv])), ihb (fun v hv ↦ h v (by simp [hv]))]

/-- Deduplicated clause-to-formula encoding using `eraseDupsBy (· == ·)`, computable in polynomial
time and semantically identical to `Clause.eval`. -/
@[expose] def clauseToFormula (c : Clause ℕ) : Formula ℕ :=
  imps ((c.eraseDupsBy (· == ·)).map Literal.negFormula) ⊥

private theorem mem_eraseDupsBy_beq_ef {α : Type*} [BEq α] [LawfulBEq α]
    (l : List α) (a : α) : a ∈ l.eraseDupsBy (· == ·) ↔ a ∈ l := by
  induction hl : l.length using Nat.strongRecOn generalizing l with
  | ind n ih =>
    cases l with
    | nil => simp
    | cons x t =>
      simp only [List.length_cons] at hl
      rw [List.eraseDupsBy_cons, List.mem_cons, List.mem_cons]
      by_cases hax : a = x
      · simp [hax]
      · simp only [hax, false_or]
        rw [ih _ ((List.length_filter_le _ t).trans_lt (by omega)) _ rfl, List.mem_filter]
        exact ⟨And.left, fun ha ↦ ⟨ha, by simp [hax]⟩⟩

/-- `clauseToFormula c` evaluates identically to `c.eval`. -/
theorem eval_clauseToFormula (σ : ℕ → Bool) (c : Clause ℕ) :
    (clauseToFormula c).eval σ = c.eval σ := by
  unfold clauseToFormula
  rw [eval_imps_bot, Clause.eval]
  simp only [List.any_map, Function.comp_def, Literal.eval_negFormula, Bool.not_not]
  exact Bool.eq_iff_iff.2 (by simp [List.any_eq_true, mem_eraseDupsBy_beq_ef])

/-- `clauseToFormula [] = ⊥`. -/
@[simp] theorem clauseToFormula_nil : clauseToFormula [] = ⊥ := rfl

private theorem eraseDupsBy_beq_of_nodup_ef {α : Type*} [BEq α] [LawfulBEq α] :
    ∀ {l : List α}, l.Nodup → l.eraseDupsBy (· == ·) = l
  | [], _ => rfl
  | a :: t, hnd => by
    obtain ⟨ha, ht⟩ := List.nodup_cons.1 hnd
    rw [List.eraseDupsBy_cons, List.filter_eq_self.2 (fun b hb ↦ by
      simp only [decide_eq_true_eq, beq_eq_false_iff_ne]; exact fun hba ↦ ha (hba ▸ hb)),
      eraseDupsBy_beq_of_nodup_ef ht]

private theorem nodup_eraseDupsBy_beq_ef {α : Type*} [BEq α] [LawfulBEq α] (l : List α) :
    (l.eraseDupsBy (· == ·)).Nodup := by
  induction hn : l.length using Nat.strongRecOn generalizing l with
  | ind n ih =>
    cases l with
    | nil => simp
    | cons a t =>
      simp only [List.length_cons] at hn; rw [List.eraseDupsBy_cons]
      refine List.nodup_cons.2 ⟨fun hmem ↦ ?_,
        ih _ ((List.length_filter_le _ _).trans_lt (by omega)) _ rfl⟩
      have := (List.mem_filter.1 ((mem_eraseDupsBy_beq_ef _ _).1 hmem)).2; simp at this

/-- Deduplicating a clause before `clauseToFormula` has no effect. -/
theorem clauseToFormula_eraseDupsBy (c : Clause ℕ) :
    clauseToFormula (c.eraseDupsBy (· == ·)) = clauseToFormula c := by
  unfold clauseToFormula; rw [eraseDupsBy_beq_of_nodup_ef (nodup_eraseDupsBy_beq_ef c)]

/-- On a duplicate-free clause, `clauseToFormula` skips deduplication. -/
theorem clauseToFormula_eq_of_nodup {c : Clause ℕ} (h : c.Nodup) :
    clauseToFormula c = imps (c.map Literal.negFormula) ⊥ := by
  unfold clauseToFormula; rw [eraseDupsBy_beq_of_nodup_ef h]

/-- Atoms occurring in `clauseToFormula c` are precisely variables of literals in `c`. -/
theorem mem_formulaVars_clauseToFormula {c : Clause ℕ} {v : ℕ} :
    v ∈ formulaVars (clauseToFormula c) ↔ ∃ b, (v, b) ∈ c := by
  have hfv : ∀ l : List (Formula ℕ), formulaVars (imps l ⊥) = l.flatMap formulaVars := fun l ↦ by
    induction l with | nil => rfl | cons _ _ ih => simp [imps_cons, ih]
  unfold clauseToFormula; rw [hfv, List.mem_flatMap]
  constructor
  · rintro ⟨_, hfm, hv⟩
    obtain ⟨⟨w, b⟩, hl, rfl⟩ := List.mem_map.1 hfm
    have hvw : v = w := by
      cases b <;> simpa [Literal.negFormula, Proposition.neg, formulaVars] using hv
    exact ⟨b, hvw ▸ (mem_eraseDupsBy_beq_ef c (w, b)).1 hl⟩
  · rintro ⟨b, hb⟩
    refine ⟨Literal.negFormula (v, b),
      List.mem_map.2 ⟨(v, b), (mem_eraseDupsBy_beq_ef c (v, b)).2 hb, rfl⟩, ?_⟩
    cases b <;> simp [Literal.negFormula, Proposition.neg]

/-- Token-length upper bound for `clauseToFormula c`. -/
theorem length_formulaToTokens_clauseToFormula_le (c : Clause ℕ) :
    (formulaToTokens (clauseToFormula c)).length ≤ 4 * c.length + 1 := by
  have h1 : ∀ l : Clause ℕ,
      (formulaToTokens (imps (l.map Literal.negFormula) ⊥)).length ≤ 4 * l.length + 1 := fun l ↦ by
    induction l with
    | nil => decide
    | cons x t ih =>
      have hx : (formulaToTokens x.negFormula).length ≤ 3 := by
        rcases x with ⟨_, b⟩
        cases b <;> simp [Literal.negFormula, Proposition.neg, formulaToTokens]
      simp only [List.map_cons, imps_cons, formulaToTokens_imp, List.length_cons,
        List.length_append]; omega
  have hsub : ∀ l : Clause ℕ, (l.eraseDupsBy (· == ·)).length ≤ l.length := fun l ↦ by
    induction hn : l.length using Nat.strongRecOn generalizing l with
    | ind n ih =>
      cases l with
      | nil => simp
      | cons x t =>
        simp only [List.length_cons] at hn; rw [List.eraseDupsBy_cons, List.length_cons]
        have hfl : (t.filter fun b ↦ decide ((b == x) = false)).length ≤ t.length :=
          List.length_filter_le _ t
        have hstep := Nat.succ_le_succ ((ih _ (hfl.trans_lt (by omega)) _ rfl).trans hfl)
        omega
  unfold clauseToFormula; exact (h1 _).trans (by have := hsub c; omega)

/-- Prefix level of variable `v` in `Φ`: `2 * k + 1` where `k` is the 0-based quantifier-block index
containing `v` (`0` if absent). Odd levels reserve even levels `2 * k` for extension variables that
strictly precede universal block `k`. -/
@[expose] def pcnfVarLevel (Φ : PCNF) (v : ℕ) : ℕ :=
  match Φ.qprefix.findIdx? fun blk ↦ blk.2.any (· == v) with
  | some k => 2 * k + 1
  | none => 0

/-- Every variable in block `k` has `pcnfVarLevel Φ v = 2 * k + 1` in a well-formed `PCNF`. -/
theorem pcnfVarLevel_eq_of_mem_block {Φ : PCNF} (hwf : Φ.WellFormed) {k : ℕ}
    (hk : k < Φ.qprefix.length) {v : ℕ} (hv : v ∈ (Φ.qprefix[k]).2) :
    pcnfVarLevel Φ v = 2 * k + 1 := by
  unfold pcnfVarLevel
  have hfind : Φ.qprefix.findIdx? (fun blk ↦ blk.2.any (· == v)) = some k := by
    rw [List.findIdx?_eq_some_iff_findIdx_eq]
    refine ⟨hk, ?_⟩
    have hex : ∃ blk ∈ Φ.qprefix, blk.2.any (· == v) = true :=
      ⟨Φ.qprefix[k], List.getElem_mem hk, List.any_eq_true.2 ⟨v, hv, by simp⟩⟩
    have hlt := List.findIdx_lt_length_of_exists hex
    obtain ⟨w, hw, hwe⟩ := List.any_eq_true.1 (List.findIdx_getElem (w := hlt))
    exact hwf.block_index_unique hlt hk (beq_iff_eq.1 hwe ▸ hw) hv
  rw [hfind]

/-- `Φ.Precedes x y` implies `pcnfVarLevel Φ x < pcnfVarLevel Φ y`. -/
theorem pcnfVarLevel_lt_of_precedes {Φ : PCNF} (hwf : Φ.WellFormed) {x y : ℕ}
    (h : Φ.Precedes x y) : pcnfVarLevel Φ x < pcnfVarLevel Φ y := by
  obtain ⟨i, j, hi, hj, hij, hx, hy⟩ := h
  rw [pcnfVarLevel_eq_of_mem_block hwf hi hx, pcnfVarLevel_eq_of_mem_block hwf hj hy]; omega

/-- Every `v ∈ Φ.vars` has positive `pcnfVarLevel Φ v`. -/
theorem pcnfVarLevel_pos_of_mem_vars {Φ : PCNF} (hwf : Φ.WellFormed) {v : ℕ}
    (hv : v ∈ Φ.vars) : 0 < pcnfVarLevel Φ v := by
  obtain ⟨blk, hblk, hvb⟩ := PCNF.mem_vars_iff.1 hv
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hblk
  rw [pcnfVarLevel_eq_of_mem_block hwf hk hvb]; omega

/-! ### `QBF-eFrege` steps and polynomial-time verifier -/

/-- Explicit witness tag for the nine `Cslib.Logic.PL.Frege.IsAxiom` schemes. -/
inductive FregeAxiomTag : Type where
  /-- `φ → (ψ → φ)`. -/
  | k (φ ψ : Formula ℕ)
  /-- `(φ → (ψ → χ)) → ((φ → ψ) → (φ → χ))`. -/
  | s (φ ψ χ : Formula ℕ)
  /-- `¬¬φ → φ`. -/
  | dne (φ : Formula ℕ)
  /-- `φ ∧ ψ → φ`. -/
  | andElimL (φ ψ : Formula ℕ)
  /-- `φ ∧ ψ → ψ`. -/
  | andElimR (φ ψ : Formula ℕ)
  /-- `φ → (ψ → φ ∧ ψ)`. -/
  | andIntro (φ ψ : Formula ℕ)
  /-- `φ → φ ∨ ψ`. -/
  | orIntroL (φ ψ : Formula ℕ)
  /-- `ψ → φ ∨ ψ`. -/
  | orIntroR (φ ψ : Formula ℕ)
  /-- `(φ → χ) → ((ψ → χ) → (φ ∨ ψ → χ))`. -/
  | orElim (φ ψ χ : Formula ℕ)
  deriving DecidableEq

/-- Formula denoted by a `FregeAxiomTag`. -/
@[expose] def FregeAxiomTag.formula : FregeAxiomTag → Formula ℕ
  | .k φ ψ => .imp φ (.imp ψ φ)
  | .s φ ψ χ => .imp (.imp φ (.imp ψ χ)) (.imp (.imp φ ψ) (.imp φ χ))
  | .dne φ => .imp (Proposition.neg (Proposition.neg φ)) φ
  | .andElimL φ ψ => .imp (.and φ ψ) φ
  | .andElimR φ ψ => .imp (.and φ ψ) ψ
  | .andIntro φ ψ => .imp φ (.imp ψ (.and φ ψ))
  | .orIntroL φ ψ => .imp φ (.or φ ψ)
  | .orIntroR φ ψ => .imp ψ (.or φ ψ)
  | .orElim φ ψ χ => .imp (.imp φ χ) (.imp (.imp ψ χ) (.imp (.or φ ψ) χ))

/-- `FregeAxiomTag.formula` on `.k`. -/
@[simp] theorem FregeAxiomTag.formula_k (φ ψ : Formula ℕ) :
    (FregeAxiomTag.k φ ψ).formula = .imp φ (.imp ψ φ) := rfl

/-- `FregeAxiomTag.formula` on `.s`. -/
@[simp] theorem FregeAxiomTag.formula_s (φ ψ χ : Formula ℕ) :
    (FregeAxiomTag.s φ ψ χ).formula = .imp (.imp φ (.imp ψ χ)) (.imp (.imp φ ψ) (.imp φ χ)) := rfl

/-- `FregeAxiomTag.formula` on `.dne`. -/
@[simp] theorem FregeAxiomTag.formula_dne (φ : Formula ℕ) :
    (FregeAxiomTag.dne φ).formula = .imp (Proposition.neg (Proposition.neg φ)) φ := rfl

/-- `FregeAxiomTag.formula` on `.andElimL`. -/
@[simp] theorem FregeAxiomTag.formula_andElimL (φ ψ : Formula ℕ) :
    (FregeAxiomTag.andElimL φ ψ).formula = .imp (.and φ ψ) φ := rfl

/-- `FregeAxiomTag.formula` on `.andElimR`. -/
@[simp] theorem FregeAxiomTag.formula_andElimR (φ ψ : Formula ℕ) :
    (FregeAxiomTag.andElimR φ ψ).formula = .imp (.and φ ψ) ψ := rfl

/-- `FregeAxiomTag.formula` on `.andIntro`. -/
@[simp] theorem FregeAxiomTag.formula_andIntro (φ ψ : Formula ℕ) :
    (FregeAxiomTag.andIntro φ ψ).formula = .imp φ (.imp ψ (.and φ ψ)) := rfl

/-- `FregeAxiomTag.formula` on `.orIntroL`. -/
@[simp] theorem FregeAxiomTag.formula_orIntroL (φ ψ : Formula ℕ) :
    (FregeAxiomTag.orIntroL φ ψ).formula = .imp φ (.or φ ψ) := rfl

/-- `FregeAxiomTag.formula` on `.orIntroR`. -/
@[simp] theorem FregeAxiomTag.formula_orIntroR (φ ψ : Formula ℕ) :
    (FregeAxiomTag.orIntroR φ ψ).formula = .imp ψ (.or φ ψ) := rfl

/-- `FregeAxiomTag.formula` on `.orElim`. -/
@[simp] theorem FregeAxiomTag.formula_orElim (φ ψ χ : Formula ℕ) :
    (FregeAxiomTag.orElim φ ψ χ).formula =
      .imp (.imp φ χ) (.imp (.imp ψ χ) (.imp (.or φ ψ) χ)) := rfl

/-- Every `FregeAxiomTag.formula` satisfies `Frege.IsAxiom`. -/
theorem FregeAxiomTag.isAxiom (t : FregeAxiomTag) : Frege.IsAxiom t.formula := by
  cases t <;> constructor

/-- Sum encoding target type for `FregeAxiomTag`. -/
abbrev FregeAxiomTagSum : Type :=
  (Formula ℕ × Formula ℕ) ⊕ ((Formula ℕ × (Formula ℕ × Formula ℕ)) ⊕
    (Formula ℕ ⊕ ((Formula ℕ × Formula ℕ) ⊕ ((Formula ℕ × Formula ℕ) ⊕
      ((Formula ℕ × Formula ℕ) ⊕ ((Formula ℕ × Formula ℕ) ⊕
        ((Formula ℕ × Formula ℕ) ⊕ (Formula ℕ × (Formula ℕ × Formula ℕ)))))))))

/-- Convert a `FregeAxiomTag` to its sum representation. -/
@[expose] def FregeAxiomTag.toSum : FregeAxiomTag → FregeAxiomTagSum
  | .k a b => .inl (a, b)
  | .s a b c => .inr (.inl (a, (b, c)))
  | .dne a => .inr (.inr (.inl a))
  | .andElimL a b => .inr (.inr (.inr (.inl (a, b))))
  | .andElimR a b => .inr (.inr (.inr (.inr (.inl (a, b)))))
  | .andIntro a b => .inr (.inr (.inr (.inr (.inr (.inl (a, b))))))
  | .orIntroL a b => .inr (.inr (.inr (.inr (.inr (.inr (.inl (a, b)))))))
  | .orIntroR a b => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (a, b))))))))
  | .orElim a b c => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (a, (b, c)))))))))

private def FregeAxiomTag.ofSum : FregeAxiomTagSum → FregeAxiomTag
  | .inl (a, b) => .k a b
  | .inr (.inl (a, (b, c))) => .s a b c
  | .inr (.inr (.inl a)) => .dne a
  | .inr (.inr (.inr (.inl (a, b)))) => .andElimL a b
  | .inr (.inr (.inr (.inr (.inl (a, b))))) => .andElimR a b
  | .inr (.inr (.inr (.inr (.inr (.inl (a, b)))))) => .andIntro a b
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl (a, b))))))) => .orIntroL a b
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (a, b)))))))) => .orIntroR a b
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (a, (b, c))))))))) => .orElim a b c

private theorem FregeAxiomTag.ofSum_toSum (t : FregeAxiomTag) : ofSum (toSum t) = t := by
  cases t <;> rfl

private theorem FregeAxiomTag.toSum_ofSum (t : FregeAxiomTagSum) : toSum (ofSum t) = t := by
  rcases t with ⟨_, _⟩ | ⟨_, _, _⟩ | _ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _,
    _⟩ <;> rfl

/-- Sum-level bit-string encoding for `FregeAxiomTag`. -/
abbrev encFregeAxiomTagSum : FregeAxiomTagSum ↪ List Bool :=
  let ep := encPair encFormula encFormula; let et := encPair encFormula ep
  encSum ep (encSum et (encSum encFormula
    (encSum ep (encSum ep (encSum ep (encSum ep (encSum ep et)))))))

/-- Injective bit-string encoding of `FregeAxiomTag`. -/
@[expose] def encFregeAxiomTag : FregeAxiomTag ↪ List Bool :=
  (⟨FregeAxiomTag.toSum, fun a b h ↦ by
    have := congrArg FregeAxiomTag.ofSum h; simpa [FregeAxiomTag.ofSum_toSum] using this⟩ :
      FregeAxiomTag ↪ FregeAxiomTagSum).trans encFregeAxiomTagSum

/-- Decoder for `FregeAxiomTag`. -/
def fregeAxiomTagDecoder : Decoder encFregeAxiomTag :=
  let fp := formulaDecoder.pair formulaDecoder; let ft := formulaDecoder.pair fp
  (fp.sum (ft.sum (formulaDecoder.sum (fp.sum (fp.sum (fp.sum (fp.sum (fp.sum ft)))))))).map
    FregeAxiomTag.ofSum FregeAxiomTag.toSum FregeAxiomTag.ofSum_toSum
    (fun a ↦ congrArg encFregeAxiomTagSum (FregeAxiomTag.toSum_ofSum a))

/-- Inference step of `QBF-eFrege` (`eFrege + ∀-Red`). -/
inductive QBFeFregeStep : Type where
  /-- Matrix axiom clause `Φ.matrix[aIdx]`. -/
  | hyp (aIdx : ℕ)
  /-- Propositional Frege axiom scheme instance. -/
  | ax (tag : FregeAxiomTag)
  /-- Modus ponens from lines `i` (`φ`) and `j` (`φ → ψ`). -/
  | mp (i j : ℕ)
  /-- Fresh extension variable `e` at prefix level `lv` with definition `e ↔ θ`. -/
  | ext (e lv : ℕ) (θ : Formula ℕ)
  /-- Universal reduction of universal variable `u` to `b` in earlier line `idx`. -/
  | univRed (idx u : ℕ) (b : Bool)
  deriving DecidableEq

/-- Sum encoding target type for `QBFeFregeStep`. -/
abbrev QBFeFregeStepSum : Type :=
  ℕ ⊕ (FregeAxiomTag ⊕ ((ℕ × ℕ) ⊕ (((ℕ × ℕ) × Formula ℕ) ⊕ ((ℕ × ℕ) × Bool))))

/-- Convert a `QBFeFregeStep` to its sum representation. -/
@[expose] def QBFeFregeStep.toSum : QBFeFregeStep → QBFeFregeStepSum
  | .hyp a => .inl a
  | .ax t => .inr (.inl t)
  | .mp i j => .inr (.inr (.inl (i, j)))
  | .ext e lv θ => .inr (.inr (.inr (.inl ((e, lv), θ))))
  | .univRed idx u b => .inr (.inr (.inr (.inr ((idx, u), b))))

private def QBFeFregeStep.ofSum : QBFeFregeStepSum → QBFeFregeStep
  | .inl a => .hyp a
  | .inr (.inl t) => .ax t
  | .inr (.inr (.inl (i, j))) => .mp i j
  | .inr (.inr (.inr (.inl ((e, lv), θ)))) => .ext e lv θ
  | .inr (.inr (.inr (.inr ((idx, u), b)))) => .univRed idx u b

private theorem QBFeFregeStep.ofSum_toSum (s : QBFeFregeStep) : ofSum (toSum s) = s := by
  cases s <;> rfl

private theorem QBFeFregeStep.toSum_ofSum (s : QBFeFregeStepSum) : toSum (ofSum s) = s := by
  rcases s with _ | _ | ⟨_, _⟩ | ⟨⟨_, _⟩, _⟩ | ⟨⟨_, _⟩, _⟩ <;> rfl

/-- Sum-level bit-string encoding for `QBFeFregeStep`. -/
abbrev encQBFeFregeStepSum : QBFeFregeStepSum ↪ List Bool :=
  encSum encNat (encSum encFregeAxiomTag (encSum (encPair encNat encNat)
    (encSum (encPair (encPair encNat encNat) encFormula)
      (encPair (encPair encNat encNat) encBool))))

/-- Injective bit-string encoding of `QBFeFregeStep`. -/
@[expose] def encQBFeFregeStep : QBFeFregeStep ↪ List Bool :=
  (⟨QBFeFregeStep.toSum, fun a b h ↦ by
    have := congrArg QBFeFregeStep.ofSum h; simpa [QBFeFregeStep.ofSum_toSum] using this⟩ :
      QBFeFregeStep ↪ QBFeFregeStepSum).trans encQBFeFregeStepSum

/-- Decoder for `QBFeFregeStep`. -/
def qbfEFregeStepDecoder : Decoder encQBFeFregeStep :=
  (Decoder.nat.sum
    (fregeAxiomTagDecoder.sum
      ((Decoder.nat.pair Decoder.nat).sum
        (((Decoder.nat.pair Decoder.nat).pair formulaDecoder).sum
          ((Decoder.nat.pair Decoder.nat).pair Decoder.bool))))).map
    QBFeFregeStep.ofSum QBFeFregeStep.toSum QBFeFregeStep.ofSum_toSum
    (fun a ↦ congrArg encQBFeFregeStepSum (QBFeFregeStep.toSum_ofSum a))

/-- Encoding of a `QBF-eFrege` derivation line `Formula ℕ × QBFeFregeStep`. -/
abbrev encQBFeFregeEntry : (Formula ℕ × QBFeFregeStep) ↪ List Bool :=
  encPair encFormula encQBFeFregeStep

/-- Decoder for a `QBF-eFrege` derivation line. -/
def qbfEFregeEntryDecoder : Decoder encQBFeFregeEntry :=
  formulaDecoder.pair qbfEFregeStepDecoder

/-- Bit-encoding length bound for a Frege axiom step from a uniform subformula bound `B`. -/
theorem length_encQBFeFregeStep_ax_le_of_bound (t : FregeAxiomTag) {B : ℕ}
    (h : ∀ a : Formula ℕ, (∀ v ∈ formulaVars a, v ∈ formulaVars t.formula) →
      (formulaToTokens a).length ≤ (formulaToTokens t.formula).length →
      (encFormula a).length ≤ B) :
    (encQBFeFregeStep (.ax t)).length ≤ 10 * B + 30 := by
  change (encFregeAxiomTagSum t.toSum).length + 2 ≤ 10 * B + 30
  cases t with
  | k a b | andElimL a b | andElimR a b | andIntro a b | orIntroL a b | orIntroR a b =>
    have ha := h a (fun v hv ↦ by simp [hv]) (by simp; omega)
    have hb := h b (fun v hv ↦ by simp [hv]) (by simp; omega)
    simp only [FregeAxiomTag.toSum, encFregeAxiomTagSum, encSum, Function.Embedding.coeFn_mk,
      Sum.elim_inl, Sum.elim_inr, List.length_cons, length_encPair]; omega
  | s a b c | orElim a b c =>
    have ha := h a (fun v hv ↦ by simp [hv]) (by simp; omega)
    have hb := h b (fun v hv ↦ by simp [hv]) (by simp; omega)
    have hc := h c (fun v hv ↦ by simp [hv]) (by simp; omega)
    simp only [FregeAxiomTag.toSum, encFregeAxiomTagSum, encSum, Function.Embedding.coeFn_mk,
      Sum.elim_inl, Sum.elim_inr, List.length_cons, length_encPair]; omega
  | dne a =>
    have ha := h a (fun v hv ↦ by simp [hv]) (by simp; omega)
    simp only [FregeAxiomTag.toSum, encFregeAxiomTagSum, encSum, Function.Embedding.coeFn_mk,
      Sum.elim_inl, Sum.elim_inr, List.length_cons]; omega

/-- Prefix of extension variables `(e, lv)` declared in lines strictly before `idx`. -/
@[expose] def extVarsBefore (ls : List (Formula ℕ × QBFeFregeStep)) (idx : ℕ) : List (ℕ × ℕ) :=
  (ls.take idx).filterMap fun p ↦
    match p.2 with
    | .ext e lv _ => some (e, lv)
    | _ => none

/-- `extVarsBefore ls 0 = []`. -/
@[simp] theorem extVarsBefore_zero (ls : List (Formula ℕ × QBFeFregeStep)) :
    extVarsBefore ls 0 = [] := rfl

/-- `extVarsBefore` on a single `.ext` line. -/
@[simp] theorem extVarsBefore_singleton_ext (φ θ : Formula ℕ) (e lv : ℕ) :
    extVarsBefore [(φ, .ext e lv θ)] 1 = [(e, lv)] := rfl

/-- `extVarsBefore` on a prefix of an appended list. -/
theorem extVarsBefore_append_of_le (ls ext : List (Formula ℕ × QBFeFregeStep)) {idx : ℕ}
    (h : idx ≤ ls.length) : extVarsBefore (ls ++ ext) idx = extVarsBefore ls idx := by
  unfold extVarsBefore; rw [List.take_append_of_le_length h]

/-- `extVarsBefore` over the full length distributes over append. -/
theorem extVarsBefore_append_full (ls ext : List (Formula ℕ × QBFeFregeStep)) :
    extVarsBefore (ls ++ ext) (ls ++ ext).length =
      extVarsBefore ls ls.length ++ extVarsBefore ext ext.length := by
  unfold extVarsBefore
  rw [List.take_length, List.take_length, List.take_length, List.filterMap_append]

/-- `extVarsBefore` is empty when no line in `ls.take idx` is `.ext`. -/
theorem extVarsBefore_eq_nil_of_no_ext {ls : List (Formula ℕ × QBFeFregeStep)} {idx : ℕ}
    (h : ∀ p ∈ ls.take idx, ∀ e lv θ, p.2 ≠ .ext e lv θ) :
    extVarsBefore ls idx = [] := by
  unfold extVarsBefore
  refine List.filterMap_eq_nil_iff.2 fun p hp ↦ ?_
  cases hs : p.2 <;> [rfl; rfl; rfl; exact absurd hs (h p hp _ _ _); rfl]

/-- Appending extension-free lines preserves `extVarsBefore` over the full list. -/
theorem extVarsBefore_append_of_no_ext {a c : List (Formula ℕ × QBFeFregeStep)}
    (hc : ∀ e ∈ c, ∀ x lv θ, e.2 ≠ .ext x lv θ) :
    extVarsBefore (a ++ c) (a ++ c).length = extVarsBefore a a.length := by
  rw [extVarsBefore_append_full,
    extVarsBefore_eq_nil_of_no_ext (ls := c) (idx := c.length) (by rw [List.take_length]; exact hc),
    List.append_nil]

/-- Stepping `extVarsBefore` from `k` to `k + 1`. -/
theorem extVarsBefore_succ {ls : List (Formula ℕ × QBFeFregeStep)} {k : ℕ} (hk : k < ls.length) :
    extVarsBefore ls (k + 1) = extVarsBefore ls k ++
      match (ls[k]).2 with | .ext e lv _ => [(e, lv)] | _ => [] := by
  unfold extVarsBefore
  rw [List.take_succ_eq_append_getElem hk, List.filterMap_append, List.filterMap_cons,
    List.filterMap_nil]
  cases (ls[k]).2 <;> simp

/-- Membership characterization of `extVarsBefore`. -/
theorem mem_extVarsBefore_iff {ls : List (Formula ℕ × QBFeFregeStep)} {idx e lv : ℕ} :
    (e, lv) ∈ extVarsBefore ls idx ↔ ∃ p ∈ ls.take idx, ∃ θ, p.2 = .ext e lv θ := by
  unfold extVarsBefore; rw [List.mem_filterMap]
  constructor
  · rintro ⟨p, hp, hfm⟩
    cases hs : p.2 <;> rw [hs] at hfm <;>
      simp only [reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hfm
    obtain ⟨rfl, rfl⟩ := hfm; exact ⟨p, hp, _, hs⟩
  · rintro ⟨p, hp, θ, hs⟩; exact ⟨p, hp, by rw [hs]⟩

/-- Level of variable `v` in `Φ` augmented with earlier extension variables `exts`. -/
@[expose] def varLevelWithExt (Φ : PCNF) (exts : List (ℕ × ℕ)) (v : ℕ) : ℕ :=
  match exts.find? fun p ↦ p.1 == v with
  | some p => p.2
  | none => pcnfVarLevel Φ v

/-- `varLevelWithExt` with no extension variables reduces to `pcnfVarLevel`. -/
@[simp] theorem varLevelWithExt_nil (Φ : PCNF) (v : ℕ) :
    varLevelWithExt Φ [] v = pcnfVarLevel Φ v := rfl

/-- `varLevelWithExt` when `v` is found in `exts`. -/
theorem varLevelWithExt_eq_of_find?_eq_some {Φ : PCNF} {exts : List (ℕ × ℕ)} {v : ℕ}
    {p : ℕ × ℕ} (h : exts.find? (fun q ↦ q.1 == v) = some p) :
    varLevelWithExt Φ exts v = p.2 := by
  unfold varLevelWithExt; rw [h]

/-- `varLevelWithExt` when `v` does not occur in `exts`. -/
theorem varLevelWithExt_eq_of_not_mem {Φ : PCNF} {exts : List (ℕ × ℕ)} {v : ℕ}
    (h : ∀ p ∈ exts, p.1 ≠ v) : varLevelWithExt Φ exts v = pcnfVarLevel Φ v := by
  unfold varLevelWithExt
  rw [List.find?_eq_none.2 fun p hp ↦ by simp [h p hp]]

/-- Appending extension variables disjoint from `v` preserves `varLevelWithExt`. -/
theorem varLevelWithExt_append_left {Φ : PCNF} {exts₁ exts₂ : List (ℕ × ℕ)} {v : ℕ}
    (h : ∀ p ∈ exts₂, p.1 ≠ v) :
    varLevelWithExt Φ (exts₁ ++ exts₂) v = varLevelWithExt Φ exts₁ v := by
  unfold varLevelWithExt; rw [List.find?_append]
  cases exts₁.find? (fun p ↦ p.1 == v) with
  | some _ => rfl
  | none => rw [Option.none_or, List.find?_eq_none.2 fun p hp ↦ by simp [h p hp]]

/-- Boolean check that variable `v` is an original variable of `Φ` or an earlier extension variable
in `exts`. -/
@[expose] def varDefinedWithExtB (Φ : PCNF) (exts : List (ℕ × ℕ)) (v : ℕ) : Bool :=
  decide (v ∈ Φ.vars) || exts.any fun p ↦ p.1 == v

/-- Characterization of `varDefinedWithExtB Φ exts v = true`. -/
theorem varDefinedWithExtB_eq_true_iff {Φ : PCNF} {exts : List (ℕ × ℕ)} {v : ℕ} :
    varDefinedWithExtB Φ exts v = true ↔ v ∈ Φ.vars ∨ ∃ p ∈ exts, p.1 = v := by
  simp [varDefinedWithExtB]

/-- `varDefinedWithExtB` with no extension variables. -/
@[simp] theorem varDefinedWithExtB_nil (Φ : PCNF) (v : ℕ) :
    varDefinedWithExtB Φ [] v = decide (v ∈ Φ.vars) := by
  simp [varDefinedWithExtB]

/-- `varDefinedWithExtB` is monotone under appending extension variables. -/
theorem varDefinedWithExtB_append_left {Φ : PCNF} {exts₁ exts₂ : List (ℕ × ℕ)} {v : ℕ}
    (h : varDefinedWithExtB Φ exts₁ v = true) :
    varDefinedWithExtB Φ (exts₁ ++ exts₂) v = true := by
  rw [varDefinedWithExtB_eq_true_iff] at h ⊢
  exact h.imp_right fun ⟨p, hp, hpe⟩ ↦ ⟨p, List.mem_append_left _ hp, hpe⟩

/-- Boolean step verifier for `QBF-eFrege` at line index `idx`. -/
@[expose] def checkQBFeFregeStepB (Φ : PCNF) (ls : List (Formula ℕ × QBFeFregeStep)) (idx : ℕ)
    (entry : Formula ℕ × QBFeFregeStep) : Bool :=
  let φ := entry.1
  let exts := extVarsBefore ls idx
  match entry.2 with
  | .hyp aIdx =>
    decide (aIdx < Φ.matrix.length) && decide (φ = clauseToFormula (Φ.matrix.getD aIdx []))
  | .ax tag =>
    decide (φ = tag.formula)
  | .mp i j =>
    let ψ₁ := (ls.getD i (.falsum, .hyp 0)).1
    let ψ₂ := (ls.getD j (.falsum, .hyp 0)).1
    decide (i < idx) && decide (j < idx) && decide (ψ₂ = .imp ψ₁ φ)
  | .ext e lv θ =>
    decide (e ∉ Φ.vars) && !(exts.any fun p ↦ p.1 == e) &&
      ((ls.take idx).all fun p ↦ decide (e ∉ formulaVars p.1)) &&
      decide (e ∉ formulaVars θ) &&
      ((formulaVars θ).all fun v ↦
        varDefinedWithExtB Φ exts v && decide (varLevelWithExt Φ exts v ≤ lv)) &&
      decide (φ = formulaIff (.atom e) θ)
  | .univRed i u b =>
    let ψ := (ls.getD i (.falsum, .hyp 0)).1
    decide (i < idx) && decide (u ∈ Φ.univVars) &&
      ((formulaVars ψ).all fun v ↦
        decide (v = u) || decide (v ∈ Φ.univVars) ||
          (varDefinedWithExtB Φ exts v && decide (varLevelWithExt Φ exts v < pcnfVarLevel Φ u))) &&
      decide (φ = substAtomBool ψ u b)

/-- Step-check equation for `.hyp`. -/
theorem checkQBFeFregeStepB_hyp (Φ : PCNF) (ls : List (Formula ℕ × QBFeFregeStep)) (idx : ℕ)
    (φ : Formula ℕ) (aIdx : ℕ) :
    checkQBFeFregeStepB Φ ls idx (φ, .hyp aIdx) =
      (decide (aIdx < Φ.matrix.length) &&
        decide (φ = clauseToFormula (Φ.matrix.getD aIdx []))) := rfl

/-- Step-check equation for `.ax`. -/
@[simp] theorem checkQBFeFregeStepB_ax (Φ : PCNF) (ls : List (Formula ℕ × QBFeFregeStep))
    (idx : ℕ) (φ : Formula ℕ) (tag : FregeAxiomTag) :
    checkQBFeFregeStepB Φ ls idx (φ, .ax tag) = decide (φ = tag.formula) := rfl

/-- Step-check equation for `.mp`. -/
theorem checkQBFeFregeStepB_mp (Φ : PCNF) (ls : List (Formula ℕ × QBFeFregeStep)) (idx : ℕ)
    (φ : Formula ℕ) (i j : ℕ) :
    checkQBFeFregeStepB Φ ls idx (φ, .mp i j) =
      (decide (i < idx) && decide (j < idx) &&
        decide ((ls.getD j (.falsum, .hyp 0)).1 = .imp (ls.getD i (.falsum, .hyp 0)).1 φ)) := rfl

/-- Step-check equation for `.ext`. -/
theorem checkQBFeFregeStepB_ext (Φ : PCNF) (ls : List (Formula ℕ × QBFeFregeStep)) (idx : ℕ)
    (φ : Formula ℕ) (e lv : ℕ) (θ : Formula ℕ) :
    checkQBFeFregeStepB Φ ls idx (φ, .ext e lv θ) =
      (decide (e ∉ Φ.vars) && !((extVarsBefore ls idx).any fun p ↦ p.1 == e) &&
        ((ls.take idx).all fun p ↦ decide (e ∉ formulaVars p.1)) &&
        decide (e ∉ formulaVars θ) &&
        ((formulaVars θ).all fun v ↦
          varDefinedWithExtB Φ (extVarsBefore ls idx) v &&
            decide (varLevelWithExt Φ (extVarsBefore ls idx) v ≤ lv)) &&
        decide (φ = formulaIff (.atom e) θ)) := rfl

/-- Step-check equation for `.univRed`. -/
theorem checkQBFeFregeStepB_univRed (Φ : PCNF) (ls : List (Formula ℕ × QBFeFregeStep)) (idx : ℕ)
    (φ : Formula ℕ) (i u : ℕ) (b : Bool) :
    checkQBFeFregeStepB Φ ls idx (φ, .univRed i u b) =
      (let ψ := (ls.getD i (.falsum, .hyp 0)).1
       decide (i < idx) && decide (u ∈ Φ.univVars) &&
         ((formulaVars ψ).all fun v ↦
           decide (v = u) || decide (v ∈ Φ.univVars) ||
             (varDefinedWithExtB Φ (extVarsBefore ls idx) v &&
               decide (varLevelWithExt Φ (extVarsBefore ls idx) v < pcnfVarLevel Φ u))) &&
         decide (φ = substAtomBool ψ u b)) := rfl

/-- Boolean verifier for a `QBF-eFrege` refutation of `Φ`. -/
@[expose] def checkQBFeFregeDerivB (Φ : PCNF) (ls : List (Formula ℕ × QBFeFregeStep)) : Bool :=
  Φ.wellFormedB && !ls.isEmpty &&
    (ls.zipIdx.all fun p ↦ checkQBFeFregeStepB Φ ls p.2 p.1) &&
    decide ((ls.getD (ls.length - 1) (.falsum, .hyp 0)).1 = ⊥)

/-- Predicate expressing that every line of `ls` passes `checkQBFeFregeStepB`. -/
@[expose] def IsQBFeFregeDeriv (Φ : PCNF) (ls : List (Formula ℕ × QBFeFregeStep)) : Prop :=
  ∀ p ∈ ls.zipIdx, checkQBFeFregeStepB Φ ls p.2 p.1 = true

/-- Structural characterization of `checkQBFeFregeDerivB Φ ls = true`. -/
theorem checkQBFeFregeDerivB_eq_true_iff {Φ : PCNF} {ls : List (Formula ℕ × QBFeFregeStep)} :
    checkQBFeFregeDerivB Φ ls = true ↔
      Φ.WellFormed ∧ ls ≠ [] ∧ IsQBFeFregeDeriv Φ ls ∧
        (ls.getD (ls.length - 1) (.falsum, .hyp 0)).1 = ⊥ := by
  unfold checkQBFeFregeDerivB IsQBFeFregeDeriv
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true, decide_eq_true_eq, PCNF.wellFormedB_eq_true_iff, and_assoc]

/-- Appending one valid `QBF-eFrege` step preserves `IsQBFeFregeDeriv`. -/
theorem IsQBFeFregeDeriv.append_step {Φ : PCNF} {ls : List (Formula ℕ × QBFeFregeStep)}
    {e : Formula ℕ × QBFeFregeStep} (h : IsQBFeFregeDeriv Φ ls)
    (hs : checkQBFeFregeStepB Φ (ls ++ [e]) ls.length e = true) :
    IsQBFeFregeDeriv Φ (ls ++ [e]) := by
  intro p hp
  rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff] at hp
  obtain ⟨hi, hpi⟩ := hp
  by_cases hlt : p.2 < ls.length
  · have hpe : p.1 = ls[p.2] := by rw [List.getElem_append_left hlt] at hpi; exact hpi.symm
    have hm := h (ls[p.2], p.2) (by
      rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_getElem hlt])
    rw [hpe]
    have htake : (ls ++ [e]).take p.2 = ls.take p.2 := List.take_append_of_le_length (by omega)
    unfold checkQBFeFregeStepB at hm ⊢
    dsimp only [extVarsBefore] at hm ⊢
    rw [htake]
    rcases hle : ls[p.2] with ⟨φ, s⟩; rw [hle] at hm
    cases s with
    | hyp _ | ax _ | ext _ _ _ => exact hm
    | mp i j =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hm ⊢
      have hi' := hm.1.1.trans hlt; have hj' := hm.1.2.trans hlt
      rw [List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ hj'] at hm
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega),
        List.getElem_append_left hi', List.getElem_append_left hj']; exact hm
    | univRed i u b =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hm ⊢
      have hi' := hm.1.1.1.trans hlt
      rw [List.getD_eq_getElem _ _ hi'] at hm
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hi']; exact hm
  · have heq : p.2 = ls.length := by simp at hi; omega
    have hpe : p.1 = e := by
      rw [List.getElem_append_right (by omega)] at hpi; simpa [heq] using hpi.symm
    rw [heq, hpe]; exact hs

/-! ### Polynomial-time computability of `checkQBFeFregeDerivB` -/

private theorem computableInPolyTime_formulaVars :
    ComputableInPolyTime formulaVars encFormula (encList encNat) := by
  have h1 : ComputableInPolyTime
      (fun ts : List FormulaTok ↦ ts.flatMap fun t ↦ match t with | .inl x => [x] | .inr _ => [])
      (encList encFormulaTok) (encList encNat) :=
    flatMapWithInput id'
      ((sumElimWithInput (left := fun (_ : List FormulaTok × FormulaTok) (x : ℕ) ↦ [x])
        (right := fun (_ : List FormulaTok × FormulaTok) (_ : Bool × Bool) ↦ ([] : List ℕ))
        (snd _ _) ((cons encNat).comp ((snd _ _).prod (const []))) (const ([] : List ℕ))).of_enc_eq
          fun q ↦ by rcases q with ⟨_, _ | _⟩ <;> rfl)
  exact (h1.comp (of_eq (f := formulaToTokens) (encIn := encFormula)
    (encOut := encList encFormulaTok) fun _ ↦ rfl)).of_enc_eq fun φ ↦ by
    rw [formulaVars_eq_filterMap]; congr 1; dsimp only [Function.comp_def]
    induction formulaToTokens φ with
    | nil => rfl | cons t _ ih => rcases t with _ | _ <;> simp [ih]

private theorem computableInPolyTime_substAtomBool :
    ComputableInPolyTime (fun p : (Formula ℕ × ℕ) × Bool ↦ substAtomBool p.1.1 p.1.2 p.2)
      (encPair (encPair encFormula encNat) encBool) encFormula := by
  let eTok := encList encFormulaTok; let eCtx := encPair (encPair eTok encNat) encBool
  have hsub : ComputableInPolyTime (fun q : ((List FormulaTok × ℕ) × Bool) × FormulaTok ↦
        match q.2 with
        | .inl x => if x == q.1.1.2 then formulaToTokens (formulaBool q.1.2) else [.inl x]
        | .inr c => [.inr c]) (encPair eCtx encFormulaTok) eTok :=
    (sumElimWithInput
      (left := fun q (x : ℕ) ↦
        if x == q.1.1.2 then formulaToTokens (formulaBool q.1.2) else [.inl x])
      (right := fun _ (c : Bool × Bool) ↦ ([.inr c] : List FormulaTok)) (snd _ _)
      (((beq (snd _ _) (fst _ _).fst'.fst'.snd').ite'
        ((fst _ _).fst'.snd'.ite' (const (formulaToTokens (formulaBool true)))
          (const (formulaToTokens (formulaBool false))))
        ((cons encFormulaTok).comp (((sumInl encNat (encPair encBool encBool)).comp (snd _ _)).prod
          (const [])))).of_enc_eq fun q ↦ by cases q.1.1.2 <;> rfl)
      ((cons encFormulaTok).comp (((sumInr encNat (encPair encBool encBool)).comp (snd _ _)).prod
        (const [])))).of_enc_eq fun q ↦ by rcases q with ⟨⟨⟨_, _⟩, _⟩, _ | _⟩ <;> rfl
  have htok : ComputableInPolyTime
      (fun p : (List FormulaTok × ℕ) × Bool ↦
        p.1.1.flatMap fun t ↦
          match t with
          | .inl x => if x == p.1.2 then formulaToTokens (formulaBool p.2) else [.inl x]
          | .inr c => [.inr c])
      (encPair (encPair eTok encNat) encBool) eTok := flatMapWithInput (fst _ _).fst' hsub
  have hcast : ComputableInPolyTime
      (fun p : (Formula ℕ × ℕ) × Bool ↦ ((formulaToTokens p.1.1, p.1.2), p.2))
      (encPair (encPair encFormula encNat) encBool) eCtx :=
    (((of_eq (f := formulaToTokens) (encIn := encFormula) (encOut := eTok) fun _ ↦ rfl).comp
      (fst (encPair encFormula encNat) encBool).fst').prod
      (fst (encPair encFormula encNat) encBool).snd').prod
      (snd (encPair encFormula encNat) encBool)
  exact (htok.comp hcast).of_enc_eq fun p ↦ by
    change eTok (formulaToTokens (substAtomBool p.1.1 p.1.2 p.2)) = _
    rw [formulaToTokens_substAtomBool]; rfl

private theorem computableInPolyTime_clauseToFormula :
    ComputableInPolyTime clauseToFormula (encClause encNat) encFormula := by
  let encToks := encList encFormulaTok
  have hneg : ComputableInPolyTime (fun l : Literal ℕ ↦ formulaToTokens (Literal.negFormula l))
      (encPair encNat encBool) encToks :=
    ((snd _ _).ite'
      ((cons encFormulaTok).comp ((const (.inr (true, true))).prod ((cons encFormulaTok).comp
        (((sumInl encNat (encPair encBool encBool)).comp (fst _ _)).prod
          (const [.inr (false, false)])))))
      ((cons encFormulaTok).comp (((sumInl encNat (encPair encBool encBool)).comp (fst _ _)).prod
        (const [])))).of_enc_eq fun l ↦ by rcases l with ⟨_, b⟩; cases b <;> rfl
  have hdedup : ComputableInPolyTime (fun c : Clause ℕ ↦ c.eraseDupsBy (· == ·))
      (encClause encNat) (encClause encNat) :=
    eraseDupsByWithInput id' (beq (fst _ _).snd' (snd _ _))
  have hmap : ComputableInPolyTime
      (fun c : Clause ℕ ↦ (c.eraseDupsBy (· == ·)).map fun l ↦ formulaToTokens l.negFormula)
      (encClause encNat) (encList encToks) :=
    mapWithInput (f := fun _ l ↦ formulaToTokens l.negFormula) hdedup
      ((hneg.comp (snd (encClause encNat) (encPair encNat encBool))).of_enc_eq fun _ ↦ rfl)
  have himps : ComputableInPolyTime (fun ls : List (List FormulaTok) ↦
        ls.foldr (fun a acc ↦ .inr (true, true) :: (a ++ acc)) [.inr (false, false)])
      (encList encToks) encToks :=
    (foldlWith_of_bounded_growth
      (step := fun (_ : Bool) (acc a : List FormulaTok) ↦ .inr (true, true) :: (a ++ acc))
      (const (encOut := encBool) false) (listReverse encToks)
      (const ([Sum.inr (false, false)] : List FormulaTok))
      ((cons encFormulaTok).comp ((const (.inr (true, true))).prod
        ((listAppend encFormulaTok).comp ((snd _ _).prod (fst _ _).snd'))))
      (PolyBounded.self.add (.const 11)) fun ls acc a ha ↦ by
        have hmem := length_mem_le_encList encToks (List.mem_reverse.1 ha)
        simp only [encToks, encList_cons, List.length_append, length_frame,
          length_encFormulaTok_inr, length_encList_append]
        dsimp only [encToks] at hmem; omega).of_enc_eq fun ls ↦ by
      congr 1; rw [← List.foldl_reverse]
  exact (himps.comp hmap).of_enc_eq fun c ↦ by
    change encToks (formulaToTokens (clauseToFormula c)) = _
    congr 1; dsimp only [Function.comp_def]; unfold clauseToFormula
    induction c.eraseDupsBy (· == ·) with
    | nil => rfl
    | cons _ _ ih =>
      simp only [List.map_cons, imps_cons, formulaToTokens_imp, List.foldr_cons, ih]

private theorem computableInPolyTime_formulaBin (op : Bool × Bool)
    (f : Formula ℕ → Formula ℕ → Formula ℕ)
    (hf : ∀ a b, formulaToTokens (f a b) = .inr op :: (formulaToTokens a ++ formulaToTokens b)) :
    ComputableInPolyTime (fun p : Formula ℕ × Formula ℕ ↦ f p.1 p.2)
      (encPair encFormula encFormula) encFormula :=
  (((cons encFormulaTok).comp ((const (.inr op)).prod
    ((listAppend encFormulaTok).comp ((fst _ _).prod (snd _ _))))).comp
      (((of_eq (f := formulaToTokens) (encIn := encFormula) (encOut := encList encFormulaTok)
        fun _ ↦ rfl).comp (fst _ _)).prod
      ((of_eq (f := formulaToTokens) (encIn := encFormula) (encOut := encList encFormulaTok)
        fun _ ↦ rfl).comp (snd _ _)))).of_enc_eq fun p ↦ by
    change encList encFormulaTok (formulaToTokens (f p.1 p.2)) = _; rw [hf]; rfl

private theorem computableInPolyTime_fregeAxiomTagFormula :
    ComputableInPolyTime FregeAxiomTag.formula encFregeAxiomTag encFormula := by
  have hImp := computableInPolyTime_formulaBin (true, true) Proposition.imp fun _ _ ↦ rfl
  have hAnd := computableInPolyTime_formulaBin (false, true) Proposition.and fun _ _ ↦ rfl
  have hOr := computableInPolyTime_formulaBin (true, false) Proposition.or fun _ _ ↦ rfl
  have hNeg : ComputableInPolyTime (fun φ : Formula ℕ ↦ Proposition.neg φ) encFormula encFormula :=
    (hImp.comp (id'.prod (const .falsum))).of_enc_eq fun _ ↦ rfl
  have h1 := hImp.comp ((fst encFormula encFormula).prod
    (hImp.comp ((snd _ _).prod (fst _ _))))
  have h2 := hImp.comp ((hImp.comp ((fst encFormula (encPair encFormula encFormula)).prod
      (hImp.comp ((snd _ _).fst'.prod (snd _ _).snd')))).prod
    (hImp.comp ((hImp.comp ((fst _ _).prod (snd _ _).fst')).prod
      (hImp.comp ((fst _ _).prod (snd _ _).snd')))))
  have h3 := hImp.comp ((hNeg.comp hNeg).prod (id' (encIn := encFormula)))
  have h4 := hImp.comp (hAnd.prod (fst encFormula encFormula))
  have h5 := hImp.comp (hAnd.prod (snd encFormula encFormula))
  have h6 := hImp.comp ((fst encFormula encFormula).prod (hImp.comp ((snd _ _).prod hAnd)))
  have h7 := hImp.comp ((fst encFormula encFormula).prod hOr)
  have h8 := hImp.comp ((snd encFormula encFormula).prod hOr)
  have h9 := hImp.comp ((hImp.comp ((fst encFormula (encPair encFormula encFormula)).prod
      (snd _ _).snd')).prod (hImp.comp ((hImp.comp ((snd _ _).fst'.prod (snd _ _).snd')).prod
    (hImp.comp ((hOr.comp ((fst _ _).prod (snd _ _).fst')).prod (snd _ _).snd')))))
  exact ((sumElim h1 (sumElim h2 (sumElim h3 (sumElim h4 (sumElim h5
    (sumElim h6 (sumElim h7 (sumElim h8 h9)))))))).comp (of_eq (f := FregeAxiomTag.toSum)
    (encIn := encFregeAxiomTag) (encOut := encFregeAxiomTagSum) fun _ ↦ rfl)).of_enc_eq fun t ↦ by
    cases t <;> rfl

private abbrev EFStepCtx :=
  (PCNF × List (Formula ℕ × QBFeFregeStep)) × ((Formula ℕ × QBFeFregeStep) × ℕ)

private abbrev encEFCtx :=
  encPair (encPair encPCNF (encList encQBFeFregeEntry)) (encPair encQBFeFregeEntry encUnary)

/-- Polynomial-time computability of `pcnfVarLevel`. -/
theorem computableInPolyTime_pcnfVarLevel :
    ComputableInPolyTime (fun p : PCNF × ℕ ↦ pcnfVarLevel p.1 p.2)
      (encPair encPCNF encNat) encNat := by
  have hzip := (zipIdx (encPair encBool (encList encNat))).comp
    (computableInPolyTime_pcnf_qprefix id')
  have hfind := findWithInput
    (test := fun (p : PCNF × ℕ) (q : (Bool × List ℕ) × ℕ) ↦ q.1.2.any (· == p.2))
    (hzip.comp (fst encPCNF encNat))
    ((anyWithInput (test := fun (q : (PCNF × ℕ) × ((Bool × List ℕ) × ℕ)) (v : ℕ) ↦ v == q.1.2)
      (snd (encPair encPCNF encNat) (encPair (encPair encBool (encList encNat)) encUnary)).fst'.snd'
      (beq (snd _ _) (fst _ _).fst'.snd')).of_enc_eq fun _ ↦ rfl)
  have hmap := optionElimWithInput
    (body := fun (_ : PCNF × ℕ) (q : (Bool × List ℕ) × ℕ) ↦ q.2 + q.2 + 1) hfind (const 0)
    (unary_to_binary.comp (unary_add.comp
      ((unary_add.comp ((snd _ _).snd'.prod (snd _ _).snd')).prod (const 1))))
  exact hmap.of_enc_eq fun p ↦ by
    congr 1; unfold pcnfVarLevel
    have haux : ∀ (l : List (Bool × List ℕ)) (off : ℕ),
        (l.zipIdx off).find? (fun q ↦ q.1.2.any (· == p.2)) =
          (l.findIdx? fun blk ↦ blk.2.any (· == p.2)).map fun k ↦
            (l.getD k (false, []), k + off) := fun l ↦ by
      induction l with
      | nil => intro _; simp
      | cons b t ih =>
        intro off; simp only [List.zipIdx_cons, List.find?_cons, List.findIdx?_cons]
        cases b.2.any (· == p.2)
        · simp only [ih (off + 1), List.getD_eq_getElem?_getD, Bool.false_eq_true, ↓reduceIte,
            Option.map_map]
          congr 1; funext k
          simp only [Function.comp_apply, List.getElem?_cons_succ, Prod.mk.injEq, true_and]; omega
        · simp only [↓reduceIte, Option.map_some, List.getD_eq_getElem?_getD,
            List.getElem?_cons_zero, Option.getD_some, Nat.zero_add]
    dsimp only [Function.comp_apply]
    rw [haux p.1.qprefix 0]
    cases p.1.qprefix.findIdx? (fun blk ↦ blk.2.any (· == p.2)) with
    | none => rfl | some k => simp; omega

private theorem computableInPolyTime_extVarsBefore :
    ComputableInPolyTime (fun p : List (Formula ℕ × QBFeFregeStep) × ℕ ↦ extVarsBefore p.1 p.2)
      (encPair (encList encQBFeFregeEntry) encUnary) (encList (encPair encNat encNat)) := by
  let encNN := encPair encNat encNat; let encOut := encList encNN
  have hExtMap : ComputableInPolyTime
      (fun q : (List (Formula ℕ × QBFeFregeStep) × ℕ) × (Formula ℕ × QBFeFregeStep) ↦
        match q.2.2 with | .ext e lv _ => [(e, lv)] | _ => [])
      (encPair (encPair (encList encQBFeFregeEntry) encUnary) encQBFeFregeEntry) encOut :=
    ((sumElim (encA := encNat) (encC := encOut) (const [])
      (sumElim (encA := encFregeAxiomTag) (encC := encOut) (const [])
        (sumElim (encA := encNN) (encC := encOut) (const [])
          (sumElim (encA := encPair encNN encFormula) (encB := encPair encNN encBool)
            (encC := encOut) ((cons encNN).comp ((fst encNN encFormula).prod (const [])))
            (const []))))).comp ((of_eq (f := QBFeFregeStep.toSum) (encIn := encQBFeFregeStep)
      (encOut := encQBFeFregeStepSum) fun _ ↦ rfl).comp (snd _ _).snd')).of_enc_eq fun q ↦ by
      rcases q with ⟨_, ⟨_, s⟩⟩; cases s <;> rfl
  exact (flatMapWithInput
    (f := fun (_ : List (Formula ℕ × QBFeFregeStep) × ℕ) (e : Formula ℕ × QBFeFregeStep) ↦
      match e.2 with | .ext ev lv _ => [(ev, lv)] | _ => [])
    (listTakeWithInput (fst _ _) (snd _ _)) hExtMap).of_enc_eq fun p ↦ by
    congr 1; unfold extVarsBefore
    induction p.1.take p.2 with
    | nil => rfl
    | cons q _ ih => simp only [List.filterMap_cons, List.flatMap_cons]; cases q.2 <;> simp [ih]

private theorem computableInPolyTime_efDef :
    ComputableInPolyTime (fun p : (PCNF × List (ℕ × ℕ)) × ℕ ↦ varDefinedWithExtB p.1.1 p.1.2 p.2)
      (encPair (encPair encPCNF (encList (encPair encNat encNat))) encNat) encBool :=
  bool_or' (decide_mem (PCNF.computableInPolyTime_vars.comp (fst _ _).fst') (snd _ _))
    (anyWithInput (fst _ _).snd' (beq (snd _ _).fst' (fst _ _).snd'))

private theorem computableInPolyTime_efLvExt :
    ComputableInPolyTime (fun p : (PCNF × List (ℕ × ℕ)) × ℕ ↦ varLevelWithExt p.1.1 p.1.2 p.2)
      (encPair (encPair encPCNF (encList (encPair encNat encNat))) encNat) encNat :=
  (optionElimWithInput (body := fun (_ : (PCNF × List (ℕ × ℕ)) × ℕ) (q : ℕ × ℕ) ↦ q.2)
    (findWithInput (fst _ _).snd' (beq (snd _ _).fst' (fst _ _).snd'))
    (computableInPolyTime_pcnfVarLevel.comp ((fst _ _).fst'.prod (snd _ _)))
    (snd _ _).snd').of_enc_eq fun p ↦ by
    unfold varLevelWithExt; cases p.1.2.find? (fun q ↦ q.1 == p.2) <;> rfl

private def efStepMp (p : EFStepCtx) (m : ℕ × ℕ) : Bool :=
  decide (m.1 < p.2.2) && decide (m.2 < p.2.2) &&
    decide ((p.1.2.getD m.2 (.falsum, .hyp 0)).1 =
      .imp (p.1.2.getD m.1 (.falsum, .hyp 0)).1 p.2.1.1)

private def efStepExt (p : EFStepCtx) (e : (ℕ × ℕ) × Formula ℕ) : Bool :=
  let exts := extVarsBefore p.1.2 p.2.2
  decide (e.1.1 ∉ p.1.1.vars) && !(exts.any fun q ↦ q.1 == e.1.1) &&
    ((p.1.2.take p.2.2).all fun q ↦ decide (e.1.1 ∉ formulaVars q.1)) &&
    decide (e.1.1 ∉ formulaVars e.2) &&
    ((formulaVars e.2).all fun v ↦
      varDefinedWithExtB p.1.1 exts v && decide (varLevelWithExt p.1.1 exts v ≤ e.1.2)) &&
    decide (p.2.1.1 = formulaIff (.atom e.1.1) e.2)

private def efStepUR (p : EFStepCtx) (u : (ℕ × ℕ) × Bool) : Bool :=
  let exts := extVarsBefore p.1.2 p.2.2
  let ψ := (p.1.2.getD u.1.1 (.falsum, .hyp 0)).1
  decide (u.1.1 < p.2.2) && decide (u.1.2 ∈ p.1.1.univVars) &&
    ((formulaVars ψ).all fun v ↦ decide (v = u.1.2) || decide (v ∈ p.1.1.univVars) ||
      (varDefinedWithExtB p.1.1 exts v &&
        decide (varLevelWithExt p.1.1 exts v < pcnfVarLevel p.1.1 u.1.2))) &&
    decide (p.2.1.1 = substAtomBool ψ u.1.2 u.2)

private theorem computableInPolyTime_efStepHyp :
    ComputableInPolyTime (fun p : EFStepCtx × ℕ ↦
        decide (p.2 < p.1.1.1.matrix.length) &&
          decide (p.1.2.1.1 = clauseToFormula (p.1.1.1.matrix.getD p.2 [])))
      (encPair encEFCtx encNat) encBool := by
  have hmat := (computableInPolyTime_pcnf_matrix
    (fst (encPair encPCNF encFormula) encNat).fst').of_enc_eq
    (encD := encList (encClause encNat)) fun _ ↦ rfl
  exact (bool_and' (binary_lt.comp ((snd _ _).prod (unary_to_binary.comp
      ((length_list (encClause encNat)).comp hmat))))
    (decide_eq' (fst _ _).snd' (computableInPolyTime_clauseToFormula.comp
      (listGetD_binary [] hmat (snd _ _))))).comp
    ((((fst _ _).fst'.fst').prod (fst _ _).snd'.fst'.fst').prod (snd _ _))

private theorem computableInPolyTime_efStepMp :
    ComputableInPolyTime (fun p : EFStepCtx × (ℕ × ℕ) ↦ efStepMp p.1 p.2)
      (encPair encEFCtx (encPair encNat encNat)) encBool := by
  let encLs := encList encQBFeFregeEntry; let encIn := encPair encPCNF encLs
  have hImp := computableInPolyTime_formulaBin (true, true) Proposition.imp fun _ _ ↦ rfl
  have hIdxBin : ComputableInPolyTime (fun p : EFStepCtx ↦ p.2.2) encEFCtx encNat :=
    unary_to_binary.comp (snd encIn (encPair encQBFeFregeEntry encUnary)).snd'
  exact bool_and' (bool_and' (binary_lt.comp ((snd _ _).fst'.prod (hIdxBin.comp (fst _ _))))
      (binary_lt.comp ((snd _ _).snd'.prod (hIdxBin.comp (fst _ _)))))
    (decide_eq' ((fst encFormula encQBFeFregeStep).comp
        (listGetD_binary (Proposition.falsum, QBFeFregeStep.hyp 0) (fst _ _).fst'.snd'
          (snd _ _).snd'))
      (hImp.comp (((fst encFormula encQBFeFregeStep).comp
        (listGetD_binary (Proposition.falsum, QBFeFregeStep.hyp 0) (fst _ _).fst'.snd'
          (snd _ _).fst')).prod (fst _ _).snd'.fst'.fst')))

private theorem computableInPolyTime_efStepExt :
    ComputableInPolyTime (fun p : EFStepCtx × ((ℕ × ℕ) × Formula ℕ) ↦ efStepExt p.1 p.2)
      (encPair encEFCtx (encPair (encPair encNat encNat) encFormula)) encBool := by
  let encLs := encList encQBFeFregeEntry; let encIn := encPair encPCNF encLs
  let encE := encPair (encPair encNat encNat) encFormula
  have hImp := computableInPolyTime_formulaBin (true, true) Proposition.imp fun _ _ ↦ rfl
  have hAnd := computableInPolyTime_formulaBin (false, true) Proposition.and fun _ _ ↦ rfl
  have hExtsE := computableInPolyTime_extVarsBefore.comp
    (((fst encIn (encPair encQBFeFregeEntry encUnary)).snd'.prod
      (snd encIn (encPair encQBFeFregeEntry encUnary)).snd').comp (fst encEFCtx encE))
  have hAtom : ComputableInPolyTime (fun x : ℕ ↦ Proposition.atom x) encNat encFormula :=
    ((cons encFormulaTok).comp (((sumInl encNat (encPair encBool encBool)).comp id').prod
      (const []))).of_enc_eq fun _ ↦ rfl
  exact bool_and' (bool_and' (bool_and' (bool_and' (bool_and'
    (decide_not (decide_mem (PCNF.computableInPolyTime_vars.comp (fst _ _).fst'.fst')
      (snd _ _).fst'.fst'))
    (bool_not.comp (anyWithInput hExtsE (beq (snd _ _).fst' (fst _ _).snd'.fst'.fst'))))
    (allWithInput ((listTakeWithInput (fst encLs encUnary) (snd encLs encUnary)).comp
        ((fst encEFCtx encE).fst'.snd'.prod (fst encEFCtx encE).snd'.snd'))
      (decide_not (decide_mem (computableInPolyTime_formulaVars.comp (snd _ _).fst')
        (fst _ _).snd'.fst'.fst'))))
    (decide_not (decide_mem (computableInPolyTime_formulaVars.comp (snd _ _).snd')
      (snd _ _).fst'.fst')))
    (allWithInput (computableInPolyTime_formulaVars.comp (snd _ _).snd')
      (bool_and' (computableInPolyTime_efDef.comp
          ((((fst _ _).fst'.fst'.fst'.prod (hExtsE.comp (fst _ _)))).prod (snd _ _)))
        (binary_le.comp ((computableInPolyTime_efLvExt.comp
          ((((fst _ _).fst'.fst'.fst'.prod (hExtsE.comp (fst _ _)))).prod (snd _ _))).prod
          (fst _ _).snd'.fst'.snd')))))
    (decide_eq' (fst _ _).snd'.fst'.fst'
      ((hAnd.comp (hImp.prod (hImp.comp ((snd _ _).prod (fst _ _))))).comp
        ((hAtom.comp (snd _ _).fst'.fst').prod (snd _ _).snd')))

private theorem computableInPolyTime_efStepUR :
    ComputableInPolyTime (fun p : EFStepCtx × ((ℕ × ℕ) × Bool) ↦ efStepUR p.1 p.2)
      (encPair encEFCtx (encPair (encPair encNat encNat) encBool)) encBool := by
  let encLs := encList encQBFeFregeEntry; let encIn := encPair encPCNF encLs
  let encU := encPair (encPair encNat encNat) encBool
  have hIdxBin : ComputableInPolyTime (fun p : EFStepCtx ↦ p.2.2) encEFCtx encNat :=
    unary_to_binary.comp (snd encIn (encPair encQBFeFregeEntry encUnary)).snd'
  have hExtsU := computableInPolyTime_extVarsBefore.comp
    (((fst encIn (encPair encQBFeFregeEntry encUnary)).snd'.prod
      (snd encIn (encPair encQBFeFregeEntry encUnary)).snd').comp (fst encEFCtx encU))
  have hψ := (fst encFormula encQBFeFregeStep).comp (listGetD_binary
    (Proposition.falsum, QBFeFregeStep.hyp 0) (fst encEFCtx encU).fst'.snd'
    (snd encEFCtx encU).fst'.fst')
  exact bool_and' (bool_and' (bool_and'
    (binary_lt.comp ((snd _ _).fst'.fst'.prod (hIdxBin.comp (fst _ _))))
    (decide_mem (PCNF.computableInPolyTime_univVars.comp (fst _ _).fst'.fst')
      (snd _ _).fst'.snd'))
    (allWithInput (computableInPolyTime_formulaVars.comp hψ)
      (bool_or' (bool_or' (decide_eq' (snd _ _) (fst _ _).snd'.fst'.snd')
          (decide_mem (PCNF.computableInPolyTime_univVars.comp (fst _ _).fst'.fst'.fst')
            (snd _ _)))
        (bool_and' (computableInPolyTime_efDef.comp
            ((((fst _ _).fst'.fst'.fst'.prod (hExtsU.comp (fst _ _)))).prod (snd _ _)))
          (binary_lt.comp ((computableInPolyTime_efLvExt.comp
            ((((fst _ _).fst'.fst'.fst'.prod (hExtsU.comp (fst _ _)))).prod (snd _ _))).prod
            (computableInPolyTime_pcnfVarLevel.comp
              ((fst _ _).fst'.fst'.fst'.prod (fst _ _).snd'.fst'.snd'))))))))
    (decide_eq' (fst _ _).snd'.fst'.fst'
      (computableInPolyTime_substAtomBool.comp ((hψ.prod (snd _ _).fst'.snd').prod
        (snd _ _).snd')))

private abbrev EFS3 := ((ℕ × ℕ) × Formula ℕ) ⊕ ((ℕ × ℕ) × Bool)

private abbrev EFS2 := (ℕ × ℕ) ⊕ EFS3

private abbrev EFS1 := FregeAxiomTag ⊕ EFS2

private abbrev encEFS3 : EFS3 ↪ List Bool :=
  encSum (encPair (encPair encNat encNat) encFormula) (encPair (encPair encNat encNat) encBool)

private abbrev encEFS2 : EFS2 ↪ List Bool := encSum (encPair encNat encNat) encEFS3

private abbrev encEFS1 : EFS1 ↪ List Bool := encSum encFregeAxiomTag encEFS2

private theorem computableInPolyTime_efStepS3 :
    ComputableInPolyTime (fun p : EFStepCtx × EFS3 ↦ p.2.elim (efStepExt p.1) (efStepUR p.1))
      (encPair encEFCtx encEFS3) encBool :=
  sumElimSnd computableInPolyTime_efStepExt computableInPolyTime_efStepUR

private theorem computableInPolyTime_efStepS2 :
    ComputableInPolyTime (fun p : EFStepCtx × EFS2 ↦ p.2.elim (efStepMp p.1)
        (fun s ↦ s.elim (efStepExt p.1) (efStepUR p.1))) (encPair encEFCtx encEFS2) encBool :=
  sumElimSnd (left := efStepMp) (right := fun c (s : EFS3) ↦ s.elim (efStepExt c) (efStepUR c))
    computableInPolyTime_efStepMp computableInPolyTime_efStepS3

private theorem computableInPolyTime_efStepS1 :
    ComputableInPolyTime (fun p : EFStepCtx × EFS1 ↦
        p.2.elim (fun t ↦ decide (p.1.2.1.1 = t.formula)) (fun s ↦ s.elim (efStepMp p.1)
          (fun s' ↦ s'.elim (efStepExt p.1) (efStepUR p.1)))) (encPair encEFCtx encEFS1) encBool :=
  sumElimSnd (left := fun (c : EFStepCtx) (t : FregeAxiomTag) ↦ decide (c.2.1.1 = t.formula))
    (right := fun c (s : EFS2) ↦
      s.elim (efStepMp c) (fun s' ↦ s'.elim (efStepExt c) (efStepUR c)))
    (decide_eq' (fst encEFCtx encFregeAxiomTag).snd'.fst'.fst'
      (computableInPolyTime_fregeAxiomTagFormula.comp' (snd encEFCtx encFregeAxiomTag)))
    computableInPolyTime_efStepS2

private theorem computableInPolyTime_efStep :
    ComputableInPolyTime (fun p : EFStepCtx ↦ checkQBFeFregeStepB p.1.1 p.1.2 p.2.2 p.2.1)
      encEFCtx encBool :=
  (sumElimWithInput (left := fun p k ↦ decide (k < p.1.1.matrix.length) &&
      decide (p.2.1.1 = clauseToFormula (p.1.1.matrix.getD k [])))
    (right := fun p s ↦ s.elim (fun t ↦ decide (p.2.1.1 = t.formula)) (fun s' ↦
      s'.elim (efStepMp p) (fun s'' ↦ s''.elim (efStepExt p) (efStepUR p))))
    ((of_eq (f := QBFeFregeStep.toSum) (encIn := encQBFeFregeStep)
      (encOut := encQBFeFregeStepSum) fun _ ↦ rfl).comp (snd (encPair encPCNF
        (encList encQBFeFregeEntry)) (encPair encQBFeFregeEntry encUnary)).fst'.snd')
    computableInPolyTime_efStepHyp computableInPolyTime_efStepS1).of_enc_eq fun q ↦ by
      congr 1; rcases q with ⟨⟨_, _⟩, ⟨⟨_, s⟩, _⟩⟩; cases s <;> rfl

/-- Polynomial-time computability of `checkQBFeFregeDerivB`. -/
theorem computableInPolyTime_checkQBFeFregeDerivB :
    ComputableInPolyTime (fun p : PCNF × List (Formula ℕ × QBFeFregeStep) ↦
        checkQBFeFregeDerivB p.1 p.2) (encPair encPCNF (encList encQBFeFregeEntry)) encBool := by
  let encE := encQBFeFregeEntry; unfold checkQBFeFregeDerivB
  exact bool_and' (bool_and' (bool_and'
    (PCNF.computableInPolyTime_wellFormedB.comp (fst encPCNF (encList encE)))
    (bool_not.comp ((listIsEmpty' encE).comp (snd encPCNF (encList encE)))))
    (allWithInput ((zipIdx encE).comp (snd encPCNF (encList encE))) computableInPolyTime_efStep))
    (decide_eq' ((fst encFormula encQBFeFregeStep).comp (listGetD_binary
      (Proposition.falsum, QBFeFregeStep.hyp 0) (snd encPCNF (encList encE))
      (unary_to_binary.comp (unary_sub.comp
        (((length_list encE).comp (snd encPCNF (encList encE))).prod (const 1))))))
      (const Proposition.falsum))

end PrenexQBF
end PaperLib
