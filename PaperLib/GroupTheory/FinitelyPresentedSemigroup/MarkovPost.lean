module

public import PaperLib.Computability.TuringMachine.PostCorrespondence.Basic
public import PaperLib.GroupTheory.FinitelyPresentedSemigroup.Basic
public import Mathlib.Computability.RE

import PaperLib.Computability.Halting.Completeness
import PaperLib.Computability.TuringMachine.PostCorrespondence.Undecidability
import PaperLib.GroupTheory.FinitelyPresentedSemigroup.PostSimulation
import Mathlib.Computability.PartrecCode
import Mathlib.Computability.TuringMachine.ToPartrec

/-!
# Markov–Post Undecidability of the Word Problem for Finitely Presented Semigroups

This module proves the Markov–Post theorem (1947): there exists a finite alphabet $B$ and a
finite symmetric set of defining relations $R \subseteq B^+ \times B^+$ whose semigroup word
problem `SemigroupPresentation.con (R : Set _) u v` is undecidable (`¬ ComputablePred`).

The proof compiles a universal partial recursive evaluator into a finite single-tape machine
`Turing.TM0.Machine` via `Turing.ToPartrec.Code.exists_code`, `Turing.PartrecToTM2`,
`Turing.TM2to1`, `Turing.TM1to0`, and `PaperLib.PostCorrespondence.restrictTM0`, then applies Post's
two-phase semigroup simulation (`PaperLib.GroupTheory.FinitelyPresentedSemigroup.PostSimulation`)
to reduce `Nat.Partrec.Code.pairedHaltingSet` to the word problem of a fixed finite symmetric
semigroup presentation under standard Lean axioms.

## Main declarations

- `SemigroupPresentation.exists_finite_symmetric_undecidable_wordProblem`: Markov–Post (1947)
  undecidability of the word problem for a finite symmetric semigroup presentation.
- `SemigroupPresentation.con_empty_iff`, `SemigroupPresentation.computablePred_con_empty`:
  decidability of the word problem for the empty presentation as a boundary sharpness witness.
-/

namespace SemigroupPresentation

open scoped PaperLib.FreeSemigroup PaperLib.Finset

/-! ### 1. Universal Finite `TM0` Instantiation and Markov–Post Undecidability -/

section UniversalTM0

private def univCodeFn (p : ℕ) : Part ℕ :=
  (Denumerable.ofNat Nat.Partrec.Code p.unpair.1).eval p.unpair.2

private lemma partrec_univCodeFn : Partrec univCodeFn :=
  Partrec₂.comp Nat.Partrec.Code.eval_part
    ((Computable.ofNat Nat.Partrec.Code).comp (Primrec.fst.comp Primrec.unpair).to_comp)
    (Primrec.snd.comp Primrec.unpair).to_comp

private noncomputable def univToPartrecCode : Turing.ToPartrec.Code :=
  (Turing.ToPartrec.Code.exists_code (Nat.Partrec'.part_iff₁.2 partrec_univCodeFn)).choose

private lemma eval_univToPartrecCode (v : List.Vector ℕ 1) :
    univToPartrecCode.eval v.1 = pure <$> univCodeFn v.head :=
  (Turing.ToPartrec.Code.exists_code (Nat.Partrec'.part_iff₁.2 partrec_univCodeFn)).choose_spec v

private def mapTM2Stmt {K : Type*} {Γ : K → Type*} {Λ₁ Λ₂ σ : Type*} (f : Λ₁ → Λ₂) :
    Turing.TM2.Stmt Γ Λ₁ σ → Turing.TM2.Stmt Γ Λ₂ σ
  | .push k g q => .push k g (mapTM2Stmt f q)
  | .peek k g q => .peek k g (mapTM2Stmt f q)
  | .pop k g q => .pop k g (mapTM2Stmt f q)
  | .load g q => .load g (mapTM2Stmt f q)
  | .branch p q₁ q₂ => .branch p (mapTM2Stmt f q₁) (mapTM2Stmt f q₂)
  | .goto l => .goto (fun v ↦ f (l v))
  | .halt => .halt

private def mapTM2Cfg {K : Type*} {Γ : K → Type*} {Λ₁ Λ₂ σ : Type*} (f : Λ₁ → Λ₂) :
    Turing.TM2.Cfg Γ Λ₁ σ → Turing.TM2.Cfg Γ Λ₂ σ
  | ⟨l, v, S⟩ => ⟨l.map f, v, S⟩

private lemma mapTM2Stmt_supportsStmt {K : Type*} {Γ : K → Type*} {Λ₁ Λ₂ σ : Type*}
    [DecidableEq Λ₂] (f : Λ₁ → Λ₂) {S : Finset Λ₁} {q : Turing.TM2.Stmt Γ Λ₁ σ}
    (hq : Turing.TM2.SupportsStmt S q) :
    Turing.TM2.SupportsStmt (S.image f) (mapTM2Stmt f q) := by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih => exact ih hq
  | branch _ _ _ ih₁ ih₂ => exact ⟨ih₁ hq.1, ih₂ hq.2⟩
  | goto l => exact fun v ↦ Finset.mem_image_of_mem f (hq v)
  | halt => trivial

private lemma supportsStmt_mono_tm2 {K : Type*} {Γ : K → Type*} {Λ σ : Type*}
    {S₁ S₂ : Finset Λ} (hsub : S₁ ⊆ S₂) {q : Turing.TM2.Stmt Γ Λ σ}
    (hq : Turing.TM2.SupportsStmt S₁ q) :
    Turing.TM2.SupportsStmt S₂ q := by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih => exact ih hq
  | branch _ _ _ ih₁ ih₂ => exact ⟨ih₁ hq.1, ih₂ hq.2⟩
  | goto l => exact fun v ↦ hsub (hq v)
  | halt => trivial

private lemma stepAux_mapTM2Stmt {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ₁ Λ₂ σ : Type*}
    (f : Λ₁ → Λ₂) (q : Turing.TM2.Stmt Γ Λ₁ σ) (v : σ) (S : ∀ k, List (Γ k)) :
    Turing.TM2.stepAux (mapTM2Stmt f q) v S = mapTM2Cfg f (Turing.TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push _ _ _ ih => exact ih v _
  | peek _ _ _ ih => exact ih _ S
  | pop _ _ _ ih => exact ih _ _
  | load _ _ ih => exact ih _ S
  | branch p _ _ ih₁ ih₂ =>
    simp only [mapTM2Stmt, Turing.TM2.stepAux]
    cases p v <;> [exact ih₂ v S; exact ih₁ v S]
  | goto _ => rfl
  | halt => rfl

private noncomputable def univTM2 :
    Option Turing.PartrecToTM2.Λ' →
      Turing.TM2.Stmt (fun _ : Turing.PartrecToTM2.K' ↦ Turing.PartrecToTM2.Γ')
        (Option Turing.PartrecToTM2.Λ') (Option Turing.PartrecToTM2.Γ')
  | none =>
      .load (fun _ ↦ none)
        (.goto (fun _ ↦ some (Turing.PartrecToTM2.trNormal univToPartrecCode .halt)))
  | some q => mapTM2Stmt some (Turing.PartrecToTM2.tr q)

private noncomputable def univTM2Supp : Finset (Option Turing.PartrecToTM2.Λ') := by
  classical
  exact insert none ((Turing.PartrecToTM2.codeSupp univToPartrecCode .halt).image some)

private lemma univTM2_supports : Turing.TM2.Supports univTM2 univTM2Supp := by
  classical
  refine ⟨Finset.mem_insert_self _ _, fun l hl ↦ ?_⟩
  rcases Finset.mem_insert.1 hl with rfl | hl
  · intro _
    apply Finset.mem_insert_of_mem
    refine Finset.mem_image_of_mem some ?_
    exact Turing.PartrecToTM2.codeSupp_self _ _ (Turing.PartrecToTM2.trStmts₁_self _)
  · rcases Finset.mem_image.1 hl with ⟨q, hq, rfl⟩
    have hsup := Turing.PartrecToTM2.codeSupp_supports (Finset.Subset.refl _) q hq
    exact supportsStmt_mono_tm2 (Finset.subset_insert _ _) (mapTM2Stmt_supportsStmt some hsup)

private lemma univTM2_eval_dom (v : List ℕ) :
    (Turing.TM2.eval univTM2 .main (Turing.PartrecToTM2.trList v)).Dom ↔
      (univToPartrecCode.eval v).Dom := by
  have hk_eq : Function.update (fun _ : Turing.PartrecToTM2.K' ↦ []) .main
      (Turing.PartrecToTM2.trList v) =
      Turing.PartrecToTM2.K'.elim (Turing.PartrecToTM2.trList v) [] [] [] := by
    funext k; cases k <;> rfl
  have hstep1 :
      Turing.TM2.step univTM2 (Turing.TM2.init .main (Turing.PartrecToTM2.trList v)) =
        some (mapTM2Cfg some (Turing.PartrecToTM2.init univToPartrecCode v)) := by
    rw [Turing.TM2.init, hk_eq]; rfl
  have hresp : StateTransition.Respects
      (Turing.TM2.step Turing.PartrecToTM2.tr) (Turing.TM2.step univTM2)
      (fun c₁ c₂ ↦ mapTM2Cfg some c₁ = c₂) := by
    refine StateTransition.fun_respects.2 fun ⟨l, var, S⟩ ↦ ?_
    rcases l with _ | q
    · rfl
    · refine Relation.TransGen.single ?_
      change some (Turing.TM2.stepAux (mapTM2Stmt some (Turing.PartrecToTM2.tr q)) var S) =
        some (mapTM2Cfg some (Turing.TM2.stepAux (Turing.PartrecToTM2.tr q) var S))
      exact congrArg some (stepAux_mapTM2Stmt some (Turing.PartrecToTM2.tr q) var S)
  have hreach := StateTransition.reaches_eval (Relation.ReflTransGen.single hstep1)
  have hdom_map := StateTransition.tr_eval_dom hresp
    (rfl : mapTM2Cfg some (Turing.PartrecToTM2.init univToPartrecCode v) =
      mapTM2Cfg some (Turing.PartrecToTM2.init univToPartrecCode v))
  have htr := Turing.PartrecToTM2.tr_eval univToPartrecCode v
  have h1 : (Turing.TM2.eval univTM2 .main (Turing.PartrecToTM2.trList v)).Dom ↔
      (StateTransition.eval (Turing.TM2.step univTM2)
        (Turing.TM2.init .main (Turing.PartrecToTM2.trList v))).Dom := by
    simp [Turing.TM2.eval]
  rw [h1, hreach, hdom_map, htr]
  simp

private def kEquivFin4 : Turing.PartrecToTM2.K' ≃ Fin 4 where
  toFun
    | .main => 0
    | .rev => 1
    | .aux => 2
    | .stack => 3
  invFun
    | 0 => .main
    | 1 => .rev
    | 2 => .aux
    | 3 => .stack
  left_inv k := by cases k <;> rfl
  right_inv i := by rcases i with ⟨_ | _ | _ | _ | n, hn⟩ <;> first | rfl | omega

private def gammaEquivFin4 : Turing.PartrecToTM2.Γ' ≃ Fin 4 where
  toFun
    | .consₗ => 0
    | .cons => 1
    | .bit0 => 2
    | .bit1 => 3
  invFun
    | 0 => .consₗ
    | 1 => .cons
    | 2 => .bit0
    | 3 => .bit1
  left_inv x := by cases x <;> rfl
  right_inv i := by rcases i with ⟨_ | _ | _ | _ | n, hn⟩ <;> first | rfl | omega

local instance instMarkovPostFintypeK' : Fintype Turing.PartrecToTM2.K' :=
  Fintype.ofEquiv (Fin 4) kEquivFin4.symm

local instance instMarkovPostPrimcodableΓ' : Primcodable Turing.PartrecToTM2.Γ' :=
  Primcodable.ofEquiv (Fin 4) gammaEquivFin4

local instance instMarkovPostPrimcodableKFunOptionΓ' :
    Primcodable (Turing.PartrecToTM2.K' → Option Turing.PartrecToTM2.Γ') :=
  Primcodable.ofEquiv (Fin 4 → Option Turing.PartrecToTM2.Γ') (Equiv.piCongrLeft' _ kEquivFin4)

private abbrev UnivTM0Γ :=
  Turing.TM2to1.Γ' Turing.PartrecToTM2.K' (fun _ ↦ Turing.PartrecToTM2.Γ')

private def univTM0ΓEquiv :
    UnivTM0Γ ≃ Bool × (Option Turing.PartrecToTM2.Γ' × Option Turing.PartrecToTM2.Γ' ×
      Option Turing.PartrecToTM2.Γ' × Option Turing.PartrecToTM2.Γ') where
  toFun x := (x.1, (x.2 .main, x.2 .rev, x.2 .aux, x.2 .stack))
  invFun y := (y.1, fun k ↦ match k with
    | .main => y.2.1
    | .rev => y.2.2.1
    | .aux => y.2.2.2.1
    | .stack => y.2.2.2.2)
  left_inv x := by
    rcases x with ⟨b, f⟩
    exact Prod.ext rfl (funext fun k ↦ by cases k <;> rfl)
  right_inv y := by rcases y with ⟨b, ⟨a₁, a₂, a₃, a₄⟩⟩; rfl

local instance instMarkovPostDecidableEqUnivTM0Γ : DecidableEq UnivTM0Γ :=
  univTM0ΓEquiv.decidableEq

local instance instMarkovPostPrimcodableUnivTM0Γ : Primcodable UnivTM0Γ :=
  Primcodable.prod

private abbrev UnivTM1State :=
  Turing.TM2to1.Λ' Turing.PartrecToTM2.K' (fun _ ↦ Turing.PartrecToTM2.Γ')
    (Option Turing.PartrecToTM2.Λ') (Option Turing.PartrecToTM2.Γ')

private noncomputable def univTM1 :
    UnivTM1State → Turing.TM1.Stmt UnivTM0Γ UnivTM1State (Option Turing.PartrecToTM2.Γ') :=
  Turing.TM2to1.tr univTM2

private noncomputable def univTM1Supp : Finset UnivTM1State :=
  Turing.TM2to1.trSupp univTM2 univTM2Supp

private lemma univTM1_supports : Turing.TM1.Supports univTM1 univTM1Supp :=
  Turing.TM2to1.tr_supports univTM2 univTM2_supports

private abbrev UnivTM0RawState := Turing.TM1to0.Λ' univTM1

private noncomputable def univTM0Raw : Turing.TM0.Machine UnivTM0Γ UnivTM0RawState :=
  Turing.TM1to0.tr univTM1

private noncomputable def univTM0Supp : Finset UnivTM0RawState :=
  Turing.TM1to0.trStmts univTM1 univTM1Supp

private lemma univTM0Raw_supports : Turing.TM0.Supports univTM0Raw ↑univTM0Supp :=
  Turing.TM1to0.tr_supports univTM1 univTM1_supports

noncomputable local instance instMarkovPostInhabitedUnivTM0State : Inhabited ↥univTM0Supp :=
  ⟨⟨default, univTM0Raw_supports.1⟩⟩

noncomputable local instance instMarkovPostDecidableEqUnivTM0State :
    DecidableEq ↥univTM0Supp := by
  classical
  exact inferInstance

noncomputable local instance instMarkovPostPrimcodableUnivTM0State :
    Primcodable ↥univTM0Supp := by
  classical
  exact Primcodable.ofEquiv (Fin (Fintype.card ↥univTM0Supp)) (Fintype.equivFin ↥univTM0Supp)

private noncomputable def univTM0Machine : Turing.TM0.Machine UnivTM0Γ ↥univTM0Supp :=
  PaperLib.PostCorrespondence.restrictTM0 univTM0Raw univTM0Supp univTM0Raw_supports

private def univInputList (q : Nat.Partrec.Code × ℕ) : List UnivTM0Γ :=
  Turing.TM2to1.trInit .main
    (Turing.PartrecToTM2.trList [Nat.pair (Encodable.encode q.1) q.2])

private lemma univTM0Machine_eval_dom (q : Nat.Partrec.Code × ℕ) :
    (Turing.TM0.eval univTM0Machine (univInputList q)).Dom ↔ (q.1.eval q.2).Dom := by
  let inp := univInputList q
  have h1 : (Turing.TM0.eval univTM0Machine inp).Dom ↔ (Turing.TM0.eval univTM0Raw inp).Dom :=
    PaperLib.PostCorrespondence.tm0_eval_restrictTM0_dom univTM0Raw univTM0Supp
      univTM0Raw_supports inp
  have h2 : (Turing.TM0.eval univTM0Raw inp).Dom ↔ (Turing.TM1.eval univTM1 inp).Dom := by
    change (Turing.TM0.eval (Turing.TM1to0.tr univTM1) inp).Dom ↔ _
    rw [Turing.TM1to0.tr_eval univTM1 inp]
  have h3 : (Turing.TM1.eval univTM1 inp).Dom ↔
      (Turing.TM2.eval univTM2 .main
        (Turing.PartrecToTM2.trList [Nat.pair (Encodable.encode q.1) q.2])).Dom :=
    Turing.TM2to1.tr_eval_dom univTM2 .main _
  have h4 : (Turing.TM2.eval univTM2 .main
        (Turing.PartrecToTM2.trList [Nat.pair (Encodable.encode q.1) q.2])).Dom ↔
      (univToPartrecCode.eval [Nat.pair (Encodable.encode q.1) q.2]).Dom :=
    univTM2_eval_dom [Nat.pair (Encodable.encode q.1) q.2]
  let v : List.Vector ℕ 1 := ⟨[Nat.pair (Encodable.encode q.1) q.2], rfl⟩
  have h5 : (univToPartrecCode.eval [Nat.pair (Encodable.encode q.1) q.2]).Dom ↔
      (q.1.eval q.2).Dom := by
    have hv := eval_univToPartrecCode v
    change (univToPartrecCode.eval v.1).Dom ↔ (q.1.eval q.2).Dom
    rw [hv]
    change ((Denumerable.ofNat Nat.Partrec.Code
      (Nat.unpair (Nat.pair (Encodable.encode q.1) q.2)).1).eval
      (Nat.unpair (Nat.pair (Encodable.encode q.1) q.2)).2).Dom ↔ (q.1.eval q.2).Dom
    rw [Nat.unpair_pair, Denumerable.ofNat_encode]
  exact h1.trans (h2.trans (h3.trans (h4.trans h5)))

private def succBits : List Turing.PartrecToTM2.Γ' → List Turing.PartrecToTM2.Γ'
  | [] => [.bit1]
  | .bit0 :: xs => .bit1 :: xs
  | .bit1 :: xs => .bit0 :: succBits xs
  | _ :: xs => xs

private lemma trPosNum_succ (a : PosNum) :
    Turing.PartrecToTM2.trPosNum a.succ = succBits (Turing.PartrecToTM2.trPosNum a) := by
  induction a with
  | one => rfl
  | bit0 _ => rfl
  | bit1 _ ih => simp [PosNum.succ, Turing.PartrecToTM2.trPosNum, succBits, ih]

private lemma trNat_succ (n : ℕ) :
    Turing.PartrecToTM2.trNat (n + 1) = succBits (Turing.PartrecToTM2.trNat n) := by
  simp only [Turing.PartrecToTM2.trNat, Nat.cast_succ, Num.add_one]
  rcases (n : Num) with _ | a
  · rfl
  · exact trPosNum_succ a

private lemma primrec_trNat : Primrec Turing.PartrecToTM2.trNat := by
  have hsucc : Primrec succBits := by
    let x := Primrec.fst.comp
      (Primrec.snd (α := List Turing.PartrecToTM2.Γ')
        (β := Turing.PartrecToTM2.Γ' × List Turing.PartrecToTM2.Γ' ×
          List Turing.PartrecToTM2.Γ'))
    let xs := Primrec.fst.comp
      (Primrec.snd.comp
        (Primrec.snd (α := List Turing.PartrecToTM2.Γ')
          (β := Turing.PartrecToTM2.Γ' × List Turing.PartrecToTM2.Γ' ×
            List Turing.PartrecToTM2.Γ')))
    let ih := Primrec.snd.comp
      (Primrec.snd.comp
        (Primrec.snd (α := List Turing.PartrecToTM2.Γ')
          (β := Turing.PartrecToTM2.Γ' × List Turing.PartrecToTM2.Γ' ×
            List Turing.PartrecToTM2.Γ')))
    refine (Primrec.list_rec Primrec.id (Primrec.const [.bit1])
      (Primrec.nat_casesOn (Primrec.encode.comp x)
        xs
        (Primrec.nat_casesOn Primrec.snd
          (xs.comp Primrec.fst)
          (Primrec.nat_casesOn Primrec.snd
            (Primrec₂.comp Primrec.list_cons
              (Primrec.const Turing.PartrecToTM2.Γ'.bit1)
              (xs.comp (Primrec.fst.comp Primrec.fst)))
            (Primrec₂.comp Primrec.list_cons
              (Primrec.const Turing.PartrecToTM2.Γ'.bit0)
              (ih.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))).to₂).to₂).to₂).to₂).of_eq
      fun l ↦ ?_
    induction l with
    | nil => rfl
    | cons c cs ih_l =>
      dsimp only [id]
      cases c <;> try rfl
      exact congrArg (Turing.PartrecToTM2.Γ'.bit0 :: ·) ih_l
  exact (Primrec.nat_rec₁ [] (hsucc.comp Primrec.snd).to₂).of_eq fun n ↦ by
    induction n with
    | zero => exact Turing.PartrecToTM2.trNat_zero.symm
    | succ n ih => rw [trNat_succ, ← ih]

private lemma primrec_univInputList : Primrec univInputList := by
  have hpair : Primrec (fun q : Nat.Partrec.Code × ℕ ↦ Nat.pair (Encodable.encode q.1) q.2) :=
    Primrec₂.natPair.comp (Primrec.encode.comp Primrec.fst) Primrec.snd
  have htrList : Primrec (fun n : ℕ ↦ Turing.PartrecToTM2.trList [n]) :=
    (Primrec.list_append.comp primrec_trNat (Primrec.const [.cons])).of_eq fun _ ↦ rfl
  let elemFn : Turing.PartrecToTM2.Γ' → UnivTM0Γ :=
    fun a ↦ (false, Function.update (fun _ ↦ none) .main (some a))
  have helem : Primrec elemFn := by
    refine (Primrec.nat_casesOn (Primrec.encode (α := Turing.PartrecToTM2.Γ'))
      (Primrec.const (elemFn .consₗ))
      (Primrec.nat_casesOn Primrec.snd
        (Primrec.const (elemFn .cons))
        (Primrec.nat_casesOn Primrec.snd
          (Primrec.const (elemFn .bit0))
          (Primrec.const (elemFn .bit1)).to₂).to₂).to₂).of_eq fun a ↦ ?_
    cases a <;> rfl
  have hL' : Primrec (fun l : List Turing.PartrecToTM2.Γ' ↦ l.reverse.map elemFn) :=
    Primrec.list_map Primrec.list_reverse (helem.comp Primrec.snd).to₂
  have hsnd : Primrec (fun x : UnivTM0Γ ↦ x.2) := Primrec.snd
  have htrInit : Primrec (Turing.TM2to1.trInit (K := Turing.PartrecToTM2.K')
      (Γ := fun _ ↦ Turing.PartrecToTM2.Γ') .main) :=
    (Primrec₂.comp Primrec.list_cons
      (Primrec.pair (Primrec.const true) (hsnd.comp (Primrec.list_headI.comp hL')))
      (Primrec.list_tail.comp hL')).of_eq fun _ ↦ rfl
  exact htrInit.comp (htrList.comp hpair)

public section

/-- **Markov–Post Theorem (1947)**: there exists a finite primitive-codable alphabet `B` and a
finite symmetric set of defining relations `R : Finset (FreeSemigroup B × FreeSemigroup B)` whose
semigroup word problem is undecidable (`¬ ComputablePred`). -/
theorem exists_finite_symmetric_undecidable_wordProblem :
    ∃ (B : Type) (_ : Fintype B) (_ : Primcodable B)
      (R : Finset (FreeSemigroup B × FreeSemigroup B)),
      (∀ p ∈ R, (p.2, p.1) ∈ R) ∧
      ¬ ComputablePred fun p : FreeSemigroup B × FreeSemigroup B ↦
        SemigroupPresentation.con (R : Set (FreeSemigroup B × FreeSemigroup B)) p.1 p.2 := by
  let B := PostSym UnivTM0Γ ↥univTM0Supp
  let R : Finset (FreeSemigroup B × FreeSemigroup B) := postSymRels univTM0Machine
  refine ⟨B, inferInstance, inferInstance, R, postSymRels_symm univTM0Machine, ?_⟩
  intro hcomp
  let f : Nat.Partrec.Code × ℕ → FreeSemigroup B × FreeSemigroup B :=
    fun q ↦ (postInitWord (univInputList q), postHaltWord)
  have hf : Computable f :=
    ((primrec_postInitWord (Γ := UnivTM0Γ) (Λ := ↥univTM0Supp)).comp
      primrec_univInputList).pair (Primrec.const postHaltWord) |>.to_comp
  have hred : ManyOneReducible
      (fun q : Nat.Partrec.Code × ℕ ↦ q ∈ Nat.Partrec.Code.pairedHaltingSet)
      (fun p : FreeSemigroup B × FreeSemigroup B ↦
        SemigroupPresentation.con (R : Set (FreeSemigroup B × FreeSemigroup B)) p.1 p.2) := by
    refine ⟨f, hf, fun q ↦ ?_⟩
    dsimp only [f, R]
    rw [Nat.Partrec.Code.mem_pairedHaltingSet, con_postSymRels_postInitWord_iff,
      univTM0Machine_eval_dom]
  exact Nat.Partrec.Code.isOneOneComplete_pairedHaltingSet.isManyOneComplete.not_computablePred
    (ComputablePred.computable_of_manyOneReducible hred hcomp)

end

end UniversalTM0

/-! ### 2. Sharpness Witness: Decidability of the Empty Presentation -/

public section

section EmptyPresentation

/-- Two words are congruent modulo the empty relation set `∅` if and only if they are equal. -/
theorem con_empty_iff {A : Type*} {u v : FreeSemigroup A} :
    SemigroupPresentation.con (∅ : Set (FreeSemigroup A × FreeSemigroup A)) u v ↔ u = v := by
  rw [con_iff_reflTransGen_isElementaryStep]
  constructor
  · intro h
    induction h with
    | refl => rfl
    | tail _ hstep _ =>
      rcases hstep with ⟨_, _, _, _, hrs, _, _⟩
      exact (symmMem_iff.mp hrs).elim False.elim False.elim
  · rintro rfl; exact .refl

/-- The word problem for the empty semigroup presentation `⟨B | ∅⟩` is decidable on any
primitive-codable alphabet `B`. -/
theorem computablePred_con_empty (B : Type*) [Primcodable B] :
    ComputablePred fun p : FreeSemigroup B × FreeSemigroup B ↦
      SemigroupPresentation.con (∅ : Set (FreeSemigroup B × FreeSemigroup B)) p.1 p.2 := by
  have heq : ComputablePred fun p : FreeSemigroup B × FreeSemigroup B ↦ p.1 = p.2 := by
    obtain ⟨d, hd⟩ : PrimrecPred fun p : FreeSemigroup B × FreeSemigroup B ↦ p.1 = p.2 :=
      Primrec.eq.comp Primrec.fst Primrec.snd
    exact ⟨d, hd.to_comp⟩
  exact heq.of_eq fun p ↦ con_empty_iff.symm

end EmptyPresentation

end

end SemigroupPresentation
