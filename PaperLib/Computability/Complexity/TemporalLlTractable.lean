module

public import PaperLib.Computability.Complexity.BooleanMatrixReach
public import PaperLib.Computability.Complexity.TemporalCSPComplexity
public import PaperLib.Logic.Temporal.LinearNormalForms
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial

/-!
# Polynomial-Time Temporal CSP Tractability for `opLl`

This module proves unconditional polynomial-time tractability for `opLl`-preserved temporal CSPs
under standard Lean axioms (`structureCSP_mem_P_of_opLl`). Using the `LlClause` syntactic normal
form (`isPolymorphism_opLl_iff_llClauses`) and the Boolean-matrix reachability primitives in
`BooleanMatrixReach`, we implement an iterated forced-equality and sink-SCC peeling algorithm in
polynomial time on multi-tape Turing machines. Each outer round peels sink strongly connected
components of the forced-equality digraph on the greatest free set and merges vertices within each
peeled sink SCC; after `m` outer iterations the equivalence relation stabilizes, and a
lexicographic rank `(peelRound, classMin)` witnesses soundness while original-assignment minimality
witnesses completeness.

## Main results

* `PaperLib.CSP.structureCSP_mem_P_of_opLl`: `opLl`-preserved temporal CSPs are in `P`.

## References

* M. Bodirsky and J. Kára, "The complexity of temporal constraint satisfaction problems",
  *Journal of the ACM* 57(2), Article 9, 2010 (DOI: 10.1145/1667053.1667058), Section 5 &
  Theorem 50.
-/

public section

namespace PaperLib.CSP

open FirstOrder FirstOrder.Language Cslib.Logic Cslib.Logic.PL Cslib.Complexity
open Turing.MultiTapeTM PaperLib.ModelTheory PaperLib.UniversalAlgebra PaperLib.Temporal

section OpLlAlgorithm

variable {L : Language.{0, 0}}

private noncomputable def llCheckStatic [L.Structure ℚ] (c : Constraint (AtomSym L) ℕ) : Bool :=
  match c.rel with
  | .falsum => false
  | .eq => true
  | .rel 0 r => @decide (Structure.RelMap r (Fin.elim0 : Fin 0 → ℚ)) (Classical.propDecidable _)
  | .rel (_ + 1) _ => true

private def llEqHit (vs : List ℕ) (i j : ℕ) (c : Constraint (AtomSym L) ℕ) : Bool :=
  match c.rel with
  | .eq =>
    let a := c.scope.getD 0 0; let b := c.scope.getD 1 0
    let vi := vs.getD i 0; let vj := vs.getD j 0
    ((a == vi) && (b == vj)) || ((b == vi) && (a == vj))
  | _ => false

private def llInitEqRaw (F : CSP (AtomSym L) ℕ) : List (List Bool) :=
  let vs := F.vars
  mkMat (idxList vs) fun i j =>
    (i == j) || (vs.getD i 0 == vs.getD j 0) || F.any (llEqHit vs i j)

private def llInitEq (F : CSP (AtomSym L) ℕ) : List (List Bool) :=
  transClose (idxList F.vars) (llInitEqRaw F)

private def llClauseHard {k : ℕ} (vs : List ℕ) (eq : List (List Bool))
    (c : Constraint (AtomSym L) ℕ) (cl : LlClause (k + 1)) : Bool :=
  cl.neqPairs.all fun p =>
    matGet eq (vs.idxOf (c.scope.getD p.1.1 0)) (vs.idxOf (c.scope.getD p.2.1 0))

private def llNoEmptyHard (clOf : ∀ k, L.Relations (k + 1) → List (LlClause (k + 1)))
    (F : CSP (AtomSym L) ℕ) (eq : List (List Bool)) : Bool :=
  F.all fun c =>
    match c.rel with
    | .rel (k + 1) r =>
      (clOf k r).all fun cl => !llClauseHard F.vars eq c cl || cl.headGroup.isSome
    | _ => true

private def llAllowsC (clOf : ∀ k, L.Relations (k + 1) → List (LlClause (k + 1)))
    (vs : List ℕ) (eq : List (List Bool)) (U Fset : List Bool) (i : ℕ)
    (c : Constraint (AtomSym L) ℕ) : Bool :=
  match c.rel with
  | .rel (k + 1) r =>
    (clOf k r).all fun cl =>
      match cl.headGroup with
      | none => true
      | some (x, ys) =>
        !llClauseHard vs eq c cl ||
        !matGet eq (vs.idxOf (c.scope.getD x.1 0)) i ||
        !(ys.all fun y => bitGet U (vs.idxOf (c.scope.getD y.1 0))) ||
        (cl.allowAllEq && ys.all fun y => bitGet Fset (vs.idxOf (c.scope.getD y.1 0)))
  | _ => true

private def llFStep (clOf : ∀ k, L.Relations (k + 1) → List (LlClause (k + 1)))
    (p : (CSP (AtomSym L) ℕ × List (List Bool)) × List Bool) (Fset : List Bool) : List Bool :=
  let F := p.1.1; let eq := p.1.2; let U := p.2; let is := idxList F.vars
  mkMask is fun i =>
    bitGet U i && bitGet Fset i &&
      (is.all fun j => !bitGet U j || !matGet eq i j || bitGet Fset j) &&
      F.all (llAllowsC clOf F.vars eq U Fset i)

private def llComputeF (clOf : ∀ k, L.Relations (k + 1) → List (LlClause (k + 1)))
    (F : CSP (AtomSym L) ℕ) (eq : List (List Bool)) (U : List Bool) : List Bool :=
  (llFStep clOf ((F, eq), U))^[F.vars.length] U

private def llHardEdgeC (clOf : ∀ k, L.Relations (k + 1) → List (LlClause (k + 1)))
    (vs : List ℕ) (eq : List (List Bool)) (U : List Bool) (i j : ℕ)
    (c : Constraint (AtomSym L) ℕ) : Bool :=
  match c.rel with
  | .rel (k + 1) r =>
    (clOf k r).any fun cl =>
      match cl.headGroup with
      | none => false
      | some (x, ys) =>
        llClauseHard vs eq c cl &&
        matGet eq (vs.idxOf (c.scope.getD x.1 0)) i &&
        (ys.all fun y => bitGet U (vs.idxOf (c.scope.getD y.1 0))) &&
        (ys.any fun y => matGet eq (vs.idxOf (c.scope.getD y.1 0)) j)
  | _ => false

private def llAdjMat (clOf : ∀ k, L.Relations (k + 1) → List (LlClause (k + 1)))
    (F : CSP (AtomSym L) ℕ) (eq : List (List Bool)) (U Fset : List Bool) : List (List Bool) :=
  let is := idxList F.vars
  mkMat is fun i j =>
    (i == j) || (bitGet Fset i && bitGet Fset j &&
      (matGet eq i j || F.any (llHardEdgeC clOf F.vars eq U i j)))

private def llIsSink (is : List ℕ) (Fset : List Bool) (reach : List (List Bool)) (i : ℕ) : Bool :=
  bitGet Fset i && is.all fun j => !bitGet Fset j || !matGet reach i j || matGet reach j i

private def llPeelStep (clOf : ∀ k, L.Relations (k + 1) → List (LlClause (k + 1)))
    (p : CSP (AtomSym L) ℕ × List (List Bool)) (st : List Bool × List (List Bool)) :
    List Bool × List (List Bool) :=
  let F := p.1; let eq := p.2; let U := st.1; let accEq := st.2
  let is := idxList F.vars
  let Fset := llComputeF clOf F eq U
  let reach := transClose is (llAdjMat clOf F eq U Fset)
  let U' := mkMask is fun i => bitGet U i && !llIsSink is Fset reach i
  let accEq' := mkMat is fun i j =>
    matGet accEq i j || (llIsSink is Fset reach i && llIsSink is Fset reach j && matGet reach i j)
  (U', accEq')

private def llPeelRun (clOf : ∀ k, L.Relations (k + 1) → List (LlClause (k + 1)))
    (F : CSP (AtomSym L) ℕ) (eq : List (List Bool)) : List Bool × List (List Bool) :=
  (llPeelStep clOf (F, eq))^[F.vars.length] (mkMask (idxList F.vars) fun _ => true, eq)

private def llOuterStep (clOf : ∀ k, L.Relations (k + 1) → List (LlClause (k + 1)))
    (F : CSP (AtomSym L) ℕ) (eq : List (List Bool)) : List (List Bool) :=
  transClose (idxList F.vars) (llPeelRun clOf F eq).2

private def llEqStar (clOf : ∀ k, L.Relations (k + 1) → List (LlClause (k + 1)))
    (F : CSP (AtomSym L) ℕ) : List (List Bool) :=
  (llOuterStep clOf F)^[F.vars.length] (llInitEq F)

private noncomputable def llDec [L.Structure ℚ]
    (clOf : ∀ k, L.Relations (k + 1) → List (LlClause (k + 1)))
    (F : CSP (AtomSym L) ℕ) : Bool :=
  let eqS := llEqStar clOf F
  CSP.validArity atomArity F && F.all (llCheckStatic (L := L)) &&
    llNoEmptyHard clOf F eqS && !(llPeelRun clOf F eqS).1.any id

private def IsEqMat (m : ℕ) (eq : List (List Bool)) : Prop :=
  (∀ i < m, matGet eq i i = true) ∧
  (∀ i j, i < m → j < m → matGet eq i j = true → matGet eq j i = true) ∧
  (∀ i j k, i < m → j < m → k < m →
    matGet eq i j = true → matGet eq j k = true → matGet eq i k = true)

private theorem computableInPolyTime_llDec [Finite (AtomSym L)] [L.Structure ℚ]
    (enc : AtomSym L ↪ List Bool)
    (clOf : ∀ k, L.Relations (k + 1) → List (LlClause (k + 1))) :
    ComputableInPolyTime (llDec (L := L) clOf) (encCSP enc encNat) encBool := by
  classical
  let encF := encCSP enc encNat; let encC := encConstraint enc encNat
  let encM := encList encBits; let encFE := encPair encF encM
  let encFEU := encPair encFE encBits; let encFEUF := encPair encFEU encBits
  have hvars := computableInPolyTime_cspVars enc
  have hlen : ComputableInPolyTime (fun F : CSP (AtomSym L) ℕ => F.vars.length) encF encUnary :=
    (ComputableInPolyTime.length_list encNat).comp hvars
  have hisF := computableInPolyTime_idxList hvars
  have hboundF : PolyBounded (fun F : CSP (AtomSym L) ℕ => (encF F).length)
      (fun F => F.vars.length) :=
    .mono .self (length_cspVars_le_length_encCSP enc)
  have hcheckStatic : ComputableInPolyTime
      (fun F : CSP (AtomSym L) ℕ => F.all (llCheckStatic (L := L))) encF encBool := by
    refine ComputableInPolyTime.allWithInput ComputableInPolyTime.id' ?_
    have htag := encConstraint_rel_polyTime (ComputableInPolyTime.snd encF encC)
    refine (ComputableInPolyTime.finite_cases (output := encBool) htag
      (branch := fun (s : AtomSym L) (_ : CSP (AtomSym L) ℕ × Constraint (AtomSym L) ℕ) =>
        match s with
        | .falsum => false | .eq => true
        | .rel 0 r => decide (Structure.RelMap r (Fin.elim0 : Fin 0 → ℚ))
        | .rel (_ + 1) _ => true)
      (fun s => by
        cases s with
        | falsum => exact ComputableInPolyTime.const false
        | eq => exact ComputableInPolyTime.const true
        | rel k r =>
          cases k with
          | zero => exact ComputableInPolyTime.const _
          | succ k => exact ComputableInPolyTime.const true)).of_enc_eq fun x => by
            cases h : x.2.rel <;> simp [llCheckStatic, h]
  have hinitEqRaw_poly : ComputableInPolyTime (llInitEqRaw (L := L)) encF encM := by
    refine computableInPolyTime_mkMat hisF ?_
    let encFI := encPair encF encUnary; let encFIJ := encPair encFI encUnary
    have hF := (ComputableInPolyTime.fst encF encUnary).comp
      (ComputableInPolyTime.fst encFI encUnary)
    have hi := (ComputableInPolyTime.snd encF encUnary).comp
      (ComputableInPolyTime.fst encFI encUnary)
    have hj := ComputableInPolyTime.snd encFI encUnary
    have hvs := hvars.comp hF
    have hvi := ComputableInPolyTime.listGetDWithInput hvs hi 0
    have hvj := ComputableInPolyTime.listGetDWithInput hvs hj 0
    have hany : ComputableInPolyTime
        (fun q : (CSP (AtomSym L) ℕ × ℕ) × ℕ => q.1.1.any (llEqHit q.1.1.vars q.1.2 q.2))
        encFIJ encBool := by
      refine ComputableInPolyTime.anyWithInput hF ?_
      have hbase := ComputableInPolyTime.fst encFIJ encC
      have hc := ComputableInPolyTime.snd encFIJ encC
      have htag := encConstraint_rel_polyTime hc; have hsc := encConstraint_scope_polyTime hc
      have ha := ComputableInPolyTime.listGetDWithInput hsc (ComputableInPolyTime.const 0) 0
      have hb := ComputableInPolyTime.listGetDWithInput hsc (ComputableInPolyTime.const 1) 0
      have hvi' := hvi.comp hbase; have hvj' := hvj.comp hbase
      refine (ComputableInPolyTime.finite_cases (output := encBool) htag
        (branch := fun (s : AtomSym L)
          (q : ((CSP (AtomSym L) ℕ × ℕ) × ℕ) × Constraint (AtomSym L) ℕ) =>
          match s with
          | .eq =>
            let a := q.2.scope.getD 0 0; let b := q.2.scope.getD 1 0
            let vi := q.1.1.1.vars.getD q.1.1.2 0; let vj := q.1.1.1.vars.getD q.1.2 0
            ((a == vi) && (b == vj)) || ((b == vi) && (a == vj))
          | _ => false)
        (fun s => by
          cases s with
          | eq =>
            exact ((ComputableInPolyTime.beq ha hvi').bool_and'
              (ComputableInPolyTime.beq hb hvj')).bool_or'
              ((ComputableInPolyTime.beq hb hvi').bool_and'
                (ComputableInPolyTime.beq ha hvj'))
          | falsum | rel _ _ => exact ComputableInPolyTime.const false)).of_enc_eq fun _ => rfl
    exact ((ComputableInPolyTime.beq hi hj).bool_or'
      (ComputableInPolyTime.beq hvi hvj)).bool_or' hany
  have hinitEq_poly : ComputableInPolyTime (llInitEq (L := L)) encF encM :=
    computableInPolyTime_transClose hvars hinitEqRaw_poly hboundF
  have hnoEmpty_poly : ComputableInPolyTime
      (fun p : CSP (AtomSym L) ℕ × List (List Bool) => llNoEmptyHard clOf p.1 p.2)
      encFE encBool := by
    have hF := ComputableInPolyTime.fst encF encM; have hEq := ComputableInPolyTime.snd encF encM
    refine ComputableInPolyTime.allWithInput hF ?_
    have hbase := ComputableInPolyTime.fst encFE encC
    have hc := ComputableInPolyTime.snd encFE encC
    have hvs := hvars.comp (hF.comp hbase); have hEq' := hEq.comp hbase
    have htag := encConstraint_rel_polyTime hc; have hsc := encConstraint_scope_polyTime hc
    have hidx (a : ℕ) := ComputableInPolyTime.idxOfWithInput hvs
      (ComputableInPolyTime.listGetDWithInput hsc (ComputableInPolyTime.const a) 0)
    refine (ComputableInPolyTime.finite_cases (output := encBool) htag
      (branch := fun (s : AtomSym L)
        (q : (CSP (AtomSym L) ℕ × List (List Bool)) × Constraint (AtomSym L) ℕ) =>
        match s with
        | .rel (k + 1) r =>
          (clOf k r).all fun cl => !llClauseHard q.1.1.vars q.1.2 q.2 cl || cl.headGroup.isSome
        | _ => true)
      (fun s => by
        cases s with
        | falsum | eq => exact ComputableInPolyTime.const true
        | rel k r =>
          cases k with
          | zero => exact ComputableInPolyTime.const true
          | succ k =>
            refine computableInPolyTime_allConst (clOf k r) fun cl _ => ?_
            have hch := computableInPolyTime_allConst cl.neqPairs fun p _ =>
              computableInPolyTime_matGet hEq' (hidx p.1.1) (hidx p.2.1)
            exact (ComputableInPolyTime.bool_not.comp hch).bool_or'
              (ComputableInPolyTime.const cl.headGroup.isSome))).of_enc_eq fun _ => rfl
  have hfStep_poly : ComputableInPolyTime
      (fun q : ((CSP (AtomSym L) ℕ × List (List Bool)) × List Bool) × List Bool =>
        llFStep clOf q.1 q.2) encFEUF encBits := by
    have hFE := (ComputableInPolyTime.fst encFE encBits).comp
      (ComputableInPolyTime.fst encFEU encBits)
    have hF := (ComputableInPolyTime.fst encF encM).comp hFE
    have hEq := (ComputableInPolyTime.snd encF encM).comp hFE
    have hU := (ComputableInPolyTime.snd encFE encBits).comp
      (ComputableInPolyTime.fst encFEU encBits)
    have hFs := ComputableInPolyTime.snd encFEU encBits
    refine computableInPolyTime_mkMask (hisF.comp hF) ?_
    let encQ := encPair encFEUF encUnary
    have hq := ComputableInPolyTime.fst encFEUF encUnary
    have hi := ComputableInPolyTime.snd encFEUF encUnary
    have hFq := hF.comp hq; have hEqq := hEq.comp hq
    have hUq := hU.comp hq; have hFsq := hFs.comp hq
    have hcl_eq : ComputableInPolyTime
        (fun z : (((CSP (AtomSym L) ℕ × List (List Bool)) × List Bool) × List Bool) × ℕ =>
          (idxList z.1.1.1.1.vars).all fun j =>
            !bitGet z.1.1.2 j || !matGet z.1.1.1.2 z.2 j || bitGet z.1.2 j) encQ encBool := by
      refine ComputableInPolyTime.allWithInput ((hisF.comp hF).comp hq) ?_
      have hbase := ComputableInPolyTime.fst encQ encUnary
      have hj := ComputableInPolyTime.snd encQ encUnary
      exact ((ComputableInPolyTime.bool_not.comp
          (computableInPolyTime_bitGet (hUq.comp hbase) hj)).bool_or'
        (ComputableInPolyTime.bool_not.comp
          (computableInPolyTime_matGet (hEqq.comp hbase) (hi.comp hbase) hj))).bool_or'
        (computableInPolyTime_bitGet (hFsq.comp hbase) hj)
    have hallC : ComputableInPolyTime
        (fun z : (((CSP (AtomSym L) ℕ × List (List Bool)) × List Bool) × List Bool) × ℕ =>
          z.1.1.1.1.all (llAllowsC clOf z.1.1.1.1.vars z.1.1.1.2 z.1.1.2 z.1.2 z.2))
        encQ encBool := by
      refine ComputableInPolyTime.allWithInput hFq ?_
      have hbase := ComputableInPolyTime.fst encQ encC
      have hc := ComputableInPolyTime.snd encQ encC
      have hvs := hvars.comp (hFq.comp hbase)
      have hEqc := hEqq.comp hbase
      have hUc := hUq.comp hbase
      have hFsc := hFsq.comp hbase
      have hic := hi.comp hbase
      have htag := encConstraint_rel_polyTime hc
      have hsc := encConstraint_scope_polyTime hc
      have hidx (a : ℕ) := ComputableInPolyTime.idxOfWithInput hvs
        (ComputableInPolyTime.listGetDWithInput hsc (ComputableInPolyTime.const a) 0)
      refine (ComputableInPolyTime.finite_cases (output := encBool) htag
        (branch := fun (s : AtomSym L)
          (w : ((((CSP (AtomSym L) ℕ × List (List Bool)) × List Bool) × List Bool) × ℕ) ×
            Constraint (AtomSym L) ℕ) =>
          match s with
          | .rel (k + 1) r =>
            (clOf k r).all fun cl =>
              match cl.headGroup with
              | none => true
              | some (x, ys) =>
                !llClauseHard w.1.1.1.1.1.vars w.1.1.1.1.2 w.2 cl ||
                !matGet w.1.1.1.1.2 (w.1.1.1.1.1.vars.idxOf (w.2.scope.getD x.1 0)) w.1.2 ||
                !(ys.all fun y =>
                  bitGet w.1.1.1.2 (w.1.1.1.1.1.vars.idxOf (w.2.scope.getD y.1 0))) ||
                (cl.allowAllEq && ys.all fun y =>
                  bitGet w.1.1.2 (w.1.1.1.1.1.vars.idxOf (w.2.scope.getD y.1 0)))
          | _ => true)
        (fun s => by
          cases s with
          | falsum | eq => exact ComputableInPolyTime.const true
          | rel k r =>
            cases k with
            | zero => exact ComputableInPolyTime.const true
            | succ k =>
              refine computableInPolyTime_allConst (clOf k r) fun cl _ => ?_
              cases hg : cl.headGroup with
              | none => exact ComputableInPolyTime.const true
              | some xy =>
                have hch := computableInPolyTime_allConst cl.neqPairs fun p _ =>
                  computableInPolyTime_matGet hEqc (hidx p.1.1) (hidx p.2.1)
                exact (((ComputableInPolyTime.bool_not.comp hch).bool_or'
                  (ComputableInPolyTime.bool_not.comp
                    (computableInPolyTime_matGet hEqc (hidx xy.1.1) hic))).bool_or'
                  (ComputableInPolyTime.bool_not.comp
                    (computableInPolyTime_allConst xy.2 fun y _ =>
                      computableInPolyTime_bitGet hUc (hidx y.1)))).bool_or'
                  ((ComputableInPolyTime.const cl.allowAllEq).bool_and'
                    (computableInPolyTime_allConst xy.2 fun y _ =>
                      computableInPolyTime_bitGet hFsc (hidx y.1))))).of_enc_eq fun _ => rfl
    exact (((computableInPolyTime_bitGet hUq hi).bool_and'
      (computableInPolyTime_bitGet hFsq hi)).bool_and' hcl_eq).bool_and' hallC
  have hcompF_poly : ComputableInPolyTime
      (fun q : (CSP (AtomSym L) ℕ × List (List Bool)) × List Bool =>
        llComputeF clOf q.1.1 q.1.2 q.2) encFEU encBits := by
    have hcnt := hlen.comp
      ((ComputableInPolyTime.fst encF encM).comp (ComputableInPolyTime.fst encFE encBits))
    have hinit := ComputableInPolyTime.snd encFE encBits
    have hgrowth : PolyBounded
        (fun q : (CSP (AtomSym L) ℕ × List (List Bool)) × List Bool => (encFEU q).length)
        (fun q => q.1.1.vars.length) :=
      .mono .self fun q => (length_cspVars_le_length_encCSP enc q.1.1).trans (by
        simp only [encFEU, encFE, encF, length_encPair]; omega)
    exact ComputableInPolyTime.iterateWithInput_of_bounded_growth hcnt hinit hfStep_poly
      ⟨hgrowth, fun q S => by
        change (llFStep clOf q S).length ≤ S.length + q.1.1.vars.length
        rw [show (llFStep clOf q S).length = q.1.1.vars.length from length_mkMask _ _]; omega⟩
  have hadj_poly : ComputableInPolyTime
      (fun q : ((CSP (AtomSym L) ℕ × List (List Bool)) × List Bool) × List Bool =>
        llAdjMat clOf q.1.1.1 q.1.1.2 q.1.2 q.2) encFEUF encM := by
    have hFE := (ComputableInPolyTime.fst encFE encBits).comp
      (ComputableInPolyTime.fst encFEU encBits)
    have hF := (ComputableInPolyTime.fst encF encM).comp hFE
    have hEq := (ComputableInPolyTime.snd encF encM).comp hFE
    have hU := (ComputableInPolyTime.snd encFE encBits).comp
      (ComputableInPolyTime.fst encFEU encBits)
    have hFs := ComputableInPolyTime.snd encFEU encBits
    refine computableInPolyTime_mkMat (hisF.comp hF) ?_
    let encQI := encPair encFEUF encUnary; let encQIJ := encPair encQI encUnary
    have hq := (ComputableInPolyTime.fst encFEUF encUnary).comp
      (ComputableInPolyTime.fst encQI encUnary)
    have hi := (ComputableInPolyTime.snd encFEUF encUnary).comp
      (ComputableInPolyTime.fst encQI encUnary)
    have hj := ComputableInPolyTime.snd encQI encUnary
    have hFq := hF.comp hq; have hEqq := hEq.comp hq
    have hUq := hU.comp hq; have hFsq := hFs.comp hq
    have hanyE : ComputableInPolyTime
        (fun z : ((((CSP (AtomSym L) ℕ × List (List Bool)) × List Bool) × List Bool) × ℕ) × ℕ =>
          z.1.1.1.1.1.any (llHardEdgeC clOf z.1.1.1.1.1.vars z.1.1.1.1.2 z.1.1.1.2 z.1.2 z.2))
        encQIJ encBool := by
      refine ComputableInPolyTime.anyWithInput hFq ?_
      have hbase := ComputableInPolyTime.fst encQIJ encC
      have hc := ComputableInPolyTime.snd encQIJ encC
      have hvs := hvars.comp (hFq.comp hbase); have hEqc := hEqq.comp hbase
      have hUc := hUq.comp hbase; have hic := hi.comp hbase; have hjc := hj.comp hbase
      have htag := encConstraint_rel_polyTime hc; have hsc := encConstraint_scope_polyTime hc
      have hidx (a : ℕ) := ComputableInPolyTime.idxOfWithInput hvs
        (ComputableInPolyTime.listGetDWithInput hsc (ComputableInPolyTime.const a) 0)
      refine (ComputableInPolyTime.finite_cases (output := encBool) htag
        (branch := fun (s : AtomSym L)
          (w : (((((CSP (AtomSym L) ℕ × List (List Bool)) × List Bool) × List Bool) × ℕ) × ℕ) ×
            Constraint (AtomSym L) ℕ) =>
          match s with
          | .rel (k + 1) r =>
            (clOf k r).any fun cl =>
              match cl.headGroup with
              | none => false
              | some (x, ys) =>
                llClauseHard w.1.1.1.1.1.1.vars w.1.1.1.1.1.2 w.2 cl &&
                matGet w.1.1.1.1.1.2 (w.1.1.1.1.1.1.vars.idxOf (w.2.scope.getD x.1 0)) w.1.1.2 &&
                (ys.all fun y =>
                  bitGet w.1.1.1.1.2 (w.1.1.1.1.1.1.vars.idxOf (w.2.scope.getD y.1 0))) &&
                (ys.any fun y =>
                  matGet w.1.1.1.1.1.2 (w.1.1.1.1.1.1.vars.idxOf (w.2.scope.getD y.1 0)) w.1.2)
          | _ => false)
        (fun s => by
          cases s with
          | falsum | eq => exact ComputableInPolyTime.const false
          | rel k r =>
            cases k with
            | zero => exact ComputableInPolyTime.const false
            | succ k =>
              refine ComputableInPolyTime.anyConst (clOf k r) fun cl _ => ?_
              cases hg : cl.headGroup with
              | none => exact ComputableInPolyTime.const false
              | some xy =>
                have hch := computableInPolyTime_allConst cl.neqPairs fun p _ =>
                  computableInPolyTime_matGet hEqc (hidx p.1.1) (hidx p.2.1)
                exact ((hch.bool_and'
                  (computableInPolyTime_matGet hEqc (hidx xy.1.1) hic)).bool_and'
                  (computableInPolyTime_allConst xy.2 fun y _ =>
                    computableInPolyTime_bitGet hUc (hidx y.1))).bool_and'
                  (ComputableInPolyTime.anyConst xy.2 fun y _ =>
                    computableInPolyTime_matGet hEqc (hidx y.1) hjc))).of_enc_eq fun _ => rfl
    exact (ComputableInPolyTime.beq hi hj).bool_or'
      (((computableInPolyTime_bitGet hFsq hi).bool_and'
        (computableInPolyTime_bitGet hFsq hj)).bool_and'
        ((computableInPolyTime_matGet hEqq hi hj).bool_or' hanyE))
  let encSt := encPair encBits encM
  have hpeelStep_poly : ComputableInPolyTime
      (fun q : (CSP (AtomSym L) ℕ × List (List Bool)) × (List Bool × List (List Bool)) =>
        llPeelStep clOf q.1 q.2) (encPair encFE encSt) encSt := by
    let encQ := encPair encFE encSt
    have hFE := ComputableInPolyTime.fst encFE encSt
    have hSt := ComputableInPolyTime.snd encFE encSt
    have hF := (ComputableInPolyTime.fst encF encM).comp hFE
    have hU := (ComputableInPolyTime.fst encBits encM).comp hSt
    have hAcc := (ComputableInPolyTime.snd encBits encM).comp hSt
    have his := hisF.comp hF
    have hFs := hcompF_poly.comp (hFE.prod hU)
    have hadj := hadj_poly.comp ((hFE.prod hU).prod hFs)
    have hboundQ : PolyBounded (fun q : (CSP (AtomSym L) ℕ × List (List Bool)) ×
          (List Bool × List (List Bool)) => (encQ q).length)
        (fun q => q.1.1.vars.length) :=
      .mono .self fun q => (length_cspVars_le_length_encCSP enc q.1.1).trans (by
        simp only [encQ, encFE, encF, length_encPair]; omega)
    have hreach := computableInPolyTime_transClose (hvars.comp hF) hadj hboundQ
    have hisSink_poly : ∀ {γ : Type} {encIn : γ ↪ List Bool}
        {q : γ → (CSP (AtomSym L) ℕ × List (List Bool)) × (List Bool × List (List Bool))}
        {idx : γ → ℕ},
        ComputableInPolyTime q encIn encQ → ComputableInPolyTime idx encIn encUnary →
        ComputableInPolyTime
          (fun x =>
            let Fs := llComputeF clOf (q x).1.1 (q x).1.2 (q x).2.1
            llIsSink (idxList (q x).1.1.vars) Fs
              (transClose (idxList (q x).1.1.vars) (llAdjMat clOf (q x).1.1 (q x).1.2 (q x).2.1 Fs))
              (idx x)) encIn encBool := by
      intro γ encIn q idx hq hidx
      refine (computableInPolyTime_bitGet (hFs.comp hq) hidx).bool_and'
        (ComputableInPolyTime.allWithInput (his.comp hq) ?_)
      have hbase := ComputableInPolyTime.fst encIn encUnary
      have hj := ComputableInPolyTime.snd encIn encUnary
      have hr := (hreach.comp hq).comp hbase; have hi' := hidx.comp hbase
      exact ((ComputableInPolyTime.bool_not.comp
          (computableInPolyTime_bitGet ((hFs.comp hq).comp hbase) hj)).bool_or'
        (ComputableInPolyTime.bool_not.comp
          (computableInPolyTime_matGet hr hi' hj))).bool_or'
        (computableInPolyTime_matGet hr hj hi')
    refine (computableInPolyTime_mkMask his ?_).prod (computableInPolyTime_mkMat his ?_)
    · have hq := ComputableInPolyTime.fst encQ encUnary
      have hi := ComputableInPolyTime.snd encQ encUnary
      exact (computableInPolyTime_bitGet (hU.comp hq) hi).bool_and'
        (ComputableInPolyTime.bool_not.comp (hisSink_poly hq hi))
    · let encQI := encPair encQ encUnary
      have hq := (ComputableInPolyTime.fst encQ encUnary).comp
        (ComputableInPolyTime.fst encQI encUnary)
      have hi := (ComputableInPolyTime.snd encQ encUnary).comp
        (ComputableInPolyTime.fst encQI encUnary)
      have hj := ComputableInPolyTime.snd encQI encUnary
      exact (computableInPolyTime_matGet (hAcc.comp hq) hi hj).bool_or'
        (((hisSink_poly hq hi).bool_and' (hisSink_poly hq hj)).bool_and'
          (computableInPolyTime_matGet (hreach.comp hq) hi hj))
  have hpeelRun_poly : ComputableInPolyTime
      (fun p : CSP (AtomSym L) ℕ × List (List Bool) => llPeelRun clOf p.1 p.2) encFE encSt := by
    have hF := ComputableInPolyTime.fst encF encM; have hEq := ComputableInPolyTime.snd encF encM
    have hinitU : ComputableInPolyTime
        (fun p : CSP (AtomSym L) ℕ × List (List Bool) => mkMask (idxList p.1.vars) fun _ => true)
        encFE encBits :=
      computableInPolyTime_mkMask (hisF.comp hF)
        (ComputableInPolyTime.const (encIn := encPair encFE encUnary) true)
    have hboundFE : PolyBounded
        (fun p : CSP (AtomSym L) ℕ × List (List Bool) => (encFE p).length)
        (fun p => p.1.vars.length) :=
      .mono .self fun p => (length_cspVars_le_length_encCSP enc p.1).trans (by
        simp only [encFE, encF, length_encPair]; omega)
    have hgrowth : PolyBounded
        (fun p : CSP (AtomSym L) ℕ × List (List Bool) => (encFE p).length)
        (fun p => 2 * p.1.vars.length + 1 + p.1.vars.length * (2 * p.1.vars.length + 1)) :=
      ((PolyBounded.const 2).mul hboundFE |>.add (PolyBounded.const 1)).add
        (hboundFE.mul ((PolyBounded.const 2).mul hboundFE |>.add (PolyBounded.const 1)))
    exact ComputableInPolyTime.iterateWithInput_of_bounded_growth (hlen.comp hF) (hinitU.prod hEq)
      hpeelStep_poly ⟨hgrowth, fun p st => by
        have h1 : ((llPeelStep clOf p st).1).length = p.1.vars.length := length_mkMask _ _
        have h2 : (encList encBits (llPeelStep clOf p st).2).length ≤
            p.1.vars.length * (2 * p.1.vars.length + 1) := length_encList_mkMat _
        simp only [encSt, encM, length_encPair, encBits, Function.Embedding.refl_apply]
        rw [h1]
        exact (Nat.add_le_add_left h2 _).trans (Nat.le_add_left _ _)⟩
  have houter_poly : ComputableInPolyTime
      (fun p : CSP (AtomSym L) ℕ × List (List Bool) => llOuterStep clOf p.1 p.2) encFE encM :=
    computableInPolyTime_transClose (hvars.comp (ComputableInPolyTime.fst encF encM))
      ((ComputableInPolyTime.snd encBits encM).comp hpeelRun_poly)
      (.mono .self fun p => (length_cspVars_le_length_encCSP enc p.1).trans (by
        simp only [encFE, encF, length_encPair]; omega))
  have heqStar_poly : ComputableInPolyTime (llEqStar clOf) encF encM := by
    have hgrowth : PolyBounded (fun F : CSP (AtomSym L) ℕ => (encF F).length)
        (fun F => F.vars.length * (2 * F.vars.length + 1)) :=
      hboundF.mul ((PolyBounded.const 2).mul hboundF |>.add (PolyBounded.const 1))
    exact ComputableInPolyTime.iterateWithInput_of_bounded_growth hlen hinitEq_poly houter_poly
      ⟨hgrowth, fun F eq => by
        cases hm : (idxList F.vars).length with
        | zero =>
          have hm0 : F.vars.length = 0 := by simpa [length_idxList] using hm
          simp [llOuterStep, transClose_eq_iterate, hm, llPeelRun, hm0]
        | succ n =>
          dsimp only [encM, llOuterStep]
          rw [transClose_eq_iterate, hm, Function.iterate_succ_apply']
          exact (length_encList_mkMat _).trans (Nat.le_add_left _ _)⟩
  have hfinU := (ComputableInPolyTime.fst encBits encM).comp
    (hpeelRun_poly.comp (ComputableInPolyTime.id'.prod heqStar_poly))
  exact (((CSP.computableInPolyTime_validArity enc atomArity).bool_and' hcheckStatic).bool_and'
    (hnoEmpty_poly.comp (ComputableInPolyTime.id'.prod heqStar_poly))).bool_and'
    (ComputableInPolyTime.bool_not.comp (computableInPolyTime_bitsAnyId hfinU))

private theorem llIsSink_eq_true_iff (vs : List ℕ) (Fs : List Bool) (rch : List (List Bool))
    (i : ℕ) :
    llIsSink (idxList vs) Fs rch i = true ↔
      bitGet Fs i = true ∧ ∀ k < vs.length,
        bitGet Fs k = true → matGet rch i k = true → matGet rch k i = true := by
  simp only [llIsSink, Bool.and_eq_true, List.all_eq_true, mem_idxList_iff, Bool.or_eq_true,
    Bool.not_eq_true']
  refine and_congr_right fun _ => forall₂_congr fun k _ => ?_
  cases bitGet Fs k <;> cases matGet rch i k <;> simp

private theorem llAdjMat_refl (clOf : ∀ k, L.Relations (k + 1) → List (LlClause (k + 1)))
    (F : CSP (AtomSym L) ℕ) (eq : List (List Bool)) (U Fs : List Bool) {a : ℕ}
    (ha : a < F.vars.length) : matGet (llAdjMat clOf F eq U Fs) a a = true := by
  simp [llAdjMat, matGet_mkMat _ ha ha]

private theorem scope_getD_eq {c : Constraint (AtomSym L) ℕ} {idx : ℕ}
    (hidx : idx < c.scope.length) : c.scope.getD idx 0 = c.scope[idx]'hidx := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]

private theorem idxOf_scope_lt {F : CSP (AtomSym L) ℕ} {c : Constraint (AtomSym L) ℕ}
    (hc : c ∈ F) {idx : ℕ} (hidx : idx < c.scope.length) :
    F.vars.idxOf (c.scope[idx]'hidx) < F.vars.length :=
  List.idxOf_lt_length_iff.mpr (List.mem_flatMap.mpr ⟨c, hc, List.getElem_mem hidx⟩)

private theorem llInitEqRaw_refl (F : CSP (AtomSym L) ℕ) {i : ℕ} (hi : i < F.vars.length) :
    matGet (llInitEqRaw F) i i = true := by
  simp [llInitEqRaw, matGet_mkMat _ hi hi]

private theorem llInitEqRaw_symm (F : CSP (AtomSym L) ℕ) {i j : ℕ}
    (hi : i < F.vars.length) (hj : j < F.vars.length)
    (h : matGet (llInitEqRaw F) i j = true) : matGet (llInitEqRaw F) j i = true := by
  rw [llInitEqRaw, matGet_mkMat _ hi hj] at h
  rw [llInitEqRaw, matGet_mkMat _ hj hi]
  simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at h ⊢
  rcases h with (rfl | hvv) | ⟨c, hc, hhit⟩
  · exact Or.inl (Or.inl rfl)
  · exact Or.inl (Or.inr hvv.symm)
  · right; refine ⟨c, hc, ?_⟩
    cases hr : c.rel with
    | falsum | rel _ _ => simp [llEqHit, hr] at hhit
    | eq =>
      simp only [llEqHit, hr, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hhit ⊢
      rcases hhit with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr ⟨h2, h1⟩
      · exact Or.inl ⟨h2, h1⟩

private theorem llInitEq_isEq (F : CSP (AtomSym L) ℕ) : IsEqMat F.vars.length (llInitEq F) :=
  ⟨fun _ hi => matGet_transClose_refl _ (fun _ => llInitEqRaw_refl F) hi,
   fun _ _ hi hj h => matGet_transClose_symm _ (fun _ => llInitEqRaw_refl F)
     (fun _ _ ha hb => llInitEqRaw_symm F ha hb) hi hj h,
   fun _ _ _ hi hj hk => matGet_transClose_trans _ (fun _ => llInitEqRaw_refl F) hi hj hk⟩

private theorem llPeelStep_acc_mono (clOf : ∀ k, L.Relations (k + 1) → List (LlClause (k + 1)))
    (F : CSP (AtomSym L) ℕ) (eq : List (List Bool)) (st : List Bool × List (List Bool))
    {i j : ℕ} (hi : i < F.vars.length) (hj : j < F.vars.length)
    (h : matGet st.2 i j = true) : matGet (llPeelStep clOf (F, eq) st).2 i j = true := by
  dsimp only [llPeelStep]; rw [matGet_mkMat _ hi hj, h, Bool.true_or]

private theorem llPeelStep_acc_symm (clOf : ∀ k, L.Relations (k + 1) → List (LlClause (k + 1)))
    (F : CSP (AtomSym L) ℕ) (eq : List (List Bool)) (st : List Bool × List (List Bool))
    (hs : ∀ i j, i < F.vars.length → j < F.vars.length →
      matGet st.2 i j = true → matGet st.2 j i = true)
    {i j : ℕ} (hi : i < F.vars.length) (hj : j < F.vars.length)
    (h : matGet (llPeelStep clOf (F, eq) st).2 i j = true) :
    matGet (llPeelStep clOf (F, eq) st).2 j i = true := by
  dsimp only [llPeelStep] at h ⊢
  rw [matGet_mkMat _ hi hj, Bool.or_eq_true] at h
  rw [matGet_mkMat _ hj hi, Bool.or_eq_true]
  rcases h with h1 | h2
  · exact Or.inl (hs i j hi hj h1)
  · right
    simp only [Bool.and_eq_true] at h2 ⊢
    rcases h2 with ⟨⟨hsi, hsj⟩, hrij⟩
    have hFs_j : bitGet (llComputeF clOf F eq st.1) j = true := ((Bool.and_eq_true _ _).mp hsj).1
    have hall_i := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp hsi).2 j (mem_idxList_iff.mpr hj)
    simp only [hFs_j, hrij, Bool.not_true, Bool.false_or] at hall_i
    exact ⟨⟨hsj, hsi⟩, hall_i⟩

private theorem llPeelRun_acc_props (clOf : ∀ k, L.Relations (k + 1) → List (LlClause (k + 1)))
    (F : CSP (AtomSym L) ℕ) (eq : List (List Bool)) (heq : IsEqMat F.vars.length eq) :
    (∀ i j, i < F.vars.length → j < F.vars.length →
      matGet eq i j = true → matGet (llPeelRun clOf F eq).2 i j = true) ∧
    (∀ i j, i < F.vars.length → j < F.vars.length →
      matGet (llPeelRun clOf F eq).2 i j = true → matGet (llPeelRun clOf F eq).2 j i = true) := by
  suffices ∀ t,
      let M := ((llPeelStep clOf (F, eq))^[t] (mkMask (idxList F.vars) fun _ => true, eq)).2
      (∀ i j, i < F.vars.length → j < F.vars.length →
        matGet eq i j = true → matGet M i j = true) ∧
      (∀ i j, i < F.vars.length → j < F.vars.length →
        matGet M i j = true → matGet M j i = true) from this F.vars.length
  intro t
  induction t with
  | zero => exact ⟨fun _ _ _ _ h => h, heq.2.1⟩
  | succ t ih =>
    dsimp only; rw [Function.iterate_succ_apply']
    exact ⟨fun i j hi hj h => llPeelStep_acc_mono clOf F eq _ hi hj (ih.1 i j hi hj h),
      fun i j hi hj h => llPeelStep_acc_symm clOf F eq _ ih.2 hi hj h⟩

private theorem llOuterStep_isEq (clOf : ∀ k, L.Relations (k + 1) → List (LlClause (k + 1)))
    (F : CSP (AtomSym L) ℕ) (eq : List (List Bool)) (heq : IsEqMat F.vars.length eq) :
    IsEqMat F.vars.length (llOuterStep clOf F eq) := by
  have hpr := llPeelRun_acc_props clOf F eq heq
  have hr0 : ∀ i < F.vars.length, matGet (llPeelRun clOf F eq).2 i i = true :=
    fun i hi => hpr.1 i i hi hi (heq.1 i hi)
  exact ⟨fun i hi => matGet_transClose_refl _ hr0 hi,
    fun i j hi hj h => matGet_transClose_symm _ hr0 hpr.2 hi hj h,
    fun i j k hi hj hk => matGet_transClose_trans _ hr0 hi hj hk⟩

private theorem llOuterStep_sub (clOf : ∀ k, L.Relations (k + 1) → List (LlClause (k + 1)))
    (F : CSP (AtomSym L) ℕ) (eq : List (List Bool)) (heq : IsEqMat F.vars.length eq)
    {i j : ℕ} (hi : i < F.vars.length) (hj : j < F.vars.length)
    (h : matGet eq i j = true) : matGet (llOuterStep clOf F eq) i j = true := by
  have hpr := llPeelRun_acc_props clOf F eq heq
  have hr0 : ∀ a < F.vars.length, matGet (llPeelRun clOf F eq).2 a a = true :=
    fun a ha => hpr.1 a a ha ha (heq.1 a ha)
  exact matGet_transClose_of_base _ hr0 hi hj (hpr.1 i j hi hj h)

private theorem llEqIter_isEq (clOf : ∀ k, L.Relations (k + 1) → List (LlClause (k + 1)))
    (F : CSP (AtomSym L) ℕ) (t : ℕ) :
    IsEqMat F.vars.length ((llOuterStep clOf F)^[t] (llInitEq F)) := by
  induction t with
  | zero => exact llInitEq_isEq F
  | succ t ih => rw [Function.iterate_succ_apply']; exact llOuterStep_isEq clOf F _ ih

private theorem llEqStar_fixed (clOf : ∀ k, L.Relations (k + 1) → List (LlClause (k + 1)))
    (F : CSP (AtomSym L) ℕ) {i j : ℕ} (hi : i < F.vars.length) (_hj : j < F.vars.length) :
    matGet (llOuterStep clOf F (llEqStar clOf F)) i j = matGet (llEqStar clOf F) i j := by
  let m := F.vars.length
  let is := idxList F.vars
  let E (t : ℕ) := (llOuterStep clOf F)^[t] (llInitEq F)
  have hm0 : m ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) hi)
  have hshape : ∀ t, ∃ f : ℕ → ℕ → Bool, E t = mkMat is f := fun t => by
    have hpos : 0 < is.length := by rw [length_idxList]; omega
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
    cases t with
    | zero =>
      change ∃ f, (tcStep is)^[is.length] (llInitEqRaw F) = mkMat is f
      rw [hn, Function.iterate_succ_apply']; exact ⟨_, rfl⟩
    | succ t =>
      rw [show E (t + 1) = llOuterStep clOf F (E t) from Function.iterate_succ_apply' _ _ _]
      dsimp only [llOuterStep]
      rw [transClose_eq_iterate, hn, Function.iterate_succ_apply']; exact ⟨_, rfl⟩
  have hfix : llOuterStep clOf F (llEqStar clOf F) = llEqStar clOf F := by
    by_contra hne
    have hstep_ne : ∀ t ≤ m, E (t + 1) ≠ E t := fun t ht heq => hne <| by
      have hconst : ∀ k, E (t + k) = E t := fun k => by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [show E (t + (k + 1)) = llOuterStep clOf F (E (t + k)) from
            Function.iterate_succ_apply' _ _ _, ih]
          exact (Function.iterate_succ_apply' _ _ _).symm.trans heq
      have h1 := hconst (m - t); have h2 := hconst (m - t + 1)
      rw [Nat.add_sub_of_le ht] at h1; rw [show t + (m - t + 1) = m + 1 by omega] at h2
      exact (show llOuterStep clOf F (llEqStar clOf F) = E (m + 1) from
        (Function.iterate_succ_apply' _ _ _).symm).trans (h2.trans h1.symm)
    have hcard : ∀ t ≤ m + 1, (eqClasses m (E t)).card + t ≤ (eqClasses m (E 0)).card := by
      intro t; induction t with
      | zero => intro _; simp
      | succ t ih =>
        intro ht
        have hsub_t : ∀ a b, a < m → b < m →
            matGet (E t) a b = true → matGet (E (t + 1)) a b = true := fun a b ha hb h => by
          rw [show E (t + 1) = llOuterStep clOf F (E t) from Function.iterate_succ_apply' _ _ _]
          exact llOuterStep_sub clOf F (E t) (llEqIter_isEq clOf F t) ha hb h
        have hstrict : ∃ a < m, ∃ b < m,
            matGet (E (t + 1)) a b = true ∧ matGet (E t) a b = false := by
          by_contra hno; push Not at hno; apply hstep_ne t (by omega)
          obtain ⟨f1, hf1⟩ := hshape (t + 1); obtain ⟨f2, hf2⟩ := hshape t
          rw [hf1, hf2]
          refine List.map_congr_left fun a ha => List.map_congr_left fun b hb => ?_
          rw [mem_idxList_iff] at ha hb
          have h1 : matGet (E t) a b = f2 a b := by rw [hf2, matGet_mkMat _ ha hb]
          have h2 : matGet (E (t + 1)) a b = f1 a b := by rw [hf1, matGet_mkMat _ ha hb]
          cases ht0 : matGet (E t) a b
          · rw [← h1, ht0, ← h2]
            exact Bool.eq_false_iff.mpr fun htr => hno a ha b hb htr ht0
          · rw [← h1, ht0, ← h2]; exact hsub_t a b ha hb ht0
        have hlt : (eqClasses m (E (t + 1))).card < (eqClasses m (E t)).card :=
          eqClasses_card_lt_of_strict_coarsen (E t) (E (t + 1))
            (llEqIter_isEq clOf F t).1 (llEqIter_isEq clOf F t).2.1 (llEqIter_isEq clOf F t).2.2
            (llEqIter_isEq clOf F (t + 1)).1 (llEqIter_isEq clOf F (t + 1)).2.1
            (llEqIter_isEq clOf F (t + 1)).2.2 hsub_t hstrict
        have ih' := ih (by omega); omega
    have hbot := hcard (m + 1) le_rfl
    have htop : (eqClasses m (E 0)).card ≤ m := (Finset.card_image_le).trans (by simp)
    have hpos_card : 1 ≤ (eqClasses m (E (m + 1))).card :=
      Finset.card_pos.mpr ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ ⟨0, by omega⟩)⟩
    omega
  rw [hfix]

private theorem llComputeF_sub (clOf : ∀ k, L.Relations (k + 1) → List (LlClause (k + 1)))
    (F : CSP (AtomSym L) ℕ) (eq : List (List Bool)) (U : List Bool) {i : ℕ}
    (hi : i < F.vars.length) (h : bitGet (llComputeF clOf F eq U) i = true) :
    bitGet U i = true := by
  suffices ∀ j, bitGet ((llFStep clOf ((F, eq), U))^[j] U) i = true → bitGet U i = true from
    this F.vars.length h
  intro j
  cases j with
  | zero => exact id
  | succ j =>
    rw [Function.iterate_succ_apply']
    intro h1; dsimp only [llFStep] at h1
    rw [bitGet_mkMask _ hi, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h1
    exact h1.1.1.1

private theorem llComputeF_fixed (clOf : ∀ k, L.Relations (k + 1) → List (LlClause (k + 1)))
    (F : CSP (AtomSym L) ℕ) (eq : List (List Bool)) (U : List Bool)
    (hU : ∃ f, U = mkMask (idxList F.vars) f) :
    llFStep clOf ((F, eq), U) (llComputeF clOf F eq U) = llComputeF clOf F eq U :=
  decreasing_mask_fixed (llFStep clOf ((F, eq), U)) U hU (fun _ => ⟨_, rfl⟩) fun M i hi h => by
    dsimp only [llFStep] at h
    rw [bitGet_mkMask _ hi, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
    exact h.1.1.2

private theorem llDec_sound [L.Structure ℚ]
    (clOf : ∀ k, L.Relations (k + 1) → List (LlClause (k + 1)))
    (hclOf : ∀ k (r : L.Relations (k + 1)),
      {x : Fin (k + 1) → ℚ | Structure.RelMap r x} = {x | ∀ c ∈ clOf k r, c.Eval x})
    (F : CSP (AtomSym L) ℕ) (hdec : llDec (L := L) clOf F = true) :
    F ∈ StructureCSP L ℚ := by
  classical
  simp only [llDec, llNoEmptyHard, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
    CSP.validArity_eq_true_iff] at hdec
  rcases hdec with ⟨⟨⟨hWF, hstat⟩, hnoEmp⟩, hdone⟩
  refine ⟨hWF, ?_⟩
  let vs := F.vars; let m := vs.length; let is := idxList vs
  let eqS := llEqStar clOf F
  have heqS : IsEqMat m eqS := llEqIter_isEq clOf F m
  let st (t : ℕ) := (llPeelStep clOf (F, eqS))^[t] (mkMask is fun _ => true, eqS)
  let U (t : ℕ) := (st t).1
  have hst_succ : ∀ t, st (t + 1) = llPeelStep clOf (F, eqS) (st t) := fun t =>
    Function.iterate_succ_apply' _ _ _
  have hU_mk : ∀ t, ∃ f, U t = mkMask is f := fun t => by
    cases t with
    | zero => exact ⟨fun _ => true, rfl⟩
    | succ t => dsimp only [U]; rw [hst_succ]; exact ⟨_, rfl⟩
  have hU_dec : ∀ t i, i < m → bitGet (U (t + 1)) i = true → bitGet (U t) i = true := by
    intro t i hi h
    dsimp only [U] at h ⊢; rw [hst_succ] at h; dsimp only [llPeelStep] at h
    rw [bitGet_mkMask _ hi, Bool.and_eq_true] at h; exact h.1
  have hU_m : ∀ i < m, bitGet (U m) i = false := fun i hi => by
    by_contra hne
    have htrue := Bool.eq_true_of_not_eq_false hne
    obtain ⟨f, hf⟩ := hU_mk m
    have hfi : f i = true := by rwa [hf, bitGet_mkMask _ hi] at htrue
    have hany : (U m).any id = true :=
      hf ▸ List.any_eq_true.mpr ⟨true, List.mem_map.mpr ⟨i, mem_idxList_iff.mpr hi, hfi⟩, rfl⟩
    exact Bool.false_ne_true (hdone.symm.trans hany)
  have hex_round : ∀ i < m, ∃ t < m, bitGet (U t) i = true ∧ bitGet (U (t + 1)) i = false := by
    intro i hi
    have hP : ∃ n, bitGet (U n) i = false := ⟨m, hU_m i hi⟩
    let k := Nat.find hP
    have hk_f : bitGet (U k) i = false := Nat.find_spec hP
    have hk_le : k ≤ m := Nat.find_min' hP (hU_m i hi)
    have hk_pos : 0 < k := Nat.pos_of_ne_zero fun hk0 => by
      rw [hk0] at hk_f
      exact Bool.false_ne_true (hk_f.symm.trans (bitGet_mkMask (fun _ => true) hi))
    refine ⟨k - 1, by omega, Bool.eq_true_of_not_eq_false (Nat.find_min hP (by omega)), ?_⟩
    rwa [Nat.sub_add_cancel hk_pos]
  let peelRd (i : ℕ) : ℕ := if hi : i < m then (hex_round i hi).choose else 0
  have hpeelRd_spec : ∀ i (hi : i < m),
      peelRd i < m ∧ bitGet (U (peelRd i)) i = true ∧ bitGet (U (peelRd i + 1)) i = false :=
    fun i hi => by simp only [peelRd, hi, ↓reduceDIte]; exact (hex_round i hi).choose_spec
  have hU_mono : ∀ {s t i}, i < m → s ≤ t → bitGet (U t) i = true → bitGet (U s) i = true := by
    intro s t i hi hst
    induction hst with
    | refl => exact id
    | step _ ih => intro h; exact ih (hU_dec _ i hi h)
  have hpeelRd_lt : ∀ t i, i < m → (peelRd i < t ↔ bitGet (U t) i = false) := by
    intro t i hi
    obtain ⟨_, ht1, ht2⟩ := hpeelRd_spec i hi
    constructor
    · intro hlt; by_contra hne
      exact Bool.false_ne_true (ht2.symm.trans
        (hU_mono hi (Nat.succ_le_of_lt hlt) (Bool.eq_true_of_not_eq_false hne)))
    · intro hf; by_contra hge
      exact Bool.false_ne_true (hf.symm.trans (hU_mono hi (Nat.le_of_not_lt hge) ht1))
  have hU_eqClosed : ∀ t i j, i < m → j < m → matGet eqS i j = true →
      bitGet (U t) i = true → bitGet (U t) j = true := by
    intro t
    induction t with
    | zero => intro _ _ _ hj _ _; exact bitGet_mkMask (fun _ => true) hj
    | succ t ih =>
      intro i j hi hj hij hUi1
      dsimp only [U] at hUi1 ⊢; rw [hst_succ] at hUi1 ⊢
      dsimp only [llPeelStep] at hUi1 ⊢
      rw [bitGet_mkMask _ hi, Bool.and_eq_true, Bool.not_eq_true'] at hUi1
      rw [bitGet_mkMask _ hj, Bool.and_eq_true, Bool.not_eq_true']
      refine ⟨ih i j hi hj hij hUi1.1, ?_⟩
      let Fs := llComputeF clOf F eqS (U t)
      let adj := llAdjMat clOf F eqS (U t) Fs
      let rch := transClose is adj
      have hadj_refl : ∀ a < m, matGet adj a a = true := fun a ha => llAdjMat_refl clOf F eqS _ _ ha
      have hFs_eq : ∀ a b, a < m → b < m → matGet eqS a b = true →
          bitGet Fs a = true → bitGet Fs b = true := by
        intro a b ha hb hab hFa
        have hfx := congrArg (fun M => bitGet M a) (llComputeF_fixed clOf F eqS (U t) (hU_mk t))
        rw [hFa] at hfx
        dsimp only [llFStep] at hfx
        rw [bitGet_mkMask _ ha, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hfx
        have hUb : bitGet (U t) b = true := ih a b ha hb hab hfx.1.1.1
        simpa [hUb, hab] using List.all_eq_true.mp hfx.1.2 b (mem_idxList_iff.mpr hb)
      rw [Bool.eq_false_iff]
      intro hsj
      apply Bool.false_ne_true (hUi1.2.symm.trans ?_)
      obtain ⟨hFj, hsj'⟩ := (llIsSink_eq_true_iff vs Fs rch j).mp hsj
      have hFi : bitGet Fs i = true := hFs_eq j i hj hi (heqS.2.1 i j hi hj hij) hFj
      have hrij : matGet rch i j = true := matGet_transClose_of_base _ hadj_refl hi hj
        (by dsimp only [adj]; rw [llAdjMat, matGet_mkMat _ hi hj]; simp [hFi, hFj, hij])
      have hrji : matGet rch j i = true := matGet_transClose_of_base _ hadj_refl hj hi
        (by dsimp only [adj]; rw [llAdjMat, matGet_mkMat _ hj hi]
            simp [hFi, hFj, heqS.2.1 i j hi hj hij])
      exact (llIsSink_eq_true_iff vs Fs rch i).mpr ⟨hFi, fun k hk hFk hrik =>
        matGet_transClose_trans _ hadj_refl hk hj hi
          (hsj' k hk hFk (matGet_transClose_trans _ hadj_refl hj hi hk hrji hrik)) hrji⟩
  have hpeelRd_eq : ∀ i j, i < m → j < m → matGet eqS i j = true → peelRd i = peelRd j := by
    intro i j hi hj hij
    have hji := heqS.2.1 i j hi hj hij
    have h1 : ¬(peelRd i < peelRd j) := fun hlt => Bool.false_ne_true
      (((hpeelRd_lt (peelRd j) i hi).mp hlt).symm.trans
        (hU_eqClosed (peelRd j) j i hj hi hji (hpeelRd_spec j hj).2.1))
    have h2 : ¬(peelRd j < peelRd i) := fun hlt => Bool.false_ne_true
      (((hpeelRd_lt (peelRd i) j hj).mp hlt).symm.trans
        (hU_eqClosed (peelRd i) i j hi hj hij (hpeelRd_spec i hi).2.1))
    omega
  let eqCls (i : ℕ) : Finset (Fin m) :=
    (Finset.univ : Finset (Fin m)).filter fun k => matGet eqS i k.1 = true
  have heqCls_ne : ∀ i (hi : i < m), (eqCls i).Nonempty := fun i hi =>
    ⟨⟨i, hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heqS.1 i hi⟩⟩
  let clsMin (i : ℕ) : ℕ := if hi : i < m then ((eqCls i).min' (heqCls_ne i hi)).1 else 0
  have hclsMin_lt : ∀ i < m, clsMin i < m := fun i hi => by
    simp only [clsMin, hi, ↓reduceDIte]; exact Fin.isLt _
  have hclsMin_mem : ∀ i < m, matGet eqS i (clsMin i) = true := fun i hi => by
    simp only [clsMin, hi, ↓reduceDIte]
    exact (Finset.mem_filter.mp (Finset.min'_mem (eqCls i) (heqCls_ne i hi))).2
  have hclsMin_eq : ∀ i j, i < m → j < m → matGet eqS i j = true → clsMin i = clsMin j := by
    intro i j hi hj hij
    simp only [clsMin, hi, hj, ↓reduceDIte]
    have hset : eqCls i = eqCls j := by
      ext k; simp only [eqCls, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => heqS.2.2 j i k.1 hj hi k.2 (heqS.2.1 i j hi hj hij) h,
        fun h => heqS.2.2 i j k.1 hi hj k.2 hij h⟩
    have hmin_eq : ∀ (s t : Finset (Fin m)) (hs : s.Nonempty) (ht : t.Nonempty),
        s = t → s.min' hs = t.min' ht := fun s t hs ht h => by subst h; rfl
    exact congrArg Fin.val (hmin_eq _ _ _ _ hset)
  let rkIdx (i : ℕ) : ℕ := m * peelRd i + clsMin i
  have hrkIdx_eq_iff : ∀ i j, i < m → j < m → (rkIdx i = rkIdx j ↔ matGet eqS i j = true) := by
    intro i j hi hj
    constructor
    · intro heq
      have hcm_i := hclsMin_lt i hi; have hcm_j := hclsMin_lt j hj
      have hcm_eq : clsMin i = clsMin j := by
        dsimp only [rkIdx] at heq
        have hmod := congrArg (· % m) heq
        rwa [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hcm_i,
          Nat.mod_eq_of_lt hcm_j] at hmod
      have hic := hclsMin_mem i hi; have hjc := hclsMin_mem j hj
      rw [← hcm_eq] at hjc
      exact heqS.2.2 i (clsMin i) j hi hcm_i hj hic (heqS.2.1 j (clsMin i) hj hcm_i hjc)
    · intro hij
      dsimp only [rkIdx]; rw [hpeelRd_eq i j hi hj hij, hclsMin_eq i j hi hj hij]
  have hrkIdx_lt : ∀ i j, i < m → j < m → peelRd i < peelRd j → rkIdx i < rkIdx j := by
    intro i j hi hj hlt
    have hcm_i := hclsMin_lt i hi
    have hmul : m * (peelRd i + 1) ≤ m * peelRd j := Nat.mul_le_mul_left m hlt
    rw [Nat.mul_add, Nat.mul_one] at hmul
    dsimp only [rkIdx]; omega
  have hsink_in_eqS : ∀ t i j, t < m → i < m → j < m →
      let Fs := llComputeF clOf F eqS (U t)
      let rch := transClose is (llAdjMat clOf F eqS (U t) Fs)
      llIsSink is Fs rch i = true → llIsSink is Fs rch j = true → matGet rch i j = true →
      matGet eqS i j = true := by
    intro t i j ht hi hj Fs rch hsi hsj hrij
    have hstep_in : matGet (st (t + 1)).2 i j = true := by
      rw [hst_succ]; dsimp only [llPeelStep]; rw [matGet_mkMat _ hi hj]
      change (matGet (st t).2 i j ||
        (llIsSink is Fs rch i && llIsSink is Fs rch j && matGet rch i j)) = true
      simp [hsi, hsj, hrij]
    have hmono_acc : ∀ d, matGet (st (t + 1 + d)).2 i j = true := fun d => by
      induction d with
      | zero => exact hstep_in
      | succ d ih =>
        rw [← Nat.add_assoc, hst_succ]
        exact llPeelStep_acc_mono clOf F eqS _ hi hj ih
    have hm_in : matGet (llPeelRun clOf F eqS).2 i j = true := by
      have h := hmono_acc (m - (t + 1)); rwa [Nat.add_sub_of_le (by omega)] at h
    have hr0 : ∀ a < m, matGet (llPeelRun clOf F eqS).2 a a = true :=
      fun a ha => (llPeelRun_acc_props clOf F eqS heqS).1 a a ha ha (heqS.1 a ha)
    have houter_in : matGet (llOuterStep clOf F (llEqStar clOf F)) i j = true :=
      matGet_transClose_of_base _ hr0 hi hj hm_in
    rwa [llEqStar_fixed clOf F hi hj] at houter_in
  have hinit_sub_eqS : ∀ i j, i < m → j < m →
      matGet (llInitEq F) i j = true → matGet eqS i j = true := by
    suffices ∀ t i j, i < m → j < m →
        matGet (llInitEq F) i j = true →
        matGet ((llOuterStep clOf F)^[t] (llInitEq F)) i j = true from this m
    intro t; induction t with
    | zero => intro _ _ _ _ h; exact h
    | succ t ih =>
      intro i j hi hj h; rw [Function.iterate_succ_apply']
      exact llOuterStep_sub clOf F _ (llEqIter_isEq clOf F t) hi hj (ih i j hi hj h)
  let σ (v : ℕ) : ℚ := (rkIdx (vs.idxOf v) : ℚ)
  refine ⟨σ, fun c hc => ?_⟩
  cases hr : c.rel with
  | falsum => have hst := hstat c hc; simp [llCheckStatic, hr] at hst
  | eq =>
    have hlen : c.scope.length = 2 := by simpa [hr] using hWF c hc
    have h0 : 0 < c.scope.length := by omega
    have h1 : 1 < c.scope.length := by omega
    rw [constraintHolds_of_rel_eq hr]
    refine ⟨hlen, ?_⟩
    let i0 := vs.idxOf (c.scope[0]'h0); let i1 := vs.idxOf (c.scope[1]'h1)
    have hi0 : i0 < m := idxOf_scope_lt hc h0
    have hi1 : i1 < m := idxOf_scope_lt hc h1
    have hv0 : F.vars.getD i0 0 = c.scope[0]'h0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi0, Option.getD_some]
      exact List.getElem_idxOf hi0
    have hv1 : F.vars.getD i1 0 = c.scope[1]'h1 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1, Option.getD_some]
      exact List.getElem_idxOf hi1
    have hraw : matGet (llInitEqRaw F) i0 i1 = true := by
      rw [llInitEqRaw, matGet_mkMat _ hi0 hi1, Bool.or_eq_true, List.any_eq_true]
      right
      exact ⟨c, hc, by
        simp only [llEqHit, hr, scope_getD_eq h0, scope_getD_eq h1, hv0, hv1, beq_self_eq_true,
          Bool.and_self, Bool.true_or]⟩
    have heq01 : matGet eqS i0 i1 = true := hinit_sub_eqS i0 i1 hi0 hi1
      (matGet_transClose_of_base _ (fun _ => llInitEqRaw_refl F) hi0 hi1 hraw)
    exact congrArg Nat.cast ((hrkIdx_eq_iff i0 i1 hi0 hi1).mpr heq01)
  | rel k r =>
    have hlen : c.scope.length = k := by simpa [hr] using hWF c hc
    rw [constraintHolds_of_rel_rel hr]
    refine ⟨hlen, ?_⟩
    cases k with
    | zero =>
      have hst := hstat c hc
      simp only [llCheckStatic, hr, decide_eq_true_eq] at hst
      have heq : (fun i : Fin 0 => σ (c.scope[i.1]'(hlen.symm ▸ i.2))) = Fin.elim0 := by
        ext i; exact Fin.elim0 i
      exact heq ▸ hst
    | succ k =>
      change (fun i : Fin (k + 1) => σ (c.scope[i.1]'(hlen.symm ▸ i.2))) ∈
        {x | Structure.RelMap r x}
      rw [hclOf k r]
      intro cl hcl
      by_cases hch : llClauseHard vs eqS c cl = true
      · left
        have hne_c := hnoEmp c hc
        simp only [hr, List.all_eq_true] at hne_c
        have hne_cl := hne_c cl hcl
        change (!llClauseHard vs eqS c cl || cl.headGroup.isSome) = true at hne_cl
        simp only [hch, Bool.not_true, Bool.false_or] at hne_cl
        cases hg : cl.headGroup with
        | none => simp [hg] at hne_cl
        | some xy =>
          rcases xy with ⟨x, ys⟩
          let ix := vs.idxOf (c.scope[x.1]'(hlen.symm ▸ x.2))
          have hix : ix < m := idxOf_scope_lt hc (hlen.symm ▸ x.2)
          obtain ⟨ht_lt, hUx, hUx1⟩ := hpeelRd_spec ix hix
          let t := peelRd ix
          let Fs := llComputeF clOf F eqS (U t)
          let adj := llAdjMat clOf F eqS (U t) Fs
          let rch := transClose is adj
          have hsink_x : llIsSink is Fs rch ix = true := by
            dsimp only [U] at hUx1; rw [hst_succ] at hUx1; dsimp only [llPeelStep] at hUx1
            rw [bitGet_mkMask _ hix, hUx, Bool.true_and, Bool.not_eq_false'] at hUx1; exact hUx1
          obtain ⟨hFx, hsink_x'⟩ := (llIsSink_eq_true_iff vs Fs rch ix).mp hsink_x
          by_cases hallU : ∀ y ∈ ys,
              bitGet (U t) (vs.idxOf (c.scope[y.1]'(hlen.symm ▸ y.2))) = true
          · right
            have hfx := congrArg (fun M => bitGet M ix)
              (llComputeF_fixed clOf F eqS (U t) (hU_mk t))
            rw [hFx] at hfx
            dsimp only [llFStep] at hfx
            rw [bitGet_mkMask _ hix, Bool.and_eq_true, List.all_eq_true] at hfx
            have hx_lt : x.1 < c.scope.length := hlen.symm ▸ x.2
            have hcl_ok := List.all_eq_true.mp
              (by simpa [llAllowsC, hr] using hfx.2 c hc) cl hcl
            rw [hg] at hcl_ok; simp only [← List.getD_eq_getElem?_getD] at hcl_ok
            change (!llClauseHard vs eqS c cl ||
              !matGet eqS (vs.idxOf (c.scope.getD x.1 0)) ix ||
              !(ys.all fun y => bitGet (U t) (vs.idxOf (c.scope.getD y.1 0))) ||
              (cl.allowAllEq &&
                ys.all fun y => bitGet Fs (vs.idxOf (c.scope.getD y.1 0)))) = true at hcl_ok
            have hix_eq : matGet eqS (vs.idxOf (c.scope[x.1]'hx_lt)) ix = true := heqS.1 ix hix
            simp only [hch, scope_getD_eq hx_lt, hix_eq, Bool.not_true, Bool.false_or,
              Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, List.all_eq_true] at hcl_ok
            have hallU_b : ∀ y ∈ ys, bitGet (U t) (vs.idxOf (c.scope.getD y.1 0)) = true :=
              fun y hy => by rw [scope_getD_eq (hlen.symm ▸ y.2)]; exact hallU y hy
            rcases hcl_ok with hnotU | ⟨hflag, hallF⟩
            · exact (Bool.false_ne_true (hnotU.symm.trans (List.all_eq_true.mpr hallU_b))).elim
            · refine ⟨hflag, fun y hy => ?_⟩
              let iy := vs.idxOf (c.scope[y.1]'(hlen.symm ▸ y.2))
              have hiy : iy < m := idxOf_scope_lt hc (hlen.symm ▸ y.2)
              have hFy : bitGet Fs iy = true := by
                have h1 := hallF y hy; rwa [scope_getD_eq (hlen.symm ▸ y.2)] at h1
              have hadj_refl : ∀ a < m, matGet adj a a = true :=
                fun a ha => llAdjMat_refl clOf F eqS _ _ ha
              have hadj_xy : matGet adj ix iy = true := by
                dsimp only [adj]; rw [llAdjMat, matGet_mkMat _ hix hiy]
                simp only [Bool.or_eq_true, Bool.and_eq_true, hFx, hFy, true_and, List.any_eq_true]
                right; right; refine ⟨c, hc, ?_⟩
                simp only [llHardEdgeC, hr, List.any_eq_true]
                refine ⟨cl, hcl, ?_⟩
                simp only [hg, Bool.and_eq_true, List.all_eq_true, List.any_eq_true]
                exact ⟨⟨⟨hch, by rw [scope_getD_eq hx_lt]; exact hix_eq⟩, hallU_b⟩,
                  ⟨y, hy, by rw [scope_getD_eq (hlen.symm ▸ y.2)]; exact heqS.1 iy hiy⟩⟩
              have hrxy := matGet_transClose_of_base _ hadj_refl hix hiy hadj_xy
              have hsink_y : llIsSink is Fs rch iy = true :=
                (llIsSink_eq_true_iff vs Fs rch iy).mpr ⟨hFy, fun w hw hFw hryw =>
                  matGet_transClose_trans _ hadj_refl hw hix hiy
                    (hsink_x' w hw hFw
                      (matGet_transClose_trans _ hadj_refl hix hiy hw hrxy hryw)) hrxy⟩
              exact congrArg Nat.cast
                ((hrkIdx_eq_iff ix iy hix hiy).mpr (hsink_in_eqS t ix iy ht_lt hix hiy hsink_x
                  hsink_y hrxy))
          · left
            push Not at hallU
            obtain ⟨y, hy, hnotUy⟩ := hallU
            let iy := vs.idxOf (c.scope[y.1]'(hlen.symm ▸ y.2))
            have hiy : iy < m := idxOf_scope_lt hc (hlen.symm ▸ y.2)
            refine ⟨y, hy, Nat.cast_lt.mpr (hrkIdx_lt iy ix hiy hix
              ((hpeelRd_lt t iy hiy).mpr (Bool.eq_false_iff.mpr hnotUy)))⟩
      · right
        simp only [llClauseHard, List.all_eq_true, not_forall] at hch
        obtain ⟨p, hp, hneq⟩ := hch
        let i1 := vs.idxOf (c.scope[p.1.1]'(hlen.symm ▸ p.1.2))
        let i2 := vs.idxOf (c.scope[p.2.1]'(hlen.symm ▸ p.2.2))
        have hi1 : i1 < m := idxOf_scope_lt hc (hlen.symm ▸ p.1.2)
        have hi2 : i2 < m := idxOf_scope_lt hc (hlen.symm ▸ p.2.2)
        rw [scope_getD_eq (hlen.symm ▸ p.1.2), scope_getD_eq (hlen.symm ▸ p.2.2)] at hneq
        exact ⟨p, hp, fun heq => hneq ((hrkIdx_eq_iff i1 i2 hi1 hi2).mp (Nat.cast_injective heq))⟩

private theorem llDec_complete [L.Structure ℚ]
    (clOf : ∀ k, L.Relations (k + 1) → List (LlClause (k + 1)))
    (hclOf : ∀ k (r : L.Relations (k + 1)),
      {x : Fin (k + 1) → ℚ | Structure.RelMap r x} = {x | ∀ c ∈ clOf k r, c.Eval x})
    (F : CSP (AtomSym L) ℕ) (hsat : F ∈ StructureCSP L ℚ) :
    llDec (L := L) clOf F = true := by
  classical
  rcases hsat with ⟨hWF, σ, hσ⟩
  simp only [llDec, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
    CSP.validArity_eq_true_iff]
  let vs := F.vars; let m := vs.length; let is := idxList vs
  have hstat_ok : ∀ c ∈ F, llCheckStatic (L := L) c = true := fun c hc => by
    have hsat := hσ c hc
    cases hr : c.rel with
    | falsum => exact False.elim ((constraintHolds_of_rel_falsum hr).mp hsat)
    | eq => simp [llCheckStatic, hr]
    | rel k r =>
      cases k with
      | zero =>
        obtain ⟨hlen, hrel⟩ := (constraintHolds_of_rel_rel hr).mp hsat
        have heq : (fun i : Fin 0 => σ (c.scope[i.1]'(hlen.symm ▸ i.2))) = Fin.elim0 :=
          funext fun i => Fin.elim0 i
        simp only [llCheckStatic, hr, decide_eq_true_eq]; exact heq ▸ hrel
      | succ k => simp [llCheckStatic, hr]
  let EqSound (eq : List (List Bool)) : Prop :=
    ∀ i j, (hi : i < m) → (hj : j < m) → matGet eq i j = true → σ vs[i] = σ vs[j]
  have htc_sound : ∀ M, (∀ i < m, matGet M i i = true) → EqSound M →
      EqSound (transClose is M) := fun M hrefl hs i j hi hj h => by
    suffices ∀ {b} (hb : b < m), MatReach m M i b → σ vs[i] = σ vs[b] from
      this hj ((matGet_transClose_iff M hrefl hi hj).mp h)
    intro b hb hr
    induction hr with
    | refl => rfl
    | @tail b c _ hbc ih => exact (ih hbc.1).trans (hs b c hbc.1 hbc.2.1 hbc.2.2)
  have hinit_sound : EqSound (llInitEq F) :=
    htc_sound _ (fun _ => llInitEqRaw_refl F) fun i j hi hj h => by
      rw [llInitEqRaw, matGet_mkMat _ hi hj] at h
      simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at h
      have hvi : F.vars.getD i 0 = vs[i] := by
        simp [vs, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      have hvj : F.vars.getD j 0 = vs[j] := by
        simp [vs, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
      rcases h with (rfl | hvv) | ⟨c, hc, hhit⟩
      · rfl
      · rw [hvi, hvj] at hvv; exact congrArg σ hvv
      · cases hr : c.rel with
        | eq =>
          obtain ⟨hlen, heqc⟩ := (constraintHolds_of_rel_eq hr).mp (hσ c hc)
          have h0 : 0 < c.scope.length := by omega
          have h1 : 1 < c.scope.length := by omega
          simp only [llEqHit, hr, hvi, hvj, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem h0, List.getElem?_eq_getElem h1, Option.getD_some,
            Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hhit
          rcases hhit with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩
          · rw [← h1a, ← h1b]; exact heqc
          · rw [← h1a, ← h1b]; exact heqc.symm
        | falsum | rel _ _ => simp [llEqHit, hr] at hhit
  have hclause_neq_false : ∀ {eq k} {r : L.Relations (k + 1)} {c : Constraint (AtomSym L) ℕ}
      (hc : c ∈ F) (hr : c.rel = .rel (k + 1) r) (hlen : c.scope.length = k + 1)
      (hsound : EqSound eq) (cl : LlClause (k + 1)) (hch : llClauseHard vs eq c cl = true),
      ∀ p ∈ cl.neqPairs,
        σ (c.scope[p.1.1]'(hlen.symm ▸ p.1.2)) = σ (c.scope[p.2.1]'(hlen.symm ▸ p.2.2)) := by
    intro eq k r c hc hr hlen hsound cl hch p hp
    have hp_eq := List.all_eq_true.mp hch p hp
    have hi1 : vs.idxOf (c.scope[p.1.1]'(hlen.symm ▸ p.1.2)) < m :=
      idxOf_scope_lt hc (hlen.symm ▸ p.1.2)
    have hi2 : vs.idxOf (c.scope[p.2.1]'(hlen.symm ▸ p.2.2)) < m :=
      idxOf_scope_lt hc (hlen.symm ▸ p.2.2)
    rw [scope_getD_eq (hlen.symm ▸ p.1.2), scope_getD_eq (hlen.symm ▸ p.2.2)] at hp_eq
    have hs := hsound _ _ hi1 hi2 hp_eq
    rwa [List.getElem_idxOf hi1, List.getElem_idxOf hi2] at hs
  have hnoEmp_of_sound : ∀ eq, EqSound eq → llNoEmptyHard clOf F eq = true := fun eq hsound => by
    simp only [llNoEmptyHard, List.all_eq_true]
    intro c hc
    cases hr : c.rel with
    | falsum | eq => rfl
    | rel k r =>
      cases k with
      | zero => rfl
      | succ k =>
        simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
        intro cl hcl
        by_cases hch : llClauseHard vs eq c cl = true
        · right
          obtain ⟨hlen, hrel⟩ := (constraintHolds_of_rel_rel hr).mp (hσ c hc)
          have hrel' : (fun i : Fin (k + 1) => σ (c.scope[i.1]'(hlen.symm ▸ i.2))) ∈
              {a | ∀ c' ∈ clOf k r, c'.Eval a} := hclOf k r ▸ hrel
          rcases hrel' cl hcl with hhead | ⟨p, hp, hne⟩
          · cases hg : cl.headGroup with
            | none => rw [hg] at hhead; exact False.elim hhead
            | some _ => rfl
          · exact False.elim (hne (hclause_neq_false hc hr hlen hsound cl hch p hp))
        · exact Or.inl (Bool.eq_false_iff.mpr hch)
  have hpeelRun_complete : ∀ eq, IsEqMat m eq → EqSound eq →
      (llPeelRun clOf F eq).1.any id = false ∧ EqSound (llOuterStep clOf F eq) := by
    intro eq heq hsound
    have hargmin_sub : ∀ (U : List Bool) (i₀ : ℕ) (hi₀ : i₀ < m), bitGet U i₀ = true →
        (∀ j (hj : j < m), bitGet U j = true → σ vs[i₀] ≤ σ vs[j]) →
        ∀ t i (hi : i < m), bitGet U i = true → σ vs[i] = σ vs[i₀] →
          bitGet ((llFStep clOf ((F, eq), U))^[t] U) i = true := by
      intro U i₀ hi₀ hUi₀ hmin t
      induction t with
      | zero => intro _ _ hUi _; exact hUi
      | succ t ih =>
        intro i hi hUi hσi
        rw [Function.iterate_succ_apply']; dsimp only [llFStep]
        rw [bitGet_mkMask _ hi, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
          List.all_eq_true, List.all_eq_true]
        refine ⟨⟨⟨hUi, ih i hi hUi hσi⟩, fun j hj => ?_⟩, fun c hc => ?_⟩
        · rw [mem_idxList_iff] at hj
          simp only [Bool.or_eq_true, Bool.not_eq_true']
          by_cases hUj : bitGet U j = true
          · by_cases hij : matGet eq i j = true
            · right; exact ih j hj hUj ((hsound i j hi hj hij).symm.trans hσi)
            · exact Or.inl (Or.inr (Bool.eq_false_iff.mpr hij))
          · exact Or.inl (Or.inl (Bool.eq_false_iff.mpr hUj))
        · cases hr : c.rel with
          | falsum | eq => simp [llAllowsC, hr]
          | rel k r =>
            cases k with
            | zero => simp [llAllowsC, hr]
            | succ k =>
              simp only [llAllowsC, hr, List.all_eq_true]
              intro cl hcl
              cases hg : cl.headGroup with
              | none => rfl
              | some xy =>
                rcases xy with ⟨x, ys⟩
                simp only [Bool.or_eq_true, Bool.not_eq_true']
                by_cases hch : llClauseHard vs eq c cl = true
                · by_cases hhd : matGet eq (vs.idxOf (c.scope.getD x.1 0)) i = true
                  · by_cases hysU :
                        (ys.all fun y => bitGet U (vs.idxOf (c.scope.getD y.1 0))) = true
                    · right
                      obtain ⟨hlen, hrel⟩ := (constraintHolds_of_rel_rel hr).mp (hσ c hc)
                      have hrel' : (fun a : Fin (k + 1) => σ (c.scope[a.1]'(hlen.symm ▸ a.2))) ∈
                          {a | ∀ c' ∈ clOf k r, c'.Eval a} := by rw [← hclOf k r]; exact hrel
                      have hidx_lt : ∀ a : Fin (k + 1),
                          vs.idxOf (c.scope[a.1]'(hlen.symm ▸ a.2)) < m := fun a =>
                        idxOf_scope_lt hc (hlen.symm ▸ a.2)
                      have hσx : σ (c.scope[x.1]'(hlen.symm ▸ x.2)) = σ vs[i₀] := by
                        rw [scope_getD_eq (hlen.symm ▸ x.2)] at hhd
                        have h1 := hsound _ i (hidx_lt x) hi hhd
                        rw [List.getElem_idxOf (hidx_lt x)] at h1; exact h1.trans hσi
                      rcases hrel' cl hcl with hhead | ⟨p, hp, hne⟩
                      · rw [hg] at hhead
                        rcases hhead with ⟨y, hy, hlt⟩ | ⟨hflag, hall_eq⟩
                        · exfalso
                          have hUy := List.all_eq_true.mp hysU y hy
                          rw [scope_getD_eq (hlen.symm ▸ y.2)] at hUy
                          have hge := hmin _ (hidx_lt y) hUy
                          rw [List.getElem_idxOf (hidx_lt y)] at hge; linarith
                        · simp only [hflag, Bool.true_and, List.all_eq_true]
                          intro y hy; rw [scope_getD_eq (hlen.symm ▸ y.2)]
                          have hUy := List.all_eq_true.mp hysU y hy
                          rw [scope_getD_eq (hlen.symm ▸ y.2)] at hUy
                          let iy := vs.idxOf (c.scope[y.1]'(hlen.symm ▸ y.2))
                          have hσy : σ (vs[iy]'(hidx_lt y)) = σ vs[i₀] := by
                            rw [List.getElem_idxOf (hidx_lt y)]
                            exact (hall_eq y hy).symm.trans hσx
                          exact ih _ (hidx_lt y) hUy hσy
                      · exact False.elim (hne (hclause_neq_false hc hr hlen hsound cl hch p hp))
                    · exact Or.inl (Or.inr (Bool.eq_false_iff.mpr hysU))
                  · exact Or.inl (Or.inl (Or.inr (Bool.eq_false_iff.mpr hhd)))
                · exact Or.inl (Or.inl (Or.inl (Bool.eq_false_iff.mpr hch)))
    have hsink_sound : ∀ (U : List Bool), (∃ f, U = mkMask is f) →
        let Fs := llComputeF clOf F eq U
        let rch := transClose is (llAdjMat clOf F eq U Fs)
        ∀ i j, (hi : i < m) → (hj : j < m) →
          llIsSink is Fs rch i = true → llIsSink is Fs rch j = true → matGet rch i j = true →
          σ vs[i] = σ vs[j] := by
      intro U hU_mk Fs rch i j hi hj hsi hsj hrij
      let adj := llAdjMat clOf F eq U Fs
      have hadj_refl : ∀ a < m, matGet adj a a = true := fun a ha => llAdjMat_refl clOf F eq _ _ ha
      let C : Finset (Fin m) :=
        Finset.univ.filter fun k => bitGet Fs k.1 = true ∧ matGet rch i k.1 = true
      have hiC : (⟨i, hi⟩ : Fin m) ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ((Bool.and_eq_true _ _).mp hsi).1, matGet_transClose_refl _ hadj_refl hi⟩
      have hjC : (⟨j, hj⟩ : Fin m) ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ((Bool.and_eq_true _ _).mp hsj).1, hrij⟩
      obtain ⟨a₀, ha₀C, hminC⟩ :=
        Finset.exists_min_image C (fun x : Fin m => σ vs[x.1]) ⟨⟨i, hi⟩, hiC⟩
      have hstep_const : ∀ u v, (hu : u < m) → (hv : v < m) →
          (⟨u, hu⟩ : Fin m) ∈ C → σ vs[u] = σ vs[a₀.1] →
          matGet adj u v = true → (⟨v, hv⟩ : Fin m) ∈ C ∧ σ vs[v] = σ vs[a₀.1] := by
        intro u v hu hv huC hσu huv
        dsimp only [adj] at huv
        rw [llAdjMat, matGet_mkMat _ hu hv, Bool.or_eq_true, beq_iff_eq] at huv
        rcases huv with rfl | huv'
        · exact ⟨huC, hσu⟩
        · simp only [Bool.and_eq_true, Bool.or_eq_true] at huv'
          rcases huv' with ⟨⟨hFu, hFv⟩, hequv | hedge⟩
          · have hvC : (⟨v, hv⟩ : Fin m) ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hFv,
              matGet_transClose_trans _ hadj_refl hi hu hv (Finset.mem_filter.mp huC).2.2
                (matGet_transClose_of_base _ hadj_refl hu hv (by
                  dsimp only [adj]; rw [llAdjMat, matGet_mkMat _ hu hv]
                  simp [hFu, hFv, hequv]))⟩
            exact ⟨hvC, (hsound u v hu hv hequv).symm.trans hσu⟩
          · have hadj_uv : matGet adj u v = true := by
              dsimp only [adj]; rw [llAdjMat, matGet_mkMat _ hu hv]; simp [hFu, hFv, hedge]
            have hvC : (⟨v, hv⟩ : Fin m) ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hFv,
              matGet_transClose_trans _ hadj_refl hi hu hv (Finset.mem_filter.mp huC).2.2
                (matGet_transClose_of_base _ hadj_refl hu hv hadj_uv)⟩
            refine ⟨hvC, ?_⟩
            rw [List.any_eq_true] at hedge
            obtain ⟨c, hc, hhc⟩ := hedge
            cases hr : c.rel with
            | falsum => simp [llHardEdgeC, hr] at hhc
            | eq => simp [llHardEdgeC, hr] at hhc
            | rel k r =>
              cases k with
              | zero => simp [llHardEdgeC, hr] at hhc
              | succ k =>
                simp only [llHardEdgeC, hr, List.any_eq_true] at hhc
                obtain ⟨cl, hcl, hcl_e⟩ := hhc
                cases hg : cl.headGroup with
                | none => simp [hg] at hcl_e
                | some xy =>
                  rcases xy with ⟨x, ys⟩
                  simp only [hg, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at hcl_e
                  obtain ⟨⟨⟨hch, hxu⟩, hysU⟩, ⟨y₀, hy₀, hy₀v⟩⟩ := hcl_e
                  have hfx := congrArg (fun M => bitGet M u)
                    (llComputeF_fixed clOf F eq U hU_mk)
                  rw [hFu] at hfx; dsimp only [llFStep] at hfx
                  rw [bitGet_mkMask _ hu, Bool.and_eq_true, List.all_eq_true] at hfx
                  have hallow := List.all_eq_true.mp
                    (by simpa [llAllowsC, hr] using hfx.2 c hc) cl hcl
                  simp only [← List.getD_eq_getElem?_getD, hg, hch, hxu, Bool.not_true,
                    Bool.false_or, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true,
                    List.all_eq_true] at hallow
                  have hallF : ∀ y ∈ ys, bitGet Fs (vs.idxOf (c.scope.getD y.1 0)) = true := by
                    rcases hallow with hnotU | ⟨_, hF⟩
                    · exact False.elim
                        (Bool.false_ne_true (hnotU.symm.trans (List.all_eq_true.mpr hysU)))
                    · exact hF
                  obtain ⟨hlen, hrel⟩ := (constraintHolds_of_rel_rel hr).mp (hσ c hc)
                  have hrel' : (fun a : Fin (k + 1) => σ (c.scope[a.1]'(hlen.symm ▸ a.2))) ∈
                      {a | ∀ c' ∈ clOf k r, c'.Eval a} := by rw [← hclOf k r]; exact hrel
                  have hidx_lt : ∀ a : Fin (k + 1),
                      vs.idxOf (c.scope[a.1]'(hlen.symm ▸ a.2)) < m := fun a =>
                    idxOf_scope_lt hc (hlen.symm ▸ a.2)
                  have hσx : σ (c.scope[x.1]'(hlen.symm ▸ x.2)) = σ vs[a₀.1] := by
                    rw [scope_getD_eq (hlen.symm ▸ x.2)] at hxu
                    have h1 := hsound _ u (hidx_lt x) hu hxu
                    rw [List.getElem_idxOf (hidx_lt x)] at h1; exact h1.trans hσu
                  rcases hrel' cl hcl with hhead | ⟨p, hp, hne⟩
                  · rw [hg] at hhead
                    rcases hhead with ⟨y, hy, hlt⟩ | ⟨_, hall_eq⟩
                    · exfalso
                      let iy := vs.idxOf (c.scope[y.1]'(hlen.symm ▸ y.2))
                      have hiy : iy < m := hidx_lt y
                      have hFy : bitGet Fs iy = true := by
                        have h1 := hallF y hy; rwa [scope_getD_eq (hlen.symm ▸ y.2)] at h1
                      have hadj_uy : matGet adj u iy = true := by
                        dsimp only [adj]; rw [llAdjMat, matGet_mkMat _ hu hiy]
                        simp only [Bool.or_eq_true, Bool.and_eq_true, hFu, hFy, true_and,
                          List.any_eq_true]
                        right; right; refine ⟨c, hc, ?_⟩
                        simp only [llHardEdgeC, hr, List.any_eq_true]
                        refine ⟨cl, hcl, ?_⟩
                        simp only [hg, hch, hxu, Bool.true_and, Bool.and_eq_true,
                          List.all_eq_true, List.any_eq_true]
                        exact ⟨hysU, ⟨y, hy, by
                          rw [scope_getD_eq (hlen.symm ▸ y.2)]; exact heq.1 iy hiy⟩⟩
                      have hiyC : (⟨iy, hiy⟩ : Fin m) ∈ C :=
                        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hFy,
                          matGet_transClose_trans _ hadj_refl hi hu hiy
                            (Finset.mem_filter.mp huC).2.2
                            (matGet_transClose_of_base _ hadj_refl hu hiy hadj_uy)⟩
                      have hge := hminC ⟨iy, hiy⟩ hiyC
                      rw [List.getElem_idxOf hiy] at hge; linarith
                    · rw [scope_getD_eq (hlen.symm ▸ y₀.2)] at hy₀v
                      have h1 := hsound _ v (hidx_lt y₀) hv hy₀v
                      rw [List.getElem_idxOf (hidx_lt y₀)] at h1
                      exact h1.symm.trans ((hall_eq y₀ hy₀).symm.trans hσx)
                  · exact False.elim (hne (hclause_neq_false hc hr hlen hsound cl hch p hp))
      have hconst_C : ∀ w : Fin m, w ∈ C → σ vs[w.1] = σ vs[a₀.1] := by
        intro w hwC
        have ha₀_back : matGet rch a₀.1 i = true := by
          have ha₀_mem := Finset.mem_filter.mp ha₀C
          simpa [ha₀_mem.2.1, ha₀_mem.2.2] using
            List.all_eq_true.mp ((Bool.and_eq_true _ _).mp hsi).2 a₀.1 (mem_idxList_iff.mpr a₀.2)
        have hpath := (matGet_transClose_iff adj hadj_refl a₀.2 w.2).mp
          (matGet_transClose_trans _ hadj_refl a₀.2 hi w.2 ha₀_back
            (Finset.mem_filter.mp hwC).2.2)
        suffices ∀ u (hu : u < m), MatReach m adj a₀.1 u →
            (⟨u, hu⟩ : Fin m) ∈ C ∧ σ vs[u] = σ vs[a₀.1] from (this w.1 w.2 hpath).2
        intro u hu hp
        induction hp with
        | refl => exact ⟨ha₀C, rfl⟩
        | @tail b c _ hbc ih =>
          obtain ⟨hbC, hσb⟩ := ih hbc.1
          exact hstep_const b c hbc.1 hbc.2.1 hbC hσb hbc.2.2
      exact (hconst_C ⟨i, hi⟩ hiC).trans (hconst_C ⟨j, hj⟩ hjC).symm
    let st (t : ℕ) := (llPeelStep clOf (F, eq))^[t] (mkMask is fun _ => true, eq)
    have hst_succ : ∀ t, st (t + 1) = llPeelStep clOf (F, eq) (st t) := fun t =>
      Function.iterate_succ_apply' _ _ _
    let setOf (M : List Bool) : Finset (Fin m) :=
      Finset.univ.filter fun a : Fin m => bitGet M a.1 = true
    have hst_inv : ∀ t, (∃ f, (st t).1 = mkMask is f) ∧ EqSound (st t).2 ∧
        ((setOf (st t).1).card + t ≤ m ∨ setOf (st t).1 = ∅) := by
      intro t
      induction t with
      | zero =>
        refine ⟨⟨fun _ => true, rfl⟩, hsound, Or.inl ?_⟩
        simpa using (Finset.card_le_univ (setOf (st 0).1))
      | succ t ih =>
        obtain ⟨hUt_mk, hacc_sound, hcard_t⟩ := ih
        have hUt1_mk : ∃ f, (st (t + 1)).1 = mkMask is f := by rw [hst_succ]; exact ⟨_, rfl⟩
        have hacc1_sound : EqSound (st (t + 1)).2 := by
          intro i j hi hj h
          rw [hst_succ] at h; dsimp only [llPeelStep] at h
          rw [matGet_mkMat _ hi hj, Bool.or_eq_true] at h
          rcases h with h1 | h2
          · exact hacc_sound i j hi hj h1
          · simp only [Bool.and_eq_true] at h2
            exact hsink_sound (st t).1 hUt_mk i j hi hj h2.1.1 h2.1.2 h2.2
        have hsub : setOf (st (t + 1)).1 ⊆ setOf (st t).1 := fun a ha => by
          simp only [setOf, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
          rw [hst_succ] at ha; dsimp only [llPeelStep] at ha
          rw [bitGet_mkMask _ a.2, Bool.and_eq_true] at ha; exact ha.1
        refine ⟨hUt1_mk, hacc1_sound, ?_⟩
        rcases hcard_t with hle | hemp
        · by_cases hne : (setOf (st t).1).Nonempty
          · obtain ⟨i₀, hi₀, hmin_i0⟩ := Finset.exists_min_image (setOf (st t).1)
              (fun a : Fin m => σ vs[a.1]) hne
            have hi₀_Fs : bitGet (llComputeF clOf F eq (st t).1) i₀.1 = true :=
              hargmin_sub (st t).1 i₀.1 i₀.2 (Finset.mem_filter.mp hi₀).2
                (fun j hj hUj => hmin_i0 ⟨j, hj⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hUj⟩))
                m i₀.1 i₀.2 (Finset.mem_filter.mp hi₀).2 rfl
            let Fs := llComputeF clOf F eq (st t).1
            let adj := llAdjMat clOf F eq (st t).1 Fs
            let rch := transClose is adj
            have hadj_refl : ∀ a < m, matGet adj a a = true :=
              fun a ha => llAdjMat_refl clOf F eq _ _ ha
            obtain ⟨s, hs, hsFs, hsSink⟩ := exists_sink_of_nonempty
              (fun a ha => matGet_transClose_refl adj hadj_refl ha)
              (fun a b c ha hb hc => matGet_transClose_trans adj hadj_refl ha hb hc)
              ⟨i₀.1, i₀.2, hi₀_Fs⟩
            have hsink_b : llIsSink is Fs rch s = true :=
              (llIsSink_eq_true_iff vs Fs rch s).mpr ⟨hsFs, hsSink⟩
            have hs_in : (⟨s, hs⟩ : Fin m) ∈ setOf (st t).1 :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, llComputeF_sub clOf F eq _ hs hsFs⟩
            have hs_out : (⟨s, hs⟩ : Fin m) ∉ setOf (st (t + 1)).1 := by
              intro hm; simp only [setOf, Finset.mem_filter, Finset.mem_univ, true_and] at hm
              rw [hst_succ] at hm; dsimp only [llPeelStep] at hm
              rw [bitGet_mkMask _ hs, hsink_b, Bool.not_true, Bool.and_false] at hm
              exact Bool.false_ne_true hm
            have hlt := Finset.card_lt_card
              (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => hs_out (heq ▸ hs_in)⟩)
            left; omega
          · rw [Finset.not_nonempty_iff_eq_empty] at hne
            right; exact Finset.subset_empty.mp (hne ▸ hsub)
        · right; exact Finset.subset_empty.mp (hemp ▸ hsub)
    obtain ⟨⟨f, hf⟩, hacc_m, hcard_m⟩ := hst_inv m
    have hemp_m : setOf (llPeelRun clOf F eq).1 = ∅ :=
      hcard_m.elim (fun hle => Finset.card_eq_zero.mp (by change (setOf (st m).1).card = 0; omega))
        id
    have hany_f : (llPeelRun clOf F eq).1.any id = false := by
      rw [Bool.eq_false_iff]; intro hany
      change (st m).1.any id = true at hany
      rw [hf, List.any_eq_true] at hany
      obtain ⟨_, hmem, rfl⟩ := hany; obtain ⟨i, hi, hfi⟩ := List.mem_map.mp hmem
      rw [mem_idxList_iff] at hi
      have hin : (⟨i, hi⟩ : Fin m) ∈ setOf (llPeelRun clOf F eq).1 := by
        simp only [setOf, Finset.mem_filter, Finset.mem_univ, true_and]
        change bitGet (st m).1 i = true; rwa [hf, bitGet_mkMask _ hi]
      exact Finset.notMem_empty _ (hemp_m ▸ hin)
    have hr0 : ∀ a < m, matGet (llPeelRun clOf F eq).2 a a = true :=
      fun a ha => (llPeelRun_acc_props clOf F eq heq).1 a a ha ha (heq.1 a ha)
    exact ⟨hany_f, htc_sound _ hr0 hacc_m⟩
  have heqStar_sound : EqSound (llEqStar clOf F) := by
    suffices ∀ t, EqSound ((llOuterStep clOf F)^[t] (llInitEq F)) from this m
    intro t; induction t with
    | zero => exact hinit_sound
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      exact (hpeelRun_complete _ (llEqIter_isEq clOf F t) ih).2
  exact ⟨⟨⟨hWF, hstat_ok⟩, hnoEmp_of_sound (llEqStar clOf F) heqStar_sound⟩,
    (hpeelRun_complete (llEqStar clOf F) (llEqIter_isEq clOf F m) heqStar_sound).1⟩

end OpLlAlgorithm

section OpLlTractable

/-- **Polynomial-time tractability for `opLl`-preserved temporal CSPs.**
If `(L, ℚ)` is a finite-signature temporal structure preserved by `opLl`, then
`StructureCSP L ℚ ∈ P (encCSP enc encNat)`. -/
theorem structureCSP_mem_P_of_opLl (L : Language.{0, 0}) [L.IsRelational] [Finite (AtomSym L)]
    [L.Structure ℚ] [htemp : IsTemporalStructure L] (enc : AtomSym L ↪ List Bool)
    (hll : IsStructurePolymorphism L opLl) :
    StructureCSP L ℚ ∈ P (encCSP enc encNat) := by
  classical
  have hcl_ex : ∀ (k : ℕ) (r : L.Relations (k + 1)),
      ∃ cs : List (LlClause (k + 1)),
        {x : Fin (k + 1) → ℚ | Structure.RelMap r x} = {x | ∀ c ∈ cs, c.Eval x} := fun k r =>
    (isPolymorphism_opLl_iff_llClauses _).mp
      ⟨htemp.definable_rel r, (isStructurePolymorphism_iff_forall_rel.mp hll) r⟩
  choose clOf hclOf using hcl_ex
  exact ⟨llDec clOf, computableInPolyTime_llDec enc clOf, fun F =>
    ⟨llDec_complete clOf hclOf F, llDec_sound clOf hclOf F⟩⟩

end OpLlTractable

end PaperLib.CSP
