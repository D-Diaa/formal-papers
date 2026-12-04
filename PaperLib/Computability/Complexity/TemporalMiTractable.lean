module

public import PaperLib.Computability.Complexity.TemporalCSPTractable
public import PaperLib.Logic.Temporal.NormalForms
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListLookup
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Polynomial-Time Tractability of `mi`-Preserved Temporal CSPs

This module proves unconditionally under standard Lean axioms that any finite-signature temporal
structure `(L, ℚ)` preserved by `opMi` has its constraint satisfaction problem in
`Cslib.Complexity.P`, via iterative peeling of definite-Horn closures (`MiClause`) over
fixed-length Boolean masks.

## Main results

* `PaperLib.CSP.structureCSP_mem_P_of_opMi`: `StructureCSP L ℚ ∈ P` whenever `(L, ℚ)` is a
  finite-signature temporal structure preserved by `opMi`.

## References

* M. Bodirsky and J. Kára, "The complexity of temporal constraint satisfaction problems",
  *Journal of the ACM* 57(2), Article 9, 2010 (DOI: 10.1145/1667053.1667058).
* M. Bodirsky, *Complexity of Infinite-Domain Constraint Satisfaction*, Lecture Notes in Logic,
  Vol. 52, Cambridge University Press, 2021, Chapter 12.
-/

public section

namespace PaperLib.CSP

open FirstOrder FirstOrder.Language Cslib.Logic Cslib.Logic.PL Cslib.Complexity
open Turing.MultiTapeTM PaperLib.ModelTheory PaperLib.UniversalAlgebra PaperLib.Temporal

section PolyHelpers

private theorem computableInPolyTime_allConstMi {γ : Type} {ι : Type*} {encIn : γ ↪ List Bool}
    (l : List ι) {f : γ → ι → Bool}
    (hf : ∀ i ∈ l, ComputableInPolyTime (fun x => f x i) encIn encBool) :
    ComputableInPolyTime (fun x => l.all (f x)) encIn encBool := by
  induction l with
  | nil => exact ComputableInPolyTime.const true
  | cons a l ih =>
    have ha := hf a List.mem_cons_self
    have hl := ih fun i hi => hf i (List.mem_cons_of_mem a hi)
    exact (ha.bool_and' hl).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_maskInMi {γ : Type} {encIn : γ ↪ List Bool}
    {vs : γ → List ℕ} {M : γ → List Bool} {v : γ → ℕ}
    (hvs : ComputableInPolyTime vs encIn (encList encNat))
    (hM : ComputableInPolyTime M encIn encBits)
    (hv : ComputableInPolyTime v encIn encNat) :
    ComputableInPolyTime (fun x => maskIn (vs x) (M x) (v x)) encIn encBool :=
  ComputableInPolyTime.bitsGetDWithInput hM (ComputableInPolyTime.idxOfWithInput hvs hv) false

private theorem computableInPolyTime_bitsMapOfListMi {γ α : Type} {encIn : γ ↪ List Bool}
    {encA : α ↪ List Bool} {list : γ → List α} {f : γ → α → Bool}
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (hf : ComputableInPolyTime (fun p : γ × α => f p.1 p.2) (encPair encIn encA) encBool) :
    ComputableInPolyTime (fun x => (list x).map (f x)) encIn encBits :=
  (bits_encList_polyTime encBool).2.comp (ComputableInPolyTime.mapWithInput hlist hf)

private theorem computableInPolyTime_bitsAnyIdMi {γ : Type} {encIn : γ ↪ List Bool}
    {M : γ → List Bool} (hM : ComputableInPolyTime M encIn encBits) :
    ComputableInPolyTime (fun x => (M x).any id) encIn encBool := by
  have hL : ComputableInPolyTime M encIn (encList encBool) :=
    (bits_encList_polyTime encBool).1.comp hM
  exact ComputableInPolyTime.anyWithInput hL (ComputableInPolyTime.snd encIn encBool)

end PolyHelpers

section OpMiTractable

/-- **Polynomial-time tractability for `opMi`-preserved temporal CSPs.**
If `(L, ℚ)` is a finite-signature temporal structure preserved by `opMi`, then
`StructureCSP L ℚ ∈ P (encCSP enc encNat)`. -/
theorem structureCSP_mem_P_of_opMi (L : Language.{0, 0}) [L.IsRelational] [Finite (AtomSym L)]
    [L.Structure ℚ] [htemp : IsTemporalStructure L] (enc : AtomSym L ↪ List Bool)
    (hmi : IsStructurePolymorphism L opMi) :
    StructureCSP L ℚ ∈ P (encCSP enc encNat) := by
  classical
  have hcl_ex : ∀ (k : ℕ) (r : L.Relations (k + 1)),
      ∃ cs : List (MiClause (k + 1)),
        {x : Fin (k + 1) → ℚ | Structure.RelMap r x} = {x | ∀ c ∈ cs, c.Eval x} := fun k r =>
    (isPolymorphism_opMi_iff_miClauses _).mp
      ⟨htemp.definable_rel r, (isStructurePolymorphism_iff_forall_rel.mp hmi) r⟩
  choose miClausesOf hmiClausesOf using hcl_ex
  let checkStatic (c : Constraint (AtomSym L) ℕ) : Bool :=
    match c.rel with
    | .falsum => false
    | .eq => true
    | .rel 0 r => decide (Structure.RelMap r (Fin.elim0 : Fin 0 → ℚ))
    | .rel (_ + 1) _ => true
  let forcesIn (vs : List ℕ) (active S : List Bool) (v : ℕ)
      (c : Constraint (AtomSym L) ℕ) : Bool :=
    match c.rel with
    | .falsum => false
    | .eq =>
      let a := c.scope.getD 0 0
      let b := c.scope.getD 1 0
      (maskIn vs S a && (b == v)) || (maskIn vs S b && (a == v))
    | .rel 0 _ => false
    | .rel (k + 1) r =>
      (miClausesOf k r).any fun cl =>
        match cl.geVar with
        | none => false
        | some y =>
          maskIn vs S (c.scope.getD cl.head.1 0) &&
          (c.scope.getD y.1 0 == v) &&
          (cl.neVars.all fun z => maskIn vs S (c.scope.getD z.1 0)) &&
          (cl.gtVars.all fun w => maskIn vs active (c.scope.getD w.1 0))
  let allowsFree (vs : List ℕ) (active S : List Bool)
      (c : Constraint (AtomSym L) ℕ) : Bool :=
    match c.rel with
    | .falsum => false
    | .eq =>
      let a := c.scope.getD 0 0
      let b := c.scope.getD 1 0
      (!maskIn vs S a || !maskIn vs active b || maskIn vs S b) &&
      (!maskIn vs S b || !maskIn vs active a || maskIn vs S a)
    | .rel 0 _ => true
    | .rel (k + 1) r =>
      (miClausesOf k r).all fun cl =>
        !maskIn vs S (c.scope.getD cl.head.1 0) ||
        (cl.neVars.any fun z => !maskIn vs S (c.scope.getD z.1 0)) ||
        (cl.gtVars.any fun w => !maskIn vs active (c.scope.getD w.1 0)) ||
        match cl.geVar with
        | none => false
        | some y => !maskIn vs active (c.scope.getD y.1 0) || maskIn vs S (c.scope.getD y.1 0)
  let expandStep (p : CSP (AtomSym L) ℕ × List Bool) (S : List Bool) : List Bool :=
    p.1.vars.map fun v =>
      maskIn p.1.vars S v || (maskIn p.1.vars p.2 v && p.1.any (forcesIn p.1.vars p.2 S v))
  let closureOf (F : CSP (AtomSym L) ℕ) (active : List Bool) (v₀ : ℕ) : List Bool :=
    (expandStep (F, active))^[F.vars.length] (F.vars.map fun v => v == v₀)
  let candOk (F : CSP (AtomSym L) ℕ) (active : List Bool) (v₀ : ℕ) : Bool :=
    maskIn F.vars active v₀ && F.all (allowsFree F.vars active (closureOf F active v₀))
  let peelStep (F : CSP (AtomSym L) ℕ) (active : List Bool) : List Bool :=
    let cands := F.vars.filter (candOk F active)
    if cands.isEmpty then active
    else
      let S := closureOf F active (cands.headD 0)
      F.vars.map fun v => maskIn F.vars active v && !maskIn F.vars S v
  let initActive (F : CSP (AtomSym L) ℕ) : List Bool := F.vars.map fun _ => true
  let dec (F : CSP (AtomSym L) ℕ) : Bool :=
    CSP.validArity atomArity F && F.all checkStatic &&
      !((peelStep F)^[F.vars.length] (initActive F)).any id
  have hdec_poly : ComputableInPolyTime dec (encCSP enc encNat) encBool := by
    let encF := encCSP enc encNat
    let encC := encConstraint enc encNat
    let encFA := encPair encF encBits
    let encFAS := encPair encFA encBits
    let encFASV := encPair encFAS encNat
    have hvars := computableInPolyTime_cspVars enc
    have hlen : ComputableInPolyTime (fun F : CSP (AtomSym L) ℕ => F.vars.length) encF encUnary :=
      (ComputableInPolyTime.length_list encNat).comp hvars
    have hcheckStatic : ComputableInPolyTime
        (fun F : CSP (AtomSym L) ℕ => F.all checkStatic) encF encBool := by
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
            | succ k => exact ComputableInPolyTime.const true)).of_enc_eq fun _ => rfl
    have hexpand_poly : ComputableInPolyTime
        (fun q : (CSP (AtomSym L) ℕ × List Bool) × List Bool => expandStep q.1 q.2)
        encFAS encBits := by
      have hF_fas := (ComputableInPolyTime.fst encF encBits).comp
        (ComputableInPolyTime.fst encFA encBits)
      have hA_fas := (ComputableInPolyTime.snd encF encBits).comp
        (ComputableInPolyTime.fst encFA encBits)
      have hS_fas := ComputableInPolyTime.snd encFA encBits
      refine computableInPolyTime_bitsMapOfListMi (hvars.comp hF_fas) ?_
      have hF_v := hF_fas.comp (ComputableInPolyTime.fst encFAS encNat)
      have hA_v := hA_fas.comp (ComputableInPolyTime.fst encFAS encNat)
      have hS_v := hS_fas.comp (ComputableInPolyTime.fst encFAS encNat)
      have hv_v := ComputableInPolyTime.snd encFAS encNat
      have hvs_v := hvars.comp hF_v
      have hinS := computableInPolyTime_maskInMi hvs_v hS_v hv_v
      have hinA := computableInPolyTime_maskInMi hvs_v hA_v hv_v
      have hanyC : ComputableInPolyTime
          (fun p : ((CSP (AtomSym L) ℕ × List Bool) × List Bool) × ℕ =>
            p.1.1.1.any (forcesIn p.1.1.1.vars p.1.1.2 p.1.2 p.2)) encFASV encBool := by
        refine ComputableInPolyTime.anyWithInput hF_v ?_
        have hbase := ComputableInPolyTime.fst encFASV encC
        have hvs_c := hvs_v.comp hbase
        have hA_c := hA_v.comp hbase
        have hS_c := hS_v.comp hbase
        have hv_c := hv_v.comp hbase
        have htag := encConstraint_rel_polyTime (ComputableInPolyTime.snd encFASV encC)
        have hsc := encConstraint_scope_polyTime (ComputableInPolyTime.snd encFASV encC)
        have hget (i : ℕ) := ComputableInPolyTime.listGetDWithInput hsc
          (ComputableInPolyTime.const i) 0
        have hinAc (i : ℕ) := computableInPolyTime_maskInMi hvs_c hA_c (hget i)
        have hinSc (i : ℕ) := computableInPolyTime_maskInMi hvs_c hS_c (hget i)
        refine (ComputableInPolyTime.finite_cases (output := encBool) htag
          (branch := fun (s : AtomSym L)
            (q : (((CSP (AtomSym L) ℕ × List Bool) × List Bool) × ℕ) ×
              Constraint (AtomSym L) ℕ) =>
            match s with
            | .falsum => false
            | .eq =>
              let a := q.2.scope.getD 0 0
              let b := q.2.scope.getD 1 0
              (maskIn q.1.1.1.1.vars q.1.1.2 a && (b == q.1.2)) ||
              (maskIn q.1.1.1.1.vars q.1.1.2 b && (a == q.1.2))
            | .rel 0 _ => false
            | .rel (k + 1) r =>
              (miClausesOf k r).any fun cl =>
                match cl.geVar with
                | none => false
                | some y =>
                  maskIn q.1.1.1.1.vars q.1.1.2 (q.2.scope.getD cl.head.1 0) &&
                  (q.2.scope.getD y.1 0 == q.1.2) &&
                  (cl.neVars.all fun z => maskIn q.1.1.1.1.vars q.1.1.2 (q.2.scope.getD z.1 0)) &&
                  (cl.gtVars.all fun w =>
                    maskIn q.1.1.1.1.vars q.1.1.1.2 (q.2.scope.getD w.1 0)))
          (fun s => by
            cases s with
            | falsum => exact ComputableInPolyTime.const false
            | eq =>
              exact ((hinSc 0).bool_and' (ComputableInPolyTime.beq (hget 1) hv_c)).bool_or'
                ((hinSc 1).bool_and' (ComputableInPolyTime.beq (hget 0) hv_c))
            | rel k r =>
              cases k with
              | zero => exact ComputableInPolyTime.const false
              | succ k =>
                refine ComputableInPolyTime.anyConst (miClausesOf k r) fun cl _ => ?_
                cases hge : cl.geVar with
                | none => exact ComputableInPolyTime.const false
                | some y =>
                  exact (((hinSc cl.head.1).bool_and'
                    (ComputableInPolyTime.beq (hget y.1) hv_c)).bool_and'
                    (computableInPolyTime_allConstMi cl.neVars fun z _ => hinSc z.1)).bool_and'
                    (computableInPolyTime_allConstMi cl.gtVars fun w _ => hinAc w.1))).of_enc_eq
          fun _ => rfl
      exact hinS.bool_or' (hinA.bool_and' hanyC)
    let encFAV := encPair encFA encNat
    have hclos_poly : ComputableInPolyTime
        (fun p : (CSP (AtomSym L) ℕ × List Bool) × ℕ => closureOf p.1.1 p.1.2 p.2)
        encFAV encBits := by
      have hpar := ComputableInPolyTime.fst encFA encNat
      have hF_fav := (ComputableInPolyTime.fst encF encBits).comp hpar
      have hcnt := hlen.comp hF_fav
      have hinit : ComputableInPolyTime
          (fun p : (CSP (AtomSym L) ℕ × List Bool) × ℕ => p.1.1.vars.map fun v => v == p.2)
          encFAV encBits :=
        computableInPolyTime_bitsMapOfListMi (hvars.comp hF_fav)
          (ComputableInPolyTime.beq (ComputableInPolyTime.snd encFAV encNat)
            ((ComputableInPolyTime.snd encFA encNat).comp (ComputableInPolyTime.fst encFAV encNat)))
      have hgrowth : PolyBounded (fun p : (CSP (AtomSym L) ℕ × List Bool) × ℕ => (encFAV p).length)
          (fun p => p.1.1.vars.length) :=
        .mono .self fun p =>
          (length_cspVars_le_length_encCSP enc p.1.1).trans (by
            simp only [encFAV, encFA, encF, length_encPair]; omega)
      exact ComputableInPolyTime.iterateWith_of_bounded_growth hpar hcnt hinit hexpand_poly
        hgrowth fun p S => by
          change (expandStep p.1 S).length ≤ S.length + p.1.1.vars.length
          simp only [expandStep, List.length_map]; omega
    have hallows_poly : ComputableInPolyTime
        (fun q : (CSP (AtomSym L) ℕ × List Bool) × List Bool =>
          q.1.1.all (allowsFree q.1.1.vars q.1.2 q.2)) encFAS encBool := by
      have hF_fas := (ComputableInPolyTime.fst encF encBits).comp
        (ComputableInPolyTime.fst encFA encBits)
      have hA_fas := (ComputableInPolyTime.snd encF encBits).comp
        (ComputableInPolyTime.fst encFA encBits)
      have hS_fas := ComputableInPolyTime.snd encFA encBits
      refine ComputableInPolyTime.allWithInput hF_fas ?_
      have hbase := ComputableInPolyTime.fst encFAS encC
      have hvs_c := (hvars.comp hF_fas).comp hbase
      have hA_c := hA_fas.comp hbase
      have hS_c := hS_fas.comp hbase
      have htag := encConstraint_rel_polyTime (ComputableInPolyTime.snd encFAS encC)
      have hsc := encConstraint_scope_polyTime (ComputableInPolyTime.snd encFAS encC)
      have hget (i : ℕ) := ComputableInPolyTime.listGetDWithInput hsc
        (ComputableInPolyTime.const i) 0
      have hinAc (i : ℕ) := computableInPolyTime_maskInMi hvs_c hA_c (hget i)
      have hinSc (i : ℕ) := computableInPolyTime_maskInMi hvs_c hS_c (hget i)
      refine (ComputableInPolyTime.finite_cases (output := encBool) htag
        (branch := fun (s : AtomSym L)
          (q : ((CSP (AtomSym L) ℕ × List Bool) × List Bool) × Constraint (AtomSym L) ℕ) =>
          match s with
          | .falsum => false
          | .eq =>
            let a := q.2.scope.getD 0 0
            let b := q.2.scope.getD 1 0
            (!maskIn q.1.1.1.vars q.1.2 a || !maskIn q.1.1.1.vars q.1.1.2 b ||
                maskIn q.1.1.1.vars q.1.2 b) &&
            (!maskIn q.1.1.1.vars q.1.2 b || !maskIn q.1.1.1.vars q.1.1.2 a ||
                maskIn q.1.1.1.vars q.1.2 a)
          | .rel 0 _ => true
          | .rel (k + 1) r =>
            (miClausesOf k r).all fun cl =>
              !maskIn q.1.1.1.vars q.1.2 (q.2.scope.getD cl.head.1 0) ||
              (cl.neVars.any fun z => !maskIn q.1.1.1.vars q.1.2 (q.2.scope.getD z.1 0)) ||
              (cl.gtVars.any fun w => !maskIn q.1.1.1.vars q.1.1.2 (q.2.scope.getD w.1 0)) ||
              match cl.geVar with
              | none => false
              | some y => !maskIn q.1.1.1.vars q.1.1.2 (q.2.scope.getD y.1 0) ||
                  maskIn q.1.1.1.vars q.1.2 (q.2.scope.getD y.1 0))
        (fun (s : AtomSym L) => by
          cases s with
          | falsum => exact ComputableInPolyTime.const false
          | eq =>
            have h1 := ((ComputableInPolyTime.bool_not.comp (hinSc 0)).bool_or'
              (ComputableInPolyTime.bool_not.comp (hinAc 1))).bool_or' (hinSc 1)
            have h2 := ((ComputableInPolyTime.bool_not.comp (hinSc 1)).bool_or'
              (ComputableInPolyTime.bool_not.comp (hinAc 0))).bool_or' (hinSc 0)
            exact h1.bool_and' h2
          | rel k r =>
            cases k with
            | zero => exact ComputableInPolyTime.const true
            | succ k =>
              refine computableInPolyTime_allConstMi (miClausesOf k r) fun cl _ => ?_
              have hhd := ComputableInPolyTime.bool_not.comp (hinSc cl.head.1)
              have hne := ComputableInPolyTime.anyConst cl.neVars fun z _ =>
                ComputableInPolyTime.bool_not.comp (hinSc z.1)
              have hgt := ComputableInPolyTime.anyConst cl.gtVars fun w _ =>
                ComputableInPolyTime.bool_not.comp (hinAc w.1)
              cases hgv : cl.geVar with
              | none =>
                exact ((hhd.bool_or' hne).bool_or' hgt).bool_or' (ComputableInPolyTime.const false)
              | some y =>
                exact ((hhd.bool_or' hne).bool_or' hgt).bool_or'
                  ((ComputableInPolyTime.bool_not.comp (hinAc y.1)).bool_or'
                    (hinSc y.1)))).of_enc_eq
          fun _ => rfl
    have hcandOk_poly : ComputableInPolyTime
        (fun p : (CSP (AtomSym L) ℕ × List Bool) × ℕ => candOk p.1.1 p.1.2 p.2) encFAV encBool := by
      have hfa := ComputableInPolyTime.fst encFA encNat
      have hv := ComputableInPolyTime.snd encFA encNat
      have hinA := computableInPolyTime_maskInMi
        (hvars.comp ((ComputableInPolyTime.fst encF encBits).comp hfa))
        ((ComputableInPolyTime.snd encF encBits).comp hfa) hv
      exact hinA.bool_and' (hallows_poly.comp (hfa.prod hclos_poly))
    have hpeel_poly : ComputableInPolyTime
        (fun p : CSP (AtomSym L) ℕ × List Bool => peelStep p.1 p.2) encFA encBits := by
      have hF_fa := ComputableInPolyTime.fst encF encBits
      have hA_fa := ComputableInPolyTime.snd encF encBits
      have hcands : ComputableInPolyTime
          (fun p : CSP (AtomSym L) ℕ × List Bool => p.1.vars.filter (candOk p.1 p.2))
          encFA (encList encNat) :=
        ComputableInPolyTime.filterWithInput (hvars.comp hF_fa) hcandOk_poly
      have hemp : ComputableInPolyTime
          (fun p : CSP (AtomSym L) ℕ × List Bool => (p.1.vars.filter (candOk p.1 p.2)).isEmpty)
          encFA encBool :=
        (ComputableInPolyTime.listIsEmpty' encNat).comp hcands
      have hhd : ComputableInPolyTime
          (fun p : CSP (AtomSym L) ℕ × List Bool => (p.1.vars.filter (candOk p.1 p.2)).headD 0)
          encFA encNat :=
        ComputableInPolyTime.listHeadDWithInput hcands (ComputableInPolyTime.const 0)
      have hS_fa : ComputableInPolyTime
          (fun p : CSP (AtomSym L) ℕ × List Bool =>
            closureOf p.1 p.2 ((p.1.vars.filter (candOk p.1 p.2)).headD 0)) encFA encBits :=
        hclos_poly.comp (ComputableInPolyTime.id'.prod hhd)
      have hsub_fa : ComputableInPolyTime
          (fun p : CSP (AtomSym L) ℕ × List Bool =>
            p.1.vars.map fun v =>
              maskIn p.1.vars p.2 v &&
                !maskIn p.1.vars (closureOf p.1 p.2 ((p.1.vars.filter (candOk p.1 p.2)).headD 0)) v)
          encFA encBits := by
        refine computableInPolyTime_bitsMapOfListMi (hvars.comp hF_fa) ?_
        have hbase := ComputableInPolyTime.fst encFA encNat
        have hv := ComputableInPolyTime.snd encFA encNat
        have hvs := hvars.comp (hF_fa.comp hbase)
        exact (computableInPolyTime_maskInMi hvs (hA_fa.comp hbase) hv).bool_and'
          (ComputableInPolyTime.bool_not.comp
            (computableInPolyTime_maskInMi hvs (hS_fa.comp hbase) hv))
      exact hemp.ite hA_fa hsub_fa
    have hinit_poly : ComputableInPolyTime initActive encF encBits :=
      computableInPolyTime_bitsMapOfListMi hvars
        (ComputableInPolyTime.const (encIn := encPair encF encNat) true)
    have hfinal_poly : ComputableInPolyTime
        (fun F : CSP (AtomSym L) ℕ => (peelStep F)^[F.vars.length] (initActive F)) encF encBits :=
      ComputableInPolyTime.iterateWithInput_of_bounded_growth hlen hinit_poly hpeel_poly
        ⟨.mono .self (length_cspVars_le_length_encCSP enc), fun F A => by
          change (peelStep F A).length ≤ A.length + F.vars.length
          dsimp only [peelStep]
          split_ifs
          · omega
          · simp only [List.length_map]; omega⟩
    exact ((CSP.computableInPolyTime_validArity enc atomArity).bool_and' hcheckStatic).bool_and'
      (ComputableInPolyTime.bool_not.comp (computableInPolyTime_bitsAnyIdMi hfinal_poly))
  refine ⟨dec, hdec_poly, fun F => Iff.symm ?_⟩
  simp only [dec, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
    CSP.validArity_eq_true_iff]
  let A (t : ℕ) : List Bool := (peelStep F)^[t] (initActive F)
  have hA_map : ∀ t, ∃ P, A t = F.vars.map P := fun t => by
    induction t with
    | zero => exact ⟨fun _ => true, rfl⟩
    | succ t ih =>
      rw [show A (t + 1) = peelStep F (A t) from Function.iterate_succ_apply' _ _ _]
      dsimp only [peelStep]
      split_ifs
      · exact ih
      · exact ⟨_, rfl⟩
  have hclos_inc : ∀ active v₀ j v, v ∈ F.vars →
      maskIn F.vars ((expandStep (F, active))^[j] (F.vars.map fun u => u == v₀)) v = true →
      maskIn F.vars ((expandStep (F, active))^[j + 1] (F.vars.map fun u => u == v₀)) v = true := by
    intro active v₀ j v hv h
    rw [Function.iterate_succ_apply', maskIn_map _ hv, h, Bool.true_or]
  have hclos_v0 : ∀ active v₀, v₀ ∈ F.vars → maskIn F.vars (closureOf F active v₀) v₀ = true := by
    intro active v₀ hv₀
    suffices ∀ j, maskIn F.vars ((expandStep (F, active))^[j] (F.vars.map fun u => u == v₀)) v₀ =
        true from this F.vars.length
    intro j
    induction j with
    | zero => simp [maskIn_map _ hv₀]
    | succ j ih => exact hclos_inc active v₀ j v₀ hv₀ ih
  have hclos_sub_active : ∀ active v₀, v₀ ∈ F.vars → maskIn F.vars active v₀ = true →
      ∀ j v, v ∈ F.vars →
        maskIn F.vars ((expandStep (F, active))^[j] (F.vars.map fun u => u == v₀)) v = true →
        maskIn F.vars active v = true := by
    intro active v₀ _ hAv₀ j
    induction j with
    | zero =>
      intro v hv h
      dsimp only [Function.iterate_zero, id_eq] at h
      rw [maskIn_map _ hv, beq_iff_eq] at h
      exact h ▸ hAv₀
    | succ j ih =>
      intro v hv h
      rw [Function.iterate_succ_apply', maskIn_map _ hv, Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with h1 | ⟨h2, _⟩
      · exact ih v hv h1
      · exact h2
  have hclos_fixed : ∀ active v₀,
      expandStep (F, active) (closureOf F active v₀) = closureOf F active v₀ := fun active v₀ => by
    refine mask_fixed_of_increasing (expandStep (F, active)) (F.vars.map fun v => v == v₀)
      ⟨_, rfl⟩ (fun _ => ⟨_, rfl⟩) ?_
    intro M ⟨PM, hM⟩ v hv
    rw [mem_maskSet_iff] at hv ⊢
    exact ⟨hv.1, by rw [maskIn_map _ hv.1, hv.2, Bool.true_or]⟩
  constructor
  · rintro ⟨⟨hWF, hstat⟩, hdone⟩
    refine ⟨hWF, ?_⟩
    have hm_false : ∀ v ∈ F.vars, maskIn F.vars (A F.vars.length) v = false := by
      intro v hv
      obtain ⟨P, hP⟩ := hA_map F.vars.length
      by_contra hne
      have hany : (A F.vars.length).any id = true := by
        rw [hP, any_id_eq_true_iff_maskSet_nonempty]
        exact ⟨v, mem_maskSet_iff.mpr ⟨hv, hP ▸ Bool.eq_true_of_not_eq_false hne⟩⟩
      exact Bool.false_ne_true (hdone.symm.trans hany)
    obtain ⟨rk, hrk_spec, hrk_lt⟩ := exists_peel_rank A
      (fun v hv => maskIn_map (fun _ => true) hv)
      (fun t v hv h => by
        rw [show A (t + 1) = peelStep F (A t) from Function.iterate_succ_apply' _ _ _] at h
        dsimp only [peelStep] at h
        split_ifs at h
        · exact h
        · rw [maskIn_map _ hv, Bool.and_eq_true] at h; exact h.1)
      hm_false
    refine ⟨fun v => (rk v : ℚ), fun c hc => ?_⟩
    have hsc_mem : ∀ i (hi : i < c.scope.length), c.scope[i]'hi ∈ F.vars := fun i hi =>
      List.mem_flatMap.mpr ⟨c, hc, List.getElem_mem hi⟩
    have hgetD : ∀ i (hi : i < c.scope.length), c.scope.getD i 0 = c.scope[i]'hi := fun i hi => by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    have hround_ok : ∀ v ∈ F.vars,
        let t := rk v
        let S := closureOf F (A t) ((F.vars.filter (candOk F (A t))).headD 0)
        maskIn F.vars S v = true ∧ allowsFree F.vars (A t) S c = true ∧
        (∀ w ∈ F.vars, maskIn F.vars S w = true → rk w = t) ∧
        (∀ w ∈ F.vars, maskIn F.vars S w = false → rk w ≠ t) := by
      intro v hv
      obtain ⟨_, hAt, hAt1⟩ := hrk_spec v hv
      have hAt1' := hAt1
      rw [show A (rk v + 1) = peelStep F (A (rk v)) from
        Function.iterate_succ_apply' _ _ _] at hAt1'
      dsimp only [peelStep] at hAt1'
      have hne_cands : (F.vars.filter (candOk F (A (rk v)))).isEmpty = false := by
        by_contra h
        have ht : (F.vars.filter (candOk F (A (rk v)))).isEmpty = true :=
          Bool.eq_true_of_not_eq_false h
        simp only [ht, ↓reduceIte] at hAt1'
        exact Bool.false_ne_true (hAt1'.symm.trans hAt)
      simp only [hne_cands, Bool.false_eq_true, ↓reduceIte, maskIn_map _ hv, hAt, Bool.true_and,
        Bool.not_eq_false'] at hAt1'
      have hmem_head : (F.vars.filter (candOk F (A (rk v)))).headD 0 ∈
          F.vars.filter (candOk F (A (rk v))) := by
        cases hcs : F.vars.filter (candOk F (A (rk v))) with
        | nil => simp [hcs] at hne_cands
        | cons a l => simp
      have ⟨hhead_vars, hhead_ok⟩ := List.mem_filter.mp hmem_head
      simp only [candOk, Bool.and_eq_true, List.all_eq_true] at hhead_ok
      refine ⟨hAt1', hhead_ok.2 c hc, fun w hw hSw => ?_, fun w hw hSw => ?_⟩
      · have hAw := hclos_sub_active (A (rk v)) _ hhead_vars hhead_ok.1 F.vars.length w hw hSw
        have hnotlt : ¬(rk w < rk v) := fun hlt =>
          Bool.false_ne_true (((hrk_lt (rk v) w hw).mp hlt).symm.trans hAw)
        have hAw1 : maskIn F.vars (A (rk v + 1)) w = false := by
          rw [show A (rk v + 1) = peelStep F (A (rk v)) from Function.iterate_succ_apply' _ _ _]
          dsimp only [peelStep]
          simp only [hne_cands, Bool.false_eq_true, ↓reduceIte, maskIn_map _ hw, hSw,
            Bool.not_true, Bool.and_false]
        have hlt1 : rk w < rk v + 1 := (hrk_lt (rk v + 1) w hw).mpr hAw1
        omega
      · intro heq
        obtain ⟨_, hAw, hAw1⟩ := hrk_spec w hw
        rw [heq] at hAw hAw1
        rw [show A (rk v + 1) = peelStep F (A (rk v)) from
          Function.iterate_succ_apply' _ _ _] at hAw1
        dsimp only [peelStep] at hAw1
        simp only [hne_cands, Bool.false_eq_true, ↓reduceIte, maskIn_map _ hw, hAw, hSw,
          Bool.not_false, Bool.and_true] at hAw1
        exact Bool.false_ne_true hAw1.symm
    cases hr : c.rel with
    | falsum =>
      have hst := hstat c hc
      simp [checkStatic, hr] at hst
    | eq =>
      have hlen : c.scope.length = 2 := by simpa [hr] using hWF c hc
      have h0 : 0 < c.scope.length := by omega
      have h1 : 1 < c.scope.length := by omega
      have hv0 := hsc_mem 0 h0
      have hv1 := hsc_mem 1 h1
      rw [constraintHolds_of_rel_eq hr]
      refine ⟨hlen, le_antisymm ?_ ?_⟩
      · obtain ⟨hS1, hall1, hEq1, _⟩ := hround_ok _ hv1
        simp only [allowsFree, hr, hgetD 0 h0, hgetD 1 h1, hS1, Bool.not_true, Bool.false_or,
          Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hall1
        rw [Nat.cast_le]
        rcases hall1.2 with hnotA | hS0
        · exact Nat.le_of_lt ((hrk_lt _ _ hv0).mpr hnotA)
        · exact (hEq1 _ hv0 hS0).le
      · obtain ⟨hS0, hall0, hEq0, _⟩ := hround_ok _ hv0
        simp only [allowsFree, hr, hgetD 0 h0, hgetD 1 h1, hS0, Bool.not_true, Bool.false_or,
          Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hall0
        rw [Nat.cast_le]
        rcases hall0.1 with hnotA | hS1
        · exact Nat.le_of_lt ((hrk_lt _ _ hv1).mpr hnotA)
        · exact (hEq0 _ hv1 hS1).le
    | rel k r =>
      have hlen : c.scope.length = k := by simpa [hr] using hWF c hc
      rw [constraintHolds_of_rel_rel hr]
      refine ⟨hlen, ?_⟩
      cases k with
      | zero =>
        have hst := hstat c hc
        simp only [checkStatic, hr, decide_eq_true_eq] at hst
        have heq : (fun i : Fin 0 => (rk (c.scope[i.1]'(hlen.symm ▸ i.2)) : ℚ)) = Fin.elim0 := by
          ext i; exact Fin.elim0 i
        exact heq ▸ hst
      | succ k =>
        change (fun i : Fin (k + 1) => (rk (c.scope[i.1]'(hlen.symm ▸ i.2)) : ℚ)) ∈
          {x | Structure.RelMap r x}
        rw [hmiClausesOf k r]
        intro cl hcl
        let x := c.scope[cl.head.1]'(hlen.symm ▸ cl.head.2)
        have hvx : x ∈ F.vars := hsc_mem cl.head.1 (hlen.symm ▸ cl.head.2)
        obtain ⟨hSx, hallx, hEqx, hNex⟩ := hround_ok x hvx
        simp only [allowsFree, hr, List.all_eq_true] at hallx
        have hcl_ok := hallx cl hcl
        rw [hgetD cl.head.1 (hlen.symm ▸ cl.head.2)] at hcl_ok
        simp only [x, hSx, Bool.not_true, Bool.false_or, Bool.or_eq_true, List.any_eq_true,
          Bool.not_eq_true'] at hcl_ok
        rcases hcl_ok with ((⟨z, hz, hz_notS⟩ | ⟨w, hw, hw_notA⟩) | hge)
        · rw [hgetD z.1 (hlen.symm ▸ z.2)] at hz_notS
          refine Or.inr (Or.inl ⟨z, hz, ?_⟩)
          intro heq
          exact hNex _ (hsc_mem z.1 (hlen.symm ▸ z.2)) hz_notS (Nat.cast_injective heq.symm)
        · rw [hgetD w.1 (hlen.symm ▸ w.2)] at hw_notA
          refine Or.inr (Or.inr ⟨w, hw, ?_⟩)
          rw [Nat.cast_lt]
          exact (hrk_lt (rk x) _ (hsc_mem w.1 (hlen.symm ▸ w.2))).mpr hw_notA
        · cases hgv : cl.geVar with
          | none => simp [hgv] at hge
          | some y =>
            simp only [hgv, hgetD y.1 (hlen.symm ▸ y.2), Bool.or_eq_true, Bool.not_eq_true'] at hge
            refine Or.inl ⟨y, by simp [hgv], ?_⟩
            rw [Nat.cast_le]
            rcases hge with hnotA | hSy
            · exact Nat.le_of_lt ((hrk_lt (rk x) _ (hsc_mem y.1 (hlen.symm ▸ y.2))).mpr hnotA)
            · exact (hEqx _ (hsc_mem y.1 (hlen.symm ▸ y.2)) hSy).le
  · rintro ⟨hWF, σ, hσ⟩
    refine ⟨⟨hWF, fun c hc => ?_⟩, ?_⟩
    · have hsat := hσ c hc
      cases hr : c.rel with
      | falsum => exact False.elim ((constraintHolds_of_rel_falsum hr).mp hsat)
      | eq => simp [checkStatic, hr]
      | rel k r =>
        cases k with
        | zero =>
          obtain ⟨hlen, hrel⟩ := (constraintHolds_of_rel_rel hr).mp hsat
          have heq : (fun i : Fin 0 => σ (c.scope[i.1]'(hlen.symm ▸ i.2))) = Fin.elim0 := by
            ext i; exact Fin.elim0 i
          simp only [checkStatic, hr, decide_eq_true_eq]
          exact heq ▸ hrel
        | succ k => simp [checkStatic, hr]
    · have hcand_exists : ∀ t v₀, v₀ ∈ maskSet F.vars (A t) →
          (∀ w ∈ maskSet F.vars (A t), σ v₀ ≤ σ w) → candOk F (A t) v₀ = true := by
        intro t v₀ hv₀ hmin_v₀
        have hsub_min : ∀ j v, v ∈ F.vars →
            maskIn F.vars ((expandStep (F, A t))^[j] (F.vars.map fun u => u == v₀)) v = true →
            v ∈ maskSet F.vars (A t) ∧ σ v = σ v₀ := by
          intro j
          induction j with
          | zero =>
            intro v hv h
            dsimp only [Function.iterate_zero, id_eq] at h
            rw [maskIn_map _ hv, beq_iff_eq] at h
            exact ⟨h ▸ hv₀, h ▸ rfl⟩
          | succ j ih =>
            intro v hv h
            rw [Function.iterate_succ_apply', maskIn_map _ hv, Bool.or_eq_true,
              Bool.and_eq_true, List.any_eq_true] at h
            rcases h with h1 | ⟨hAv, c, hc, hforce⟩
            · exact ih v hv h1
            · have hv_set : v ∈ maskSet F.vars (A t) := mem_maskSet_iff.mpr ⟨hv, hAv⟩
              have hsat := hσ c hc
              have hgetD : ∀ i (hi : i < c.scope.length), c.scope.getD i 0 = c.scope[i]'hi :=
                fun i hi => by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
              have hsc_mem : ∀ i (hi : i < c.scope.length), c.scope[i]'hi ∈ F.vars := fun i hi =>
                List.mem_flatMap.mpr ⟨c, hc, List.getElem_mem hi⟩
              refine ⟨hv_set, ?_⟩
              cases hr : c.rel with
              | falsum => simp [forcesIn, hr] at hforce
              | eq =>
                obtain ⟨hlen, heq⟩ := (constraintHolds_of_rel_eq hr).mp hsat
                have h0 : 0 < c.scope.length := by omega
                have h1 : 1 < c.scope.length := by omega
                simp only [forcesIn, hr, hgetD 0 h0, hgetD 1 h1, Bool.or_eq_true,
                  Bool.and_eq_true, beq_iff_eq] at hforce
                rcases hforce with ⟨hS0, rfl⟩ | ⟨hS1, rfl⟩
                · rw [← heq]; exact (ih _ (hsc_mem 0 h0) hS0).2
                · rw [heq]; exact (ih _ (hsc_mem 1 h1) hS1).2
              | rel k r =>
                cases k with
                | zero => simp [forcesIn, hr] at hforce
                | succ k =>
                  obtain ⟨hlen, hrel⟩ := (constraintHolds_of_rel_rel hr).mp hsat
                  have hrel' : (fun i : Fin (k + 1) => σ (c.scope[i.1]'(hlen.symm ▸ i.2))) ∈
                      {a | ∀ cl ∈ miClausesOf k r, cl.Eval a} := by
                    rw [← hmiClausesOf k r]; exact hrel
                  simp only [forcesIn, hr, List.any_eq_true] at hforce
                  obtain ⟨cl, hcl, hcl_f⟩ := hforce
                  cases hgv : cl.geVar with
                  | none => simp [hgv] at hcl_f
                  | some y =>
                    simp only [hgv, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hcl_f
                    obtain ⟨⟨⟨hShd, hy_eq⟩, hne_all⟩, hgt_all⟩ := hcl_f
                    rw [hgetD cl.head.1 (hlen.symm ▸ cl.head.2)] at hShd
                    rw [hgetD y.1 (hlen.symm ▸ y.2)] at hy_eq
                    have hhd_min := (ih _ (hsc_mem cl.head.1 (hlen.symm ▸ cl.head.2)) hShd).2
                    rcases hrel' cl hcl with ⟨y', hy', hle⟩ | ⟨z, hz, hne⟩ | ⟨w, hw, hlt⟩
                    · rw [hgv, Option.mem_some_iff] at hy'
                      subst hy'
                      have hge := hmin_v₀ v hv_set
                      dsimp only at hle
                      rw [hy_eq] at hle
                      exact le_antisymm (hle.trans hhd_min.le) hge
                    · have hSz := hne_all z hz
                      rw [hgetD z.1 (hlen.symm ▸ z.2)] at hSz
                      have hz_min := (ih _ (hsc_mem z.1 (hlen.symm ▸ z.2)) hSz).2
                      exact absurd (hhd_min.trans hz_min.symm) hne
                    · have hAw := hgt_all w hw
                      rw [hgetD w.1 (hlen.symm ▸ w.2)] at hAw
                      have hw_ge := hmin_v₀ _ (mem_maskSet_iff.mpr
                        ⟨hsc_mem w.1 (hlen.symm ▸ w.2), hAw⟩)
                      linarith
        simp only [candOk, Bool.and_eq_true, List.all_eq_true]
        refine ⟨(mem_maskSet_iff.mp hv₀).2, fun c hc => ?_⟩
        have hsat := hσ c hc
        have hgetD : ∀ i (hi : i < c.scope.length), c.scope.getD i 0 = c.scope[i]'hi :=
          fun i hi => by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
        have hsc_mem : ∀ i (hi : i < c.scope.length), c.scope[i]'hi ∈ F.vars := fun i hi =>
          List.mem_flatMap.mpr ⟨c, hc, List.getElem_mem hi⟩
        have hSfix := hclos_fixed (A t) v₀
        cases hr : c.rel with
        | falsum => exact False.elim ((constraintHolds_of_rel_falsum hr).mp hsat)
        | eq =>
          obtain ⟨hlen, heq⟩ := (constraintHolds_of_rel_eq hr).mp hsat
          have h0 : 0 < c.scope.length := by omega
          have h1 : 1 < c.scope.length := by omega
          simp only [allowsFree, hr, hgetD 0 h0, hgetD 1 h1, Bool.and_eq_true, Bool.or_eq_true,
            Bool.not_eq_true']
          constructor
          · by_cases hS0 : maskIn F.vars (closureOf F (A t) v₀) (c.scope[0]'h0) = true
            · by_cases hA1 : maskIn F.vars (A t) (c.scope[1]'h1) = true
              · right
                rw [← hSfix, maskIn_map _ (hsc_mem 1 h1), Bool.or_eq_true, Bool.and_eq_true,
                  List.any_eq_true]
                refine Or.inr ⟨hA1, c, hc, ?_⟩
                dsimp only [forcesIn]; rw [hr, hgetD 0 h0, hgetD 1 h1, hS0]; simp
              · left; right; exact Bool.eq_false_iff.mpr hA1
            · left; left; exact Bool.eq_false_iff.mpr hS0
          · by_cases hS1 : maskIn F.vars (closureOf F (A t) v₀) (c.scope[1]'h1) = true
            · by_cases hA0 : maskIn F.vars (A t) (c.scope[0]'h0) = true
              · right
                rw [← hSfix, maskIn_map _ (hsc_mem 0 h0), Bool.or_eq_true, Bool.and_eq_true,
                  List.any_eq_true]
                refine Or.inr ⟨hA0, c, hc, ?_⟩
                dsimp only [forcesIn]; rw [hr, hgetD 0 h0, hgetD 1 h1, hS1]; simp
              · left; right; exact Bool.eq_false_iff.mpr hA0
            · left; left; exact Bool.eq_false_iff.mpr hS1
        | rel k r =>
          cases k with
          | zero => simp [allowsFree, hr]
          | succ k =>
            obtain ⟨hlen, hrel⟩ := (constraintHolds_of_rel_rel hr).mp hsat
            have hrel' : (fun i : Fin (k + 1) => σ (c.scope[i.1]'(hlen.symm ▸ i.2))) ∈
                {a | ∀ cl ∈ miClausesOf k r, cl.Eval a} := by
              rw [← hmiClausesOf k r]; exact hrel
            simp only [allowsFree, hr, List.all_eq_true]
            intro cl hcl
            rw [hgetD cl.head.1 (hlen.symm ▸ cl.head.2)]
            by_cases hShd : maskIn F.vars (closureOf F (A t) v₀)
                (c.scope[cl.head.1]'(hlen.symm ▸ cl.head.2)) = true
            · have hhd_min := (hsub_min F.vars.length _ (hsc_mem cl.head.1 (hlen.symm ▸ cl.head.2))
                hShd).2
              by_cases hne_ex : ∃ z ∈ cl.neVars,
                  maskIn F.vars (closureOf F (A t) v₀) (c.scope.getD z.1 0) = false
              · obtain ⟨z, hz, hzF⟩ := hne_ex
                simp only [Bool.or_eq_true, List.any_eq_true, Bool.not_eq_true']
                exact Or.inl (Or.inl (Or.inr ⟨z, hz, hzF⟩))
              · by_cases hgt_ex : ∃ w ∈ cl.gtVars,
                    maskIn F.vars (A t) (c.scope.getD w.1 0) = false
                · obtain ⟨w, hw, hwF⟩ := hgt_ex
                  simp only [Bool.or_eq_true, List.any_eq_true, Bool.not_eq_true']
                  exact Or.inl (Or.inr ⟨w, hw, hwF⟩)
                · push Not at hne_ex hgt_ex
                  have hne_all : ∀ z ∈ cl.neVars,
                      maskIn F.vars (closureOf F (A t) v₀) (c.scope.getD z.1 0) = true :=
                    fun z hz => Bool.eq_true_of_not_eq_false (hne_ex z hz)
                  have hgt_all : ∀ w ∈ cl.gtVars,
                      maskIn F.vars (A t) (c.scope.getD w.1 0) = true :=
                    fun w hw => Bool.eq_true_of_not_eq_false (hgt_ex w hw)
                  rcases hrel' cl hcl with ⟨y, hy, hle⟩ | ⟨z, hz, hne⟩ | ⟨w, hw, hlt⟩
                  · cases hgv : cl.geVar with
                    | none => simp [hgv] at hy
                    | some y' =>
                      rw [hgv, Option.mem_some_iff] at hy; rcases hy.symm with rfl
                      simp only [hgetD y.1 (hlen.symm ▸ y.2), Bool.or_eq_true, Bool.not_eq_true']
                      right
                      by_cases hAy : maskIn F.vars (A t) (c.scope[y.1]'(hlen.symm ▸ y.2)) = true
                      · right
                        rw [← hSfix, maskIn_map _ (hsc_mem y.1 (hlen.symm ▸ y.2)), Bool.or_eq_true,
                          Bool.and_eq_true, List.any_eq_true]
                        refine Or.inr ⟨hAy, c, hc, ?_⟩
                        simp only [forcesIn, hr, List.any_eq_true]
                        refine ⟨cl, hcl, ?_⟩
                        simp only [hgv, hgetD cl.head.1 (hlen.symm ▸ cl.head.2),
                          hgetD y.1 (hlen.symm ▸ y.2), hShd, beq_self_eq_true, Bool.and_eq_true,
                          List.all_eq_true]
                        exact ⟨⟨⟨trivial, trivial⟩, hne_all⟩, hgt_all⟩
                      · left; exact Bool.eq_false_iff.mpr hAy
                  · have hSz := hne_all z hz
                    rw [hgetD z.1 (hlen.symm ▸ z.2)] at hSz
                    have hz_min := (hsub_min F.vars.length _ (hsc_mem z.1 (hlen.symm ▸ z.2)) hSz).2
                    exact absurd (hhd_min.trans hz_min.symm) hne
                  · have hAw := hgt_all w hw
                    rw [hgetD w.1 (hlen.symm ▸ w.2)] at hAw
                    have hw_ge := hmin_v₀ _
                      (mem_maskSet_iff.mpr ⟨hsc_mem w.1 (hlen.symm ▸ w.2), hAw⟩)
                    linarith
            · simp [Bool.eq_false_iff.mpr hShd]
      have hcard_dec : ∀ t, (maskSet F.vars (A t)).card + t ≤ F.vars.length ∨
          maskSet F.vars (A t) = ∅ := by
        intro t
        induction t with
        | zero => left; simpa using maskSet_card_le F.vars (A 0)
        | succ t ih =>
          have hsub : maskSet F.vars (A (t + 1)) ⊆ maskSet F.vars (A t) := fun v hv => by
            rw [mem_maskSet_iff] at hv ⊢
            have h2 := hv.2
            rw [show A (t + 1) = peelStep F (A t) from Function.iterate_succ_apply' _ _ _] at h2
            dsimp only [peelStep] at h2
            split_ifs at h2
            · exact ⟨hv.1, h2⟩
            · rw [maskIn_map _ hv.1, Bool.and_eq_true] at h2; exact ⟨hv.1, h2.1⟩
          rcases ih with hle | hemp
          · by_cases hne : (maskSet F.vars (A t)).Nonempty
            · obtain ⟨v₀, hv₀, hmin_v₀⟩ := Finset.exists_min_image (maskSet F.vars (A t)) σ hne
              have hv₀_ok : candOk F (A t) v₀ = true := hcand_exists t v₀ hv₀ hmin_v₀
              have hv₀_mem : v₀ ∈ F.vars.filter (candOk F (A t)) :=
                List.mem_filter.mpr ⟨(mem_maskSet_iff.mp hv₀).1, hv₀_ok⟩
              have hne_cands : (F.vars.filter (candOk F (A t))).isEmpty = false := by
                cases hcs : F.vars.filter (candOk F (A t)) with
                | nil => rw [hcs] at hv₀_mem; simp at hv₀_mem
                | cons _ _ => rfl
              let w₀ := (F.vars.filter (candOk F (A t))).headD 0
              have hw₀_mem : w₀ ∈ F.vars.filter (candOk F (A t)) := by
                dsimp only [w₀]
                cases hcs : F.vars.filter (candOk F (A t)) with
                | nil => simp [hcs] at hne_cands
                | cons _ _ => simp
              have ⟨hw₀_vars, hw₀_ok⟩ := List.mem_filter.mp hw₀_mem
              have hw₀_in : w₀ ∈ maskSet F.vars (A t) :=
                mem_maskSet_iff.mpr ⟨hw₀_vars, (Bool.and_eq_true _ _ |>.mp hw₀_ok).1⟩
              have hw₀_not : w₀ ∉ maskSet F.vars (A (t + 1)) := by
                intro hmem
                have h2 := (mem_maskSet_iff.mp hmem).2
                rw [show A (t + 1) = peelStep F (A t) from Function.iterate_succ_apply' _ _ _] at h2
                dsimp only [peelStep] at h2
                simp only [hne_cands, Bool.false_eq_true, ↓reduceIte, maskIn_map _ hw₀_vars] at h2
                have hw₀_cl : maskIn F.vars (closureOf F (A t) w₀) w₀ = true :=
                  hclos_v0 (A t) w₀ hw₀_vars
                change (maskIn F.vars (A t) w₀ && !maskIn F.vars (closureOf F (A t) w₀) w₀) =
                  true at h2
                rw [hw₀_cl, Bool.not_true, Bool.and_false] at h2
                exact Bool.false_ne_true h2
              have hlt : (maskSet F.vars (A (t + 1))).card < (maskSet F.vars (A t)).card :=
                Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
                  ⟨hsub, fun heq => hw₀_not (heq ▸ hw₀_in)⟩)
              left; omega
            · rw [Finset.not_nonempty_iff_eq_empty] at hne
              right; exact Finset.subset_empty.mp (hne ▸ hsub)
          · right; exact Finset.subset_empty.mp (hemp ▸ hsub)
      have hemp_m : maskSet F.vars (A F.vars.length) = ∅ := by
        rcases hcard_dec F.vars.length with hle | hemp
        · exact Finset.card_eq_zero.mp (by omega)
        · exact hemp
      obtain ⟨P, hP⟩ := hA_map F.vars.length
      rw [Bool.eq_false_iff]
      intro hany
      change (A F.vars.length).any id = true at hany
      rw [hP, any_id_eq_true_iff_maskSet_nonempty, ← hP, hemp_m] at hany
      exact Finset.not_nonempty_empty hany

end OpMiTractable

end PaperLib.CSP
