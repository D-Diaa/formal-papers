module

public import PaperLib.Computability.Complexity.DisjointCSPCombination
public import PaperLib.Logic.Temporal.Operations
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListLookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Polynomial-Time Tractability of $(\mathbb{Q}; <)$

This module defines the canonical relational signature and structure for $(\mathbb{Q}; <)$
(`RatLtRel`, `RatLtLang`, `ratLtStructure`), establishes its basic temporal and polymorphism
properties, and proves unconditionally under standard Lean axioms that `StructureCSP RatLtLang ℚ`
belongs to `Cslib.Complexity.P` via a capped Bellman–Ford rank fixed-point iteration.

## Main definitions

* `PaperLib.CSP.RatLtRel`, `PaperLib.CSP.RatLtLang`, `PaperLib.CSP.ratLtStructure`: canonical
  relational signature and structure for $(\mathbb{Q}; <)$.

## Main results

* `PaperLib.CSP.isTemporalStructure_ratLt`, `PaperLib.CSP.isFOExpansionOfRatLt_ratLt`,
  `PaperLib.CSP.hasBinaryInjectivePolymorphism_ratLt`: model-theoretic and polymorphism properties
  of $(\mathbb{Q}; <)$.
* `PaperLib.CSP.structureCSP_ratLt_mem_P`: `StructureCSP RatLtLang ℚ ∈ P`.

## References

* M. Bodirsky and J. Kára, "The complexity of temporal constraint satisfaction problems",
  *Journal of the ACM* 57(2), Article 9, 2010 (DOI: 10.1145/1667053.1667058).
* M. Bodirsky, *Complexity of Infinite-Domain Constraint Satisfaction*, Lecture Notes in Logic,
  Vol. 52, Cambridge University Press, 2021.
-/

public section

namespace PaperLib.CSP

open FirstOrder FirstOrder.Language Cslib.Logic Cslib.Logic.PL Cslib.Complexity
open Turing.MultiTapeTM PaperLib.ModelTheory PaperLib.UniversalAlgebra PaperLib.Temporal

/-- Relation symbols of the canonical strict linear order signature `(<)`. -/
inductive RatLtRel : ℕ → Type where
  /-- The binary strict order relation `<`. -/
  | lt : RatLtRel 2
  deriving DecidableEq

/-- The relational language of a single binary strict order symbol `<`. -/
@[expose] def RatLtLang : Language.{0, 0} where
  Functions _ := Empty
  Relations := RatLtRel

instance : RatLtLang.IsRelational := fun _ => Empty.instIsEmpty

instance : Finite (AtomSym RatLtLang) := by
  let f : AtomSym RatLtLang → Fin 3
    | .falsum => 0
    | .eq => 1
    | .rel _ .lt => 2
  refine Finite.of_injective f fun a b hab => ?_
  cases a with
  | falsum =>
    cases b with
    | falsum => rfl
    | eq => simp [f] at hab
    | rel _ r => cases r; simp [f] at hab
  | eq =>
    cases b with
    | falsum => simp [f] at hab
    | eq => rfl
    | rel _ r => cases r; simp [f] at hab
  | rel _ r1 =>
    cases r1
    cases b with
    | falsum => simp [f] at hab
    | eq => simp [f] at hab
    | rel _ r2 => cases r2; rfl

/-- The canonical $(\mathbb{Q}; <)$ structure in `RatLtLang`. -/
instance ratLtStructure : RatLtLang.Structure ℚ where
  funMap f := isEmptyElim f
  RelMap
    | .lt, x => x 0 < x 1

theorem isTemporalStructure_ratLt : IsTemporalStructure RatLtLang :=
  ⟨fun {k} r => by cases r; exact isTemporalRelation_relLt⟩

theorem isFOExpansionOfRatLt_ratLt : IsFOExpansionOfRatLt RatLtLang :=
  ⟨isTemporalStructure_ratLt, ⟨.lt, fun _ => Iff.rfl⟩⟩

theorem hasBinaryInjectivePolymorphism_ratLt : HasBinaryInjectivePolymorphism RatLtLang ℚ :=
  ⟨opLex, injective_opLex,
    (isStructurePolymorphism_iff_forall_rel (L := RatLtLang) (f := opLex)).mpr
      fun {k} r => by cases r; exact isPolymorphism_opLex_relLt⟩

/-- The number of variable occurrences in a CSP instance is bounded by the bit-length of its
encoding. -/
theorem length_cspVars_le_length_encCSP {Rel : Type} (encRel : Rel ↪ List Bool)
    (F : CSP Rel ℕ) : F.vars.length ≤ (encCSP encRel encNat F).length := by
  induction F with
  | nil => simp [CSP.vars]
  | cons c F ih =>
    have hc : c.scope.length ≤ (encConstraint encRel encNat c).length := by
      have h1 : c.scope.length ≤ (encList encNat c.scope).length :=
        SizedListEncoding.length_le (encA := encNat) (encL := encList encNat) c.scope
      simp only [encConstraint_apply, length_encPair]
      omega
    have hcons : (encCSP encRel encNat (c :: F)).length =
        2 * (encConstraint encRel encNat c).length + 1 + (encCSP encRel encNat F).length := by
      change (encList (encConstraint encRel encNat) (c :: F)).length = _
      rw [encList_cons, List.length_append, length_frame]
    have hvars_cons : (CSP.vars (c :: F)).length = c.scope.length + (CSP.vars F).length := by
      simp [CSP.vars]
    omega

private theorem list_sum_le_of_forall_le (l : List ℕ) (b : ℕ) (h : ∀ x ∈ l, x ≤ b) :
    l.sum ≤ l.length * b := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a List.mem_cons_self
    have hl := ih fun x hx => h x (List.mem_cons_of_mem a hx)
    simp only [List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

private theorem list_sum_le_of_pointwise_le {l₁ l₂ : List ℕ} (hlen : l₁.length = l₂.length)
    (hle : ∀ i (hi : i < l₁.length), l₁[i] ≤ l₂[i]'(hlen ▸ hi)) : l₁.sum ≤ l₂.sum := by
  induction l₁ generalizing l₂ with
  | nil => cases l₂ <;> simp_all
  | cons a l₁ ih =>
    cases l₂ with
    | nil => simp at hlen
    | cons b l₂ =>
      have hlen' : l₁.length = l₂.length := by simpa using hlen
      have hab : a ≤ b := hle 0 (Nat.zero_lt_succ _)
      have hrest := ih hlen' fun i hi => hle (i + 1) (Nat.succ_lt_succ hi)
      simp only [List.sum_cons]
      omega

private theorem list_sum_lt_of_pointwise_le_and_lt {l₁ l₂ : List ℕ} (hlen : l₁.length = l₂.length)
    (hle : ∀ i (hi : i < l₁.length), l₁[i] ≤ l₂[i]'(hlen ▸ hi))
    (hne : l₁ ≠ l₂) : l₁.sum < l₂.sum := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => exact absurd rfl hne
    | cons _ _ => simp at hlen
  | cons a l₁ ih =>
    cases l₂ with
    | nil => simp at hlen
    | cons b l₂ =>
      have hlen' : l₁.length = l₂.length := by simpa using hlen
      have hab : a ≤ b := hle 0 (Nat.zero_lt_succ _)
      have htail : ∀ i (hi : i < l₁.length), l₁[i] ≤ l₂[i]'(hlen' ▸ hi) := fun i hi =>
        hle (i + 1) (Nat.succ_lt_succ hi)
      simp only [List.sum_cons]
      by_cases hlt : a < b
      · have hsum_le := list_sum_le_of_pointwise_le hlen' htail
        omega
      · have heq : a = b := le_antisymm hab (not_lt.mp hlt)
        subst heq
        have hlne : l₁ ≠ l₂ := fun h => hne (congrArg (a :: ·) h)
        have hlt_tail := ih hlen' htail hlne
        omega

private def ratLtRankAt (vs rk : List ℕ) (v : ℕ) : ℕ :=
  rk.getD (vs.idxOf v) 0

private def ratLtEdgeContrib (vs rk : List ℕ) (v : ℕ)
    (c : Constraint (AtomSym RatLtLang) ℕ) : ℕ :=
  match c.rel with
  | .falsum => 0
  | .eq =>
    let u := c.scope.getD 0 0
    let w := c.scope.getD 1 0
    max (if w == v then ratLtRankAt vs rk u else 0)
      (if u == v then ratLtRankAt vs rk w else 0)
  | .rel _ .lt =>
    let u := c.scope.getD 0 0
    let w := c.scope.getD 1 0
    if w == v then ratLtRankAt vs rk u + 1 else 0

private def ratLtRelaxVar (F : CSP (AtomSym RatLtLang) ℕ) (rk : List ℕ) (v : ℕ) : ℕ :=
  let vs := F.vars
  min vs.length (F.foldl (fun acc c => max acc (ratLtEdgeContrib vs rk v c)) (ratLtRankAt vs rk v))

private def ratLtRelaxStep (p : CSP (AtomSym RatLtLang) ℕ × List ℕ) :
    CSP (AtomSym RatLtLang) ℕ × List ℕ :=
  (p.1, p.1.vars.map (ratLtRelaxVar p.1 p.2))

private def ratLtCheckConstraint (vs rk : List ℕ)
    (c : Constraint (AtomSym RatLtLang) ℕ) : Bool :=
  match c.rel with
  | .falsum => false
  | .eq =>
    let u := c.scope.getD 0 0
    let w := c.scope.getD 1 0
    ratLtRankAt vs rk u == ratLtRankAt vs rk w
  | .rel _ .lt =>
    let u := c.scope.getD 0 0
    let w := c.scope.getD 1 0
    decide (ratLtRankAt vs rk u < ratLtRankAt vs rk w)

private def ratLtInitRank (F : CSP (AtomSym RatLtLang) ℕ) : List ℕ :=
  F.vars.map fun _ => 0

private def ratLtFinalState (F : CSP (AtomSym RatLtLang) ℕ) :
    CSP (AtomSym RatLtLang) ℕ × List ℕ :=
  ratLtRelaxStep^[F.vars.length * F.vars.length] (F, ratLtInitRank F)

private def ratLtDec (F : CSP (AtomSym RatLtLang) ℕ) : Bool :=
  CSP.validArity atomArity F && F.all (ratLtCheckConstraint F.vars (ratLtFinalState F).2)

private theorem ratLtRelaxStep_iter_inv (F : CSP (AtomSym RatLtLang) ℕ) (i : ℕ) :
    (ratLtRelaxStep^[i] (F, ratLtInitRank F)).1 = F ∧
    (ratLtRelaxStep^[i] (F, ratLtInitRank F)).2.length = F.vars.length ∧
    ∀ x ∈ (ratLtRelaxStep^[i] (F, ratLtInitRank F)).2, x ≤ F.vars.length := by
  induction i with
  | zero =>
    refine ⟨rfl, by simp [ratLtInitRank], fun x hx => ?_⟩
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    exact Nat.zero_le _
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with ⟨h1, _, _⟩
    refine ⟨by simp [ratLtRelaxStep, h1], by simp [ratLtRelaxStep, h1], fun x hx => ?_⟩
    simp only [ratLtRelaxStep, h1, List.mem_map] at hx
    obtain ⟨v, _, rfl⟩ := hx
    exact Nat.min_le_left _ _

private theorem computableInPolyTime_ratLtDec (enc : AtomSym RatLtLang ↪ List Bool) :
    ComputableInPolyTime ratLtDec (encCSP enc encNat) encBool := by
  have hvars := computableInPolyTime_cspVars enc
  have hlen_u : ComputableInPolyTime (fun F : CSP (AtomSym RatLtLang) ℕ => F.vars.length)
      (encCSP enc encNat) encUnary :=
    (ComputableInPolyTime.length_list encNat).comp hvars
  have hrankAt : ∀ {γ : Type} {encIn : γ ↪ List Bool}
      {vs : γ → List ℕ} {rk : γ → List ℕ} {v : γ → ℕ},
      ComputableInPolyTime vs encIn (encList encNat) →
      ComputableInPolyTime rk encIn (encList encUnary) →
      ComputableInPolyTime v encIn encNat →
      ComputableInPolyTime (fun x => ratLtRankAt (vs x) (rk x) (v x)) encIn encUnary := by
    intro γ encIn vs rk v hvs hrk hv
    exact ComputableInPolyTime.listGetDWithInput hrk
      (ComputableInPolyTime.idxOfWithInput hvs hv) 0
  have hmax_u : ComputableInPolyTime (fun p : ℕ × ℕ => max p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
    have hle : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.1 ≤ p.2))
        (encPair encUnary encUnary) encBool := by fun_prop
    refine (hle.ite (ComputableInPolyTime.snd encUnary encUnary)
      (ComputableInPolyTime.fst encUnary encUnary)).of_enc_eq fun p => ?_
    by_cases h : p.1 ≤ p.2 <;> simp [h, le_of_not_ge]
  have hmin_u : ComputableInPolyTime (fun p : ℕ × ℕ => min p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
    have hle : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.1 ≤ p.2))
        (encPair encUnary encUnary) encBool := by fun_prop
    refine (hle.ite (ComputableInPolyTime.fst encUnary encUnary)
      (ComputableInPolyTime.snd encUnary encUnary)).of_enc_eq fun p => ?_
    by_cases h : p.1 ≤ p.2 <;> simp [h, le_of_not_ge]
  let encS := encPair (encCSP enc encNat) (encList encUnary)
  let encSV := encPair encS encNat
  let encC := encConstraint enc encNat
  let encSVC := encPair encSV encC
  have hstep_poly : ComputableInPolyTime ratLtRelaxStep encS encS := by
    have hF_S := ComputableInPolyTime.fst (encCSP enc encNat) (encList encUnary)
    have hrk_S := ComputableInPolyTime.snd (encCSP enc encNat) (encList encUnary)
    have hF_SV := hF_S.comp (ComputableInPolyTime.fst encS encNat)
    have hrk_SV := hrk_S.comp (ComputableInPolyTime.fst encS encNat)
    have hv_SV := ComputableInPolyTime.snd encS encNat
    have hvs_SV := hvars.comp hF_SV
    have hedge : ComputableInPolyTime
        (fun q : ((CSP (AtomSym RatLtLang) ℕ × List ℕ) × ℕ) × Constraint (AtomSym RatLtLang) ℕ =>
          ratLtEdgeContrib q.1.1.1.vars q.1.1.2 q.1.2 q.2) encSVC encUnary := by
      have htag := encConstraint_rel_polyTime (ComputableInPolyTime.snd encSV encC)
      have hsc := encConstraint_scope_polyTime (ComputableInPolyTime.snd encSV encC)
      have hu := ComputableInPolyTime.listGetDWithInput hsc (ComputableInPolyTime.const 0) 0
      have hw := ComputableInPolyTime.listGetDWithInput hsc (ComputableInPolyTime.const 1) 0
      have hvs_q := hvs_SV.comp (ComputableInPolyTime.fst encSV encC)
      have hrk_q := hrk_SV.comp (ComputableInPolyTime.fst encSV encC)
      have hv_q := hv_SV.comp (ComputableInPolyTime.fst encSV encC)
      have hru := hrankAt hvs_q hrk_q hu
      have hrw := hrankAt hvs_q hrk_q hw
      have hfin := ComputableInPolyTime.finite_cases (output := encUnary) htag
        (branch := fun (s : AtomSym RatLtLang)
          (q : ((CSP (AtomSym RatLtLang) ℕ × List ℕ) × ℕ) × Constraint (AtomSym RatLtLang) ℕ) =>
          match s with
          | .falsum => 0
          | .eq =>
            let u := q.2.scope.getD 0 0
            let w := q.2.scope.getD 1 0
            max (if w == q.1.2 then ratLtRankAt q.1.1.1.vars q.1.1.2 u else 0)
              (if u == q.1.2 then ratLtRankAt q.1.1.1.vars q.1.1.2 w else 0)
          | .rel _ .lt =>
            let u := q.2.scope.getD 0 0
            let w := q.2.scope.getD 1 0
            if w == q.1.2 then ratLtRankAt q.1.1.1.vars q.1.1.2 u + 1 else 0)
        (fun s => by
          cases s with
          | falsum => exact ComputableInPolyTime.const (encOut := encUnary) 0
          | eq =>
            have hb1 := (ComputableInPolyTime.beq hw hv_q).ite hru
              (ComputableInPolyTime.const (encOut := encUnary) 0)
            have hb2 := (ComputableInPolyTime.beq hu hv_q).ite hrw
              (ComputableInPolyTime.const (encOut := encUnary) 0)
            exact hmax_u.comp (hb1.prod hb2)
          | rel _ r =>
            cases r
            have hadd := ComputableInPolyTime.unary_add' hru
              (ComputableInPolyTime.const (encOut := encUnary) 1)
            exact (ComputableInPolyTime.beq hw hv_q).ite hadd
              (ComputableInPolyTime.const (encOut := encUnary) 0))
      exact hfin.of_enc_eq fun q => rfl
    have hfold : ComputableInPolyTime
        (fun p : (CSP (AtomSym RatLtLang) ℕ × List ℕ) × ℕ =>
          p.1.1.foldl (fun acc c => max acc (ratLtEdgeContrib p.1.1.vars p.1.2 p.2 c))
            (ratLtRankAt p.1.1.vars p.1.2 p.2)) encSV encUnary := by
      let encSVA := encPair encSV encUnary
      let encSVAC := encPair encSVA encC
      have hstep_fold : ComputableInPolyTime
          (fun q : (((CSP (AtomSym RatLtLang) ℕ × List ℕ) × ℕ) × ℕ) ×
              Constraint (AtomSym RatLtLang) ℕ =>
            max q.1.2 (ratLtEdgeContrib q.1.1.1.1.vars q.1.1.1.2 q.1.1.2 q.2))
          encSVAC encUnary :=
        hmax_u.comp (((ComputableInPolyTime.snd encSV encUnary).comp
          (ComputableInPolyTime.fst encSVA encC)).prod
          (hedge.comp (((ComputableInPolyTime.fst encSV encUnary).comp
            (ComputableInPolyTime.fst encSVA encC)).prod
            (ComputableInPolyTime.snd encSVA encC))))
      have hB_poly : PolyBounded (fun p : (CSP (AtomSym RatLtLang) ℕ × List ℕ) × ℕ =>
          (encSV p).length)
          (fun p => (encList encUnary p.1.2).length + 1) :=
        hrk_SV.polyBounded_length.add (.const 1)
      have hacc_le : ∀ (p : (CSP (AtomSym RatLtLang) ℕ × List ℕ) × ℕ) (i : ℕ),
          i ≤ p.1.1.length →
          (encUnary ((p.1.1.take i).foldl
            (fun acc c => max acc (ratLtEdgeContrib p.1.1.vars p.1.2 p.2 c))
            (ratLtRankAt p.1.1.vars p.1.2 p.2))).length ≤ (encList encUnary p.1.2).length + 1 := by
        intro p i _
        have hrk_bound : ∀ v, ratLtRankAt p.1.1.vars p.1.2 v ≤ (encList encUnary p.1.2).length := by
          intro v
          dsimp only [ratLtRankAt]
          by_cases hlt : p.1.1.vars.idxOf v < p.1.2.length
          · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
            have hmem := List.getElem_mem hlt
            simpa only [encUnary_apply, List.length_replicate] using
              SizedListEncoding.length_elem_le (encA := encUnary) (encL := encList encUnary)
                p.1.2 _ hmem
          · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp hlt)]
            exact Nat.zero_le _
        have hedge_le : ∀ c, ratLtEdgeContrib p.1.1.vars p.1.2 p.2 c ≤
            (encList encUnary p.1.2).length + 1 := by
          intro c
          cases hr : c.rel with
          | falsum => simp [ratLtEdgeContrib, hr]
          | eq =>
            simp only [ratLtEdgeContrib, hr]
            have h1 := hrk_bound (c.scope.getD 0 0)
            have h2 := hrk_bound (c.scope.getD 1 0)
            split_ifs <;> omega
          | rel _ r =>
            cases r
            simp only [ratLtEdgeContrib, hr]
            have h1 := hrk_bound (c.scope.getD 0 0)
            split_ifs <;> omega
        have hfold_le : ∀ (l : List (Constraint (AtomSym RatLtLang) ℕ)) (acc : ℕ),
            acc ≤ (encList encUnary p.1.2).length + 1 →
            l.foldl (fun a c => max a (ratLtEdgeContrib p.1.1.vars p.1.2 p.2 c)) acc ≤
              (encList encUnary p.1.2).length + 1 := by
          intro l
          induction l with
          | nil => intro acc hacc; exact hacc
          | cons c l ih => intro acc hacc; exact ih _ (max_le hacc (hedge_le c))
        simpa only [encUnary_apply, List.length_replicate] using
          hfold_le (p.1.1.take i) _ ((hrk_bound p.2).trans (Nat.le_succ _))
      exact ComputableInPolyTime.foldlWith (encA := encC) (encB := encUnary)
        (encL := encCSP enc encNat) (encP := encSV)
        ComputableInPolyTime.id' hF_SV (hrankAt hvs_SV hrk_SV hv_SV) hstep_fold hB_poly hacc_le
    have hrelaxVar : ComputableInPolyTime
        (fun p : (CSP (AtomSym RatLtLang) ℕ × List ℕ) × ℕ => ratLtRelaxVar p.1.1 p.1.2 p.2)
        encSV encUnary :=
      hmin_u.comp ((hlen_u.comp hF_SV).prod hfold)
    exact hF_S.prod (ComputableInPolyTime.mapWith hrelaxVar ComputableInPolyTime.id'
      (hvars.comp hF_S))
  have hinit_poly : ComputableInPolyTime
      (fun F : CSP (AtomSym RatLtLang) ℕ => (F, ratLtInitRank F))
      (encCSP enc encNat) encS :=
    ComputableInPolyTime.id'.prod
      (ComputableInPolyTime.mapWith (ComputableInPolyTime.const (encOut := encUnary) 0)
        ComputableInPolyTime.id' hvars)
  have hfinal_poly : ComputableInPolyTime ratLtFinalState (encCSP enc encNat) encS := by
    have hcnt := ComputableInPolyTime.unary_mul' hlen_u hlen_u
    have hB : PolyBounded (fun F : CSP (AtomSym RatLtLang) ℕ => (encCSP enc encNat F).length)
        (fun F => (encCSP enc encNat F).length * 2 + 1 +
          F.vars.length * (F.vars.length * 2 + 1)) := by
      have h1 : PolyBounded (fun F : CSP (AtomSym RatLtLang) ℕ => (encCSP enc encNat F).length)
          (fun F => F.vars.length) :=
        .mono .self fun F => length_cspVars_le_length_encCSP enc F
      exact ((PolyBounded.self.mul (.const 2)).add (.const 1)).add
        (h1.mul ((h1.mul (.const 2)).add (.const 1)))
    refine ComputableInPolyTime.iterate hcnt hinit_poly hstep_poly hB fun F i _ => ?_
    obtain ⟨h1, h2, h3⟩ := ratLtRelaxStep_iter_inv F i
    simp only [encS, length_encPair, h1]
    have hlist := length_encList_le encUnary (ratLtRelaxStep^[i] (F, ratLtInitRank F)).2
      (b := F.vars.length) fun x hx => by
        simpa only [encUnary_apply, List.length_replicate] using h3 x hx
    rw [h2, Nat.mul_comm 2 F.vars.length] at hlist
    omega
  have hcheck_poly : ComputableInPolyTime
      (fun F : CSP (AtomSym RatLtLang) ℕ =>
        F.all (ratLtCheckConstraint F.vars (ratLtFinalState F).2))
      (encCSP enc encNat) encBool := by
    let encFC := encPair (encCSP enc encNat) encC
    have hF_fc := ComputableInPolyTime.fst (encCSP enc encNat) encC
    have hvs_fc := hvars.comp hF_fc
    have hrk_fc := (ComputableInPolyTime.snd (encCSP enc encNat) (encList encUnary)).comp
      (hfinal_poly.comp hF_fc)
    have htag := encConstraint_rel_polyTime (ComputableInPolyTime.snd (encCSP enc encNat) encC)
    have hsc := encConstraint_scope_polyTime (ComputableInPolyTime.snd (encCSP enc encNat) encC)
    have hu := ComputableInPolyTime.listGetDWithInput hsc (ComputableInPolyTime.const 0) 0
    have hw := ComputableInPolyTime.listGetDWithInput hsc (ComputableInPolyTime.const 1) 0
    have hru := hrankAt hvs_fc hrk_fc hu
    have hrw := hrankAt hvs_fc hrk_fc hw
    have hbody : ComputableInPolyTime
        (fun p : CSP (AtomSym RatLtLang) ℕ × Constraint (AtomSym RatLtLang) ℕ =>
          ratLtCheckConstraint p.1.vars (ratLtFinalState p.1).2 p.2) encFC encBool := by
      have hfin := ComputableInPolyTime.finite_cases (output := encBool) htag
        (branch := fun (s : AtomSym RatLtLang)
          (p : CSP (AtomSym RatLtLang) ℕ × Constraint (AtomSym RatLtLang) ℕ) =>
          match s with
          | .falsum => false
          | .eq =>
            let u := p.2.scope.getD 0 0
            let w := p.2.scope.getD 1 0
            ratLtRankAt p.1.vars (ratLtFinalState p.1).2 u ==
              ratLtRankAt p.1.vars (ratLtFinalState p.1).2 w
          | .rel _ .lt =>
            let u := p.2.scope.getD 0 0
            let w := p.2.scope.getD 1 0
            decide (ratLtRankAt p.1.vars (ratLtFinalState p.1).2 u <
              ratLtRankAt p.1.vars (ratLtFinalState p.1).2 w))
        (fun s => by
          cases s with
          | falsum => exact ComputableInPolyTime.const false
          | eq => exact ComputableInPolyTime.beq hru hrw
          | rel _ r =>
            cases r
            have hlt : ComputableInPolyTime (fun q : ℕ × ℕ => decide (q.1 < q.2))
                (encPair encUnary encUnary) encBool := by fun_prop
            exact hlt.comp (hru.prod hrw))
      exact hfin.of_enc_eq fun p => rfl
    exact ComputableInPolyTime.allWithInput ComputableInPolyTime.id' hbody
  exact (CSP.computableInPolyTime_validArity enc atomArity).bool_and' hcheck_poly

private theorem ratLtDec_eq_true_iff (F : CSP (AtomSym RatLtLang) ℕ) :
    F ∈ StructureCSP RatLtLang ℚ ↔ ratLtDec F = true := by
  rw [mem_structureCSP_iff]
  simp only [ratLtDec, Bool.and_eq_true, CSP.validArity_eq_true_iff, List.all_eq_true]
  refine and_congr_right fun hWF => ⟨?_, ?_⟩
  · rintro ⟨σ, hσ⟩
    let S : Finset ℚ := F.vars.toFinset.image σ
    let ord (v : ℕ) : ℕ := (S.filter fun q => q < σ v).card
    have hord_lt : ∀ v ∈ F.vars, ord v < F.vars.length := by
      intro v hv
      have hmem : σ v ∈ S := Finset.mem_image_of_mem σ (List.mem_toFinset.mpr hv)
      have hss : S.filter (fun q => q < σ v) ⊂ S := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.filter_subset _ _, fun heq => ?_⟩
        have hmem' : σ v ∈ S.filter (fun q => q < σ v) := by rw [heq]; exact hmem
        exact lt_irrefl _ (Finset.mem_filter.mp hmem').2
      have h1 : ord v < S.card := Finset.card_lt_card hss
      have h2 : S.card ≤ F.vars.toFinset.card := Finset.card_image_le
      have h3 : F.vars.toFinset.card ≤ F.vars.length := List.toFinset_card_le F.vars
      omega
    have hinv : ∀ t : ℕ,
        (∀ i (hi : i < F.vars.length),
          (ratLtRelaxStep^[t] (F, ratLtInitRank F)).2[i]'((ratLtRelaxStep_iter_inv F t).2.1.symm ▸
            hi) ≤ ord F.vars[i]) ∧
        (∀ i j (hi : i < F.vars.length) (hj : j < F.vars.length), F.vars[i] = F.vars[j] →
          (ratLtRelaxStep^[t] (F, ratLtInitRank F)).2[i]'((ratLtRelaxStep_iter_inv F t).2.1.symm ▸
            hi) =
          (ratLtRelaxStep^[t] (F, ratLtInitRank F)).2[j]'((ratLtRelaxStep_iter_inv F t).2.1.symm ▸
            hj)) := by
      intro t
      induction t with
      | zero =>
        refine ⟨fun i hi => by simp [ratLtInitRank], fun i j hi hj _ => by simp [ratLtInitRank]⟩
      | succ t ih =>
        obtain ⟨hF1, hlen_t, _⟩ := ratLtRelaxStep_iter_inv F t
        rcases ih with ⟨hle_ord, hdup⟩
        refine ⟨?_, ?_⟩
        · intro i hi
          simp only [Function.iterate_succ_apply', ratLtRelaxStep, hF1, List.getElem_map,
            ratLtRelaxVar]
          refine (Nat.min_le_right _ _).trans ?_
          have hrk_le : ∀ w ∈ F.vars,
              ratLtRankAt F.vars (ratLtRelaxStep^[t] (F, ratLtInitRank F)).2 w ≤ ord w := by
            intro w hw
            have hidx_lt : F.vars.idxOf w < F.vars.length := List.idxOf_lt_length_iff.mpr hw
            dsimp only [ratLtRankAt]
            rw [List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (hlen_t.symm ▸ hidx_lt), Option.getD_some]
            have hget_eq : F.vars[F.vars.idxOf w] = w := List.getElem_idxOf hidx_lt
            simpa [hget_eq] using hle_ord (F.vars.idxOf w) hidx_lt
          have hfold_le : ∀ (l : List (Constraint (AtomSym RatLtLang) ℕ)) (acc : ℕ),
              (∀ c ∈ l, c ∈ F) → acc ≤ ord F.vars[i] →
              l.foldl (fun a c => max a (ratLtEdgeContrib F.vars
                (ratLtRelaxStep^[t] (F, ratLtInitRank F)).2 F.vars[i] c)) acc ≤ ord F.vars[i] := by
            intro l
            induction l with
            | nil => intro acc _ hacc; exact hacc
            | cons c l ih' =>
              intro acc hl hacc
              refine ih' _ (fun c' hc' => hl c' (List.mem_cons_of_mem c hc')) (max_le hacc ?_)
              have hcF := hl c List.mem_cons_self
              have hsat := hσ c hcF
              cases hr : c.rel with
              | falsum => exact False.elim ((constraintHolds_of_rel_falsum hr).mp hsat)
              | eq =>
                obtain ⟨hlen2, heq⟩ := (constraintHolds_of_rel_eq hr).mp hsat
                have h0 : 0 < c.scope.length := by omega
                have h1 : 1 < c.scope.length := by omega
                have hu_mem : c.scope.getD 0 0 ∈ F.vars := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0, Option.getD_some]
                  exact List.mem_flatMap.mpr ⟨c, hcF, List.getElem_mem h0⟩
                have hw_mem : c.scope.getD 1 0 ∈ F.vars := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some]
                  exact List.mem_flatMap.mpr ⟨c, hcF, List.getElem_mem h1⟩
                have hσuw : σ (c.scope.getD 0 0) = σ (c.scope.getD 1 0) := by
                  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0,
                    List.getElem?_eq_getElem h1] using heq
                simp only [ratLtEdgeContrib, hr]
                refine max_le ?_ ?_
                · split_ifs with h
                  · have heq_v : c.scope.getD 1 0 = F.vars[i] := beq_iff_eq.mp h
                    have : ord (c.scope.getD 0 0) = ord F.vars[i] := by
                      dsimp only [ord]; rw [hσuw, heq_v]
                    exact (hrk_le _ hu_mem).trans_eq this
                  · exact Nat.zero_le _
                · split_ifs with h
                  · have heq_v : c.scope.getD 0 0 = F.vars[i] := beq_iff_eq.mp h
                    have : ord (c.scope.getD 1 0) = ord F.vars[i] := by
                      dsimp only [ord]; rw [← hσuw, heq_v]
                    exact (hrk_le _ hw_mem).trans_eq this
                  · exact Nat.zero_le _
              | rel _ r =>
                cases r
                obtain ⟨hlen2, hrel⟩ := (constraintHolds_of_rel_rel hr).mp hsat
                have h0 : 0 < c.scope.length := by omega
                have h1 : 1 < c.scope.length := by omega
                have hu_mem : c.scope.getD 0 0 ∈ F.vars := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0, Option.getD_some]
                  exact List.mem_flatMap.mpr ⟨c, hcF, List.getElem_mem h0⟩
                change σ (c.scope[0]'h0) < σ (c.scope[1]'h1) at hrel
                have hσuw : σ (c.scope.getD 0 0) < σ (c.scope.getD 1 0) := by
                  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0,
                    List.getElem?_eq_getElem h1] using hrel
                simp only [ratLtEdgeContrib, hr]
                split_ifs with h
                · have heq_v : c.scope.getD 1 0 = F.vars[i] := beq_iff_eq.mp h
                  have hlt_val : σ (c.scope.getD 0 0) < σ F.vars[i] := by rwa [← heq_v]
                  have hss : S.filter (fun q => q < σ (c.scope.getD 0 0)) ⊂
                      S.filter (fun q => q < σ F.vars[i]) := by
                    rw [Finset.ssubset_iff_subset_ne]
                    refine ⟨fun q hq => ?_, fun heq => ?_⟩
                    · obtain ⟨hqS, hqlt⟩ := Finset.mem_filter.mp hq
                      exact Finset.mem_filter.mpr ⟨hqS, lt_trans hqlt hlt_val⟩
                    · have hu_in : σ (c.scope.getD 0 0) ∈ S.filter (fun q => q < σ F.vars[i]) :=
                        Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem σ
                          (List.mem_toFinset.mpr hu_mem), hlt_val⟩
                      rw [← heq] at hu_in
                      exact lt_irrefl _ (Finset.mem_filter.mp hu_in).2
                  have hlt_ord : ord (c.scope.getD 0 0) < ord F.vars[i] := Finset.card_lt_card hss
                  have hle_u := hrk_le _ hu_mem
                  omega
                · exact Nat.zero_le _
          exact hfold_le F _ (fun _ h => h) (hrk_le _ (List.getElem_mem hi))
        · intro i j hi hj hij
          simp only [Function.iterate_succ_apply', ratLtRelaxStep, hF1, List.getElem_map, hij]
    have hmon : ∀ t : ℕ, ∀ i (hi : i < F.vars.length),
        (ratLtRelaxStep^[t] (F, ratLtInitRank F)).2[i]'((ratLtRelaxStep_iter_inv F t).2.1.symm ▸
          hi) ≤
        (ratLtRelaxStep^[t + 1] (F, ratLtInitRank F)).2[i]'((ratLtRelaxStep_iter_inv F
          (t + 1)).2.1.symm ▸ hi) := by
      intro t i hi
      obtain ⟨hF1, hlen_t, hle_m⟩ := ratLtRelaxStep_iter_inv F t
      obtain ⟨_, hdup⟩ := hinv t
      simp only [Function.iterate_succ_apply', ratLtRelaxStep, hF1, List.getElem_map, ratLtRelaxVar]
      have huniq : (ratLtRelaxStep^[t] (F, ratLtInitRank F)).2[i]'(hlen_t.symm ▸ hi) =
          ratLtRankAt F.vars (ratLtRelaxStep^[t] (F, ratLtInitRank F)).2 F.vars[i] := by
        have hidx_lt : F.vars.idxOf F.vars[i] < F.vars.length :=
          List.idxOf_lt_length_iff.mpr (List.getElem_mem hi)
        dsimp only [ratLtRankAt]
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (hlen_t.symm ▸ hidx_lt), Option.getD_some]
        exact hdup i (F.vars.idxOf F.vars[i]) hi hidx_lt (List.getElem_idxOf hidx_lt).symm
      rw [huniq]
      have hfold_ge : ∀ (l : List (Constraint (AtomSym RatLtLang) ℕ)) (acc : ℕ),
          acc ≤ l.foldl (fun a c => max a (ratLtEdgeContrib F.vars
            (ratLtRelaxStep^[t] (F, ratLtInitRank F)).2 F.vars[i] c)) acc := by
        intro l; induction l with
        | nil => intro acc; exact le_rfl
        | cons _ l ih => intro acc; exact (le_max_left _ _).trans (ih _)
      have hcur_le : ratLtRankAt F.vars (ratLtRelaxStep^[t] (F, ratLtInitRank F)).2 F.vars[i] ≤
          F.vars.length := by
        rw [← huniq]; exact hle_m _ (List.getElem_mem _)
      exact le_min hcur_le (hfold_ge F _)
    have hfix : (ratLtRelaxStep^[F.vars.length * F.vars.length + 1] (F, ratLtInitRank F)).2 =
        (ratLtRelaxStep^[F.vars.length * F.vars.length] (F, ratLtInitRank F)).2 := by
      by_contra hne
      have hstrict : ∀ t ≤ F.vars.length * F.vars.length,
          (ratLtRelaxStep^[t] (F, ratLtInitRank F)).2 ≠
            (ratLtRelaxStep^[t + 1] (F, ratLtInitRank F)).2 := by
        intro t ht heq
        have hall : ∀ k, (ratLtRelaxStep^[t + k] (F, ratLtInitRank F)).2 =
            (ratLtRelaxStep^[t] (F, ratLtInitRank F)).2 := by
          intro k
          induction k with
          | zero => rfl
          | succ k ihk =>
            have hst : ratLtRelaxStep^[t + (k + 1)] (F, ratLtInitRank F) =
                ratLtRelaxStep (ratLtRelaxStep^[t + k] (F, ratLtInitRank F)) := by
              rw [← Nat.add_assoc, Function.iterate_succ_apply']
            have heq_st : ratLtRelaxStep^[t + 1] (F, ratLtInitRank F) =
                ratLtRelaxStep^[t] (F, ratLtInitRank F) :=
              Prod.ext ((ratLtRelaxStep_iter_inv F (t + 1)).1.trans
                (ratLtRelaxStep_iter_inv F t).1.symm) heq.symm
            have hstep_fix : ratLtRelaxStep (ratLtRelaxStep^[t] (F, ratLtInitRank F)) =
                ratLtRelaxStep^[t] (F, ratLtInitRank F) := by
              rwa [Function.iterate_succ_apply'] at heq_st
            have hcur : ratLtRelaxStep^[t + k] (F, ratLtInitRank F) =
                ratLtRelaxStep^[t] (F, ratLtInitRank F) :=
              Prod.ext ((ratLtRelaxStep_iter_inv F (t + k)).1.trans
                (ratLtRelaxStep_iter_inv F t).1.symm) ihk
            rw [hst, hcur, hstep_fix]
        have h1 := hall (F.vars.length * F.vars.length - t)
        have h2 := hall (F.vars.length * F.vars.length + 1 - t)
        rw [Nat.add_sub_cancel' ht] at h1
        rw [Nat.add_sub_cancel' (by omega)] at h2
        exact hne (h2.trans h1.symm)
      have hsum_ge : ∀ t ≤ F.vars.length * F.vars.length + 1,
          t ≤ (ratLtRelaxStep^[t] (F, ratLtInitRank F)).2.sum := by
        intro t ht
        induction t with
        | zero => simp [ratLtInitRank]
        | succ t iht =>
          have h1 := iht (by omega)
          have hlt := list_sum_lt_of_pointwise_le_and_lt
            ((ratLtRelaxStep_iter_inv F t).2.1.trans (ratLtRelaxStep_iter_inv F (t + 1)).2.1.symm)
            (fun i hi => hmon t i ((ratLtRelaxStep_iter_inv F t).2.1 ▸ hi))
            (hstrict t (by omega))
          omega
      have hbig := hsum_ge (F.vars.length * F.vars.length + 1) le_rfl
      have hbound : (ratLtRelaxStep^[F.vars.length * F.vars.length + 1] (F, ratLtInitRank F)).2.sum
          ≤ F.vars.length * F.vars.length := by
        have hlen := (ratLtRelaxStep_iter_inv F (F.vars.length * F.vars.length + 1)).2.1
        have hle := (ratLtRelaxStep_iter_inv F (F.vars.length * F.vars.length + 1)).2.2
        calc (ratLtRelaxStep^[F.vars.length * F.vars.length + 1] (F, ratLtInitRank F)).2.sum
            ≤ (ratLtRelaxStep^[F.vars.length * F.vars.length + 1] (F, ratLtInitRank F)).2.length *
                F.vars.length := list_sum_le_of_forall_le _ F.vars.length hle
          _ = F.vars.length * F.vars.length := by rw [hlen]
      omega
    intro c hcF
    have hsat := hσ c hcF
    let rk := (ratLtFinalState F).2
    change ratLtCheckConstraint F.vars rk c = true
    have hF_fin := (ratLtRelaxStep_iter_inv F (F.vars.length * F.vars.length)).1
    have hlen_fin := (ratLtRelaxStep_iter_inv F (F.vars.length * F.vars.length)).2.1
    have hord_fin := (hinv (F.vars.length * F.vars.length)).1
    have hfix_var : ∀ v ∈ F.vars, ratLtRelaxVar F rk v = ratLtRankAt F.vars rk v := by
      intro v hv
      have hidx_lt : F.vars.idxOf v < F.vars.length := List.idxOf_lt_length_iff.mpr hv
      have hget : (ratLtRelaxStep^[F.vars.length * F.vars.length + 1]
          (F, ratLtInitRank F)).2[F.vars.idxOf v]? = rk[F.vars.idxOf v]? :=
        congrArg (·[F.vars.idxOf v]?) hfix
      rw [Function.iterate_succ_apply'] at hget
      simp only [ratLtRelaxStep, hF_fin, List.getElem?_map,
        List.getElem?_eq_getElem hidx_lt, List.getElem_idxOf hidx_lt, Option.map_some] at hget
      dsimp only [ratLtRankAt]
      rw [List.getD_eq_getElem?_getD, ← hget]
      rfl
    have hcontrib_le : ∀ v ∈ F.vars, ∀ c' ∈ F,
        min F.vars.length (ratLtEdgeContrib F.vars rk v c') ≤ ratLtRankAt F.vars rk v := by
      intro v hv c' hc'
      rw [← hfix_var v hv]
      dsimp only [ratLtRelaxVar]
      have hfold_mem : ∀ (l : List (Constraint (AtomSym RatLtLang) ℕ)) (acc : ℕ),
          c' ∈ l → ratLtEdgeContrib F.vars rk v c' ≤
            l.foldl (fun a d => max a (ratLtEdgeContrib F.vars rk v d)) acc := by
        intro l
        induction l with
        | nil => intro _ h; exact nomatch h
        | cons d l ih =>
          intro acc hmem
          rcases List.mem_cons.mp hmem with rfl | hmem'
          · have hge : ∀ (l' : List (Constraint (AtomSym RatLtLang) ℕ)) (a : ℕ),
                a ≤ l'.foldl (fun b e => max b (ratLtEdgeContrib F.vars rk v e)) a := by
              intro l'; induction l' with
              | nil => intro a; exact le_rfl
              | cons _ l' ihl => intro a; exact (le_max_left _ _).trans (ihl _)
            exact (le_max_right _ _).trans (hge l _)
          · exact ih _ hmem'
      exact min_le_min_left _ (hfold_mem F _ hc')
    have hrk_lt_m : ∀ v ∈ F.vars, ratLtRankAt F.vars rk v < F.vars.length := by
      intro v hv
      have hidx_lt : F.vars.idxOf v < F.vars.length := List.idxOf_lt_length_iff.mpr hv
      dsimp only [ratLtRankAt]
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (hlen_fin.symm ▸ hidx_lt), Option.getD_some]
      have h1 := hord_fin (F.vars.idxOf v) hidx_lt
      rw [List.getElem_idxOf hidx_lt] at h1
      exact lt_of_le_of_lt h1 (hord_lt v hv)
    cases hr : c.rel with
    | falsum => exact False.elim ((constraintHolds_of_rel_falsum hr).mp hsat)
    | eq =>
      obtain ⟨hlen2, _⟩ := (constraintHolds_of_rel_eq hr).mp hsat
      have h0 : 0 < c.scope.length := by omega
      have h1 : 1 < c.scope.length := by omega
      have hu_mem : c.scope.getD 0 0 ∈ F.vars := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0, Option.getD_some]
        exact List.mem_flatMap.mpr ⟨c, hcF, List.getElem_mem h0⟩
      have hw_mem : c.scope.getD 1 0 ∈ F.vars := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some]
        exact List.mem_flatMap.mpr ⟨c, hcF, List.getElem_mem h1⟩
      have hle1 : ratLtRankAt F.vars rk (c.scope.getD 0 0) ≤
          ratLtRankAt F.vars rk (c.scope.getD 1 0) := by
        have hc1 := hcontrib_le (c.scope.getD 1 0) hw_mem c hcF
        simp only [ratLtEdgeContrib, hr, beq_self_eq_true, ↓reduceIte] at hc1
        have hlt1 := hrk_lt_m (c.scope.getD 0 0) hu_mem
        have : min F.vars.length (ratLtRankAt F.vars rk (c.scope.getD 0 0)) ≤
            ratLtRankAt F.vars rk (c.scope.getD 1 0) :=
          (min_le_min_left _ (le_max_left _ _)).trans hc1
        rw [min_eq_right hlt1.le] at this
        exact this
      have hle2 : ratLtRankAt F.vars rk (c.scope.getD 1 0) ≤
          ratLtRankAt F.vars rk (c.scope.getD 0 0) := by
        have hc2 := hcontrib_le (c.scope.getD 0 0) hu_mem c hcF
        simp only [ratLtEdgeContrib, hr, beq_self_eq_true, ↓reduceIte] at hc2
        have hlt2 := hrk_lt_m (c.scope.getD 1 0) hw_mem
        have : min F.vars.length (ratLtRankAt F.vars rk (c.scope.getD 1 0)) ≤
            ratLtRankAt F.vars rk (c.scope.getD 0 0) :=
          (min_le_min_left _ (le_max_right _ _)).trans hc2
        rw [min_eq_right hlt2.le] at this
        exact this
      simp only [ratLtCheckConstraint, hr, beq_iff_eq]
      exact le_antisymm hle1 hle2
    | rel _ r =>
      cases r
      obtain ⟨hlen2, _⟩ := (constraintHolds_of_rel_rel hr).mp hsat
      have h0 : 0 < c.scope.length := by omega
      have h1 : 1 < c.scope.length := by omega
      have hu_mem : c.scope.getD 0 0 ∈ F.vars := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0, Option.getD_some]
        exact List.mem_flatMap.mpr ⟨c, hcF, List.getElem_mem h0⟩
      have hw_mem : c.scope.getD 1 0 ∈ F.vars := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some]
        exact List.mem_flatMap.mpr ⟨c, hcF, List.getElem_mem h1⟩
      have hc1 := hcontrib_le (c.scope.getD 1 0) hw_mem c hcF
      simp only [ratLtEdgeContrib, hr, beq_self_eq_true, ↓reduceIte] at hc1
      have hlt_u := hrk_lt_m (c.scope.getD 0 0) hu_mem
      rw [min_eq_right (Nat.succ_le_of_lt hlt_u)] at hc1
      simp only [ratLtCheckConstraint, hr, decide_eq_true_eq]
      omega
  · intro hall
    refine ⟨fun v => (ratLtRankAt F.vars (ratLtFinalState F).2 v : ℚ), fun c hcF => ?_⟩
    have hck := hall c hcF
    have hlen := hWF c hcF
    cases hr : c.rel with
    | falsum => simp [ratLtCheckConstraint, hr] at hck
    | eq =>
      have hlen2 : c.scope.length = 2 := by simpa [hr] using hlen
      have h0 : 0 < c.scope.length := by omega
      have h1 : 1 < c.scope.length := by omega
      simp only [ratLtCheckConstraint, hr, beq_iff_eq] at hck
      rw [constraintHolds_of_rel_eq hr]
      refine ⟨hlen2, ?_⟩
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0,
        List.getElem?_eq_getElem h1] using congrArg (Nat.cast (R := ℚ)) hck
    | rel _ r =>
      cases r
      have hlen2 : c.scope.length = 2 := by
        rw [hr] at hlen
        exact hlen.trans (atomArity_rel (L := RatLtLang) 2 RatLtRel.lt)
      have h0 : 0 < c.scope.length := by omega
      have h1 : 1 < c.scope.length := by omega
      simp only [ratLtCheckConstraint, hr, decide_eq_true_eq] at hck
      rw [constraintHolds_of_rel_rel hr]
      refine ⟨hlen2, ?_⟩
      change (ratLtRankAt F.vars (ratLtFinalState F).2 (c.scope[0]'h0) : ℚ) <
        (ratLtRankAt F.vars (ratLtFinalState F).2 (c.scope[1]'h1) : ℚ)
      rw [Nat.cast_lt]
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0,
        List.getElem?_eq_getElem h1] using hck

/-- **Unconditional tractability of `CSP(ℚ; <)`.** The constraint satisfaction problem of
$(\mathbb{Q}; <)$ lies in `Cslib.Complexity.P`, proved by a capped Bellman–Ford rank fixed-point
iteration on standard Lean axioms. -/
theorem structureCSP_ratLt_mem_P (enc : AtomSym RatLtLang ↪ List Bool) :
    StructureCSP RatLtLang ℚ ∈ P (encCSP enc encNat) :=
  ⟨ratLtDec, computableInPolyTime_ratLtDec enc, ratLtDec_eq_true_iff⟩

end PaperLib.CSP
