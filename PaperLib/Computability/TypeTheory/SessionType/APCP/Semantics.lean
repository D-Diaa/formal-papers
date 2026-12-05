/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.TypeTheory.SessionType.APCP.Subst

/-!
# Structural Congruence, Reduction, Liveness, and Lazy Semantics in APCP

This module formalizes the operational semantics of Asynchronous Priority-based Classical
Processes (APCP) unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`): structural congruence (`APCP.StructCong`, mutual with `APCP.StructCongBranches`),
communication-action guardedness (`APCP.Proc.hasComm`), standard and `k`-step reduction
(`APCP.Step`, `APCP.MultiStep`, `APCP.StepN`), process liveness (`APCP.IsLive`), labeled
reduction (`APCP.StepLabel`, `APCP.LabeledStep`), the bound forwarded continuation predicate
(`APCP.HasBoundContLink`, `APCP.BoundFwdCont`), and the lazy forwarded semantics
(`APCP.LazyArrow`, `APCP.LazyStepAnn`, `APCP.LazyStep`, `APCP.LazyMultiStep`,
`APCP.LazyPlusStep`), together with non-vacuity and separation witnesses.

## Main definitions

* `APCP.StructCong`, `APCP.StructCongBranches`: structural congruence `≡` on APCP processes and
  pointwise structural congruence on branch lists.
* `APCP.Proc.hasComm`: boolean predicate detecting whether a process contains any communication
  prefix (`output`, `input`, `select`, or `branch`).
* `APCP.Step`, `APCP.MultiStep`, `APCP.StepN`: single-step standard reduction `⟶`,
  reflexive-transitive closure `⟶*`, and `k`-step indexed reduction `⟶^k`.
* `APCP.EvalCtx.NoRecDef`: predicate asserting that an evaluation context contains no enclosing
  recursion binder.
* `APCP.IsLive`: process liveness `live(P)`.
* `APCP.StepLabel`, `APCP.StepLabel.hasSubject`, `APCP.LabeledStep`: transition labels `α`,
  subject-channel predicate, and labeled reduction `⟶_α`.
* `APCP.HasBoundContLink`, `APCP.BoundFwdCont`: link relation and bound forwarded continuation
  predicate `bcont_{x,y}(P)`.
* `APCP.LazyArrow`, `APCP.LazyStepAnn`, `APCP.LazyStep`, `APCP.LazyMultiStep`,
  `APCP.LazyPlusStep`: arrow annotations and lazy forwarded reduction relations `⟶L^S`, `⟶L`,
  `⟶L*`, and `⟶L+`.

## Main results

* `APCP.StructCongBranches.refl`, `APCP.StructCongBranches.symm`,
  `APCP.StructCongBranches.trans`, `APCP.StructCong.equivalence`, `APCP.StructCong.fill`,
  `APCP.StructCong.recUnfold_eq`, `APCP.StructCong.hasComm_eq`: equivalence, evaluation-context
  congruence, recursion unfolding, and `hasComm`-invariance of structural congruence.
* `APCP.Step.evalCtx`, `APCP.stepN_to_multiStep`: context closure and multi-step embedding for
  standard reduction.
* `APCP.IsLive.of_structCong`, `APCP.IsLive.res`, `APCP.IsLive.par`, `APCP.Step.isLive`:
  congruence invariance, context preservation, and reducibility-implies-liveness.
* `APCP.LabeledStep.evalCtx`, `APCP.step_iff_exists_labeledStep`: context closure and exact
  equivalence between standard and labeled reduction.
* `APCP.boundFwdCont_symm`, `APCP.boundFwdCont_of_structCong`: symmetry and structural
  congruence invariance of `BoundFwdCont`.
* `APCP.LazyStepAnn.evalCtx`, `APCP.LazyStep.evalCtx_dot`, `APCP.LazyStep.struct`,
  `APCP.lazyPlusStep_to_lazyMultiStep`: context closure, structural congruence invariance, and
  transitive embedding for lazy forwarded reduction.
* `APCP.exists_step_nontrivial`, `APCP.exists_lazyStep_dot_nontrivial`,
  `APCP.exists_lazyStep_fwdPair_nontrivial`, `APCP.exists_not_lazyStepAnn_dot_of_step`:
  non-vacuity and separation witnesses for standard and lazy reduction.

## References

* [O. Dardha and S. J. Gay, *A New Linear Logic for Deadlock-Free Session-Typed
  Processes*][dardha-gay-2018] (2018), FoSSaCS 2018, Lecture Notes in Computer Science, Springer,
  pp. 91--109, doi:10.1007/978-3-319-89366-2_5.
* [H. DeYoung, L. Caires, F. Pfenning, and B. Toninho, *Cut Reduction in Linear Logic as
  Asynchronous Session-Typed Communication*][deyoung-caires-pfenning-toninho-2012] (2012),
  CSL 2012, LIPIcs 16, pp. 228--242, doi:10.4230/LIPIcs.CSL.2012.228.
* [B. van den Heuvel and J. A. Pérez, *Deadlock Freedom for Asynchronous and Cyclic Process
  Networks*][heuvel-perez-2021] (2021), EPTCS 347, pp. 38--56, doi:10.4204/EPTCS.347.3.
* [P. Wadler, *Propositions As Sessions*][wadler-2012] (2012), ICFP '12, ACM, pp. 273--286,
  doi:10.1145/2364527.2364568.

## Tags

APCP, session types, linear logic, operational semantics, structural congruence, liveness,
lazy semantics
-/

public section

namespace APCP

open PaperLib.APCP (AlphaEq AlphaEqBranches freshName freshName_notMem)

universe u v w

section StructuralCongruence

mutual
  /-- Structural congruence `P ≡ Q` on APCP process terms. -/
  inductive StructCong {Name : Type u} {Label : Type v} {RecVar : Type w}
      [DecidableEq Name] [Infinite Name] [DecidableEq RecVar] :
      Proc Name Label RecVar → Proc Name Label RecVar → Prop
    | refl (P : Proc Name Label RecVar) : StructCong P P
    | symm {P Q : Proc Name Label RecVar} (h : StructCong P Q) : StructCong Q P
    | trans {P Q R : Proc Name Label RecVar} (h₁ : StructCong P Q) (h₂ : StructCong Q R) :
        StructCong P R
    | congInput (x y z : Name) {P P' : Proc Name Label RecVar} (h : StructCong P P') :
        StructCong (.input x y z P) (.input x y z P')
    | congBranch (x z : Name) {bs bs' : List (Label × Proc Name Label RecVar)}
        (h : StructCongBranches bs bs') :
        StructCong (.branch x z bs) (.branch x z bs')
    | congRes (fwdEn : Bool) (x y : Name) {P P' : Proc Name Label RecVar} (h : StructCong P P') :
        StructCong (.res fwdEn x y P) (.res fwdEn x y P')
    | congPar {P P' Q Q' : Proc Name Label RecVar} (hP : StructCong P P')
        (hQ : StructCong Q Q') : StructCong (.par P Q) (.par P' Q')
    | congRecDef (X : RecVar) (zs : List Name) {P P' : Proc Name Label RecVar}
        (h : StructCong P P') : StructCong (.recDef X zs P) (.recDef X zs P')
    | alpha {P P' : Proc Name Label RecVar} (h : AlphaEq P P') : StructCong P P'
    | fwdSymm (x y : Name) : StructCong (.fwd x y) (.fwd y x)
    | resFwdNil (fwdEn : Bool) (x y : Name) :
        StructCong (.res fwdEn x y (.fwd x y)) .nil
    | parComm (P Q : Proc Name Label RecVar) : StructCong (.par P Q) (.par Q P)
    | parNil (P : Proc Name Label RecVar) : StructCong (.par P .nil) P
    | parAssoc (P Q R : Proc Name Label RecVar) :
        StructCong (.par P (.par Q R)) (.par (.par P Q) R)
    | scopeExt (fwdEn : Bool) (x y : Name) (P Q : Proc Name Label RecVar)
        (hx : x ∉ P.fn) (hy : y ∉ P.fn) :
        StructCong (.par P (.res fwdEn x y Q)) (.res fwdEn x y (.par P Q))
    | resNil (fwdEn : Bool) (x y : Name) : StructCong (.res fwdEn x y .nil) .nil
    | resComm (f₁ f₂ : Bool) (x y z w : Name) (P : Proc Name Label RecVar)
        (hxz : x ≠ z) (hxw : x ≠ w) (hyz : y ≠ z) (hyw : y ≠ w) :
        StructCong (.res f₁ x y (.res f₂ z w P)) (.res f₂ z w (.res f₁ x y P))
    | resSwap (fwdEn : Bool) (x y : Name) (P : Proc Name Label RecVar) :
        StructCong (.res fwdEn x y P) (.res fwdEn y x P)
    | recUnfold (X : RecVar) (zs : List Name) (P : Proc Name Label RecVar) :
        StructCong (.recDef X zs P) (PaperLib.APCP.Proc.unfoldRec P X zs P)

  /-- Pointwise structural congruence on branching continuation lists. -/
  inductive StructCongBranches {Name : Type u} {Label : Type v} {RecVar : Type w}
      [DecidableEq Name] [Infinite Name] [DecidableEq RecVar] :
      List (Label × Proc Name Label RecVar) → List (Label × Proc Name Label RecVar) → Prop
    | nil : StructCongBranches [] []
    | cons {ℓ : Label} {P P' : Proc Name Label RecVar}
        {bs bs' : List (Label × Proc Name Label RecVar)}
        (hP : StructCong P P') (hbs : StructCongBranches bs bs') :
        StructCongBranches ((ℓ, P) :: bs) ((ℓ, P') :: bs')
end

section HasComm

variable {Name : Type u} {Label : Type v} {RecVar : Type w}

/-- Boolean predicate checking whether a process contains any communication constructor
(`output`, `input`, `select`, or `branch`). -/
@[expose] def Proc.hasComm : Proc Name Label RecVar → Bool
  | .output _ _ _ => true
  | .input _ _ _ _ => true
  | .select _ _ _ => true
  | .branch _ _ _ => true
  | .res _ _ _ P => P.hasComm
  | .par P Q => P.hasComm || Q.hasComm
  | .nil => false
  | .fwd _ _ => false
  | .recDef _ _ P => P.hasComm
  | .recCall _ _ => false

@[simp] theorem Proc.hasComm_output (x y z : Name) :
    (Proc.output x y z : Proc Name Label RecVar).hasComm = true := by rw [Proc.hasComm]

@[simp] theorem Proc.hasComm_input (x y z : Name) (P : Proc Name Label RecVar) :
    (Proc.input x y z P).hasComm = true := by rw [Proc.hasComm]

@[simp] theorem Proc.hasComm_select (x z : Name) (l : Label) :
    (Proc.select x z l : Proc Name Label RecVar).hasComm = true := by rw [Proc.hasComm]

@[simp] theorem Proc.hasComm_branch (x z : Name) (bs : List (Label × Proc Name Label RecVar)) :
    (Proc.branch x z bs).hasComm = true := by rw [Proc.hasComm]

@[simp] theorem Proc.hasComm_res (fwdEn : Bool) (x y : Name) (P : Proc Name Label RecVar) :
    (Proc.res fwdEn x y P).hasComm = P.hasComm := by rw [Proc.hasComm]

@[simp] theorem Proc.hasComm_par (P Q : Proc Name Label RecVar) :
    (Proc.par P Q).hasComm = (P.hasComm || Q.hasComm) := by rw [Proc.hasComm]

@[simp] theorem Proc.hasComm_nil :
    (Proc.nil : Proc Name Label RecVar).hasComm = false := by rw [Proc.hasComm]

@[simp] theorem Proc.hasComm_fwd (x y : Name) :
    (Proc.fwd x y : Proc Name Label RecVar).hasComm = false := by rw [Proc.hasComm]

@[simp] theorem Proc.hasComm_recDef (X : RecVar) (zs : List Name) (P : Proc Name Label RecVar) :
    (Proc.recDef X zs P).hasComm = P.hasComm := by rw [Proc.hasComm]

@[simp] theorem Proc.hasComm_recCall (X : RecVar) (args : List Name) :
    (Proc.recCall X args : Proc Name Label RecVar).hasComm = false := by rw [Proc.hasComm]

/-- Definitional unfolding of `Proc.hasComm`. -/
theorem Proc.hasComm_def (P : Proc Name Label RecVar) :
    P.hasComm = match P with
      | .output _ _ _ => true
      | .input _ _ _ _ => true
      | .select _ _ _ => true
      | .branch _ _ _ => true
      | .res _ _ _ P => P.hasComm
      | .par P Q => P.hasComm || Q.hasComm
      | .nil => false
      | .fwd _ _ => false
      | .recDef _ _ P => P.hasComm
      | .recCall _ _ => false := by
  cases P <;> simp

private lemma hasComm_permName (π : Equiv.Perm Name) (P : Proc Name Label RecVar) :
    (P.permName π).hasComm = P.hasComm := by
  induction P using Proc.recOnStrong with
  | res _ _ _ _ ih | recDef _ _ _ ih => simp [ih]
  | par _ _ ihP ihQ => simp [ihP, ihQ]
  | _ => simp

private lemma hasComm_alphaEq [DecidableEq Name] [Infinite Name]
    {P Q : Proc Name Label RecVar} (h : AlphaEq P Q) :
    P.hasComm = Q.hasComm := by
  induction P using Proc.size_rec generalizing Q with
  | step P ih =>
    cases h with
    | output _ _ _ | select _ _ _ | nil | fwd _ _ | recCall _ _ => rfl
    | input _ _ _ => simp
    | branch _ _ => simp
    | res L _ hb =>
      obtain ⟨v, hv⟩ := Infinite.exists_notMem_finset L
      obtain ⟨w, hw⟩ := Infinite.exists_notMem_finset (insert v L)
      simp only [Finset.mem_insert, not_or] at hw
      have hstep := ih _ (by simp) (hb v hv w hw.2 (Ne.symm hw.1))
      simpa [hasComm_permName] using hstep
    | par hP hQ =>
      simp only [Proc.hasComm_par]
      rw [ih _ (by simp only [Proc.size_par]; omega) hP,
        ih _ (by simp only [Proc.size_par]; omega) hQ]
    | recDef _ _ hP =>
      simp only [Proc.hasComm_recDef]
      exact ih _ (by simp) hP

private lemma hasComm_res_pair_perm [DecidableEq Name]
    (Q : Proc Name Label RecVar) (x x' y y' : Name) :
    (if y = x then Q.permName (Equiv.swap x x')
      else (Q.permName (Equiv.swap x x')).permName (Equiv.swap y y')).hasComm = Q.hasComm := by
  split_ifs <;> simp [hasComm_permName]

private lemma size_res_pair_perm [DecidableEq Name]
    (Q : Proc Name Label RecVar) (x x' y y' : Name) :
    (if y = x then Q.permName (Equiv.swap x x')
      else (Q.permName (Equiv.swap x x')).permName (Equiv.swap y y')).size = Q.size := by
  split_ifs <;> simp [Proc.size_permName]

private lemma hasComm_substSim [DecidableEq Name] [Infinite Name]
    (σ : Name → Name) (P : Proc Name Label RecVar) :
    (PaperLib.APCP.Proc.substSim σ P).hasComm = P.hasComm := by
  induction P using Proc.size_rec generalizing σ with
  | step P ih =>
    cases P with
    | output _ _ _ | select _ _ _ | nil | fwd _ _ | recCall _ _ => simp
    | par P₁ P₂ =>
      simp only [PaperLib.APCP.Proc.substSim_par, Proc.hasComm_par]
      rw [ih P₁ (by simp only [Proc.size_par]; omega),
        ih P₂ (by simp only [Proc.size_par]; omega)]
    | recDef _ _ Q =>
      simp only [PaperLib.APCP.Proc.substSim_recDef, Proc.hasComm_recDef]
      exact ih Q (by simp) _
    | input _ _ _ _ | branch _ _ _ =>
      rw [PaperLib.APCP.Proc.substSim_def]; dsimp only; split_ifs <;> simp
    | res fwdEn x y Q =>
      rw [PaperLib.APCP.Proc.substSim_def]; dsimp only
      by_cases hcap : x ∈ ((Q.fn.erase x).erase y).image σ ∨
          y ∈ ((Q.fn.erase x).erase y).image σ
      · rw [ite_eq_left hcap]; simp only [Proc.hasComm_res]
        set imgFree := ((Q.fn.erase x).erase y).image σ
        set x' := if x ∈ imgFree then freshName (Q.fn ∪ imgFree ∪ {x, y}) else x
        set y' := if y = x then x'
          else if y ∈ imgFree then freshName (Q.fn ∪ imgFree ∪ {x, y, x'}) else y
        have hsz : (if y = x then Q.permName (Equiv.swap x x')
            else (Q.permName (Equiv.swap x x')).permName (Equiv.swap y y')).size <
            (Proc.res fwdEn x y Q).size := by
          rw [size_res_pair_perm]; simp only [Proc.size_res]; omega
        exact (ih _ hsz _).trans (hasComm_res_pair_perm Q x x' y y')
      · rw [ite_eq_right hcap]; simp only [Proc.hasComm_res]
        exact ih Q (by simp) _

private lemma hasComm_unfoldRec_iff [DecidableEq Name] [Infinite Name] [DecidableEq RecVar]
    {P body : Proc Name Label RecVar} {X : RecVar}
    {params : List Name} (hB : body.hasComm = P.hasComm) :
    (PaperLib.APCP.Proc.unfoldRec P X params body).hasComm = P.hasComm := by
  suffices h : ∀ (Q : Proc Name Label RecVar),
      (Q.hasComm = true → (PaperLib.APCP.Proc.unfoldRec Q X params body).hasComm = true) ∧
      (Q.hasComm = false → body.hasComm = false →
        (PaperLib.APCP.Proc.unfoldRec Q X params body).hasComm = false) by
    cases hP : P.hasComm
    · exact (h P).2 hP (hB.trans hP)
    · exact (h P).1 hP
  intro Q
  induction Q using Proc.size_rec with
  | step Q ih =>
    cases Q with
    | output _ _ _ | select _ _ _ | nil | fwd _ _ => simp
    | input _ _ _ _ | branch _ _ _ =>
      rw [PaperLib.APCP.Proc.unfoldRec_def]; dsimp only; split_ifs <;> simp
    | par Q₁ Q₂ =>
      simp only [Proc.hasComm_par, PaperLib.APCP.Proc.unfoldRec_par,
        Bool.or_eq_true, Bool.or_eq_false_iff]
      refine ⟨?_, fun ⟨h1, h2⟩ hB0 ↦
        ⟨(ih Q₁ (by simp only [Proc.size_par]; omega)).2 h1 hB0,
         (ih Q₂ (by simp only [Proc.size_par]; omega)).2 h2 hB0⟩⟩
      rintro (h1 | h2)
      · exact Or.inl ((ih Q₁ (by simp only [Proc.size_par]; omega)).1 h1)
      · exact Or.inr ((ih Q₂ (by simp only [Proc.size_par]; omega)).1 h2)
    | recDef Y _ R =>
      simp only [Proc.hasComm_recDef, PaperLib.APCP.Proc.unfoldRec_recDef]
      refine ⟨fun hR ↦ ?_, fun hR hB0 ↦ ?_⟩
      · by_cases hYX : Y = X
        · rw [ite_eq_left hYX]; exact hR
        · rw [ite_eq_right hYX]; exact (ih R (by simp)).1 hR
      · by_cases hYX : Y = X
        · rw [ite_eq_left hYX]; exact hR
        · rw [ite_eq_right hYX]; exact (ih R (by simp)).2 hR hB0
    | recCall Y args =>
      simp only [Proc.hasComm_recCall, PaperLib.APCP.Proc.unfoldRec_recCall]
      refine ⟨fun h ↦ Bool.false_ne_true h |>.elim, fun _ hB0 ↦ ?_⟩
      by_cases hcond : Y = X ∧ args.length = params.length
      · rw [ite_eq_left hcond]
        simp only [Proc.hasComm_recDef, PaperLib.APCP.Proc.substNames_def,
          hasComm_substSim, hB0]
      · rw [ite_eq_right hcond]; simp
    | res fwdEn x y R =>
      simp only [Proc.hasComm_res]
      rw [PaperLib.APCP.Proc.unfoldRec_def]; dsimp only
      set extraFree := body.fn \ params.toFinset
      by_cases hcap : x ∈ extraFree ∨ y ∈ extraFree
      · rw [ite_eq_left hcap]; simp only [Proc.hasComm_res]
        set x' := if x ∈ extraFree then freshName (R.fn ∪ extraFree ∪ {x, y}) else x
        set y' := if y = x then x'
          else if y ∈ extraFree then freshName (R.fn ∪ extraFree ∪ {x, y, x'}) else y
        have hsz : (if y = x then R.permName (Equiv.swap x x')
            else (R.permName (Equiv.swap x x')).permName (Equiv.swap y y')).size <
            (Proc.res fwdEn x y R).size := by
          rw [size_res_pair_perm]; simp only [Proc.size_res]; omega
        rw [← hasComm_res_pair_perm R x x' y y']
        exact ih _ hsz
      · rw [ite_eq_right hcap]; simp only [Proc.hasComm_res]
        exact ih R (by simp)

end HasComm

variable {Name : Type u} {Label : Type v} {RecVar : Type w}
variable [DecidableEq Name] [Infinite Name] [DecidableEq RecVar]

/-- Reflexivity of pointwise structural congruence on branch lists. -/
@[refl] theorem StructCongBranches.refl (bs : List (Label × Proc Name Label RecVar)) :
    StructCongBranches bs bs := by
  induction bs with
  | nil => exact .nil
  | cons p bs ih => exact .cons (.refl p.2) ih

/-- Symmetry of pointwise structural congruence on branch lists. -/
@[symm] theorem StructCongBranches.symm {bs₁ bs₂ : List (Label × Proc Name Label RecVar)}
    (h : StructCongBranches bs₁ bs₂) : StructCongBranches bs₂ bs₁ := by
  cases h with
  | nil => exact .nil
  | cons hP hbs => exact .cons (.symm hP) (symm hbs)

/-- Transitivity of pointwise structural congruence on branch lists. -/
@[trans] theorem StructCongBranches.trans {bs₁ bs₂ bs₃ : List (Label × Proc Name Label RecVar)}
    (h₁₂ : StructCongBranches bs₁ bs₂) (h₂₃ : StructCongBranches bs₂ bs₃) :
    StructCongBranches bs₁ bs₃ :=
  match h₁₂, h₂₃ with
  | .nil, .nil => .nil
  | .cons hP hbs, .cons hP' hbs' => .cons (.trans hP hP') (trans hbs hbs')

/-- Structural congruence is an equivalence relation on `Proc`. -/
theorem StructCong.equivalence :
    Equivalence (StructCong (Name := Name) (Label := Label) (RecVar := RecVar)) where
  refl := StructCong.refl
  symm := StructCong.symm
  trans := StructCong.trans

/-- Structural congruence is preserved under plugging into any evaluation context `E`. -/
theorem StructCong.fill (E : EvalCtx Name Label RecVar) {P P' : Proc Name Label RecVar}
    (h : StructCong P P') : StructCong (E.fill P) (E.fill P') := by
  induction E with
  | hole => rw [EvalCtx.fill_hole, EvalCtx.fill_hole]; exact h
  | par _ Q ih => rw [EvalCtx.fill_par, EvalCtx.fill_par]; exact .congPar ih (.refl Q)
  | res fwdEn x y _ ih => rw [EvalCtx.fill_res, EvalCtx.fill_res]; exact .congRes fwdEn x y ih
  | recDef X zs _ ih => rw [EvalCtx.fill_recDef, EvalCtx.fill_recDef]; exact .congRecDef X zs ih

/-- Recursion unfolding structural congruence
`μX(z̃). P ≡ PaperLib.APCP.Proc.unfoldRec P X z̃ P`. -/
theorem StructCong.recUnfold_eq (X : RecVar) (zs : List Name) (P : Proc Name Label RecVar) :
    StructCong (.recDef X zs P) (PaperLib.APCP.Proc.unfoldRec P X zs P) :=
  .recUnfold X zs P

/-- Structural congruence preserves `Proc.hasComm`. -/
theorem StructCong.hasComm_eq {P Q : Proc Name Label RecVar} (h : StructCong P Q) :
    P.hasComm = Q.hasComm := by
  refine StructCong.rec
    (motive_1 := fun P Q _ ↦ P.hasComm = Q.hasComm)
    (motive_2 := fun _ _ _ ↦ True)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro _; rfl
  · intro _ _ _ ih; exact ih.symm
  · intro _ _ _ _ _ ih₁ ih₂; exact ih₁.trans ih₂
  · intro _ _ _ _ _ _ _; simp
  · intro _ _ _ _ _ _; simp
  · intro _ _ _ _ _ _ ih; simp [ih]
  · intro _ _ _ _ _ _ ihP ihQ; simp [ihP, ihQ]
  · intro _ _ _ _ _ ih; simp [ih]
  · intro _ _ hα; exact hasComm_alphaEq hα
  · intro _ _; simp
  · intro _ _ _; simp
  · intro P' Q'; simp [Bool.or_comm]
  · intro P'; simp
  · intro P' Q' R'; simp [Bool.or_assoc]
  · intro _ _ _ P' Q' _ _; simp
  · intro _ _ _; simp
  · intro _ _ _ _ _ _ P' _ _ _ _; simp
  · intro _ _ _ P'; simp
  · intro X zs P'
    simp only [Proc.hasComm_recDef]
    exact (hasComm_unfoldRec_iff (P := P') (body := P') rfl).symm
  · trivial
  · intro _ _ _ _ _ _ _ _; trivial

end StructuralCongruence

section StandardReduction

variable {Name : Type u} {Label : Type v} {RecVar : Type w}

/-- Single-step standard reduction `P ⟶ Q` on APCP processes. -/
inductive Step {Name : Type u} {Label : Type v} {RecVar : Type w}
    [DecidableEq Name] [Infinite Name] [DecidableEq RecVar] :
    Proc Name Label RecVar → Proc Name Label RecVar → Prop
  | fwdId (fwdEn : Bool) (x y z : Name) (P : Proc Name Label RecVar)
      (hzx : z ≠ x) (hyx : y ≠ x) :
      Step (.res fwdEn y z (.par (.fwd x y) P)) (PaperLib.APCP.Proc.substName x z P)
  | tensorParr (fwdEn : Bool) (x y a b v z : Name) (P : Proc Name Label RecVar) :
      Step (.res fwdEn x y (.par (.output x a b) (.input y v z P)))
        (PaperLib.APCP.Proc.substNames [a, b] [v, z] P)
  | oplusBranch (fwdEn : Bool) (x y b z : Name) (j : Label) (Pⱼ : Proc Name Label RecVar)
      (bs : List (Label × Proc Name Label RecVar)) (hj : (j, Pⱼ) ∈ bs) :
      Step (.res fwdEn x y (.par (.select x b j) (.branch y z bs)))
        (PaperLib.APCP.Proc.substName b z Pⱼ)
  | struct {P P' Q' Q : Proc Name Label RecVar}
      (hP : StructCong P P') (hStep : Step P' Q') (hQ : StructCong Q' Q) :
      Step P Q
  | res (fwdEn : Bool) (x y : Name) {P Q : Proc Name Label RecVar} (h : Step P Q) :
      Step (.res fwdEn x y P) (.res fwdEn x y Q)
  | par {P Q : Proc Name Label RecVar} (R : Proc Name Label RecVar) (h : Step P Q) :
      Step (.par P R) (.par Q R)

/-- Reflexive-transitive closure `P ⟶* Q` of APCP standard reduction. -/
abbrev MultiStep {Name : Type u} {Label : Type v} {RecVar : Type w}
    [DecidableEq Name] [Infinite Name] [DecidableEq RecVar] :
    Proc Name Label RecVar → Proc Name Label RecVar → Prop :=
  Relation.ReflTransGen Step

/-- Indexed `k`-step APCP standard reduction `P ⟶^k Q`. -/
inductive StepN {Name : Type u} {Label : Type v} {RecVar : Type w}
    [DecidableEq Name] [Infinite Name] [DecidableEq RecVar] :
    ℕ → Proc Name Label RecVar → Proc Name Label RecVar → Prop
  | zero (P : Proc Name Label RecVar) : StepN 0 P P
  | succ {k : ℕ} {P Q R : Proc Name Label RecVar}
      (h₁ : Step P Q) (h₂ : StepN k Q R) : StepN (k + 1) P R

/-- Whether an evaluation context `E` contains no enclosing recursion definition `μX(z̃). [·]`. -/
@[expose] def EvalCtx.NoRecDef : EvalCtx Name Label RecVar → Prop
  | .hole => True
  | .par E _ => E.NoRecDef
  | .res _ _ _ E => E.NoRecDef
  | .recDef _ _ _ => False

@[simp] theorem EvalCtx.noRecDef_hole :
    (EvalCtx.hole : EvalCtx Name Label RecVar).NoRecDef := trivial

@[simp] theorem EvalCtx.noRecDef_par (E : EvalCtx Name Label RecVar)
    (Q : Proc Name Label RecVar) :
    (EvalCtx.par E Q).NoRecDef ↔ E.NoRecDef := Iff.rfl

@[simp] theorem EvalCtx.noRecDef_res (fwdEn : Bool) (x y : Name)
    (E : EvalCtx Name Label RecVar) :
    (EvalCtx.res fwdEn x y E).NoRecDef ↔ E.NoRecDef := Iff.rfl

@[simp] theorem EvalCtx.noRecDef_recDef (X : RecVar) (zs : List Name)
    (E : EvalCtx Name Label RecVar) :
    (EvalCtx.recDef X zs E).NoRecDef ↔ False := Iff.rfl

/-- Definitional unfolding of `EvalCtx.NoRecDef`. -/
theorem EvalCtx.noRecDef_def (E : EvalCtx Name Label RecVar) :
    E.NoRecDef ↔ match E with
      | .hole => True
      | .par E _ => E.NoRecDef
      | .res _ _ _ E => E.NoRecDef
      | .recDef _ _ _ => False := by
  cases E <;> simp

private lemma evalCtx_rel_of_noRecDef {Name : Type u} {Label : Type v} {RecVar : Type w}
    {R : Proc Name Label RecVar → Proc Name Label RecVar → Prop}
    (hpar : ∀ {P Q} (S : Proc Name Label RecVar), R P Q → R (.par P S) (.par Q S))
    (hres : ∀ (fwdEn : Bool) (x y : Name) {P Q},
      R P Q → R (.res fwdEn x y P) (.res fwdEn x y Q))
    {E : EvalCtx Name Label RecVar} (hE : E.NoRecDef)
    {P Q : Proc Name Label RecVar} (h : R P Q) : R (E.fill P) (E.fill Q) := by
  induction E with
  | hole => rw [EvalCtx.fill_hole, EvalCtx.fill_hole]; exact h
  | par _ S ih => rw [EvalCtx.fill_par, EvalCtx.fill_par]; exact hpar S (ih hE)
  | res fwdEn x y _ ih => rw [EvalCtx.fill_res, EvalCtx.fill_res]; exact hres fwdEn x y (ih hE)
  | recDef _ _ _ => cases hE

section StandardReductionOps

variable [DecidableEq Name] [Infinite Name] [DecidableEq RecVar]

/-- Standard reduction is closed under evaluation contexts containing no recursion binder. -/
theorem Step.evalCtx {E : EvalCtx Name Label RecVar} (hE : E.NoRecDef)
    {P Q : Proc Name Label RecVar} (h : Step P Q) : Step (E.fill P) (E.fill Q) :=
  evalCtx_rel_of_noRecDef (R := Step) Step.par Step.res hE h

/-- Every `k`-step reduction witnesses multi-step reduction `P ⟶* Q`. -/
theorem stepN_to_multiStep {k : ℕ} {P Q : Proc Name Label RecVar} (h : StepN k P Q) :
    MultiStep P Q := by
  induction h with
  | zero _ => exact Relation.ReflTransGen.refl
  | succ h₁ _ ih => exact Relation.ReflTransGen.head h₁ ih

end StandardReductionOps

end StandardReduction

section Liveness

variable {Name : Type u} {Label : Type v} {RecVar : Type w} [DecidableEq Name]

private lemma swap_pair_mul_eqOn
    {S : Finset Name} {π₁ π₂ : Equiv.Perm Name} {a b v w : Name}
    (h : ∀ u ∈ S, u ≠ a → u ≠ b → π₁ u = π₂ u)
    (hv : v ∉ ({π₁ a, π₁ b, π₂ a, π₂ b} : Finset Name) ∪ S.image π₁ ∪ S.image π₂)
    (hw : w ∉ ({π₁ a, π₁ b, π₂ a, π₂ b} : Finset Name) ∪ S.image π₁ ∪ S.image π₂)
    (hvw : v ≠ w) :
    ∀ u ∈ S,
      (Equiv.swap (π₁ b) w * (Equiv.swap (π₁ a) v * π₁)) u =
        (Equiv.swap (π₂ b) w * (Equiv.swap (π₂ a) v * π₂)) u := by
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_image, not_or] at hv hw
  intro u hu
  simp only [Equiv.Perm.mul_apply]
  by_cases hua : u = a
  · subst hua
    rw [Equiv.swap_apply_left, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne hv.1.1.2.1 hvw,
      Equiv.swap_apply_of_ne_of_ne hv.1.1.2.2.2 hvw]
  · by_cases hub : u = b
    · subst hub
      rw [Equiv.swap_apply_of_ne_of_ne (π₁.injective.ne hua) (Ne.symm hv.1.1.2.1),
        Equiv.swap_apply_of_ne_of_ne (π₂.injective.ne hua) (Ne.symm hv.1.1.2.2.2),
        Equiv.swap_apply_left, Equiv.swap_apply_left]
    · rw [Equiv.swap_apply_of_ne_of_ne (π₁.injective.ne hua) (fun h' ↦ hv.1.2 ⟨u, hu, h'⟩),
        Equiv.swap_apply_of_ne_of_ne (π₁.injective.ne hub) (fun h' ↦ hw.1.2 ⟨u, hu, h'⟩),
        Equiv.swap_apply_of_ne_of_ne (π₂.injective.ne hua) (fun h' ↦ hv.2 ⟨u, hu, h'⟩),
        Equiv.swap_apply_of_ne_of_ne (π₂.injective.ne hub) (fun h' ↦ hw.2 ⟨u, hu, h'⟩)]
      exact h u hu hua hub

variable [Infinite Name]

private lemma alphaEqBranches_map_comp_of_forall
    {ls : List (Label × Proc Name Label RecVar)} {π₁ π₁' π₂ π₂' : Equiv.Perm Name}
    (hls : ∀ p ∈ ls,
      AlphaEq ((p.2.permName π₁).permName π₁') ((p.2.permName π₂).permName π₂')) :
    AlphaEqBranches
      ((ls.map (Prod.map id (Proc.permName π₁))).map (Prod.map id (Proc.permName π₁')))
      ((ls.map (Prod.map id (Proc.permName π₂))).map (Prod.map id (Proc.permName π₂'))) := by
  induction ls with
  | nil => exact .nil
  | cons p ps ihls => exact .cons (hls p (by simp)) (ihls fun q hq ↦ hls q (by simp [hq]))

private lemma alphaEq_permName_of_eqOn {P : Proc Name Label RecVar} {π₁ π₂ : Equiv.Perm Name}
    (h : ∀ u ∈ P.fn, π₁ u = π₂ u) : AlphaEq (P.permName π₁) (P.permName π₂) := by
  induction P using Proc.size_rec generalizing π₁ π₂ with
  | step P ih =>
    cases P with
    | output x y z =>
      simp only [Proc.permName_output, h x (by simp), h y (by simp), h z (by simp)]
      exact .refl _
    | select x z l =>
      simp only [Proc.permName_select, h x (by simp), h z (by simp)]
      exact .refl _
    | nil =>
      simp only [Proc.permName_nil]
      exact .nil
    | fwd x y =>
      simp only [Proc.permName_fwd, h x (by simp), h y (by simp)]
      exact .refl _
    | recCall X args =>
      simp only [Proc.permName_recCall]
      rw [List.map_congr_left fun u hu ↦ h u (by simp [hu])]
    | par P Q =>
      simp only [Proc.permName_par]
      exact .par
        (ih P (by simp only [Proc.size_par]; omega) fun u hu ↦ h u (by simp [hu]))
        (ih Q (by simp only [Proc.size_par]; omega) fun u hu ↦ h u (by simp [hu]))
    | recDef X zs Q =>
      simp only [Proc.permName_recDef]
      rw [List.map_congr_left fun u hu ↦ h u (by simp [hu])]
      exact .recDef X _ (ih Q (by simp) fun u hu ↦ h u (by simp [hu]))
    | input x y z Q =>
      simp only [Proc.permName_input, h x (by simp)]
      refine .input ({π₁ y, π₁ z, π₂ y, π₂ z} ∪ Q.fn.image π₁ ∪ Q.fn.image π₂)
        (by simp [π₁.injective.eq_iff, π₂.injective.eq_iff]) fun v hv w hw hvw ↦ ?_
      rw [← Proc.permName_mul, ← Proc.permName_mul, ← Proc.permName_mul, ← Proc.permName_mul]
      exact ih Q (by simp) (swap_pair_mul_eqOn
        (fun u hu huy huz ↦ h u (by simp [huy, huz, hu])) hv hw hvw)
    | res fwdEn x y Q =>
      simp only [Proc.permName_res]
      refine .res ({π₁ x, π₁ y, π₂ x, π₂ y} ∪ Q.fn.image π₁ ∪ Q.fn.image π₂)
        (by simp [π₁.injective.eq_iff, π₂.injective.eq_iff]) fun v hv w hw hvw ↦ ?_
      rw [← Proc.permName_mul, ← Proc.permName_mul, ← Proc.permName_mul, ← Proc.permName_mul]
      exact ih Q (by simp) (swap_pair_mul_eqOn
        (fun u hu hux huy ↦ h u (by simp [hux, huy, hu])) hv hw hvw)
    | branch x z bs =>
      simp only [Proc.permName_branch, h x (by simp)]
      set bodyFn := bs.foldr (fun (p : Label × Proc Name Label RecVar) acc ↦ p.2.fn ∪ acc) ∅
      refine .branch ({π₁ z, π₂ z} ∪ bodyFn.image π₁ ∪ bodyFn.image π₂) fun v hv ↦ ?_
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_image, not_or] at hv
      refine alphaEqBranches_map_comp_of_forall fun p hp ↦ ?_
      rw [← Proc.permName_mul, ← Proc.permName_mul]
      refine ih p.2 (Proc.size_lt_branch_of_mem hp) fun u hu ↦ ?_
      simp only [Equiv.Perm.mul_apply]
      by_cases huz : u = z
      · subst huz; rw [Equiv.swap_apply_left, Equiv.swap_apply_left]
      · have hm : u ∈ bodyFn := Proc.mem_foldr_fn_iff.mpr ⟨p, hp, hu⟩
        rw [Equiv.swap_apply_of_ne_of_ne (π₁.injective.ne huz) (fun h' ↦ hv.1.2 ⟨u, hm, h'⟩),
          Equiv.swap_apply_of_ne_of_ne (π₂.injective.ne huz) (fun h' ↦ hv.2 ⟨u, hm, h'⟩)]
        exact h u (by
          rw [Proc.fn_branch, Finset.mem_insert, Finset.mem_erase]
          exact Or.inr ⟨huz, hm⟩)

private lemma exists_alphaEq_res_avoid (avoid : Finset Name) (f : Bool) (a b : Name)
    (P' : Proc Name Label RecVar) (ha : a ∈ P'.an) (hb : b ∈ P'.an) :
    ∃ a' b' P'', AlphaEq (.res f a b P') (.res f a' b' P'') ∧
      a' ∉ avoid ∧ b' ∉ avoid ∧ a' ∈ P''.an ∧ b' ∈ P''.an := by
  let S := avoid ∪ {a, b} ∪ P'.fn
  let a' := freshName S
  have ha' : a' ∉ S := freshName_notMem S
  simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at ha'
  obtain ⟨⟨ha'_avoid, ha'a, ha'b⟩, ha'fn⟩ := ha'
  by_cases hab : a = b
  · -- Step 1: degenerate coinciding-binder case `a = b`, renamed with a single fresh `a'`.
    subst hab
    refine ⟨a', a', P'.permName (Equiv.swap a a'), ?_, ha'_avoid, ha'_avoid, ?_, ?_⟩
    · refine .res ({a, a'} ∪ P'.fn) (by simp) fun v hv w hw hvw ↦ ?_
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hv hw
      rw [← Proc.permName_mul, ← Proc.permName_mul, ← Proc.permName_mul]
      refine alphaEq_permName_of_eqOn fun u hu ↦ ?_
      simp only [Equiv.Perm.mul_apply]
      by_cases hua : u = a
      · subst hua
        rw [Equiv.swap_apply_left, Equiv.swap_apply_left, Equiv.swap_apply_left,
          Equiv.swap_apply_of_ne_of_ne hv.1.1 hvw,
          Equiv.swap_apply_of_ne_of_ne hv.1.2 hvw]
      · have hu_ne : u ≠ a' ∧ u ≠ v ∧ u ≠ w :=
          ⟨fun h ↦ ha'fn (h ▸ hu), fun h ↦ hv.2 (h ▸ hu), fun h ↦ hw.2 (h ▸ hu)⟩
        rw [Equiv.swap_apply_of_ne_of_ne hua hu_ne.1,
          Equiv.swap_apply_of_ne_of_ne hua hu_ne.2.1,
          Equiv.swap_apply_of_ne_of_ne hua hu_ne.2.2,
          Equiv.swap_apply_of_ne_of_ne hu_ne.1 hu_ne.2.1,
          Equiv.swap_apply_of_ne_of_ne hu_ne.1 hu_ne.2.2]
    · rw [Proc.an_permName]
      exact Finset.mem_image.mpr ⟨a, ha, Equiv.swap_apply_left a a'⟩
    · rw [Proc.an_permName]
      exact Finset.mem_image.mpr ⟨a, ha, Equiv.swap_apply_left a a'⟩
  · -- Step 2: distinct-binder case `a ≠ b`, choosing fresh distinct `a'` and `b'`.
    let b' := freshName (insert a' S)
    have hb' : b' ∉ insert a' S := freshName_notMem (insert a' S)
    simp only [S, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, not_or] at hb'
    obtain ⟨hb'a', ⟨hb'_avoid, hb'a, hb'b⟩, hb'fn⟩ := hb'
    let P'' := (P'.permName (Equiv.swap a a')).permName (Equiv.swap b b')
    refine ⟨a', b', P'', ?_, ha'_avoid, hb'_avoid, ?_, ?_⟩
    · refine .res ({a, b, a', b'} ∪ P'.fn)
        ⟨fun h ↦ (hab h).elim, fun h ↦ (hb'a' h.symm).elim⟩ fun v hv w hw hvw ↦ ?_
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hv hw
      rw [← Proc.permName_mul, ← Proc.permName_mul, ← Proc.permName_mul, ← Proc.permName_mul]
      refine alphaEq_permName_of_eqOn fun u hu ↦ ?_
      simp only [Equiv.Perm.mul_apply]
      by_cases hua : u = a
      · subst hua
        rw [Equiv.swap_apply_left, Equiv.swap_apply_left,
          Equiv.swap_apply_of_ne_of_ne ha'b (Ne.symm hb'a'),
          Equiv.swap_apply_left,
          Equiv.swap_apply_of_ne_of_ne hv.1.2.1 hvw,
          Equiv.swap_apply_of_ne_of_ne hv.1.2.2.2 hvw]
      · by_cases hub : u = b
        · subst hub
          rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm hab) (Ne.symm hv.1.2.1),
            Equiv.swap_apply_of_ne_of_ne (Ne.symm hab) (Ne.symm ha'b),
            Equiv.swap_apply_left, Equiv.swap_apply_left,
            Equiv.swap_apply_of_ne_of_ne hb'a' (Ne.symm hv.1.2.2.2),
            Equiv.swap_apply_left]
        · have hu_ne : u ≠ a' ∧ u ≠ b' ∧ u ≠ v ∧ u ≠ w :=
            ⟨fun h ↦ ha'fn (h ▸ hu), fun h ↦ hb'fn (h ▸ hu),
              fun h ↦ hv.2 (h ▸ hu), fun h ↦ hw.2 (h ▸ hu)⟩
          rw [Equiv.swap_apply_of_ne_of_ne hua hu_ne.1,
            Equiv.swap_apply_of_ne_of_ne hub hu_ne.2.1,
            Equiv.swap_apply_of_ne_of_ne hua hu_ne.2.2.1,
            Equiv.swap_apply_of_ne_of_ne hub hu_ne.2.2.2,
            Equiv.swap_apply_of_ne_of_ne hu_ne.1 hu_ne.2.2.1,
            Equiv.swap_apply_of_ne_of_ne hu_ne.2.1 hu_ne.2.2.2]
    · dsimp only [P'']
      rw [Proc.an_permName, Proc.an_permName]
      refine Finset.mem_image.mpr ⟨a', Finset.mem_image.mpr ⟨a, ha, Equiv.swap_apply_left a a'⟩, ?_⟩
      exact Equiv.swap_apply_of_ne_of_ne ha'b (Ne.symm hb'a')
    · dsimp only [P'']
      rw [Proc.an_permName, Proc.an_permName]
      refine Finset.mem_image.mpr ⟨b, Finset.mem_image.mpr ⟨b, hb, ?_⟩, Equiv.swap_apply_left b b'⟩
      exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hab) (Ne.symm ha'b)

variable [DecidableEq RecVar]

/-- Process liveness `live(P)`: `P` is structurally congruent either to a restriction binding two
active names, or to an evaluation context enclosing a restricted forwarder. -/
@[expose] def IsLive (P : Proc Name Label RecVar) : Prop :=
  (∃ fwdEn x y P', StructCong P (.res fwdEn x y P') ∧ x ∈ P'.an ∧ y ∈ P'.an) ∨
    (∃ (E : EvalCtx Name Label RecVar) (fwdEn : Bool) (x y z : Name)
      (P' : Proc Name Label RecVar),
      StructCong P (E.fill (.res fwdEn y z (.par (.fwd x y) P'))))

/-- Definitional characterization of `APCP.IsLive`. -/
theorem isLive_def (P : Proc Name Label RecVar) :
    IsLive P ↔
      (∃ fwdEn x y P', StructCong P (.res fwdEn x y P') ∧ x ∈ P'.an ∧ y ∈ P'.an) ∨
        (∃ (E : EvalCtx Name Label RecVar) (fwdEn : Bool) (x y z : Name)
          (P' : Proc Name Label RecVar),
          StructCong P (E.fill (.res fwdEn y z (.par (.fwd x y) P')))) :=
  Iff.rfl

/-- Process liveness is invariant under structural congruence. -/
theorem IsLive.of_structCong {P Q : Proc Name Label RecVar}
    (hPQ : StructCong P Q) (hQ : IsLive Q) : IsLive P := by
  rcases hQ with ⟨fwdEn, x, y, P', hQP', hx, hy⟩ | ⟨E, fwdEn, x, y, z, P', hQ⟩
  · exact Or.inl ⟨fwdEn, x, y, P', .trans hPQ hQP', hx, hy⟩
  · exact Or.inr ⟨E, fwdEn, x, y, z, P', .trans hPQ hQ⟩

/-- Process liveness is preserved under channel restriction `ν_{fwdEn}(x y) P`. -/
theorem IsLive.res (fwdEn : Bool) (x y : Name) {P : Proc Name Label RecVar}
    (hP : IsLive P) : IsLive (.res fwdEn x y P) := by
  rcases hP with ⟨f, a, b, P', hPP', ha, hb⟩ | ⟨E, f, a, b, c, P', hP'⟩
  · obtain ⟨a', b', P'', hα, ha'_avoid, hb'_avoid, ha', hb'⟩ :=
      exists_alphaEq_res_avoid ({x, y} : Finset Name) f a b P' ha hb
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha'_avoid hb'_avoid
    refine Or.inl ⟨f, a', b', .res fwdEn x y P'', ?_, ?_, ?_⟩
    · exact .trans (.congRes fwdEn x y (.trans hPP' (.alpha hα)))
        (.resComm fwdEn f x y a' b' P'' (Ne.symm ha'_avoid.1) (Ne.symm hb'_avoid.1)
          (Ne.symm ha'_avoid.2) (Ne.symm hb'_avoid.2))
    · simp [ha', ha'_avoid.1, ha'_avoid.2]
    · simp [hb', hb'_avoid.1, hb'_avoid.2]
  · refine Or.inr ⟨.res fwdEn x y E, f, a, b, c, P', ?_⟩
    rw [EvalCtx.fill_res]
    exact StructCong.congRes fwdEn x y hP'

/-- Process liveness is preserved under right parallel composition `(P | R)`. -/
theorem IsLive.par (R : Proc Name Label RecVar) {P : Proc Name Label RecVar}
    (hP : IsLive P) : IsLive (.par P R) := by
  rcases hP with ⟨f, a, b, P', hPP', ha, hb⟩ | ⟨E, f, a, b, c, P', hP'⟩
  · obtain ⟨a', b', P'', hα, ha'_R, hb'_R, ha', hb'⟩ :=
      exists_alphaEq_res_avoid R.fn f a b P' ha hb
    refine Or.inl ⟨f, a', b', .par R P'', ?_, by simp [ha'], by simp [hb']⟩
    exact .trans
      (.trans (.congPar (.trans hPP' (.alpha hα)) (.refl R)) (.parComm _ R))
      (.scopeExt f a' b' R P'' ha'_R hb'_R)
  · refine Or.inr ⟨.par E R, f, a, b, c, P', ?_⟩
    rw [EvalCtx.fill_par]
    exact StructCong.congPar hP' (.refl R)

/-- Every process that can take a standard reduction step is live. -/
theorem Step.isLive {P Q : Proc Name Label RecVar} (h : Step P Q) : IsLive P := by
  induction h with
  | fwdId fwdEn x y z P' _ _ =>
    exact Or.inr ⟨.hole, fwdEn, x, y, z, P', by rw [EvalCtx.fill_hole]; exact .refl _⟩
  | tensorParr fwdEn x y a b v z P' =>
    exact Or.inl ⟨fwdEn, x, y, .par (.output x a b) (.input y v z P'), .refl _, by simp, by simp⟩
  | oplusBranch fwdEn x y b z j Pⱼ bs _ =>
    exact Or.inl ⟨fwdEn, x, y, .par (.select x b j) (.branch y z bs), .refl _, by simp, by simp⟩
  | struct hP _ _ ih => exact ih.of_structCong hP
  | res fwdEn x y _ ih => exact ih.res fwdEn x y
  | par R _ ih => exact ih.par R

end Liveness

section LabeledReduction

variable {Name : Type u} {Label : Type v} {RecVar : Type w}

/-- Transition labels `α` recording the communication subjects (and selected branch label) of an
elementary APCP reduction step. -/
inductive StepLabel (Name : Type u) (Label : Type v) : Type (max u v)
  | fwd (x y : Name)
  | tensorParr (x y : Name)
  | oplusBranch (x y : Name) (label : Label)

/-- Predicate asserting that `u` is one of the subject channel endpoints of transition label `α`. -/
@[expose] def StepLabel.hasSubject (u : Name) : StepLabel Name Label → Prop
  | .fwd x y => u = x ∨ u = y
  | .tensorParr x y => u = x ∨ u = y
  | .oplusBranch x y _ => u = x ∨ u = y

@[simp] theorem StepLabel.hasSubject_fwd (u x y : Name) :
    (StepLabel.fwd x y : StepLabel Name Label).hasSubject u ↔ u = x ∨ u = y := Iff.rfl

@[simp] theorem StepLabel.hasSubject_tensorParr (u x y : Name) :
    (StepLabel.tensorParr x y : StepLabel Name Label).hasSubject u ↔ u = x ∨ u = y := Iff.rfl

@[simp] theorem StepLabel.hasSubject_oplusBranch (u x y : Name) (l : Label) :
    (StepLabel.oplusBranch x y l : StepLabel Name Label).hasSubject u ↔ u = x ∨ u = y := Iff.rfl

/-- Definitional unfolding of `StepLabel.hasSubject`. -/
theorem StepLabel.hasSubject_def (u : Name) (α : StepLabel Name Label) :
    α.hasSubject u ↔ match α with
      | .fwd x y => u = x ∨ u = y
      | .tensorParr x y => u = x ∨ u = y
      | .oplusBranch x y _ => u = x ∨ u = y := by
  cases α <;> simp

/-- Labeled single-step APCP reduction `P ⟶_α Q`. -/
inductive LabeledStep {Name : Type u} {Label : Type v} {RecVar : Type w}
    [DecidableEq Name] [Infinite Name] [DecidableEq RecVar] :
    StepLabel Name Label → Proc Name Label RecVar → Proc Name Label RecVar → Prop
  | fwdId (fwdEn : Bool) (x y z : Name) (P : Proc Name Label RecVar)
      (hzx : z ≠ x) (hyx : y ≠ x) :
      LabeledStep (.fwd x y) (.res fwdEn y z (.par (.fwd x y) P))
        (PaperLib.APCP.Proc.substName x z P)
  | tensorParr (fwdEn : Bool) (x y a b v z : Name) (P : Proc Name Label RecVar) :
      LabeledStep (.tensorParr x y)
        (.res fwdEn x y (.par (.output x a b) (.input y v z P)))
        (PaperLib.APCP.Proc.substNames [a, b] [v, z] P)
  | oplusBranch (fwdEn : Bool) (x y b z : Name) (j : Label) (Pⱼ : Proc Name Label RecVar)
      (bs : List (Label × Proc Name Label RecVar)) (hj : (j, Pⱼ) ∈ bs) :
      LabeledStep (.oplusBranch x y j)
        (.res fwdEn x y (.par (.select x b j) (.branch y z bs)))
        (PaperLib.APCP.Proc.substName b z Pⱼ)
  | struct {α : StepLabel Name Label} {P P' Q' Q : Proc Name Label RecVar}
      (hP : StructCong P P') (hStep : LabeledStep α P' Q') (hQ : StructCong Q' Q) :
      LabeledStep α P Q
  | res (fwdEn : Bool) (x y : Name) {α : StepLabel Name Label}
      {P Q : Proc Name Label RecVar} (h : LabeledStep α P Q) :
      LabeledStep α (.res fwdEn x y P) (.res fwdEn x y Q)
  | par {α : StepLabel Name Label} {P Q : Proc Name Label RecVar}
      (R : Proc Name Label RecVar) (h : LabeledStep α P Q) :
      LabeledStep α (.par P R) (.par Q R)

section LabeledReductionOps

variable [DecidableEq Name] [Infinite Name] [DecidableEq RecVar]

/-- Labeled reduction is closed under evaluation contexts containing no recursion binder. -/
theorem LabeledStep.evalCtx {E : EvalCtx Name Label RecVar} (hE : E.NoRecDef)
    {α : StepLabel Name Label} {P Q : Proc Name Label RecVar}
    (h : LabeledStep α P Q) : LabeledStep α (E.fill P) (E.fill Q) :=
  evalCtx_rel_of_noRecDef (R := LabeledStep α)
    LabeledStep.par (fun f x y {_ _} h ↦ LabeledStep.res f x y h) hE h

/-- Standard reduction `P ⟶ Q` holds if and only if `P ⟶_α Q` for some transition label `α`. -/
theorem step_iff_exists_labeledStep {P Q : Proc Name Label RecVar} :
    Step P Q ↔ ∃ α, LabeledStep α P Q := by
  constructor
  · intro h
    induction h with
    | fwdId fwdEn x y z P hzx hyx => exact ⟨.fwd x y, .fwdId fwdEn x y z P hzx hyx⟩
    | tensorParr fwdEn x y a b v z P =>
      exact ⟨.tensorParr x y, .tensorParr fwdEn x y a b v z P⟩
    | oplusBranch fwdEn x y b z j Pⱼ bs hj =>
      exact ⟨.oplusBranch x y j, .oplusBranch fwdEn x y b z j Pⱼ bs hj⟩
    | struct hP _ hQ ih =>
      rcases ih with ⟨α, hα⟩
      exact ⟨α, .struct hP hα hQ⟩
    | res fwdEn x y _ ih =>
      rcases ih with ⟨α, hα⟩
      exact ⟨α, .res fwdEn x y hα⟩
    | par R _ ih =>
      rcases ih with ⟨α, hα⟩
      exact ⟨α, .par R hα⟩
  · rintro ⟨α, h⟩
    induction h with
    | fwdId fwdEn x y z P hzx hyx => exact .fwdId fwdEn x y z P hzx hyx
    | tensorParr fwdEn x y a b v z P => exact .tensorParr fwdEn x y a b v z P
    | oplusBranch fwdEn x y b z j Pⱼ bs hj =>
      exact .oplusBranch fwdEn x y b z j Pⱼ bs hj
    | struct hP _ hQ ih => exact .struct hP ih hQ
    | res fwdEn x y _ ih => exact .res fwdEn x y ih
    | par R _ ih => exact .par R ih

end LabeledReductionOps

end LabeledReduction

section BoundContAndLazy

section BoundCont

variable {Name : Type u} {Label : Type v} {RecVar : Type w}
variable [DecidableEq Name] [Infinite Name] [DecidableEq RecVar]

/-- Auxiliary predicate asserting that `P` decomposes into an evaluation context enclosing a
forwarder `[x ↔ y]` linked via a restricted continuation channel `a` and forwarder `[c ↔ e]` to
an output `d⟨f, a⟩` or selection `d[a] ◁ ℓ`. -/
@[expose] def HasBoundContLink (x y e : Name) (P : Proc Name Label RecVar) : Prop :=
  ∃ (E : EvalCtx Name Label RecVar) (fwdEn₁ fwdEn₂ : Bool) (a c d : Name),
    (∃ f : Name,
      StructCong P
        (E.fill (.res fwdEn₁ x a (.par (.fwd x y)
          (.res fwdEn₂ c d (.par (.fwd c e) (.output d f a))))))) ∨
    (∃ ℓ : Label,
      StructCong P
        (E.fill (.res fwdEn₁ x a (.par (.fwd x y)
          (.res fwdEn₂ c d (.par (.fwd c e) (.select d a ℓ)))))))

/-- Definitional unfolding of `APCP.HasBoundContLink`. -/
theorem hasBoundContLink_def (x y e : Name) (P : Proc Name Label RecVar) :
    HasBoundContLink x y e P ↔
      ∃ (E : EvalCtx Name Label RecVar) (fwdEn₁ fwdEn₂ : Bool) (a c d : Name),
        (∃ f : Name,
          StructCong P
            (E.fill (.res fwdEn₁ x a (.par (.fwd x y)
              (.res fwdEn₂ c d (.par (.fwd c e) (.output d f a))))))) ∨
        (∃ ℓ : Label,
          StructCong P
            (E.fill (.res fwdEn₁ x a (.par (.fwd x y)
              (.res fwdEn₂ c d (.par (.fwd c e) (.select d a ℓ))))))) :=
  Iff.rfl

/-- Bound forwarded continuation predicate `bcont_{x,y}(P)`: whenever `P` links `x` or `y` to a
continuation forwarded along `e`, channel `e` is bound by a top-level restriction in `P`. -/
@[expose] def BoundFwdCont (x y : Name) (P : Proc Name Label RecVar) : Prop :=
  ∀ e : Name, HasBoundContLink x y e P ∨ HasBoundContLink y x e P →
    ∃ (fwdEn₃ : Bool) (g : Name) (Q : Proc Name Label RecVar),
      StructCong P (.res fwdEn₃ e g Q)

/-- Definitional unfolding of `APCP.BoundFwdCont`. -/
theorem boundFwdCont_def (x y : Name) (P : Proc Name Label RecVar) :
    BoundFwdCont x y P ↔
      ∀ e : Name, HasBoundContLink x y e P ∨ HasBoundContLink y x e P →
        ∃ (fwdEn₃ : Bool) (g : Name) (Q : Proc Name Label RecVar),
          StructCong P (.res fwdEn₃ e g Q) :=
  Iff.rfl

/-- `BoundFwdCont` is symmetric in its two forwarder endpoints `x` and `y`. -/
theorem boundFwdCont_symm {x y : Name} {P : Proc Name Label RecVar}
    (h : BoundFwdCont x y P) : BoundFwdCont y x P :=
  fun e hlink ↦ h e hlink.symm

private lemma hasBoundContLink_of_structCong {x y e : Name} {P P' : Proc Name Label RecVar}
    (hPP' : StructCong P' P) (hP : HasBoundContLink x y e P) : HasBoundContLink x y e P' := by
  rcases hP with ⟨E, f₁, f₂, a, c, d, ⟨f, h⟩ | ⟨ℓ, h⟩⟩
  · exact ⟨E, f₁, f₂, a, c, d, Or.inl ⟨f, .trans hPP' h⟩⟩
  · exact ⟨E, f₁, f₂, a, c, d, Or.inr ⟨ℓ, .trans hPP' h⟩⟩

/-- `BoundFwdCont` is invariant under structural congruence. -/
theorem boundFwdCont_of_structCong {x y : Name} {P P' : Proc Name Label RecVar}
    (hPP' : StructCong P P') (hP' : BoundFwdCont x y P') : BoundFwdCont x y P := by
  intro e hlink
  have hlink' : HasBoundContLink x y e P' ∨ HasBoundContLink y x e P' :=
    hlink.elim
      (fun h ↦ Or.inl (hasBoundContLink_of_structCong (.symm hPP') h))
      (fun h ↦ Or.inr (hasBoundContLink_of_structCong (.symm hPP') h))
  rcases hP' e hlink' with ⟨fwdEn₃, g, Q, hQ⟩
  exact ⟨fwdEn₃, g, Q, .trans hPP' hQ⟩

end BoundCont

/-- Arrow annotation distinguishing communication steps (`·`) from forwarded steps `(x, y)`. -/
inductive LazyArrow (Name : Type u) : Type u
  | dot
  | fwdPair (x y : Name)
  deriving DecidableEq, Repr

/-- Canonical inhabited instance for `LazyArrow`, given by `.dot`. -/
instance LazyArrow.instInhabited {Name : Type u} : Inhabited (LazyArrow Name) := ⟨.dot⟩

/-- Annotated single-step lazy forwarded reduction `P ⟶L^S Q`, supporting guarded forwarding
steps `(x, y)` as well as direct and short-circuit forwarded communication steps `·`. -/
inductive LazyStepAnn {Name : Type u} {Label : Type v} {RecVar : Type w}
    [DecidableEq Name] [Infinite Name] [DecidableEq RecVar] :
    LazyArrow Name → Proc Name Label RecVar → Proc Name Label RecVar → Prop
  | fwdId (x y z : Name) (P : Proc Name Label RecVar)
      (hzx : z ≠ x) (hyx : y ≠ x) :
      LazyStepAnn (.fwdPair x y) (.res true y z (.par (.fwd x y) P))
        (PaperLib.APCP.Proc.substName x z P)
  | tensorParr (fwdEn : Bool) (x y a b v z : Name) (P : Proc Name Label RecVar) :
      LazyStepAnn .dot (.res fwdEn x y (.par (.output x a b) (.input y v z P)))
        (PaperLib.APCP.Proc.substNames [a, b] [v, z] P)
  | fwdTensorParr (fwdEn₁ fwdEn₂ fwdEn₃ : Bool) (x y u v w z a b c d : Name)
      (P : Proc Name Label RecVar) :
      LazyStepAnn .dot
        (.res fwdEn₁ x y
          (.par (.res fwdEn₂ u v (.par (.fwd x u) (.output v a b)))
            (.res fwdEn₃ w z (.par (.fwd y w) (.input z c d P)))))
        (PaperLib.APCP.Proc.substNames [a, b] [c, d] P)
  | oplusBranch (fwdEn : Bool) (x y b z : Name) (j : Label) (Pⱼ : Proc Name Label RecVar)
      (bs : List (Label × Proc Name Label RecVar)) (hj : (j, Pⱼ) ∈ bs) :
      LazyStepAnn .dot (.res fwdEn x y (.par (.select x b j) (.branch y z bs)))
        (PaperLib.APCP.Proc.substName b z Pⱼ)
  | fwdOplusBranch (fwdEn₁ fwdEn₂ fwdEn₃ : Bool) (x y u v w z b d : Name) (j : Label)
      (Pⱼ : Proc Name Label RecVar)
      (bs : List (Label × Proc Name Label RecVar)) (hj : (j, Pⱼ) ∈ bs) :
      LazyStepAnn .dot
        (.res fwdEn₁ x y
          (.par (.res fwdEn₂ u v (.par (.fwd x u) (.select v b j)))
            (.res fwdEn₃ w z (.par (.fwd y w) (.branch z d bs)))))
        (PaperLib.APCP.Proc.substName b d Pⱼ)
  | struct {arr : LazyArrow Name} {P P' Q' Q : Proc Name Label RecVar}
      (hP : StructCong P P') (hStep : LazyStepAnn arr P' Q') (hQ : StructCong Q' Q) :
      LazyStepAnn arr P Q
  | res (fwdEn : Bool) (x y : Name) {arr : LazyArrow Name} {P Q : Proc Name Label RecVar}
      (h : LazyStepAnn arr P Q) :
      LazyStepAnn arr (.res fwdEn x y P) (.res fwdEn x y Q)
  | par {arr : LazyArrow Name} {P Q : Proc Name Label RecVar} (R : Proc Name Label RecVar)
      (h : LazyStepAnn arr P Q) :
      LazyStepAnn arr (.par P R) (.par Q R)

/-- Unannotated single-step lazy forwarded reduction `P ⟶L Q`: either a `·`-annotated reduction
unconditionally, or an `(x, y)`-annotated forwarding step guarded by `BoundFwdCont x y P`. -/
inductive LazyStep {Name : Type u} {Label : Type v} {RecVar : Type w}
    [DecidableEq Name] [Infinite Name] [DecidableEq RecVar] :
    Proc Name Label RecVar → Proc Name Label RecVar → Prop
  | dot {P Q : Proc Name Label RecVar} (h : LazyStepAnn .dot P Q) : LazyStep P Q
  | fwdPair {x y : Name} {P Q : Proc Name Label RecVar}
      (h : LazyStepAnn (.fwdPair x y) P Q) (hb : BoundFwdCont x y P) : LazyStep P Q

/-- Reflexive-transitive closure `P ⟶L* Q` of lazy forwarded reduction. -/
abbrev LazyMultiStep {Name : Type u} {Label : Type v} {RecVar : Type w}
    [DecidableEq Name] [Infinite Name] [DecidableEq RecVar] :
    Proc Name Label RecVar → Proc Name Label RecVar → Prop :=
  Relation.ReflTransGen LazyStep

/-- Transitive closure `P ⟶L+ Q` of one-or-more-step lazy forwarded reduction. -/
abbrev LazyPlusStep {Name : Type u} {Label : Type v} {RecVar : Type w}
    [DecidableEq Name] [Infinite Name] [DecidableEq RecVar] :
    Proc Name Label RecVar → Proc Name Label RecVar → Prop :=
  Relation.TransGen LazyStep

section LazyOps

variable {Name : Type u} {Label : Type v} {RecVar : Type w}
variable [DecidableEq Name] [Infinite Name] [DecidableEq RecVar]

/-- Annotated lazy reduction is closed under evaluation contexts containing no recursion binder. -/
theorem LazyStepAnn.evalCtx {E : EvalCtx Name Label RecVar} (hE : E.NoRecDef)
    {arr : LazyArrow Name} {P Q : Proc Name Label RecVar}
    (h : LazyStepAnn arr P Q) : LazyStepAnn arr (E.fill P) (E.fill Q) :=
  evalCtx_rel_of_noRecDef (R := LazyStepAnn arr)
    LazyStepAnn.par (fun f x y {_ _} h ↦ LazyStepAnn.res f x y h) hE h

/-- Silent (`·`-annotated) lazy reduction is closed under recursion-free evaluation contexts. -/
theorem LazyStep.evalCtx_dot {E : EvalCtx Name Label RecVar} (hE : E.NoRecDef)
    {P Q : Proc Name Label RecVar} (h : LazyStepAnn .dot P Q) :
    LazyStep (E.fill P) (E.fill Q) :=
  .dot (h.evalCtx hE)

/-- Unannotated lazy reduction is invariant under structural congruence. -/
theorem LazyStep.struct {P P' Q' Q : Proc Name Label RecVar}
    (hP : StructCong P P') (hStep : LazyStep P' Q') (hQ : StructCong Q' Q) :
    LazyStep P Q := by
  cases hStep with
  | dot h => exact .dot (.struct hP h hQ)
  | fwdPair h hb =>
    exact .fwdPair (.struct hP h hQ) (boundFwdCont_of_structCong hP hb)

/-- Every non-empty sequence `P ⟶L+ Q` of lazy steps witnesses `P ⟶L* Q`. -/
theorem lazyPlusStep_to_lazyMultiStep {P Q : Proc Name Label RecVar}
    (h : LazyPlusStep P Q) : LazyMultiStep P Q :=
  h.to_reflTransGen

end LazyOps

end BoundContAndLazy

section NonVacuity

private lemma not_lazyStepAnn_dot_of_not_hasComm {Name : Type u} {Label : Type v} {RecVar : Type w}
    [DecidableEq Name] [Infinite Name] [DecidableEq RecVar]
    {P Q : Proc Name Label RecVar} (hP : P.hasComm = false) (h : LazyStepAnn .dot P Q) : False := by
  suffices hall : ∀ (arr : LazyArrow Name) (A B : Proc Name Label RecVar),
      LazyStepAnn arr A B → arr = .dot → A.hasComm = false → False from
    hall .dot P Q h rfl hP
  intro arr A B hab
  induction hab with
  | fwdId => intro harr; cases harr
  | tensorParr | fwdTensorParr | oplusBranch | fwdOplusBranch =>
    intro _ hcomm; simp at hcomm
  | struct hA _ _ ih =>
    intro harr hcomm
    exact ih harr ((StructCong.hasComm_eq hA).symm.trans hcomm)
  | res _ _ _ _ ih =>
    intro harr hcomm
    simp only [Proc.hasComm_res] at hcomm
    exact ih harr hcomm
  | par R _ ih =>
    intro harr hcomm
    simp only [Proc.hasComm_par, Bool.or_eq_false_iff] at hcomm
    exact ih harr hcomm.1

private lemma hasComm_fill_eq_true {Name : Type u} {Label : Type v} {RecVar : Type w}
    (E : EvalCtx Name Label RecVar) {Q : Proc Name Label RecVar}
    (hQ : Q.hasComm = true) : (E.fill Q).hasComm = true := by
  induction E with
  | hole => simpa using hQ
  | par E R ih => simp [ih]
  | res _ _ _ E ih => simp [ih]
  | recDef _ _ E ih => simp [ih]

private lemma false_of_structCong_fill_hasComm {Name : Type u} {Label : Type v} {RecVar : Type w}
    [DecidableEq Name] [Infinite Name] [DecidableEq RecVar]
    {P Q : Proc Name Label RecVar} {E : EvalCtx Name Label RecVar}
    (hP : P.hasComm = false) (hsc : StructCong P (E.fill Q)) (hQ : Q.hasComm = true) :
    False :=
  Bool.false_ne_true (((StructCong.hasComm_eq hsc).symm.trans hP).symm.trans
    (hasComm_fill_eq_true E hQ))

private lemma boundFwdCont_of_not_hasComm {Name : Type u} {Label : Type v} {RecVar : Type w}
    [DecidableEq Name] [Infinite Name] [DecidableEq RecVar]
    {x y : Name} {P : Proc Name Label RecVar}
    (hP : P.hasComm = false) : BoundFwdCont x y P := by
  intro e hlink
  exfalso
  have link_comm : ∀ a b, HasBoundContLink a b e P → False := by
    rintro a b ⟨E, fwdEn₁, fwdEn₂, a', c, d, ⟨f, hsc⟩ | ⟨ℓ, hsc⟩⟩
    · exact false_of_structCong_fill_hasComm hP hsc (by simp)
    · exact false_of_structCong_fill_hasComm hP hsc (by simp)
  exact hlink.elim (link_comm x y) (link_comm y x)

/-- Non-vacuity witness: there exist processes `P ≠ Q` with `Step P Q`, `IsLive P`, and
`∃ α, LabeledStep α P Q`. -/
theorem exists_step_nontrivial :
    ∃ (P Q : Proc ℕ Unit ℕ) (α : StepLabel ℕ Unit),
      P ≠ Q ∧ Step P Q ∧ IsLive P ∧ LabeledStep α P Q := by
  have hstep : Step (.res false 0 1 (.par (.output 0 2 3) (.input 1 4 5 (.nil : Proc ℕ Unit ℕ))))
      (PaperLib.APCP.Proc.substNames [2, 3] [4, 5] (.nil : Proc ℕ Unit ℕ)) :=
    .tensorParr false 0 1 2 3 4 5 .nil
  have hlstep : LabeledStep (.tensorParr 0 1)
      (.res false 0 1 (.par (.output 0 2 3) (.input 1 4 5 (.nil : Proc ℕ Unit ℕ))))
      (PaperLib.APCP.Proc.substNames [2, 3] [4, 5] (.nil : Proc ℕ Unit ℕ)) :=
    .tensorParr false 0 1 2 3 4 5 .nil
  simp only [PaperLib.APCP.Proc.substNames_def, PaperLib.APCP.Proc.substSim_nil]
    at hstep hlstep
  exact ⟨.res false 0 1 (.par (.output 0 2 3) (.input 1 4 5 .nil)), .nil,
    .tensorParr 0 1, (fun h ↦ by cases h), hstep, hstep.isLive, hlstep⟩

/-- Non-vacuity witness: there exist processes `P ≠ Q` related by a silent lazy step
`LazyStepAnn .dot P Q` (hence `LazyStep P Q` and `LazyPlusStep P Q`). -/
theorem exists_lazyStep_dot_nontrivial :
    ∃ P Q : Proc ℕ Unit ℕ,
      P ≠ Q ∧ LazyStepAnn .dot P Q ∧ LazyStep P Q ∧ LazyPlusStep P Q := by
  let P : Proc ℕ Unit ℕ :=
    .res false 0 1 (.par (.res false 2 3 (.par (.fwd 0 2) (.output 3 6 7)))
      (.res false 4 5 (.par (.fwd 1 4) (.input 5 8 9 .nil))))
  have hdot : LazyStepAnn .dot P
      (PaperLib.APCP.Proc.substNames [6, 7] [8, 9] (.nil : Proc ℕ Unit ℕ)) :=
    .fwdTensorParr false false false 0 1 2 3 4 5 6 7 8 9 .nil
  simp only [PaperLib.APCP.Proc.substNames_def, PaperLib.APCP.Proc.substSim_nil] at hdot
  exact ⟨P, .nil, (fun h ↦ by dsimp only [P] at h; cases h),
    hdot, .dot hdot, Relation.TransGen.single (.dot hdot)⟩

/-- Non-vacuity witness: there exist processes `P ≠ Q` related by a guarded lazy forwarding step
`LazyStepAnn (.fwdPair 0 1) P Q`, `BoundFwdCont 0 1 P`, and `LazyStep P Q`. -/
theorem exists_lazyStep_fwdPair_nontrivial :
    ∃ P Q : Proc ℕ Unit ℕ,
      P ≠ Q ∧ LazyStepAnn (.fwdPair 0 1) P Q ∧ BoundFwdCont 0 1 P ∧ LazyStep P Q := by
  let P : Proc ℕ Unit ℕ := .res true 1 2 (.par (.fwd 0 1) .nil)
  have hfwd : LazyStepAnn (.fwdPair 0 1) P
      (PaperLib.APCP.Proc.substName 0 2 (.nil : Proc ℕ Unit ℕ)) :=
    .fwdId 0 1 2 .nil (by decide) (by decide)
  simp only [PaperLib.APCP.Proc.substName_nil] at hfwd
  have hb : BoundFwdCont 0 1 P := boundFwdCont_of_not_hasComm (by simp [P])
  exact ⟨P, .nil, (fun h ↦ by dsimp only [P] at h; cases h), hfwd, hb, .fwdPair hfwd hb⟩

/-- Separation witness: a non-forwarding restricted forwarder takes a standard `Step` while
admitting no `·`-annotated lazy communication step. -/
theorem exists_not_lazyStepAnn_dot_of_step :
    ∃ P Q : Proc ℕ Unit ℕ,
      P ≠ Q ∧ Step P Q ∧ ∀ R : Proc ℕ Unit ℕ, ¬ LazyStepAnn .dot P R := by
  let P : Proc ℕ Unit ℕ := .res false 1 2 (.par (.fwd 0 1) .nil)
  have hstep : Step P (PaperLib.APCP.Proc.substName 0 2 (.nil : Proc ℕ Unit ℕ)) :=
    .fwdId false 0 1 2 .nil (by decide) (by decide)
  simp only [PaperLib.APCP.Proc.substName_nil] at hstep
  exact ⟨P, .nil, (fun h ↦ by dsimp only [P] at h; cases h), hstep,
    fun R hdot ↦ not_lazyStepAnn_dot_of_not_hasComm (by simp [P]) hdot⟩

end NonVacuity

end APCP
