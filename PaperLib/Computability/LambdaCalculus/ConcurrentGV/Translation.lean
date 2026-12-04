/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.TypeTheory.SessionType.APCP.Typing
public import PaperLib.Computability.LambdaCalculus.ConcurrentGV.Typing

/-!
# Translation from Concurrent GV to APCP

This module formalizes the type, environment, term, buffer, and configuration translations from
Concurrent GV (`ConcurrentGV`) into Asynchronous Priority-based Classical Processes (`APCP`),
together with all-names finsets, sequential fresh-binder selection, session duality preservation,
and unfolding equations for each translation.

Because well-typed Concurrent GV configurations may deadlock, every communication constructor
produced by `ConcurrentGV.encType` and `ConcurrentGV.encSessionType` carries priority `0`,
targeting the priority-erased APCP judgment `APCP.HasUnprioType`.

## Note on `T-ConfSub`

For an explicit configuration substitution `Conf.esub C M x`, the translation binds the fresh
channel `a` of type `encType T` alongside `x` via the forwarder-enabled restriction
`APCP.Proc.fwdRes x a (.par (encConf z dC) (encTerm a dM))`, placing the substituted term `M`
on the restricted channel `a` and keeping the configuration result on the outer channel `z`.

## Main definitions

- `ConcurrentGV.Term.allNames`, `ConcurrentGV.Msg.allNames`, `ConcurrentGV.Conf.allNames`:
  finsets of all free and bound names occurring in terms, messages, and configurations.
- `ConcurrentGV.encType`, `ConcurrentGV.encSessionType`: value and session type translations
  assigning priority `0` throughout.
- `ConcurrentGV.encEnv`: pointwise environment translation to `SessionType.LinCtx`.
- `ConcurrentGV.freshFinset`, `ConcurrentGV.freshAt`: sequential `PaperLib.APCP.freshName`
  generator.
- `ConcurrentGV.encTerm`, `ConcurrentGV.encCaseBranches`, `ConcurrentGV.encBuf`,
  `ConcurrentGV.encConf`: derivation-indexed term, branch, buffer, and configuration translations.

## Main results

- `ConcurrentGV.Term.fn_subset_allNames`, `ConcurrentGV.Msg.fn_subset_allNames`,
  `ConcurrentGV.Conf.fn_subset_allNames`: free-name containment in all-names finsets.
- `ConcurrentGV.encSessionType_dual`: session type translation commutes with duality.
- `ConcurrentGV.freshAt_notMem`, `ConcurrentGV.freshAt_inj`: freshness and injectivity of
  sequential binder selection.
- Constructorwise `@[simp]` and unfolding equations (`*_def`) for all translations, together with
  `encEnv` algebraic laws and `encTerm_cast`/`encConf_cast`.
- `ConcurrentGV.exists_encConf_nontrivial`, `ConcurrentGV.exists_encSessionType_dual_ne`:
  examples of nontrivial translated configurations and non-self-dual translated session types.

## References

* P. Wadler, *Propositions as sessions*, J. Funct. Programming (2014),
  doi:10.1017/s095679681400001x.
* S. J. Gay and V. T. Vasconcelos, *Linear type theory for asynchronous session types*,
  J. Funct. Programming (2010), doi:10.1017/s0956796809990268.

## Tags

Concurrent GV, APCP, session types, process calculus translation
-/

public section

universe u v w

namespace ConcurrentGV

open SessionType

/-! ### All-Names Helpers -/

namespace Term

variable {Name : Type u} {Label : Type v} [DecidableEq Name]

mutual
  /-- Finset of all free and bound names occurring in a Concurrent GV term. -/
  def allNames : Term Name Label → Finset Name
    | .var x => {x}
    | .unit | .newChan => ∅
    | .lam x M => insert x M.allNames
    | .spawn M | .send M | .recv M | .select _ M => M.allNames
    | .app M N | .pair M N | .sendp M N => M.allNames ∪ N.allNames
    | .letPair x y M N => insert x (insert y (M.allNames ∪ N.allNames))
    | .case M bs => M.allNames ∪ allNamesBranches bs
    | .esub M N x => insert x (M.allNames ∪ N.allNames)

  private def allNamesBranches : List (Label × Term Name Label) → Finset Name
    | [] => ∅
    | (_, M) :: bs => M.allNames ∪ allNamesBranches bs
end

private theorem allNamesBranches_eq_foldr (bs : List (Label × Term Name Label)) :
    allNamesBranches bs = bs.foldr (fun p acc ↦ p.2.allNames ∪ acc) ∅ := by
  induction bs with | nil => rfl | cons p _ ih => rcases p with ⟨_, _⟩; simp [allNamesBranches, ih]

/-- Definitional unfolding of `Term.allNames`. -/
theorem allNames_def (M : Term Name Label) :
    M.allNames = match M with
      | .var x => {x} | .unit | .newChan => ∅ | .lam x M' => insert x M'.allNames
      | .spawn M' | .send M' | .recv M' | .select _ M' => M'.allNames
      | .app M' N' | .pair M' N' | .sendp M' N' => M'.allNames ∪ N'.allNames
      | .letPair x y M' N' => insert x (insert y (M'.allNames ∪ N'.allNames))
      | .case M' bs => M'.allNames ∪ bs.foldr (fun p acc ↦ p.2.allNames ∪ acc) ∅
      | .esub M' N' x => insert x (M'.allNames ∪ N'.allNames) := by
  cases M with
  | case => simp [allNames, allNamesBranches_eq_foldr]
  | var | unit | newChan | lam | spawn | send | recv | select | app | pair | letPair | esub |
    sendp => rw [allNames]

@[simp] theorem allNames_var (x : Name) : (Term.var x : Term Name Label).allNames = {x} := by
  rw [allNames]

@[simp] theorem allNames_unit : (Term.unit : Term Name Label).allNames = ∅ := by rw [allNames]

@[simp] theorem allNames_newChan : (Term.newChan : Term Name Label).allNames = ∅ := by
  rw [allNames]

@[simp] theorem allNames_lam (x : Name) (M : Term Name Label) :
    (Term.lam x M).allNames = insert x M.allNames := by rw [allNames]

@[simp] theorem allNames_spawn (M : Term Name Label) :
    (Term.spawn M).allNames = M.allNames := by rw [allNames]

@[simp] theorem allNames_send (M : Term Name Label) :
    (Term.send M).allNames = M.allNames := by rw [allNames]

@[simp] theorem allNames_recv (M : Term Name Label) :
    (Term.recv M).allNames = M.allNames := by rw [allNames]

@[simp] theorem allNames_select (ℓ : Label) (M : Term Name Label) :
    (Term.select ℓ M).allNames = M.allNames := by rw [allNames]

@[simp] theorem allNames_app (M N : Term Name Label) :
    (Term.app M N).allNames = M.allNames ∪ N.allNames := by rw [allNames]

@[simp] theorem allNames_pair (M N : Term Name Label) :
    (Term.pair M N).allNames = M.allNames ∪ N.allNames := by rw [allNames]

@[simp] theorem allNames_letPair (x y : Name) (M N : Term Name Label) :
    (Term.letPair x y M N).allNames = insert x (insert y (M.allNames ∪ N.allNames)) := by
  rw [allNames]

@[simp] theorem allNames_case (M : Term Name Label) (bs : List (Label × Term Name Label)) :
    (Term.case M bs).allNames = M.allNames ∪ bs.foldr (fun p acc ↦ p.2.allNames ∪ acc) ∅ :=
  allNames_def (.case M bs)

@[simp] theorem allNames_esub (M N : Term Name Label) (x : Name) :
    (Term.esub M N x).allNames = insert x (M.allNames ∪ N.allNames) := by rw [allNames]

@[simp] theorem allNames_sendp (M N : Term Name Label) :
    (Term.sendp M N).allNames = M.allNames ∪ N.allNames := by rw [allNames]

/-- Membership in the union of all names across a `case` branch list. -/
theorem mem_foldr_allNames_iff (bs : List (Label × Term Name Label)) (z : Name) :
    z ∈ bs.foldr (fun p acc ↦ p.2.allNames ∪ acc) ∅ ↔ ∃ p ∈ bs, z ∈ p.2.allNames := by
  induction bs with | nil => simp | cons _ _ ih =>
    simp only [List.foldr_cons, Finset.mem_union, ih, List.mem_cons, exists_eq_or_imp]

/-- Every free name of a Concurrent GV term lies in `M.allNames`. -/
theorem fn_subset_allNames (M : Term Name Label) : M.fn ⊆ M.allNames := by
  induction M using size_rec with
  | h M ih =>
    cases M with
    | var | unit | newChan => simp
    | lam x M' =>
      simp only [fn_lam, allNames_lam]
      exact (Finset.erase_subset x M'.fn).trans
        ((ih M' (by simp)).trans (Finset.subset_insert x M'.allNames))
    | spawn M' => simpa only [fn_spawn, allNames_spawn] using ih M' (by simp)
    | send M' => simpa only [fn_send, allNames_send] using ih M' (by simp)
    | recv M' => simpa only [fn_recv, allNames_recv] using ih M' (by simp)
    | select ℓ M' => simpa only [fn_select, allNames_select] using ih M' (by simp)
    | app M₁ M₂ =>
      have h₂ := size_pos M₂
      simp only [fn_app, allNames_app]
      exact Finset.union_subset_union (ih M₁ (by simp; omega)) (ih M₂ (by simp))
    | pair M₁ M₂ =>
      have h₂ := size_pos M₂
      simp only [fn_pair, allNames_pair]
      exact Finset.union_subset_union (ih M₁ (by simp; omega)) (ih M₂ (by simp))
    | sendp M₁ M₂ =>
      have h₂ := size_pos M₂
      simp only [fn_sendp, allNames_sendp]
      exact Finset.union_subset_union (ih M₁ (by simp; omega)) (ih M₂ (by simp))
    | letPair x y M₁ M₂ =>
      have h₂ := size_pos M₂
      simp only [fn_letPair, allNames_letPair]
      exact Finset.union_subset
        ((ih M₁ (by simp; omega)).trans
          ((Finset.subset_union_left.trans (Finset.subset_insert y _)).trans
            (Finset.subset_insert x _)))
        (((Finset.erase_subset y _).trans (Finset.erase_subset x _)).trans
          ((ih M₂ (by simp)).trans
            ((Finset.subset_union_right.trans (Finset.subset_insert y _)).trans
              (Finset.subset_insert x _))))
    | esub M₁ M₂ x =>
      have h₂ := size_pos M₂
      simp only [fn_esub, allNames_esub]
      exact Finset.union_subset
        (((Finset.erase_subset x _).trans (ih M₁ (by simp; omega))).trans
          (Finset.subset_union_left.trans (Finset.subset_insert x _)))
        ((ih M₂ (by simp)).trans
          (Finset.subset_union_right.trans (Finset.subset_insert x _)))
    | case M' bs =>
      simp only [fn_case, allNames_case]
      refine Finset.union_subset_union (ih M' (by simp; omega)) ?_
      intro z hz; rw [mem_foldr_fn_iff] at hz; rw [mem_foldr_allNames_iff]
      rcases hz with ⟨p, hp, hzp⟩; exact ⟨p, hp, ih p.2 (size_lt_case_of_mem hp) hzp⟩

end Term

namespace Msg

variable {Name : Type u} {Label : Type v} [DecidableEq Name]

/-- Finset of all free and bound names occurring in a buffered message. -/
def allNames : Msg Name Label → Finset Name | .term M => M.allNames | .label _ => ∅

/-- Definitional unfolding of `Msg.allNames`. -/
theorem allNames_def (m : Msg Name Label) :
    m.allNames = match m with | .term M => M.allNames | .label _ => ∅ := by cases m <;> rfl

@[simp] theorem allNames_term (M : Term Name Label) :
    (Msg.term M : Msg Name Label).allNames = M.allNames := by rw [allNames]

@[simp] theorem allNames_label (ℓ : Label) :
    (Msg.label ℓ : Msg Name Label).allNames = ∅ := by rw [allNames]

/-- Every free name of a buffered message lies in `m.allNames`. -/
theorem fn_subset_allNames (m : Msg Name Label) : m.fn ⊆ m.allNames := by
  cases m with
  | term M => simp only [fn_term, allNames_term]; exact Term.fn_subset_allNames M
  | label _ => simp

end Msg

namespace Conf

variable {Name : Type u} {Label : Type v} [DecidableEq Name]

/-- Finset of all free and bound names occurring in a Concurrent GV configuration. -/
def allNames : Conf Name Label → Finset Name
  | .thread _ M => M.allNames
  | .par C D => C.allNames ∪ D.allNames
  | .res x y ms C => insert x (insert y ((ms.foldr (fun m acc ↦ m.allNames ∪ acc) ∅) ∪ C.allNames))
  | .esub C M x => insert x (C.allNames ∪ M.allNames)

/-- Definitional unfolding of `Conf.allNames`. -/
theorem allNames_def (C : Conf Name Label) :
    C.allNames = match C with
      | .thread _ M => M.allNames | .par C₁ C₂ => C₁.allNames ∪ C₂.allNames
      | .res x y ms C₁ =>
        insert x (insert y ((ms.foldr (fun m acc ↦ m.allNames ∪ acc) ∅) ∪ C₁.allNames))
      | .esub C₁ M x => insert x (C₁.allNames ∪ M.allNames) := by cases C <;> rfl

@[simp] theorem allNames_thread (φ : Marker) (M : Term Name Label) :
    (Conf.thread φ M).allNames = M.allNames := by rw [allNames]

@[simp] theorem allNames_par (C D : Conf Name Label) :
    (Conf.par C D).allNames = C.allNames ∪ D.allNames := by rw [allNames]

@[simp] theorem allNames_res (x y : Name) (ms : List (Msg Name Label)) (C : Conf Name Label) :
    (Conf.res x y ms C).allNames =
      insert x (insert y ((ms.foldr (fun m acc ↦ m.allNames ∪ acc) ∅) ∪ C.allNames)) := by
  rw [allNames]

@[simp] theorem allNames_esub (C : Conf Name Label) (M : Term Name Label) (x : Name) :
    (Conf.esub C M x).allNames = insert x (C.allNames ∪ M.allNames) := by rw [allNames]

private theorem foldr_msg_fn_subset_allNames (ms : List (Msg Name Label)) :
    (ms.foldr (fun (m : Msg Name Label) (acc : Finset Name) ↦ m.fn ∪ acc) ∅ : Finset Name) ⊆
      ms.foldr (fun (m : Msg Name Label) (acc : Finset Name) ↦ m.allNames ∪ acc) ∅ := by
  induction ms with
  | nil => exact Finset.Subset.rfl
  | cons m _ ih => exact Finset.union_subset_union (Msg.fn_subset_allNames m) ih

/-- Every free name of a Concurrent GV configuration lies in `C.allNames`. -/
theorem fn_subset_allNames (C : Conf Name Label) : C.fn ⊆ C.allNames := by
  induction C with
  | thread _ M => simp only [fn_thread, allNames_thread]; exact Term.fn_subset_allNames M
  | par _ _ ihC ihD => simp only [fn_par, allNames_par]; exact Finset.union_subset_union ihC ihD
  | res x y ms C ih =>
    simp only [fn_res, allNames_res]
    refine ((Finset.erase_subset y _).trans (Finset.erase_subset x _)).trans ?_
    exact (Finset.union_subset_union (foldr_msg_fn_subset_allNames ms) ih).trans
      ((Finset.subset_insert y _).trans (Finset.subset_insert x _))
  | esub C M x ih =>
    simp only [fn_esub, allNames_esub]
    exact Finset.union_subset
      (((Finset.erase_subset x _).trans ih).trans
        (Finset.subset_union_left.trans (Finset.subset_insert x _)))
      ((Term.fn_subset_allNames M).trans
        (Finset.subset_union_right.trans (Finset.subset_insert x _)))

end Conf

/-! ### Type and Environment Translation -/

section TypeTranslation

variable {Name : Type u} {Label : Type v} {RecVar : Type w}

mutual
  /-- Translate a Concurrent GV value type into an APCP `PriorityType` with priority `0` on
  all communication constructors. -/
  def encType : GVType Label → PriorityType Label RecVar
    | .prod T U => .tensor 0 (.parr 0 (encType T) .unit) (.parr 0 (encType U) .unit)
    | .lolli T U => .parr 0 (.tensor 0 (encType T).dual .unit) (encType U)
    | .unit => .unit
    | .session S => encSessionType S
  termination_by T => sizeOf T

  /-- Translate a Concurrent GV session type into an APCP `PriorityType` with priority `0` on
  all communication constructors. -/
  def encSessionType : GVSessionType Label → PriorityType Label RecVar
    | .send T S => .parr 0 (.tensor 0 (encType T).dual .unit) (encSessionType S)
    | .recv T S => .tensor 0 (.parr 0 (encType T) .unit) (encSessionType S)
    | .select bs => .branch 0 (encSessionTypeBranches bs)
    | .branch bs => .select 0 (encSessionTypeBranches bs)
    | .sessEnd => .unit
  termination_by S => sizeOf S

  private def encSessionTypeBranches :
      List (Label × GVSessionType Label) → List (Label × PriorityType Label RecVar)
    | [] => []
    | (ℓ, S) :: bs => (ℓ, encSessionType S) :: encSessionTypeBranches bs
  termination_by bs => sizeOf bs
end

private theorem encSessionTypeBranches_eq (bs : List (Label × GVSessionType Label)) :
    (encSessionTypeBranches bs : List (Label × PriorityType Label RecVar)) =
      bs.map (Prod.map id encSessionType) := by
  induction bs with
  | nil => rw [encSessionTypeBranches]; rfl
  | cons p bs ih => rcases p with ⟨ℓ, S⟩; rw [encSessionTypeBranches]; simp [ih]

@[simp] theorem encType_prod (T U : GVType Label) :
    (encType (.prod T U) : PriorityType Label RecVar) =
      .tensor 0 (.parr 0 (encType T) .unit) (.parr 0 (encType U) .unit) := by rw [encType]

@[simp] theorem encType_lolli (T U : GVType Label) :
    (encType (.lolli T U) : PriorityType Label RecVar) =
      .parr 0 (.tensor 0 (encType T).dual .unit) (encType U) := by rw [encType]

@[simp] theorem encType_unit :
    (encType (.unit : GVType Label) : PriorityType Label RecVar) = .unit := by rw [encType]

@[simp] theorem encType_session (S : GVSessionType Label) :
    (encType (.session S) : PriorityType Label RecVar) = encSessionType S := by rw [encType]

/-- Definitional unfolding of `ConcurrentGV.encType`. -/
theorem encType_def (T : GVType Label) :
    (encType T : PriorityType Label RecVar) = match T with
      | .prod T₁ T₂ => .tensor 0 (.parr 0 (encType T₁) .unit) (.parr 0 (encType T₂) .unit)
      | .lolli T₁ T₂ => .parr 0 (.tensor 0 (encType T₁).dual .unit) (encType T₂)
      | .unit => .unit
      | .session S => encSessionType S := by cases T <;> simp

@[simp] theorem encSessionType_send (T : GVType Label) (S : GVSessionType Label) :
    (encSessionType (.send T S) : PriorityType Label RecVar) =
      .parr 0 (.tensor 0 (encType T).dual .unit) (encSessionType S) := by rw [encSessionType]

@[simp] theorem encSessionType_recv (T : GVType Label) (S : GVSessionType Label) :
    (encSessionType (.recv T S) : PriorityType Label RecVar) =
      .tensor 0 (.parr 0 (encType T) .unit) (encSessionType S) := by rw [encSessionType]

@[simp] theorem encSessionType_select (bs : List (Label × GVSessionType Label)) :
    (encSessionType (.select bs) : PriorityType Label RecVar) =
      .branch 0 (bs.map (Prod.map id encSessionType)) := by
  rw [encSessionType, encSessionTypeBranches_eq]

@[simp] theorem encSessionType_branch (bs : List (Label × GVSessionType Label)) :
    (encSessionType (.branch bs) : PriorityType Label RecVar) =
      .select 0 (bs.map (Prod.map id encSessionType)) := by
  rw [encSessionType, encSessionTypeBranches_eq]

@[simp] theorem encSessionType_sessEnd :
    (encSessionType (.sessEnd : GVSessionType Label) : PriorityType Label RecVar) = .unit := by
  rw [encSessionType]

/-- Definitional unfolding of `ConcurrentGV.encSessionType`. -/
theorem encSessionType_def (S : GVSessionType Label) :
    (encSessionType S : PriorityType Label RecVar) = match S with
      | .send T S' => .parr 0 (.tensor 0 (encType T).dual .unit) (encSessionType S')
      | .recv T S' => .tensor 0 (.parr 0 (encType T) .unit) (encSessionType S')
      | .select bs => .branch 0 (bs.map (Prod.map id encSessionType))
      | .branch bs => .select 0 (bs.map (Prod.map id encSessionType))
      | .sessEnd => .unit := by cases S <;> simp

private theorem map_encSessionType_dual (bs : List (Label × GVSessionType Label))
    (ih : ∀ p ∈ bs,
      (encSessionType p.2 : PriorityType Label RecVar).dual = encSessionType p.2.dual) :
    (bs.map (Prod.map id (encSessionType (RecVar := RecVar)))).map
        (Prod.map id (PriorityType.dual (RecVar := RecVar))) =
      (bs.map (Prod.map id GVSessionType.dual)).map
        (Prod.map id (encSessionType (RecVar := RecVar))) := by
  induction bs with | nil => rfl | cons p bs' ihbs =>
    rcases p with ⟨ℓ, S⟩
    have hS : (encSessionType S : PriorityType Label RecVar).dual = encSessionType S.dual :=
      ih (ℓ, S) (by simp)
    simp only [List.map_cons, Prod.map_apply, id_eq]
    rw [hS, ihbs (fun q hq ↦ ih q (by simp [hq]))]

/-- Session type translation commutes with session duality. -/
theorem encSessionType_dual (S : GVSessionType Label) :
    (encSessionType S : PriorityType Label RecVar).dual = encSessionType S.dual := by
  match S with
  | .send _ S' => simp [encSessionType_dual S']
  | .recv _ S' => simp [encSessionType_dual S']
  | .select bs =>
    simp only [encSessionType_select, PriorityType.dual_branch, GVSessionType.dual_select,
      encSessionType_branch]
    congr 1; exact map_encSessionType_dual bs fun p _ ↦ encSessionType_dual p.2
  | .branch bs =>
    simp only [encSessionType_branch, PriorityType.dual_select, GVSessionType.dual_branch,
      encSessionType_select]
    congr 1; exact map_encSessionType_dual bs fun p _ ↦ encSessionType_dual p.2
  | .sessEnd => simp
termination_by sizeOf S
decreasing_by
  all_goals simp_wf
  · have := List.sizeOf_lt_of_mem (by assumption); have : sizeOf p.2 < sizeOf p := by cases p; simp
    omega
  · have := List.sizeOf_lt_of_mem (by assumption); have : sizeOf p.2 < sizeOf p := by cases p; simp
    omega

private lemma keys_map_encType_entries (entries : List (Sigma fun _ : Name ↦ GVType Label)) :
    (entries.map (Sigma.map id (fun _ ↦ (encType : GVType Label → PriorityType Label RecVar)) :
      Sigma (fun _ : Name ↦ GVType Label) →
        Sigma (fun _ : Name ↦ PriorityType Label RecVar))).keys = entries.keys := by
  simp only [List.keys, List.map_map]
  exact List.map_congr_left fun p _ ↦ by rcases p with ⟨_, _⟩; rfl

/-- Pointwise translation of a Concurrent GV linear typing environment into an APCP linear
context. -/
def encEnv (Γ : GVEnv Name Label) : LinCtx Name Label RecVar :=
  Γ.liftOn
    (fun s ↦ AList.toFinmap
      ⟨s.entries.map (Sigma.map id (fun _ ↦ (encType : GVType Label → PriorityType Label RecVar)) :
        Sigma (fun _ : Name ↦ GVType Label) → Sigma (fun _ : Name ↦ PriorityType Label RecVar)),
        by rw [List.NodupKeys, keys_map_encType_entries]; exact s.nodupKeys⟩)
    (fun _ _ p ↦ AList.toFinmap_eq.2 (p.map _))

/-- Definitional unfolding of `ConcurrentGV.encEnv`. -/
theorem encEnv_def (Γ : GVEnv Name Label) :
    (encEnv Γ : LinCtx Name Label RecVar) =
      Γ.liftOn
        (fun s ↦ AList.toFinmap
          ⟨s.entries.map (Sigma.map id (fun _ ↦
            (encType : GVType Label → PriorityType Label RecVar)) :
            Sigma (fun _ : Name ↦ GVType Label) →
              Sigma (fun _ : Name ↦ PriorityType Label RecVar)),
            by rw [List.NodupKeys, keys_map_encType_entries]; exact s.nodupKeys⟩)
        (fun _ _ p ↦ AList.toFinmap_eq.2 (p.map _)) := by rw [encEnv]

private lemma dlookup_map_encType_entries [DecidableEq Name]
    (entries : List (Sigma fun _ : Name ↦ GVType Label)) (x : Name) :
    List.dlookup x
      (entries.map (Sigma.map id (fun _ ↦ (encType : GVType Label → PriorityType Label RecVar)) :
        Sigma (fun _ : Name ↦ GVType Label) →
          Sigma (fun _ : Name ↦ PriorityType Label RecVar))) =
      (List.dlookup x entries).map encType := by
  induction entries with | nil => rfl | cons e _ ih =>
    rcases e with ⟨k, _⟩
    simp only [List.map_cons, Sigma.map_mk, id_eq, List.dlookup]
    split_ifs with h <;> [subst h; skip] <;> [rfl; exact ih]

@[simp] theorem lookup_encEnv [DecidableEq Name] (Γ : GVEnv Name Label) (x : Name) :
    (encEnv (RecVar := RecVar) Γ).lookup x = (Γ.lookup x).map encType := by
  induction Γ using Finmap.induction_on with | H s =>
    simp only [encEnv, Finmap.liftOn_toFinmap, Finmap.lookup_toFinmap]
    exact dlookup_map_encType_entries s.entries x

@[simp] theorem mem_encEnv {Γ : GVEnv Name Label} {x : Name} :
    x ∈ (encEnv (RecVar := RecVar) Γ) ↔ x ∈ Γ := by
  classical
  have h₁ : x ∈ (encEnv (RecVar := RecVar) Γ) ↔ (encEnv (RecVar := RecVar) Γ).lookup x ≠ none :=
    by rw [ne_eq, Finmap.lookup_eq_none, not_not]
  have h₂ : x ∈ Γ ↔ Γ.lookup x ≠ none := by rw [ne_eq, Finmap.lookup_eq_none, not_not]
  rw [h₁, h₂, lookup_encEnv]; cases Γ.lookup x <;> simp

@[simp] theorem keys_encEnv (Γ : GVEnv Name Label) :
    (encEnv (RecVar := RecVar) Γ).keys = Γ.keys := by
  classical
  ext x
  simp only [Finmap.mem_keys, mem_encEnv]

@[simp] theorem encEnv_empty :
    encEnv (∅ : GVEnv Name Label) = (∅ : LinCtx Name Label RecVar) := by
  classical
  exact Finmap.ext_lookup fun x ↦ by simp

@[simp] theorem encEnv_singleton (x : Name) (T : GVType Label) :
    encEnv (Finmap.singleton x T) =
      Finmap.singleton x (encType T : PriorityType Label RecVar) := by
  classical
  exact Finmap.ext_lookup fun y ↦ by
    by_cases h : y = x <;> [subst h; skip] <;> simp [Finmap.lookup_eq_none.mpr, *]

@[simp] theorem encEnv_insert [DecidableEq Name] (x : Name) (T : GVType Label)
    (Γ : GVEnv Name Label) :
    encEnv (Γ.insert x T) = (encEnv (RecVar := RecVar) Γ).insert x (encType T) :=
  Finmap.ext_lookup fun y ↦ by by_cases h : y = x <;> [subst h; skip] <;> simp [*]

@[simp] theorem encEnv_union [DecidableEq Name] (Γ₁ Γ₂ : GVEnv Name Label) :
    encEnv (Γ₁ ∪ Γ₂) = encEnv (RecVar := RecVar) Γ₁ ∪ encEnv Γ₂ :=
  Finmap.ext_lookup fun y ↦ by by_cases h : y ∈ Γ₁ <;> simp [h]

@[simp] theorem encEnv_erase [DecidableEq Name] (x : Name) (Γ : GVEnv Name Label) :
    encEnv (Γ.erase x) = (encEnv (RecVar := RecVar) Γ).erase x := by
  refine Finmap.ext_lookup fun y ↦ ?_
  by_cases h : y = x <;> [subst h; skip] <;> simp [Finmap.lookup_erase_ne, *]

@[simp] theorem disjoint_encEnv_iff (Γ₁ Γ₂ : GVEnv Name Label) :
    (encEnv (RecVar := RecVar) Γ₁).Disjoint (encEnv Γ₂) ↔ Γ₁.Disjoint Γ₂ := by
  classical
  simp [Finmap.Disjoint]

/-- Lookup in `dualEnv (encEnv Γ)` maps each type `T` to `(encType T).dual`. -/
theorem lookup_dualEnv_encEnv [DecidableEq Name] (Γ : GVEnv Name Label) (x : Name) :
    (dualEnv (encEnv (RecVar := RecVar) Γ)).lookup x =
      (Γ.lookup x).map (fun T ↦ (encType T).dual) := by
  simp [Option.map_map, Function.comp_def]

/-- Membership in `dualEnv (encEnv Γ)` coincides with membership in `Γ`. -/
theorem mem_dualEnv_encEnv {Γ : GVEnv Name Label} {x : Name} :
    x ∈ dualEnv (encEnv (RecVar := RecVar) Γ) ↔ x ∈ Γ := by
  rw [dualEnv_def, mem_mapLinCtx, mem_encEnv]

end TypeTranslation

/-! ### Sequential Fresh-Binder Helper -/

section FreshBinders

variable {Name : Type u} [DecidableEq Name] [Infinite Name]

/-- Cumulative avoidance finset after choosing `n` sequential fresh names via
`PaperLib.APCP.freshName` starting from `avoid`. -/
noncomputable def freshFinset (avoid : Finset Name) : ℕ → Finset Name
  | 0 => avoid
  | n + 1 => let s := freshFinset avoid n; insert (PaperLib.APCP.freshName s) s

/-- The `n`-th sequential fresh name generated via `PaperLib.APCP.freshName` outside `avoid`. -/
noncomputable def freshAt (avoid : Finset Name) (n : ℕ) : Name :=
  PaperLib.APCP.freshName (freshFinset avoid n)

/-- Definitional unfolding of `ConcurrentGV.freshFinset`. -/
theorem freshFinset_def (avoid : Finset Name) (n : ℕ) :
    freshFinset avoid n = match n with
      | 0 => avoid
      | k + 1 => let s := freshFinset avoid k; insert (PaperLib.APCP.freshName s) s := by
  cases n <;> rfl

@[simp] theorem freshFinset_zero (avoid : Finset Name) : freshFinset avoid 0 = avoid := by
  rw [freshFinset]

@[simp] theorem freshFinset_succ (avoid : Finset Name) (n : ℕ) :
    freshFinset avoid (n + 1) =
      insert (PaperLib.APCP.freshName (freshFinset avoid n)) (freshFinset avoid n) := by
  rw [freshFinset]

/-- Definitional unfolding of `ConcurrentGV.freshAt`. -/
theorem freshAt_def (avoid : Finset Name) (n : ℕ) :
    freshAt avoid n = PaperLib.APCP.freshName (freshFinset avoid n) := by rw [freshAt]

/-- The `0`-th sequential fresh name equals `PaperLib.APCP.freshName avoid`. -/
theorem freshAt_zero (avoid : Finset Name) : freshAt avoid 0 = PaperLib.APCP.freshName avoid := by
  rw [freshAt_def, freshFinset_zero]

/-- Sequential avoidance finsets are monotone in the step index. -/
theorem freshFinset_mono (avoid : Finset Name) {m n : ℕ} (h : m ≤ n) :
    freshFinset avoid m ⊆ freshFinset avoid n := by
  induction h with | refl => exact Finset.Subset.rfl | step _ ih =>
    exact ih.trans (Finset.subset_insert _ _)

/-- The initial avoidance set `avoid` is contained in every `freshFinset avoid n`. -/
theorem subset_freshFinset (avoid : Finset Name) (n : ℕ) : avoid ⊆ freshFinset avoid n := by
  simpa using freshFinset_mono avoid (Nat.zero_le n)

/-- Every earlier fresh name `freshAt avoid i` (`i < n`) belongs to `freshFinset avoid n`. -/
theorem freshAt_mem_freshFinset (avoid : Finset Name) {i n : ℕ} (h : i < n) :
    freshAt avoid i ∈ freshFinset avoid n := by
  refine freshFinset_mono avoid h ?_
  rw [freshFinset_succ, freshAt_def]; exact Finset.mem_insert_self _ _

/-- The `n`-th fresh name avoids `freshFinset avoid n`. -/
theorem freshAt_notMem_freshFinset (avoid : Finset Name) (n : ℕ) :
    freshAt avoid n ∉ freshFinset avoid n := by
  rw [freshAt_def]; exact PaperLib.APCP.freshName_notMem _

/-- Every sequential fresh name `freshAt avoid n` lies outside `avoid`. -/
theorem freshAt_notMem (avoid : Finset Name) (n : ℕ) : freshAt avoid n ∉ avoid :=
  fun hm ↦ freshAt_notMem_freshFinset avoid n (subset_freshFinset avoid n hm)

/-- Any element of `avoid` is distinct from `freshAt avoid n`. -/
theorem freshAt_ne_of_mem {avoid : Finset Name} (n : ℕ) {x : Name} (hx : x ∈ avoid) :
    freshAt avoid n ≠ x := fun heq ↦ freshAt_notMem avoid n (heq ▸ hx)

/-- Sequential fresh name generation `freshAt avoid` is injective in the index. -/
theorem freshAt_inj (avoid : Finset Name) : Function.Injective (freshAt avoid) := by
  intro i j hij
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact absurd (hij ▸ freshAt_mem_freshFinset avoid hlt) (freshAt_notMem_freshFinset avoid j)
  · rfl
  · exact absurd (hij.symm ▸ freshAt_mem_freshFinset avoid hgt) (freshAt_notMem_freshFinset avoid i)

/-- Distinct indices yield distinct sequential fresh names. -/
theorem freshAt_ne (avoid : Finset Name) {i j : ℕ} (hij : i ≠ j) :
    freshAt avoid i ≠ freshAt avoid j := (freshAt_inj avoid).ne hij

end FreshBinders

/-! ### Term, Case-Branch, Buffer, and Configuration Translation -/

section DerivationTranslation

mutual
  /-- Derivation-indexed translation of Concurrent GV terms into APCP processes, providing the
  term's result on `z`. -/
  noncomputable def encTerm {Name : Type u} {Label : Type v} {RecVar : Type w}
      [DecidableEq Name] [Infinite Name] :
      {Γ : GVEnv Name Label} → {M : Term Name Label} → {T : GVType Label} →
      Name → TermDeriv Γ M T → APCP.Proc Name Label RecVar
    | _, _, _, z, .var x _ => .fwd x z
    | _, _, _, _, .unit => .nil
    | Γ, _, _, z, .abs x _ _ _ (M := M) d =>
      let n := freshAt (insert z (Γ.keys ∪ (Term.lam x M).allNames))
      .input z (n 0) (n 1) (.fwdRes (n 2) x
        (.par (.stdRes (n 3) (n 4) (.output (n 0) (n 2) (n 3))) (encTerm (n 1) d)))
    | _, _, _, z, .app (Γ := Γ) (Δ := Δ) _ (M := M) (N := N) dM dN =>
      let n := freshAt (insert z ((Γ ∪ Δ).keys ∪ (Term.app M N).allNames))
      .stdRes (n 0) (n 1) (.par (encTerm (n 0) dM)
        (.stdRes (n 2) (n 3) (.par (.output (n 1) (n 2) z)
          (.input (n 3) (n 4) (n 5) (encTerm (n 4) dN)))))
    | _, _, _, z, .pair (Γ := Γ) (Δ := Δ) _ (M := M) (N := N) dM dN =>
      let n := freshAt (insert z ((Γ ∪ Δ).keys ∪ (Term.pair M N).allNames))
      .stdRes (n 0) (n 1) (.stdRes (n 2) (n 3) (.par (.output z (n 0) (n 2))
        (.par (.input (n 1) (n 4) (n 5) (encTerm (n 4) dM))
          (.input (n 3) (n 6) (n 7) (encTerm (n 6) dN)))))
    | _, _, _, z, .split (Γ := Γ) (Δ := Δ) _ x y _ _ _ (M := M) (N := N) dM dN =>
      let n := freshAt (insert z ((Γ ∪ Δ).keys ∪ (Term.letPair x y M N).allNames))
      .stdRes (n 0) (n 1) (.par (encTerm (n 0) dM) (.input (n 1) (n 2) (n 3)
        (.fwdRes (n 4) x (.fwdRes (n 5) y (.par (.stdRes (n 6) (n 7) (.output (n 2) (n 4) (n 6)))
          (.par (.stdRes (n 8) (n 9) (.output (n 3) (n 5) (n 8))) (encTerm z dN)))))))
    | _, _, _, z, .newChan _ =>
      let n := freshAt ({z} : Finset Name)
      let pairEnc : APCP.Proc Name Label RecVar :=
        .stdRes (n 8) (n 9) (.stdRes (n 10) (n 11) (.par (.output z (n 8) (n 10))
          (.par (.input (n 9) (n 12) (n 13) (.fwd (n 6) (n 12)))
            (.input (n 11) (n 14) (n 15) (.fwd (n 7) (n 14))))))
      .stdRes (n 0) (n 1) (.par (.stdRes (n 2) (n 3) (.output (n 0) (n 2) (n 3)))
        (.input (n 1) (n 4) (n 5) (.stdRes (n 6) (n 7) pairEnc)))
    | Γ, _, _, z, .spawn (M := M) d =>
      let n := freshAt (insert z (Γ.keys ∪ (Term.spawn M).allNames))
      .stdRes (n 0) (n 1) (.par (encTerm (n 0) d) (.input (n 1) (n 2) (n 3)
        (.par (.stdRes (n 4) (n 5) (.output (n 2) (n 4) (n 5)))
          (.stdRes (n 6) (n 7) (.output (n 3) z (n 6))))))
    | _, _, _, z, .endL _ _ d => encTerm z d
    | _, _, _, _, .endR _ => .nil
    | Γ, _, _, z, .send (M := M) d =>
      let n := freshAt (insert z (Γ.keys ∪ (Term.send M).allNames))
      .stdRes (n 0) (n 1) (.par (encTerm (n 0) d) (.input (n 1) (n 2) (n 3) (.stdRes (n 4) (n 5)
        (.par (.stdRes (n 6) (n 7) (.output (n 3) (n 4) (n 6)))
          (.stdRes (n 8) (n 9) (.par (.output (n 5) (n 2) (n 8)) (.fwd (n 9) z)))))))
    | Γ, _, _, z, .recv (M := M) d =>
      let n := freshAt (insert z (Γ.keys ∪ (Term.recv M).allNames))
      .stdRes (n 0) (n 1) (.par (encTerm (n 0) d) (.input (n 1) (n 2) (n 3)
        (.stdRes (n 4) (n 5) (.par (.output z (n 2) (n 4))
          (.input (n 5) (n 6) (n 7) (.fwd (n 3) (n 6)))))))
    | Γ, _, _, z, .select j _ _ (M := M) d =>
      let n := freshAt (insert z (Γ.keys ∪ (Term.select j M).allNames))
      .stdRes (n 0) (n 1) (.par (encTerm (n 0) d)
        (.stdRes (n 2) (n 3) (.par (.select (n 1) (n 2) j) (.fwd (n 3) z))))
    | _, _, _, z, .case (Γ := Γ) (Δ := Δ) _ (M := M) (bsM := bsM) dM dbs =>
      let s := insert z ((Γ ∪ Δ).keys ∪ (Term.case M bsM).allNames)
      let n := freshAt s
      .stdRes (n 0) (n 1) (.par (encTerm (n 0) dM)
        (.branch (n 1) (n 2) (encCaseBranches z (n 2) (insert (n 0) (insert (n 1) s)) dbs)))
    | _, _, _, z, .sub (Γ := Γ) (Δ := Δ) _ x _ _ (M := M) (N := N) dM dN =>
      let n := freshAt (insert z ((Γ ∪ Δ).keys ∪ (Term.esub M N x).allNames))
      .fwdRes x (n 0) (.par (encTerm z dM) (encTerm (n 0) dN))
    | _, _, _, z, .sendp (Γ := Γ) (Δ := Δ) _ (M := M) (N := N) dM dN =>
      let n := freshAt (insert z ((Γ ∪ Δ).keys ∪ (Term.sendp M N).allNames))
      .stdRes (n 0) (n 1) (.par (.input (n 0) (n 2) (n 3) (encTerm (n 2) dM))
        (.stdRes (n 4) (n 5) (.par (encTerm (n 4) dN)
          (.stdRes (n 6) (n 7) (.par (.output (n 5) (n 1) (n 6)) (.fwd (n 7) z))))))

  /-- Derivation-indexed translation of Concurrent GV `case` branches into labelled APCP
  branches, each translating `N c` on `z`. -/
  noncomputable def encCaseBranches {Name : Type u} {Label : Type v} {RecVar : Type w}
      [DecidableEq Name] [Infinite Name] :
      {Δ : GVEnv Name Label} → {U : GVType Label} →
      {bsS : List (Label × GVSessionType Label)} → {bsM : List (Label × Term Name Label)} →
      Name → Name → Finset Name → CaseDerivs Δ U bsS bsM →
        List (Label × APCP.Proc Name Label RecVar)
    | _, _, _, _, _, _, _, .nil => []
    | Δ, _, _, _, z, c, avoid, .cons (ℓ := ℓ) (N := N) dN dbs =>
      let n := freshAt (insert z (insert c (avoid ∪ Δ.keys ∪ N.allNames)))
      (ℓ, .stdRes (n 0) (n 1) (.par (encTerm (n 0) dN)
        (.stdRes (n 2) (n 3) (.par (.output (n 1) (n 2) z)
          (.input (n 3) (n 4) (n 5) (.fwd c (n 4))))))) ::
        encCaseBranches z c avoid dbs
end

section TermTranslationAPI

variable {Name : Type u} {Label : Type v} {RecVar : Type w} [DecidableEq Name] [Infinite Name]

@[simp] theorem encTerm_var (x : Name) (T : GVType Label) (z : Name) :
    (encTerm z (.var x T) : APCP.Proc Name Label RecVar) = .fwd x z := by rw [encTerm]

@[simp] theorem encTerm_unit (z : Name) :
    (encTerm z (TermDeriv.unit : TermDeriv (∅ : GVEnv Name Label) .unit .unit) :
      APCP.Proc Name Label RecVar) = .nil := by rw [encTerm]

@[simp] theorem encTerm_abs {Γ : GVEnv Name Label} (x : Name) (hx : x ∉ Γ)
    (T U : GVType Label) {M : Term Name Label} (d : TermDeriv (Γ.insert x T) M U) (z : Name) :
    (encTerm z (.abs x hx T U d) : APCP.Proc Name Label RecVar) =
      let n := freshAt (insert z (Γ.keys ∪ (Term.lam x M).allNames))
      .input z (n 0) (n 1) (.fwdRes (n 2) x
        (.par (.stdRes (n 3) (n 4) (.output (n 0) (n 2) (n 3))) (encTerm (n 1) d))) := by
  rw [encTerm]

@[simp] theorem encTerm_app {Γ Δ : GVEnv Name Label} (hdisj : Γ.Disjoint Δ)
    {M N : Term Name Label} {T U : GVType Label} (dM : TermDeriv Γ M (.lolli T U))
    (dN : TermDeriv Δ N T) (z : Name) :
    (encTerm z (.app hdisj dM dN) : APCP.Proc Name Label RecVar) =
      let n := freshAt (insert z ((Γ ∪ Δ).keys ∪ (Term.app M N).allNames))
      .stdRes (n 0) (n 1) (.par (encTerm (n 0) dM)
        (.stdRes (n 2) (n 3) (.par (.output (n 1) (n 2) z)
          (.input (n 3) (n 4) (n 5) (encTerm (n 4) dN))))) := by rw [encTerm]

@[simp] theorem encTerm_pair {Γ Δ : GVEnv Name Label} (hdisj : Γ.Disjoint Δ)
    {M N : Term Name Label} {T U : GVType Label} (dM : TermDeriv Γ M T)
    (dN : TermDeriv Δ N U) (z : Name) :
    (encTerm z (.pair hdisj dM dN) : APCP.Proc Name Label RecVar) =
      let n := freshAt (insert z ((Γ ∪ Δ).keys ∪ (Term.pair M N).allNames))
      .stdRes (n 0) (n 1) (.stdRes (n 2) (n 3) (.par (.output z (n 0) (n 2))
        (.par (.input (n 1) (n 4) (n 5) (encTerm (n 4) dM))
          (.input (n 3) (n 6) (n 7) (encTerm (n 6) dN))))) := by rw [encTerm]

@[simp] theorem encTerm_split {Γ Δ : GVEnv Name Label} (hdisj : Γ.Disjoint Δ) (x y : Name)
    (hxy : x ≠ y) (hx : x ∉ Δ) (hy : y ∉ Δ) {M N : Term Name Label} {T T' U : GVType Label}
    (dM : TermDeriv Γ M (.prod T T')) (dN : TermDeriv ((Δ.insert x T).insert y T') N U)
    (z : Name) :
    (encTerm z (.split hdisj x y hxy hx hy dM dN) : APCP.Proc Name Label RecVar) =
      let n := freshAt (insert z ((Γ ∪ Δ).keys ∪ (Term.letPair x y M N).allNames))
      .stdRes (n 0) (n 1) (.par (encTerm (n 0) dM) (.input (n 1) (n 2) (n 3)
        (.fwdRes (n 4) x (.fwdRes (n 5) y (.par (.stdRes (n 6) (n 7) (.output (n 2) (n 4) (n 6)))
          (.par (.stdRes (n 8) (n 9) (.output (n 3) (n 5) (n 8))) (encTerm z dN))))))) := by
  rw [encTerm]

@[simp] theorem encTerm_newChan (S : GVSessionType Label) (z : Name) :
    (encTerm z (.newChan S : TermDeriv (∅ : GVEnv Name Label) .newChan _) :
      APCP.Proc Name Label RecVar) =
      let n := freshAt ({z} : Finset Name)
      let pairEnc : APCP.Proc Name Label RecVar :=
        .stdRes (n 8) (n 9) (.stdRes (n 10) (n 11) (.par (.output z (n 8) (n 10))
          (.par (.input (n 9) (n 12) (n 13) (.fwd (n 6) (n 12)))
            (.input (n 11) (n 14) (n 15) (.fwd (n 7) (n 14))))))
      .stdRes (n 0) (n 1) (.par (.stdRes (n 2) (n 3) (.output (n 0) (n 2) (n 3)))
        (.input (n 1) (n 4) (n 5) (.stdRes (n 6) (n 7) pairEnc))) := by rw [encTerm]

@[simp] theorem encTerm_spawn {Γ : GVEnv Name Label} {M : Term Name Label} {T : GVType Label}
    (d : TermDeriv Γ M (.prod .unit T)) (z : Name) :
    (encTerm z (.spawn d) : APCP.Proc Name Label RecVar) =
      let n := freshAt (insert z (Γ.keys ∪ (Term.spawn M).allNames))
      .stdRes (n 0) (n 1) (.par (encTerm (n 0) d) (.input (n 1) (n 2) (n 3)
        (.par (.stdRes (n 4) (n 5) (.output (n 2) (n 4) (n 5)))
          (.stdRes (n 6) (n 7) (.output (n 3) z (n 6)))))) := by rw [encTerm]

@[simp] theorem encTerm_endL {Γ : GVEnv Name Label} (x : Name) (hx : x ∉ Γ)
    {M : Term Name Label} {T : GVType Label} (d : TermDeriv Γ M T) (z : Name) :
    (encTerm z (.endL x hx d) : APCP.Proc Name Label RecVar) = encTerm z d := by rw [encTerm]

@[simp] theorem encTerm_endR (x z : Name) :
    (encTerm z (.endR x : TermDeriv (∅ : GVEnv Name Label) (.var x) (.session .sessEnd)) :
      APCP.Proc Name Label RecVar) = .nil := by rw [encTerm]

@[simp] theorem encTerm_send {Γ : GVEnv Name Label} {M : Term Name Label} {T : GVType Label}
    {S : GVSessionType Label} (d : TermDeriv Γ M (.prod T (.session (.send T S)))) (z : Name) :
    (encTerm z (.send d) : APCP.Proc Name Label RecVar) =
      let n := freshAt (insert z (Γ.keys ∪ (Term.send M).allNames))
      .stdRes (n 0) (n 1) (.par (encTerm (n 0) d) (.input (n 1) (n 2) (n 3) (.stdRes (n 4) (n 5)
        (.par (.stdRes (n 6) (n 7) (.output (n 3) (n 4) (n 6)))
          (.stdRes (n 8) (n 9) (.par (.output (n 5) (n 2) (n 8)) (.fwd (n 9) z))))))) := by
  rw [encTerm]

@[simp] theorem encTerm_recv {Γ : GVEnv Name Label} {M : Term Name Label} {T : GVType Label}
    {S : GVSessionType Label} (d : TermDeriv Γ M (.session (.recv T S))) (z : Name) :
    (encTerm z (.recv d) : APCP.Proc Name Label RecVar) =
      let n := freshAt (insert z (Γ.keys ∪ (Term.recv M).allNames))
      .stdRes (n 0) (n 1) (.par (encTerm (n 0) d) (.input (n 1) (n 2) (n 3)
        (.stdRes (n 4) (n 5) (.par (.output z (n 2) (n 4))
          (.input (n 5) (n 6) (n 7) (.fwd (n 3) (n 6))))))) := by rw [encTerm]

@[simp] theorem encTerm_select {Γ : GVEnv Name Label} (j : Label) {Sⱼ : GVSessionType Label}
    (bs : List (Label × GVSessionType Label)) (hj : (j, Sⱼ) ∈ bs) {M : Term Name Label}
    (d : TermDeriv Γ M (.session (.select bs))) (z : Name) :
    (encTerm z (.select j bs hj d) : APCP.Proc Name Label RecVar) =
      let n := freshAt (insert z (Γ.keys ∪ (Term.select j M).allNames))
      .stdRes (n 0) (n 1) (.par (encTerm (n 0) d)
        (.stdRes (n 2) (n 3) (.par (.select (n 1) (n 2) j) (.fwd (n 3) z)))) := by rw [encTerm]

@[simp] theorem encTerm_case {Γ Δ : GVEnv Name Label} (hdisj : Γ.Disjoint Δ)
    {M : Term Name Label} {bsS : List (Label × GVSessionType Label)}
    {bsM : List (Label × Term Name Label)} {U : GVType Label}
    (dM : TermDeriv Γ M (.session (.branch bsS))) (dbs : CaseDerivs Δ U bsS bsM) (z : Name) :
    (encTerm z (.case hdisj dM dbs) : APCP.Proc Name Label RecVar) =
      let s := insert z ((Γ ∪ Δ).keys ∪ (Term.case M bsM).allNames)
      let n := freshAt s
      .stdRes (n 0) (n 1) (.par (encTerm (n 0) dM)
        (.branch (n 1) (n 2) (encCaseBranches z (n 2) (insert (n 0) (insert (n 1) s)) dbs))) := by
  rw [encTerm]

@[simp] theorem encTerm_sub {Γ Δ : GVEnv Name Label} (hdisj : Γ.Disjoint Δ) (x : Name)
    (hxΓ : x ∉ Γ) (hxΔ : x ∉ Δ) {M N : Term Name Label} {T U : GVType Label}
    (dM : TermDeriv (Γ.insert x T) M U) (dN : TermDeriv Δ N T) (z : Name) :
    (encTerm z (.sub hdisj x hxΓ hxΔ dM dN) : APCP.Proc Name Label RecVar) =
      let n := freshAt (insert z ((Γ ∪ Δ).keys ∪ (Term.esub M N x).allNames))
      .fwdRes x (n 0) (.par (encTerm z dM) (encTerm (n 0) dN)) := by rw [encTerm]

@[simp] theorem encTerm_sendp {Γ Δ : GVEnv Name Label} (hdisj : Γ.Disjoint Δ)
    {M N : Term Name Label} {T : GVType Label} {S : GVSessionType Label}
    (dM : TermDeriv Γ M T) (dN : TermDeriv Δ N (.session (.send T S))) (z : Name) :
    (encTerm z (.sendp hdisj dM dN) : APCP.Proc Name Label RecVar) =
      let n := freshAt (insert z ((Γ ∪ Δ).keys ∪ (Term.sendp M N).allNames))
      .stdRes (n 0) (n 1) (.par (.input (n 0) (n 2) (n 3) (encTerm (n 2) dM))
        (.stdRes (n 4) (n 5) (.par (encTerm (n 4) dN)
          (.stdRes (n 6) (n 7) (.par (.output (n 5) (n 1) (n 6)) (.fwd (n 7) z)))))) := by
  rw [encTerm]

@[simp] theorem encCaseBranches_nil {Δ : GVEnv Name Label} {U : GVType Label}
    (z c : Name) (avoid : Finset Name) :
    (encCaseBranches z c avoid (CaseDerivs.nil : CaseDerivs Δ U [] []) :
      List (Label × APCP.Proc Name Label RecVar)) = [] := by rw [encCaseBranches]

@[simp] theorem encCaseBranches_cons {Δ : GVEnv Name Label} {U : GVType Label}
    {ℓ : Label} {S : GVSessionType Label} {N : Term Name Label}
    {bsS : List (Label × GVSessionType Label)} {bsM : List (Label × Term Name Label)}
    (dN : TermDeriv Δ N (.lolli (.session S) U)) (dbs : CaseDerivs Δ U bsS bsM)
    (z c : Name) (avoid : Finset Name) :
    (encCaseBranches z c avoid (.cons (ℓ := ℓ) dN dbs) :
      List (Label × APCP.Proc Name Label RecVar)) =
      let n := freshAt (insert z (insert c (avoid ∪ Δ.keys ∪ N.allNames)))
      (ℓ, .stdRes (n 0) (n 1) (.par (encTerm (n 0) dN)
        (.stdRes (n 2) (n 3) (.par (.output (n 1) (n 2) z)
          (.input (n 3) (n 4) (n 5) (.fwd c (n 4))))))) ::
        encCaseBranches z c avoid dbs := by rw [encCaseBranches]

/-- Transporting `encTerm` along an environment equality leaves the translation unchanged. -/
theorem encTerm_cast {Γ Γ' : GVEnv Name Label} {M : Term Name Label} {T : GVType Label}
    (h : Γ = Γ') (z : Name) (d : TermDeriv Γ M T) :
    (encTerm z (h ▸ d) : APCP.Proc Name Label RecVar) = encTerm z d := by subst h; rfl

/-- Definitional unfolding of `ConcurrentGV.encTerm`. -/
theorem encTerm_def {Γ : GVEnv Name Label} {M : Term Name Label} {T : GVType Label}
    (z : Name) (d : TermDeriv Γ M T) :
    (encTerm z d : APCP.Proc Name Label RecVar) =
      match Γ, M, T, d with
      | _, _, _, .var x _ => .fwd x z
      | _, _, _, .unit => .nil
      | Γ, _, _, .abs x _ _ _ (M := M) d =>
        let n := freshAt (insert z (Γ.keys ∪ (Term.lam x M).allNames))
        .input z (n 0) (n 1) (.fwdRes (n 2) x
          (.par (.stdRes (n 3) (n 4) (.output (n 0) (n 2) (n 3))) (encTerm (n 1) d)))
      | _, _, _, .app (Γ := Γ) (Δ := Δ) _ (M := M) (N := N) dM dN =>
        let n := freshAt (insert z ((Γ ∪ Δ).keys ∪ (Term.app M N).allNames))
        .stdRes (n 0) (n 1) (.par (encTerm (n 0) dM)
          (.stdRes (n 2) (n 3) (.par (.output (n 1) (n 2) z)
            (.input (n 3) (n 4) (n 5) (encTerm (n 4) dN)))))
      | _, _, _, .pair (Γ := Γ) (Δ := Δ) _ (M := M) (N := N) dM dN =>
        let n := freshAt (insert z ((Γ ∪ Δ).keys ∪ (Term.pair M N).allNames))
        .stdRes (n 0) (n 1) (.stdRes (n 2) (n 3) (.par (.output z (n 0) (n 2))
          (.par (.input (n 1) (n 4) (n 5) (encTerm (n 4) dM))
            (.input (n 3) (n 6) (n 7) (encTerm (n 6) dN)))))
      | _, _, _, .split (Γ := Γ) (Δ := Δ) _ x y _ _ _ (M := M) (N := N) dM dN =>
        let n := freshAt (insert z ((Γ ∪ Δ).keys ∪ (Term.letPair x y M N).allNames))
        .stdRes (n 0) (n 1) (.par (encTerm (n 0) dM) (.input (n 1) (n 2) (n 3)
          (.fwdRes (n 4) x (.fwdRes (n 5) y (.par (.stdRes (n 6) (n 7) (.output (n 2) (n 4) (n 6)))
            (.par (.stdRes (n 8) (n 9) (.output (n 3) (n 5) (n 8))) (encTerm z dN)))))))
      | _, _, _, .newChan _ =>
        let n := freshAt ({z} : Finset Name)
        let pairEnc : APCP.Proc Name Label RecVar :=
          .stdRes (n 8) (n 9) (.stdRes (n 10) (n 11) (.par (.output z (n 8) (n 10))
            (.par (.input (n 9) (n 12) (n 13) (.fwd (n 6) (n 12)))
              (.input (n 11) (n 14) (n 15) (.fwd (n 7) (n 14))))))
        .stdRes (n 0) (n 1) (.par (.stdRes (n 2) (n 3) (.output (n 0) (n 2) (n 3)))
          (.input (n 1) (n 4) (n 5) (.stdRes (n 6) (n 7) pairEnc)))
      | Γ, _, _, .spawn (M := M) d =>
        let n := freshAt (insert z (Γ.keys ∪ (Term.spawn M).allNames))
        .stdRes (n 0) (n 1) (.par (encTerm (n 0) d) (.input (n 1) (n 2) (n 3)
          (.par (.stdRes (n 4) (n 5) (.output (n 2) (n 4) (n 5)))
            (.stdRes (n 6) (n 7) (.output (n 3) z (n 6))))))
      | _, _, _, .endL _ _ d => encTerm z d
      | _, _, _, .endR _ => .nil
      | Γ, _, _, .send (M := M) d =>
        let n := freshAt (insert z (Γ.keys ∪ (Term.send M).allNames))
        .stdRes (n 0) (n 1) (.par (encTerm (n 0) d) (.input (n 1) (n 2) (n 3) (.stdRes (n 4) (n 5)
          (.par (.stdRes (n 6) (n 7) (.output (n 3) (n 4) (n 6)))
            (.stdRes (n 8) (n 9) (.par (.output (n 5) (n 2) (n 8)) (.fwd (n 9) z)))))))
      | Γ, _, _, .recv (M := M) d =>
        let n := freshAt (insert z (Γ.keys ∪ (Term.recv M).allNames))
        .stdRes (n 0) (n 1) (.par (encTerm (n 0) d) (.input (n 1) (n 2) (n 3)
          (.stdRes (n 4) (n 5) (.par (.output z (n 2) (n 4))
            (.input (n 5) (n 6) (n 7) (.fwd (n 3) (n 6)))))))
      | Γ, _, _, .select j _ _ (M := M) d =>
        let n := freshAt (insert z (Γ.keys ∪ (Term.select j M).allNames))
        .stdRes (n 0) (n 1) (.par (encTerm (n 0) d)
          (.stdRes (n 2) (n 3) (.par (.select (n 1) (n 2) j) (.fwd (n 3) z))))
      | _, _, _, .case (Γ := Γ) (Δ := Δ) _ (M := M) (bsM := bsM) dM dbs =>
        let s := insert z ((Γ ∪ Δ).keys ∪ (Term.case M bsM).allNames)
        let n := freshAt s
        .stdRes (n 0) (n 1) (.par (encTerm (n 0) dM)
          (.branch (n 1) (n 2) (encCaseBranches z (n 2) (insert (n 0) (insert (n 1) s)) dbs)))
      | _, _, _, .sub (Γ := Γ) (Δ := Δ) _ x _ _ (M := M) (N := N) dM dN =>
        let n := freshAt (insert z ((Γ ∪ Δ).keys ∪ (Term.esub M N x).allNames))
        .fwdRes x (n 0) (.par (encTerm z dM) (encTerm (n 0) dN))
      | _, _, _, .sendp (Γ := Γ) (Δ := Δ) _ (M := M) (N := N) dM dN =>
        let n := freshAt (insert z ((Γ ∪ Δ).keys ∪ (Term.sendp M N).allNames))
        .stdRes (n 0) (n 1) (.par (.input (n 0) (n 2) (n 3) (encTerm (n 2) dM))
          (.stdRes (n 4) (n 5) (.par (encTerm (n 4) dN)
            (.stdRes (n 6) (n 7) (.par (.output (n 5) (n 1) (n 6)) (.fwd (n 7) z)))))) := by
  cases d <;> rfl

/-- Definitional unfolding of `ConcurrentGV.encCaseBranches`. -/
theorem encCaseBranches_def {Δ : GVEnv Name Label} {U : GVType Label}
    {bsS : List (Label × GVSessionType Label)} {bsM : List (Label × Term Name Label)}
    (z c : Name) (avoid : Finset Name) (dbs : CaseDerivs Δ U bsS bsM) :
    (encCaseBranches z c avoid dbs : List (Label × APCP.Proc Name Label RecVar)) =
      match Δ, bsS, bsM, dbs with
      | _, _, _, .nil => []
      | Δ, _, _, .cons (ℓ := ℓ) (N := N) dN dbs =>
        let n := freshAt (insert z (insert c (avoid ∪ Δ.keys ∪ N.allNames)))
        (ℓ, .stdRes (n 0) (n 1) (.par (encTerm (n 0) dN)
          (.stdRes (n 2) (n 3) (.par (.output (n 1) (n 2) z)
            (.input (n 3) (n 4) (n 5) (.fwd c (n 4))))))) ::
          encCaseBranches z c avoid dbs := by cases dbs <;> rfl

end TermTranslationAPI

/-- Derivation-indexed translation of Concurrent GV channel buffers into APCP processes,
parameterized by buffer endpoint `x`, avoidance set `avoid`, and continuation process `P`. -/
noncomputable def encBuf {Name : Type u} {Label : Type v} {RecVar : Type w}
    [DecidableEq Name] [Infinite Name] :
    {Γ : GVEnv Name Label} → {ms : List (Msg Name Label)} → {S' S : GVSessionType Label} →
    Name → Finset Name → BufDeriv Γ ms S' S → APCP.Proc Name Label RecVar →
    APCP.Proc Name Label RecVar
  | _, _, _, _, _, _, .empty _, P => P
  | _, _, _, _, x, avoid, .send (Γ := ΓM) (Δ := Γms) _ (M := M) dM dms, P =>
    let s := insert x (avoid ∪ ΓM.keys ∪ Γms.keys ∪ M.allNames ∪ P.fn)
    let n := freshAt s
    .stdRes (n 0) (n 1) (.stdRes (n 2) (n 3)
      (.par (.stdRes (n 6) (n 7) (.par (.fwd x (n 6)) (.output (n 7) (n 0) (n 2))))
        (.par (.input (n 1) (n 4) (n 5) (encTerm (n 4) dM))
          (encBuf (n 3) (freshFinset s 8) dms (PaperLib.APCP.Proc.substName (n 3) x P)))))
  | _, _, _, _, x, avoid, .select (Γ := Γms) j _ _ dms, P =>
    let s := insert x (avoid ∪ Γms.keys ∪ P.fn)
    let n := freshAt s
    .stdRes (n 0) (n 1) (.par (.stdRes (n 2) (n 3) (.par (.fwd x (n 2)) (.select (n 3) (n 0) j)))
      (encBuf (n 1) (freshFinset s 4) dms (PaperLib.APCP.Proc.substName (n 1) x P)))

section BufTranslationAPI

variable {Name : Type u} {Label : Type v} {RecVar : Type w} [DecidableEq Name] [Infinite Name]

@[simp] theorem encBuf_empty (S' : GVSessionType Label) (x : Name) (avoid : Finset Name)
    (P : APCP.Proc Name Label RecVar) :
    encBuf x avoid (.empty S' : BufDeriv (∅ : GVEnv Name Label) [] S' S') P = P := by
  rw [encBuf]

@[simp] theorem encBuf_send {ΓM Γms : GVEnv Name Label} (hdisj : ΓM.Disjoint Γms)
    {M : Term Name Label} {ms : List (Msg Name Label)} {T : GVType Label}
    {S' S : GVSessionType Label} (dM : TermDeriv ΓM M T) (dms : BufDeriv Γms ms S' S)
    (x : Name) (avoid : Finset Name) (P : APCP.Proc Name Label RecVar) :
    encBuf x avoid (.send hdisj dM dms) P =
      let s := insert x (avoid ∪ ΓM.keys ∪ Γms.keys ∪ M.allNames ∪ P.fn)
      let n := freshAt s
      .stdRes (n 0) (n 1) (.stdRes (n 2) (n 3)
        (.par (.stdRes (n 6) (n 7) (.par (.fwd x (n 6)) (.output (n 7) (n 0) (n 2))))
          (.par (.input (n 1) (n 4) (n 5) (encTerm (n 4) dM))
            (encBuf (n 3) (freshFinset s 8) dms
              (PaperLib.APCP.Proc.substName (n 3) x P))))) := by rw [encBuf]

@[simp] theorem encBuf_select {Γms : GVEnv Name Label} {ms : List (Msg Name Label)}
    {S' : GVSessionType Label} (j : Label) {Sⱼ : GVSessionType Label}
    (bs : List (Label × GVSessionType Label)) (hj : (j, Sⱼ) ∈ bs)
    (dms : BufDeriv Γms ms S' Sⱼ) (x : Name) (avoid : Finset Name)
    (P : APCP.Proc Name Label RecVar) :
    encBuf x avoid (.select j bs hj dms) P =
      let s := insert x (avoid ∪ Γms.keys ∪ P.fn)
      let n := freshAt s
      .stdRes (n 0) (n 1) (.par (.stdRes (n 2) (n 3) (.par (.fwd x (n 2)) (.select (n 3) (n 0) j)))
        (encBuf (n 1) (freshFinset s 4) dms
          (PaperLib.APCP.Proc.substName (n 1) x P))) := by rw [encBuf]

/-- Definitional unfolding of `ConcurrentGV.encBuf`. -/
theorem encBuf_def {Γ : GVEnv Name Label} {ms : List (Msg Name Label)}
    {S' S : GVSessionType Label} (x : Name) (avoid : Finset Name)
    (dB : BufDeriv Γ ms S' S) (P : APCP.Proc Name Label RecVar) :
    encBuf x avoid dB P =
      match Γ, ms, S, dB with
      | _, _, _, .empty _ => P
      | _, _, _, .send (Γ := ΓM) (Δ := Γms) _ (M := M) dM dms =>
        let s := insert x (avoid ∪ ΓM.keys ∪ Γms.keys ∪ M.allNames ∪ P.fn)
        let n := freshAt s
        .stdRes (n 0) (n 1) (.stdRes (n 2) (n 3)
          (.par (.stdRes (n 6) (n 7) (.par (.fwd x (n 6)) (.output (n 7) (n 0) (n 2))))
            (.par (.input (n 1) (n 4) (n 5) (encTerm (n 4) dM))
              (encBuf (n 3) (freshFinset s 8) dms (PaperLib.APCP.Proc.substName (n 3) x P)))))
      | _, _, _, .select (Γ := Γms) j _ _ dms =>
        let s := insert x (avoid ∪ Γms.keys ∪ P.fn)
        let n := freshAt s
        .stdRes (n 0) (n 1)
          (.par (.stdRes (n 2) (n 3) (.par (.fwd x (n 2)) (.select (n 3) (n 0) j)))
            (encBuf (n 1) (freshFinset s 4) dms
              (PaperLib.APCP.Proc.substName (n 1) x P))) := by cases dB <;> rfl

end BufTranslationAPI

/-- Derivation-indexed translation of Concurrent GV configurations into APCP processes,
providing the configuration's result on `z`. -/
noncomputable def encConf {Name : Type u} {Label : Type v} {RecVar : Type w}
    [DecidableEq Name] [Infinite Name] :
    {Γ : GVEnv Name Label} → {φ : Marker} → {C : Conf Name Label} → {T : GVType Label} →
    Name → ConfDeriv Γ φ C T → APCP.Proc Name Label RecVar
  | _, _, _, _, z, .main d => encTerm z d
  | _, _, _, _, z, .child d => encTerm z d
  | _, _, _, _, z, .parL (Γ := Γ) (Δ := Δ) _ _ (C := C) (D := D) dC dD =>
    let n := freshAt (insert z (Γ.keys ∪ Δ.keys ∪ C.allNames ∪ D.allNames))
    .par (.stdRes (n 0) (n 1) (encConf (n 0) dC)) (encConf z dD)
  | _, _, _, _, z, .parR (Γ := Γ) (Δ := Δ) _ _ (C := C) (D := D) dC dD =>
    let n := freshAt (insert z (Γ.keys ∪ Δ.keys ∪ C.allNames ∪ D.allNames))
    .par (encConf z dC) (.stdRes (n 0) (n 1) (encConf (n 0) dD))
  | _, _, _, _, z, .res (Δ := Δ) _ x y _ _ _ _ _ (C := C) dB dC =>
    .stdRes x y
      (encBuf x (insert z (insert x (insert y (Δ.keys ∪ C.allNames)))) dB (encConf z dC))
  | _, _, _, _, z, .resBuf (Δ := Δ) _ x y _ _ _ _ _ (C := C) dB dC =>
    .stdRes x y
      (encBuf x (insert z (insert x (insert y (Δ.keys ∪ C.allNames)))) dB (encConf z dC))
  | _, _, _, _, z, .confSub (Γ := Γ) (Δ := Δ) _ x _ _ (C := C) (M := M) dC dM =>
    let n := freshAt (insert z (insert x (Γ.keys ∪ Δ.keys ∪ C.allNames ∪ M.allNames)))
    .fwdRes x (n 0) (.par (encConf z dC) (encTerm (n 0) dM))

section ConfTranslationAPI

variable {Name : Type u} {Label : Type v} {RecVar : Type w} [DecidableEq Name] [Infinite Name]

@[simp] theorem encConf_main {Γ : GVEnv Name Label} {M : Term Name Label} {T : GVType Label}
    (d : TermDeriv Γ M T) (z : Name) :
    (encConf z (.main d) : APCP.Proc Name Label RecVar) = encTerm z d := by rw [encConf]

@[simp] theorem encConf_child {Γ : GVEnv Name Label} {M : Term Name Label}
    (d : TermDeriv Γ M .unit) (z : Name) :
    (encConf z (.child d) : APCP.Proc Name Label RecVar) = encTerm z d := by rw [encConf]

@[simp] theorem encConf_parL {Γ Δ : GVEnv Name Label} (hdisj : Γ.Disjoint Δ) {φ φ' : Marker}
    (hadd : Marker.Add .child φ φ') {C D : Conf Name Label} {T : GVType Label}
    (dC : ConfDeriv Γ .child C .unit) (dD : ConfDeriv Δ φ D T) (z : Name) :
    (encConf z (.parL hdisj hadd dC dD) : APCP.Proc Name Label RecVar) =
      let n := freshAt (insert z (Γ.keys ∪ Δ.keys ∪ C.allNames ∪ D.allNames))
      .par (.stdRes (n 0) (n 1) (encConf (n 0) dC)) (encConf z dD) := by rw [encConf]

@[simp] theorem encConf_parR {Γ Δ : GVEnv Name Label} (hdisj : Γ.Disjoint Δ) {φ φ' : Marker}
    (hadd : Marker.Add φ .child φ') {C D : Conf Name Label} {T : GVType Label}
    (dC : ConfDeriv Γ φ C T) (dD : ConfDeriv Δ .child D .unit) (z : Name) :
    (encConf z (.parR hdisj hadd dC dD) : APCP.Proc Name Label RecVar) =
      let n := freshAt (insert z (Γ.keys ∪ Δ.keys ∪ C.allNames ∪ D.allNames))
      .par (encConf z dC) (.stdRes (n 0) (n 1) (encConf (n 0) dD)) := by rw [encConf]

@[simp] theorem encConf_res {Γ Δ : GVEnv Name Label} (hdisj : Γ.Disjoint Δ) (x y : Name)
    (hxy : x ≠ y) (hxΓ : x ∉ Γ) (hyΓ : y ∉ Γ) (hxΔ : x ∉ Δ) (hyΔ : y ∉ Δ)
    {ms : List (Msg Name Label)} {S' S : GVSessionType Label} {φ : Marker}
    {C : Conf Name Label} {T : GVType Label} (dB : BufDeriv Γ ms S' S)
    (dC : ConfDeriv ((Δ.insert x (.session S')).insert y (.session S.dual)) φ C T) (z : Name) :
    (encConf z (.res hdisj x y hxy hxΓ hyΓ hxΔ hyΔ dB dC) : APCP.Proc Name Label RecVar) =
      .stdRes x y
        (encBuf x (insert z (insert x (insert y (Δ.keys ∪ C.allNames)))) dB (encConf z dC)) := by
  rw [encConf]

@[simp] theorem encConf_resBuf {Γ Δ : GVEnv Name Label} (hdisj : Γ.Disjoint Δ) (x y : Name)
    (hxy : x ≠ y) (hxΓ : x ∉ Γ) (hyΓ : y ∉ Γ) (hxΔ : x ∉ Δ) (hyΔ : y ∉ Δ)
    {ms : List (Msg Name Label)} {S' S : GVSessionType Label} {φ : Marker}
    {C : Conf Name Label} {T : GVType Label}
    (dB : BufDeriv (Γ.insert y (.session S.dual)) ms S' S)
    (dC : ConfDeriv (Δ.insert x (.session S')) φ C T) (z : Name) :
    (encConf z (.resBuf hdisj x y hxy hxΓ hyΓ hxΔ hyΔ dB dC) :
        APCP.Proc Name Label RecVar) =
      .stdRes x y
        (encBuf x (insert z (insert x (insert y (Δ.keys ∪ C.allNames)))) dB (encConf z dC)) := by
  rw [encConf]

@[simp] theorem encConf_confSub {Γ Δ : GVEnv Name Label} (hdisj : Γ.Disjoint Δ) (x : Name)
    (hxΓ : x ∉ Γ) (hxΔ : x ∉ Δ) {C : Conf Name Label} {M : Term Name Label} {φ : Marker}
    {T U : GVType Label} (dC : ConfDeriv (Γ.insert x T) φ C U) (dM : TermDeriv Δ M T)
    (z : Name) :
    (encConf z (.confSub hdisj x hxΓ hxΔ dC dM) : APCP.Proc Name Label RecVar) =
      let n := freshAt (insert z (insert x (Γ.keys ∪ Δ.keys ∪ C.allNames ∪ M.allNames)))
      .fwdRes x (n 0) (.par (encConf z dC) (encTerm (n 0) dM)) := by rw [encConf]

/-- Transporting `encConf` along an environment equality leaves the translation unchanged. -/
theorem encConf_cast {Γ Γ' : GVEnv Name Label} {φ : Marker} {C : Conf Name Label}
    {T : GVType Label} (h : Γ = Γ') (z : Name) (dC : ConfDeriv Γ φ C T) :
    (encConf z (h ▸ dC) : APCP.Proc Name Label RecVar) = encConf z dC := by subst h; rfl

/-- Definitional unfolding of `ConcurrentGV.encConf`. -/
theorem encConf_def {Γ : GVEnv Name Label} {φ : Marker} {C : Conf Name Label}
    {T : GVType Label} (z : Name) (dC : ConfDeriv Γ φ C T) :
    (encConf z dC : APCP.Proc Name Label RecVar) =
      match Γ, φ, C, T, dC with
      | _, _, _, _, .main d => encTerm z d
      | _, _, _, _, .child d => encTerm z d
      | _, _, _, _, .parL (Γ := Γ) (Δ := Δ) _ _ (C := C) (D := D) dC dD =>
        let n := freshAt (insert z (Γ.keys ∪ Δ.keys ∪ C.allNames ∪ D.allNames))
        .par (.stdRes (n 0) (n 1) (encConf (n 0) dC)) (encConf z dD)
      | _, _, _, _, .parR (Γ := Γ) (Δ := Δ) _ _ (C := C) (D := D) dC dD =>
        let n := freshAt (insert z (Γ.keys ∪ Δ.keys ∪ C.allNames ∪ D.allNames))
        .par (encConf z dC) (.stdRes (n 0) (n 1) (encConf (n 0) dD))
      | _, _, _, _, .res (Δ := Δ) _ x y _ _ _ _ _ (C := C) dB dC =>
        .stdRes x y
          (encBuf x (insert z (insert x (insert y (Δ.keys ∪ C.allNames)))) dB (encConf z dC))
      | _, _, _, _, .resBuf (Δ := Δ) _ x y _ _ _ _ _ (C := C) dB dC =>
        .stdRes x y
          (encBuf x (insert z (insert x (insert y (Δ.keys ∪ C.allNames)))) dB (encConf z dC))
      | _, _, _, _, .confSub (Γ := Γ) (Δ := Δ) _ x _ _ (C := C) (M := M) dC dM =>
        let n := freshAt (insert z (insert x (Γ.keys ∪ Δ.keys ∪ C.allNames ∪ M.allNames)))
        .fwdRes x (n 0) (.par (encConf z dC) (encTerm (n 0) dM)) := by cases dC <;> rfl

end ConfTranslationAPI

end DerivationTranslation

/-! ### Non-Vacuity and Sanity Witnesses -/

section Witnesses

/-- Concrete non-vacuity and sanity witness: there exists a closed nontrivial configuration `C`
with `ConfDeriv ∅ .main C .unit` whose translation is non-nil, exposes an active action or
forwarder, has free channel names contained in `{0}`, and is well-typed in the priority-erased
APCP judgment `HasUnprioType ∅ (Finmap.singleton 0 .unit)`. -/
theorem exists_encConf_nontrivial :
    ∃ (C : Conf ℕ Unit) (d : ConfDeriv ∅ .main C .unit),
      C ≠ .thread .main .unit ∧
      (encConf (RecVar := ℕ) 0 d) ≠ .nil ∧
      (encConf (RecVar := ℕ) 0 d).hasActionOrFwd = true ∧
      (encConf (RecVar := ℕ) 0 d).fn ⊆ {0} ∧
      APCP.HasUnprioType (∅ : RecCtx Unit ℕ) (Finmap.singleton 0 .unit)
        (encConf (RecVar := ℕ) 0 d) := by
  -- Step 1: Build a closed explicit-substitution derivation `d` on `◆ (1 ⦃() / 1⦄)`.
  have hsin : (Finmap.singleton 1 (.unit : GVType Unit) : GVEnv ℕ Unit) =
      (∅ : GVEnv ℕ Unit).insert 1 .unit := Finmap.ext_lookup fun y ↦ by
    by_cases h : y = 1 <;> [subst h; skip] <;> simp [Finmap.lookup_eq_none.mpr, *]
  have hempty : ((∅ : GVEnv ℕ Unit) ∪ ∅) = ∅ := Finmap.empty_union
  let dVar0 : TermDeriv (Finmap.singleton 1 .unit : GVEnv ℕ Unit) (.var 1) .unit :=
    TermDeriv.var 1 .unit
  let dVar : TermDeriv ((∅ : GVEnv ℕ Unit).insert 1 .unit) (.var 1) .unit := hsin ▸ dVar0
  let dSub0 : TermDeriv ((∅ : GVEnv ℕ Unit) ∪ ∅) (.esub (.var 1) .unit 1) .unit :=
    TermDeriv.sub (Finmap.disjoint_empty _) 1 Finmap.notMem_empty Finmap.notMem_empty dVar .unit
  let dSub : TermDeriv (∅ : GVEnv ℕ Unit) (.esub (.var 1) .unit 1) .unit := hempty ▸ dSub0
  let d : ConfDeriv (∅ : GVEnv ℕ Unit) .main (.thread .main (.esub (.var 1) .unit 1)) .unit :=
    .main dSub
  -- Step 2: Unfold `encConf 0 d` into `ν^{↔} 1 a ([1 ↔ 0] | 0)`.
  have henc : (encConf (RecVar := ℕ) 0 d) =
      .fwdRes 1 (freshAt (insert 0 (((∅ : GVEnv ℕ Unit) ∪ ∅).keys ∪
        (Term.esub (.var 1) .unit 1 : Term ℕ Unit).allNames)) 0) (.par (.fwd 1 0) .nil) := by
    have hMain : (encConf (RecVar := ℕ) 0 d) = encTerm 0 dSub := encConf_main dSub 0
    have hSubCast : (encTerm (RecVar := ℕ) 0 dSub) = encTerm 0 dSub0 :=
      encTerm_cast hempty 0 dSub0
    have hVarCast : (encTerm (RecVar := ℕ) 0 dVar) = encTerm 0 dVar0 := encTerm_cast hsin 0 dVar0
    rw [hMain, hSubCast]
    dsimp only [dSub0]
    rw [encTerm_sub, hVarCast]
    dsimp only [dVar0]
    rw [encTerm_var, encTerm_unit]
  -- Step 3: Verify nontriviality, active forwarder, free names, and `APCP.HasUnprioType`.
  refine ⟨.thread .main (.esub (.var 1) .unit 1), d, (fun h ↦ by cases h), ?_, ?_, ?_, ?_⟩
  · rw [henc]; simp [APCP.Proc.fwdRes_apply]
  · rw [henc]; simp [APCP.Proc.fwdRes_apply]
  · rw [henc]
    intro u hu
    simp only [APCP.Proc.fwdRes_apply, APCP.Proc.fn_res, APCP.Proc.fn_par, APCP.Proc.fn_fwd,
      APCP.Proc.fn_nil, Finset.union_empty, Finset.mem_erase, Finset.mem_insert,
      Finset.mem_singleton] at hu
    rcases hu with ⟨_, hu1, rfl | rfl⟩ <;> [exact absurd rfl hu1; exact Finset.mem_singleton_self 0]
  · rw [henc, APCP.Proc.fwdRes_apply]
    set s : Finset ℕ := insert 0 (((∅ : GVEnv ℕ Unit) ∪ ∅).keys ∪
      (Term.esub (.var 1) .unit 1 : Term ℕ Unit).allNames)
    set a := freshAt s 0
    have ha0 : a ≠ 0 := freshAt_ne_of_mem 0 (by simp [s])
    have ha1 : a ≠ 1 := freshAt_ne_of_mem 0 (by simp [s])
    have hdisj : (ctxOfZip [1, 0]
        [(PriorityType.unit : PriorityType Unit ℕ).dual, .unit]).Disjoint
        (Finmap.singleton a .unit) := by
      intro k hk1 hk2
      simp only [ctxOfZip_cons, ctxOfZip_nil_left, Finmap.mem_insert, Finmap.notMem_empty,
        or_false] at hk1
      simp only [Finmap.mem_singleton] at hk2
      subst hk2; rcases hk1 with h | h <;> [exact ha1 h; exact ha0 h]
    have hx1 : (1 : ℕ) ∉ (Finmap.singleton 0 (.unit : PriorityType Unit ℕ) : LinCtx ℕ Unit ℕ) := by
      simp
    have hxa : a ∉ (Finmap.singleton 0 (.unit : PriorityType Unit ℕ) : LinCtx ℕ Unit ℕ) := by
      simp [ha0]
    refine .cycle true 1 a ha1.symm hx1 hxa .unit ?_
    have heq : (((Finmap.singleton 0 (.unit : PriorityType Unit ℕ) : LinCtx ℕ Unit ℕ).insert 1
        .unit).insert a (.unit : PriorityType Unit ℕ).dual) =
        ctxOfZip [1, 0] [(PriorityType.unit : PriorityType Unit ℕ).dual, .unit] ∪
          Finmap.singleton a .unit := by
      refine Finmap.ext_lookup fun k ↦ ?_
      simp only [ctxOfZip_cons, ctxOfZip_nil_left]
      rcases eq_or_ne k a with rfl | hka
      · rw [Finmap.lookup_union_right (by simp [Finmap.mem_insert, Finmap.notMem_empty, ha1, ha0])]
        simp
      rcases eq_or_ne k 1 with rfl | hk1
      · rw [Finmap.lookup_union_left (by simp [Finmap.mem_insert])]
        simp [Finmap.lookup_insert_of_ne, hka]
      rcases eq_or_ne k 0 with rfl | hk0
      · rw [Finmap.lookup_union_left (by simp [Finmap.mem_insert])]
        simp [Finmap.lookup_insert_of_ne, hka, hk1]
      rw [Finmap.lookup_union_right (by simp [Finmap.mem_insert, Finmap.notMem_empty, hk1, hk0])]
      simp [hka, hk1, hk0, Finmap.lookup_eq_none.mpr]
    rw [heq]
    exact .mix hdisj (.fwd 1 0 (by decide) .unit) (.unit a Finmap.notMem_empty .empty)

/-- Concrete non-vacuity witness: there exists a session type `S` with `S ≠ S.dual` whose
translation commutes with duality. -/
theorem exists_encSessionType_dual_ne :
    ∃ S : GVSessionType Unit,
      S ≠ S.dual ∧
      (encSessionType S : PriorityType Unit ℕ).dual = encSessionType S.dual :=
  ⟨.send .unit .sessEnd, (fun h ↦ by simp at h), encSessionType_dual _⟩

end Witnesses

end ConcurrentGV
