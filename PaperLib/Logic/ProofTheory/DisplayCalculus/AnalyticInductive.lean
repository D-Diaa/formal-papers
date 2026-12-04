/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Logic.ProofTheory.DisplayCalculus.AnalyticInductiveSyntax

/-!
# Constructive ALBA Reduction for Analytic Inductive Inequalities

This module proves the constructive ALBA reduction turning every analytic inductive
lattice-expansion inequality over an arbitrary signature `LESig.{u}` into a finite list of
algebraically equivalent analytic structural rules on complete normal lattice expansions.

1. **PIA residuation and Ackermann elimination** (internal engine): decomposes analytic PIA
   subformulas into critical variable bounds and non-critical premises, then eliminates all
   propositional variables in acyclic rank order via Ackermann's lemma.
2. **Constructive ALBA transformation**: every analytic inductive LE-inequality transforms into a
   finite list of `AnalyticStructuralRule sig`s (whose conclusions use only primitive structural
   connectives) that is algebraically equivalent to the inequality on every
   `CompleteLEAlgebra sig`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `DisplayCalculus.analyticInductiveToRules`: maps any `AnalyticInductiveIneq sig α` to a finite
  list of `AnalyticStructuralRule sig`s via Skeleton splitting, PIA residuation, and Ackermann
  elimination.

## Main results

* `DisplayCalculus.analyticInductiveToRules_allPrimConcl`: every structural rule produced by
  `DisplayCalculus.analyticInductiveToRules` has an all-primitive conclusion.
* `DisplayCalculus.analyticInductive_to_rules_iff`: on every `CompleteLEAlgebra sig`, an analytic
  inductive LE-inequality is valid if and only if every rule produced by
  `DisplayCalculus.analyticInductiveToRules` is valid.
* `DisplayCalculus.analyticInductive_to_rules`: existential form stating that every analytic
  inductive inequality `φ ≤ ψ` is algebraically equivalent on all `CompleteLEAlgebra sig`s to a
  finite list of analytic structural rules with all-primitive conclusions.

## References

* Giuseppe Greco, Minghui Ma, Alessandra Palmigiano, Apostolos Tzimoulis, and Zhiguang Zhao,
  *Unified Correspondence as a Proof-Theoretic Tool*, 2016, arXiv:1603.08204,
  doi:10.48550/arxiv.1603.08204.
* Willem Conradie and Alessandra Palmigiano, *Algorithmic correspondence and canonicity for
  non-distributive logics*, Annals of Pure and Applied Logic, 2019,
  doi:10.1016/j.apal.2019.04.003.

## Tags

display calculus, ALBA, analytic inductive inequalities, Ackermann lemma, lattice expansions
-/

public section

universe u v w

namespace DisplayCalculus

/-! ### Part 1: PIA Residuation and Ackermann Elimination Engine -/

section ALBAEngine

variable {sig : LESig.{u}} {α : Type w}

private theorem orientedLe_refl {L : Type v} [Preorder L] (s : SortTag) (x : L) :
    orientedLe s x x := by
  cases s <;> simp

private theorem orientedLe_trans {L : Type v} [Preorder L] {s : SortTag} {x y z : L}
    (h₁ : orientedLe s x y) (h₂ : orientedLe s y z) : orientedLe s x z := by
  cases s <;> simp only [orientedLe_fSort, orientedLe_gSort] at h₁ h₂ ⊢
  · exact le_trans h₁ h₂
  · exact le_trans h₂ h₁

private theorem act_flip_eq (s : SortTag) (ot : OrderType) : (s.act ot).flip = s.flip.act ot :=
  (SortTag.act_flip s ot).trans (SortTag.flip_act s ot).symm

private theorem resSort_flip_eq (s : SortTag) (ot : OrderType) :
    OrderType.resSort s.flip ot = s.act ot :=
  (OrderType.resSort_eq_act_opp s.flip ot).trans (by rw [SortTag.flip_act, OrderType.opp_opp])

private theorem evalFC_atom (C : CompleteLEAlgebra.{u, v} sig) (val : α → C.Carrier) (a : α) :
    evalFormula C.toLEAlgebra val (.atom a) = val a :=
  evalFormula_atom C.toLEAlgebra val a

private theorem evalFC_and (C : CompleteLEAlgebra.{u, v} sig) (val : α → C.Carrier)
    (φ ψ : Formula sig α) :
    evalFormula C.toLEAlgebra val (.and φ ψ) =
      evalFormula C.toLEAlgebra val φ ⊓ evalFormula C.toLEAlgebra val ψ :=
  evalFormula_and C.toLEAlgebra val φ ψ

private theorem evalFC_or (C : CompleteLEAlgebra.{u, v} sig) (val : α → C.Carrier)
    (φ ψ : Formula sig α) :
    evalFormula C.toLEAlgebra val (.or φ ψ) =
      evalFormula C.toLEAlgebra val φ ⊔ evalFormula C.toLEAlgebra val ψ :=
  evalFormula_or C.toLEAlgebra val φ ψ

private theorem evalFC_app (C : CompleteLEAlgebra.{u, v} sig) (val : α → C.Carrier)
    {s : SortTag} (o : sig.Op s) (args : Fin (sig.arity o) → Formula sig α) :
    evalFormula C.toLEAlgebra val (.app o args) =
      C.interp o (fun i ↦ evalFormula C.toLEAlgebra val (args i)) :=
  evalFormula_app C.toLEAlgebra val o args

private def leafLookup (C : CompleteLEAlgebra.{u, v} sig) (val : α → C.Carrier) :
    List (LeafEntry sig α) → ℕ → C.Carrier
  | [], _ => ⊥
  | e :: rest, id =>
    if id = e.2.1 then evalFormula C.toLEAlgebra val e.2.2 else leafLookup C val rest id

private theorem leafLookup_mem (C : CompleteLEAlgebra.{u, v} sig) (val : α → C.Carrier)
    (ls : List (LeafEntry sig α)) (huniq : ∀ e₁ ∈ ls, ∀ e₂ ∈ ls, e₁.2.1 = e₂.2.1 → e₁ = e₂)
    {e : LeafEntry sig α} (he : e ∈ ls) :
    leafLookup C val ls e.2.1 = evalFormula C.toLEAlgebra val e.2.2 := by
  induction ls with
  | nil => cases he
  | cons a rest ih =>
    rw [leafLookup]
    by_cases hEq : e.2.1 = a.2.1
    · simp only [hEq, ↓reduceIte]
      rw [huniq e he a (by simp) hEq]
    · simp only [hEq, ↓reduceIte]
      exact ih (fun x hx y hy ↦ huniq x (by simp [hx]) y (by simp [hy]))
        ((List.mem_cons.mp he).resolve_left fun h ↦ hEq (congrArg (·.2.1) h))

private def mkOrientedMSeq' : (s : SortTag) → MStruct' sig α s → MStruct' sig α s.flip →
    MStruct' sig α .fSort × MStruct' sig α .gSort
  | .fSort, X, Y => (X, Y)
  | .gSort, X, Y => (Y, X)

private theorem mkOrientedMSeq'_eval (C : CompleteLEAlgebra.{u, v} sig)
    (ρ : (t : SortTag) → ℕ → C.Carrier) (val : α → C.Carrier) (s : SortTag)
    (X : MStruct' sig α s) (Y : MStruct' sig α s.flip) :
    (mkOrientedMSeq' s X Y).1.eval C ρ val ≤ (mkOrientedMSeq' s X Y).2.eval C ρ val ↔
      orientedLe s (X.eval C ρ val) (Y.eval C ρ val) := by
  cases s <;> simp [mkOrientedMSeq']

private def resMStruct' {s : SortTag} (o : sig.Op s) (k : Fin (sig.arity o))
    (side : (j : Fin (sig.arity o)) → MStruct' sig α (s.act (sig.ot o j)))
    (Y : MStruct' sig α s.flip) : MStruct' sig α (OrderType.resSort s (sig.ot o k)) :=
  .op (sig.resStructOp o k) fun i ↦
    let j : Fin (sig.arity o) := i.cast (sig.resStructOp_arity o k)
    have hot : (sig.resStructOp o k).ot i = OrderType.resOT (sig.ot o) k j := by
      simpa [j] using sig.resStructOp_ot o k j
    if hjk : j = k then
      Y.cast (by rw [hot, hjk, OrderType.act_resOT_self])
    else
      (side j).cast (by rw [hot, OrderType.act_resOT_ne s (sig.ot o) hjk])

private theorem resMStruct'_eval (C : CompleteLEAlgebra.{u, v} sig)
    (ρ : (t : SortTag) → ℕ → C.Carrier) (val : α → C.Carrier) {s : SortTag} (o : sig.Op s)
    (k : Fin (sig.arity o)) (side) (Y : MStruct' sig α s.flip) :
    (resMStruct' o k side Y).eval C ρ val =
      C.interpStructOp (sig.resStructOp o k) (fun i ↦
        let j : Fin (sig.arity o) := i.cast (sig.resStructOp_arity o k)
        if j = k then Y.eval C ρ val else (side j).eval C ρ val) := by
  simp only [resMStruct', MStruct'.eval_op]
  refine congrArg _ (funext fun i ↦ ?_)
  split_ifs <;> exact MStruct'.eval_cast C ρ val _ _

private theorem resMStruct'_allVars {Pm : SortTag → ℕ → Prop} {Pp : SortTag → α → Prop}
    {s : SortTag} (o : sig.Op s) (k : Fin (sig.arity o)) (side) (Y : MStruct' sig α s.flip)
    (hY : Y.AllVars Pm Pp) (hside : ∀ j, j ≠ k → (side j).AllVars Pm Pp) :
    (resMStruct' o k side Y).AllVars Pm Pp :=
  (MStruct'.allVars_op _ _ _ _).mpr fun i ↦ by
    dsimp only
    split_ifs with hjk
    · exact (MStruct'.allVars_cast Pm Pp _ Y).mpr hY
    · exact (MStruct'.allVars_cast Pm Pp _ (side _)).mpr (hside _ hjk)

section SystemSolve

variable (critSort : α → SortTag) (rank : α → ℕ)

private abbrev CritBound (sig : LESig.{u}) (α : Type w) (critSort : α → SortTag) :
    Type (max u w) :=
  Σ a : α, MStruct' sig α (critSort a)

private abbrev NonCritPrem (sig : LESig.{u}) (α : Type w) : Type (max u w) :=
  MStruct' sig α .fSort × MStruct' sig α .gSort

private def EvalSystem (C : CompleteLEAlgebra.{u, v} sig) (ρ : (t : SortTag) → ℕ → C.Carrier)
    (val : α → C.Carrier) (cbs : List (CritBound sig α critSort))
    (ncps : List (NonCritPrem sig α)) : Prop :=
  (∀ cb ∈ cbs, orientedLe (critSort cb.1) (cb.2.eval C ρ val) (val cb.1)) ∧
  (∀ nc ∈ ncps, nc.1.eval C ρ val ≤ nc.2.eval C ρ val)

private def SysSyn (mvarOk : SortTag → ℕ → Prop) (S : Set α)
    (cbs : List (CritBound sig α critSort)) (ncps : List (NonCritPrem sig α)) : Prop :=
  (∀ cb ∈ cbs, cb.1 ∈ S ∧
    cb.2.AllVars mvarOk (fun t b ↦ t = critSort b ∧ b ∈ S ∧ rank b < rank cb.1)) ∧
  (∀ nc ∈ ncps, nc.1.AllVars mvarOk (fun t b ↦ t = critSort b ∧ b ∈ S) ∧
    nc.2.AllVars mvarOk (fun t b ↦ t = critSort b ∧ b ∈ S))

private theorem sysSyn_append {mvarOk : SortTag → ℕ → Prop} {S : Set α}
    {c₁ c₂ : List (CritBound sig α critSort)} {n₁ n₂ : List (NonCritPrem sig α)}
    (h₁ : SysSyn critSort rank mvarOk S c₁ n₁) (h₂ : SysSyn critSort rank mvarOk S c₂ n₂) :
    SysSyn critSort rank mvarOk S (c₁ ++ c₂) (n₁ ++ n₂) :=
  ⟨fun cb h ↦ (List.mem_append.mp h).elim (h₁.1 cb) (h₂.1 cb),
   fun nc h ↦ (List.mem_append.mp h).elim (h₁.2 nc) (h₂.2 nc)⟩

private def IsCritIdx {s : SortTag} (o : sig.Op s.flip)
    (args : Fin (sig.arity o) → Formula sig α) (k : Fin (sig.arity o)) : Prop :=
  Formula.IsAnalyticPIA critSort rank (s.act (sig.ot o k)) (args k) ∧
  (∀ j, j ≠ k → Formula.IsNonCritPIA critSort (s.act (sig.ot o j)) (args j)) ∧
  (∀ j, j ≠ k →
    ∀ b ∈ (args j).vars .pos ∪ (args j).vars .dual,
    ∀ a ∈ (args k).vars (SortTag.diff (s.act (sig.ot o k)) (critSort a)), rank b < rank a)

private theorem evalSystem_append (C : CompleteLEAlgebra.{u, v} sig)
    (ρ : (t : SortTag) → ℕ → C.Carrier) (val : α → C.Carrier) (c₁ c₂ n₁ n₂) :
    EvalSystem critSort C ρ val (c₁ ++ c₂) (n₁ ++ n₂) ↔
      EvalSystem critSort C ρ val c₁ n₁ ∧ EvalSystem critSort C ρ val c₂ n₂ := by
  simp only [EvalSystem, List.mem_append, or_imp, forall_and]
  tauto

private theorem evalSystem_flatMap {β : Type*} (C : CompleteLEAlgebra.{u, v} sig)
    (ρ : (t : SortTag) → ℕ → C.Carrier) (val : α → C.Carrier) (xs : List β)
    (f : β → List (CritBound sig α critSort) × List (NonCritPrem sig α)) :
    EvalSystem critSort C ρ val (xs.flatMap fun x ↦ (f x).1) (xs.flatMap fun x ↦ (f x).2) ↔
      ∀ x ∈ xs, EvalSystem critSort C ρ val (f x).1 (f x).2 := by
  simp only [EvalSystem, List.mem_flatMap]
  exact ⟨fun ⟨h₁, h₂⟩ x hx ↦ ⟨fun cb h ↦ h₁ cb ⟨x, hx, h⟩, fun nc h ↦ h₂ nc ⟨x, hx, h⟩⟩,
    fun h ↦ ⟨fun cb ⟨x, hx, hc⟩ ↦ (h x hx).1 cb hc, fun nc ⟨x, hx, hn⟩ ↦ (h x hx).2 nc hn⟩⟩

private def piaSideLists {s : SortTag} (o : sig.Op s.flip)
    (args : Fin (sig.arity o) → Formula sig α) (k : Fin (sig.arity o)) :
    (j : Fin (sig.arity o)) → List (MStruct' sig α (s.flip.act (sig.ot o j))) := fun j ↦
  if j = k then
    [.mvar (s.flip.act (sig.ot o j)) 0]
  else
    (piaToTerms (s.act (sig.ot o j)) (args j)).map (MStruct'.cast (act_flip_eq s (sig.ot o j)))

private def piaResArg {s : SortTag} (o : sig.Op s.flip) (k : Fin (sig.arity o))
    (M : MStruct' sig α s)
    (side : (j : Fin (sig.arity o)) → MStruct' sig α (s.flip.act (sig.ot o j))) :
    MStruct' sig α (s.act (sig.ot o k)) :=
  (resMStruct' o k side (M.cast (SortTag.flip_flip s).symm)).cast (resSort_flip_eq s (sig.ot o k))

private noncomputable def solvePIAApp {s : SortTag} (o : sig.Op s.flip)
    (args : Fin (sig.arity o) → Formula sig α) (M : MStruct' sig α s)
    (rec : (k : Fin (sig.arity o)) → MStruct' sig α (s.act (sig.ot o k)) →
      List (CritBound sig α critSort) × List (NonCritPrem sig α)) :
    List (CritBound sig α critSort) × List (NonCritPrem sig α) :=
  let _ := Classical.propDecidable
  if hk : ∃ k, IsCritIdx critSort rank o args k then
    let k := Classical.choose hk
    ((listPi (piaSideLists o args k)).flatMap fun side ↦ (rec k (piaResArg o k M side)).1,
     (listPi (piaSideLists o args k)).flatMap fun side ↦ (rec k (piaResArg o k M side)).2)
  else
    ([], [])

private noncomputable def solvePIA (s : SortTag) (M : MStruct' sig α s) (φ : Formula sig α) :
    List (CritBound sig α critSort) × List (NonCritPrem sig α) :=
  let _ := Classical.propDecidable
  if Formula.IsNonCritPIA critSort s φ then
    ([], (piaToTerms s φ).map fun N ↦ mkOrientedMSeq' s M N)
  else
    match φ, s, M with
    | .atom a, s, M => if ha : critSort a = s then ([⟨a, M.cast ha.symm⟩], []) else ([], [])
    | .and φ₁ φ₂, .fSort, M =>
      let r₁ := solvePIA .fSort M φ₁
      let r₂ := solvePIA .fSort M φ₂
      (r₁.1 ++ r₂.1, r₁.2 ++ r₂.2)
    | .or φ₁ φ₂, .gSort, M =>
      let r₁ := solvePIA .gSort M φ₁
      let r₂ := solvePIA .gSort M φ₂
      (r₁.1 ++ r₂.1, r₁.2 ++ r₂.2)
    | .app (s := .gSort) o args, .fSort, M =>
      solvePIAApp critSort rank (s := .fSort) o args M fun k M' ↦ solvePIA _ M' (args k)
    | .app (s := .fSort) o args, .gSort, M =>
      solvePIAApp critSort rank (s := .gSort) o args M fun k M' ↦ solvePIA _ M' (args k)
    | _, _, _ => ([], [])

private theorem solvePIA_of_nonCrit {s : SortTag} {φ : Formula sig α} (M : MStruct' sig α s)
    (hnc : Formula.IsNonCritPIA critSort s φ) :
    solvePIA critSort rank s M φ = ([], (piaToTerms s φ).map fun N ↦ mkOrientedMSeq' s M N) := by
  rw [solvePIA.eq_def]
  simp only [hnc, ↓reduceIte]

private theorem solvePIA_app_eq {s : SortTag} (o : sig.Op s.flip)
    (args : Fin (sig.arity o) → Formula sig α) (M : MStruct' sig α s)
    (hnc : ¬ Formula.IsNonCritPIA critSort s (.app o args)) :
    solvePIA critSort rank s M (.app o args) =
      solvePIAApp critSort rank o args M fun k M' ↦
        solvePIA critSort rank (s.act (sig.ot o k)) M' (args k) := by
  cases s <;> (rw [solvePIA.eq_def]; simp only [hnc, ↓reduceIte]; rfl)

private theorem critIdx_eq {s : SortTag} {o : sig.Op s.flip}
    {args : Fin (sig.arity o) → Formula sig α}
    (hnc : ¬ Formula.IsNonCritPIA critSort s (.app o args)) {k₁ k₂ : Fin (sig.arity o)}
    (h₁ : ∀ j, j ≠ k₁ → Formula.IsNonCritPIA critSort (s.act (sig.ot o j)) (args j))
    (h₂ : ∀ j, j ≠ k₂ → Formula.IsNonCritPIA critSort (s.act (sig.ot o j)) (args j)) :
    k₁ = k₂ := by
  by_contra hne
  exact hnc (.app o args fun j ↦ if hj : j = k₂ then hj ▸ h₁ k₂ (Ne.symm hne) else h₂ j hj)

private theorem solvePIA_nonCrit_syn (mvarOk : SortTag → ℕ → Prop) (varSet : Set α)
    {s : SortTag} {φ : Formula sig α} (hnc : Formula.IsNonCritPIA critSort s φ)
    (hvars : φ.vars .pos ∪ φ.vars .dual ⊆ varSet) (M : MStruct' sig α s)
    (hM : M.AllVars mvarOk (fun t b ↦ t = critSort b ∧ b ∈ varSet ∧
      ∀ a ∈ φ.vars (SortTag.diff s (critSort a)), rank b < rank a)) :
    SysSyn critSort rank mvarOk varSet
      (solvePIA critSort rank s M φ).1 (solvePIA critSort rank s M φ).2 := by
  rw [solvePIA_of_nonCrit critSort rank M hnc]
  refine ⟨by simp, fun nc hnc' ↦ ?_⟩
  rcases List.mem_map.mp hnc' with ⟨N, hN, rfl⟩
  have hN' : N.AllVars mvarOk (fun t b ↦ t = critSort b ∧ b ∈ varSet) :=
    (piaToTerms_syn critSort hnc N hN).mono (fun _ _ ↦ False.elim)
      fun _ _ ⟨ht, hv⟩ ↦ ⟨ht, hvars hv⟩
  have hM' : M.AllVars mvarOk (fun t b ↦ t = critSort b ∧ b ∈ varSet) :=
    hM.mono (fun _ _ ↦ id) fun _ _ ⟨ht, hv, _⟩ ↦ ⟨ht, hv⟩
  cases s
  · exact ⟨hM', hN'⟩
  · exact ⟨hN', hM'⟩

private theorem solvePIA_syn (mvarOk : SortTag → ℕ → Prop) (varSet : Set α)
    {s : SortTag} {φ : Formula sig α} (h : Formula.IsAnalyticPIA critSort rank s φ)
    (hvars : φ.vars .pos ∪ φ.vars .dual ⊆ varSet) (M : MStruct' sig α s)
    (hM : M.AllVars mvarOk (fun t b ↦ t = critSort b ∧ b ∈ varSet ∧
      ∀ a ∈ φ.vars (SortTag.diff s (critSort a)), rank b < rank a)) :
    SysSyn critSort rank mvarOk varSet
      (solvePIA critSort rank s M φ).1 (solvePIA critSort rank s M φ).2 := by
  induction h with
  | nonCrit hnc => exact solvePIA_nonCrit_syn critSort rank mvarOk varSet hnc hvars M hM
  | @critAtom s a ha =>
    have hnot : ¬ Formula.IsNonCritPIA critSort s (.atom a : Formula sig α) := by
      rintro ⟨hflip⟩
      rw [ha] at hflip
      cases s <;> cases hflip
    rw [solvePIA]
    simp only [hnot, ↓reduceIte, ha, ↓reduceDIte]
    refine ⟨fun cb hcb ↦ ?_, by simp⟩
    simp only [List.mem_singleton] at hcb
    subst hcb
    exact ⟨hvars (Or.inl (by simp)), (MStruct'.allVars_cast _ _ ha.symm M).mpr
      (hM.mono (fun _ _ ↦ id) fun _ _ ⟨ht, hb, hr⟩ ↦ ⟨ht, hb, hr a (by simp [ha])⟩)⟩
  | @and φ₁ φ₂ _ _ ih₁ ih₂ =>
    by_cases hnc : Formula.IsNonCritPIA critSort .fSort (.and φ₁ φ₂)
    · exact solvePIA_nonCrit_syn critSort rank mvarOk varSet hnc hvars M hM
    · rw [solvePIA]
      simp only [hnc, ↓reduceIte]
      have hr₁ := ih₁ (fun _ hx ↦ hvars (by simp at hx ⊢; tauto)) M
        (hM.mono (fun _ _ ↦ id) fun _ _ ⟨ht, hv, hr⟩ ↦ ⟨ht, hv, fun a ha ↦ hr a (by simp [ha])⟩)
      have hr₂ := ih₂ (fun _ hx ↦ hvars (by simp at hx ⊢; tauto)) M
        (hM.mono (fun _ _ ↦ id) fun _ _ ⟨ht, hv, hr⟩ ↦ ⟨ht, hv, fun a ha ↦ hr a (by simp [ha])⟩)
      exact sysSyn_append critSort rank hr₁ hr₂
  | @or φ₁ φ₂ _ _ ih₁ ih₂ =>
    by_cases hnc : Formula.IsNonCritPIA critSort .gSort (.or φ₁ φ₂)
    · exact solvePIA_nonCrit_syn critSort rank mvarOk varSet hnc hvars M hM
    · rw [solvePIA]
      simp only [hnc, ↓reduceIte]
      have hr₁ := ih₁ (fun _ hx ↦ hvars (by simp at hx ⊢; tauto)) M
        (hM.mono (fun _ _ ↦ id) fun _ _ ⟨ht, hv, hr⟩ ↦ ⟨ht, hv, fun a ha ↦ hr a (by simp [ha])⟩)
      have hr₂ := ih₂ (fun _ hx ↦ hvars (by simp at hx ⊢; tauto)) M
        (hM.mono (fun _ _ ↦ id) fun _ _ ⟨ht, hv, hr⟩ ↦ ⟨ht, hv, fun a ha ↦ hr a (by simp [ha])⟩)
      exact sysSyn_append critSort rank hr₁ hr₂
  | @app s o args k₀ hk₀ hside₀ hrank₀ ih₀ =>
    by_cases hnc : Formula.IsNonCritPIA critSort s (.app o args)
    · exact solvePIA_nonCrit_syn critSort rank mvarOk varSet hnc hvars M hM
    · have hex : ∃ k, IsCritIdx critSort rank o args k := ⟨k₀, hk₀, hside₀, hrank₀⟩
      set k := Classical.choose hex
      have hkSpec := Classical.choose_spec hex
      have hkeq : k = k₀ := critIdx_eq critSort hnc hkSpec.2.1 hside₀
      rw [solvePIA_app_eq critSort rank o args M hnc, solvePIAApp]
      simp only [hex, ↓reduceDIte]
      have hsub : ∀ side ∈ listPi (piaSideLists o args k), SysSyn critSort rank mvarOk varSet
          (solvePIA critSort rank (s.act (sig.ot o k)) (piaResArg o k M side) (args k)).1
          (solvePIA critSort rank (s.act (sig.ot o k)) (piaResArg o k M side) (args k)).2 := by
        intro side hside
        have hside' := (mem_listPi _ side).mp hside
        subst hkeq
        refine ih₀ (fun _ hx ↦ hvars (Formula.mem_vars_union_app o args k hx)) _ ?_
        rw [piaResArg, MStruct'.allVars_cast]
        refine resMStruct'_allVars o k side _ ?_ fun j hjk ↦ ?_
        · rw [MStruct'.allVars_cast]
          refine hM.mono (fun _ _ ↦ id) fun _ _ ⟨ht, hb, hr⟩ ↦ ⟨ht, hb, fun a ha ↦ hr a ?_⟩
          rw [Formula.vars_app]
          exact Set.mem_iUnion.mpr ⟨k, by rwa [← SortTag.diff_act_left]⟩
        · have hj := hside' j
          simp only [piaSideLists, hjk, ↓reduceIte, List.mem_map] at hj
          rcases hj with ⟨N, hN, hEq⟩
          rw [← hEq, MStruct'.allVars_cast]
          exact (piaToTerms_syn critSort (hkSpec.2.1 j hjk) N hN).mono (fun _ _ ↦ False.elim)
            fun _ _ ⟨ht, hbv⟩ ↦
              ⟨ht, hvars (Formula.mem_vars_union_app o args j hbv),
                fun a ha ↦ hkSpec.2.2 j hjk _ hbv a ha⟩
      exact ⟨fun cb hcb ↦ let ⟨s, hs, h⟩ := List.mem_flatMap.mp hcb; (hsub s hs).1 cb h,
        fun nc hnc' ↦ let ⟨s, hs, h⟩ := List.mem_flatMap.mp hnc'; (hsub s hs).2 nc h⟩

private theorem solvePIA_nonCrit_sem {s : SortTag} {φ : Formula sig α}
    (hnc : Formula.IsNonCritPIA critSort s φ) (M : MStruct' sig α s)
    (C : CompleteLEAlgebra.{u, v} sig) (ρ : (t : SortTag) → ℕ → C.Carrier) (val : α → C.Carrier) :
    EvalSystem critSort C ρ val (solvePIA critSort rank s M φ).1 (solvePIA critSort rank s M φ).2 ↔
      orientedLe s (M.eval C ρ val) (evalFormula C.toLEAlgebra val φ) := by
  rw [solvePIA_of_nonCrit critSort rank M hnc, ← piaToTerms_eval critSort hnc C ρ val]
  simp only [EvalSystem, List.not_mem_nil, false_implies, implies_true, true_and,
    List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, mkOrientedMSeq'_eval]
  rw [← orientedLe_flip, orientedLe_listBound_iff]
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, orientedLe_flip]

private theorem solvePIA_sem {s : SortTag} {φ : Formula sig α}
    (h : Formula.IsAnalyticPIA critSort rank s φ) (M : MStruct' sig α s)
    (C : CompleteLEAlgebra.{u, v} sig) (ρ : (t : SortTag) → ℕ → C.Carrier) (val : α → C.Carrier) :
    EvalSystem critSort C ρ val (solvePIA critSort rank s M φ).1 (solvePIA critSort rank s M φ).2 ↔
      orientedLe s (M.eval C ρ val) (evalFormula C.toLEAlgebra val φ) := by
  induction h with
  | nonCrit hnc => exact solvePIA_nonCrit_sem critSort rank hnc M C ρ val
  | @critAtom s a ha =>
    have hnot : ¬ Formula.IsNonCritPIA critSort s (.atom a : Formula sig α) := by
      rintro ⟨hflip⟩
      rw [ha] at hflip
      cases s <;> cases hflip
    rw [solvePIA]
    simp only [hnot, ↓reduceIte, ha, ↓reduceDIte, EvalSystem, List.mem_singleton,
      forall_eq, List.not_mem_nil, false_implies, implies_true, and_true, evalFC_atom,
      MStruct'.eval_cast]
  | @and φ₁ φ₂ _ _ ih₁ ih₂ =>
    by_cases hnc : Formula.IsNonCritPIA critSort .fSort (.and φ₁ φ₂)
    · exact solvePIA_nonCrit_sem critSort rank hnc M C ρ val
    · rw [solvePIA]
      simp only [hnc, ↓reduceIte, evalSystem_append, ih₁ M, ih₂ M, evalFC_and]
      exact (and_congr (orientedLe_fSort _ _) (orientedLe_fSort _ _)).trans
        (le_inf_iff.symm.trans (orientedLe_fSort _ _).symm)
  | @or φ₁ φ₂ _ _ ih₁ ih₂ =>
    by_cases hnc : Formula.IsNonCritPIA critSort .gSort (.or φ₁ φ₂)
    · exact solvePIA_nonCrit_sem critSort rank hnc M C ρ val
    · rw [solvePIA]
      simp only [hnc, ↓reduceIte, evalSystem_append, ih₁ M, ih₂ M, evalFC_or]
      exact (and_congr (orientedLe_gSort _ _) (orientedLe_gSort _ _)).trans
        (sup_le_iff.symm.trans (orientedLe_gSort _ _).symm)
  | @app s o args k₀ hk₀ hside₀ hrank₀ ih₀ =>
    by_cases hnc : Formula.IsNonCritPIA critSort s (.app o args)
    · exact solvePIA_nonCrit_sem critSort rank hnc M C ρ val
    · -- Step 1: Identify the unique critical coordinate `k` and unfold `solvePIAApp`.
      have hex : ∃ k, IsCritIdx critSort rank o args k := ⟨k₀, hk₀, hside₀, hrank₀⟩
      set k := Classical.choose hex
      have hkSpec := Classical.choose_spec hex
      have hkeq : k = k₀ := critIdx_eq critSort hnc hkSpec.2.1 hside₀
      rw [solvePIA_app_eq critSort rank o args M hnc, solvePIAApp]
      simp only [hex, ↓reduceDIte]
      rw [evalSystem_flatMap, evalFC_app]
      have hsub : ∀ side, EvalSystem critSort C ρ val
            (solvePIA critSort rank (s.act (sig.ot o k)) (piaResArg o k M side) (args k)).1
            (solvePIA critSort rank (s.act (sig.ot o k)) (piaResArg o k M side) (args k)).2 ↔
          orientedLe (s.act (sig.ot o k)) ((piaResArg o k M side).eval C ρ val)
            (evalFormula C.toLEAlgebra val (args k)) := fun side ↦ by
        subst hkeq
        exact ih₀ _
      -- Step 2: Expand non-critical side coordinates into list bounds and distribute `C.interp o`.
      let evArg : (j : Fin (sig.arity o)) →
          MStruct' sig α (s.flip.act (sig.ot o j)) → C.Carrier :=
        fun j N ↦ if j = k then evalFormula C.toLEAlgebra val (args k) else N.eval C ρ val
      have hargEq : (fun j ↦ (evalFormula C.toLEAlgebra val (args j) : C.Carrier)) =
          (fun j ↦ listBound (s.flip.act (sig.ot o j))
            ((piaSideLists o args k j).map (evArg j))) :=
        funext fun j ↦ by
          by_cases hjk : j = k
          · subst hjk
            simp only [piaSideLists, evArg, ↓reduceIte]
            exact (listBound_singleton (L := C.Carrier) _ _).symm
          · simp only [piaSideLists, hjk, ↓reduceIte, evArg, List.map_map, Function.comp_def]
            have hmap : List.map
                  (fun x ↦ (MStruct'.cast (act_flip_eq s (sig.ot o j)) x).eval C ρ val)
                  (piaToTerms (s.act (sig.ot o j)) (args j)) =
                List.map (MStruct'.eval C ρ val) (piaToTerms (s.act (sig.ot o j)) (args j)) :=
              List.map_congr_left fun N _ ↦ MStruct'.eval_cast C ρ val _ N
            rw [hmap, SortTag.flip_act, ← SortTag.act_flip]
            exact (piaToTerms_eval critSort (hkSpec.2.1 j hjk) C ρ val).symm
      rw [hargEq, interp_listBound C o (piaSideLists o args k) evArg,
        ← orientedLe_flip, orientedLe_listBound_iff]
      simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      -- Step 3: Apply residuation at coordinate `k` on each side-tuple branch.
      refine forall₂_congr fun side _ ↦ (hsub side).trans ?_
      rw [C.orientedLe_interp_iff_resStructOp o k (fun j ↦ evArg j (side j)) (M.eval C ρ val)]
      have hresEq : C.interpStructOp (sig.resStructOp o k) (fun i ↦
            let j : Fin (sig.arity o) := i.cast (sig.resStructOp_arity o k)
            if j = k then M.eval C ρ val else evArg j (side j)) =
            (piaResArg o k M side).eval C ρ val := by
        rw [piaResArg, MStruct'.eval_cast, resMStruct'_eval]
        refine congrArg (C.interpStructOp (sig.resStructOp o k)) (funext fun i ↦ ?_)
        dsimp only
        split_ifs with hjk
        · exact (MStruct'.eval_cast C ρ val _ M).symm
        · simp [evArg, hjk]
      have hevK : evArg k (side k) = evalFormula C.toLEAlgebra val (args k) := by
        dsimp only [evArg]
        exact ite_eq_left_iff.mpr fun h ↦ (h rfl).elim
      rw [hevK, hresEq, SortTag.flip_act, ← SortTag.act_flip]
      exact (orientedLe_flip _ _ _).symm

/-! #### Ackermann Variable Elimination on Structural Premise Systems -/

private def expandVar [DecidableEq α] (p : α) (t : SortTag) (bounds : List (MStruct' sig α t)) :
    {s : SortTag} → MStruct' sig α s → List (MStruct' sig α s)
  | s, .mvar _ id => [.mvar s id]
  | s, .pvar _ a =>
    if a = p then
      if h : t = s then bounds.map (MStruct'.cast h) else [.pvar s a]
    else
      [.pvar s a]
  | _, .op o args => (listPi (fun i ↦ expandVar p t bounds (args i))).map (.op o)

private theorem expandVar_syn [DecidableEq α] {Pm : SortTag → ℕ → Prop} {Pp : SortTag → α → Prop}
    (p : α) (t : SortTag) (bounds : List (MStruct' sig α t)) {s : SortTag} (M : MStruct' sig α s)
    (hM : M.AllVars Pm (fun s' a ↦ (a = p → s' = t) ∧ (a ≠ p → Pp s' a)))
    (hB : ∀ B ∈ bounds, B.AllVars Pm Pp) :
    ∀ M' ∈ expandVar p t bounds M, M'.AllVars Pm Pp := by
  induction M with
  | mvar _ _ =>
    intro M' hM'
    simp only [expandVar, List.mem_singleton] at hM'
    exact hM' ▸ (MStruct'.allVars_mvar _ _ _ _).mpr ((MStruct'.allVars_mvar _ _ _ _).mp hM)
  | pvar s' a =>
    intro M' hM'
    by_cases hap : a = p
    · subst hap
      have hts : t = s' := ((MStruct'.allVars_pvar _ _ _ _).mp hM |>.1 rfl).symm
      subst hts
      simp only [expandVar, ↓reduceIte, ↓reduceDIte, List.mem_map] at hM'
      rcases hM' with ⟨B, hBm, rfl⟩
      exact (MStruct'.allVars_cast _ _ _ _).mpr (hB B hBm)
    · simp only [expandVar, hap, ↓reduceIte, List.mem_singleton] at hM'
      have hpa := (MStruct'.allVars_pvar _ _ _ _).mp hM |>.2 hap
      exact hM' ▸ (MStruct'.allVars_pvar _ _ _ _).mpr hpa
  | op o args ih =>
    intro M' hM'
    rcases List.mem_map.mp hM' with ⟨f, hf, rfl⟩
    exact (MStruct'.allVars_op _ _ _ _).mpr fun i ↦
      ih i ((MStruct'.allVars_op _ _ _ _).mp hM i) (f i) ((mem_listPi _ _).mp hf i)

private theorem expandVar_eval [DecidableEq α] {Pm : SortTag → ℕ → Prop} (p : α) (t : SortTag)
    (bounds : List (MStruct' sig α t)) {s : SortTag} (M : MStruct' sig α s)
    (ht : M.AllVars Pm (fun s' a ↦ a = p → s' = t))
    (C : CompleteLEAlgebra.{u, v} sig) (ρ : (t' : SortTag) → ℕ → C.Carrier) (val : α → C.Carrier) :
    M.eval C ρ (Function.update val p (listBound t (bounds.map (MStruct'.eval C ρ val)))) =
      listBound s ((expandVar p t bounds M).map (MStruct'.eval C ρ val)) := by
  induction M with
  | mvar _ _ => simp [expandVar, listBound_singleton]
  | pvar s' a =>
    by_cases hap : a = p
    · subst hap
      have hts : t = s' := ((MStruct'.allVars_pvar _ _ _ _).mp ht rfl).symm
      subst hts
      simp only [expandVar, ↓reduceIte, ↓reduceDIte, MStruct'.eval_pvar, Function.update_self,
        List.map_map, Function.comp_def, MStruct'.eval_cast]
    · simp [expandVar, hap, listBound_singleton]
  | op o args ih =>
    simp only [expandVar, MStruct'.eval_op, List.map_map, Function.comp_def]
    rw [show (fun i ↦ (args i).eval C ρ _) =
        (fun i ↦ listBound _ ((expandVar p t bounds (args i)).map (MStruct'.eval C ρ val))) from
      funext fun i ↦ ih i ((MStruct'.allVars_op _ _ _ _).mp ht i)]
    exact interpStructOp_listBound C o (fun i ↦ expandVar p t bounds (args i))
      (fun _ M' ↦ M'.eval C ρ val)

private def pBoundsOf [DecidableEq α] (p : α) (cbs : List (CritBound sig α critSort)) :
    List (MStruct' sig α (critSort p)) :=
  cbs.filterMap fun cb ↦
    if h : cb.1 = p then some (cb.2.cast (congrArg critSort h)) else none

private def elimOneVar [DecidableEq α] (p : α) (cbs : List (CritBound sig α critSort))
    (ncps : List (NonCritPrem sig α)) :
    List (CritBound sig α critSort) × List (NonCritPrem sig α) :=
  let pBounds := pBoundsOf critSort p cbs
  ((cbs.filter fun cb ↦ cb.1 ≠ p).flatMap fun cb ↦
      (expandVar p (critSort p) pBounds cb.2).map fun M' ↦ ⟨cb.1, M'⟩,
   ncps.flatMap fun nc ↦
      (expandVar p (critSort p) pBounds nc.1).flatMap fun L' ↦
        (expandVar p (critSort p) pBounds nc.2).map fun R' ↦ (L', R'))

private theorem not_rank_lt_of_min {p : α} {rest : List α}
    (hp_min : ∀ w ∈ rest, rank p ≤ rank w) {b : α} (hb : b ∈ p :: rest) :
    ¬ rank b < rank p :=
  fun hlt ↦ (List.mem_cons.mp hb).elim
    (fun h ↦ by subst h; exact Nat.lt_irrefl _ hlt)
    (fun hr ↦ absurd hlt (Nat.not_lt.mpr (hp_min b hr)))

private theorem elimOneVar_syn [DecidableEq α] (mvarOk : SortTag → ℕ → Prop) (p : α)
    (rest : List α) (hp_min : ∀ w ∈ rest, rank p ≤ rank w)
    {cbs : List (CritBound sig α critSort)} {ncps : List (NonCritPrem sig α)}
    (hsys : SysSyn critSort rank mvarOk {a | a ∈ p :: rest} cbs ncps) :
    SysSyn critSort rank mvarOk {a | a ∈ rest}
      (elimOneVar critSort p cbs ncps).1 (elimOneVar critSort p cbs ncps).2 := by
  have hpB : ∀ B ∈ pBoundsOf critSort p cbs, B.AllVars mvarOk (fun _ _ ↦ False) := by
    intro B hB
    rcases List.mem_filterMap.mp hB with ⟨cb, hcb, hEq⟩
    by_cases hp : cb.1 = p
    · simp only [hp, ↓reduceDIte, Option.some.injEq] at hEq
      subst hEq
      rw [MStruct'.allVars_cast]
      exact (hsys.1 cb hcb).2.mono (fun _ _ ↦ id) fun _ b ⟨_, hmem, hlt⟩ ↦
        not_rank_lt_of_min rank hp_min hmem (hp ▸ hlt)
    · simp [hp] at hEq
  have hexpNonCrit : ∀ {s : SortTag} {M : MStruct' sig α s},
      M.AllVars mvarOk (fun t b ↦ t = critSort b ∧ b ∈ p :: rest) →
      ∀ M' ∈ expandVar p (critSort p) (pBoundsOf critSort p cbs) M,
        M'.AllVars mvarOk (fun t b ↦ t = critSort b ∧ b ∈ rest) := fun hM M' hM' ↦
    expandVar_syn p (critSort p) _ _
      (hM.mono (fun _ _ ↦ id) fun _ _ ⟨ht, hb⟩ ↦
        ⟨fun ha ↦ ha ▸ ht, fun hbp ↦ ⟨ht, (List.mem_cons.mp hb).resolve_left hbp⟩⟩)
      (fun B hB ↦ (hpB B hB).mono (fun _ _ ↦ id) fun _ _ ↦ False.elim) M' hM'
  refine ⟨fun cb hcb ↦ ?_, fun nc hnc ↦ ?_⟩
  · simp only [elimOneVar, List.mem_flatMap, List.mem_filter, decide_eq_true_eq,
      List.mem_map] at hcb
    rcases hcb with ⟨cb₀, ⟨hcb₀, hne⟩, M', hM', rfl⟩
    have h0 := hsys.1 cb₀ hcb₀
    exact ⟨(List.mem_cons.mp h0.1).resolve_left hne, expandVar_syn p (critSort p) _ cb₀.2
      (h0.2.mono (fun _ _ ↦ id) fun _ _ ⟨ht, hb, hr⟩ ↦
        ⟨fun ha ↦ ha ▸ ht, fun hbp ↦ ⟨ht, (List.mem_cons.mp hb).resolve_left hbp, hr⟩⟩)
      (fun B hB ↦ (hpB B hB).mono (fun _ _ ↦ id) fun _ _ ↦ False.elim) M' hM'⟩
  · simp only [elimOneVar, List.mem_flatMap, List.mem_map] at hnc
    rcases hnc with ⟨nc₀, hnc₀, L', hL', R', hR', rfl⟩
    have h0 := hsys.2 nc₀ hnc₀
    exact ⟨hexpNonCrit h0.1 L' hL', hexpNonCrit h0.2 R' hR'⟩

private theorem elimOneVar_sem [DecidableEq α] {mvarOk : SortTag → ℕ → Prop} (p : α) (rest : List α)
    (hp_min : ∀ w ∈ rest, rank p ≤ rank w) {cbs : List (CritBound sig α critSort)}
    {ncps : List (NonCritPrem sig α)}
    (hsys : SysSyn critSort rank mvarOk {a | a ∈ p :: rest} cbs ncps)
    (C : CompleteLEAlgebra.{u, v} sig) (ρ : (t : SortTag) → ℕ → C.Carrier) (val : α → C.Carrier) :
    (∃ x : C.Carrier, EvalSystem critSort C ρ (Function.update val p x) cbs ncps) ↔
      EvalSystem critSort C ρ val (elimOneVar critSort p cbs ncps).1
        (elimOneVar critSort p cbs ncps).2 := by
  let pBounds := pBoundsOf critSort p cbs
  -- Step 1: Critical bounds for the minimal-rank variable `p` contain no propositional variables.
  have hcongr : ∀ cb ∈ cbs, cb.1 = p → ∀ x : C.Carrier,
      cb.2.eval C ρ (Function.update val p x) = cb.2.eval C ρ val := fun cb hcb hp x ↦
    cb.2.eval_congr_val C ρ ((hsys.1 cb hcb).2.mono (fun _ _ ↦ id) fun _ b ⟨_, hmem, hlt⟩ ↦
      False.elim (not_rank_lt_of_min rank hp_min hmem (hp ▸ hlt)))
  -- Step 2: Summarize all `p`-bounds by their optimal Ackermann value `pStar`.
  let pStar : C.Carrier := listBound (critSort p) (pBounds.map (MStruct'.eval C ρ val))
  have hpB_iff : ∀ x : C.Carrier,
      (∀ cb ∈ cbs, cb.1 = p →
        orientedLe (critSort cb.1) (cb.2.eval C ρ (Function.update val p x))
          (Function.update val p x cb.1)) ↔ orientedLe (critSort p) pStar x := fun x ↦ by
    simp only [pStar, orientedLe_listBound_iff, List.mem_map, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
    refine ⟨fun h B hB ↦ ?_, fun h cb hcb hp ↦ ?_⟩
    · rcases List.mem_filterMap.mp hB with ⟨cb, hcb, hEq⟩
      by_cases hp : cb.1 = p
      · simp only [hp, ↓reduceDIte, Option.some.injEq] at hEq
        subst hEq
        rw [MStruct'.eval_cast, ← hcongr cb hcb hp x]
        simpa [hp, Function.update_self] using h cb hcb hp
      · simp [hp] at hEq
    · have hB := h (cb.2.cast (congrArg critSort hp))
        (List.mem_filterMap.mpr ⟨cb, hcb, by simp only [hp, ↓reduceDIte]⟩)
      rw [MStruct'.eval_cast, ← hcongr cb hcb hp x] at hB
      simpa [hp, Function.update_self] using hB
  -- Step 3: Show substituting `pStar` into remaining premises matches `elimOneVar`.
  have hrest_iff :
      (∀ cb ∈ cbs, cb.1 ≠ p →
        orientedLe (critSort cb.1) (cb.2.eval C ρ (Function.update val p pStar)) (val cb.1)) ∧
      (∀ nc ∈ ncps, nc.1.eval C ρ (Function.update val p pStar) ≤
          nc.2.eval C ρ (Function.update val p pStar)) ↔
      EvalSystem critSort C ρ val (elimOneVar critSort p cbs ncps).1
        (elimOneVar critSort p cbs ncps).2 := by
    have hcb_eq : ∀ cb ∈ cbs,
        orientedLe (critSort cb.1) (cb.2.eval C ρ (Function.update val p pStar)) (val cb.1) ↔
        ∀ M' ∈ expandVar p (critSort p) pBounds cb.2,
          orientedLe (critSort cb.1) (M'.eval C ρ val) (val cb.1) := fun cb hcb ↦ by
      rw [expandVar_eval p (critSort p) pBounds cb.2
        ((hsys.1 cb hcb).2.mono (fun _ _ ↦ id) fun _ _ ⟨ht, _, _⟩ ha ↦ ha ▸ ht) C ρ val,
        orientedLe_listBound_iff]
      simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    have hnc_eq : ∀ nc ∈ ncps,
        nc.1.eval C ρ (Function.update val p pStar) ≤ nc.2.eval C ρ (Function.update val p pStar) ↔
        ∀ L' ∈ expandVar p (critSort p) pBounds nc.1,
        ∀ R' ∈ expandVar p (critSort p) pBounds nc.2, L'.eval C ρ val ≤ R'.eval C ρ val :=
      fun nc hnc ↦ by
        rw [expandVar_eval p (critSort p) pBounds nc.1
            ((hsys.2 nc hnc).1.mono (fun _ _ ↦ id) fun _ _ ⟨ht, _⟩ ha ↦ ha ▸ ht) C ρ val,
          expandVar_eval p (critSort p) pBounds nc.2
            ((hsys.2 nc hnc).2.mono (fun _ _ ↦ id) fun _ _ ⟨ht, _⟩ ha ↦ ha ▸ ht) C ρ val]
        exact listBound_le_listBound_iff _ _ _ _
    simp only [EvalSystem, elimOneVar, List.mem_flatMap, List.mem_filter, decide_eq_true_eq,
      List.mem_map]
    refine ⟨fun ⟨h₁, h₂⟩ ↦ ⟨fun cb ⟨cb₀, ⟨hcb₀, hne⟩, M', hM', hEq⟩ ↦
        hEq ▸ (hcb_eq cb₀ hcb₀).mp (h₁ cb₀ hcb₀ hne) M' hM',
      fun nc ⟨nc₀, hnc₀, L', hL', R', hR', hEq⟩ ↦
        hEq ▸ (hnc_eq nc₀ hnc₀).mp (h₂ nc₀ hnc₀) L' hL' R' hR'⟩,
      fun ⟨h₁, h₂⟩ ↦ ⟨fun cb₀ hcb₀ hne ↦
        (hcb_eq cb₀ hcb₀).mpr fun M' hM' ↦ h₁ ⟨cb₀.1, M'⟩ ⟨cb₀, ⟨hcb₀, hne⟩, M', hM', rfl⟩,
      fun nc₀ hnc₀ ↦ (hnc_eq nc₀ hnc₀).mpr fun L' hL' R' hR' ↦
        h₂ (L', R') ⟨nc₀, hnc₀, L', hL', R', hR', rfl⟩⟩⟩
  -- Step 4: Conclude by monotonicity (forward) and instantiating `x := pStar` (backward).
  rw [← hrest_iff]
  refine ⟨fun ⟨x, hcb_x, hnc_x⟩ ↦ ?_, fun ⟨h₁, h₂⟩ ↦ ⟨pStar, fun cb hcb ↦ ?_, h₂⟩⟩
  · have hpStar_le := (hpB_iff x).mp fun cb hcb _ ↦ hcb_x cb hcb
    have hupd_le : ∀ (t : SortTag) (b : α), t = critSort b →
        orientedLe t (Function.update val p pStar b) (Function.update val p x b) := fun t b ht ↦ by
      by_cases hbp : b = p
      · subst hbp
        simp [ht, Function.update_self, hpStar_le]
      · simp [Function.update_of_ne hbp, orientedLe_refl]
    refine ⟨fun cb hcb hne ↦ ?_, fun nc hnc ↦ ?_⟩
    · have hbx := hcb_x cb hcb
      rw [Function.update_of_ne hne] at hbx
      exact orientedLe_trans (cb.2.eval_mono_val C ρ
        ((hsys.1 cb hcb).2.mono (fun _ _ ↦ id) fun t b ⟨ht, _, _⟩ ↦ hupd_le t b ht)) hbx
    · exact le_trans ((orientedLe_fSort _ _).mp (nc.1.eval_mono_val C ρ
          ((hsys.2 nc hnc).1.mono (fun _ _ ↦ id) fun t b ⟨ht, _⟩ ↦ hupd_le t b ht)))
        (le_trans (hnc_x nc hnc) ((orientedLe_gSort _ _).mp (nc.2.eval_mono_val C ρ
          ((hsys.2 nc hnc).2.mono (fun _ _ ↦ id) fun t b ⟨ht, _⟩ ↦ hupd_le t b ht))))
  · by_cases hp : cb.1 = p
    · exact (hpB_iff pStar).mpr (orientedLe_refl _ _) cb hcb hp
    · rw [Function.update_of_ne hp]
      exact h₁ cb hcb hp

private def elimVars [DecidableEq α] : List α → List (CritBound sig α critSort) →
    List (NonCritPrem sig α) → List (CritBound sig α critSort) × List (NonCritPrem sig α)
  | [], cbs, ncps => (cbs, ncps)
  | p :: rest, cbs, ncps =>
    let r := elimOneVar critSort p cbs ncps
    elimVars rest r.1 r.2

private theorem elimVars_syn [DecidableEq α] (mvarOk : SortTag → ℕ → Prop) (vs : List α)
    (hsorted : vs.Pairwise fun a b ↦ rank a ≤ rank b) {cbs : List (CritBound sig α critSort)}
    {ncps : List (NonCritPrem sig α)} (hsys : SysSyn critSort rank mvarOk {a | a ∈ vs} cbs ncps) :
    (elimVars critSort vs cbs ncps).1 = [] ∧
    ∀ nc ∈ (elimVars critSort vs cbs ncps).2,
      nc.1.AllVars mvarOk (fun _ _ ↦ False) ∧ nc.2.AllVars mvarOk (fun _ _ ↦ False) := by
  induction vs generalizing cbs ncps with
  | nil =>
    have hcbNil : cbs = [] := by
      cases cbs with
      | nil => rfl
      | cons cb _ => exact absurd (hsys.1 cb (by simp)).1 (by simp)
    subst hcbNil
    exact ⟨rfl, fun nc hnc ↦
      ⟨(hsys.2 nc hnc).1.mono (fun _ _ ↦ id) fun _ _ h ↦ absurd h.2 (by simp),
       (hsys.2 nc hnc).2.mono (fun _ _ ↦ id) fun _ _ h ↦ absurd h.2 (by simp)⟩⟩
  | cons p rest ih =>
    rcases List.pairwise_cons.mp hsorted with ⟨hp_min, hrest_sorted⟩
    exact ih hrest_sorted (elimOneVar_syn critSort rank mvarOk p rest hp_min hsys)

private theorem elimVars_sem [DecidableEq α] {mvarOk : SortTag → ℕ → Prop} (vs : List α)
    (hsorted : vs.Pairwise fun a b ↦ rank a ≤ rank b) {cbs : List (CritBound sig α critSort)}
    {ncps : List (NonCritPrem sig α)} (hsys : SysSyn critSort rank mvarOk {a | a ∈ vs} cbs ncps)
    (C : CompleteLEAlgebra.{u, v} sig) (ρ : (t : SortTag) → ℕ → C.Carrier) :
    (∃ val : α → C.Carrier, EvalSystem critSort C ρ val cbs ncps) ↔
      ∀ nc ∈ (elimVars critSort vs cbs ncps).2,
        nc.1.eval C ρ (fun _ ↦ ⊥) ≤ nc.2.eval C ρ (fun _ ↦ ⊥) := by
  induction vs generalizing cbs ncps with
  | nil =>
    have hcbNil : cbs = [] := by
      cases cbs with
      | nil => rfl
      | cons cb _ => exact absurd (hsys.1 cb (by simp)).1 (by simp)
    subst hcbNil
    simp only [elimVars, EvalSystem, List.not_mem_nil, false_implies, implies_true, true_and]
    exact ⟨fun ⟨val, h⟩ nc hnc ↦ by
        rw [nc.1.eval_congr_val C ρ (val₂ := val)
              ((hsys.2 nc hnc).1.mono (fun _ _ ↦ id) fun _ _ h ↦ absurd h.2 (by simp)),
            nc.2.eval_congr_val C ρ (val₂ := val)
              ((hsys.2 nc hnc).2.mono (fun _ _ ↦ id) fun _ _ h ↦ absurd h.2 (by simp))]
        exact h nc hnc,
      fun h ↦ ⟨fun _ ↦ ⊥, h⟩⟩
  | cons p rest ih =>
    rcases List.pairwise_cons.mp hsorted with ⟨hp_min, hrest_sorted⟩
    rw [elimVars, ← ih hrest_sorted (elimOneVar_syn critSort rank mvarOk p rest hp_min hsys)]
    exact ⟨fun ⟨val, hval⟩ ↦ ⟨val, (elimOneVar_sem critSort rank p rest hp_min hsys C ρ val).mp
        ⟨val p, by simpa only [Function.update_eq_self] using hval⟩⟩,
      fun ⟨val, hval⟩ ↦ by
        rcases (elimOneVar_sem critSort rank p rest hp_min hsys C ρ val).mpr hval with ⟨x, hx⟩
        exact ⟨Function.update val p x, hx⟩⟩

end SystemSolve

/-! #### Variable Collection, Sorting, and Rule Assembly -/

private def formulaVarList : Formula sig α → List α
  | .atom a => [a]
  | .bot | .top => []
  | .and φ ψ | .or φ ψ => formulaVarList φ ++ formulaVarList ψ
  | .app _ args => (List.finRange _).flatMap fun i ↦ formulaVarList (args i)

private theorem mem_formulaVarList (φ : Formula sig α) (a : α) :
    a ∈ formulaVarList φ ↔ a ∈ φ.vars .pos ∪ φ.vars .dual := by
  induction φ with
  | atom _ | bot | top => simp [formulaVarList]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ =>
    simp only [formulaVarList, List.mem_append, ih₁, ih₂, Set.mem_union,
      Formula.vars_and, Formula.vars_or]
    tauto
  | app o args ih =>
    simp only [formulaVarList, List.mem_flatMap, List.mem_finRange, true_and, ih]
    refine ⟨fun ⟨i, hi⟩ ↦ Formula.mem_vars_union_app o args i hi, fun h ↦ ?_⟩
    simp only [Set.mem_union, Formula.vars_app, Set.mem_iUnion] at h
    rcases h with ⟨i, hi⟩ | ⟨i, hi⟩ <;> cases hot : sig.ot o i <;>
      first
      | exact ⟨i, Or.inl (by simpa [hot] using hi)⟩
      | exact ⟨i, Or.inr (by simpa [hot] using hi)⟩

private def sortByRank (rank : α → ℕ) (l : List α) : List α :=
  l.mergeSort fun a b ↦ decide (rank a ≤ rank b)

private theorem sortByRank_spec (rank : α → ℕ) (l : List α) :
    (∀ x, x ∈ sortByRank rank l ↔ x ∈ l) ∧
    (sortByRank rank l).Pairwise fun x y ↦ rank x ≤ rank y :=
  ⟨fun _ ↦ List.mem_mergeSort, by
    simpa only [sortByRank, decide_eq_true_eq] using List.pairwise_mergeSort (l := l)
      (le := fun a b ↦ decide (rank a ≤ rank b))
      (fun _ _ _ h₁ h₂ ↦ decide_eq_true (le_trans (of_decide_eq_true h₁) (of_decide_eq_true h₂)))
      (fun a b ↦ by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)⟩

private theorem pairSystem_syn (critSort : α → SortTag) (rank : α → ℕ)
    (T₁ : SkelTree sig α .fSort) (T₂ : SkelTree sig α .gSort)
    (hT₁ : T₁.AllLeaves (Formula.IsAnalyticPIA critSort rank))
    (hT₂ : T₂.AllLeaves (Formula.IsAnalyticPIA critSort rank)) :
    let concl : MSequent sig := ((assignSkel [0] T₁).1, (assignSkel [1] T₂).1)
    let leaves := (assignSkel [0] T₁).2 ++ (assignSkel [1] T₂).2
    let allVars := sortByRank rank (leaves.flatMap fun e ↦ formulaVarList e.2.2)
    let cbs := leaves.flatMap fun e ↦ (solvePIA critSort rank e.1 (.mvar e.1 e.2.1) e.2.2).1
    let ncps := leaves.flatMap fun e ↦ (solvePIA critSort rank e.1 (.mvar e.1 e.2.1) e.2.2).2
    (∀ s id, concl.occCount s id ≤ 1) ∧
    (∀ e ∈ leaves, 0 < concl.occCount e.1 e.2.1 ∧ Formula.IsAnalyticPIA critSort rank e.1 e.2.2 ∧
      e.2.2.vars .pos ∪ e.2.2.vars .dual ⊆ {a | a ∈ allVars}) ∧
    SysSyn critSort rank (fun s' j ↦ 0 < concl.occCount s' j) {a | a ∈ allVars} cbs ncps := by
  have hs₁ := assignSkel_syn [0] T₁
  have hs₂ := assignSkel_syn [1] T₂
  let concl : MSequent sig := ((assignSkel [0] T₁).1, (assignSkel [1] T₂).1)
  let leaves := (assignSkel [0] T₁).2 ++ (assignSkel [1] T₂).2
  let allVars := sortByRank rank (leaves.flatMap fun e ↦ formulaVarList e.2.2)
  have hleaves : ∀ e ∈ leaves, 0 < concl.occCount e.1 e.2.1 ∧
      Formula.IsAnalyticPIA critSort rank e.1 e.2.2 ∧
      e.2.2.vars .pos ∪ e.2.2.vars .dual ⊆ {a | a ∈ allVars} := fun e he ↦ by
    refine ⟨?_, (List.mem_append.mp he).elim (hs₁.2.2.2.2.1 _ hT₁ e) (hs₂.2.2.2.2.1 _ hT₂ e),
      fun a ha ↦ (sortByRank_spec rank _).1 a |>.mpr
        (List.mem_flatMap.mpr ⟨e, he, (mem_formulaVarList e.2.2 a).mpr ha⟩)⟩
    rw [MSequent.occCount_mk]
    rcases List.mem_append.mp he with h | h
    · have := (hs₁.2.2.1 e h).1
      omega
    · have := (hs₂.2.2.1 e h).1
      omega
  refine ⟨fun s id ↦ ?_, hleaves, fun cb hcb ↦ ?_, fun nc hnc ↦ ?_⟩
  · rw [MSequent.occCount_mk]
    by_cases h₁ : 0 < (assignSkel [0] T₁).1.occCount s id
    · rcases hs₁.1 s id h₁ with ⟨l₁, hl₁⟩
      have h2z : (assignSkel [1] T₂).1.occCount s id = 0 := by
        by_contra hne
        rcases hs₂.1 s id (Nat.pos_of_ne_zero hne) with ⟨l₂, hl₂⟩
        have hEq := encodePath_injective (hl₁.symm.trans hl₂)
        simp at hEq
      have hle := hs₁.2.1 s id
      omega
    · have hle := hs₂.2.1 s id
      omega
  · rcases List.mem_flatMap.mp hcb with ⟨e, he, hcb'⟩
    have ⟨hocc, hpia, hvs⟩ := hleaves e he
    exact (solvePIA_syn critSort rank (fun s' j ↦ 0 < concl.occCount s' j) {a | a ∈ allVars}
      hpia hvs (.mvar e.1 e.2.1) ((MStruct'.allVars_mvar _ _ _ _).mpr hocc)).1 cb hcb'
  · rcases List.mem_flatMap.mp hnc with ⟨e, he, hnc'⟩
    have ⟨hocc, hpia, hvs⟩ := hleaves e he
    exact (solvePIA_syn critSort rank (fun s' j ↦ 0 < concl.occCount s' j) {a | a ∈ allVars}
      hpia hvs (.mvar e.1 e.2.1) ((MStruct'.allVars_mvar _ _ _ _).mpr hocc)).2 nc hnc'

private noncomputable def buildRuleFromPair (critSort : α → SortTag) (rank : α → ℕ)
    (T₁ : SkelTree sig α .fSort) (T₂ : SkelTree sig α .gSort)
    (hT₁ : T₁.AllLeaves (Formula.IsAnalyticPIA critSort rank))
    (hT₂ : T₂.AllLeaves (Formula.IsAnalyticPIA critSort rank)) : AnalyticStructuralRule sig :=
  let _ := Classical.decEq α
  let concl : MSequent sig := ((assignSkel [0] T₁).1, (assignSkel [1] T₂).1)
  let leaves := (assignSkel [0] T₁).2 ++ (assignSkel [1] T₂).2
  let allVars := sortByRank rank (leaves.flatMap fun e ↦ formulaVarList e.2.2)
  let cbs := leaves.flatMap fun e ↦ (solvePIA critSort rank e.1 (.mvar e.1 e.2.1) e.2.2).1
  let ncps := leaves.flatMap fun e ↦ (solvePIA critSort rank e.1 (.mvar e.1 e.2.1) e.2.2).2
  let elim := elimVars critSort allVars cbs ncps
  have hps := pairSystem_syn critSort rank T₁ T₂ hT₁ hT₂
  have helim := elimVars_syn critSort rank (fun s' j ↦ 0 < concl.occCount s' j)
    allVars (sortByRank_spec rank _).2 hps.2.2
  { numPrem := elim.2.length
    premises := fun i ↦
      let nc := elim.2[i]
      let hok := helim.2 nc (List.getElem_mem i.isLt)
      (nc.1.toMStruct hok.1, nc.2.toMStruct hok.2)
    concl := concl
    concl_linear := hps.1
    prem_subset_concl := fun i s id hpos ↦ by
      dsimp only at hpos
      rw [MSequent.occCount_mk] at hpos
      have hok := helim.2 elim.2[i] (List.getElem_mem i.isLt)
      by_cases h₁ : 0 < (elim.2[i].1.toMStruct hok.1).occCount s id
      · exact elim.2[i].1.occCount_toMStruct_pos hok.1 s id h₁
      · exact elim.2[i].2.occCount_toMStruct_pos hok.2 s id (by omega) }

private theorem buildRuleFromPair_allPrimConcl (critSort : α → SortTag) (rank : α → ℕ)
    (T₁ : SkelTree sig α .fSort) (T₂ : SkelTree sig α .gSort)
    (hT₁ : T₁.AllLeaves (Formula.IsAnalyticPIA critSort rank))
    (hT₂ : T₂.AllLeaves (Formula.IsAnalyticPIA critSort rank)) :
    (buildRuleFromPair critSort rank T₁ T₂ hT₁ hT₂).AllPrimConcl := by
  rw [AnalyticStructuralRule.allPrimConcl_iff, buildRuleFromPair, MSequent.allPrim_mk]
  exact ⟨(assignSkel_syn [0] T₁).2.2.2.1, (assignSkel_syn [1] T₂).2.2.2.1⟩

private theorem buildRuleFromPair_valid_iff (critSort : α → SortTag) (rank : α → ℕ)
    (T₁ : SkelTree sig α .fSort) (T₂ : SkelTree sig α .gSort)
    (hT₁ : T₁.AllLeaves (Formula.IsAnalyticPIA critSort rank))
    (hT₂ : T₂.AllLeaves (Formula.IsAnalyticPIA critSort rank)) (C : CompleteLEAlgebra.{u, v} sig) :
    (∀ val : α → C.Carrier, T₁.eval C val ≤ T₂.eval C val) ↔
      ValidRule C (buildRuleFromPair critSort rank T₁ T₂ hT₁ hT₂) := by
  let _ := Classical.decEq α
  have hps := pairSystem_syn critSort rank T₁ T₂ hT₁ hT₂
  have hs₁ := assignSkel_syn [0] T₁
  have hs₂ := assignSkel_syn [1] T₂
  let leaves := (assignSkel [0] T₁).2 ++ (assignSkel [1] T₂).2
  let allVars := sortByRank rank (leaves.flatMap fun e ↦ formulaVarList e.2.2)
  let cbs := leaves.flatMap fun e ↦ (solvePIA critSort rank e.1 (.mvar e.1 e.2.1) e.2.2).1
  let ncps := leaves.flatMap fun e ↦ (solvePIA critSort rank e.1 (.mvar e.1 e.2.1) e.2.2).2
  let elim := elimVars critSort allVars cbs ncps
  -- Step 1: Characterize satisfaction of the generated premises via Ackermann elimination.
  have hprem_iff : ∀ ρ : (t : SortTag) → ℕ → C.Carrier,
      (∀ i : Fin (buildRuleFromPair critSort rank T₁ T₂ hT₁ hT₂).numPrem,
        evalMStruct C ρ ((buildRuleFromPair critSort rank T₁ T₂ hT₁ hT₂).premises i).1 ≤
          evalMStruct C ρ ((buildRuleFromPair critSort rank T₁ T₂ hT₁ hT₂).premises i).2) ↔
      ∃ val : α → C.Carrier,
        ∀ e ∈ leaves, orientedLe e.1 (ρ e.1 e.2.1) (evalFormula C.toLEAlgebra val e.2.2) := by
    intro ρ
    have h₁ : (∀ i : Fin (buildRuleFromPair critSort rank T₁ T₂ hT₁ hT₂).numPrem,
        evalMStruct C ρ ((buildRuleFromPair critSort rank T₁ T₂ hT₁ hT₂).premises i).1 ≤
          evalMStruct C ρ ((buildRuleFromPair critSort rank T₁ T₂ hT₁ hT₂).premises i).2) ↔
        ∀ nc ∈ elim.2, nc.1.eval C ρ (fun _ ↦ ⊥) ≤ nc.2.eval C ρ (fun _ ↦ ⊥) := by
      dsimp only [buildRuleFromPair]
      exact ⟨fun h nc hnc ↦ by
          rcases List.mem_iff_getElem.mp hnc with ⟨i, hi, rfl⟩
          have h' := h ⟨i, hi⟩
          rwa [MStruct'.eval_toMStruct C ρ (fun _ ↦ ⊥),
            MStruct'.eval_toMStruct C ρ (fun _ ↦ ⊥)] at h',
        fun h i ↦ by
          rw [MStruct'.eval_toMStruct C ρ (fun _ ↦ ⊥), MStruct'.eval_toMStruct C ρ (fun _ ↦ ⊥)]
          exact h elim.2[i] (List.getElem_mem i.isLt)⟩
    rw [h₁, ← elimVars_sem critSort rank allVars (sortByRank_spec rank _).2 hps.2.2 C ρ]
    refine exists_congr fun val ↦ (evalSystem_flatMap critSort C ρ val leaves
      (fun e ↦ solvePIA critSort rank e.1 (.mvar e.1 e.2.1) e.2.2)).trans
      (forall₂_congr fun e he ↦ (solvePIA_sem critSort rank (hps.2.1 e he).2.1
        (.mvar e.1 e.2.1) C ρ val).trans (by rw [MStruct'.eval_mvar]))
  -- Step 2: Deduce rule validity from inequality validity and conversely via leaf lookup.
  rw [validRule_iff]
  refine ⟨fun hT ρ hprem ↦ ?_, fun hrule val ↦ ?_⟩
  · rcases (hprem_iff ρ).mp hprem with ⟨val, hval⟩
    have h₁ : evalMStruct C ρ (assignSkel [0] T₁).1 ≤ T₁.eval C val :=
      (orientedLe_fSort _ _).mp
        ((assignSkel_sem [0] T₁ C val ρ).1 fun e he ↦ hval e (List.mem_append_left _ he))
    have h₂ : T₂.eval C val ≤ evalMStruct C ρ (assignSkel [1] T₂).1 :=
      (orientedLe_gSort _ _).mp
        ((assignSkel_sem [1] T₂ C val ρ).1 fun e he ↦ hval e (List.mem_append_right _ he))
    exact le_trans h₁ (le_trans (hT val) h₂)
  · have huniq : ∀ e₁ ∈ leaves, ∀ e₂ ∈ leaves, e₁.2.1 = e₂.2.1 → e₁ = e₂ := by
      intro e₁ h₁ e₂ h₂ hEq
      rcases List.mem_append.mp h₁ with h₁ | h₁ <;> rcases List.mem_append.mp h₂ with h₂ | h₂
      · exact hs₁.2.2.2.2.2 e₁ h₁ e₂ h₂ hEq
      · rcases (hs₁.2.2.1 e₁ h₁).2 with ⟨l₁, hl₁⟩
        rcases (hs₂.2.2.1 e₂ h₂).2 with ⟨l₂, hl₂⟩
        have h' := encodePath_injective (hl₁.symm.trans (hEq.trans hl₂))
        simp at h'
      · rcases (hs₂.2.2.1 e₁ h₁).2 with ⟨l₁, hl₁⟩
        rcases (hs₁.2.2.1 e₂ h₂).2 with ⟨l₂, hl₂⟩
        have h' := encodePath_injective (hl₁.symm.trans (hEq.trans hl₂))
        simp at h'
      · exact hs₂.2.2.2.2.2 e₁ h₁ e₂ h₂ hEq
    let ρ : (t : SortTag) → ℕ → C.Carrier := fun _ id ↦ leafLookup C val leaves id
    have hρ_eq : ∀ e ∈ leaves, ρ e.1 e.2.1 = evalFormula C.toLEAlgebra val e.2.2 :=
      fun e he ↦ leafLookup_mem C val leaves huniq he
    rw [← (assignSkel_sem [0] T₁ C val ρ).2 fun e he ↦ hρ_eq e (List.mem_append_left _ he),
      ← (assignSkel_sem [1] T₂ C val ρ).2 fun e he ↦ hρ_eq e (List.mem_append_right _ he)]
    exact hrule ρ ((hprem_iff ρ).mpr
      ⟨val, fun e he ↦ by rw [hρ_eq e he]; exact orientedLe_refl _ _⟩)

end ALBAEngine

/-! ### Part 2: Public ALBA Reduction Theorems -/

/-- Constructive ALBA reduction mapping any analytic inductive LE-inequality `ineq` to a finite
list of analytic structural rules over `sig`. -/
noncomputable def analyticInductiveToRules {sig : LESig.{u}} {α : Type w}
    (ineq : AnalyticInductiveIneq sig α) : List (AnalyticStructuralRule sig) :=
  let hEx := isAnalyticInductive_iff.mp ineq.isAnalyticInductive
  let critSort := Classical.choose hEx
  let hExRank := Classical.choose_spec hEx
  let rank := Classical.choose hExRank
  let hSkel := Classical.choose_spec hExRank
  let ts₁ := (splitSkel critSort rank .fSort ineq.lhs).attach
  let ts₂ := (splitSkel critSort rank .gSort ineq.rhs).attach
  ts₁.flatMap fun ⟨T₁, hT₁⟩ ↦
    ts₂.map fun ⟨T₂, hT₂⟩ ↦
      buildRuleFromPair critSort rank T₁ T₂
        (splitSkel_allLeaves critSort rank hSkel.1 T₁ hT₁)
        (splitSkel_allLeaves critSort rank hSkel.2 T₂ hT₂)

/-- Every analytic structural rule produced by `analyticInductiveToRules` has an all-primitive
conclusion (only primitive structural connectives from the Skeleton appear in the conclusion). -/
theorem analyticInductiveToRules_allPrimConcl {sig : LESig.{u}} {α : Type w}
    (ineq : AnalyticInductiveIneq sig α) {r : AnalyticStructuralRule sig}
    (hr : r ∈ analyticInductiveToRules ineq) : r.AllPrimConcl := by
  simp only [analyticInductiveToRules, List.mem_flatMap, List.mem_map, List.mem_attach,
    true_and, Subtype.exists] at hr
  rcases hr with ⟨T₁, _, T₂, _, rfl⟩
  exact buildRuleFromPair_allPrimConcl _ _ T₁ T₂ _ _

/-- Algebraic equivalence of the ALBA reduction: on every `CompleteLEAlgebra sig`, an analytic
inductive LE-inequality is valid if and only if every analytic structural rule in
`analyticInductiveToRules ineq` is valid. -/
theorem analyticInductive_to_rules_iff {sig : LESig.{u}} {α : Type w}
    (ineq : AnalyticInductiveIneq sig α) (C : CompleteLEAlgebra.{u, v} sig) :
    ValidFormula C.toLEAlgebra ineq.lhs ineq.rhs ↔
      ∀ r ∈ analyticInductiveToRules ineq, ValidRule C r := by
  set hEx := isAnalyticInductive_iff.mp ineq.isAnalyticInductive
  set critSort := Classical.choose hEx
  set hExRank := Classical.choose_spec hEx
  set rank := Classical.choose hExRank
  set hSkel := Classical.choose_spec hExRank
  rw [validFormula_iff]
  have hsplit : (∀ val : α → C.Carrier,
        (evalFormula C.toLEAlgebra val ineq.lhs : C.Carrier) ≤
          evalFormula C.toLEAlgebra val ineq.rhs) ↔
      ∀ T₁ ∈ splitSkel critSort rank .fSort ineq.lhs,
      ∀ T₂ ∈ splitSkel critSort rank .gSort ineq.rhs,
      ∀ val : α → C.Carrier, T₁.eval C val ≤ T₂.eval C val := by
    have hval_iff : ∀ val : α → C.Carrier,
        (evalFormula C.toLEAlgebra val ineq.lhs : C.Carrier) ≤
          evalFormula C.toLEAlgebra val ineq.rhs ↔
        ∀ T₁ ∈ splitSkel critSort rank .fSort ineq.lhs,
        ∀ T₂ ∈ splitSkel critSort rank .gSort ineq.rhs,
          T₁.eval C val ≤ T₂.eval C val := fun val ↦ by
      rw [← splitSkel_eval critSort rank hSkel.1 C val,
        ← splitSkel_eval critSort rank hSkel.2 C val]
      exact listBound_le_listBound_iff (L := C.Carrier) _ _ _ _
    exact ⟨fun h T₁ hT₁ T₂ hT₂ val ↦ (hval_iff val).mp (h val) T₁ hT₁ T₂ hT₂,
      fun h val ↦ (hval_iff val).mpr fun T₁ hT₁ T₂ hT₂ ↦ h T₁ hT₁ T₂ hT₂ val⟩
  change (∀ val : α → C.Carrier, (evalFormula C.toLEAlgebra val ineq.lhs : C.Carrier) ≤
      evalFormula C.toLEAlgebra val ineq.rhs) ↔ _
  rw [hsplit]
  simp only [analyticInductiveToRules, List.mem_flatMap, List.mem_map, List.mem_attach,
    true_and, Subtype.exists]
  exact ⟨fun hall _ ⟨T₁, hT₁, T₂, hT₂, hEq⟩ ↦ by
      subst hEq
      exact (buildRuleFromPair_valid_iff critSort rank T₁ T₂ _ _ C).mp (hall T₁ hT₁ T₂ hT₂),
    fun hrules T₁ hT₁ T₂ hT₂ ↦
      (buildRuleFromPair_valid_iff critSort rank T₁ T₂ _ _ C).mpr
        (hrules _ ⟨T₁, hT₁, T₂, hT₂, rfl⟩)⟩

/-- Every analytic inductive LE-inequality `φ ≤ ψ` is algebraically equivalent on all
`CompleteLEAlgebra sig`s to a finite list of analytic structural rules (all having primitive
conclusions). -/
theorem analyticInductive_to_rules {sig : LESig.{u}} {α : Type w} {φ ψ : Formula sig α}
    (h : IsAnalyticInductive φ ψ) :
    ∃ rules : List (AnalyticStructuralRule sig),
      (∀ r ∈ rules, r.AllPrimConcl) ∧
      ∀ (C : CompleteLEAlgebra.{u, v} sig),
        ValidFormula C.toLEAlgebra φ ψ ↔ ∀ r ∈ rules, ValidRule C r :=
  ⟨analyticInductiveToRules ⟨φ, ψ, h⟩,
    fun _ hr ↦ analyticInductiveToRules_allPrimConcl ⟨φ, ψ, h⟩ hr,
    fun C ↦ analyticInductive_to_rules_iff ⟨φ, ψ, h⟩ C⟩

end DisplayCalculus
