module

public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.GroupTheory.Perm.Basic

import Mathlib.Data.Nat.Notation

/-!
# Syntax, Names, Permutations, Contractiveness, and Contexts in APCP

This module formalizes the core process syntax of Asynchronous Priority-based Classical Processes
(APCP) with parameterized recursion, together with structural size and recursion principles, free,
active, and pending channel names, free recursion variables, bijective renamings, guardedness and
contractiveness, and process evaluation contexts.

## Main declarations

- `APCP.Proc`, `APCP.Proc.stdRes`, `APCP.Proc.fwdRes`, `APCP.Proc.size`, `APCP.Proc.size_pos`,
  `APCP.Proc.size_lt_branch_of_mem`, `APCP.Proc.recOnStrong`, `APCP.Proc.size_rec`: process syntax
  and structural induction principles.
- `APCP.Proc.fn`, `APCP.Proc.frv`, `APCP.Proc.an`, `APCP.Proc.an_subset_fn`, `APCP.Proc.pn`: free,
  active, and pending channel names and free recursion variables.
- `APCP.Proc.permName`, `APCP.Proc.permRec`, `APCP.Proc.permName_one`, `APCP.Proc.permName_mul`,
  `APCP.Proc.fn_permName`, `APCP.Proc.mem_fn_permName`, `APCP.Proc.an_permName`,
  `APCP.Proc.pn_permName`, `APCP.Proc.permName_swap_conj`, `APCP.Proc.permRec_one`,
  `APCP.Proc.permRec_mul`, `APCP.Proc.frv_permRec`: bijective permutations and equivariance laws.
- `APCP.Proc.hasActionOrFwd`, `APCP.Proc.unguardedRecCalls`,
  `APCP.Proc.unguardedRecCalls_eq_frv_of_not_hasActionOrFwd`, `APCP.Proc.IsContractive`,
  `APCP.Proc.isContractive_permName`: action guardedness and contractiveness.
- `APCP.EvalCtx`, `APCP.EvalCtx.fill`, `APCP.EvalCtx.fn`, `APCP.EvalCtx.permName`,
  `APCP.EvalCtx.fill_permName`, `APCP.EvalCtx.fn_permName`: evaluation contexts.
- `APCP.exists_live_shape`, `APCP.exists_not_isContractive`: contractiveness non-vacuity and
  refutation witnesses.
-/

public section

namespace APCP

universe u v w

/-- Process terms of Asynchronous Priority-based Classical Processes (APCP) with parameterized
recursion over channel names `Name`, branch labels `Label`, and recursion variables `RecVar`. -/
inductive Proc (Name : Type u) (Label : Type v) (RecVar : Type w) : Type (max u v w)
  | output (x y z : Name)
  | input (x y z : Name) (body : Proc Name Label RecVar)
  | select (x z : Name) (label : Label)
  | branch (x z : Name) (branches : List (Label × Proc Name Label RecVar))
  | res (fwdEnabled : Bool) (x y : Name) (body : Proc Name Label RecVar)
  | par (left right : Proc Name Label RecVar)
  | nil
  | fwd (x y : Name)
  | recDef (var : RecVar) (params : List Name) (body : Proc Name Label RecVar)
  | recCall (var : RecVar) (args : List Name)

namespace Proc

section Basic

variable {Name : Type u} {Label : Type v} {RecVar : Type w}

/-- Standard non-forwarding channel restriction `(ν x y) body`. -/
def stdRes (x y : Name) (body : Proc Name Label RecVar) : Proc Name Label RecVar :=
  Proc.res false x y body

/-- Definitional characterization of `Proc.stdRes`. -/
theorem stdRes_def :
    (stdRes : Name → Name → Proc Name Label RecVar → Proc Name Label RecVar) =
      Proc.res false := by rfl

@[simp]
theorem stdRes_apply (x y : Name) (body : Proc Name Label RecVar) :
    stdRes x y body = Proc.res false x y body := by rfl

/-- Forwarding-enabled channel restriction. -/
def fwdRes (x y : Name) (body : Proc Name Label RecVar) : Proc Name Label RecVar :=
  Proc.res true x y body

/-- Definitional characterization of `Proc.fwdRes`. -/
theorem fwdRes_def :
    (fwdRes : Name → Name → Proc Name Label RecVar → Proc Name Label RecVar) =
      Proc.res true := by rfl

@[simp]
theorem fwdRes_apply (x y : Name) (body : Proc Name Label RecVar) :
    fwdRes x y body = Proc.res true x y body := by rfl

private lemma foldr_attach {α β : Type*} (l : List α) (f : α → β → β) (b : β) :
    l.attach.foldr (fun p acc ↦ f p.1 acc) b = l.foldr f b := by
  induction l with
  | nil => rfl
  | cons a as ih => simp [List.attach_cons, List.foldr_map, ih]

private lemma map_attach {α β : Type*} (l : List α) (f : α → β) :
    l.attach.map (fun p ↦ f p.1) = l.map f := by
  induction l with
  | nil => rfl
  | cons a as ih => simp [List.attach_cons, Function.comp_def, ih]

/-- Structural size of a process term, strictly positive on every process. -/
def size : Proc Name Label RecVar → ℕ
  | .output _ _ _ => 1
  | .input _ _ _ P => 1 + P.size
  | .select _ _ _ => 1
  | .branch _ _ bs => 1 + bs.attach.foldr (fun p acc ↦ p.1.2.size + acc) 0
  | .res _ _ _ P => 1 + P.size
  | .par P Q => 1 + P.size + Q.size
  | .nil => 1
  | .fwd _ _ => 1
  | .recDef _ _ P => 1 + P.size
  | .recCall _ _ => 1
termination_by P => sizeOf P
decreasing_by
  all_goals simp_wf
  all_goals
    first
    | omega
    | (have := List.sizeOf_lt_of_mem p.2
       cases hp : p.1
       simp_all
       omega)

@[simp] theorem size_output (x y z : Name) :
    (Proc.output x y z : Proc Name Label RecVar).size = 1 := by rw [size]

@[simp] theorem size_input (x y z : Name) (P : Proc Name Label RecVar) :
    (Proc.input x y z P).size = 1 + P.size := by rw [size]

@[simp] theorem size_select (x z : Name) (l : Label) :
    (Proc.select x z l : Proc Name Label RecVar).size = 1 := by rw [size]

@[simp] theorem size_branch (x z : Name) (bs : List (Label × Proc Name Label RecVar)) :
    (Proc.branch x z bs).size = 1 + bs.foldr (fun p acc ↦ p.2.size + acc) 0 := by
  rw [size]
  exact congrArg (1 + ·) (foldr_attach bs (fun q acc ↦ q.2.size + acc) 0)

@[simp] theorem size_res (fwd : Bool) (x y : Name) (P : Proc Name Label RecVar) :
    (Proc.res fwd x y P).size = 1 + P.size := by rw [size]

@[simp] theorem size_par (P Q : Proc Name Label RecVar) :
    (Proc.par P Q).size = 1 + P.size + Q.size := by rw [size]

@[simp] theorem size_nil : (Proc.nil : Proc Name Label RecVar).size = 1 := by rw [size]

@[simp] theorem size_fwd (x y : Name) :
    (Proc.fwd x y : Proc Name Label RecVar).size = 1 := by rw [size]

@[simp] theorem size_recDef (X : RecVar) (zs : List Name) (P : Proc Name Label RecVar) :
    (Proc.recDef X zs P).size = 1 + P.size := by rw [size]

@[simp] theorem size_recCall (X : RecVar) (zs : List Name) :
    (Proc.recCall X zs : Proc Name Label RecVar).size = 1 := by rw [size]

/-- Definitional unfolding of `Proc.size`. -/
theorem size_def (P : Proc Name Label RecVar) :
    P.size = match P with
      | .output _ _ _ => 1
      | .input _ _ _ P => 1 + P.size
      | .select _ _ _ => 1
      | .branch _ _ bs => 1 + bs.foldr (fun p acc ↦ p.2.size + acc) 0
      | .res _ _ _ P => 1 + P.size
      | .par P Q => 1 + P.size + Q.size
      | .nil => 1
      | .fwd _ _ => 1
      | .recDef _ _ P => 1 + P.size
      | .recCall _ _ => 1 := by cases P <;> simp

/-- Every process term has strictly positive structural size. -/
theorem size_pos (P : Proc Name Label RecVar) : 0 < P.size := by
  cases P <;> simp <;> omega

private lemma size_le_foldr {p : Label × Proc Name Label RecVar}
    {bs : List (Label × Proc Name Label RecVar)} (hp : p ∈ bs) :
    p.2.size ≤ bs.foldr (fun q acc ↦ q.2.size + acc) 0 := by
  induction bs with
  | nil => cases hp
  | cons q qs ih =>
    simp only [List.mem_cons] at hp
    simp only [List.foldr_cons]
    rcases hp with rfl | hmem
    · omega
    · exact Nat.le_trans (ih hmem) (by omega)

/-- Every branch body in `branch x z bs` has strictly smaller size than `branch x z bs`. -/
theorem size_lt_branch_of_mem {x z : Name} {p : Label × Proc Name Label RecVar}
    {bs : List (Label × Proc Name Label RecVar)} (hp : p ∈ bs) :
    p.2.size < (Proc.branch x z bs).size := by
  simp only [size_branch]
  have := size_le_foldr hp
  omega

private theorem recOnStrong_aux (n : ℕ) :
    ∀ P : Proc Name Label RecVar, P.size ≤ n →
      ∀ (M : Proc Name Label RecVar → Prop),
        (∀ x y z, M (.output x y z)) →
        (∀ x y z P, M P → M (.input x y z P)) →
        (∀ x z l, M (.select x z l)) →
        (∀ x z bs, (∀ p ∈ bs, M p.2) → M (.branch x z bs)) →
        (∀ fwd x y P, M P → M (.res fwd x y P)) →
        (∀ P Q, M P → M Q → M (.par P Q)) →
        M .nil →
        (∀ x y, M (.fwd x y)) →
        (∀ X zs P, M P → M (.recDef X zs P)) →
        (∀ X zs, M (.recCall X zs)) →
        M P := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro P hsz M ho hi hs hb hr hp hnil hf hrd hrc
    cases P with
    | output x y z => exact ho x y z
    | input x y z P =>
      simp only [size_input] at hsz
      exact hi x y z P (ih P.size (by omega) P (Nat.le_refl _) M ho hi hs hb hr hp hnil hf hrd hrc)
    | select x z l => exact hs x z l
    | branch x z bs =>
      refine hb x z bs fun p hp_mem ↦ ?_
      have hlt : p.2.size < n := lt_of_lt_of_le (size_lt_branch_of_mem hp_mem) hsz
      exact ih p.2.size hlt p.2 (Nat.le_refl _) M ho hi hs hb hr hp hnil hf hrd hrc
    | res fwd x y P =>
      simp only [size_res] at hsz
      exact hr fwd x y P
        (ih P.size (by omega) P (Nat.le_refl _) M ho hi hs hb hr hp hnil hf hrd hrc)
    | par P Q =>
      simp only [size_par] at hsz
      exact hp P Q
        (ih P.size (by omega) P (Nat.le_refl _) M ho hi hs hb hr hp hnil hf hrd hrc)
        (ih Q.size (by omega) Q (Nat.le_refl _) M ho hi hs hb hr hp hnil hf hrd hrc)
    | nil => exact hnil
    | fwd x y => exact hf x y
    | recDef X zs P =>
      simp only [size_recDef] at hsz
      exact hrd X zs P
        (ih P.size (by omega) P (Nat.le_refl _) M ho hi hs hb hr hp hnil hf hrd hrc)
    | recCall X zs => exact hrc X zs

/-- Strong structural induction principle for `Proc`, traversing `branch` sub-processes. -/
theorem recOnStrong {M : Proc Name Label RecVar → Prop}
    (output : ∀ x y z, M (.output x y z))
    (input : ∀ x y z P, M P → M (.input x y z P))
    (select : ∀ x z l, M (.select x z l))
    (branch : ∀ x z bs, (∀ p ∈ bs, M p.2) → M (.branch x z bs))
    (res : ∀ fwd x y P, M P → M (.res fwd x y P))
    (par : ∀ P Q, M P → M Q → M (.par P Q))
    (nil : M .nil)
    (fwd : ∀ x y, M (.fwd x y))
    (recDef : ∀ X zs P, M P → M (.recDef X zs P))
    (recCall : ∀ X zs, M (.recCall X zs))
    (P : Proc Name Label RecVar) : M P :=
  recOnStrong_aux P.size P (Nat.le_refl _) M output input select branch res par nil fwd recDef
    recCall

/-- Strong induction on structural size `Proc.size`. -/
theorem size_rec {M : Proc Name Label RecVar → Prop}
    (step : ∀ P : Proc Name Label RecVar,
      (∀ Q : Proc Name Label RecVar, Q.size < P.size → M Q) → M P)
    (P : Proc Name Label RecVar) : M P :=
  (Nat.strongRecOn (motive := fun n ↦ ∀ P : Proc Name Label RecVar, P.size = n → M P)
    P.size (fun _ ih Q hsz ↦
      step Q (fun R hlt ↦ ih R.size (hsz ▸ hlt) R rfl))) P rfl

private lemma foldr_map_prod_snd {γ : Type*}
    (f : Proc Name Label RecVar → Proc Name Label RecVar)
    (g : Proc Name Label RecVar → γ) (op : γ → γ → γ) (z : γ)
    (bs : List (Label × Proc Name Label RecVar)) (h : ∀ p ∈ bs, g (f p.2) = g p.2) :
    (bs.map (Prod.map id f)).foldr (fun p acc ↦ op (g p.2) acc) z =
      bs.foldr (fun p acc ↦ op (g p.2) acc) z := by
  induction bs with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, List.foldr_cons, Prod.map_snd]
    rw [h p (by simp), ih fun q hq ↦ h q (by simp [hq])]

end Basic

section Names

variable {Name : Type u} {Label : Type v} {RecVar : Type w}

section ChannelNames

variable [DecidableEq Name]

mutual
  /-- Finite set of free channel names of a `Proc`. In `recDef X zs P`, `zs` are free
  context endpoints rather than binders. -/
  def fn : Proc Name Label RecVar → Finset Name
    | .output x y z => {x, y, z}
    | .input x y z P => insert x ((P.fn.erase y).erase z)
    | .select x z _ => {x, z}
    | .branch x z bs => insert x ((fnBranches bs).erase z)
    | .res _ x y P => (P.fn.erase x).erase y
    | .par P Q => P.fn ∪ Q.fn
    | .nil => ∅
    | .fwd x y => {x, y}
    | .recDef _ zs P => P.fn ∪ zs.toFinset
    | .recCall _ args => args.toFinset

  private def fnBranches : List (Label × Proc Name Label RecVar) → Finset Name
    | [] => ∅
    | b :: bs => b.2.fn ∪ fnBranches bs
end

private lemma fnBranches_eq (bs : List (Label × Proc Name Label RecVar)) :
    fnBranches bs = bs.foldr (fun p acc ↦ p.2.fn ∪ acc) ∅ := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [fnBranches, ih]

@[simp] theorem fn_output (x y z : Name) :
    (Proc.output x y z : Proc Name Label RecVar).fn = {x, y, z} := by rw [fn]

@[simp] theorem fn_input (x y z : Name) (P : Proc Name Label RecVar) :
    (Proc.input x y z P).fn = insert x ((P.fn.erase y).erase z) := by rw [fn]

@[simp] theorem fn_select (x z : Name) (l : Label) :
    (Proc.select x z l : Proc Name Label RecVar).fn = {x, z} := by rw [fn]

@[simp] theorem fn_branch (x z : Name) (bs : List (Label × Proc Name Label RecVar)) :
    (Proc.branch x z bs).fn =
      insert x ((bs.foldr (fun (p : Label × Proc Name Label RecVar) acc ↦ p.2.fn ∪ acc)
        ∅).erase z) := by
  rw [fn, fnBranches_eq]

@[simp] theorem fn_res (fwdEn : Bool) (x y : Name) (P : Proc Name Label RecVar) :
    (Proc.res fwdEn x y P).fn = (P.fn.erase x).erase y := by rw [fn]

@[simp] theorem fn_par (P Q : Proc Name Label RecVar) :
    (Proc.par P Q).fn = P.fn ∪ Q.fn := by rw [fn]

@[simp] theorem fn_nil : (Proc.nil : Proc Name Label RecVar).fn = ∅ := by rw [fn]

@[simp] theorem fn_fwd (x y : Name) :
    (Proc.fwd x y : Proc Name Label RecVar).fn = {x, y} := by rw [fn]

@[simp] theorem fn_recDef (X : RecVar) (zs : List Name) (P : Proc Name Label RecVar) :
    (Proc.recDef X zs P).fn = P.fn ∪ zs.toFinset := by rw [fn]

@[simp] theorem fn_recCall (X : RecVar) (args : List Name) :
    (Proc.recCall X args : Proc Name Label RecVar).fn = args.toFinset := by rw [fn]

/-- Definitional unfolding of `Proc.fn`. -/
theorem fn_def (P : Proc Name Label RecVar) :
    P.fn = match P with
      | .output x y z => {x, y, z}
      | .input x y z P => insert x ((P.fn.erase y).erase z)
      | .select x z _ => {x, z}
      | .branch x z bs =>
        insert x ((bs.foldr (fun (p : Label × Proc Name Label RecVar) acc ↦ p.2.fn ∪ acc)
          ∅).erase z)
      | .res _ x y P => (P.fn.erase x).erase y
      | .par P Q => P.fn ∪ Q.fn
      | .nil => ∅
      | .fwd x y => {x, y}
      | .recDef _ zs P => P.fn ∪ zs.toFinset
      | .recCall _ args => args.toFinset := by cases P <;> simp

/-- Membership characterization for the fold of free names across branch continuations. -/
theorem mem_foldr_fn_iff {u : Name} {bs : List (Label × Proc Name Label RecVar)} :
    u ∈ bs.foldr (fun p acc ↦ p.2.fn ∪ acc) ∅ ↔ ∃ p ∈ bs, u ∈ p.2.fn := by
  induction bs with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldr_cons, Finset.mem_union, ih, List.mem_cons, exists_eq_or_imp]

mutual
  /-- Finite set of active channel names (outermost communication subjects not bound by `res`). -/
  def an : Proc Name Label RecVar → Finset Name
    | .output x _ _ => {x}
    | .input x _ _ _ => {x}
    | .select x _ _ => {x}
    | .branch x _ _ => {x}
    | .res _ x y P => (P.an.erase x).erase y
    | .par P Q => P.an ∪ Q.an
    | .nil => ∅
    | .fwd _ _ => ∅
    | .recDef _ _ P => P.an
    | .recCall _ _ => ∅
end

@[simp] theorem an_output (x y z : Name) :
    (Proc.output x y z : Proc Name Label RecVar).an = {x} := by rw [an]

@[simp] theorem an_input (x y z : Name) (P : Proc Name Label RecVar) :
    (Proc.input x y z P).an = {x} := by rw [an]

@[simp] theorem an_select (x z : Name) (l : Label) :
    (Proc.select x z l : Proc Name Label RecVar).an = {x} := by rw [an]

@[simp] theorem an_branch (x z : Name) (bs : List (Label × Proc Name Label RecVar)) :
    (Proc.branch x z bs).an = {x} := by rw [an]

@[simp] theorem an_res (fwd : Bool) (x y : Name) (P : Proc Name Label RecVar) :
    (Proc.res fwd x y P).an = (P.an.erase x).erase y := by rw [an]

@[simp] theorem an_par (P Q : Proc Name Label RecVar) :
    (Proc.par P Q).an = P.an ∪ Q.an := by rw [an]

@[simp] theorem an_nil : (Proc.nil : Proc Name Label RecVar).an = ∅ := by rw [an]

@[simp] theorem an_fwd (x y : Name) :
    (Proc.fwd x y : Proc Name Label RecVar).an = ∅ := by rw [an]

@[simp] theorem an_recDef (X : RecVar) (zs : List Name) (P : Proc Name Label RecVar) :
    (Proc.recDef X zs P).an = P.an := by rw [an]

@[simp] theorem an_recCall (X : RecVar) (args : List Name) :
    (Proc.recCall X args : Proc Name Label RecVar).an = ∅ := by rw [an]

/-- Definitional unfolding of `Proc.an`. -/
theorem an_def (P : Proc Name Label RecVar) :
    P.an = match P with
      | .output x _ _ => {x}
      | .input x _ _ _ => {x}
      | .select x _ _ => {x}
      | .branch x _ _ => {x}
      | .res _ x y P => (P.an.erase x).erase y
      | .par P Q => P.an ∪ Q.an
      | .nil => ∅
      | .fwd _ _ => ∅
      | .recDef _ _ P => P.an
      | .recCall _ _ => ∅ := by cases P <;> simp

/-- Every active channel name of `P` is a free channel name of `P`. -/
theorem an_subset_fn (P : Proc Name Label RecVar) : P.an ⊆ P.fn := by
  induction P using recOnStrong with
  | output x y z => simp [Finset.singleton_subset_iff]
  | input x y z P _ => simp [Finset.singleton_subset_iff]
  | select x z l => simp [Finset.singleton_subset_iff]
  | branch x z bs _ => simp [Finset.singleton_subset_iff]
  | res _ x y P ih => exact Finset.erase_subset_erase y (Finset.erase_subset_erase x ih)
  | par P Q ihP ihQ => exact Finset.union_subset_union ihP ihQ
  | nil | fwd _ _ | recCall _ _ => simp
  | recDef _ _ P ih => exact Finset.Subset.trans ih Finset.subset_union_left

mutual
  /-- Finite set of pending channel names, traversing underneath `res` without erasing
  restricted names. -/
  def pn : Proc Name Label RecVar → Finset Name
    | .output x _ _ => {x}
    | .input x y z P => insert x ((P.pn.erase y).erase z)
    | .select x _ _ => {x}
    | .branch x z bs => insert x ((pnBranches bs).erase z)
    | .res _ _ _ P => P.pn
    | .par P Q => P.pn ∪ Q.pn
    | .nil => ∅
    | .fwd x y => {x, y}
    | .recDef _ _ P => P.pn
    | .recCall _ _ => ∅

  private def pnBranches : List (Label × Proc Name Label RecVar) → Finset Name
    | [] => ∅
    | b :: bs => b.2.pn ∪ pnBranches bs
end

private lemma pnBranches_eq (bs : List (Label × Proc Name Label RecVar)) :
    pnBranches bs = bs.foldr (fun p acc ↦ p.2.pn ∪ acc) ∅ := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [pnBranches, ih]

@[simp] theorem pn_output (x y z : Name) :
    (Proc.output x y z : Proc Name Label RecVar).pn = {x} := by rw [pn]

@[simp] theorem pn_input (x y z : Name) (P : Proc Name Label RecVar) :
    (Proc.input x y z P).pn = insert x ((P.pn.erase y).erase z) := by rw [pn]

@[simp] theorem pn_select (x z : Name) (l : Label) :
    (Proc.select x z l : Proc Name Label RecVar).pn = {x} := by rw [pn]

@[simp] theorem pn_branch (x z : Name) (bs : List (Label × Proc Name Label RecVar)) :
    (Proc.branch x z bs).pn =
      insert x ((bs.foldr (fun (p : Label × Proc Name Label RecVar) acc ↦ p.2.pn ∪ acc)
        ∅).erase z) := by
  rw [pn, pnBranches_eq]

@[simp] theorem pn_res (fwdEn : Bool) (x y : Name) (P : Proc Name Label RecVar) :
    (Proc.res fwdEn x y P).pn = P.pn := by rw [pn]

@[simp] theorem pn_par (P Q : Proc Name Label RecVar) :
    (Proc.par P Q).pn = P.pn ∪ Q.pn := by rw [pn]

@[simp] theorem pn_nil : (Proc.nil : Proc Name Label RecVar).pn = ∅ := by rw [pn]

@[simp] theorem pn_fwd (x y : Name) :
    (Proc.fwd x y : Proc Name Label RecVar).pn = {x, y} := by rw [pn]

@[simp] theorem pn_recDef (X : RecVar) (zs : List Name) (P : Proc Name Label RecVar) :
    (Proc.recDef X zs P).pn = P.pn := by rw [pn]

@[simp] theorem pn_recCall (X : RecVar) (args : List Name) :
    (Proc.recCall X args : Proc Name Label RecVar).pn = ∅ := by rw [pn]

/-- Definitional unfolding of `Proc.pn`. -/
theorem pn_def (P : Proc Name Label RecVar) :
    P.pn = match P with
      | .output x _ _ => {x}
      | .input x y z P => insert x ((P.pn.erase y).erase z)
      | .select x _ _ => {x}
      | .branch x z bs =>
        insert x ((bs.foldr (fun (p : Label × Proc Name Label RecVar) acc ↦ p.2.pn ∪ acc)
          ∅).erase z)
      | .res _ _ _ P => P.pn
      | .par P Q => P.pn ∪ Q.pn
      | .nil => ∅
      | .fwd x y => {x, y}
      | .recDef _ _ P => P.pn
      | .recCall _ _ => ∅ := by cases P <;> simp

end ChannelNames

section RecVars

variable [DecidableEq RecVar]

mutual
  /-- Finite set of free recursion variables occurring in a `Proc`. -/
  def frv : Proc Name Label RecVar → Finset RecVar
    | .output _ _ _ => ∅
    | .input _ _ _ P => P.frv
    | .select _ _ _ => ∅
    | .branch _ _ bs => frvBranches bs
    | .res _ _ _ P => P.frv
    | .par P Q => P.frv ∪ Q.frv
    | .nil => ∅
    | .fwd _ _ => ∅
    | .recDef X _ P => P.frv.erase X
    | .recCall X _ => {X}

  private def frvBranches : List (Label × Proc Name Label RecVar) → Finset RecVar
    | [] => ∅
    | b :: bs => b.2.frv ∪ frvBranches bs
end

private lemma frvBranches_eq (bs : List (Label × Proc Name Label RecVar)) :
    frvBranches bs = bs.foldr (fun p acc ↦ p.2.frv ∪ acc) ∅ := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [frvBranches, ih]

@[simp] theorem frv_output (x y z : Name) :
    (Proc.output x y z : Proc Name Label RecVar).frv = ∅ := by rw [frv]

@[simp] theorem frv_input (x y z : Name) (P : Proc Name Label RecVar) :
    (Proc.input x y z P).frv = P.frv := by rw [frv]

@[simp] theorem frv_select (x z : Name) (l : Label) :
    (Proc.select x z l : Proc Name Label RecVar).frv = ∅ := by rw [frv]

@[simp] theorem frv_branch (x z : Name) (bs : List (Label × Proc Name Label RecVar)) :
    (Proc.branch x z bs).frv = bs.foldr (fun p acc ↦ p.2.frv ∪ acc) ∅ := by
  rw [frv, frvBranches_eq]

@[simp] theorem frv_res (fwd : Bool) (x y : Name) (P : Proc Name Label RecVar) :
    (Proc.res fwd x y P).frv = P.frv := by rw [frv]

@[simp] theorem frv_par (P Q : Proc Name Label RecVar) :
    (Proc.par P Q).frv = P.frv ∪ Q.frv := by rw [frv]

@[simp] theorem frv_nil : (Proc.nil : Proc Name Label RecVar).frv = ∅ := by rw [frv]

@[simp] theorem frv_fwd (x y : Name) :
    (Proc.fwd x y : Proc Name Label RecVar).frv = ∅ := by rw [frv]

@[simp] theorem frv_recDef (X : RecVar) (zs : List Name) (P : Proc Name Label RecVar) :
    (Proc.recDef X zs P).frv = P.frv.erase X := by rw [frv]

@[simp] theorem frv_recCall (X : RecVar) (args : List Name) :
    (Proc.recCall X args : Proc Name Label RecVar).frv = {X} := by rw [frv]

/-- Definitional unfolding of `Proc.frv`. -/
theorem frv_def (P : Proc Name Label RecVar) :
    P.frv = match P with
      | .output _ _ _ => ∅
      | .input _ _ _ P => P.frv
      | .select _ _ _ => ∅
      | .branch _ _ bs => bs.foldr (fun p acc ↦ p.2.frv ∪ acc) ∅
      | .res _ _ _ P => P.frv
      | .par P Q => P.frv ∪ Q.frv
      | .nil => ∅
      | .fwd _ _ => ∅
      | .recDef X _ P => P.frv.erase X
      | .recCall X _ => {X} := by cases P <;> simp

end RecVars

end Names

section Perm

variable {Name : Type u} {Label : Type v} {RecVar : Type w}

mutual
  /-- Apply a bijective permutation `π` to all bound and free channel names of a `Proc`. -/
  def permName (π : Equiv.Perm Name) : Proc Name Label RecVar → Proc Name Label RecVar
    | .output x y z => .output (π x) (π y) (π z)
    | .input x y z P => .input (π x) (π y) (π z) (P.permName π)
    | .select x z l => .select (π x) (π z) l
    | .branch x z bs => .branch (π x) (π z) (permNameBranches π bs)
    | .res fwdEn x y P => .res fwdEn (π x) (π y) (P.permName π)
    | .par P Q => .par (P.permName π) (Q.permName π)
    | .nil => .nil
    | .fwd x y => .fwd (π x) (π y)
    | .recDef X zs P => .recDef X (zs.map π) (P.permName π)
    | .recCall X args => .recCall X (args.map π)

  private def permNameBranches (π : Equiv.Perm Name) :
      List (Label × Proc Name Label RecVar) → List (Label × Proc Name Label RecVar)
    | [] => []
    | b :: bs => (b.1, b.2.permName π) :: permNameBranches π bs
end

private lemma permNameBranches_eq (π : Equiv.Perm Name)
    (bs : List (Label × Proc Name Label RecVar)) :
    permNameBranches π bs = bs.map (Prod.map id (permName π)) := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [permNameBranches, ih, Prod.map]

@[simp] theorem permName_output (π : Equiv.Perm Name) (x y z : Name) :
    (Proc.output x y z : Proc Name Label RecVar).permName π =
      .output (π x) (π y) (π z) := by rw [permName]

@[simp] theorem permName_input (π : Equiv.Perm Name) (x y z : Name)
    (P : Proc Name Label RecVar) :
    (Proc.input x y z P).permName π = .input (π x) (π y) (π z) (P.permName π) := by
  rw [permName]

@[simp] theorem permName_select (π : Equiv.Perm Name) (x z : Name) (l : Label) :
    (Proc.select x z l : Proc Name Label RecVar).permName π = .select (π x) (π z) l := by
  rw [permName]

@[simp] theorem permName_branch (π : Equiv.Perm Name) (x z : Name)
    (bs : List (Label × Proc Name Label RecVar)) :
    (Proc.branch x z bs).permName π =
      .branch (π x) (π z) (bs.map (Prod.map id (permName π))) := by
  rw [permName, permNameBranches_eq]

@[simp] theorem permName_res (π : Equiv.Perm Name) (fwdEn : Bool) (x y : Name)
    (P : Proc Name Label RecVar) :
    (Proc.res fwdEn x y P).permName π = .res fwdEn (π x) (π y) (P.permName π) := by rw [permName]

@[simp] theorem permName_par (π : Equiv.Perm Name) (P Q : Proc Name Label RecVar) :
    (Proc.par P Q).permName π = .par (P.permName π) (Q.permName π) := by rw [permName]

@[simp] theorem permName_nil (π : Equiv.Perm Name) :
    (Proc.nil : Proc Name Label RecVar).permName π = .nil := by rw [permName]

@[simp] theorem permName_fwd (π : Equiv.Perm Name) (x y : Name) :
    (Proc.fwd x y : Proc Name Label RecVar).permName π = .fwd (π x) (π y) := by rw [permName]

@[simp] theorem permName_recDef (π : Equiv.Perm Name) (X : RecVar) (zs : List Name)
    (P : Proc Name Label RecVar) :
    (Proc.recDef X zs P).permName π = .recDef X (zs.map π) (P.permName π) := by rw [permName]

@[simp] theorem permName_recCall (π : Equiv.Perm Name) (X : RecVar) (args : List Name) :
    (Proc.recCall X args : Proc Name Label RecVar).permName π = .recCall X (args.map π) := by
  rw [permName]

/-- Definitional unfolding of `Proc.permName`. -/
theorem permName_def (π : Equiv.Perm Name) (P : Proc Name Label RecVar) :
    P.permName π = match P with
      | .output x y z => .output (π x) (π y) (π z)
      | .input x y z P => .input (π x) (π y) (π z) (P.permName π)
      | .select x z l => .select (π x) (π z) l
      | .branch x z bs => .branch (π x) (π z) (bs.map (Prod.map id (permName π)))
      | .res fwdEn x y P => .res fwdEn (π x) (π y) (P.permName π)
      | .par P Q => .par (P.permName π) (Q.permName π)
      | .nil => .nil
      | .fwd x y => .fwd (π x) (π y)
      | .recDef X zs P => .recDef X (zs.map π) (P.permName π)
      | .recCall X args => .recCall X (args.map π) := by cases P <;> simp

/-- The identity permutation fixes every `Proc`. -/
@[simp] theorem permName_one (P : Proc Name Label RecVar) : P.permName 1 = P := by
  induction P using recOnStrong with
  | output _ _ _ | select _ _ _ | nil | fwd _ _ | recCall _ _ => simp
  | input _ _ _ _ ih | res _ _ _ _ ih => simp [ih]
  | branch _ _ bs ih =>
    simp only [permName_branch, Equiv.Perm.coe_one, id_eq]
    congr 1
    exact (List.map_congr_left fun p hp ↦
      show Prod.map id (permName 1) p = id p from Prod.ext rfl (ih p hp)).trans (List.map_id _)
  | par _ _ ihP ihQ => simp [ihP, ihQ]
  | recDef _ _ _ ih => simp [ih]

/-- Channel-name permutations compose contravariantly on `Proc`. -/
theorem permName_mul (π₁ π₂ : Equiv.Perm Name) (P : Proc Name Label RecVar) :
    P.permName (π₁ * π₂) = (P.permName π₂).permName π₁ := by
  induction P using recOnStrong with
  | output _ _ _ | select _ _ _ | nil | fwd _ _ => simp [Equiv.Perm.mul_apply]
  | input _ _ _ _ ih | res _ _ _ _ ih => simp [ih, Equiv.Perm.mul_apply]
  | branch _ _ bs ih =>
    simp only [permName_branch, Equiv.Perm.mul_apply, List.map_map]
    congr 1
    exact List.map_congr_left fun p hp ↦ Prod.ext rfl (ih p hp)
  | par _ _ ihP ihQ => simp [ihP, ihQ]
  | recDef _ zs _ ih => simp [ih, List.map_map, Function.comp_def]
  | recCall _ args => simp [List.map_map, Function.comp_def]

/-- Applying `π` and then `π⁻¹` recovers the original process. -/
@[simp] theorem permName_inv_perm (π : Equiv.Perm Name) (P : Proc Name Label RecVar) :
    (P.permName π).permName π⁻¹ = P := by
  rw [← permName_mul, inv_mul_cancel, permName_one]

/-- Applying `π⁻¹` and then `π` recovers the original process. -/
@[simp] theorem permName_perm_inv (π : Equiv.Perm Name) (P : Proc Name Label RecVar) :
    (P.permName π⁻¹).permName π = P := by
  rw [← permName_mul, mul_inv_cancel, permName_one]

/-- Channel-name permutation preserves structural size. -/
@[simp] theorem size_permName (π : Equiv.Perm Name) (P : Proc Name Label RecVar) :
    (P.permName π).size = P.size := by
  induction P using recOnStrong with
  | output _ _ _ | select _ _ _ | nil | fwd _ _ | recCall _ _ => simp
  | input _ _ _ _ ih | res _ _ _ _ ih | recDef _ _ _ ih => simp [ih]
  | branch _ _ bs ih =>
    simp only [permName_branch, size_branch]
    rw [foldr_map_prod_snd (permName π) size (· + ·) 0 bs ih]
  | par _ _ ihP ihQ => simp [ihP, ihQ]

private lemma image_erase_eq_erase_image [DecidableEq Name] (π : Equiv.Perm Name)
    (s : Finset Name) (a : Name) : (s.image π).erase (π a) = (s.erase a).image π := by
  ext u
  simp only [Finset.mem_erase, Finset.mem_image]
  constructor
  · rintro ⟨hne, b, hb, rfl⟩
    exact ⟨b, ⟨fun h ↦ hne (congrArg π h), hb⟩, rfl⟩
  · rintro ⟨b, ⟨hne, hb⟩, rfl⟩
    exact ⟨π.injective.ne hne, b, hb, rfl⟩

/-- Channel-name permutation maps `π` over `fn`. -/
theorem fn_permName [DecidableEq Name] (π : Equiv.Perm Name) (P : Proc Name Label RecVar) :
    (P.permName π).fn = P.fn.image π := by
  induction P using recOnStrong with
  | output x y z => simp [Finset.image_insert, Finset.image_singleton]
  | input x y z P ih =>
    simp only [permName_input, fn_input, ih, Finset.image_insert, image_erase_eq_erase_image]
  | select x z l => simp [Finset.image_insert, Finset.image_singleton]
  | branch x z bs ih =>
    simp only [permName_branch, fn_branch, Finset.image_insert, ← image_erase_eq_erase_image]
    congr 2
    induction bs with
    | nil => simp
    | cons p ps ihps =>
      simp only [List.map_cons, List.foldr_cons, Prod.map_snd, Finset.image_union]
      rw [ih p (by simp), ihps fun q hq ↦ ih q (by simp [hq])]
  | res fwdEn x y P ih =>
    simp only [permName_res, fn_res, ih, image_erase_eq_erase_image]
  | par P Q ihP ihQ => simp [ihP, ihQ, Finset.image_union]
  | nil => simp
  | fwd x y => simp [Finset.image_insert, Finset.image_singleton]
  | recDef X zs P ih =>
    simp only [permName_recDef, fn_recDef, ih, Finset.image_union]
    ext; simp
  | recCall X args =>
    simp only [permName_recCall, fn_recCall]
    ext; simp

/-- Membership characterization for free channel names of a permuted process. -/
@[simp] theorem mem_fn_permName [DecidableEq Name] (π : Equiv.Perm Name)
    (P : Proc Name Label RecVar) (u : Name) : u ∈ (P.permName π).fn ↔ π⁻¹ u ∈ P.fn := by
  rw [fn_permName, Finset.mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩; simpa using ha
  · intro h; exact ⟨π⁻¹ u, h, by simp⟩

/-- Channel-name permutation maps `π` over `an`. -/
theorem an_permName [DecidableEq Name] (π : Equiv.Perm Name) (P : Proc Name Label RecVar) :
    (P.permName π).an = P.an.image π := by
  induction P using recOnStrong with
  | output _ _ _ | input _ _ _ _ _ | select _ _ _ | branch _ _ _ _ => simp
  | res _ x y P ih => simp [ih, image_erase_eq_erase_image]
  | par P Q ihP ihQ => simp [ihP, ihQ, Finset.image_union]
  | nil | fwd _ _ | recCall _ _ => simp
  | recDef _ _ _ ih => simp [ih]

/-- Channel-name permutation maps `π` over `pn`. -/
theorem pn_permName [DecidableEq Name] (π : Equiv.Perm Name) (P : Proc Name Label RecVar) :
    (P.permName π).pn = P.pn.image π := by
  induction P using recOnStrong with
  | output _ _ _ | select _ _ _ => simp
  | input x y z P ih =>
    simp only [permName_input, pn_input, ih, Finset.image_insert, image_erase_eq_erase_image]
  | branch x z bs ih =>
    simp only [permName_branch, pn_branch, Finset.image_insert, ← image_erase_eq_erase_image]
    congr 2
    induction bs with
    | nil => simp
    | cons p ps ihps =>
      simp only [List.map_cons, List.foldr_cons, Prod.map_snd, Finset.image_union]
      rw [ih p (by simp), ihps fun q hq ↦ ih q (by simp [hq])]
  | res _ _ _ _ ih | recDef _ _ _ ih => simp [ih]
  | par _ _ ihP ihQ => simp [ihP, ihQ, Finset.image_union]
  | nil | recCall _ _ => simp
  | fwd _ _ => simp [Finset.image_insert, Finset.image_singleton]

/-- Conjugation law relating channel-name permutation and swapping. -/
theorem permName_swap_conj [DecidableEq Name] (π : Equiv.Perm Name) (x y : Name)
    (P : Proc Name Label RecVar) :
    (P.permName (Equiv.swap x y)).permName π =
      (P.permName π).permName (Equiv.swap (π x) (π y)) := by
  rw [← permName_mul, ← permName_mul]
  congr 1
  ext z
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def, π.injective.eq_iff]
  split_ifs <;> simp

/-- Channel-name permutation preserves free recursion variables. -/
@[simp] theorem frv_permName [DecidableEq RecVar] (π : Equiv.Perm Name)
    (P : Proc Name Label RecVar) : (P.permName π).frv = P.frv := by
  induction P using recOnStrong with
  | output _ _ _ | select _ _ _ | nil | fwd _ _ | recCall _ _ => simp
  | input _ _ _ _ ih | res _ _ _ _ ih | recDef _ _ _ ih => simp [ih]
  | branch _ _ bs ih =>
    simp only [permName_branch, frv_branch]
    exact foldr_map_prod_snd (permName π) frv (· ∪ ·) ∅ bs ih
  | par _ _ ihP ihQ => simp [ihP, ihQ]

mutual
  /-- Apply a bijective permutation `π` to all bound and free recursion variables of a `Proc`. -/
  def permRec (π : Equiv.Perm RecVar) : Proc Name Label RecVar → Proc Name Label RecVar
    | .output x y z => .output x y z
    | .input x y z P => .input x y z (P.permRec π)
    | .select x z l => .select x z l
    | .branch x z bs => .branch x z (permRecBranches π bs)
    | .res fwdEn x y P => .res fwdEn x y (P.permRec π)
    | .par P Q => .par (P.permRec π) (Q.permRec π)
    | .nil => .nil
    | .fwd x y => .fwd x y
    | .recDef X zs P => .recDef (π X) zs (P.permRec π)
    | .recCall X args => .recCall (π X) args

  private def permRecBranches (π : Equiv.Perm RecVar) :
      List (Label × Proc Name Label RecVar) → List (Label × Proc Name Label RecVar)
    | [] => []
    | b :: bs => (b.1, b.2.permRec π) :: permRecBranches π bs
end

private lemma permRecBranches_eq (π : Equiv.Perm RecVar)
    (bs : List (Label × Proc Name Label RecVar)) :
    permRecBranches π bs = bs.map (Prod.map id (permRec π)) := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [permRecBranches, ih, Prod.map]

@[simp] theorem permRec_output (π : Equiv.Perm RecVar) (x y z : Name) :
    (Proc.output x y z : Proc Name Label RecVar).permRec π = .output x y z := by rw [permRec]

@[simp] theorem permRec_input (π : Equiv.Perm RecVar) (x y z : Name)
    (P : Proc Name Label RecVar) :
    (Proc.input x y z P).permRec π = .input x y z (P.permRec π) := by rw [permRec]

@[simp] theorem permRec_select (π : Equiv.Perm RecVar) (x z : Name) (l : Label) :
    (Proc.select x z l : Proc Name Label RecVar).permRec π = .select x z l := by rw [permRec]

@[simp] theorem permRec_branch (π : Equiv.Perm RecVar) (x z : Name)
    (bs : List (Label × Proc Name Label RecVar)) :
    (Proc.branch x z bs).permRec π =
      .branch x z (bs.map (Prod.map id (permRec π))) := by
  rw [permRec, permRecBranches_eq]

@[simp] theorem permRec_res (π : Equiv.Perm RecVar) (fwdEn : Bool) (x y : Name)
    (P : Proc Name Label RecVar) :
    (Proc.res fwdEn x y P).permRec π = .res fwdEn x y (P.permRec π) := by rw [permRec]

@[simp] theorem permRec_par (π : Equiv.Perm RecVar) (P Q : Proc Name Label RecVar) :
    (Proc.par P Q).permRec π = .par (P.permRec π) (Q.permRec π) := by rw [permRec]

@[simp] theorem permRec_nil (π : Equiv.Perm RecVar) :
    (Proc.nil : Proc Name Label RecVar).permRec π = .nil := by rw [permRec]

@[simp] theorem permRec_fwd (π : Equiv.Perm RecVar) (x y : Name) :
    (Proc.fwd x y : Proc Name Label RecVar).permRec π = .fwd x y := by rw [permRec]

@[simp] theorem permRec_recDef (π : Equiv.Perm RecVar) (X : RecVar) (zs : List Name)
    (P : Proc Name Label RecVar) :
    (Proc.recDef X zs P).permRec π = .recDef (π X) zs (P.permRec π) := by rw [permRec]

@[simp] theorem permRec_recCall (π : Equiv.Perm RecVar) (X : RecVar) (args : List Name) :
    (Proc.recCall X args : Proc Name Label RecVar).permRec π = .recCall (π X) args := by
  rw [permRec]

/-- Definitional unfolding of `Proc.permRec`. -/
theorem permRec_def (π : Equiv.Perm RecVar) (P : Proc Name Label RecVar) :
    P.permRec π = match P with
      | .output x y z => .output x y z
      | .input x y z P => .input x y z (P.permRec π)
      | .select x z l => .select x z l
      | .branch x z bs => .branch x z (bs.map (Prod.map id (permRec π)))
      | .res fwdEn x y P => .res fwdEn x y (P.permRec π)
      | .par P Q => .par (P.permRec π) (Q.permRec π)
      | .nil => .nil
      | .fwd x y => .fwd x y
      | .recDef X zs P => .recDef (π X) zs (P.permRec π)
      | .recCall X args => .recCall (π X) args := by cases P <;> simp

/-- The identity permutation on recursion variables fixes every `Proc`. -/
@[simp] theorem permRec_one (P : Proc Name Label RecVar) : P.permRec 1 = P := by
  induction P using recOnStrong with
  | output _ _ _ | select _ _ _ | nil | fwd _ _ | recCall _ _ => simp
  | input _ _ _ _ ih | res _ _ _ _ ih | recDef _ _ _ ih => simp [ih]
  | branch _ _ bs ih =>
    simp only [permRec_branch]
    congr 1
    exact (List.map_congr_left fun p hp ↦
      show Prod.map id (permRec 1) p = id p from Prod.ext rfl (ih p hp)).trans (List.map_id _)
  | par _ _ ihP ihQ => simp [ihP, ihQ]

/-- Recursion-variable permutations compose contravariantly on `Proc`. -/
theorem permRec_mul (π₁ π₂ : Equiv.Perm RecVar) (P : Proc Name Label RecVar) :
    P.permRec (π₁ * π₂) = (P.permRec π₂).permRec π₁ := by
  induction P using recOnStrong with
  | output _ _ _ | select _ _ _ | nil | fwd _ _ => simp
  | input _ _ _ _ ih | res _ _ _ _ ih => simp [ih]
  | branch _ _ bs ih =>
    simp only [permRec_branch, List.map_map]
    congr 1
    exact List.map_congr_left fun p hp ↦ Prod.ext rfl (ih p hp)
  | par _ _ ihP ihQ => simp [ihP, ihQ]
  | recDef _ _ _ ih => simp [ih, Equiv.Perm.mul_apply]
  | recCall _ _ => simp [Equiv.Perm.mul_apply]

/-- Recursion-variable permutation maps `π` over `frv`. -/
theorem frv_permRec [DecidableEq RecVar] (π : Equiv.Perm RecVar) (P : Proc Name Label RecVar) :
    (P.permRec π).frv = P.frv.image π := by
  induction P using recOnStrong with
  | output _ _ _ | select _ _ _ | nil | fwd _ _ => simp
  | input _ _ _ _ ih | res _ _ _ _ ih => simp [ih]
  | branch _ _ bs ih =>
    simp only [permRec_branch, frv_branch]
    induction bs with
    | nil => simp
    | cons p ps ihps =>
      simp only [List.map_cons, List.foldr_cons, Prod.map_snd, Finset.image_union]
      rw [ih p (by simp), ihps fun q hq ↦ ih q (by simp [hq])]
  | par _ _ ihP ihQ => simp [ihP, ihQ, Finset.image_union]
  | recDef X zs P ih =>
    simp only [permRec_recDef, frv_recDef, ih]
    ext Z
    simp only [Finset.mem_erase, Finset.mem_image]
    constructor
    · rintro ⟨hne, Y, hY, rfl⟩
      exact ⟨Y, ⟨fun h ↦ hne (congrArg π h), hY⟩, rfl⟩
    · rintro ⟨Y, ⟨hne, hY⟩, rfl⟩
      exact ⟨π.injective.ne hne, Y, hY, rfl⟩
  | recCall _ _ => simp

end Perm

section Contractiveness

variable {Name : Type u} {Label : Type v} {RecVar : Type w}

/-- Whether `P` exposes an unguarded communication prefix or forwarder beneath restrictions,
recursive definitions, or parallel compositions. -/
def hasActionOrFwd : Proc Name Label RecVar → Bool
  | .output _ _ _ => true
  | .input _ _ _ _ => true
  | .select _ _ _ => true
  | .branch _ _ _ => true
  | .res _ _ _ P => P.hasActionOrFwd
  | .par P Q => P.hasActionOrFwd || Q.hasActionOrFwd
  | .nil => false
  | .fwd _ _ => true
  | .recDef _ _ P => P.hasActionOrFwd
  | .recCall _ _ => false

@[simp] theorem hasActionOrFwd_output (x y z : Name) :
    (Proc.output x y z : Proc Name Label RecVar).hasActionOrFwd = true := by rw [hasActionOrFwd]

@[simp] theorem hasActionOrFwd_input (x y z : Name) (P : Proc Name Label RecVar) :
    (Proc.input x y z P).hasActionOrFwd = true := by rw [hasActionOrFwd]

@[simp] theorem hasActionOrFwd_select (x z : Name) (l : Label) :
    (Proc.select x z l : Proc Name Label RecVar).hasActionOrFwd = true := by rw [hasActionOrFwd]

@[simp] theorem hasActionOrFwd_branch (x z : Name) (bs : List (Label × Proc Name Label RecVar)) :
    (Proc.branch x z bs).hasActionOrFwd = true := by rw [hasActionOrFwd]

@[simp] theorem hasActionOrFwd_res (fwd : Bool) (x y : Name) (P : Proc Name Label RecVar) :
    (Proc.res fwd x y P).hasActionOrFwd = P.hasActionOrFwd := by rw [hasActionOrFwd]

@[simp] theorem hasActionOrFwd_par (P Q : Proc Name Label RecVar) :
    (Proc.par P Q).hasActionOrFwd = (P.hasActionOrFwd || Q.hasActionOrFwd) := by
  rw [hasActionOrFwd]

@[simp] theorem hasActionOrFwd_nil :
    (Proc.nil : Proc Name Label RecVar).hasActionOrFwd = false := by rw [hasActionOrFwd]

@[simp] theorem hasActionOrFwd_fwd (x y : Name) :
    (Proc.fwd x y : Proc Name Label RecVar).hasActionOrFwd = true := by rw [hasActionOrFwd]

@[simp] theorem hasActionOrFwd_recDef (X : RecVar) (zs : List Name) (P : Proc Name Label RecVar) :
    (Proc.recDef X zs P).hasActionOrFwd = P.hasActionOrFwd := by rw [hasActionOrFwd]

@[simp] theorem hasActionOrFwd_recCall (X : RecVar) (args : List Name) :
    (Proc.recCall X args : Proc Name Label RecVar).hasActionOrFwd = false := by
  rw [hasActionOrFwd]

/-- Definitional unfolding of `Proc.hasActionOrFwd`. -/
theorem hasActionOrFwd_def (P : Proc Name Label RecVar) :
    P.hasActionOrFwd = match P with
      | .output _ _ _ => true
      | .input _ _ _ _ => true
      | .select _ _ _ => true
      | .branch _ _ _ => true
      | .res _ _ _ P => P.hasActionOrFwd
      | .par P Q => P.hasActionOrFwd || Q.hasActionOrFwd
      | .nil => false
      | .fwd _ _ => true
      | .recDef _ _ P => P.hasActionOrFwd
      | .recCall _ _ => false := by cases P <;> simp

/-- Channel-name permutation preserves `hasActionOrFwd`. -/
@[simp] theorem hasActionOrFwd_permName (π : Equiv.Perm Name) (P : Proc Name Label RecVar) :
    (P.permName π).hasActionOrFwd = P.hasActionOrFwd := by
  induction P using recOnStrong with
  | res _ _ _ _ ih | recDef _ _ _ ih => simp [ih]
  | par _ _ ihP ihQ => simp [ihP, ihQ]
  | _ => simp

section ContractivenessVars

variable [DecidableEq RecVar]

/-- Finite set of unguarded recursion variable calls in a `Proc`, where parallel components guard
each other whenever the sibling exposes an action or forwarder. -/
def unguardedRecCalls : Proc Name Label RecVar → Finset RecVar
  | .output _ _ _ => ∅
  | .input _ _ _ _ => ∅
  | .select _ _ _ => ∅
  | .branch _ _ _ => ∅
  | .res _ _ _ P => P.unguardedRecCalls
  | .par P Q =>
    (if Q.hasActionOrFwd then ∅ else P.unguardedRecCalls) ∪
      (if P.hasActionOrFwd then ∅ else Q.unguardedRecCalls)
  | .nil => ∅
  | .fwd _ _ => ∅
  | .recDef X _ P => P.unguardedRecCalls.erase X
  | .recCall X _ => {X}

@[simp] theorem unguardedRecCalls_output (x y z : Name) :
    (Proc.output x y z : Proc Name Label RecVar).unguardedRecCalls = ∅ := by
  rw [unguardedRecCalls]

@[simp] theorem unguardedRecCalls_input (x y z : Name) (P : Proc Name Label RecVar) :
    (Proc.input x y z P).unguardedRecCalls = ∅ := by rw [unguardedRecCalls]

@[simp] theorem unguardedRecCalls_select (x z : Name) (l : Label) :
    (Proc.select x z l : Proc Name Label RecVar).unguardedRecCalls = ∅ := by
  rw [unguardedRecCalls]

@[simp] theorem unguardedRecCalls_branch (x z : Name)
    (bs : List (Label × Proc Name Label RecVar)) :
    (Proc.branch x z bs).unguardedRecCalls = ∅ := by rw [unguardedRecCalls]

@[simp] theorem unguardedRecCalls_res (fwd : Bool) (x y : Name) (P : Proc Name Label RecVar) :
    (Proc.res fwd x y P).unguardedRecCalls = P.unguardedRecCalls := by rw [unguardedRecCalls]

@[simp] theorem unguardedRecCalls_par (P Q : Proc Name Label RecVar) :
    (Proc.par P Q).unguardedRecCalls =
      (if Q.hasActionOrFwd then ∅ else P.unguardedRecCalls) ∪
        (if P.hasActionOrFwd then ∅ else Q.unguardedRecCalls) := by rw [unguardedRecCalls]

@[simp] theorem unguardedRecCalls_nil :
    (Proc.nil : Proc Name Label RecVar).unguardedRecCalls = ∅ := by rw [unguardedRecCalls]

@[simp] theorem unguardedRecCalls_fwd (x y : Name) :
    (Proc.fwd x y : Proc Name Label RecVar).unguardedRecCalls = ∅ := by rw [unguardedRecCalls]

@[simp] theorem unguardedRecCalls_recDef (X : RecVar) (zs : List Name)
    (P : Proc Name Label RecVar) :
    (Proc.recDef X zs P).unguardedRecCalls = P.unguardedRecCalls.erase X := by
  rw [unguardedRecCalls]

@[simp] theorem unguardedRecCalls_recCall (X : RecVar) (args : List Name) :
    (Proc.recCall X args : Proc Name Label RecVar).unguardedRecCalls = {X} := by
  rw [unguardedRecCalls]

/-- Definitional unfolding of `Proc.unguardedRecCalls`. -/
theorem unguardedRecCalls_def (P : Proc Name Label RecVar) :
    P.unguardedRecCalls = match P with
      | .output _ _ _ => ∅
      | .input _ _ _ _ => ∅
      | .select _ _ _ => ∅
      | .branch _ _ _ => ∅
      | .res _ _ _ P => P.unguardedRecCalls
      | .par P Q =>
        (if Q.hasActionOrFwd then ∅ else P.unguardedRecCalls) ∪
          (if P.hasActionOrFwd then ∅ else Q.unguardedRecCalls)
      | .nil => ∅
      | .fwd _ _ => ∅
      | .recDef X _ P => P.unguardedRecCalls.erase X
      | .recCall X _ => {X} := by cases P <;> simp

/-- When `P` exposes no action or forwarder, its unguarded recursion calls coincide with `P.frv`. -/
theorem unguardedRecCalls_eq_frv_of_not_hasActionOrFwd {P : Proc Name Label RecVar}
    (h : ¬ P.hasActionOrFwd) : P.unguardedRecCalls = P.frv := by
  induction P using recOnStrong with
  | output _ _ _ | input _ _ _ _ _ | select _ _ _ | branch _ _ _ _ | fwd _ _ => simp at h
  | res _ _ _ P ih =>
    simp only [hasActionOrFwd_res] at h
    simp [ih h]
  | par P Q ihP ihQ =>
    simp only [hasActionOrFwd_par, Bool.or_eq_true, not_or] at h
    have hP : P.hasActionOrFwd = false := Bool.eq_false_iff.mpr h.1
    have hQ : Q.hasActionOrFwd = false := Bool.eq_false_iff.mpr h.2
    simp [hP, hQ, ihP h.1, ihQ h.2]
  | nil | recCall _ _ => simp
  | recDef X _ P ih =>
    simp only [hasActionOrFwd_recDef] at h
    simp [ih h]

/-- Channel-name permutation preserves `unguardedRecCalls`. -/
@[simp] theorem unguardedRecCalls_permName (π : Equiv.Perm Name) (P : Proc Name Label RecVar) :
    (P.permName π).unguardedRecCalls = P.unguardedRecCalls := by
  induction P using recOnStrong with
  | res _ _ _ _ ih | recDef _ _ _ ih => simp [ih]
  | par _ _ ihP ihQ => simp [ihP, ihQ]
  | _ => simp

mutual
  /-- Contractiveness predicate: every `recDef X zs P` subterm guards `X`
  (`X ∉ P.unguardedRecCalls`) and all sub-processes are contractive. -/
  def IsContractive : Proc Name Label RecVar → Prop
    | .output _ _ _ => True
    | .input _ _ _ P => P.IsContractive
    | .select _ _ _ => True
    | .branch _ _ bs => isContractiveBranches bs
    | .res _ _ _ P => P.IsContractive
    | .par P Q => P.IsContractive ∧ Q.IsContractive
    | .nil => True
    | .fwd _ _ => True
    | .recDef X _ P => X ∉ P.unguardedRecCalls ∧ P.IsContractive
    | .recCall _ _ => True

  private def isContractiveBranches : List (Label × Proc Name Label RecVar) → Prop
    | [] => True
    | b :: bs => b.2.IsContractive ∧ isContractiveBranches bs
end

private lemma isContractiveBranches_iff (bs : List (Label × Proc Name Label RecVar)) :
    isContractiveBranches bs ↔ ∀ p ∈ bs, p.2.IsContractive := by
  induction bs with
  | nil => simp [isContractiveBranches]
  | cons b bs ih => simp [isContractiveBranches, ih]

@[simp] theorem isContractive_output (x y z : Name) :
    (Proc.output x y z : Proc Name Label RecVar).IsContractive := by rw [IsContractive]; trivial

@[simp] theorem isContractive_input (x y z : Name) (P : Proc Name Label RecVar) :
    (Proc.input x y z P).IsContractive ↔ P.IsContractive := by rw [IsContractive]

@[simp] theorem isContractive_select (x z : Name) (l : Label) :
    (Proc.select x z l : Proc Name Label RecVar).IsContractive := by rw [IsContractive]; trivial

@[simp] theorem isContractive_branch (x z : Name)
    (bs : List (Label × Proc Name Label RecVar)) :
    (Proc.branch x z bs).IsContractive ↔ ∀ p ∈ bs, p.2.IsContractive := by
  rw [IsContractive, isContractiveBranches_iff]

@[simp] theorem isContractive_res (fwd : Bool) (x y : Name) (P : Proc Name Label RecVar) :
    (Proc.res fwd x y P).IsContractive ↔ P.IsContractive := by rw [IsContractive]

@[simp] theorem isContractive_par (P Q : Proc Name Label RecVar) :
    (Proc.par P Q).IsContractive ↔ P.IsContractive ∧ Q.IsContractive := by rw [IsContractive]

@[simp] theorem isContractive_nil : (Proc.nil : Proc Name Label RecVar).IsContractive := by
  rw [IsContractive]; trivial

@[simp] theorem isContractive_fwd (x y : Name) :
    (Proc.fwd x y : Proc Name Label RecVar).IsContractive := by rw [IsContractive]; trivial

@[simp] theorem isContractive_recDef (X : RecVar) (zs : List Name)
    (P : Proc Name Label RecVar) :
    (Proc.recDef X zs P).IsContractive ↔ X ∉ P.unguardedRecCalls ∧ P.IsContractive := by
  rw [IsContractive]

@[simp] theorem isContractive_recCall (X : RecVar) (args : List Name) :
    (Proc.recCall X args : Proc Name Label RecVar).IsContractive := by rw [IsContractive]; trivial

/-- Definitional unfolding of `Proc.IsContractive`. -/
theorem isContractive_def (P : Proc Name Label RecVar) :
    P.IsContractive ↔ match P with
      | .output _ _ _ => True
      | .input _ _ _ P => P.IsContractive
      | .select _ _ _ => True
      | .branch _ _ bs => ∀ p ∈ bs, p.2.IsContractive
      | .res _ _ _ P => P.IsContractive
      | .par P Q => P.IsContractive ∧ Q.IsContractive
      | .nil => True
      | .fwd _ _ => True
      | .recDef X _ P => X ∉ P.unguardedRecCalls ∧ P.IsContractive
      | .recCall _ _ => True := by cases P <;> simp

/-- Channel-name permutation preserves `IsContractive`. -/
@[simp] theorem isContractive_permName (π : Equiv.Perm Name) (P : Proc Name Label RecVar) :
    (P.permName π).IsContractive ↔ P.IsContractive := by
  induction P using recOnStrong with
  | output _ _ _ | select _ _ _ | nil | fwd _ _ | recCall _ _ => simp
  | input _ _ _ _ ih | res _ _ _ _ ih | recDef _ _ _ ih => simp [ih]
  | branch _ _ bs ih =>
    simp only [permName_branch, isContractive_branch, List.mem_map]
    constructor
    · intro h p hp
      exact (ih p hp).mp (h (Prod.map id (permName π) p) ⟨p, hp, rfl⟩)
    · rintro h _ ⟨p, hp, rfl⟩
      exact (ih p hp).mpr (h p hp)
  | par _ _ ihP ihQ => simp [ihP, ihQ]

end ContractivenessVars

end Contractiveness

end Proc

/-- Evaluation contexts `E ::= [] | E | P | ν(xy)E | μX(z̃).E` for APCP processes. -/
inductive EvalCtx (Name : Type u) (Label : Type v) (RecVar : Type w) : Type (max u v w)
  | hole
  | par (ctx : EvalCtx Name Label RecVar) (right : Proc Name Label RecVar)
  | res (fwdEnabled : Bool) (x y : Name) (ctx : EvalCtx Name Label RecVar)
  | recDef (var : RecVar) (params : List Name) (ctx : EvalCtx Name Label RecVar)

namespace EvalCtx

variable {Name : Type u} {Label : Type v} {RecVar : Type w}

/-- Plug a process term `P` into the hole of an evaluation context `E`. -/
def fill : EvalCtx Name Label RecVar → Proc Name Label RecVar → Proc Name Label RecVar
  | .hole, P => P
  | .par E Q, P => .par (E.fill P) Q
  | .res fwd x y E, P => .res fwd x y (E.fill P)
  | .recDef X zs E, P => .recDef X zs (E.fill P)

@[simp] theorem fill_hole (P : Proc Name Label RecVar) :
    (EvalCtx.hole : EvalCtx Name Label RecVar).fill P = P := by rw [fill]

@[simp] theorem fill_par (E : EvalCtx Name Label RecVar) (Q P : Proc Name Label RecVar) :
    (EvalCtx.par E Q).fill P = .par (E.fill P) Q := by rw [fill]

@[simp] theorem fill_res (fwd : Bool) (x y : Name) (E : EvalCtx Name Label RecVar)
    (P : Proc Name Label RecVar) :
    (EvalCtx.res fwd x y E).fill P = .res fwd x y (E.fill P) := by rw [fill]

@[simp] theorem fill_recDef (X : RecVar) (zs : List Name) (E : EvalCtx Name Label RecVar)
    (P : Proc Name Label RecVar) :
    (EvalCtx.recDef X zs E).fill P = .recDef X zs (E.fill P) := by rw [fill]

/-- Definitional unfolding of `EvalCtx.fill`. -/
theorem fill_def (E : EvalCtx Name Label RecVar) (P : Proc Name Label RecVar) :
    E.fill P = match E with
      | .hole => P
      | .par E Q => .par (E.fill P) Q
      | .res fwd x y E => .res fwd x y (E.fill P)
      | .recDef X zs E => .recDef X zs (E.fill P) := by cases E <;> simp

/-- Finite set of free channel names of an evaluation context `E`. -/
def fn [DecidableEq Name] : EvalCtx Name Label RecVar → Finset Name
  | .hole => ∅
  | .par E Q => E.fn ∪ Q.fn
  | .res _ x y E => (E.fn.erase x).erase y
  | .recDef _ zs E => E.fn ∪ zs.toFinset

@[simp] theorem fn_hole [DecidableEq Name] :
    (EvalCtx.hole : EvalCtx Name Label RecVar).fn = ∅ := by rw [fn]

@[simp] theorem fn_par [DecidableEq Name] (E : EvalCtx Name Label RecVar)
    (Q : Proc Name Label RecVar) : (EvalCtx.par E Q).fn = E.fn ∪ Q.fn := by rw [fn]

@[simp] theorem fn_res [DecidableEq Name] (fwd : Bool) (x y : Name)
    (E : EvalCtx Name Label RecVar) :
    (EvalCtx.res fwd x y E).fn = (E.fn.erase x).erase y := by rw [fn]

@[simp] theorem fn_recDef [DecidableEq Name] (X : RecVar) (zs : List Name)
    (E : EvalCtx Name Label RecVar) :
    (EvalCtx.recDef X zs E).fn = E.fn ∪ zs.toFinset := by rw [fn]

/-- Definitional unfolding of `EvalCtx.fn`. -/
theorem fn_def [DecidableEq Name] (E : EvalCtx Name Label RecVar) :
    E.fn = match E with
      | .hole => ∅
      | .par E Q => E.fn ∪ Q.fn
      | .res _ x y E => (E.fn.erase x).erase y
      | .recDef _ zs E => E.fn ∪ zs.toFinset := by cases E <;> simp

/-- Apply a bijective permutation `π` to all bound and free channel names of `E`. -/
def permName (π : Equiv.Perm Name) :
    EvalCtx Name Label RecVar → EvalCtx Name Label RecVar
  | .hole => .hole
  | .par E Q => .par (E.permName π) (Q.permName π)
  | .res fwd x y E => .res fwd (π x) (π y) (E.permName π)
  | .recDef X zs E => .recDef X (zs.map π) (E.permName π)

@[simp] theorem permName_hole (π : Equiv.Perm Name) :
    (EvalCtx.hole : EvalCtx Name Label RecVar).permName π = .hole := by rw [permName]

@[simp] theorem permName_par (π : Equiv.Perm Name) (E : EvalCtx Name Label RecVar)
    (Q : Proc Name Label RecVar) :
    (EvalCtx.par E Q).permName π = .par (E.permName π) (Q.permName π) := by rw [permName]

@[simp] theorem permName_res (π : Equiv.Perm Name) (fwd : Bool) (x y : Name)
    (E : EvalCtx Name Label RecVar) :
    (EvalCtx.res fwd x y E).permName π = .res fwd (π x) (π y) (E.permName π) := by rw [permName]

@[simp] theorem permName_recDef (π : Equiv.Perm Name) (X : RecVar) (zs : List Name)
    (E : EvalCtx Name Label RecVar) :
    (EvalCtx.recDef X zs E).permName π = .recDef X (zs.map π) (E.permName π) := by
  rw [permName]

/-- Definitional unfolding of `EvalCtx.permName`. -/
theorem permName_def (π : Equiv.Perm Name) (E : EvalCtx Name Label RecVar) :
    E.permName π = match E with
      | .hole => .hole
      | .par E Q => .par (E.permName π) (Q.permName π)
      | .res fwd x y E => .res fwd (π x) (π y) (E.permName π)
      | .recDef X zs E => .recDef X (zs.map π) (E.permName π) := by cases E <;> simp

/-- Filling an evaluation context commutes with channel-name permutation. -/
theorem fill_permName (π : Equiv.Perm Name) (E : EvalCtx Name Label RecVar)
    (P : Proc Name Label RecVar) :
    (E.fill P).permName π = (E.permName π).fill (P.permName π) := by
  induction E with
  | hole => simp
  | par E Q ih => simp [ih]
  | res fwd x y E ih => simp [ih]
  | recDef X zs E ih => simp [ih]

/-- Channel-name permutation maps `π` over `EvalCtx.fn`. -/
theorem fn_permName [DecidableEq Name] (π : Equiv.Perm Name) (E : EvalCtx Name Label RecVar) :
    (E.permName π).fn = E.fn.image π := by
  induction E with
  | hole => simp
  | par E Q ih => simp [ih, Proc.fn_permName, Finset.image_union]
  | res fwd x y E ih => simp [ih, Proc.image_erase_eq_erase_image]
  | recDef X zs E ih =>
    simp only [permName_recDef, fn_recDef, ih, Finset.image_union]
    ext; simp

end EvalCtx

section NonVacuity

/-- Non-vacuity witness: there exists a live contractive recursive process exposing an unguarded
communication action with no unguarded recursion calls. -/
theorem exists_live_shape :
    ∃ P : Proc ℕ Unit ℕ,
      P.IsContractive ∧ P.hasActionOrFwd = true ∧ P.unguardedRecCalls = ∅ ∧ P ≠ .nil :=
  ⟨.recDef 0 [0] (.input 0 1 2 (.recCall 0 [1])), by simp, by simp, by simp, fun h ↦ by cases h⟩

/-- Refutation witness: an unguarded self-referential recursion fails `IsContractive`. -/
theorem exists_not_isContractive :
    ∃ P : Proc ℕ Unit ℕ, ¬ P.IsContractive ∧ ¬ P.hasActionOrFwd :=
  ⟨.recDef 0 [] (.recCall 0 []), by simp⟩

end NonVacuity

end APCP

