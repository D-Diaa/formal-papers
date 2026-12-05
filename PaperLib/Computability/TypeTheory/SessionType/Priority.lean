module

public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Finmap
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.GroupTheory.Perm.Basic

/-!
# Priority-Annotated Session Types and Linear Contexts

This module formalizes inductive priority-annotated session types `SessionType.PriorityType`
over arbitrary label and recursion-variable alphabets, together with structural size, free,
unguarded, and non-tail recursion variables, contractiveness (`IsContractive`), duality (`dual`),
minimum action priority (`pr`), priority lifting (`lift`), maximum priority (`topPriority`),
variable permutations (`perm`), capture-avoiding recursion-variable substitution (`subst`),
recursive type unfolding (`unfold`), and finite-map linear and recursive contexts (`LinCtx`,
`RecCtx`) with mapping, duality, lifting, minimum-priority, maximum-list-priority, and
zipped-context operations.

## Main declarations

- `SessionType.PriorityType`, `SessionType.PriorityType.size`: inductive syntax and positive
  structural size of priority-annotated session types.
- `SessionType.PriorityType.frv`, `SessionType.PriorityType.unguardedVars`,
  `SessionType.PriorityType.nonTailVars`, `SessionType.PriorityType.IsContractive`: free,
  unguarded, and non-tail recursion variables and contractiveness.
- `SessionType.PriorityType.dual`, `SessionType.PriorityType.pr`,
  `SessionType.PriorityType.lift`, `SessionType.PriorityType.topPriority`: duality involution,
  head action priority in `ℕ∞`, uniform priority lifting, and maximum priority.
- `SessionType.PriorityType.perm`, `SessionType.PriorityType.subst`,
  `SessionType.PriorityType.unfold`: bijective variable permutations, capture-avoiding
  substitution, and priority-lifted recursive unfolding commuting with duality.
- `SessionType.LinCtx`, `SessionType.RecCtx`, `SessionType.mapLinCtx`, `SessionType.dualEnv`,
  `SessionType.liftEnv`, `SessionType.prEnv`, `SessionType.topPriorityList`,
  `SessionType.ctxOfZip`: finite-map linear and recursive contexts and their operations.
- `SessionType.exists_priorityType_nontrivial`, `SessionType.exists_isContractive_mu`,
  `SessionType.exists_not_isContractive`, `SessionType.exists_not_isContractive_nonTail`:
  non-vacuity and refutation witnesses for contractive priority-annotated session types.
-/

public section

namespace SessionType

universe u v w

/-- Inductive syntax of priority-annotated session types with output/input pairs `tensor` and
`parr`, labelled choice `select` and `branch`, closed endpoint `unit` ($\bullet$), recursive binder
`mu`, and recursion variable `var`. -/
inductive PriorityType (Label : Type v) (RecVar : Type w) : Type (max v w)
  | tensor (prio : ℕ) (fst snd : PriorityType Label RecVar)
  | parr (prio : ℕ) (fst snd : PriorityType Label RecVar)
  | select (prio : ℕ) (branches : List (Label × PriorityType Label RecVar))
  | branch (prio : ℕ) (branches : List (Label × PriorityType Label RecVar))
  | unit
  | mu (var : RecVar) (body : PriorityType Label RecVar)
  | var (var : RecVar)
  deriving Repr

namespace PriorityType

variable {Label : Type v} {RecVar : Type w}

/-- Closed endpoint `PriorityType.unit` provides a canonical `Inhabited` instance. -/
instance instInhabited : Inhabited (PriorityType Label RecVar) := ⟨.unit⟩

/-- `PriorityType` is nontrivial since `.unit ≠ .tensor 0 .unit .unit`. -/
instance instNontrivial : Nontrivial (PriorityType Label RecVar) :=
  ⟨⟨.unit, .tensor 0 .unit .unit, fun h ↦ by cases h⟩⟩

mutual
  /-- Structural size of a `PriorityType`, strictly positive on every type. -/
  def size : PriorityType Label RecVar → ℕ
    | .tensor _ A B => 1 + A.size + B.size
    | .parr _ A B => 1 + A.size + B.size
    | .select _ bs => 1 + sizeBranches bs
    | .branch _ bs => 1 + sizeBranches bs
    | .unit => 1
    | .mu _ B => 1 + B.size
    | .var _ => 1

  private def sizeBranches : List (Label × PriorityType Label RecVar) → ℕ
    | [] => 0
    | b :: bs => b.2.size + sizeBranches bs
end

private lemma sizeBranches_eq (bs : List (Label × PriorityType Label RecVar)) :
    sizeBranches bs = bs.foldr (fun p acc ↦ p.2.size + acc) 0 := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [sizeBranches, ih]

@[simp] lemma size_tensor (o : ℕ) (A B : PriorityType Label RecVar) :
    (tensor o A B).size = 1 + A.size + B.size := by rw [size]

@[simp] lemma size_parr (o : ℕ) (A B : PriorityType Label RecVar) :
    (parr o A B).size = 1 + A.size + B.size := by rw [size]

@[simp] lemma size_select (o : ℕ) (bs : List (Label × PriorityType Label RecVar)) :
    (select o bs).size = 1 + bs.foldr (fun p acc ↦ p.2.size + acc) 0 := by
  rw [size, sizeBranches_eq]

@[simp] lemma size_branch (o : ℕ) (bs : List (Label × PriorityType Label RecVar)) :
    (branch o bs).size = 1 + bs.foldr (fun p acc ↦ p.2.size + acc) 0 := by
  rw [size, sizeBranches_eq]

@[simp] lemma size_unit : (unit : PriorityType Label RecVar).size = 1 := by rw [size]

@[simp] lemma size_mu (X : RecVar) (B : PriorityType Label RecVar) :
    (mu X B).size = 1 + B.size := by rw [size]

@[simp] lemma size_var (X : RecVar) : (var X : PriorityType Label RecVar).size = 1 := by
  rw [size]

/-- Definitional unfolding of `PriorityType.size`. -/
theorem size_def (A : PriorityType Label RecVar) :
    A.size = match A with
      | .tensor _ A B => 1 + A.size + B.size
      | .parr _ A B => 1 + A.size + B.size
      | .select _ bs => 1 + bs.foldr (fun p acc ↦ p.2.size + acc) 0
      | .branch _ bs => 1 + bs.foldr (fun p acc ↦ p.2.size + acc) 0
      | .unit => 1
      | .mu _ B => 1 + B.size
      | .var _ => 1 := by cases A <;> simp

/-- Every `PriorityType` has strictly positive structural size. -/
theorem size_pos (A : PriorityType Label RecVar) : 0 < A.size := by
  cases A <;> simp

private lemma size_le_foldr_of_mem {p : Label × PriorityType Label RecVar}
    {bs : List (Label × PriorityType Label RecVar)} (hp : p ∈ bs) :
    p.2.size ≤ bs.foldr (fun q acc ↦ q.2.size + acc) 0 := by
  induction bs with
  | nil => cases hp
  | cons q qs ih =>
    simp only [List.mem_cons, List.foldr_cons] at hp ⊢
    rcases hp with rfl | hmem
    · omega
    · have := ih hmem; omega

/-- Every branch body in `select o bs` has strictly smaller size than `select o bs`. -/
lemma size_lt_select_of_mem {o : ℕ} {p : Label × PriorityType Label RecVar}
    {bs : List (Label × PriorityType Label RecVar)} (hp : p ∈ bs) :
    p.2.size < (select o bs).size := by
  have := size_le_foldr_of_mem hp; simp; omega

/-- Every branch body in `branch o bs` has strictly smaller size than `branch o bs`. -/
lemma size_lt_branch_of_mem {o : ℕ} {p : Label × PriorityType Label RecVar}
    {bs : List (Label × PriorityType Label RecVar)} (hp : p ∈ bs) :
    p.2.size < (branch o bs).size := by
  have := size_le_foldr_of_mem hp; simp; omega

private lemma recOn_strong_aux (n : ℕ) :
    ∀ A : PriorityType Label RecVar, A.size ≤ n → ∀ {P : PriorityType Label RecVar → Prop},
      (∀ o A₁ A₂, P A₁ → P A₂ → P (.tensor o A₁ A₂)) →
      (∀ o A₁ A₂, P A₁ → P A₂ → P (.parr o A₁ A₂)) →
      (∀ o bs, (∀ p ∈ bs, P p.2) → P (.select o bs)) →
      (∀ o bs, (∀ p ∈ bs, P p.2) → P (.branch o bs)) →
      P .unit → (∀ X B, P B → P (.mu X B)) → (∀ X, P (.var X)) → P A := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro A hsz P ht hp hs hb hu hm hv
    cases A with
    | tensor o A₁ A₂ =>
      simp only [size_tensor] at hsz
      exact ht o A₁ A₂ (ih A₁.size (by omega) A₁ le_rfl ht hp hs hb hu hm hv)
        (ih A₂.size (by omega) A₂ le_rfl ht hp hs hb hu hm hv)
    | parr o A₁ A₂ =>
      simp only [size_parr] at hsz
      exact hp o A₁ A₂ (ih A₁.size (by omega) A₁ le_rfl ht hp hs hb hu hm hv)
        (ih A₂.size (by omega) A₂ le_rfl ht hp hs hb hu hm hv)
    | select o bs =>
      exact hs o bs fun p hp' ↦ ih p.2.size
        (lt_of_lt_of_le (size_lt_select_of_mem hp') hsz) p.2 le_rfl ht hp hs hb hu hm hv
    | branch o bs =>
      exact hb o bs fun p hp' ↦ ih p.2.size
        (lt_of_lt_of_le (size_lt_branch_of_mem hp') hsz) p.2 le_rfl ht hp hs hb hu hm hv
    | unit => exact hu
    | mu X B =>
      simp only [size_mu] at hsz
      exact hm X B (ih B.size (by omega) B le_rfl ht hp hs hb hu hm hv)
    | var X => exact hv X

/-- Strong structural induction principle for `PriorityType`. -/
theorem recOn_strong {P : PriorityType Label RecVar → Prop}
    (htensor : ∀ o A₁ A₂, P A₁ → P A₂ → P (.tensor o A₁ A₂))
    (hparr : ∀ o A₁ A₂, P A₁ → P A₂ → P (.parr o A₁ A₂))
    (hselect : ∀ o bs, (∀ p ∈ bs, P p.2) → P (.select o bs))
    (hbranch : ∀ o bs, (∀ p ∈ bs, P p.2) → P (.branch o bs))
    (hunit : P .unit) (hmu : ∀ X B, P B → P (.mu X B)) (hvar : ∀ X, P (.var X))
    (A : PriorityType Label RecVar) : P A :=
  recOn_strong_aux A.size A le_rfl htensor hparr hselect hbranch hunit hmu hvar

private lemma foldr_map_prod_snd {γ : Type*}
    (f : PriorityType Label RecVar → PriorityType Label RecVar)
    (g : PriorityType Label RecVar → γ) (op : γ → γ → γ) (z : γ)
    (bs : List (Label × PriorityType Label RecVar)) (h : ∀ p ∈ bs, g (f p.2) = g p.2) :
    (bs.map (Prod.map id f)).foldr (fun p acc ↦ op (g p.2) acc) z =
      bs.foldr (fun p acc ↦ op (g p.2) acc) z := by
  induction bs with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, List.foldr_cons, Prod.map_snd]
    rw [h p (by simp), ih fun q hq ↦ h q (by simp [hq])]

section Vars

variable [DecidableEq RecVar]

mutual
  /-- Finite set of free recursion variables occurring in a `PriorityType`. -/
  def frv : PriorityType Label RecVar → Finset RecVar
    | .tensor _ A B => A.frv ∪ B.frv
    | .parr _ A B => A.frv ∪ B.frv
    | .select _ bs => frvBranches bs
    | .branch _ bs => frvBranches bs
    | .unit => ∅
    | .mu X B => B.frv.erase X
    | .var X => {X}

  private def frvBranches : List (Label × PriorityType Label RecVar) → Finset RecVar
    | [] => ∅
    | b :: bs => b.2.frv ∪ frvBranches bs
end

private lemma frvBranches_eq (bs : List (Label × PriorityType Label RecVar)) :
    frvBranches bs = bs.foldr (fun p acc ↦ p.2.frv ∪ acc) ∅ := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [frvBranches, ih]

@[simp] lemma frv_tensor (o : ℕ) (A B : PriorityType Label RecVar) :
    (tensor o A B).frv = A.frv ∪ B.frv := by rw [frv]

@[simp] lemma frv_parr (o : ℕ) (A B : PriorityType Label RecVar) :
    (parr o A B).frv = A.frv ∪ B.frv := by rw [frv]

@[simp] lemma frv_select (o : ℕ) (bs : List (Label × PriorityType Label RecVar)) :
    (select o bs).frv = bs.foldr (fun p acc ↦ p.2.frv ∪ acc) ∅ := by rw [frv, frvBranches_eq]

@[simp] lemma frv_branch (o : ℕ) (bs : List (Label × PriorityType Label RecVar)) :
    (branch o bs).frv = bs.foldr (fun p acc ↦ p.2.frv ∪ acc) ∅ := by rw [frv, frvBranches_eq]

@[simp] lemma frv_unit : (unit : PriorityType Label RecVar).frv = ∅ := by rw [frv]

@[simp] lemma frv_mu (X : RecVar) (B : PriorityType Label RecVar) :
    (mu X B).frv = B.frv.erase X := by rw [frv]

@[simp] lemma frv_var (X : RecVar) : (var X : PriorityType Label RecVar).frv = {X} := by rw [frv]

/-- Definitional unfolding of `PriorityType.frv`. -/
theorem frv_def (A : PriorityType Label RecVar) :
    A.frv = match A with
      | .tensor _ A B => A.frv ∪ B.frv
      | .parr _ A B => A.frv ∪ B.frv
      | .select _ bs => bs.foldr (fun p acc ↦ p.2.frv ∪ acc) ∅
      | .branch _ bs => bs.foldr (fun p acc ↦ p.2.frv ∪ acc) ∅
      | .unit => ∅
      | .mu X B => B.frv.erase X
      | .var X => {X} := by cases A <;> simp

/-- Finite set of unguarded free recursion variables of a `PriorityType` (occurrences not
guarded by any communication constructor). -/
def unguardedVars : PriorityType Label RecVar → Finset RecVar
  | .tensor _ _ _ => ∅
  | .parr _ _ _ => ∅
  | .select _ _ => ∅
  | .branch _ _ => ∅
  | .unit => ∅
  | .mu X B => B.unguardedVars.erase X
  | .var X => {X}

@[simp] lemma unguardedVars_tensor (o : ℕ) (A B : PriorityType Label RecVar) :
    (tensor o A B).unguardedVars = ∅ := by rw [unguardedVars]

@[simp] lemma unguardedVars_parr (o : ℕ) (A B : PriorityType Label RecVar) :
    (parr o A B).unguardedVars = ∅ := by rw [unguardedVars]

@[simp] lemma unguardedVars_select (o : ℕ) (bs : List (Label × PriorityType Label RecVar)) :
    (select o bs).unguardedVars = ∅ := by rw [unguardedVars]

@[simp] lemma unguardedVars_branch (o : ℕ) (bs : List (Label × PriorityType Label RecVar)) :
    (branch o bs).unguardedVars = ∅ := by rw [unguardedVars]

@[simp] lemma unguardedVars_unit : (unit : PriorityType Label RecVar).unguardedVars = ∅ := by
  rw [unguardedVars]

@[simp] lemma unguardedVars_mu (X : RecVar) (B : PriorityType Label RecVar) :
    (mu X B).unguardedVars = B.unguardedVars.erase X := by rw [unguardedVars]

@[simp] lemma unguardedVars_var (X : RecVar) :
    (var X : PriorityType Label RecVar).unguardedVars = {X} := by rw [unguardedVars]

/-- Definitional unfolding of `PriorityType.unguardedVars`. -/
theorem unguardedVars_def (A : PriorityType Label RecVar) :
    A.unguardedVars = match A with
      | .tensor _ _ _ => ∅
      | .parr _ _ _ => ∅
      | .select _ _ => ∅
      | .branch _ _ => ∅
      | .unit => ∅
      | .mu X B => B.unguardedVars.erase X
      | .var X => {X} := by cases A <;> simp

mutual
  /-- Finite set of free recursion variables occurring in non-tail (payload) positions. -/
  def nonTailVars : PriorityType Label RecVar → Finset RecVar
    | .tensor _ A B => A.frv ∪ B.nonTailVars
    | .parr _ A B => A.frv ∪ B.nonTailVars
    | .select _ bs => nonTailVarsBranches bs
    | .branch _ bs => nonTailVarsBranches bs
    | .unit => ∅
    | .mu X B => B.nonTailVars.erase X
    | .var _ => ∅

  private def nonTailVarsBranches : List (Label × PriorityType Label RecVar) → Finset RecVar
    | [] => ∅
    | b :: bs => b.2.nonTailVars ∪ nonTailVarsBranches bs
end

private lemma nonTailVarsBranches_eq (bs : List (Label × PriorityType Label RecVar)) :
    nonTailVarsBranches bs = bs.foldr (fun p acc ↦ p.2.nonTailVars ∪ acc) ∅ := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [nonTailVarsBranches, ih]

@[simp] lemma nonTailVars_tensor (o : ℕ) (A B : PriorityType Label RecVar) :
    (tensor o A B).nonTailVars = A.frv ∪ B.nonTailVars := by rw [nonTailVars]

@[simp] lemma nonTailVars_parr (o : ℕ) (A B : PriorityType Label RecVar) :
    (parr o A B).nonTailVars = A.frv ∪ B.nonTailVars := by rw [nonTailVars]

@[simp] lemma nonTailVars_select (o : ℕ) (bs : List (Label × PriorityType Label RecVar)) :
    (select o bs).nonTailVars = bs.foldr (fun p acc ↦ p.2.nonTailVars ∪ acc) ∅ := by
  rw [nonTailVars, nonTailVarsBranches_eq]

@[simp] lemma nonTailVars_branch (o : ℕ) (bs : List (Label × PriorityType Label RecVar)) :
    (branch o bs).nonTailVars = bs.foldr (fun p acc ↦ p.2.nonTailVars ∪ acc) ∅ := by
  rw [nonTailVars, nonTailVarsBranches_eq]

@[simp] lemma nonTailVars_unit : (unit : PriorityType Label RecVar).nonTailVars = ∅ := by
  rw [nonTailVars]

@[simp] lemma nonTailVars_mu (X : RecVar) (B : PriorityType Label RecVar) :
    (mu X B).nonTailVars = B.nonTailVars.erase X := by rw [nonTailVars]

@[simp] lemma nonTailVars_var (X : RecVar) :
    (var X : PriorityType Label RecVar).nonTailVars = ∅ := by rw [nonTailVars]

/-- Definitional unfolding of `PriorityType.nonTailVars`. -/
theorem nonTailVars_def (A : PriorityType Label RecVar) :
    A.nonTailVars = match A with
      | .tensor _ A B => A.frv ∪ B.nonTailVars
      | .parr _ A B => A.frv ∪ B.nonTailVars
      | .select _ bs => bs.foldr (fun p acc ↦ p.2.nonTailVars ∪ acc) ∅
      | .branch _ bs => bs.foldr (fun p acc ↦ p.2.nonTailVars ∪ acc) ∅
      | .unit => ∅
      | .mu X B => B.nonTailVars.erase X
      | .var _ => ∅ := by cases A <;> simp

mutual
  /-- Contractiveness predicate: every `mu X B` subterm binds `X` guardedly (`X ∉ B.unguardedVars`)
  and in tail position (`X ∉ B.nonTailVars`), and all immediate subterms are contractive. -/
  def IsContractive : PriorityType Label RecVar → Prop
    | .tensor _ A B => A.IsContractive ∧ B.IsContractive
    | .parr _ A B => A.IsContractive ∧ B.IsContractive
    | .select _ bs => isContractiveBranches bs
    | .branch _ bs => isContractiveBranches bs
    | .unit => True
    | .mu X B => X ∉ B.unguardedVars ∧ X ∉ B.nonTailVars ∧ B.IsContractive
    | .var _ => True

  private def isContractiveBranches : List (Label × PriorityType Label RecVar) → Prop
    | [] => True
    | b :: bs => b.2.IsContractive ∧ isContractiveBranches bs
end

private lemma isContractiveBranches_iff (bs : List (Label × PriorityType Label RecVar)) :
    isContractiveBranches bs ↔ ∀ p ∈ bs, p.2.IsContractive := by
  induction bs with
  | nil => simp [isContractiveBranches]
  | cons b bs ih => simp [isContractiveBranches, ih]

@[simp] lemma isContractive_tensor (o : ℕ) (A B : PriorityType Label RecVar) :
    (tensor o A B).IsContractive ↔ A.IsContractive ∧ B.IsContractive := by rw [IsContractive]

@[simp] lemma isContractive_parr (o : ℕ) (A B : PriorityType Label RecVar) :
    (parr o A B).IsContractive ↔ A.IsContractive ∧ B.IsContractive := by rw [IsContractive]

@[simp] lemma isContractive_select (o : ℕ) (bs : List (Label × PriorityType Label RecVar)) :
    (select o bs).IsContractive ↔ ∀ p ∈ bs, p.2.IsContractive := by
  rw [IsContractive, isContractiveBranches_iff]

@[simp] lemma isContractive_branch (o : ℕ) (bs : List (Label × PriorityType Label RecVar)) :
    (branch o bs).IsContractive ↔ ∀ p ∈ bs, p.2.IsContractive := by
  rw [IsContractive, isContractiveBranches_iff]

@[simp] lemma isContractive_unit : (unit : PriorityType Label RecVar).IsContractive := by
  rw [IsContractive]; trivial

@[simp] lemma isContractive_mu (X : RecVar) (B : PriorityType Label RecVar) :
    (mu X B).IsContractive ↔ X ∉ B.unguardedVars ∧ X ∉ B.nonTailVars ∧ B.IsContractive := by
  rw [IsContractive]

@[simp] lemma isContractive_var (X : RecVar) :
    (var X : PriorityType Label RecVar).IsContractive := by rw [IsContractive]; trivial

/-- Definitional unfolding of `PriorityType.IsContractive`. -/
theorem isContractive_def (A : PriorityType Label RecVar) :
    A.IsContractive ↔ match A with
      | .tensor _ A B => A.IsContractive ∧ B.IsContractive
      | .parr _ A B => A.IsContractive ∧ B.IsContractive
      | .select _ bs => ∀ p ∈ bs, p.2.IsContractive
      | .branch _ bs => ∀ p ∈ bs, p.2.IsContractive
      | .unit => True
      | .mu X B => X ∉ B.unguardedVars ∧ X ∉ B.nonTailVars ∧ B.IsContractive
      | .var _ => True := by cases A <;> simp

end Vars

mutual
  /-- Duality involution swapping `tensor`/`parr` and `select`/`branch`. -/
  def dual : PriorityType Label RecVar → PriorityType Label RecVar
    | .tensor o A B => .parr o A.dual B.dual
    | .parr o A B => .tensor o A.dual B.dual
    | .select o bs => .branch o (dualBranches bs)
    | .branch o bs => .select o (dualBranches bs)
    | .unit => .unit
    | .mu X B => .mu X B.dual
    | .var X => .var X

  private def dualBranches :
      List (Label × PriorityType Label RecVar) → List (Label × PriorityType Label RecVar)
    | [] => []
    | b :: bs => (b.1, b.2.dual) :: dualBranches bs
end

private lemma dualBranches_eq (bs : List (Label × PriorityType Label RecVar)) :
    dualBranches bs = bs.map (Prod.map id dual) := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [dualBranches, ih, Prod.map]

@[simp] lemma dual_tensor (o : ℕ) (A B : PriorityType Label RecVar) :
    (tensor o A B).dual = parr o A.dual B.dual := by rw [dual]

@[simp] lemma dual_parr (o : ℕ) (A B : PriorityType Label RecVar) :
    (parr o A B).dual = tensor o A.dual B.dual := by rw [dual]

@[simp] lemma dual_select (o : ℕ) (bs : List (Label × PriorityType Label RecVar)) :
    (select o bs).dual = branch o (bs.map (Prod.map id dual)) := by rw [dual, dualBranches_eq]

@[simp] lemma dual_branch (o : ℕ) (bs : List (Label × PriorityType Label RecVar)) :
    (branch o bs).dual = select o (bs.map (Prod.map id dual)) := by rw [dual, dualBranches_eq]

@[simp] lemma dual_unit : (unit : PriorityType Label RecVar).dual = unit := by rw [dual]

@[simp] lemma dual_mu (X : RecVar) (B : PriorityType Label RecVar) :
    (mu X B).dual = mu X B.dual := by rw [dual]

@[simp] lemma dual_var (X : RecVar) : (var X : PriorityType Label RecVar).dual = var X := by
  rw [dual]

/-- Definitional unfolding of `PriorityType.dual`. -/
theorem dual_def (A : PriorityType Label RecVar) :
    A.dual = match A with
      | .tensor o A B => .parr o A.dual B.dual
      | .parr o A B => .tensor o A.dual B.dual
      | .select o bs => .branch o (bs.map (Prod.map id dual))
      | .branch o bs => .select o (bs.map (Prod.map id dual))
      | .unit => .unit
      | .mu X B => .mu X B.dual
      | .var X => .var X := by cases A <;> simp

/-- Duality is an involution: `A.dual.dual = A`. -/
@[simp] theorem dual_dual (A : PriorityType Label RecVar) : A.dual.dual = A := by
  induction A using recOn_strong with
  | htensor _ _ _ ihA ihB | hparr _ _ _ ihA ihB => simp [ihA, ihB]
  | hselect _ bs ih | hbranch _ bs ih =>
    simp only [dual_select, dual_branch, List.map_map]
    congr 1
    simpa [Function.comp_def, Prod.map] using
      List.map_congr_left (f := fun p : Label × PriorityType Label RecVar ↦ (p.1, p.2.dual.dual))
        (g := id) (fun p hp ↦ Prod.ext rfl (ih p hp))
  | hunit | hvar _ => simp
  | hmu _ _ ih => simp [ih]

/-- Duality preserves structural size. -/
@[simp] theorem size_dual (A : PriorityType Label RecVar) : A.dual.size = A.size := by
  induction A using recOn_strong with
  | htensor _ _ _ ihA ihB | hparr _ _ _ ihA ihB => simp [ihA, ihB]
  | hselect _ bs ih | hbranch _ bs ih =>
    simp only [dual_select, dual_branch, size_branch, size_select]
    rw [foldr_map_prod_snd dual size (· + ·) 0 bs ih]
  | hunit | hvar _ => simp
  | hmu _ _ ih => simp [ih]

/-- Duality preserves free recursion variables. -/
@[simp] theorem frv_dual [DecidableEq RecVar] (A : PriorityType Label RecVar) :
    A.dual.frv = A.frv := by
  induction A using recOn_strong with
  | htensor _ _ _ ihA ihB | hparr _ _ _ ihA ihB => simp [ihA, ihB]
  | hselect _ bs ih | hbranch _ bs ih =>
    simp only [dual_select, dual_branch, frv_branch, frv_select]
    exact foldr_map_prod_snd dual frv (· ∪ ·) ∅ bs ih
  | hunit | hvar _ => simp
  | hmu _ _ ih => simp [ih]

/-- Head action priority of a `PriorityType` in `ℕ∞`, returning `⊤` on `unit` and `var`. -/
def pr : PriorityType Label RecVar → ℕ∞
  | .tensor o _ _ => (o : ℕ∞)
  | .parr o _ _ => (o : ℕ∞)
  | .select o _ => (o : ℕ∞)
  | .branch o _ => (o : ℕ∞)
  | .unit => ⊤
  | .mu _ B => B.pr
  | .var _ => ⊤

@[simp] lemma pr_tensor (o : ℕ) (A B : PriorityType Label RecVar) :
    (tensor o A B).pr = (o : ℕ∞) := by rw [pr]

@[simp] lemma pr_parr (o : ℕ) (A B : PriorityType Label RecVar) :
    (parr o A B).pr = (o : ℕ∞) := by rw [pr]

@[simp] lemma pr_select (o : ℕ) (bs : List (Label × PriorityType Label RecVar)) :
    (select o bs).pr = (o : ℕ∞) := by rw [pr]

@[simp] lemma pr_branch (o : ℕ) (bs : List (Label × PriorityType Label RecVar)) :
    (branch o bs).pr = (o : ℕ∞) := by rw [pr]

@[simp] lemma pr_unit : (unit : PriorityType Label RecVar).pr = ⊤ := by rw [pr]

@[simp] lemma pr_mu (X : RecVar) (B : PriorityType Label RecVar) :
    (mu X B).pr = B.pr := by rw [pr]

@[simp] lemma pr_var (X : RecVar) : (var X : PriorityType Label RecVar).pr = ⊤ := by rw [pr]

/-- Definitional unfolding of `PriorityType.pr`. -/
theorem pr_def (A : PriorityType Label RecVar) :
    A.pr = match A with
      | .tensor o _ _ => (o : ℕ∞)
      | .parr o _ _ => (o : ℕ∞)
      | .select o _ => (o : ℕ∞)
      | .branch o _ => (o : ℕ∞)
      | .unit => ⊤
      | .mu _ B => B.pr
      | .var _ => ⊤ := by cases A <;> simp

/-- Duality preserves head action priority. -/
@[simp] theorem pr_dual (A : PriorityType Label RecVar) : A.dual.pr = A.pr := by
  induction A using recOn_strong with
  | hmu _ _ ih => simp [ih]
  | _ => simp

mutual
  /-- Uniformly add `t : ℕ` to every action priority annotation in a `PriorityType`. -/
  def lift (t : ℕ) : PriorityType Label RecVar → PriorityType Label RecVar
    | .tensor o A B => .tensor (o + t) (A.lift t) (B.lift t)
    | .parr o A B => .parr (o + t) (A.lift t) (B.lift t)
    | .select o bs => .select (o + t) (liftBranches t bs)
    | .branch o bs => .branch (o + t) (liftBranches t bs)
    | .unit => .unit
    | .mu X B => .mu X (B.lift t)
    | .var X => .var X

  private def liftBranches (t : ℕ) :
      List (Label × PriorityType Label RecVar) → List (Label × PriorityType Label RecVar)
    | [] => []
    | b :: bs => (b.1, b.2.lift t) :: liftBranches t bs
end

private lemma liftBranches_eq (t : ℕ) (bs : List (Label × PriorityType Label RecVar)) :
    liftBranches t bs = bs.map (Prod.map id (lift t)) := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [liftBranches, ih, Prod.map]

@[simp] lemma lift_tensor (t o : ℕ) (A B : PriorityType Label RecVar) :
    (tensor o A B).lift t = tensor (o + t) (A.lift t) (B.lift t) := by rw [lift]

@[simp] lemma lift_parr (t o : ℕ) (A B : PriorityType Label RecVar) :
    (parr o A B).lift t = parr (o + t) (A.lift t) (B.lift t) := by rw [lift]

@[simp] lemma lift_select (t o : ℕ) (bs : List (Label × PriorityType Label RecVar)) :
    (select o bs).lift t = select (o + t) (bs.map (Prod.map id (lift t))) := by
  rw [lift, liftBranches_eq]

@[simp] lemma lift_branch (t o : ℕ) (bs : List (Label × PriorityType Label RecVar)) :
    (branch o bs).lift t = branch (o + t) (bs.map (Prod.map id (lift t))) := by
  rw [lift, liftBranches_eq]

@[simp] lemma lift_unit (t : ℕ) : (unit : PriorityType Label RecVar).lift t = unit := by rw [lift]

@[simp] lemma lift_mu (t : ℕ) (X : RecVar) (B : PriorityType Label RecVar) :
    (mu X B).lift t = mu X (B.lift t) := by rw [lift]

@[simp] lemma lift_var (t : ℕ) (X : RecVar) :
    (var X : PriorityType Label RecVar).lift t = var X := by rw [lift]

/-- Definitional unfolding of `PriorityType.lift`. -/
theorem lift_def (t : ℕ) (A : PriorityType Label RecVar) :
    A.lift t = match A with
      | .tensor o A B => .tensor (o + t) (A.lift t) (B.lift t)
      | .parr o A B => .parr (o + t) (A.lift t) (B.lift t)
      | .select o bs => .select (o + t) (bs.map (Prod.map id (lift t)))
      | .branch o bs => .branch (o + t) (bs.map (Prod.map id (lift t)))
      | .unit => .unit
      | .mu X B => .mu X (B.lift t)
      | .var X => .var X := by cases A <;> simp

/-- Lifting priorities by $0$ is the identity. -/
@[simp] theorem lift_zero (A : PriorityType Label RecVar) : A.lift 0 = A := by
  induction A using recOn_strong with
  | htensor _ _ _ ihA ihB | hparr _ _ _ ihA ihB => simp [ihA, ihB]
  | hselect _ bs ih | hbranch _ bs ih =>
    simp only [lift_select, lift_branch, Nat.add_zero]
    congr 1
    exact (List.map_congr_left fun p hp ↦
      show (Prod.map id (lift 0)) p = id p from Prod.ext rfl (ih p hp)).trans (List.map_id _)
  | hunit | hvar _ => simp
  | hmu _ _ ih => simp [ih]

/-- Successive priority lifts add. -/
theorem lift_add (t₁ t₂ : ℕ) (A : PriorityType Label RecVar) :
    (A.lift t₁).lift t₂ = A.lift (t₁ + t₂) := by
  induction A using recOn_strong with
  | htensor _ _ _ ihA ihB | hparr _ _ _ ihA ihB => simp [ihA, ihB, Nat.add_assoc]
  | hselect _ bs ih | hbranch _ bs ih =>
    simp only [lift_select, lift_branch, Nat.add_assoc, List.map_map]
    congr 1
    exact List.map_congr_left fun p hp ↦ Prod.ext rfl (ih p hp)
  | hunit | hvar _ => simp
  | hmu _ _ ih => simp [ih]

/-- Priority lifting commutes with duality. -/
theorem lift_dual (t : ℕ) (A : PriorityType Label RecVar) : (A.lift t).dual = A.dual.lift t := by
  induction A using recOn_strong with
  | htensor _ _ _ ihA ihB | hparr _ _ _ ihA ihB => simp [ihA, ihB]
  | hselect _ bs ih | hbranch _ bs ih =>
    simp only [lift_select, lift_branch, dual_branch, dual_select, List.map_map]
    congr 1
    exact List.map_congr_left fun p hp ↦ Prod.ext rfl (ih p hp)
  | hunit | hvar _ => simp
  | hmu _ _ ih => simp [ih]

/-- Head action priority of `A.lift t` equals `A.pr + t`. -/
@[simp] theorem pr_lift (t : ℕ) (A : PriorityType Label RecVar) :
    (A.lift t).pr = A.pr + (t : ℕ∞) := by
  induction A using recOn_strong with
  | hmu _ _ ih => simp [ih]
  | _ => simp

/-- Priority lifting preserves free recursion variables. -/
@[simp] theorem frv_lift [DecidableEq RecVar] (t : ℕ) (A : PriorityType Label RecVar) :
    (A.lift t).frv = A.frv := by
  induction A using recOn_strong with
  | htensor _ _ _ ihA ihB | hparr _ _ _ ihA ihB => simp [ihA, ihB]
  | hselect _ bs ih | hbranch _ bs ih =>
    simp only [lift_select, lift_branch, frv_select, frv_branch]
    exact foldr_map_prod_snd (lift t) frv (· ∪ ·) ∅ bs ih
  | hunit | hvar _ => simp
  | hmu _ _ ih => simp [ih]

mutual
  /-- Maximum priority annotation occurring inside a `PriorityType`, returning $0$ on `unit`
  and `var`. -/
  def topPriority : PriorityType Label RecVar → ℕ
    | .tensor o A B => max o (max A.topPriority B.topPriority)
    | .parr o A B => max o (max A.topPriority B.topPriority)
    | .select o bs => max o (topPriorityBranches bs)
    | .branch o bs => max o (topPriorityBranches bs)
    | .unit => 0
    | .mu _ B => B.topPriority
    | .var _ => 0

  private def topPriorityBranches : List (Label × PriorityType Label RecVar) → ℕ
    | [] => 0
    | b :: bs => max b.2.topPriority (topPriorityBranches bs)
end

private lemma topPriorityBranches_eq (bs : List (Label × PriorityType Label RecVar)) :
    topPriorityBranches bs = bs.foldr (fun p acc ↦ max p.2.topPriority acc) 0 := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [topPriorityBranches, ih]

@[simp] lemma topPriority_tensor (o : ℕ) (A B : PriorityType Label RecVar) :
    (tensor o A B).topPriority = max o (max A.topPriority B.topPriority) := by rw [topPriority]

@[simp] lemma topPriority_parr (o : ℕ) (A B : PriorityType Label RecVar) :
    (parr o A B).topPriority = max o (max A.topPriority B.topPriority) := by rw [topPriority]

@[simp] lemma topPriority_select (o : ℕ) (bs : List (Label × PriorityType Label RecVar)) :
    (select o bs).topPriority = max o (bs.foldr (fun p acc ↦ max p.2.topPriority acc) 0) := by
  rw [topPriority, topPriorityBranches_eq]

@[simp] lemma topPriority_branch (o : ℕ) (bs : List (Label × PriorityType Label RecVar)) :
    (branch o bs).topPriority = max o (bs.foldr (fun p acc ↦ max p.2.topPriority acc) 0) := by
  rw [topPriority, topPriorityBranches_eq]

@[simp] lemma topPriority_unit : (unit : PriorityType Label RecVar).topPriority = 0 := by
  rw [topPriority]

@[simp] lemma topPriority_mu (X : RecVar) (B : PriorityType Label RecVar) :
    (mu X B).topPriority = B.topPriority := by rw [topPriority]

@[simp] lemma topPriority_var (X : RecVar) :
    (var X : PriorityType Label RecVar).topPriority = 0 := by rw [topPriority]

/-- Definitional unfolding of `PriorityType.topPriority`. -/
theorem topPriority_def (A : PriorityType Label RecVar) :
    A.topPriority = match A with
      | .tensor o A B => max o (max A.topPriority B.topPriority)
      | .parr o A B => max o (max A.topPriority B.topPriority)
      | .select o bs => max o (bs.foldr (fun p acc ↦ max p.2.topPriority acc) 0)
      | .branch o bs => max o (bs.foldr (fun p acc ↦ max p.2.topPriority acc) 0)
      | .unit => 0
      | .mu _ B => B.topPriority
      | .var _ => 0 := by cases A <;> simp

/-- Duality preserves maximum priority. -/
@[simp] theorem topPriority_dual (A : PriorityType Label RecVar) :
    A.dual.topPriority = A.topPriority := by
  induction A using recOn_strong with
  | htensor _ _ _ ihA ihB | hparr _ _ _ ihA ihB => simp [ihA, ihB]
  | hselect _ bs ih | hbranch _ bs ih =>
    simp only [dual_select, dual_branch, topPriority_branch, topPriority_select]
    rw [foldr_map_prod_snd dual topPriority max 0 bs ih]
  | hunit | hvar _ => simp
  | hmu _ _ ih => simp [ih]

section Perm

mutual
  /-- Apply a bijective permutation `π` to all bound and free recursion variables in a
  `PriorityType`. -/
  def perm [DecidableEq RecVar] (π : Equiv.Perm RecVar) :
      PriorityType Label RecVar → PriorityType Label RecVar
    | .tensor o A B => .tensor o (A.perm π) (B.perm π)
    | .parr o A B => .parr o (A.perm π) (B.perm π)
    | .select o bs => .select o (permBranches π bs)
    | .branch o bs => .branch o (permBranches π bs)
    | .unit => .unit
    | .mu X B => .mu (π X) (B.perm π)
    | .var X => .var (π X)

  private def permBranches [DecidableEq RecVar] (π : Equiv.Perm RecVar) :
      List (Label × PriorityType Label RecVar) → List (Label × PriorityType Label RecVar)
    | [] => []
    | b :: bs => (b.1, b.2.perm π) :: permBranches π bs
end

private lemma permBranches_eq [DecidableEq RecVar] (π : Equiv.Perm RecVar)
    (bs : List (Label × PriorityType Label RecVar)) :
    permBranches π bs = bs.map (Prod.map id (perm π)) := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [permBranches, ih, Prod.map]

@[simp] lemma perm_tensor [DecidableEq RecVar] (π : Equiv.Perm RecVar) (o : ℕ)
    (A B : PriorityType Label RecVar) :
    (tensor o A B).perm π = tensor o (A.perm π) (B.perm π) := by rw [perm]

@[simp] lemma perm_parr [DecidableEq RecVar] (π : Equiv.Perm RecVar) (o : ℕ)
    (A B : PriorityType Label RecVar) :
    (parr o A B).perm π = parr o (A.perm π) (B.perm π) := by rw [perm]

@[simp] lemma perm_select [DecidableEq RecVar] (π : Equiv.Perm RecVar) (o : ℕ)
    (bs : List (Label × PriorityType Label RecVar)) :
    (select o bs).perm π = select o (bs.map (Prod.map id (perm π))) := by
  rw [perm, permBranches_eq]

@[simp] lemma perm_branch [DecidableEq RecVar] (π : Equiv.Perm RecVar) (o : ℕ)
    (bs : List (Label × PriorityType Label RecVar)) :
    (branch o bs).perm π = branch o (bs.map (Prod.map id (perm π))) := by
  rw [perm, permBranches_eq]

@[simp] lemma perm_unit [DecidableEq RecVar] (π : Equiv.Perm RecVar) :
    (unit : PriorityType Label RecVar).perm π = unit := by rw [perm]

@[simp] lemma perm_mu [DecidableEq RecVar] (π : Equiv.Perm RecVar) (X : RecVar)
    (B : PriorityType Label RecVar) : (mu X B).perm π = mu (π X) (B.perm π) := by rw [perm]

@[simp] lemma perm_var [DecidableEq RecVar] (π : Equiv.Perm RecVar) (X : RecVar) :
    (var X : PriorityType Label RecVar).perm π = var (π X) := by rw [perm]

/-- Definitional unfolding of `PriorityType.perm`. -/
theorem perm_def [DecidableEq RecVar] (π : Equiv.Perm RecVar) (A : PriorityType Label RecVar) :
    A.perm π = match A with
      | .tensor o A B => .tensor o (A.perm π) (B.perm π)
      | .parr o A B => .parr o (A.perm π) (B.perm π)
      | .select o bs => .select o (bs.map (Prod.map id (perm π)))
      | .branch o bs => .branch o (bs.map (Prod.map id (perm π)))
      | .unit => .unit
      | .mu X B => .mu (π X) (B.perm π)
      | .var X => .var (π X) := by cases A <;> simp

/-- Identity permutation fixes every `PriorityType`. -/
@[simp] theorem perm_one [DecidableEq RecVar] (A : PriorityType Label RecVar) :
    A.perm 1 = A := by
  induction A using recOn_strong with
  | htensor _ _ _ ihA ihB | hparr _ _ _ ihA ihB => simp [ihA, ihB]
  | hselect _ bs ih | hbranch _ bs ih =>
    simp only [perm_select, perm_branch]
    congr 1
    exact (List.map_congr_left fun p hp ↦
      show (Prod.map id (perm 1)) p = id p from Prod.ext rfl (ih p hp)).trans (List.map_id _)
  | hunit | hvar _ => simp
  | hmu _ _ ih => simp [ih]

/-- Permutations compose contravariantly on `PriorityType`. -/
theorem perm_mul [DecidableEq RecVar] (π₁ π₂ : Equiv.Perm RecVar)
    (A : PriorityType Label RecVar) : A.perm (π₁ * π₂) = (A.perm π₂).perm π₁ := by
  induction A using recOn_strong with
  | htensor _ _ _ ihA ihB | hparr _ _ _ ihA ihB => simp [ihA, ihB]
  | hselect _ bs ih | hbranch _ bs ih =>
    simp only [perm_select, perm_branch, List.map_map]
    congr 1
    exact List.map_congr_left fun p hp ↦ Prod.ext rfl (ih p hp)
  | hunit | hvar _ => simp [Equiv.Perm.mul_apply]
  | hmu _ _ ih => simp [ih, Equiv.Perm.mul_apply]

/-- Permuting recursion variables preserves structural size. -/
@[simp] theorem size_perm [DecidableEq RecVar] (π : Equiv.Perm RecVar)
    (A : PriorityType Label RecVar) : (A.perm π).size = A.size := by
  induction A using recOn_strong with
  | htensor _ _ _ ihA ihB | hparr _ _ _ ihA ihB => simp [ihA, ihB]
  | hselect _ bs ih | hbranch _ bs ih =>
    simp only [perm_select, perm_branch, size_select, size_branch]
    rw [foldr_map_prod_snd (perm π) size (· + ·) 0 bs ih]
  | hunit | hvar _ => simp
  | hmu _ _ ih => simp [ih]

/-- Permuting recursion variables maps `π` over `frv`. -/
theorem frv_perm [DecidableEq RecVar] (π : Equiv.Perm RecVar) (A : PriorityType Label RecVar) :
    (A.perm π).frv = A.frv.image π := by
  induction A using recOn_strong with
  | htensor _ _ _ ihA ihB | hparr _ _ _ ihA ihB => simp [ihA, ihB, Finset.image_union]
  | hselect _ bs ih | hbranch _ bs ih =>
    simp only [perm_select, perm_branch, frv_select, frv_branch]
    induction bs with
    | nil => simp
    | cons p ps ihps =>
      simp only [List.map_cons, List.foldr_cons, Prod.map_snd, Finset.image_union]
      rw [ih p (by simp), ihps fun q hq ↦ ih q (by simp [hq])]
  | hunit => simp
  | hvar _ => simp
  | hmu X B ih =>
    simp only [perm_mu, frv_mu, ih]
    ext z
    simp only [Finset.mem_erase, Finset.mem_image]
    constructor
    · rintro ⟨hne, a, ha, rfl⟩
      exact ⟨a, ⟨fun h ↦ hne (congrArg π h), ha⟩, rfl⟩
    · rintro ⟨a, ⟨hne, ha⟩, rfl⟩
      exact ⟨π.injective.ne hne, a, ha, rfl⟩

/-- Variable permutation commutes with duality. -/
theorem perm_dual [DecidableEq RecVar] (π : Equiv.Perm RecVar) (A : PriorityType Label RecVar) :
    (A.perm π).dual = A.dual.perm π := by
  induction A using recOn_strong with
  | htensor _ _ _ ihA ihB | hparr _ _ _ ihA ihB => simp [ihA, ihB]
  | hselect _ bs ih | hbranch _ bs ih =>
    simp only [perm_select, perm_branch, dual_branch, dual_select, List.map_map]
    congr 1
    exact List.map_congr_left fun p hp ↦ Prod.ext rfl (ih p hp)
  | hunit | hvar _ => simp
  | hmu _ _ ih => simp [ih]

end Perm

section SubstAndUnfold

private lemma choose_fresh_congr [Infinite RecVar] {s₁ s₂ : Finset RecVar} (h : s₁ = s₂) :
    Classical.choose (Infinite.exists_notMem_finset s₁) =
      Classical.choose (Infinite.exists_notMem_finset s₂) := by
  subst h; rfl

variable [DecidableEq RecVar] [Infinite RecVar]

/-- Capture-avoiding substitution `A.subst X B` replacing free occurrences of `X` in `A` by `B`,
renaming `mu`-binders outside `{X} ∪ B.frv ∪ C.frv` whenever capture would occur. -/
noncomputable def subst (A : PriorityType Label RecVar) (X : RecVar)
    (B : PriorityType Label RecVar) : PriorityType Label RecVar :=
  match A with
  | .tensor o A₁ A₂ => .tensor o (A₁.subst X B) (A₂.subst X B)
  | .parr o A₁ A₂ => .parr o (A₁.subst X B) (A₂.subst X B)
  | .select o bs => .select o (bs.attach.map fun p ↦ (p.1.1, p.1.2.subst X B))
  | .branch o bs => .branch o (bs.attach.map fun p ↦ (p.1.1, p.1.2.subst X B))
  | .unit => .unit
  | .mu Y C =>
    if Y = X then .mu Y C
    else if Y ∈ B.frv then
      let Z := Classical.choose (Infinite.exists_notMem_finset ({X} ∪ B.frv ∪ C.frv))
      .mu Z ((C.perm (Equiv.swap Y Z)).subst X B)
    else .mu Y (C.subst X B)
  | .var Y => if Y = X then B else .var Y
termination_by A.size
decreasing_by
  all_goals simp_wf
  all_goals
    first
    | omega
    | (have := size_le_foldr_of_mem p.2; omega)

private lemma attach_map_snd_subst (X : RecVar) (B : PriorityType Label RecVar)
    (bs : List (Label × PriorityType Label RecVar)) :
    (bs.attach.map fun p ↦ (p.1.1, p.1.2.subst X B)) =
      bs.map (Prod.map id fun C ↦ C.subst X B) := by
  induction bs with
  | nil => rfl
  | cons b bs ih => rcases b with ⟨_, _⟩; simp [List.attach_cons, Function.comp_def, ih]

@[simp] lemma subst_unit (X : RecVar) (B : PriorityType Label RecVar) :
    (unit : PriorityType Label RecVar).subst X B = unit := by rw [subst]

@[simp] lemma subst_var_self (X : RecVar) (B : PriorityType Label RecVar) :
    (var X : PriorityType Label RecVar).subst X B = B := by rw [subst]; simp

@[simp] lemma subst_var_ne {X Y : RecVar} (h : Y ≠ X) (B : PriorityType Label RecVar) :
    (var Y : PriorityType Label RecVar).subst X B = var Y := by rw [subst]; simp [h]

@[simp] lemma subst_tensor (X : RecVar) (B : PriorityType Label RecVar) (o : ℕ)
    (A₁ A₂ : PriorityType Label RecVar) :
    (tensor o A₁ A₂).subst X B = tensor o (A₁.subst X B) (A₂.subst X B) := by rw [subst]

@[simp] lemma subst_parr (X : RecVar) (B : PriorityType Label RecVar) (o : ℕ)
    (A₁ A₂ : PriorityType Label RecVar) :
    (parr o A₁ A₂).subst X B = parr o (A₁.subst X B) (A₂.subst X B) := by rw [subst]

@[simp] lemma subst_select (X : RecVar) (B : PriorityType Label RecVar) (o : ℕ)
    (bs : List (Label × PriorityType Label RecVar)) :
    (select o bs).subst X B = select o (bs.map (Prod.map id fun C ↦ C.subst X B)) := by
  rw [subst, attach_map_snd_subst]

@[simp] lemma subst_branch (X : RecVar) (B : PriorityType Label RecVar) (o : ℕ)
    (bs : List (Label × PriorityType Label RecVar)) :
    (branch o bs).subst X B = branch o (bs.map (Prod.map id fun C ↦ C.subst X B)) := by
  rw [subst, attach_map_snd_subst]

@[simp] lemma subst_mu_self (X : RecVar) (B C : PriorityType Label RecVar) :
    (mu X C).subst X B = mu X C := by rw [subst]; simp

@[simp] lemma subst_mu_of_ne_notMem {X Y : RecVar} (hYX : Y ≠ X) {B C : PriorityType Label RecVar}
    (hmem : Y ∉ B.frv) : (mu Y C).subst X B = mu Y (C.subst X B) := by
  rw [subst]; simp [hYX, hmem]

lemma subst_mu_of_ne_mem {X Y : RecVar} (hYX : Y ≠ X) {B C : PriorityType Label RecVar}
    (hmem : Y ∈ B.frv) :
    (mu Y C).subst X B =
      let Z := Classical.choose (Infinite.exists_notMem_finset ({X} ∪ B.frv ∪ C.frv))
      mu Z ((C.perm (Equiv.swap Y Z)).subst X B) := by
  rw [subst]; simp [hYX, hmem]

/-- Definitional unfolding of `PriorityType.subst`. -/
theorem subst_def (A : PriorityType Label RecVar) (X : RecVar) (B : PriorityType Label RecVar) :
    A.subst X B = match A with
      | .tensor o A₁ A₂ => .tensor o (A₁.subst X B) (A₂.subst X B)
      | .parr o A₁ A₂ => .parr o (A₁.subst X B) (A₂.subst X B)
      | .select o bs => .select o (bs.map (Prod.map id fun C ↦ C.subst X B))
      | .branch o bs => .branch o (bs.map (Prod.map id fun C ↦ C.subst X B))
      | .unit => .unit
      | .mu Y C =>
        if Y = X then .mu Y C
        else if Y ∈ B.frv then
          let Z := Classical.choose (Infinite.exists_notMem_finset ({X} ∪ B.frv ∪ C.frv))
          .mu Z ((C.perm (Equiv.swap Y Z)).subst X B)
        else .mu Y (C.subst X B)
      | .var Y => if Y = X then B else .var Y := by
  cases A with
  | var Y => by_cases h : Y = X <;> simp [h]
  | mu Y C =>
    by_cases h1 : Y = X
    · simp [h1]
    · by_cases h2 : Y ∈ B.frv
      · simp [h1, h2, subst_mu_of_ne_mem]
      · simp [h1, h2]
  | _ => simp

private lemma subst_dual_aux (n : ℕ) :
    ∀ A : PriorityType Label RecVar, A.size ≤ n → ∀ (X : RecVar) (B : PriorityType Label RecVar),
      A.dual.subst X B.dual = (A.subst X B).dual := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro A hsz X B
    cases A with
    | unit => simp
    | var Y => by_cases h : Y = X <;> simp [h]
    | tensor o A₁ A₂ =>
      simp only [size_tensor] at hsz
      simp [ih A₁.size (by omega) A₁ le_rfl, ih A₂.size (by omega) A₂ le_rfl]
    | parr o A₁ A₂ =>
      simp only [size_parr] at hsz
      simp [ih A₁.size (by omega) A₁ le_rfl, ih A₂.size (by omega) A₂ le_rfl]
    | select o bs =>
      simp only [dual_select, subst_branch, subst_select, List.map_map]
      congr 1
      refine List.map_congr_left fun p hp ↦ Prod.ext rfl ?_
      exact ih p.2.size (lt_of_lt_of_le (size_lt_select_of_mem hp) hsz) p.2 le_rfl X B
    | branch o bs =>
      simp only [dual_branch, subst_select, subst_branch, List.map_map]
      congr 1
      refine List.map_congr_left fun p hp ↦ Prod.ext rfl ?_
      exact ih p.2.size (lt_of_lt_of_le (size_lt_branch_of_mem hp) hsz) p.2 le_rfl X B
    | mu Y C =>
      simp only [size_mu] at hsz
      by_cases hYX : Y = X
      · subst hYX; simp
      · by_cases hmem : Y ∈ B.frv
        · have hmem' : Y ∈ B.dual.frv := by simpa using hmem
          simp only [dual_mu, subst_mu_of_ne_mem hYX hmem', subst_mu_of_ne_mem hYX hmem]
          have hfin :
              ({X} ∪ B.dual.frv ∪ C.dual.frv : Finset RecVar) = {X} ∪ B.frv ∪ C.frv := by
            simp
          rw [choose_fresh_congr hfin, ← perm_dual]
          set Z := Classical.choose (Infinite.exists_notMem_finset ({X} ∪ B.frv ∪ C.frv))
          have hsz' : (C.perm (Equiv.swap Y Z)).size < n := by simp [size_perm]; omega
          rw [ih _ hsz' _ le_rfl X B]
        · have hmem' : Y ∉ B.dual.frv := by simpa using hmem
          simp only [dual_mu, subst_mu_of_ne_notMem hYX hmem', subst_mu_of_ne_notMem hYX hmem]
          rw [ih C.size (by omega) C le_rfl X B]

/-- Capture-avoiding substitution commutes with duality. -/
theorem subst_dual (X : RecVar) (B A : PriorityType Label RecVar) :
    A.dual.subst X B.dual = (A.subst X B).dual :=
  subst_dual_aux A.size A le_rfl X B

/-- Unfold a recursive type body `A` bound at `X` with priority lift `t`:
`A.subst X (.mu X (A.lift t))`. -/
noncomputable def unfold (t : ℕ) (X : RecVar) (A : PriorityType Label RecVar) :
    PriorityType Label RecVar :=
  A.subst X (.mu X (A.lift t))

/-- Definitional unfolding of `PriorityType.unfold`. -/
theorem unfold_def (t : ℕ) (X : RecVar) (A : PriorityType Label RecVar) :
    unfold t X A = A.subst X (.mu X (A.lift t)) := by rw [unfold]

/-- Recursive unfolding commutes with duality. -/
theorem unfold_dual (t : ℕ) (X : RecVar) (A : PriorityType Label RecVar) :
    (unfold t X A).dual = unfold t X A.dual := by
  rw [unfold_def, unfold_def, ← subst_dual, dual_mu, lift_dual]

end SubstAndUnfold

end PriorityType

/-- Linear typing context mapping channel names to priority-annotated session types. -/
abbrev LinCtx (Name : Type u) (Label : Type v) (RecVar : Type w) : Type max u v w :=
  Finmap (fun _ : Name => PriorityType Label RecVar)

/-- Recursive environment mapping recursion variables to parameter lists of session types. -/
abbrev RecCtx (Label : Type v) (RecVar : Type w) : Type max v w :=
  Finmap (fun _ : RecVar => List (PriorityType Label RecVar))

section Contexts

variable {Name : Type u} {Label : Type v} {RecVar : Type w}

private lemma keys_map_entries {Name : Type u} {Label : Type v} {RecVar : Type w}
    (f : PriorityType Label RecVar → PriorityType Label RecVar)
    (entries : List (Sigma fun _ : Name ↦ PriorityType Label RecVar)) :
    (entries.map (Sigma.map id (fun _ ↦ f) :
      Sigma (fun _ : Name ↦ PriorityType Label RecVar) →
        Sigma (fun _ : Name ↦ PriorityType Label RecVar))).keys = entries.keys := by
  simp only [List.keys, List.map_map]
  exact List.map_congr_left fun p _ ↦ by rcases p with ⟨_, _⟩; rfl

/-- Apply a transformation `f` pointwise to every session type bound in a linear context `Γ`. -/
def mapLinCtx (f : PriorityType Label RecVar → PriorityType Label RecVar)
    (Γ : LinCtx Name Label RecVar) : LinCtx Name Label RecVar :=
  Γ.liftOn
    (fun s ↦ AList.toFinmap
      ⟨s.entries.map (Sigma.map id fun _ ↦ f), by
        rw [List.NodupKeys, keys_map_entries]; exact s.nodupKeys⟩)
    (fun _ _ p ↦ AList.toFinmap_eq.2 (p.map _))

/-- Definitional unfolding of `SessionType.mapLinCtx`. -/
theorem mapLinCtx_def (f : PriorityType Label RecVar → PriorityType Label RecVar)
    (Γ : LinCtx Name Label RecVar) :
    mapLinCtx f Γ =
      Γ.liftOn
        (fun s ↦ AList.toFinmap
          ⟨s.entries.map (Sigma.map id fun _ ↦ f), by
            rw [List.NodupKeys, keys_map_entries]; exact s.nodupKeys⟩)
        (fun _ _ p ↦ AList.toFinmap_eq.2 (p.map _)) := by rw [mapLinCtx]

private lemma dlookup_map_entries {Name : Type u} {Label : Type v} {RecVar : Type w}
    [DecidableEq Name] (f : PriorityType Label RecVar → PriorityType Label RecVar)
    (entries : List (Sigma fun _ : Name ↦ PriorityType Label RecVar)) (x : Name) :
    List.dlookup x
      (entries.map (Sigma.map id (fun _ ↦ f) :
        Sigma (fun _ : Name ↦ PriorityType Label RecVar) →
          Sigma (fun _ : Name ↦ PriorityType Label RecVar))) =
      (List.dlookup x entries).map f := by
  induction entries with
  | nil => rfl
  | cons e es ih =>
    rcases e with ⟨k, v⟩
    simp only [List.map_cons, Sigma.map_mk, id_eq, List.dlookup]
    split_ifs with h
    · subst h; rfl
    · exact ih

@[simp] theorem lookup_mapLinCtx [DecidableEq Name]
    (f : PriorityType Label RecVar → PriorityType Label RecVar) (Γ : LinCtx Name Label RecVar)
    (x : Name) : (mapLinCtx f Γ).lookup x = (Γ.lookup x).map f := by
  induction Γ using Finmap.induction_on with
  | H s =>
    simp only [mapLinCtx, Finmap.liftOn_toFinmap, Finmap.lookup_toFinmap]
    exact dlookup_map_entries f s.entries x

@[simp] theorem mem_mapLinCtx
    {f : PriorityType Label RecVar → PriorityType Label RecVar}
    {Γ : LinCtx Name Label RecVar} {x : Name} : x ∈ mapLinCtx f Γ ↔ x ∈ Γ := by
  classical
  have h₁ : x ∈ mapLinCtx f Γ ↔ (mapLinCtx f Γ).lookup x ≠ none := by
    rw [ne_eq, Finmap.lookup_eq_none, not_not]
  have h₂ : x ∈ Γ ↔ Γ.lookup x ≠ none := by
    rw [ne_eq, Finmap.lookup_eq_none, not_not]
  rw [h₁, h₂, lookup_mapLinCtx]
  cases Γ.lookup x <;> simp

@[simp] theorem keys_mapLinCtx
    (f : PriorityType Label RecVar → PriorityType Label RecVar) (Γ : LinCtx Name Label RecVar) :
    (mapLinCtx f Γ).keys = Γ.keys := by
  classical
  ext x
  simp only [Finmap.mem_keys, mem_mapLinCtx]

@[simp] theorem mapLinCtx_empty
    (f : PriorityType Label RecVar → PriorityType Label RecVar) :
    mapLinCtx f (∅ : LinCtx Name Label RecVar) = ∅ := by
  classical
  exact Finmap.ext_lookup fun x ↦ by simp

@[simp] theorem mapLinCtx_singleton
    (f : PriorityType Label RecVar → PriorityType Label RecVar) (x : Name)
    (A : PriorityType Label RecVar) :
    mapLinCtx f (Finmap.singleton x A) = Finmap.singleton x (f A) := by
  classical
  exact Finmap.ext_lookup fun y ↦ by
    by_cases h : y = x <;> [subst h; skip] <;> simp [Finmap.lookup_eq_none.mpr, *]

@[simp] theorem mapLinCtx_insert [DecidableEq Name]
    (f : PriorityType Label RecVar → PriorityType Label RecVar) (x : Name)
    (A : PriorityType Label RecVar) (Γ : LinCtx Name Label RecVar) :
    mapLinCtx f (Γ.insert x A) = (mapLinCtx f Γ).insert x (f A) :=
  Finmap.ext_lookup fun y ↦ by by_cases h : y = x <;> [subst h; skip] <;> simp [*]

@[simp] theorem mapLinCtx_union [DecidableEq Name]
    (f : PriorityType Label RecVar → PriorityType Label RecVar)
    (Γ₁ Γ₂ : LinCtx Name Label RecVar) :
    mapLinCtx f (Γ₁ ∪ Γ₂) = mapLinCtx f Γ₁ ∪ mapLinCtx f Γ₂ :=
  Finmap.ext_lookup fun y ↦ by by_cases h : y ∈ Γ₁ <;> simp [h]

@[simp] theorem disjoint_mapLinCtx_iff
    (f g : PriorityType Label RecVar → PriorityType Label RecVar)
    (Γ₁ Γ₂ : LinCtx Name Label RecVar) :
    (mapLinCtx f Γ₁).Disjoint (mapLinCtx g Γ₂) ↔ Γ₁.Disjoint Γ₂ := by
  classical
  simp [Finmap.Disjoint]

/-- Pointwise dual of a linear typing context. -/
def dualEnv (Γ : LinCtx Name Label RecVar) : LinCtx Name Label RecVar :=
  mapLinCtx PriorityType.dual Γ

theorem dualEnv_def (Γ : LinCtx Name Label RecVar) :
    dualEnv Γ = mapLinCtx PriorityType.dual Γ := by rw [dualEnv]

@[simp] theorem keys_dualEnv (Γ : LinCtx Name Label RecVar) :
    (dualEnv Γ).keys = Γ.keys := by rw [dualEnv_def, keys_mapLinCtx]

@[simp] theorem lookup_dualEnv [DecidableEq Name] (Γ : LinCtx Name Label RecVar) (x : Name) :
    (dualEnv Γ).lookup x = (Γ.lookup x).map PriorityType.dual := by
  rw [dualEnv_def, lookup_mapLinCtx]

@[simp] theorem dualEnv_empty :
    dualEnv (∅ : LinCtx Name Label RecVar) = ∅ := by rw [dualEnv_def, mapLinCtx_empty]

@[simp] theorem dualEnv_singleton (x : Name) (A : PriorityType Label RecVar) :
    dualEnv (Finmap.singleton x A) = Finmap.singleton x A.dual := by
  rw [dualEnv_def, mapLinCtx_singleton]

@[simp] theorem dualEnv_insert [DecidableEq Name] (x : Name) (A : PriorityType Label RecVar)
    (Γ : LinCtx Name Label RecVar) : dualEnv (Γ.insert x A) = (dualEnv Γ).insert x A.dual := by
  rw [dualEnv_def, mapLinCtx_insert, dualEnv_def]

@[simp] theorem dualEnv_union [DecidableEq Name] (Γ₁ Γ₂ : LinCtx Name Label RecVar) :
    dualEnv (Γ₁ ∪ Γ₂) = dualEnv Γ₁ ∪ dualEnv Γ₂ := by
  simp only [dualEnv_def, mapLinCtx_union]

@[simp] theorem dualEnv_dualEnv (Γ : LinCtx Name Label RecVar) :
    dualEnv (dualEnv Γ) = Γ := by
  classical
  exact Finmap.ext_lookup fun x ↦ by cases h : Γ.lookup x <;> simp [h]

/-- Pointwise priority lift of a linear typing context by `t : ℕ`. -/
def liftEnv (t : ℕ) (Γ : LinCtx Name Label RecVar) :
    LinCtx Name Label RecVar :=
  mapLinCtx (PriorityType.lift t) Γ

theorem liftEnv_def (t : ℕ) (Γ : LinCtx Name Label RecVar) :
    liftEnv t Γ = mapLinCtx (PriorityType.lift t) Γ := by rw [liftEnv]

@[simp] theorem keys_liftEnv (t : ℕ) (Γ : LinCtx Name Label RecVar) :
    (liftEnv t Γ).keys = Γ.keys := by rw [liftEnv_def, keys_mapLinCtx]

@[simp] theorem lookup_liftEnv [DecidableEq Name] (t : ℕ) (Γ : LinCtx Name Label RecVar)
    (x : Name) : (liftEnv t Γ).lookup x = (Γ.lookup x).map (PriorityType.lift t) := by
  rw [liftEnv_def, lookup_mapLinCtx]

@[simp] theorem liftEnv_empty (t : ℕ) :
    liftEnv t (∅ : LinCtx Name Label RecVar) = ∅ := by rw [liftEnv_def, mapLinCtx_empty]

@[simp] theorem liftEnv_singleton (t : ℕ) (x : Name) (A : PriorityType Label RecVar) :
    liftEnv t (Finmap.singleton x A) = Finmap.singleton x (A.lift t) := by
  rw [liftEnv_def, mapLinCtx_singleton]

@[simp] theorem liftEnv_insert [DecidableEq Name] (t : ℕ) (x : Name)
    (A : PriorityType Label RecVar) (Γ : LinCtx Name Label RecVar) :
    liftEnv t (Γ.insert x A) = (liftEnv t Γ).insert x (A.lift t) := by
  rw [liftEnv_def, mapLinCtx_insert, liftEnv_def]

@[simp] theorem liftEnv_union [DecidableEq Name] (t : ℕ) (Γ₁ Γ₂ : LinCtx Name Label RecVar) :
    liftEnv t (Γ₁ ∪ Γ₂) = liftEnv t Γ₁ ∪ liftEnv t Γ₂ := by
  simp only [liftEnv_def, mapLinCtx_union]

@[simp] theorem liftEnv_zero (Γ : LinCtx Name Label RecVar) :
    liftEnv 0 Γ = Γ := by
  classical
  exact Finmap.ext_lookup fun x ↦ by cases h : Γ.lookup x <;> simp [h]

/-- Minimum head action priority across all types in a linear context `Γ`, returning `⊤` when `Γ`
is empty. -/
noncomputable def prEnv [DecidableEq Name] (Γ : LinCtx Name Label RecVar) : ℕ∞ :=
  Γ.keys.inf fun x ↦ (Γ.lookup x).elim ⊤ PriorityType.pr

theorem prEnv_def [DecidableEq Name] (Γ : LinCtx Name Label RecVar) :
    prEnv Γ = Γ.keys.inf fun x ↦ (Γ.lookup x).elim ⊤ PriorityType.pr := by rw [prEnv]

@[simp] theorem prEnv_empty [DecidableEq Name] :
    prEnv (∅ : LinCtx Name Label RecVar) = ⊤ := by simp [prEnv_def]

@[simp] theorem prEnv_singleton [DecidableEq Name] (x : Name) (A : PriorityType Label RecVar) :
    prEnv (Finmap.singleton x A) = A.pr := by simp [prEnv_def]

@[simp] theorem prEnv_insert [DecidableEq Name] (x : Name) (A : PriorityType Label RecVar)
    (Γ : LinCtx Name Label RecVar) : prEnv (Γ.insert x A) = A.pr ⊓ prEnv (Γ.erase x) := by
  rw [prEnv_def, prEnv_def]
  have hkeys : (Γ.insert x A).keys = insert x (Γ.erase x).keys := by
    ext y; by_cases h : y = x <;> simp [Finmap.mem_keys, h]
  rw [hkeys, Finset.inf_insert]
  congr 1
  · simp
  · refine Finset.inf_congr rfl fun y hy ↦ ?_
    have hyx : y ≠ x := (Finmap.mem_erase.mp (Finmap.mem_keys.mp hy)).1
    simp [hyx]

theorem prEnv_insert_of_notMem [DecidableEq Name] {Γ : LinCtx Name Label RecVar} {x : Name}
    (hx : x ∉ Γ) (A : PriorityType Label RecVar) :
    prEnv (Γ.insert x A) = A.pr ⊓ prEnv Γ := by
  rw [prEnv_insert]
  have her : Γ.erase x = Γ := Finmap.ext_lookup fun y ↦ by
    by_cases h : y = x
    · subst h; rw [Finmap.lookup_erase, Finmap.lookup_eq_none.mpr hx]
    · exact Finmap.lookup_erase_ne h
  rw [her]

theorem prEnv_union [DecidableEq Name] {Γ₁ Γ₂ : LinCtx Name Label RecVar}
    (hdisj : Γ₁.Disjoint Γ₂) : prEnv (Γ₁ ∪ Γ₂) = prEnv Γ₁ ⊓ prEnv Γ₂ := by
  rw [prEnv_def, prEnv_def, prEnv_def, Finmap.keys_union, Finset.inf_union]
  congr 1
  · refine Finset.inf_congr rfl fun y hy ↦ by rw [Finmap.mem_keys] at hy; simp [hy]
  · refine Finset.inf_congr rfl fun y hy ↦ ?_
    rw [Finmap.mem_keys] at hy
    have hy1 : y ∉ Γ₁ := fun h ↦ hdisj y h hy
    simp [hy1]

@[simp] theorem prEnv_dualEnv [DecidableEq Name] (Γ : LinCtx Name Label RecVar) :
    prEnv (dualEnv Γ) = prEnv Γ := by
  rw [prEnv_def, prEnv_def, keys_dualEnv]
  refine Finset.inf_congr rfl fun y _ ↦ ?_
  cases h : Γ.lookup y <;> simp [h]

/-- Construct a linear context from parallel lists of names and session types. -/
def ctxOfZip [DecidableEq Name] (zs : List Name) (As : List (PriorityType Label RecVar)) :
    LinCtx Name Label RecVar :=
  ((zs.zip As).map fun p ↦ ⟨p.1, p.2⟩).toFinmap

theorem ctxOfZip_def [DecidableEq Name] (zs : List Name) (As : List (PriorityType Label RecVar)) :
    ctxOfZip zs As = ((zs.zip As).map fun p ↦ ⟨p.1, p.2⟩).toFinmap := by rw [ctxOfZip]

@[simp] theorem ctxOfZip_nil_left [DecidableEq Name] (As : List (PriorityType Label RecVar)) :
    ctxOfZip ([] : List Name) As = ∅ := by rw [ctxOfZip_def]; rfl

@[simp] theorem ctxOfZip_nil_right [DecidableEq Name] (zs : List Name) :
    ctxOfZip zs ([] : List (PriorityType Label RecVar)) = ∅ := by simp [ctxOfZip_def]

@[simp] theorem ctxOfZip_cons [DecidableEq Name] (z : Name) (zs : List Name)
    (A : PriorityType Label RecVar) (As : List (PriorityType Label RecVar)) :
    ctxOfZip (z :: zs) (A :: As) = (ctxOfZip zs As).insert z A := by rw [ctxOfZip_def]; rfl

theorem notMem_ctxOfZip_of_notMem [DecidableEq Name] {z : Name} {zs : List Name} (hz : z ∉ zs)
    (As : List (PriorityType Label RecVar)) : z ∉ ctxOfZip zs As := by
  rw [ctxOfZip_def, Finmap.mem_list_toFinmap]
  rintro ⟨A, hmem⟩
  simp only [List.mem_map] at hmem
  rcases hmem with ⟨⟨k, v⟩, hzip, heq⟩
  cases heq
  exact hz (List.of_mem_zip hzip).1

theorem prEnv_ctxOfZip_cons_of_nodup [DecidableEq Name] {z : Name} {zs : List Name}
    (hnd : (z :: zs).Nodup) (A : PriorityType Label RecVar)
    (As : List (PriorityType Label RecVar)) :
    prEnv (ctxOfZip (z :: zs) (A :: As)) = A.pr ⊓ prEnv (ctxOfZip zs As) := by
  rw [ctxOfZip_cons]
  exact prEnv_insert_of_notMem (notMem_ctxOfZip_of_notMem (List.nodup_cons.mp hnd).1 As) A

/-- Maximum `topPriority` over a list of priority-annotated session types. -/
def topPriorityList (As : List (PriorityType Label RecVar)) : ℕ :=
  As.foldl (fun acc A ↦ max acc A.topPriority) 0

theorem topPriorityList_def (As : List (PriorityType Label RecVar)) :
    topPriorityList As = As.foldl (fun acc A ↦ max acc A.topPriority) 0 := by rw [topPriorityList]

@[simp] theorem topPriorityList_nil :
    topPriorityList ([] : List (PriorityType Label RecVar)) = 0 := by rw [topPriorityList_def]; rfl

private lemma foldl_max_topPriority (As : List (PriorityType Label RecVar)) (init : ℕ) :
    As.foldl (fun acc A ↦ max acc A.topPriority) init = max init (topPriorityList As) := by
  induction As generalizing init with
  | nil => simp [topPriorityList_def]
  | cons A As ih =>
    simp only [topPriorityList_def, List.foldl_cons] at ih ⊢
    rw [ih, ih (max 0 A.topPriority), Nat.zero_max, Nat.max_assoc]

@[simp] theorem topPriorityList_cons (A : PriorityType Label RecVar)
    (As : List (PriorityType Label RecVar)) :
    topPriorityList (A :: As) = max A.topPriority (topPriorityList As) := by
  rw [topPriorityList_def, List.foldl_cons, Nat.zero_max, foldl_max_topPriority]

@[simp] theorem topPriorityList_map_dual (As : List (PriorityType Label RecVar)) :
    topPriorityList (As.map PriorityType.dual) = topPriorityList As := by
  induction As with
  | nil => rfl
  | cons A As ih => simp [ih]

end Contexts

section NonVacuity

variable {Label : Type v} {RecVar : Type w}

/-- Non-vacuity witness: there exists a nontrivial contractive session type distinct from `unit`
and from its dual. -/
theorem exists_priorityType_nontrivial [DecidableEq RecVar] :
    ∃ A : PriorityType Label RecVar, A.IsContractive ∧ A ≠ .unit ∧ A.dual ≠ A := by
  refine ⟨.tensor 0 .unit .unit, by simp, ?_, ?_⟩ <;> intro h <;> cases h

/-- Non-vacuity witness: when `RecVar` is nonempty, there exists a nontrivial contractive
recursive `mu`-type. -/
theorem exists_isContractive_mu [DecidableEq RecVar] [Nonempty RecVar] :
    ∃ (X : RecVar) (B : PriorityType Label RecVar),
      (PriorityType.mu X B).IsContractive ∧ X ∈ B.frv := by
  let X : RecVar := Classical.arbitrary RecVar
  exact ⟨X, .tensor 1 .unit (.var X), by simp⟩

/-- Negative witness: an unguarded recursive type `mu X (var X)` fails `IsContractive`. -/
theorem exists_not_isContractive [DecidableEq RecVar] [Nonempty RecVar] :
    ∃ A : PriorityType Label RecVar, ¬ A.IsContractive := by
  let X : RecVar := Classical.arbitrary RecVar
  exact ⟨.mu X (.var X), by simp⟩

/-- Negative witness: a non-tail recursive type `mu X (tensor 0 (var X) unit)` fails
`IsContractive` even though `X` is guarded. -/
theorem exists_not_isContractive_nonTail [DecidableEq RecVar] [Nonempty RecVar] :
    ∃ A : PriorityType Label RecVar, ¬ A.IsContractive := by
  let X : RecVar := Classical.arbitrary RecVar
  exact ⟨.mu X (.tensor 0 (.var X) .unit), by simp⟩

end NonVacuity

end SessionType
