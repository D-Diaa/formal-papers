module

public import Mathlib.Data.Finset.Insert
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.Defs.PartialOrder

import Mathlib.Data.Finset.Max

/-!
# Syntax, Fragments, Substitution, and Contexts for Idealized Parallel Algol

This module defines the syntax, type system vocabulary, language fragments, ground values,
de Bruijn renaming and parallel substitution, syntactic sugar, and variable-capturing program
contexts for Idealized Parallel Algol ($\mathsf{IA}_{\parallel}$) and its three standard fragments
$\mathsf{PCF}$, $\mathsf{PCF}_{\parallel}$, and Idealized Algol ($\mathsf{IA}$).

## Main declarations

- `IdealizedParallelAlgol.Fragment`: the four language fragments (`pcf`, `pcfPar`, `ia`, `ipa`)
  with their feature flags and inclusion partial order.
- `IdealizedParallelAlgol.GroundTy`, `IdealizedParallelAlgol.LocTy`, `IdealizedParallelAlgol.Ty`:
  ground types, store-location types, and full simple types with fragment membership.
- `IdealizedParallelAlgol.Term`, `IdealizedParallelAlgol.Value`: de Bruijn terms with explicit
  runtime memory locations, ground values, location sets, renaming, and parallel substitution.
- `IdealizedParallelAlgol.Term.InFragment`, `IdealizedParallelAlgol.Term.InRuntimeFragment`:
  surface and runtime fragment membership predicates.
- `IdealizedParallelAlgol.Term.bot`, `IdealizedParallelAlgol.Term.iteRef`,
  `IdealizedParallelAlgol.Term.eqUnit`, `IdealizedParallelAlgol.Term.eqBool`,
  `IdealizedParallelAlgol.Term.eqNat`, `IdealizedParallelAlgol.Term.eqGround`,
  `IdealizedParallelAlgol.Term.caseOf`, `IdealizedParallelAlgol.Term.par`,
  `IdealizedParallelAlgol.Term.pletViaState`: derived syntactic sugar.
- `IdealizedParallelAlgol.TermCtx`: variable-capturing program contexts with hole plugging and
  composition.
-/

namespace IdealizedParallelAlgol

public section

/-! ### Language fragments -/

/-- The four language fragments forming the interference/parallelism semantic square:
pure sequential `pcf`, pure parallel `pcfPar`, sequential stateful `ia`, and concurrent stateful
`ipa`. -/
inductive Fragment : Type
  | pcf
  | pcfPar
  | ia
  | ipa
  deriving DecidableEq, Repr

namespace Fragment

/-- Whether a fragment includes interference (mutable references and semaphores). -/
@[expose] def hasInterference : Fragment → Bool
  | .pcf => false
  | .pcfPar => false
  | .ia => true
  | .ipa => true

/-- Whether a fragment includes parallelism (parallel `let`). -/
@[expose] def hasParallelism : Fragment → Bool
  | .pcf => false
  | .pcfPar => true
  | .ia => false
  | .ipa => true

@[simp] lemma hasInterference_pcf : hasInterference .pcf = false := rfl

@[simp] lemma hasInterference_pcfPar : hasInterference .pcfPar = false := rfl

@[simp] lemma hasInterference_ia : hasInterference .ia = true := rfl

@[simp] lemma hasInterference_ipa : hasInterference .ipa = true := rfl

@[simp] lemma hasParallelism_pcf : hasParallelism .pcf = false := rfl

@[simp] lemma hasParallelism_pcfPar : hasParallelism .pcfPar = true := rfl

@[simp] lemma hasParallelism_ia : hasParallelism .ia = false := rfl

@[simp] lemma hasParallelism_ipa : hasParallelism .ipa = true := rfl

/-- Fragment inclusion order: `L₁ ≤ L₂` iff every feature of `L₁` is present in `L₂`. -/
instance instLE : LE Fragment where
  le L₁ L₂ := (L₁.hasInterference = true → L₂.hasInterference = true) ∧
    (L₁.hasParallelism = true → L₂.hasParallelism = true)

/-- Inclusion partial order on the four language fragments. -/
instance instPartialOrder : PartialOrder Fragment where
  le := (· ≤ ·)
  le_refl L := ⟨id, id⟩
  le_trans _ _ _ h₁ h₂ := ⟨h₂.1 ∘ h₁.1, h₂.2 ∘ h₁.2⟩
  le_antisymm L₁ L₂ h₁₂ h₂₁ := by
    cases L₁ <;> cases L₂ <;> simp_all [LE.le]

lemma le_iff (L₁ L₂ : Fragment) :
    L₁ ≤ L₂ ↔ (L₁.hasInterference = true → L₂.hasInterference = true) ∧
      (L₁.hasParallelism = true → L₂.hasParallelism = true) := Iff.rfl

@[simp] lemma pcf_le (L : Fragment) : Fragment.pcf ≤ L := ⟨by simp, by simp⟩

@[simp] lemma le_ipa (L : Fragment) : L ≤ Fragment.ipa := ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩

end Fragment

/-! ### Types -/

/-- Ground types of Idealized Parallel Algol: unit, booleans, and natural numbers. -/
inductive GroundTy : Type
  | unit
  | bool
  | nat
  deriving DecidableEq, Repr

/-- Types of runtime store locations: mutable natural-number references and semaphores. -/
inductive LocTy : Type
  | ref
  | sem
  deriving DecidableEq, Repr

/-- Simple types of Idealized Parallel Algol: ground types, function arrows, references, and
semaphores. -/
inductive Ty : Type
  | unit
  | bool
  | nat
  | arrow (dom cod : Ty)
  | ref
  | sem
  deriving DecidableEq, Repr

/-- Embedding of ground types into full simple types. -/
@[expose] def GroundTy.toTy : GroundTy → Ty
  | .unit => .unit
  | .bool => .bool
  | .nat => .nat

@[simp] lemma GroundTy.toTy_unit : GroundTy.unit.toTy = .unit := rfl

@[simp] lemma GroundTy.toTy_bool : GroundTy.bool.toTy = .bool := rfl

@[simp] lemma GroundTy.toTy_nat : GroundTy.nat.toTy = .nat := rfl

lemma GroundTy.toTy_injective : Function.Injective GroundTy.toTy := by
  intro a b h
  cases a <;> cases b <;> cases h <;> rfl

/-- Embedding of store-location types into full simple types. -/
@[expose] def LocTy.toTy : LocTy → Ty
  | .ref => .ref
  | .sem => .sem

@[simp] lemma LocTy.toTy_ref : LocTy.ref.toTy = .ref := rfl

@[simp] lemma LocTy.toTy_sem : LocTy.sem.toTy = .sem := rfl

lemma LocTy.toTy_injective : Function.Injective LocTy.toTy := by
  intro a b h
  cases a <;> cases b <;> cases h <;> rfl

namespace Ty

/-- Predicate identifying the ground types `unit`, `bool`, and `nat`. -/
@[expose] def IsGround : Ty → Prop
  | .unit => True
  | .bool => True
  | .nat => True
  | .arrow _ _ => False
  | .ref => False
  | .sem => False

/-- Decidability of `Ty.IsGround`. -/
instance instDecidablePredIsGround : DecidablePred IsGround := fun A ↦ by
  cases A <;> simp only [IsGround] <;> infer_instance

@[simp] lemma isGround_unit : IsGround .unit := trivial

@[simp] lemma isGround_bool : IsGround .bool := trivial

@[simp] lemma isGround_nat : IsGround .nat := trivial

@[simp] lemma not_isGround_arrow (A B : Ty) : ¬ IsGround (.arrow A B) := id

@[simp] lemma not_isGround_ref : ¬ IsGround .ref := id

@[simp] lemma not_isGround_sem : ¬ IsGround .sem := id

@[simp] lemma isGround_ofGroundTy (X : GroundTy) : X.toTy.IsGround := by
  cases X <;> trivial

lemma isGround_iff_exists_groundTy {A : Ty} :
    A.IsGround ↔ ∃ X : GroundTy, A = X.toTy := by
  cases A with
  | unit => exact ⟨fun _ ↦ ⟨.unit, rfl⟩, fun _ ↦ trivial⟩
  | bool => exact ⟨fun _ ↦ ⟨.bool, rfl⟩, fun _ ↦ trivial⟩
  | nat => exact ⟨fun _ ↦ ⟨.nat, rfl⟩, fun _ ↦ trivial⟩
  | arrow _ _ => exact ⟨False.elim, fun ⟨X, h⟩ ↦ by cases X <;> cases h⟩
  | ref => exact ⟨False.elim, fun ⟨X, h⟩ ↦ by cases X <;> cases h⟩
  | sem => exact ⟨False.elim, fun ⟨X, h⟩ ↦ by cases X <;> cases h⟩

/-- Whether a type belongs to fragment `L` (references and semaphores require interference). -/
@[expose] def InFragment (L : Fragment) : Ty → Prop
  | .unit => True
  | .bool => True
  | .nat => True
  | .arrow A B => InFragment L A ∧ InFragment L B
  | .ref => L.hasInterference = true
  | .sem => L.hasInterference = true

@[simp] lemma inFragment_unit (L : Fragment) : InFragment L .unit := trivial

@[simp] lemma inFragment_bool (L : Fragment) : InFragment L .bool := trivial

@[simp] lemma inFragment_nat (L : Fragment) : InFragment L .nat := trivial

@[simp] lemma inFragment_arrow (L : Fragment) (A B : Ty) :
    InFragment L (.arrow A B) ↔ InFragment L A ∧ InFragment L B := Iff.rfl

@[simp] lemma inFragment_ref (L : Fragment) :
    InFragment L .ref ↔ L.hasInterference = true := Iff.rfl

@[simp] lemma inFragment_sem (L : Fragment) :
    InFragment L .sem ↔ L.hasInterference = true := Iff.rfl

lemma inFragment_of_isGround (L : Fragment) {A : Ty} (h : A.IsGround) : A.InFragment L := by
  cases A <;> simp_all [IsGround, InFragment]

lemma InFragment.mono {L₁ L₂ : Fragment} (hL : L₁ ≤ L₂) {A : Ty} (hA : A.InFragment L₁) :
    A.InFragment L₂ := by
  induction A with
  | unit | bool | nat => trivial
  | arrow A B ihA ihB => exact ⟨ihA hA.1, ihB hA.2⟩
  | ref => exact hL.1 hA
  | sem => exact hL.1 hA

@[simp] lemma inFragment_ipa (A : Ty) : A.InFragment .ipa := by
  induction A with
  | unit | bool | nat | ref | sem => trivial
  | arrow A B ihA ihB => exact ⟨ihA, ihB⟩

end Ty

/-! ### Terms and ground values -/

/-- De Bruijn abstract syntax for Idealized Parallel Algol with explicit runtime memory locations.
In `plet arg1 arg2 body`, `body` binds two variables: index `0` stands for the first parallel
binding (`arg1`) and index `1` stands for the second parallel binding (`arg2`). -/
inductive Term : Type
  | skip
  | tt
  | ff
  | natLit (n : ℕ)
  | var (i : ℕ)
  | loc (ℓ : ℕ)
  | lam (A : Ty) (body : Term)
  | app (fn arg : Term)
  | seq (fst snd : Term)
  | ite (cond thn els : Term)
  | succ (M : Term)
  | pred (M : Term)
  | iszero (M : Term)
  | letIn (arg body : Term)
  | fix (M : Term)
  | newref (n : ℕ) (body : Term)
  | assign (ref val : Term)
  | deref (ref : Term)
  | newsem (n : ℕ) (body : Term)
  | grab (sem : Term)
  | release (sem : Term)
  | mkvar (write read : Term)
  | mksem (grabTerm relTerm : Term)
  | plet (arg1 arg2 body : Term)
  deriving DecidableEq, Repr

/-- Typed constants (values) of a ground type. -/
inductive Value : GroundTy → Type
  | unit : Value .unit
  | bool (b : Bool) : Value .bool
  | nat (n : ℕ) : Value .nat
  deriving DecidableEq, Repr

/-- Embed a typed ground value into `Term`. -/
@[expose] def Value.toTerm : {X : GroundTy} → Value X → Term
  | .unit, .unit => .skip
  | .bool, .bool true => .tt
  | .bool, .bool false => .ff
  | .nat, .nat n => .natLit n

@[simp] lemma Value.toTerm_unit : Value.unit.toTerm = .skip := rfl

@[simp] lemma Value.toTerm_bool_true : (Value.bool true).toTerm = .tt := rfl

@[simp] lemma Value.toTerm_bool_false : (Value.bool false).toTerm = .ff := rfl

@[simp] lemma Value.toTerm_nat (n : ℕ) : (Value.nat n).toTerm = .natLit n := rfl

namespace Term

/-- Ground-value predicate: `skip`, `tt`, `ff`, and natural-number literals. -/
@[expose] def IsValue : Term → Prop
  | .skip => True
  | .tt => True
  | .ff => True
  | .natLit _ => True
  | _ => False

/-- Decidability of `Term.IsValue`. -/
instance instDecidablePredIsValue : DecidablePred IsValue := fun M ↦ by
  cases M <;> simp only [IsValue] <;> infer_instance

@[simp] lemma isValue_skip : IsValue .skip := trivial

@[simp] lemma isValue_tt : IsValue .tt := trivial

@[simp] lemma isValue_ff : IsValue .ff := trivial

@[simp] lemma isValue_natLit (n : ℕ) : IsValue (.natLit n) := trivial

@[simp] lemma isValue_ofValue {X : GroundTy} (v : Value X) : v.toTerm.IsValue := by
  cases v with
  | unit => trivial
  | bool b => cases b <;> trivial
  | nat n => trivial

lemma isValue_iff_exists_value {M : Term} :
    M.IsValue ↔ ∃ (X : GroundTy) (v : Value X), M = v.toTerm := by
  cases M with
  | skip => exact ⟨fun _ ↦ ⟨.unit, .unit, rfl⟩, fun _ ↦ trivial⟩
  | tt => exact ⟨fun _ ↦ ⟨.bool, .bool true, rfl⟩, fun _ ↦ trivial⟩
  | ff => exact ⟨fun _ ↦ ⟨.bool, .bool false, rfl⟩, fun _ ↦ trivial⟩
  | natLit n => exact ⟨fun _ ↦ ⟨.nat, .nat n, rfl⟩, fun _ ↦ trivial⟩
  | _ =>
    refine ⟨False.elim, fun ⟨X, v, h⟩ ↦ ?_⟩
    cases v with
    | unit => cases h
    | bool b => cases b <;> cases h
    | nat n => cases h

/-- Finite set of runtime memory locations occurring in a term. -/
@[expose] def locs : Term → Finset ℕ
  | .skip | .tt | .ff | .natLit _ | .var _ => ∅
  | .loc ℓ => {ℓ}
  | .lam _ M | .succ M | .pred M | .iszero M | .fix M
  | .newref _ M | .deref M | .newsem _ M | .grab M | .release M => M.locs
  | .app M N | .seq M N | .letIn M N | .assign M N
  | .mkvar M N | .mksem M N => M.locs ∪ N.locs
  | .ite M N₁ N₂ | .plet M N₁ N₂ => M.locs ∪ N₁.locs ∪ N₂.locs

@[simp] lemma locs_skip : locs .skip = ∅ := rfl

@[simp] lemma locs_tt : locs .tt = ∅ := rfl

@[simp] lemma locs_ff : locs .ff = ∅ := rfl

@[simp] lemma locs_natLit (n : ℕ) : locs (.natLit n) = ∅ := rfl

@[simp] lemma locs_var (i : ℕ) : locs (.var i) = ∅ := rfl

@[simp] lemma locs_loc (ℓ : ℕ) : locs (.loc ℓ) = {ℓ} := rfl

@[simp] lemma locs_lam (A : Ty) (M : Term) : locs (.lam A M) = M.locs := rfl

@[simp] lemma locs_app (M N : Term) : locs (.app M N) = M.locs ∪ N.locs := rfl

@[simp] lemma locs_seq (M N : Term) : locs (.seq M N) = M.locs ∪ N.locs := rfl

@[simp] lemma locs_ite (M N₁ N₂ : Term) :
    locs (.ite M N₁ N₂) = M.locs ∪ N₁.locs ∪ N₂.locs := rfl

@[simp] lemma locs_succ (M : Term) : locs (.succ M) = M.locs := rfl

@[simp] lemma locs_pred (M : Term) : locs (.pred M) = M.locs := rfl

@[simp] lemma locs_iszero (M : Term) : locs (.iszero M) = M.locs := rfl

@[simp] lemma locs_letIn (N M : Term) : locs (.letIn N M) = N.locs ∪ M.locs := rfl

@[simp] lemma locs_fix (M : Term) : locs (.fix M) = M.locs := rfl

@[simp] lemma locs_newref (n : ℕ) (M : Term) : locs (.newref n M) = M.locs := rfl

@[simp] lemma locs_assign (M N : Term) : locs (.assign M N) = M.locs ∪ N.locs := rfl

@[simp] lemma locs_deref (M : Term) : locs (.deref M) = M.locs := rfl

@[simp] lemma locs_newsem (n : ℕ) (M : Term) : locs (.newsem n M) = M.locs := rfl

@[simp] lemma locs_grab (M : Term) : locs (.grab M) = M.locs := rfl

@[simp] lemma locs_release (M : Term) : locs (.release M) = M.locs := rfl

@[simp] lemma locs_mkvar (M N : Term) : locs (.mkvar M N) = M.locs ∪ N.locs := rfl

@[simp] lemma locs_mksem (M N : Term) : locs (.mksem M N) = M.locs ∪ N.locs := rfl

@[simp] lemma locs_plet (N₁ N₂ M : Term) :
    locs (.plet N₁ N₂ M) = N₁.locs ∪ N₂.locs ∪ M.locs := rfl

lemma locs_eq_empty_of_isValue {v : Term} (hv : v.IsValue) : v.locs = ∅ := by
  cases v <;> simp_all [IsValue]

/-! ### Renaming and parallel substitution -/

/-- Lift a variable renaming under one binder. -/
@[expose] def liftRen (ρ : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => ρ i + 1

@[simp] lemma liftRen_zero (ρ : ℕ → ℕ) : liftRen ρ 0 = 0 := rfl

@[simp] lemma liftRen_succ (ρ : ℕ → ℕ) (i : ℕ) : liftRen ρ (i + 1) = ρ i + 1 := rfl

@[simp] lemma liftRen_id : liftRen id = id := by
  funext i; cases i <;> rfl

lemma liftRen_comp (ρ₁ ρ₂ : ℕ → ℕ) : liftRen (ρ₂ ∘ ρ₁) = liftRen ρ₂ ∘ liftRen ρ₁ := by
  funext i; cases i <;> rfl

/-- Apply a de Bruijn variable renaming to a term. -/
@[expose] def rename (ρ : ℕ → ℕ) : Term → Term
  | .skip => .skip
  | .tt => .tt
  | .ff => .ff
  | .natLit n => .natLit n
  | .var i => .var (ρ i)
  | .loc ℓ => .loc ℓ
  | .lam A M => .lam A (M.rename (liftRen ρ))
  | .app M N => .app (M.rename ρ) (N.rename ρ)
  | .seq M N => .seq (M.rename ρ) (N.rename ρ)
  | .ite M N₁ N₂ => .ite (M.rename ρ) (N₁.rename ρ) (N₂.rename ρ)
  | .succ M => .succ (M.rename ρ)
  | .pred M => .pred (M.rename ρ)
  | .iszero M => .iszero (M.rename ρ)
  | .letIn N M => .letIn (N.rename ρ) (M.rename (liftRen ρ))
  | .fix M => .fix (M.rename ρ)
  | .newref n M => .newref n (M.rename (liftRen ρ))
  | .assign M N => .assign (M.rename ρ) (N.rename ρ)
  | .deref M => .deref (M.rename ρ)
  | .newsem n M => .newsem n (M.rename (liftRen ρ))
  | .grab M => .grab (M.rename ρ)
  | .release M => .release (M.rename ρ)
  | .mkvar M N => .mkvar (M.rename ρ) (N.rename ρ)
  | .mksem M N => .mksem (M.rename ρ) (N.rename ρ)
  | .plet N₁ N₂ M => .plet (N₁.rename ρ) (N₂.rename ρ) (M.rename (liftRen (liftRen ρ)))

@[simp] lemma rename_skip (ρ : ℕ → ℕ) : rename ρ .skip = .skip := rfl

@[simp] lemma rename_tt (ρ : ℕ → ℕ) : rename ρ .tt = .tt := rfl

@[simp] lemma rename_ff (ρ : ℕ → ℕ) : rename ρ .ff = .ff := rfl

@[simp] lemma rename_natLit (ρ : ℕ → ℕ) (n : ℕ) : rename ρ (.natLit n) = .natLit n := rfl

@[simp] lemma rename_var (ρ : ℕ → ℕ) (i : ℕ) : rename ρ (.var i) = .var (ρ i) := rfl

@[simp] lemma rename_loc (ρ : ℕ → ℕ) (ℓ : ℕ) : rename ρ (.loc ℓ) = .loc ℓ := rfl

@[simp] lemma rename_lam (ρ : ℕ → ℕ) (A : Ty) (M : Term) :
    rename ρ (.lam A M) = .lam A (M.rename (liftRen ρ)) := rfl

@[simp] lemma rename_app (ρ : ℕ → ℕ) (M N : Term) :
    rename ρ (.app M N) = .app (M.rename ρ) (N.rename ρ) := rfl

@[simp] lemma rename_seq (ρ : ℕ → ℕ) (M N : Term) :
    rename ρ (.seq M N) = .seq (M.rename ρ) (N.rename ρ) := rfl

@[simp] lemma rename_ite (ρ : ℕ → ℕ) (M N₁ N₂ : Term) :
    rename ρ (.ite M N₁ N₂) = .ite (M.rename ρ) (N₁.rename ρ) (N₂.rename ρ) := rfl

@[simp] lemma rename_succ (ρ : ℕ → ℕ) (M : Term) : rename ρ (.succ M) = .succ (M.rename ρ) := rfl

@[simp] lemma rename_pred (ρ : ℕ → ℕ) (M : Term) : rename ρ (.pred M) = .pred (M.rename ρ) := rfl

@[simp] lemma rename_iszero (ρ : ℕ → ℕ) (M : Term) :
    rename ρ (.iszero M) = .iszero (M.rename ρ) := rfl

@[simp] lemma rename_letIn (ρ : ℕ → ℕ) (N M : Term) :
    rename ρ (.letIn N M) = .letIn (N.rename ρ) (M.rename (liftRen ρ)) := rfl

@[simp] lemma rename_fix (ρ : ℕ → ℕ) (M : Term) : rename ρ (.fix M) = .fix (M.rename ρ) := rfl

@[simp] lemma rename_newref (ρ : ℕ → ℕ) (n : ℕ) (M : Term) :
    rename ρ (.newref n M) = .newref n (M.rename (liftRen ρ)) := rfl

@[simp] lemma rename_assign (ρ : ℕ → ℕ) (M N : Term) :
    rename ρ (.assign M N) = .assign (M.rename ρ) (N.rename ρ) := rfl

@[simp] lemma rename_deref (ρ : ℕ → ℕ) (M : Term) :
    rename ρ (.deref M) = .deref (M.rename ρ) := rfl

@[simp] lemma rename_newsem (ρ : ℕ → ℕ) (n : ℕ) (M : Term) :
    rename ρ (.newsem n M) = .newsem n (M.rename (liftRen ρ)) := rfl

@[simp] lemma rename_grab (ρ : ℕ → ℕ) (M : Term) : rename ρ (.grab M) = .grab (M.rename ρ) := rfl

@[simp] lemma rename_release (ρ : ℕ → ℕ) (M : Term) :
    rename ρ (.release M) = .release (M.rename ρ) := rfl

@[simp] lemma rename_mkvar (ρ : ℕ → ℕ) (M N : Term) :
    rename ρ (.mkvar M N) = .mkvar (M.rename ρ) (N.rename ρ) := rfl

@[simp] lemma rename_mksem (ρ : ℕ → ℕ) (M N : Term) :
    rename ρ (.mksem M N) = .mksem (M.rename ρ) (N.rename ρ) := rfl

@[simp] lemma rename_plet (ρ : ℕ → ℕ) (N₁ N₂ M : Term) :
    rename ρ (.plet N₁ N₂ M) =
      .plet (N₁.rename ρ) (N₂.rename ρ) (M.rename (liftRen (liftRen ρ))) := rfl

@[simp] lemma rename_id (M : Term) : M.rename id = M := by
  induction M <;> simp [*]

lemma rename_rename (M : Term) (ρ₁ ρ₂ : ℕ → ℕ) :
    (M.rename ρ₁).rename ρ₂ = M.rename (ρ₂ ∘ ρ₁) := by
  induction M generalizing ρ₁ ρ₂ <;> simp [liftRen_comp, *]

@[simp] lemma locs_rename (M : Term) (ρ : ℕ → ℕ) : (M.rename ρ).locs = M.locs := by
  induction M generalizing ρ <;> simp [*]

lemma rename_of_isValue {v : Term} (hv : v.IsValue) (ρ : ℕ → ℕ) : v.rename ρ = v := by
  cases v <;> simp_all [IsValue]

/-- Lift a parallel substitution under one binder. -/
@[expose] def liftSubst (σ : ℕ → Term) : ℕ → Term
  | 0 => .var 0
  | i + 1 => (σ i).rename (· + 1)

@[simp] lemma liftSubst_zero (σ : ℕ → Term) : liftSubst σ 0 = .var 0 := rfl

@[simp] lemma liftSubst_succ (σ : ℕ → Term) (i : ℕ) :
    liftSubst σ (i + 1) = (σ i).rename (· + 1) := rfl

@[simp] lemma liftSubst_var : liftSubst Term.var = Term.var := by
  funext i; cases i <;> rfl

/-- Apply a parallel de Bruijn substitution to a term. -/
@[expose] def subst (σ : ℕ → Term) : Term → Term
  | .skip => .skip
  | .tt => .tt
  | .ff => .ff
  | .natLit n => .natLit n
  | .var i => σ i
  | .loc ℓ => .loc ℓ
  | .lam A M => .lam A (M.subst (liftSubst σ))
  | .app M N => .app (M.subst σ) (N.subst σ)
  | .seq M N => .seq (M.subst σ) (N.subst σ)
  | .ite M N₁ N₂ => .ite (M.subst σ) (N₁.subst σ) (N₂.subst σ)
  | .succ M => .succ (M.subst σ)
  | .pred M => .pred (M.subst σ)
  | .iszero M => .iszero (M.subst σ)
  | .letIn N M => .letIn (N.subst σ) (M.subst (liftSubst σ))
  | .fix M => .fix (M.subst σ)
  | .newref n M => .newref n (M.subst (liftSubst σ))
  | .assign M N => .assign (M.subst σ) (N.subst σ)
  | .deref M => .deref (M.subst σ)
  | .newsem n M => .newsem n (M.subst (liftSubst σ))
  | .grab M => .grab (M.subst σ)
  | .release M => .release (M.subst σ)
  | .mkvar M N => .mkvar (M.subst σ) (N.subst σ)
  | .mksem M N => .mksem (M.subst σ) (N.subst σ)
  | .plet N₁ N₂ M => .plet (N₁.subst σ) (N₂.subst σ) (M.subst (liftSubst (liftSubst σ)))

@[simp] lemma subst_skip (σ : ℕ → Term) : subst σ .skip = .skip := rfl

@[simp] lemma subst_tt (σ : ℕ → Term) : subst σ .tt = .tt := rfl

@[simp] lemma subst_ff (σ : ℕ → Term) : subst σ .ff = .ff := rfl

@[simp] lemma subst_natLit (σ : ℕ → Term) (n : ℕ) : subst σ (.natLit n) = .natLit n := rfl

@[simp] lemma subst_var (σ : ℕ → Term) (i : ℕ) : subst σ (.var i) = σ i := rfl

@[simp] lemma subst_loc (σ : ℕ → Term) (ℓ : ℕ) : subst σ (.loc ℓ) = .loc ℓ := rfl

@[simp] lemma subst_lam (σ : ℕ → Term) (A : Ty) (M : Term) :
    subst σ (.lam A M) = .lam A (M.subst (liftSubst σ)) := rfl

@[simp] lemma subst_app (σ : ℕ → Term) (M N : Term) :
    subst σ (.app M N) = .app (M.subst σ) (N.subst σ) := rfl

@[simp] lemma subst_seq (σ : ℕ → Term) (M N : Term) :
    subst σ (.seq M N) = .seq (M.subst σ) (N.subst σ) := rfl

@[simp] lemma subst_ite (σ : ℕ → Term) (M N₁ N₂ : Term) :
    subst σ (.ite M N₁ N₂) = .ite (M.subst σ) (N₁.subst σ) (N₂.subst σ) := rfl

@[simp] lemma subst_succ (σ : ℕ → Term) (M : Term) : subst σ (.succ M) = .succ (M.subst σ) := rfl

@[simp] lemma subst_pred (σ : ℕ → Term) (M : Term) : subst σ (.pred M) = .pred (M.subst σ) := rfl

@[simp] lemma subst_iszero (σ : ℕ → Term) (M : Term) :
    subst σ (.iszero M) = .iszero (M.subst σ) := rfl

@[simp] lemma subst_letIn (σ : ℕ → Term) (N M : Term) :
    subst σ (.letIn N M) = .letIn (N.subst σ) (M.subst (liftSubst σ)) := rfl

@[simp] lemma subst_fix (σ : ℕ → Term) (M : Term) : subst σ (.fix M) = .fix (M.subst σ) := rfl

@[simp] lemma subst_newref (σ : ℕ → Term) (n : ℕ) (M : Term) :
    subst σ (.newref n M) = .newref n (M.subst (liftSubst σ)) := rfl

@[simp] lemma subst_assign (σ : ℕ → Term) (M N : Term) :
    subst σ (.assign M N) = .assign (M.subst σ) (N.subst σ) := rfl

@[simp] lemma subst_deref (σ : ℕ → Term) (M : Term) :
    subst σ (.deref M) = .deref (M.subst σ) := rfl

@[simp] lemma subst_newsem (σ : ℕ → Term) (n : ℕ) (M : Term) :
    subst σ (.newsem n M) = .newsem n (M.subst (liftSubst σ)) := rfl

@[simp] lemma subst_grab (σ : ℕ → Term) (M : Term) : subst σ (.grab M) = .grab (M.subst σ) := rfl

@[simp] lemma subst_release (σ : ℕ → Term) (M : Term) :
    subst σ (.release M) = .release (M.subst σ) := rfl

@[simp] lemma subst_mkvar (σ : ℕ → Term) (M N : Term) :
    subst σ (.mkvar M N) = .mkvar (M.subst σ) (N.subst σ) := rfl

@[simp] lemma subst_mksem (σ : ℕ → Term) (M N : Term) :
    subst σ (.mksem M N) = .mksem (M.subst σ) (N.subst σ) := rfl

@[simp] lemma subst_plet (σ : ℕ → Term) (N₁ N₂ M : Term) :
    subst σ (.plet N₁ N₂ M) =
      .plet (N₁.subst σ) (N₂.subst σ) (M.subst (liftSubst (liftSubst σ))) := rfl

@[simp] lemma subst_id (M : Term) : M.subst Term.var = M := by
  induction M <;> simp [*]

lemma subst_of_isValue {v : Term} (hv : v.IsValue) (σ : ℕ → Term) : v.subst σ = v := by
  cases v <;> simp_all [IsValue]

private lemma liftSubst_comp_liftRen (σ : ℕ → Term) (ρ : ℕ → ℕ) :
    liftSubst (σ ∘ ρ) = liftSubst σ ∘ liftRen ρ := by
  funext i; cases i <;> rfl

lemma subst_rename (M : Term) (ρ : ℕ → ℕ) (σ : ℕ → Term) :
    (M.rename ρ).subst σ = M.subst (σ ∘ ρ) := by
  induction M generalizing ρ σ <;> simp [liftSubst_comp_liftRen, *]

private lemma rename_liftSubst (ρ : ℕ → ℕ) (σ : ℕ → Term) :
    (fun i ↦ (liftSubst σ i).rename (liftRen ρ)) = liftSubst (fun i ↦ (σ i).rename ρ) := by
  funext i
  cases i with
  | zero => rfl
  | succ k => simp [rename_rename, Function.comp_def]

lemma rename_subst (M : Term) (σ : ℕ → Term) (ρ : ℕ → ℕ) :
    (M.subst σ).rename ρ = M.subst (fun i ↦ (σ i).rename ρ) := by
  induction M generalizing σ ρ <;> simp [rename_liftSubst, *]

private lemma liftSubst_comp_subst (σ₁ σ₂ : ℕ → Term) :
    (fun i ↦ (liftSubst σ₁ i).subst (liftSubst σ₂)) =
      liftSubst (fun i ↦ (σ₁ i).subst σ₂) := by
  funext i
  cases i with
  | zero => rfl
  | succ k =>
    simp [subst_rename, rename_subst, Function.comp_def]

lemma subst_subst (M : Term) (σ₁ σ₂ : ℕ → Term) :
    (M.subst σ₁).subst σ₂ = M.subst (fun i ↦ (σ₁ i).subst σ₂) := by
  induction M generalizing σ₁ σ₂ <;> simp [liftSubst_comp_subst, *]

/-- Single-variable substitution map sending `0 ↦ N` and `i + 1 ↦ var i`. -/
@[expose] def subst0Env (N : Term) : ℕ → Term
  | 0 => N
  | i + 1 => .var i

/-- Simultaneous two-variable substitution map sending `0 ↦ N₁`, `1 ↦ N₂`, and `i + 2 ↦ var i`. -/
@[expose] def subst01Env (N₁ N₂ : Term) : ℕ → Term
  | 0 => N₁
  | 1 => N₂
  | i + 2 => .var i

/-- Substitute `N` for de Bruijn index `0` in `M`. -/
@[expose] def subst0 (M N : Term) : Term := M.subst (subst0Env N)

/-- Simultaneously substitute `N₁` for index `0` and `N₂` for index `1` in `M`. -/
@[expose] def subst01 (M N₁ N₂ : Term) : Term := M.subst (subst01Env N₁ N₂)

lemma subst0_def (M N : Term) : M.subst0 N = M.subst (subst0Env N) := rfl

lemma subst01_def (M N₁ N₂ : Term) : M.subst01 N₁ N₂ = M.subst (subst01Env N₁ N₂) := rfl

lemma subst0_rename_succ (M N : Term) : (M.rename (· + 1)).subst0 N = M := by
  rw [subst0_def, subst_rename]
  have h : subst0Env N ∘ (· + 1) = Term.var := by funext i; rfl
  rw [h, subst_id]

lemma locs_subst_subset (M : Term) (σ : ℕ → Term) (S : Finset ℕ)
    (hσ : ∀ i, (σ i).locs ⊆ S) : (M.subst σ).locs ⊆ M.locs ∪ S := by
  induction M generalizing σ with
  | var i =>
    simpa using hσ i
  | skip | tt | ff | natLit _ | loc _ =>
    simp
  | lam _ M ih | newref _ M ih | newsem _ M ih =>
    apply ih
    intro i; cases i with
    | zero => simp
    | succ k => simpa using hσ k
  | succ M ih | pred M ih | iszero M ih | fix M ih
  | deref M ih | grab M ih | release M ih =>
    exact ih σ hσ
  | app M N ihM ihN | seq M N ihM ihN | assign M N ihM ihN
  | mkvar M N ihM ihN | mksem M N ihM ihN =>
    calc (M.subst σ).locs ∪ (N.subst σ).locs
        ⊆ (M.locs ∪ S) ∪ (N.locs ∪ S) := Finset.union_subset_union (ihM σ hσ) (ihN σ hσ)
      _ ⊆ (M.locs ∪ N.locs) ∪ S := by
        intro x hx; simp only [Finset.mem_union] at hx ⊢; tauto
  | letIn N M ihN ihM =>
    have hM' : (M.subst (liftSubst σ)).locs ⊆ M.locs ∪ S := by
      apply ihM; intro i; cases i with
      | zero => simp
      | succ k => simpa using hσ k
    calc (N.subst σ).locs ∪ (M.subst (liftSubst σ)).locs
        ⊆ (N.locs ∪ S) ∪ (M.locs ∪ S) := Finset.union_subset_union (ihN σ hσ) hM'
      _ ⊆ (N.locs ∪ M.locs) ∪ S := by
        intro x hx; simp only [Finset.mem_union] at hx ⊢; tauto
  | ite M N₁ N₂ ihM ih₁ ih₂ =>
    calc (M.subst σ).locs ∪ (N₁.subst σ).locs ∪ (N₂.subst σ).locs
        ⊆ (M.locs ∪ S) ∪ (N₁.locs ∪ S) ∪ (N₂.locs ∪ S) :=
          Finset.union_subset_union (Finset.union_subset_union (ihM σ hσ) (ih₁ σ hσ)) (ih₂ σ hσ)
      _ ⊆ (M.locs ∪ N₁.locs ∪ N₂.locs) ∪ S := by
        intro x hx; simp only [Finset.mem_union] at hx ⊢; tauto
  | plet N₁ N₂ M ih₁ ih₂ ihM =>
    have hM' : (M.subst (liftSubst (liftSubst σ))).locs ⊆ M.locs ∪ S := by
      apply ihM; intro i; cases i with
      | zero => simp
      | succ j => cases j with
        | zero => simp
        | succ k => simpa using hσ k
    calc (N₁.subst σ).locs ∪ (N₂.subst σ).locs ∪ (M.subst (liftSubst (liftSubst σ))).locs
        ⊆ (N₁.locs ∪ S) ∪ (N₂.locs ∪ S) ∪ (M.locs ∪ S) :=
          Finset.union_subset_union (Finset.union_subset_union (ih₁ σ hσ) (ih₂ σ hσ)) hM'
      _ ⊆ (N₁.locs ∪ N₂.locs ∪ M.locs) ∪ S := by
        intro x hx; simp only [Finset.mem_union] at hx ⊢; tauto

lemma locs_subst0_subset (M N : Term) : (M.subst0 N).locs ⊆ M.locs ∪ N.locs := by
  apply locs_subst_subset
  intro i; cases i <;> simp [subst0Env]

/-- Replace every occurrence of runtime location `ℓ` at binder depth `d` by variable `var d`. -/
@[expose] def closeLocAt (ℓ d : ℕ) : Term → Term
  | .skip => .skip
  | .tt => .tt
  | .ff => .ff
  | .natLit n => .natLit n
  | .var i => if i < d then .var i else .var (i + 1)
  | .loc ℓ' => if ℓ' = ℓ then .var d else .loc ℓ'
  | .lam A M => .lam A (M.closeLocAt ℓ (d + 1))
  | .app M N => .app (M.closeLocAt ℓ d) (N.closeLocAt ℓ d)
  | .seq M N => .seq (M.closeLocAt ℓ d) (N.closeLocAt ℓ d)
  | .ite M N₁ N₂ => .ite (M.closeLocAt ℓ d) (N₁.closeLocAt ℓ d) (N₂.closeLocAt ℓ d)
  | .succ M => .succ (M.closeLocAt ℓ d)
  | .pred M => .pred (M.closeLocAt ℓ d)
  | .iszero M => .iszero (M.closeLocAt ℓ d)
  | .letIn N M => .letIn (N.closeLocAt ℓ d) (M.closeLocAt ℓ (d + 1))
  | .fix M => .fix (M.closeLocAt ℓ d)
  | .newref n M => .newref n (M.closeLocAt ℓ (d + 1))
  | .assign M N => .assign (M.closeLocAt ℓ d) (N.closeLocAt ℓ d)
  | .deref M => .deref (M.closeLocAt ℓ d)
  | .newsem n M => .newsem n (M.closeLocAt ℓ (d + 1))
  | .grab M => .grab (M.closeLocAt ℓ d)
  | .release M => .release (M.closeLocAt ℓ d)
  | .mkvar M N => .mkvar (M.closeLocAt ℓ d) (N.closeLocAt ℓ d)
  | .mksem M N => .mksem (M.closeLocAt ℓ d) (N.closeLocAt ℓ d)
  | .plet N₁ N₂ M => .plet (N₁.closeLocAt ℓ d) (N₂.closeLocAt ℓ d) (M.closeLocAt ℓ (d + 2))

/-- Abstract a runtime location `ℓ` into bound variable `0`. -/
@[expose] def closeLoc (ℓ : ℕ) (M : Term) : Term := M.closeLocAt ℓ 0

private def substAtLoc (ℓ d : ℕ) : ℕ → Term
  | i =>
    if i < d then .var i
    else if i = d then .loc ℓ
    else .var (i - 1)

private lemma liftSubst_substAtLoc (ℓ d : ℕ) :
    liftSubst (substAtLoc ℓ d) = substAtLoc ℓ (d + 1) := by
  funext i
  cases i with
  | zero => simp [substAtLoc]
  | succ k =>
    simp only [liftSubst_succ, substAtLoc]
    split_ifs with h1 h2 h3 h4
    · rfl
    · omega
    · omega
    · omega
    · rfl
    · omega
    · omega
    · omega
    · simp only [rename_var]; congr 1; omega

private lemma substAtLoc_zero (ℓ : ℕ) : substAtLoc ℓ 0 = subst0Env (.loc ℓ) := by
  funext i; cases i <;> simp [substAtLoc, subst0Env]

private lemma closeLocAt_substAtLoc (M : Term) (ℓ d : ℕ) (hℓ : ℓ ∉ M.locs) :
    (M.subst (substAtLoc ℓ d)).closeLocAt ℓ d = M := by
  induction M generalizing d with
  | skip | tt | ff | natLit _ => rfl
  | var i =>
    simp only [subst_var, substAtLoc]
    split_ifs with h1 h2
    · simp [closeLocAt, h1]
    · subst h2; simp [closeLocAt]
    · simp only [closeLocAt]
      have h3 : ¬ (i - 1 < d) := by omega
      simp only [h3, ↓reduceIte]
      congr 1; omega
  | loc ℓ' =>
    have hne : ℓ' ≠ ℓ := by
      intro h; apply hℓ; simp [h]
    simp [closeLocAt, hne]
  | lam A M ih | newref _ M ih | newsem _ M ih =>
    simp only [subst, closeLocAt, liftSubst_substAtLoc]
    congr 1; exact ih (d + 1) hℓ
  | succ M ih | pred M ih | iszero M ih | fix M ih
  | deref M ih | grab M ih | release M ih =>
    simp only [subst, closeLocAt]
    congr 1; exact ih d hℓ
  | app M N ihM ihN | seq M N ihM ihN | assign M N ihM ihN
  | mkvar M N ihM ihN | mksem M N ihM ihN =>
    simp only [locs, Finset.mem_union, not_or] at hℓ
    simp only [subst, closeLocAt]
    congr 1 <;> [exact ihM d hℓ.1; exact ihN d hℓ.2]
  | letIn N M ihN ihM =>
    simp only [locs, Finset.mem_union, not_or] at hℓ
    simp only [subst, closeLocAt, liftSubst_substAtLoc]
    congr 1 <;> [exact ihN d hℓ.1; exact ihM (d + 1) hℓ.2]
  | ite M N₁ N₂ ihM ih₁ ih₂ =>
    simp only [locs, Finset.mem_union, not_or] at hℓ
    simp only [subst, closeLocAt]
    congr 1 <;> [exact ihM d hℓ.1.1; exact ih₁ d hℓ.1.2; exact ih₂ d hℓ.2]
  | plet N₁ N₂ M ih₁ ih₂ ihM =>
    simp only [locs, Finset.mem_union, not_or] at hℓ
    simp only [subst, closeLocAt, liftSubst_substAtLoc]
    congr 1 <;> [exact ih₁ d hℓ.1.1; exact ih₂ d hℓ.1.2; exact ihM (d + 2) hℓ.2]

/-- Closing over a fresh location `ℓ` is a left inverse to substituting `loc ℓ` for index `0`. -/
lemma closeLoc_subst0_loc {M : Term} {ℓ : ℕ} (hℓ : ℓ ∉ M.locs) :
    (M.subst0 (.loc ℓ)).closeLoc ℓ = M := by
  rw [closeLoc, subst0_def, ← substAtLoc_zero]
  exact closeLocAt_substAtLoc M ℓ 0 hℓ

/-- Substituting a fresh location `ℓ` for index `0` is injective on terms not containing `ℓ`. -/
lemma subst0_loc_injective {M₁ M₂ : Term} {ℓ : ℕ} (h₁ : ℓ ∉ M₁.locs) (h₂ : ℓ ∉ M₂.locs)
    (heq : M₁.subst0 (.loc ℓ) = M₂.subst0 (.loc ℓ)) : M₁ = M₂ := by
  have := congrArg (closeLoc ℓ) heq
  rwa [closeLoc_subst0_loc h₁, closeLoc_subst0_loc h₂] at this

/-! ### Fragment membership -/

/-- Whether a runtime term (possibly containing memory locations `loc ℓ` when interference is
present) belongs to fragment `L`. -/
@[expose] def InRuntimeFragment (L : Fragment) : Term → Prop
  | .skip | .tt | .ff | .natLit _ | .var _ => True
  | .loc _ => L.hasInterference = true
  | .lam A M => A.InFragment L ∧ M.InRuntimeFragment L
  | .app M N | .seq M N | .letIn M N => M.InRuntimeFragment L ∧ N.InRuntimeFragment L
  | .ite M N₁ N₂ =>
      M.InRuntimeFragment L ∧ N₁.InRuntimeFragment L ∧ N₂.InRuntimeFragment L
  | .succ M | .pred M | .iszero M | .fix M => M.InRuntimeFragment L
  | .newref _ M | .deref M | .newsem _ M | .grab M | .release M =>
      L.hasInterference = true ∧ M.InRuntimeFragment L
  | .assign M N | .mkvar M N | .mksem M N =>
      L.hasInterference = true ∧ M.InRuntimeFragment L ∧ N.InRuntimeFragment L
  | .plet N₁ N₂ M =>
      L.hasParallelism = true ∧
        N₁.InRuntimeFragment L ∧ N₂.InRuntimeFragment L ∧ M.InRuntimeFragment L

/-- Whether a surface program (containing no runtime memory locations) belongs to fragment `L`. -/
@[expose] def InFragment (L : Fragment) (M : Term) : Prop :=
  M.InRuntimeFragment L ∧ M.locs = ∅

lemma inFragment_iff (L : Fragment) (M : Term) :
    M.InFragment L ↔ M.InRuntimeFragment L ∧ M.locs = ∅ := Iff.rfl

lemma InRuntimeFragment.mono {L₁ L₂ : Fragment} (hL : L₁ ≤ L₂) {M : Term}
    (hM : M.InRuntimeFragment L₁) : M.InRuntimeFragment L₂ := by
  induction M with
  | skip | tt | ff | natLit _ | var _ => trivial
  | loc _ => exact hL.1 hM
  | lam A M ih => exact ⟨hM.1.mono hL, ih hM.2⟩
  | app M N ihM ihN | seq M N ihM ihN | letIn M N ihM ihN => exact ⟨ihM hM.1, ihN hM.2⟩
  | ite M N₁ N₂ ihM ih₁ ih₂ => exact ⟨ihM hM.1, ih₁ hM.2.1, ih₂ hM.2.2⟩
  | succ M ih | pred M ih | iszero M ih | fix M ih => exact ih hM
  | newref _ M ih | deref M ih | newsem _ M ih | grab M ih | release M ih =>
    exact ⟨hL.1 hM.1, ih hM.2⟩
  | assign M N ihM ihN | mkvar M N ihM ihN | mksem M N ihM ihN =>
    exact ⟨hL.1 hM.1, ihM hM.2.1, ihN hM.2.2⟩
  | plet N₁ N₂ M ih₁ ih₂ ihM => exact ⟨hL.2 hM.1, ih₁ hM.2.1, ih₂ hM.2.2.1, ihM hM.2.2.2⟩

lemma InFragment.mono {L₁ L₂ : Fragment} (hL : L₁ ≤ L₂) {M : Term} (hM : M.InFragment L₁) :
    M.InFragment L₂ := ⟨hM.1.mono hL, hM.2⟩

lemma InRuntimeFragment.rename {L : Fragment} {M : Term} (hM : M.InRuntimeFragment L)
    (ρ : ℕ → ℕ) : (M.rename ρ).InRuntimeFragment L := by
  induction M generalizing ρ with
  | skip | tt | ff | natLit _ | var _ => trivial
  | loc _ => exact hM
  | lam A M ih => exact ⟨hM.1, ih hM.2 _⟩
  | app M N ihM ihN | seq M N ihM ihN | letIn M N ihM ihN =>
    exact ⟨ihM hM.1 _, ihN hM.2 _⟩
  | ite M N₁ N₂ ihM ih₁ ih₂ => exact ⟨ihM hM.1 _, ih₁ hM.2.1 _, ih₂ hM.2.2 _⟩
  | succ M ih | pred M ih | iszero M ih | fix M ih => exact ih hM _
  | newref _ M ih | deref M ih | newsem _ M ih | grab M ih | release M ih =>
    exact ⟨hM.1, ih hM.2 _⟩
  | assign M N ihM ihN | mkvar M N ihM ihN | mksem M N ihM ihN =>
    exact ⟨hM.1, ihM hM.2.1 _, ihN hM.2.2 _⟩
  | plet N₁ N₂ M ih₁ ih₂ ihM => exact ⟨hM.1, ih₁ hM.2.1 _, ih₂ hM.2.2.1 _, ihM hM.2.2.2 _⟩

lemma InFragment.rename {L : Fragment} {M : Term} (hM : M.InFragment L) (ρ : ℕ → ℕ) :
    (M.rename ρ).InFragment L :=
  ⟨hM.1.rename ρ, by rw [locs_rename, hM.2]⟩

lemma InRuntimeFragment.subst {L : Fragment} {M : Term} (hM : M.InRuntimeFragment L)
    {σ : ℕ → Term} (hσ : ∀ i, (σ i).InRuntimeFragment L) :
    (M.subst σ).InRuntimeFragment L := by
  have lift : ∀ {τ : ℕ → Term}, (∀ i, (τ i).InRuntimeFragment L) →
      ∀ i, (liftSubst τ i).InRuntimeFragment L := fun hτ i ↦ by
    cases i with
    | zero => trivial
    | succ k => exact (hτ k).rename _
  induction M generalizing σ with
  | skip | tt | ff | natLit _ => trivial
  | var i => exact hσ i
  | loc _ => exact hM
  | lam A M ih => exact ⟨hM.1, ih hM.2 (lift hσ)⟩
  | app M N ihM ihN | seq M N ihM ihN => exact ⟨ihM hM.1 hσ, ihN hM.2 hσ⟩
  | letIn N M ihN ihM => exact ⟨ihN hM.1 hσ, ihM hM.2 (lift hσ)⟩
  | ite M N₁ N₂ ihM ih₁ ih₂ => exact ⟨ihM hM.1 hσ, ih₁ hM.2.1 hσ, ih₂ hM.2.2 hσ⟩
  | succ M ih | pred M ih | iszero M ih | fix M ih => exact ih hM hσ
  | newref _ M ih | newsem _ M ih => exact ⟨hM.1, ih hM.2 (lift hσ)⟩
  | deref M ih | grab M ih | release M ih => exact ⟨hM.1, ih hM.2 hσ⟩
  | assign M N ihM ihN | mkvar M N ihM ihN | mksem M N ihM ihN =>
    exact ⟨hM.1, ihM hM.2.1 hσ, ihN hM.2.2 hσ⟩
  | plet N₁ N₂ M ih₁ ih₂ ihM =>
    exact ⟨hM.1, ih₁ hM.2.1 hσ, ih₂ hM.2.2.1 hσ, ihM hM.2.2.2 (lift (lift hσ))⟩

lemma InRuntimeFragment.subst0 {L : Fragment} {M N : Term}
    (hM : M.InRuntimeFragment L) (hN : N.InRuntimeFragment L) :
    (M.subst0 N).InRuntimeFragment L := by
  apply hM.subst; intro i; cases i <;> [exact hN; trivial]

lemma InRuntimeFragment.subst01 {L : Fragment} {M N₁ N₂ : Term}
    (hM : M.InRuntimeFragment L) (h₁ : N₁.InRuntimeFragment L) (h₂ : N₂.InRuntimeFragment L) :
    (M.subst01 N₁ N₂).InRuntimeFragment L := by
  apply hM.subst; intro i
  cases i with
  | zero => exact h₁
  | succ j => cases j <;> [exact h₂; trivial]

lemma InRuntimeFragment.of_isValue (L : Fragment) {v : Term} (hv : v.IsValue) :
    v.InRuntimeFragment L := by
  cases v <;> simp_all [IsValue, InRuntimeFragment]

lemma InFragment.of_isValue (L : Fragment) {v : Term} (hv : v.IsValue) : v.InFragment L :=
  ⟨.of_isValue L hv, locs_eq_empty_of_isValue hv⟩

/-! ### Derived syntactic sugar -/

/-- Diverging program `⊥_A := Y (λ x^A. x)` of arbitrary type `A`. -/
@[expose] def bot (A : Ty) : Term := .fix (.lam A (.var 0))

lemma bot_def (A : Ty) : bot A = .fix (.lam A (.var 0)) := rfl

/-- Conditional on reference types defined via `mkvar`. -/
@[expose] def iteRef (M N₁ N₂ : Term) : Term :=
  .mkvar
    (.lam .nat (.ite (M.rename (· + 1)) (.assign (N₁.rename (· + 1)) (.var 0))
      (.assign (N₂.rename (· + 1)) (.var 0))))
    (.ite M (.deref N₁) (.deref N₂))

lemma iteRef_def (M N₁ N₂ : Term) :
    iteRef M N₁ N₂ =
      .mkvar
        (.lam .nat (.ite (M.rename (· + 1)) (.assign (N₁.rename (· + 1)) (.var 0))
          (.assign (N₂.rename (· + 1)) (.var 0))))
        (.ite M (.deref N₁) (.deref N₂)) := rfl

/-- Equality test at unit type: `M ; N ; tt`. -/
@[expose] def eqUnit (M N : Term) : Term := .seq M (.seq N .tt)

lemma eqUnit_def (M N : Term) : eqUnit M N = .seq M (.seq N .tt) := rfl

/-- Equality test at boolean type: `if M N (if N ff tt)`. -/
@[expose] def eqBool (M N : Term) : Term := .ite M N (.ite N .ff .tt)

lemma eqBool_def (M N : Term) : eqBool M N = .ite M N (.ite N .ff .tt) := rfl

/-- Closed recursive PCF combinator testing equality of two natural numbers. -/
@[expose] def eqNatComb : Term :=
  .fix (.lam (.arrow .nat (.arrow .nat .bool))
    (.lam .nat (.lam .nat
      (.letIn (.var 1)
        (.letIn (.var 1)
          (.ite (.iszero (.var 1)) (.iszero (.var 0))
            (.ite (.iszero (.var 0)) .ff
              (.app (.app (.var 4) (.pred (.var 1))) (.pred (.var 0))))))))))

/-- Equality test at natural-number type using `eqNatComb`. -/
@[expose] def eqNat (M N : Term) : Term := .app (.app eqNatComb M) N

lemma eqNat_def (M N : Term) : eqNat M N = .app (.app eqNatComb M) N := rfl

/-- Ground-type equality test `M =_X N : bool`. -/
@[expose] def eqGround : GroundTy → Term → Term → Term
  | .unit, M, N => eqUnit M N
  | .bool, M, N => eqBool M N
  | .nat, M, N => eqNat M N

@[simp] lemma eqGround_unit (M N : Term) : eqGround .unit M N = eqUnit M N := rfl

@[simp] lemma eqGround_bool (M N : Term) : eqGround .bool M N = eqBool M N := rfl

@[simp] lemma eqGround_nat (M N : Term) : eqGround .nat M N = eqNat M N := rfl

/-- Finite `n`-ary case construct branching on ground values of type `X` into result type `Y`,
evaluating the scrutinee `M` once via `let` and defaulting to `bot Y`. -/
@[expose] def caseOf (X : GroundTy) (Y : Ty) (M : Term) (branches : List (Value X × Term)) : Term :=
  .letIn M (branches.foldr
    (fun vn acc ↦ .ite (eqGround X (.var 0) vn.1.toTerm) (vn.2.rename (· + 1)) acc)
    (bot Y))

lemma caseOf_def (X : GroundTy) (Y : Ty) (M : Term) (branches : List (Value X × Term)) :
    caseOf X Y M branches =
      .letIn M (branches.foldr
        (fun vn acc ↦ .ite (eqGround X (.var 0) vn.1.toTerm) (vn.2.rename (· + 1)) acc)
        (bot Y)) := rfl

/-- Parallel composition of commands `M ∥ N := let (x = M, y = N) in skip`. -/
@[expose] def par (M N : Term) : Term := .plet M N .skip

lemma par_def (M N : Term) : par M N = .plet M N .skip := rfl

/-- Encoding of parallel `let` at natural-number type via two fresh references and command
parallel composition. -/
@[expose] def pletViaState (N₁ N₂ M : Term) : Term :=
  .newref 0 (.newref 0
    (.seq (par (.assign (.var 1) (N₁.rename (· + 2))) (.assign (.var 0) (N₂.rename (· + 2))))
      (M.subst fun i ↦ match i with
        | 0 => .deref (.var 1)
        | 1 => .deref (.var 0)
        | k + 2 => .var (k + 2))))

lemma pletViaState_def (N₁ N₂ M : Term) :
    pletViaState N₁ N₂ M =
      .newref 0 (.newref 0
        (.seq (par (.assign (.var 1) (N₁.rename (· + 2))) (.assign (.var 0) (N₂.rename (· + 2))))
          (M.subst fun i ↦ match i with
            | 0 => .deref (.var 1)
            | 1 => .deref (.var 0)
            | k + 2 => .var (k + 2)))) := rfl

lemma bot_inFragment {L : Fragment} {A : Ty} (hA : A.InFragment L) : (bot A).InFragment L :=
  ⟨⟨hA, trivial⟩, rfl⟩

lemma eqUnit_inFragment {L : Fragment} {M N : Term} (hM : M.InFragment L) (hN : N.InFragment L) :
    (eqUnit M N).InFragment L :=
  ⟨⟨hM.1, hN.1, trivial⟩, by simp [eqUnit, hM.2, hN.2]⟩

lemma eqBool_inFragment {L : Fragment} {M N : Term} (hM : M.InFragment L) (hN : N.InFragment L) :
    (eqBool M N).InFragment L :=
  ⟨⟨hM.1, hN.1, hN.1, trivial, trivial⟩, by simp [eqBool, hM.2, hN.2]⟩

lemma eqNatComb_inFragment (L : Fragment) : eqNatComb.InFragment L := by
  refine ⟨?_, ?_⟩ <;> simp [eqNatComb, InRuntimeFragment, Ty.InFragment]

lemma eqNat_inFragment {L : Fragment} {M N : Term} (hM : M.InFragment L) (hN : N.InFragment L) :
    (eqNat M N).InFragment L :=
  ⟨⟨⟨(eqNatComb_inFragment L).1, hM.1⟩, hN.1⟩,
    by simp [eqNat, (eqNatComb_inFragment L).2, hM.2, hN.2]⟩

lemma eqGround_inFragment {L : Fragment} (X : GroundTy) {M N : Term}
    (hM : M.InFragment L) (hN : N.InFragment L) : (eqGround X M N).InFragment L := by
  cases X
  · exact eqUnit_inFragment hM hN
  · exact eqBool_inFragment hM hN
  · exact eqNat_inFragment hM hN

lemma par_inFragment {L : Fragment} (hpar : L.hasParallelism = true) {M N : Term}
    (hM : M.InFragment L) (hN : N.InFragment L) : (par M N).InFragment L :=
  ⟨⟨hpar, hM.1, hN.1, trivial⟩, by simp [par, hM.2, hN.2]⟩

end Term

/-! ### Variable-capturing program contexts -/

/-- Program contexts with renamed holes `.hole ρ`, allowing binders in the context to capture free
variables of a plugged open term in arbitrary order without accidental capture of extra local
binders. -/
inductive TermCtx : Type
  | hole (ρ : ℕ → ℕ)
  | skip
  | tt
  | ff
  | natLit (n : ℕ)
  | var (i : ℕ)
  | lam (A : Ty) (body : TermCtx)
  | app (fn arg : TermCtx)
  | seq (fst snd : TermCtx)
  | ite (cond thn els : TermCtx)
  | succ (C : TermCtx)
  | pred (C : TermCtx)
  | iszero (C : TermCtx)
  | letIn (arg body : TermCtx)
  | fix (C : TermCtx)
  | newref (n : ℕ) (body : TermCtx)
  | assign (ref val : TermCtx)
  | deref (ref : TermCtx)
  | newsem (n : ℕ) (body : TermCtx)
  | grab (sem : TermCtx)
  | release (sem : TermCtx)
  | mkvar (write read : TermCtx)
  | mksem (grabCtx relCtx : TermCtx)
  | plet (arg1 arg2 body : TermCtx)

namespace TermCtx

/-- Plug a term `M` into every hole of context `C`, applying each hole's de Bruijn renaming. -/
@[expose] def plug (M : Term) : TermCtx → Term
  | .hole ρ => M.rename ρ
  | .skip => .skip
  | .tt => .tt
  | .ff => .ff
  | .natLit n => .natLit n
  | .var i => .var i
  | .lam A C => .lam A (C.plug M)
  | .app C₁ C₂ => .app (C₁.plug M) (C₂.plug M)
  | .seq C₁ C₂ => .seq (C₁.plug M) (C₂.plug M)
  | .ite C₁ C₂ C₃ => .ite (C₁.plug M) (C₂.plug M) (C₃.plug M)
  | .succ C => .succ (C.plug M)
  | .pred C => .pred (C.plug M)
  | .iszero C => .iszero (C.plug M)
  | .letIn C₁ C₂ => .letIn (C₁.plug M) (C₂.plug M)
  | .fix C => .fix (C.plug M)
  | .newref n C => .newref n (C.plug M)
  | .assign C₁ C₂ => .assign (C₁.plug M) (C₂.plug M)
  | .deref C => .deref (C.plug M)
  | .newsem n C => .newsem n (C.plug M)
  | .grab C => .grab (C.plug M)
  | .release C => .release (C.plug M)
  | .mkvar C₁ C₂ => .mkvar (C₁.plug M) (C₂.plug M)
  | .mksem C₁ C₂ => .mksem (C₁.plug M) (C₂.plug M)
  | .plet C₁ C₂ C₃ => .plet (C₁.plug M) (C₂.plug M) (C₃.plug M)

/-- Rename free variables occurring inside a program context. -/
@[expose] def rename (ρ : ℕ → ℕ) : TermCtx → TermCtx
  | .hole σ => .hole (ρ ∘ σ)
  | .skip => .skip
  | .tt => .tt
  | .ff => .ff
  | .natLit n => .natLit n
  | .var i => .var (ρ i)
  | .lam A C => .lam A (C.rename (Term.liftRen ρ))
  | .app C₁ C₂ => .app (C₁.rename ρ) (C₂.rename ρ)
  | .seq C₁ C₂ => .seq (C₁.rename ρ) (C₂.rename ρ)
  | .ite C₁ C₂ C₃ => .ite (C₁.rename ρ) (C₂.rename ρ) (C₃.rename ρ)
  | .succ C => .succ (C.rename ρ)
  | .pred C => .pred (C.rename ρ)
  | .iszero C => .iszero (C.rename ρ)
  | .letIn C₁ C₂ => .letIn (C₁.rename ρ) (C₂.rename (Term.liftRen ρ))
  | .fix C => .fix (C.rename ρ)
  | .newref n C => .newref n (C.rename (Term.liftRen ρ))
  | .assign C₁ C₂ => .assign (C₁.rename ρ) (C₂.rename ρ)
  | .deref C => .deref (C.rename ρ)
  | .newsem n C => .newsem n (C.rename (Term.liftRen ρ))
  | .grab C => .grab (C.rename ρ)
  | .release C => .release (C.rename ρ)
  | .mkvar C₁ C₂ => .mkvar (C₁.rename ρ) (C₂.rename ρ)
  | .mksem C₁ C₂ => .mksem (C₁.rename ρ) (C₂.rename ρ)
  | .plet C₁ C₂ C₃ => .plet (C₁.rename ρ) (C₂.rename ρ)
      (C₃.rename (Term.liftRen (Term.liftRen ρ)))

/-- Compose an outer context `C₁` with an inner context `C₂` by plugging `C₂` into every hole of
`C₁`. -/
@[expose] def comp (C₁ C₂ : TermCtx) : TermCtx :=
  match C₁ with
  | .hole ρ => C₂.rename ρ
  | .skip => .skip
  | .tt => .tt
  | .ff => .ff
  | .natLit n => .natLit n
  | .var i => .var i
  | .lam A C => .lam A (C.comp C₂)
  | .app Ca Cb => .app (Ca.comp C₂) (Cb.comp C₂)
  | .seq Ca Cb => .seq (Ca.comp C₂) (Cb.comp C₂)
  | .ite Ca Cb Cc => .ite (Ca.comp C₂) (Cb.comp C₂) (Cc.comp C₂)
  | .succ C => .succ (C.comp C₂)
  | .pred C => .pred (C.comp C₂)
  | .iszero C => .iszero (C.comp C₂)
  | .letIn Ca Cb => .letIn (Ca.comp C₂) (Cb.comp C₂)
  | .fix C => .fix (C.comp C₂)
  | .newref n C => .newref n (C.comp C₂)
  | .assign Ca Cb => .assign (Ca.comp C₂) (Cb.comp C₂)
  | .deref C => .deref (C.comp C₂)
  | .newsem n C => .newsem n (C.comp C₂)
  | .grab C => .grab (C.comp C₂)
  | .release C => .release (C.comp C₂)
  | .mkvar Ca Cb => .mkvar (Ca.comp C₂) (Cb.comp C₂)
  | .mksem Ca Cb => .mksem (Ca.comp C₂) (Cb.comp C₂)
  | .plet Ca Cb Cc => .plet (Ca.comp C₂) (Cb.comp C₂) (Cc.comp C₂)

lemma plug_rename (C : TermCtx) (ρ : ℕ → ℕ) (M : Term) :
    (C.rename ρ).plug M = (C.plug M).rename ρ := by
  induction C generalizing ρ with
  | hole σ => simp [rename, plug, Term.rename_rename]
  | _ => simp [rename, plug, *]

@[simp] lemma plug_comp (C₁ C₂ : TermCtx) (M : Term) :
    (C₁.comp C₂).plug M = C₁.plug (C₂.plug M) := by
  induction C₁ with
  | hole ρ => simp [comp, plug, plug_rename]
  | _ => simp [comp, plug, *]

/-- Fragment membership for program contexts. -/
@[expose] def InFragment (L : Fragment) : TermCtx → Prop
  | .hole _ | .skip | .tt | .ff | .natLit _ | .var _ => True
  | .lam A C => A.InFragment L ∧ C.InFragment L
  | .app C₁ C₂ | .seq C₁ C₂ | .letIn C₁ C₂ => C₁.InFragment L ∧ C₂.InFragment L
  | .ite C₁ C₂ C₃ => C₁.InFragment L ∧ C₂.InFragment L ∧ C₃.InFragment L
  | .succ C | .pred C | .iszero C | .fix C => C.InFragment L
  | .newref _ C | .deref C | .newsem _ C | .grab C | .release C =>
      L.hasInterference = true ∧ C.InFragment L
  | .assign C₁ C₂ | .mkvar C₁ C₂ | .mksem C₁ C₂ =>
      L.hasInterference = true ∧ C₁.InFragment L ∧ C₂.InFragment L
  | .plet C₁ C₂ C₃ =>
      L.hasParallelism = true ∧ C₁.InFragment L ∧ C₂.InFragment L ∧ C₃.InFragment L

lemma InFragment.mono {L₁ L₂ : Fragment} (hL : L₁ ≤ L₂) {C : TermCtx} (hC : C.InFragment L₁) :
    C.InFragment L₂ := by
  induction C with
  | hole _ | skip | tt | ff | natLit _ | var _ => trivial
  | lam A C ih => exact ⟨hC.1.mono hL, ih hC.2⟩
  | app _ _ ih₁ ih₂ | seq _ _ ih₁ ih₂ | letIn _ _ ih₁ ih₂ => exact ⟨ih₁ hC.1, ih₂ hC.2⟩
  | ite _ _ _ ih₁ ih₂ ih₃ => exact ⟨ih₁ hC.1, ih₂ hC.2.1, ih₃ hC.2.2⟩
  | succ _ ih | pred _ ih | iszero _ ih | fix _ ih => exact ih hC
  | newref _ _ ih | deref _ ih | newsem _ _ ih | grab _ ih | release _ ih =>
    exact ⟨hL.1 hC.1, ih hC.2⟩
  | assign _ _ ih₁ ih₂ | mkvar _ _ ih₁ ih₂ | mksem _ _ ih₁ ih₂ =>
    exact ⟨hL.1 hC.1, ih₁ hC.2.1, ih₂ hC.2.2⟩
  | plet _ _ _ ih₁ ih₂ ih₃ => exact ⟨hL.2 hC.1, ih₁ hC.2.1, ih₂ hC.2.2.1, ih₃ hC.2.2.2⟩

lemma InFragment.rename {L : Fragment} {C : TermCtx} (hC : C.InFragment L) (ρ : ℕ → ℕ) :
    (C.rename ρ).InFragment L := by
  induction C generalizing ρ with
  | hole _ | skip | tt | ff | natLit _ | var _ => trivial
  | lam _ _ ih => exact ⟨hC.1, ih hC.2 _⟩
  | app _ _ ih₁ ih₂ | seq _ _ ih₁ ih₂ | letIn _ _ ih₁ ih₂ => exact ⟨ih₁ hC.1 _, ih₂ hC.2 _⟩
  | ite _ _ _ ih₁ ih₂ ih₃ => exact ⟨ih₁ hC.1 _, ih₂ hC.2.1 _, ih₃ hC.2.2 _⟩
  | succ _ ih | pred _ ih | iszero _ ih | fix _ ih => exact ih hC _
  | newref _ _ ih | deref _ ih | newsem _ _ ih | grab _ ih | release _ ih =>
    exact ⟨hC.1, ih hC.2 _⟩
  | assign _ _ ih₁ ih₂ | mkvar _ _ ih₁ ih₂ | mksem _ _ ih₁ ih₂ =>
    exact ⟨hC.1, ih₁ hC.2.1 _, ih₂ hC.2.2 _⟩
  | plet _ _ _ ih₁ ih₂ ih₃ => exact ⟨hC.1, ih₁ hC.2.1 _, ih₂ hC.2.2.1 _, ih₃ hC.2.2.2 _⟩

lemma InFragment.comp {L : Fragment} {C₁ C₂ : TermCtx}
    (h₁ : C₁.InFragment L) (h₂ : C₂.InFragment L) : (C₁.comp C₂).InFragment L := by
  induction C₁ with
  | hole ρ => exact h₂.rename ρ
  | skip | tt | ff | natLit _ | var _ => trivial
  | lam _ _ ih => exact ⟨h₁.1, ih h₁.2⟩
  | app _ _ iha ihb | seq _ _ iha ihb | letIn _ _ iha ihb => exact ⟨iha h₁.1, ihb h₁.2⟩
  | ite _ _ _ iha ihb ihc => exact ⟨iha h₁.1, ihb h₁.2.1, ihc h₁.2.2⟩
  | succ _ ih | pred _ ih | iszero _ ih | fix _ ih => exact ih h₁
  | newref _ _ ih | deref _ ih | newsem _ _ ih | grab _ ih | release _ ih =>
    exact ⟨h₁.1, ih h₁.2⟩
  | assign _ _ iha ihb | mkvar _ _ iha ihb | mksem _ _ iha ihb =>
    exact ⟨h₁.1, iha h₁.2.1, ihb h₁.2.2⟩
  | plet _ _ _ iha ihb ihc => exact ⟨h₁.1, iha h₁.2.1, ihb h₁.2.2.1, ihc h₁.2.2.2⟩

lemma InFragment.plug {L : Fragment} {C : TermCtx} {M : Term}
    (hC : C.InFragment L) (hM : M.InFragment L) : (C.plug M).InFragment L := by
  induction C with
  | hole ρ => exact hM.rename ρ
  | skip | tt | ff | natLit _ | var _ => exact ⟨trivial, rfl⟩
  | lam A C ih => exact ⟨⟨hC.1, (ih hC.2).1⟩, (ih hC.2).2⟩
  | app C₁ C₂ ih₁ ih₂ | seq C₁ C₂ ih₁ ih₂ | letIn C₁ C₂ ih₁ ih₂ =>
    exact ⟨⟨(ih₁ hC.1).1, (ih₂ hC.2).1⟩, by
      change (C₁.plug M).locs ∪ (C₂.plug M).locs = ∅
      rw [(ih₁ hC.1).2, (ih₂ hC.2).2]; simp⟩
  | ite C₁ C₂ C₃ ih₁ ih₂ ih₃ =>
    exact ⟨⟨(ih₁ hC.1).1, (ih₂ hC.2.1).1, (ih₃ hC.2.2).1⟩, by
      change (C₁.plug M).locs ∪ (C₂.plug M).locs ∪ (C₃.plug M).locs = ∅
      rw [(ih₁ hC.1).2, (ih₂ hC.2.1).2, (ih₃ hC.2.2).2]; simp⟩
  | succ C ih | pred C ih | iszero C ih | fix C ih => exact ih hC
  | newref _ C ih | deref C ih | newsem _ C ih | grab C ih | release C ih =>
    exact ⟨⟨hC.1, (ih hC.2).1⟩, (ih hC.2).2⟩
  | assign C₁ C₂ ih₁ ih₂ | mkvar C₁ C₂ ih₁ ih₂ | mksem C₁ C₂ ih₁ ih₂ =>
    exact ⟨⟨hC.1, (ih₁ hC.2.1).1, (ih₂ hC.2.2).1⟩, by
      change (C₁.plug M).locs ∪ (C₂.plug M).locs = ∅
      rw [(ih₁ hC.2.1).2, (ih₂ hC.2.2).2]; simp⟩
  | plet C₁ C₂ C₃ ih₁ ih₂ ih₃ =>
    exact ⟨⟨hC.1, (ih₁ hC.2.1).1, (ih₂ hC.2.2.1).1, (ih₃ hC.2.2.2).1⟩, by
      change (C₁.plug M).locs ∪ (C₂.plug M).locs ∪ (C₃.plug M).locs = ∅
      rw [(ih₁ hC.2.1).2, (ih₂ hC.2.2.1).2, (ih₃ hC.2.2.2).2]; simp⟩

end TermCtx

end

end IdealizedParallelAlgol
