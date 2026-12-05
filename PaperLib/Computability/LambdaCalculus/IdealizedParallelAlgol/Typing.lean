module

public import PaperLib.Computability.LambdaCalculus.IdealizedParallelAlgol.Syntax
public import Mathlib.Data.Finmap

/-!
# Type System, Metatheory, and Typed Contexts for Idealized Parallel Algol

This module defines typing contexts, runtime store typings, the typing relation for Idealized
Parallel Algol ($\mathsf{IA}_{\parallel}$) and its fragments ($\mathsf{PCF}$,
$\mathsf{PCF}_{\parallel}$, and $\mathsf{IA}$), structural metatheory, derived syntactic-sugar
typing rules, and typed variable-capturing program contexts.

## Main declarations

- `IdealizedParallelAlgol.Ctx`, `IdealizedParallelAlgol.StoreCtx`,
  `IdealizedParallelAlgol.Ctx.InFragment`: variable typing contexts, finite store typings, and
  fragment membership for contexts.
- `IdealizedParallelAlgol.HasType`: inductive typing judgment `HasType S Γ M A` covering all core
  syntax and runtime store locations.
- `IdealizedParallelAlgol.HasType.unique`, `IdealizedParallelAlgol.HasType.rename`,
  `IdealizedParallelAlgol.HasType.weaken`, `IdealizedParallelAlgol.HasType.exchange`,
  `IdealizedParallelAlgol.HasType.weaken_store`, `IdealizedParallelAlgol.HasType.insert_store`,
  `IdealizedParallelAlgol.HasType.subst`, `IdealizedParallelAlgol.HasType.subst0`,
  `IdealizedParallelAlgol.HasType.subst01`, `IdealizedParallelAlgol.HasType.locs_subset_keys`,
  `IdealizedParallelAlgol.HasType.closeLocAt`, `IdealizedParallelAlgol.HasType.closeLoc`:
  uniqueness of typing, structural rules, substitution, location containment, and location
  abstraction.
- `IdealizedParallelAlgol.HasType.of_value`, `IdealizedParallelAlgol.HasType.isGround_of_isValue`,
  `IdealizedParallelAlgol.HasType.eq_skip_of_unit_value`,
  `IdealizedParallelAlgol.HasType.eq_bool_of_bool_value`,
  `IdealizedParallelAlgol.HasType.eq_natLit_of_nat_value`: canonical forms for ground values.
- `IdealizedParallelAlgol.HasRuntimeFragmentType`, `IdealizedParallelAlgol.HasFragmentType`:
  runtime and surface fragment typing predicates with monotonicity under fragment inclusion.
- `IdealizedParallelAlgol.CtxHasType`: typed variable-capturing program contexts with fragment
  inclusion, renaming, plugging, and composition.
-/

namespace IdealizedParallelAlgol

public section

/-! ### Typing contexts and store typings -/

/-- Variable typing contexts mapping de Bruijn indices to simple types. -/
abbrev Ctx : Type := List Ty

/-- Finite runtime store typings assigning location types to allocated memory locations. -/
abbrev StoreCtx : Type := Finmap (fun _ : ℕ ↦ LocTy)

namespace Ctx

/-- Whether every type occurring in a variable typing context belongs to fragment `L`. -/
@[expose] def InFragment (L : Fragment) (Γ : Ctx) : Prop :=
  ∀ A ∈ Γ, A.InFragment L

@[simp] lemma inFragment_nil (L : Fragment) : InFragment L [] := by
  intro A hA
  cases hA

@[simp] lemma inFragment_cons (L : Fragment) (A : Ty) (Γ : Ctx) :
    InFragment L (A :: Γ) ↔ A.InFragment L ∧ InFragment L Γ := by
  constructor
  · intro h
    exact ⟨h A List.mem_cons_self, fun B hB ↦ h B (List.mem_cons_of_mem A hB)⟩
  · rintro ⟨hA, hΓ⟩ B hB
    rcases List.mem_cons.mp hB with rfl | hB
    · exact hA
    · exact hΓ B hB

lemma InFragment.mono {L₁ L₂ : Fragment} (hL : L₁ ≤ L₂) {Γ : Ctx} (hΓ : InFragment L₁ Γ) :
    InFragment L₂ Γ :=
  fun A hA ↦ (hΓ A hA).mono hL

@[simp] lemma inFragment_ipa (Γ : Ctx) : InFragment .ipa Γ :=
  fun A _ ↦ Ty.inFragment_ipa A

/-- Insert type `T` into context `Γ` at de Bruijn depth `d`. -/
@[expose] def insertAt (Γ : Ctx) (d : ℕ) (T : Ty) : Ctx :=
  Γ.take d ++ T :: Γ.drop d

@[simp] lemma insertAt_zero (Γ : Ctx) (T : Ty) : insertAt Γ 0 T = T :: Γ := rfl

@[simp] lemma insertAt_cons_succ (B : Ty) (Γ : Ctx) (d : ℕ) (T : Ty) :
    insertAt (B :: Γ) (d + 1) T = B :: insertAt Γ d T := rfl

end Ctx

/-! ### Typing judgment -/

/-- Typing judgment `HasType S Γ M A` for Idealized Parallel Algol with runtime store locations. -/
inductive HasType (S : StoreCtx) : Ctx → Term → Ty → Prop
  | skip {Γ} : HasType S Γ .skip .unit
  | tt {Γ} : HasType S Γ .tt .bool
  | ff {Γ} : HasType S Γ .ff .bool
  | natLit {Γ} (n : ℕ) : HasType S Γ (.natLit n) .nat
  | var {Γ i A} : Γ[i]? = some A → HasType S Γ (.var i) A
  | loc {Γ ℓ τ} : S.lookup ℓ = some τ → HasType S Γ (.loc ℓ) τ.toTy
  | lam {Γ A B M} : HasType S (A :: Γ) M B → HasType S Γ (.lam A M) (.arrow A B)
  | app {Γ A B M N} :
      HasType S Γ M (.arrow A B) → HasType S Γ N A → HasType S Γ (.app M N) B
  | seq {Γ X M N} (hX : X.IsGround) :
      HasType S Γ M .unit → HasType S Γ N X → HasType S Γ (.seq M N) X
  | ite {Γ X M N₁ N₂} (hX : X.IsGround) :
      HasType S Γ M .bool → HasType S Γ N₁ X → HasType S Γ N₂ X →
      HasType S Γ (.ite M N₁ N₂) X
  | succ {Γ M} : HasType S Γ M .nat → HasType S Γ (.succ M) .nat
  | pred {Γ M} : HasType S Γ M .nat → HasType S Γ (.pred M) .nat
  | iszero {Γ M} : HasType S Γ M .nat → HasType S Γ (.iszero M) .bool
  | letIn {Γ X Y N M} (hX : X.IsGround) (hY : Y.IsGround) :
      HasType S Γ N X → HasType S (X :: Γ) M Y → HasType S Γ (.letIn N M) Y
  | fix {Γ A M} : HasType S Γ M (.arrow A A) → HasType S Γ (.fix M) A
  | newref {Γ X n M} (hX : X.IsGround) :
      HasType S (.ref :: Γ) M X → HasType S Γ (.newref n M) X
  | assign {Γ M N} :
      HasType S Γ M .ref → HasType S Γ N .nat → HasType S Γ (.assign M N) .unit
  | deref {Γ M} : HasType S Γ M .ref → HasType S Γ (.deref M) .nat
  | newsem {Γ X n M} (hX : X.IsGround) :
      HasType S (.sem :: Γ) M X → HasType S Γ (.newsem n M) X
  | grab {Γ M} : HasType S Γ M .sem → HasType S Γ (.grab M) .unit
  | release {Γ M} : HasType S Γ M .sem → HasType S Γ (.release M) .unit
  | mkvar {Γ M N} :
      HasType S Γ M (.arrow .nat .unit) → HasType S Γ N .nat → HasType S Γ (.mkvar M N) .ref
  | mksem {Γ M N} :
      HasType S Γ M .unit → HasType S Γ N .unit → HasType S Γ (.mksem M N) .sem
  | plet {Γ X Y N₁ N₂ M} (hX : X.IsGround) (hY : Y.IsGround) :
      HasType S Γ N₁ X → HasType S Γ N₂ X → HasType S (X :: X :: Γ) M Y →
      HasType S Γ (.plet N₁ N₂ M) Y

/-! ### Renaming, exchange, and list-insertion helpers -/

/-- Adjacent variable-exchange renaming swapping de Bruijn indices `0` and `1`. -/
@[expose] def swapRen : ℕ → ℕ
  | 0 => 1
  | 1 => 0
  | k + 2 => k + 2

@[simp] lemma swapRen_zero : swapRen 0 = 1 := rfl

@[simp] lemma swapRen_one : swapRen 1 = 0 := rfl

@[simp] lemma swapRen_add_two (k : ℕ) : swapRen (k + 2) = k + 2 := rfl

lemma swapRen_involutive : Function.Involutive swapRen := by
  intro i
  match i with
  | 0 | 1 | _ + 2 => rfl

private lemma insertAt_getElem?_lt {Γ : Ctx} {d i : ℕ} {T : Ty}
    (hd : d ≤ Γ.length) (hi : i < d) :
    (Ctx.insertAt Γ d T)[i]? = Γ[i]? := by
  have hlen : (Γ.take d).length = d := List.length_take_of_le hd
  have hi' : i < (Γ.take d).length := hlen.symm ▸ hi
  rw [Ctx.insertAt, List.getElem?_append_left hi', List.getElem?_take_of_lt hi]

private lemma insertAt_getElem?_eq {Γ : Ctx} {d : ℕ} {T : Ty} (hd : d ≤ Γ.length) :
    (Ctx.insertAt Γ d T)[d]? = some T := by
  have hlen : (Γ.take d).length = d := List.length_take_of_le hd
  rw [Ctx.insertAt, List.getElem?_append_right (le_of_eq hlen), hlen, Nat.sub_self]
  rfl

private lemma insertAt_getElem?_ge {Γ : Ctx} {d i : ℕ} {T : Ty}
    (hd : d ≤ Γ.length) (hi : d ≤ i) :
    (Ctx.insertAt Γ d T)[i + 1]? = Γ[i]? := by
  have hlen : (Γ.take d).length = d := List.length_take_of_le hd
  have hle : (Γ.take d).length ≤ i + 1 := by omega
  rw [Ctx.insertAt, List.getElem?_append_right hle, hlen]
  have hsub : i + 1 - d = (i - d) + 1 := by omega
  rw [hsub]
  change (Γ.drop d)[i - d]? = Γ[i]?
  rw [List.getElem?_drop]
  congr 1
  omega

private lemma ren_lift {Γ Δ : Ctx} {ρ : ℕ → ℕ} {B : Ty}
    (hρ : ∀ i A, Γ[i]? = some A → Δ[ρ i]? = some A) :
    ∀ i A, (B :: Γ)[i]? = some A → (B :: Δ)[Term.liftRen ρ i]? = some A := by
  intro i A hi
  cases i with
  | zero => exact hi
  | succ k => exact hρ k A hi

private lemma subst_lift {S : StoreCtx} {Γ Δ : Ctx} {σ : ℕ → Term} {B : Ty}
    (hσ : ∀ i A, Γ[i]? = some A → HasType S Δ (σ i) A)
    (hweak : ∀ {M A}, HasType S Δ M A → HasType S (B :: Δ) (M.rename (· + 1)) A) :
    ∀ i A, (B :: Γ)[i]? = some A → HasType S (B :: Δ) (Term.liftSubst σ i) A := by
  intro i A hi
  cases i with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
    subst hi
    exact .var rfl
  | succ k =>
    exact hweak (hσ k A hi)

/-! ### Structural metatheory for `HasType` -/

namespace HasType

/-- Uniqueness of types: every term has at most one type in a fixed store and variable context. -/
theorem unique {S : StoreCtx} {Γ : Ctx} {M : Term} {A B : Ty}
    (hA : HasType S Γ M A) (hB : HasType S Γ M B) : A = B := by
  induction hA generalizing B with
  | skip | tt | ff | natLit _ | succ _ | pred _ | iszero _
  | assign _ _ | deref _ | grab _ | release _ | mkvar _ _ | mksem _ _ =>
    cases hB; rfl
  | var hi =>
    cases hB with
    | var hi' => exact Option.some.inj (hi.symm.trans hi')
  | loc hℓ =>
    cases hB with
    | loc hℓ' => exact congrArg LocTy.toTy (Option.some.inj (hℓ.symm.trans hℓ'))
  | lam _ ih =>
    cases hB with
    | lam hM' => exact congrArg (Ty.arrow _) (ih hM')
  | app _ _ ihM _ =>
    cases hB with
    | app hM' _ => cases ihM hM'; rfl
  | seq _ _ _ _ ihN =>
    cases hB with
    | seq _ _ hN' => exact ihN hN'
  | ite _ _ _ _ _ ih₁ _ =>
    cases hB with
    | ite _ _ h₁' _ => exact ih₁ h₁'
  | letIn _ _ _ _ ihN ihM =>
    cases hB with
    | letIn _ _ hN' hM' => cases ihN hN'; exact ihM hM'
  | fix _ ih =>
    cases hB with
    | fix hM' => cases ih hM'; rfl
  | newref _ _ ih =>
    cases hB with
    | newref _ hM' => exact ih hM'
  | newsem _ _ ih =>
    cases hB with
    | newsem _ hM' => exact ih hM'
  | plet _ _ _ _ _ ih₁ _ ihM =>
    cases hB with
    | plet _ _ h₁' _ hM' => cases ih₁ h₁'; exact ihM hM'

/-- Renaming preserves typing whenever the renaming preserves variable lookups. -/
theorem rename {S : StoreCtx} {Γ Δ : Ctx} {ρ : ℕ → ℕ} {M : Term} {A : Ty}
    (hρ : ∀ i B, Γ[i]? = some B → Δ[ρ i]? = some B)
    (h : HasType S Γ M A) : HasType S Δ (M.rename ρ) A := by
  induction h generalizing Δ ρ with
  | skip => exact .skip
  | tt => exact .tt
  | ff => exact .ff
  | natLit n => exact .natLit n
  | var hi => exact .var (hρ _ _ hi)
  | loc hℓ => exact .loc hℓ
  | lam _ ih => exact .lam (ih (ren_lift hρ))
  | app _ _ ihM ihN => exact .app (ihM hρ) (ihN hρ)
  | seq hX _ _ ihM ihN => exact .seq hX (ihM hρ) (ihN hρ)
  | ite hX _ _ _ ihM ih₁ ih₂ => exact .ite hX (ihM hρ) (ih₁ hρ) (ih₂ hρ)
  | succ _ ih => exact .succ (ih hρ)
  | pred _ ih => exact .pred (ih hρ)
  | iszero _ ih => exact .iszero (ih hρ)
  | letIn hX hY _ _ ihN ihM => exact .letIn hX hY (ihN hρ) (ihM (ren_lift hρ))
  | fix _ ih => exact .fix (ih hρ)
  | newref hX _ ih => exact .newref hX (ih (ren_lift hρ))
  | assign _ _ ihM ihN => exact .assign (ihM hρ) (ihN hρ)
  | deref _ ih => exact .deref (ih hρ)
  | newsem hX _ ih => exact .newsem hX (ih (ren_lift hρ))
  | grab _ ih => exact .grab (ih hρ)
  | release _ ih => exact .release (ih hρ)
  | mkvar _ _ ihM ihN => exact .mkvar (ihM hρ) (ihN hρ)
  | mksem _ _ ihM ihN => exact .mksem (ihM hρ) (ihN hρ)
  | plet hX hY _ _ _ ih₁ ih₂ ihM =>
    exact .plet hX hY (ih₁ hρ) (ih₂ hρ) (ihM (ren_lift (ren_lift hρ)))

/-- Weakening a typing context at index `0`. -/
lemma weaken {S : StoreCtx} {Γ : Ctx} {B A : Ty} {M : Term}
    (h : HasType S Γ M A) : HasType S (B :: Γ) (M.rename (· + 1)) A :=
  h.rename (fun _ _ hi ↦ hi)

/-- Exchanging the top two bindings of a typing context via `swapRen`. -/
lemma exchange {S : StoreCtx} {Γ : Ctx} {A B C : Ty} {M : Term}
    (h : HasType S (A :: B :: Γ) M C) :
    HasType S (B :: A :: Γ) (M.rename swapRen) C := by
  apply h.rename
  intro i T hi
  match i with
  | 0 | 1 | _ + 2 => exact hi

/-- Store-typing weakening: extending a store typing preserves all typing derivations. -/
theorem weaken_store {S S' : StoreCtx} {Γ : Ctx} {M : Term} {A : Ty}
    (hS : ∀ ℓ τ, S.lookup ℓ = some τ → S'.lookup ℓ = some τ)
    (h : HasType S Γ M A) : HasType S' Γ M A := by
  induction h with
  | loc hℓ => exact .loc (hS _ _ hℓ)
  | letIn hX hY _ _ ihN ihM => exact .letIn hX hY ihN ihM
  | plet hX hY _ _ _ ih₁ ih₂ ihM => exact .plet hX hY ih₁ ih₂ ihM
  | _ => constructor <;> assumption

/-- Inserting a fresh memory location into the store typing preserves typing. -/
lemma insert_store {S : StoreCtx} {Γ : Ctx} {M : Term} {A : Ty} {ℓ : ℕ} {τ : LocTy}
    (hℓ : ℓ ∉ S.keys) (h : HasType S Γ M A) : HasType (S.insert ℓ τ) Γ M A := by
  apply h.weaken_store
  intro ℓ' τ' hlookup
  have hmem : ℓ' ∈ S.keys := Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some hlookup)
  have hne : ℓ' ≠ ℓ := fun heq ↦ hℓ (heq ▸ hmem)
  rw [Finmap.lookup_insert_of_ne _ hne]
  exact hlookup

/-- Parallel substitution preserves typing. -/
theorem subst {S : StoreCtx} {Γ Δ : Ctx} {σ : ℕ → Term} {M : Term} {A : Ty}
    (hσ : ∀ i B, Γ[i]? = some B → HasType S Δ (σ i) B)
    (h : HasType S Γ M A) : HasType S Δ (M.subst σ) A := by
  induction h generalizing Δ σ with
  | skip => exact .skip
  | tt => exact .tt
  | ff => exact .ff
  | natLit n => exact .natLit n
  | var hi => exact hσ _ _ hi
  | loc hℓ => exact .loc hℓ
  | lam _ ih => exact .lam (ih (subst_lift hσ weaken))
  | app _ _ ihM ihN => exact .app (ihM hσ) (ihN hσ)
  | seq hX _ _ ihM ihN => exact .seq hX (ihM hσ) (ihN hσ)
  | ite hX _ _ _ ihM ih₁ ih₂ => exact .ite hX (ihM hσ) (ih₁ hσ) (ih₂ hσ)
  | succ _ ih => exact .succ (ih hσ)
  | pred _ ih => exact .pred (ih hσ)
  | iszero _ ih => exact .iszero (ih hσ)
  | letIn hX hY _ _ ihN ihM => exact .letIn hX hY (ihN hσ) (ihM (subst_lift hσ weaken))
  | fix _ ih => exact .fix (ih hσ)
  | newref hX _ ih => exact .newref hX (ih (subst_lift hσ weaken))
  | assign _ _ ihM ihN => exact .assign (ihM hσ) (ihN hσ)
  | deref _ ih => exact .deref (ih hσ)
  | newsem hX _ ih => exact .newsem hX (ih (subst_lift hσ weaken))
  | grab _ ih => exact .grab (ih hσ)
  | release _ ih => exact .release (ih hσ)
  | mkvar _ _ ihM ihN => exact .mkvar (ihM hσ) (ihN hσ)
  | mksem _ _ ihM ihN => exact .mksem (ihM hσ) (ihN hσ)
  | plet hX hY _ _ _ ih₁ ih₂ ihM =>
    exact .plet hX hY (ih₁ hσ) (ih₂ hσ)
      (ihM (subst_lift (subst_lift hσ weaken) weaken))

/-- Single-variable substitution lemma at de Bruijn index `0`. -/
lemma subst0 {S : StoreCtx} {Γ : Ctx} {A B : Ty} {M N : Term}
    (hM : HasType S (B :: Γ) M A) (hN : HasType S Γ N B) :
    HasType S Γ (M.subst0 N) A := by
  apply hM.subst
  intro i T hi
  cases i with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
    subst hi
    exact hN
  | succ k => exact .var hi

/-- Simultaneous two-variable substitution lemma at indices `0` and `1`. -/
lemma subst01 {S : StoreCtx} {Γ : Ctx} {A B₁ B₂ : Ty} {M N₁ N₂ : Term}
    (hM : HasType S (B₁ :: B₂ :: Γ) M A)
    (h₁ : HasType S Γ N₁ B₁) (h₂ : HasType S Γ N₂ B₂) :
    HasType S Γ (M.subst01 N₁ N₂) A := by
  apply hM.subst
  intro i T hi
  match i with
  | 0 =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
    subst hi
    exact h₁
  | 1 =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hi
    subst hi
    exact h₂
  | k + 2 => exact .var hi

/-- Every runtime location occurring in a well-typed term lies in the domain of the store typing. -/
theorem locs_subset_keys {S : StoreCtx} {Γ : Ctx} {M : Term} {A : Ty}
    (h : HasType S Γ M A) : M.locs ⊆ S.keys := by
  induction h with
  | skip | tt | ff | natLit _ | var _ => exact Finset.empty_subset _
  | loc hℓ =>
    exact Finset.singleton_subset_iff.mpr
      (Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some hℓ))
  | lam _ ih | succ _ ih | pred _ ih | iszero _ ih | fix _ ih
  | newref _ _ ih | deref _ ih | newsem _ _ ih | grab _ ih | release _ ih =>
    exact ih
  | app _ _ ihM ihN | seq _ _ _ ihM ihN | letIn _ _ _ _ ihM ihN
  | assign _ _ ihM ihN | mkvar _ _ ihM ihN | mksem _ _ ihM ihN =>
    exact Finset.union_subset ihM ihN
  | ite _ _ _ _ ihM ih₁ ih₂ | plet _ _ _ _ _ ihM ih₁ ih₂ =>
    exact Finset.union_subset (Finset.union_subset ihM ih₁) ih₂

/-- Generalized location abstraction at arbitrary binder depth `d ≤ Γ.length`. -/
theorem closeLocAt {S : StoreCtx} {Γ : Ctx} {M : Term} {A : Ty} {ℓ d : ℕ} {τ : LocTy}
    (hd : d ≤ Γ.length) (h : HasType (S.insert ℓ τ) Γ M A) :
    HasType S (Ctx.insertAt Γ d τ.toTy) (M.closeLocAt ℓ d) A := by
  induction h generalizing d with
  | skip => exact .skip
  | tt => exact .tt
  | ff => exact .ff
  | natLit n => exact .natLit n
  | @var _ i _ hi =>
    by_cases hlt : i < d
    · have hEq : (Term.var i).closeLocAt ℓ d = .var i :=
        ite_eq_left_iff.mpr fun h ↦ absurd hlt h
      rw [hEq]
      exact .var (by rwa [insertAt_getElem?_lt hd hlt])
    · have hEq : (Term.var i).closeLocAt ℓ d = .var (i + 1) :=
        ite_eq_right_iff.mpr fun h ↦ absurd h hlt
      rw [hEq]
      exact .var (by rwa [insertAt_getElem?_ge hd (Nat.le_of_not_lt hlt)])
  | @loc _ ℓ' _ hℓ' =>
    by_cases heq : ℓ' = ℓ
    · have hEq : (Term.loc ℓ').closeLocAt ℓ d = .var d :=
        ite_eq_left_iff.mpr fun h ↦ absurd heq h
      rw [hEq]
      subst heq
      rw [Finmap.lookup_insert] at hℓ'
      cases Option.some.inj hℓ'
      exact .var (insertAt_getElem?_eq hd)
    · have hEq : (Term.loc ℓ').closeLocAt ℓ d = .loc ℓ' :=
        ite_eq_right_iff.mpr fun h ↦ absurd h heq
      rw [hEq]
      rw [Finmap.lookup_insert_of_ne _ heq] at hℓ'
      exact .loc hℓ'
  | lam _ ih => exact .lam (ih (Nat.succ_le_succ hd))
  | app _ _ ihM ihN => exact .app (ihM hd) (ihN hd)
  | seq hX _ _ ihM ihN => exact .seq hX (ihM hd) (ihN hd)
  | ite hX _ _ _ ihM ih₁ ih₂ => exact .ite hX (ihM hd) (ih₁ hd) (ih₂ hd)
  | succ _ ih => exact .succ (ih hd)
  | pred _ ih => exact .pred (ih hd)
  | iszero _ ih => exact .iszero (ih hd)
  | letIn hX hY _ _ ihN ihM => exact .letIn hX hY (ihN hd) (ihM (Nat.succ_le_succ hd))
  | fix _ ih => exact .fix (ih hd)
  | newref hX _ ih => exact .newref hX (ih (Nat.succ_le_succ hd))
  | assign _ _ ihM ihN => exact .assign (ihM hd) (ihN hd)
  | deref _ ih => exact .deref (ih hd)
  | newsem hX _ ih => exact .newsem hX (ih (Nat.succ_le_succ hd))
  | grab _ ih => exact .grab (ih hd)
  | release _ ih => exact .release (ih hd)
  | mkvar _ _ ihM ihN => exact .mkvar (ihM hd) (ihN hd)
  | mksem _ _ ihM ihN => exact .mksem (ihM hd) (ihN hd)
  | plet hX hY _ _ _ ih₁ ih₂ ihM =>
    exact .plet hX hY (ih₁ hd) (ih₂ hd) (ihM (Nat.succ_le_succ (Nat.succ_le_succ hd)))

/-- Abstracting a store location `ℓ` into bound variable `0` removes `ℓ` from the store typing. -/
lemma closeLoc {S : StoreCtx} {Γ : Ctx} {M : Term} {A : Ty} {ℓ : ℕ} {τ : LocTy}
    (h : HasType (S.insert ℓ τ) Γ M A) :
    HasType S (τ.toTy :: Γ) (M.closeLoc ℓ) A :=
  h.closeLocAt (Nat.zero_le _)

/-! ### Ground value typing and canonical forms -/

/-- Every typed ground value is well-typed at its corresponding ground type. -/
lemma of_value (S : StoreCtx) (Γ : Ctx) {X : GroundTy} (v : Value X) :
    HasType S Γ v.toTerm X.toTy := by
  cases v with
  | unit => exact .skip
  | bool b => cases b <;> [exact .ff; exact .tt]
  | nat n => exact .natLit n

/-- Every well-typed ground value has a ground type. -/
lemma isGround_of_isValue {S : StoreCtx} {Γ : Ctx} {v : Term} {A : Ty}
    (hv : v.IsValue) (ht : HasType S Γ v A) : A.IsGround := by
  cases v with
  | skip | tt | ff | natLit _ => cases ht; trivial
  | _ => exact False.elim hv

/-- Canonical form for ground values of type `unit`. -/
lemma eq_skip_of_unit_value {S : StoreCtx} {Γ : Ctx} {v : Term}
    (hv : v.IsValue) (ht : HasType S Γ v .unit) : v = .skip := by
  cases v with
  | skip => rfl
  | tt | ff | natLit _ => cases ht
  | _ => exact False.elim hv

/-- Canonical form for ground values of type `bool`. -/
lemma eq_bool_of_bool_value {S : StoreCtx} {Γ : Ctx} {v : Term}
    (hv : v.IsValue) (ht : HasType S Γ v .bool) : v = .tt ∨ v = .ff := by
  cases v with
  | tt => exact Or.inl rfl
  | ff => exact Or.inr rfl
  | skip | natLit _ => cases ht
  | _ => exact False.elim hv

/-- Canonical form for ground values of type `nat`. -/
lemma eq_natLit_of_nat_value {S : StoreCtx} {Γ : Ctx} {v : Term}
    (hv : v.IsValue) (ht : HasType S Γ v .nat) : ∃ n, v = .natLit n := by
  cases v with
  | natLit n => exact ⟨n, rfl⟩
  | skip | tt | ff => cases ht
  | _ => exact False.elim hv

/-! ### Derived syntactic sugar typing rules -/

/-- Typing rule for the diverging term `bot A`. -/
lemma bot (S : StoreCtx) (Γ : Ctx) (A : Ty) : HasType S Γ (.bot A) A :=
  .fix (.lam (.var rfl))

/-- Typing rule for the derived conditional `iteRef` on references. -/
lemma iteRef {S : StoreCtx} {Γ : Ctx} {M N₁ N₂ : Term}
    (hM : HasType S Γ M .bool) (h₁ : HasType S Γ N₁ .ref) (h₂ : HasType S Γ N₂ .ref) :
    HasType S Γ (.iteRef M N₁ N₂) .ref :=
  .mkvar
    (.lam (.ite Ty.isGround_unit hM.weaken
      (.assign h₁.weaken (.var rfl)) (.assign h₂.weaken (.var rfl))))
    (.ite Ty.isGround_nat hM (.deref h₁) (.deref h₂))

/-- Typing rule for unit equality `eqUnit`. -/
lemma eqUnit {S : StoreCtx} {Γ : Ctx} {M N : Term}
    (hM : HasType S Γ M .unit) (hN : HasType S Γ N .unit) :
    HasType S Γ (.eqUnit M N) .bool :=
  .seq Ty.isGround_bool hM (.seq Ty.isGround_bool hN .tt)

/-- Typing rule for boolean equality `eqBool`. -/
lemma eqBool {S : StoreCtx} {Γ : Ctx} {M N : Term}
    (hM : HasType S Γ M .bool) (hN : HasType S Γ N .bool) :
    HasType S Γ (.eqBool M N) .bool :=
  .ite Ty.isGround_bool hM hN (.ite Ty.isGround_bool hN .ff .tt)

/-- Typing rule for the recursive natural-number equality combinator `eqNatComb`. -/
lemma eqNatComb (S : StoreCtx) (Γ : Ctx) :
    HasType S Γ .eqNatComb (.arrow .nat (.arrow .nat .bool)) :=
  .fix (.lam (.lam (.lam
    (.letIn Ty.isGround_nat Ty.isGround_bool (.var rfl)
      (.letIn Ty.isGround_nat Ty.isGround_bool (.var rfl)
        (.ite Ty.isGround_bool (.iszero (.var rfl)) (.iszero (.var rfl))
          (.ite Ty.isGround_bool (.iszero (.var rfl)) .ff
            (.app (.app (.var rfl) (.pred (.var rfl))) (.pred (.var rfl))))))))))

/-- Typing rule for natural-number equality `eqNat`. -/
lemma eqNat {S : StoreCtx} {Γ : Ctx} {M N : Term}
    (hM : HasType S Γ M .nat) (hN : HasType S Γ N .nat) :
    HasType S Γ (.eqNat M N) .bool :=
  .app (.app (eqNatComb S Γ) hM) hN

/-- Typing rule for ground-type equality `eqGround`. -/
lemma eqGround {S : StoreCtx} {Γ : Ctx} (X : GroundTy) {M N : Term}
    (hM : HasType S Γ M X.toTy) (hN : HasType S Γ N X.toTy) :
    HasType S Γ (.eqGround X M N) .bool := by
  cases X
  · exact eqUnit hM hN
  · exact eqBool hM hN
  · exact eqNat hM hN

/-- Typing rule for finite ground-value case analysis `caseOf`. -/
lemma caseOf {S : StoreCtx} {Γ : Ctx} (X Y : GroundTy) {M : Term}
    {branches : List (Value X × Term)}
    (hM : HasType S Γ M X.toTy)
    (hbr : ∀ vn ∈ branches, HasType S Γ vn.2 Y.toTy) :
    HasType S Γ (.caseOf X Y.toTy M branches) Y.toTy := by
  apply HasType.letIn (Ty.isGround_ofGroundTy X) (Ty.isGround_ofGroundTy Y) hM
  induction branches with
  | nil => exact bot S (X.toTy :: Γ) Y.toTy
  | cons hd tl ih =>
    apply HasType.ite (Ty.isGround_ofGroundTy Y)
    · exact eqGround X (.var rfl) (of_value S (X.toTy :: Γ) hd.1)
    · exact (hbr hd List.mem_cons_self).weaken
    · exact ih (fun vn hvn ↦ hbr vn (List.mem_cons_of_mem hd hvn))

/-- Typing rule for parallel composition of commands `par`. -/
lemma par {S : StoreCtx} {Γ : Ctx} {M N : Term}
    (hM : HasType S Γ M .unit) (hN : HasType S Γ N .unit) :
    HasType S Γ (.par M N) .unit :=
  .plet Ty.isGround_unit Ty.isGround_unit hM hN .skip

/-- Typing rule for the stateful encoding `pletViaState` of parallel `let` at type `nat`. -/
lemma pletViaState {S : StoreCtx} {Γ : Ctx} {Y : Ty} {N₁ N₂ M : Term}
    (hY : Y.IsGround) (h₁ : HasType S Γ N₁ .nat) (h₂ : HasType S Γ N₂ .nat)
    (hM : HasType S (.nat :: .nat :: Γ) M Y) :
    HasType S Γ (.pletViaState N₁ N₂ M) Y := by
  refine .newref hY (.newref hY (.seq hY (par ?_ ?_) ?_))
  · exact .assign (.var rfl) (h₁.rename (fun _ _ hi ↦ hi))
  · exact .assign (.var rfl) (h₂.rename (fun _ _ hi ↦ hi))
  · apply hM.subst
    intro i T hi
    match i with
    | 0 =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      exact .deref (.var rfl)
    | 1 =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      exact .deref (.var rfl)
    | k + 2 => exact .var hi

end HasType

/-! ### Fragment typing predicates -/

/-- Runtime fragment typing: `M` is well-typed in fragment `L` under store typing `S` (which must
be empty whenever `L` lacks interference). -/
@[expose] def HasRuntimeFragmentType (L : Fragment) (S : StoreCtx) (Γ : Ctx)
    (M : Term) (A : Ty) : Prop :=
  HasType S Γ M A ∧ M.InRuntimeFragment L ∧ Ctx.InFragment L Γ ∧ A.InFragment L ∧
    (L.hasInterference = false → S = ∅)

/-- Surface fragment typing: `M` is a location-free program well-typed in fragment `L`. -/
@[expose] def HasFragmentType (L : Fragment) (Γ : Ctx) (M : Term) (A : Ty) : Prop :=
  HasType ∅ Γ M A ∧ M.InFragment L ∧ Ctx.InFragment L Γ ∧ A.InFragment L

lemma hasRuntimeFragmentType_iff (L : Fragment) (S : StoreCtx) (Γ : Ctx) (M : Term) (A : Ty) :
    HasRuntimeFragmentType L S Γ M A ↔
      HasType S Γ M A ∧ M.InRuntimeFragment L ∧ Ctx.InFragment L Γ ∧ A.InFragment L ∧
        (L.hasInterference = false → S = ∅) :=
  Iff.rfl

lemma hasFragmentType_iff (L : Fragment) (Γ : Ctx) (M : Term) (A : Ty) :
    HasFragmentType L Γ M A ↔
      HasType ∅ Γ M A ∧ M.InFragment L ∧ Ctx.InFragment L Γ ∧ A.InFragment L :=
  Iff.rfl

lemma HasFragmentType.toRuntime {L : Fragment} {Γ : Ctx} {M : Term} {A : Ty}
    (h : HasFragmentType L Γ M A) : HasRuntimeFragmentType L ∅ Γ M A :=
  ⟨h.1, h.2.1.1, h.2.2.1, h.2.2.2, fun _ ↦ rfl⟩

lemma HasRuntimeFragmentType.mono {L₁ L₂ : Fragment} (hL : L₁ ≤ L₂)
    {S : StoreCtx} {Γ : Ctx} {M : Term} {A : Ty}
    (h : HasRuntimeFragmentType L₁ S Γ M A) : HasRuntimeFragmentType L₂ S Γ M A := by
  refine ⟨h.1, h.2.1.mono hL, h.2.2.1.mono hL, h.2.2.2.1.mono hL, fun h₂ ↦ h.2.2.2.2 ?_⟩
  cases h₁ : L₁.hasInterference with
  | false => rfl
  | true =>
    have := hL.1 h₁
    rw [h₂] at this
    cases this

lemma HasFragmentType.mono {L₁ L₂ : Fragment} (hL : L₁ ≤ L₂)
    {Γ : Ctx} {M : Term} {A : Ty}
    (h : HasFragmentType L₁ Γ M A) : HasFragmentType L₂ Γ M A :=
  ⟨h.1, h.2.1.mono hL, h.2.2.1.mono hL, h.2.2.2.mono hL⟩

/-! ### Typed variable-capturing program contexts -/

/-- Typing judgment `CtxHasType L Γ₀ A₀ Γ A C` for a program context `C` in fragment `L` expecting
a term of type `A₀` in context `Γ₀` and producing a term of type `A` in context `Γ`. -/
inductive CtxHasType (L : Fragment) (Γ₀ : Ctx) (A₀ : Ty) : Ctx → Ty → TermCtx → Prop
  | hole {Γ ρ} :
      (∀ i A, Γ₀[i]? = some A → Γ[ρ i]? = some A) →
      CtxHasType L Γ₀ A₀ Γ A₀ (.hole ρ)
  | skip {Γ} : CtxHasType L Γ₀ A₀ Γ .unit .skip
  | tt {Γ} : CtxHasType L Γ₀ A₀ Γ .bool .tt
  | ff {Γ} : CtxHasType L Γ₀ A₀ Γ .bool .ff
  | natLit {Γ} (n : ℕ) : CtxHasType L Γ₀ A₀ Γ .nat (.natLit n)
  | var {Γ i A} : Γ[i]? = some A → CtxHasType L Γ₀ A₀ Γ A (.var i)
  | lam {Γ A B C} :
      A.InFragment L → CtxHasType L Γ₀ A₀ (A :: Γ) B C →
      CtxHasType L Γ₀ A₀ Γ (.arrow A B) (.lam A C)
  | app {Γ A B C₁ C₂} :
      CtxHasType L Γ₀ A₀ Γ (.arrow A B) C₁ → CtxHasType L Γ₀ A₀ Γ A C₂ →
      CtxHasType L Γ₀ A₀ Γ B (.app C₁ C₂)
  | seq {Γ X C₁ C₂} (hX : X.IsGround) :
      CtxHasType L Γ₀ A₀ Γ .unit C₁ → CtxHasType L Γ₀ A₀ Γ X C₂ →
      CtxHasType L Γ₀ A₀ Γ X (.seq C₁ C₂)
  | ite {Γ X C₁ C₂ C₃} (hX : X.IsGround) :
      CtxHasType L Γ₀ A₀ Γ .bool C₁ → CtxHasType L Γ₀ A₀ Γ X C₂ →
      CtxHasType L Γ₀ A₀ Γ X C₃ → CtxHasType L Γ₀ A₀ Γ X (.ite C₁ C₂ C₃)
  | succ {Γ C} : CtxHasType L Γ₀ A₀ Γ .nat C → CtxHasType L Γ₀ A₀ Γ .nat (.succ C)
  | pred {Γ C} : CtxHasType L Γ₀ A₀ Γ .nat C → CtxHasType L Γ₀ A₀ Γ .nat (.pred C)
  | iszero {Γ C} : CtxHasType L Γ₀ A₀ Γ .nat C → CtxHasType L Γ₀ A₀ Γ .bool (.iszero C)
  | letIn {Γ X Y C₁ C₂} (hX : X.IsGround) (hY : Y.IsGround) :
      CtxHasType L Γ₀ A₀ Γ X C₁ → CtxHasType L Γ₀ A₀ (X :: Γ) Y C₂ →
      CtxHasType L Γ₀ A₀ Γ Y (.letIn C₁ C₂)
  | fix {Γ A C} : CtxHasType L Γ₀ A₀ Γ (.arrow A A) C → CtxHasType L Γ₀ A₀ Γ A (.fix C)
  | newref {Γ X n C} (hint : L.hasInterference = true) (hX : X.IsGround) :
      CtxHasType L Γ₀ A₀ (.ref :: Γ) X C → CtxHasType L Γ₀ A₀ Γ X (.newref n C)
  | assign {Γ C₁ C₂} (hint : L.hasInterference = true) :
      CtxHasType L Γ₀ A₀ Γ .ref C₁ → CtxHasType L Γ₀ A₀ Γ .nat C₂ →
      CtxHasType L Γ₀ A₀ Γ .unit (.assign C₁ C₂)
  | deref {Γ C} (hint : L.hasInterference = true) :
      CtxHasType L Γ₀ A₀ Γ .ref C → CtxHasType L Γ₀ A₀ Γ .nat (.deref C)
  | newsem {Γ X n C} (hint : L.hasInterference = true) (hX : X.IsGround) :
      CtxHasType L Γ₀ A₀ (.sem :: Γ) X C → CtxHasType L Γ₀ A₀ Γ X (.newsem n C)
  | grab {Γ C} (hint : L.hasInterference = true) :
      CtxHasType L Γ₀ A₀ Γ .sem C → CtxHasType L Γ₀ A₀ Γ .unit (.grab C)
  | release {Γ C} (hint : L.hasInterference = true) :
      CtxHasType L Γ₀ A₀ Γ .sem C → CtxHasType L Γ₀ A₀ Γ .unit (.release C)
  | mkvar {Γ C₁ C₂} (hint : L.hasInterference = true) :
      CtxHasType L Γ₀ A₀ Γ (.arrow .nat .unit) C₁ → CtxHasType L Γ₀ A₀ Γ .nat C₂ →
      CtxHasType L Γ₀ A₀ Γ .ref (.mkvar C₁ C₂)
  | mksem {Γ C₁ C₂} (hint : L.hasInterference = true) :
      CtxHasType L Γ₀ A₀ Γ .unit C₁ → CtxHasType L Γ₀ A₀ Γ .unit C₂ →
      CtxHasType L Γ₀ A₀ Γ .sem (.mksem C₁ C₂)
  | plet {Γ X Y C₁ C₂ C₃} (hpar : L.hasParallelism = true)
      (hX : X.IsGround) (hY : Y.IsGround) :
      CtxHasType L Γ₀ A₀ Γ X C₁ → CtxHasType L Γ₀ A₀ Γ X C₂ →
      CtxHasType L Γ₀ A₀ (X :: X :: Γ) Y C₃ →
      CtxHasType L Γ₀ A₀ Γ Y (.plet C₁ C₂ C₃)

namespace CtxHasType

/-- Every well-typed context in fragment `L` satisfies syntactic membership `C.InFragment L`. -/
theorem inFragment {L : Fragment} {Γ₀ Γ : Ctx} {A₀ A : Ty} {C : TermCtx}
    (h : CtxHasType L Γ₀ A₀ Γ A C) : C.InFragment L := by
  induction h with
  | hole _ | skip | tt | ff | natLit _ | var _ => trivial
  | lam hA _ ih => exact ⟨hA, ih⟩
  | app _ _ ih₁ ih₂ | seq _ _ _ ih₁ ih₂ | letIn _ _ _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | ite _ _ _ _ ih₁ ih₂ ih₃ => exact ⟨ih₁, ih₂, ih₃⟩
  | succ _ ih | pred _ ih | iszero _ ih | fix _ ih => exact ih
  | newref hint _ _ ih | deref hint _ ih | newsem hint _ _ ih
  | grab hint _ ih | release hint _ ih => exact ⟨hint, ih⟩
  | assign hint _ _ ih₁ ih₂ | mkvar hint _ _ ih₁ ih₂ | mksem hint _ _ ih₁ ih₂ =>
    exact ⟨hint, ih₁, ih₂⟩
  | plet hpar _ _ _ _ _ ih₁ ih₂ ih₃ => exact ⟨hpar, ih₁, ih₂, ih₃⟩

/-- Context typing is monotone with respect to fragment inclusion `L₁ ≤ L₂`. -/
theorem mono {L₁ L₂ : Fragment} (hL : L₁ ≤ L₂) {Γ₀ Γ : Ctx} {A₀ A : Ty} {C : TermCtx}
    (h : CtxHasType L₁ Γ₀ A₀ Γ A C) : CtxHasType L₂ Γ₀ A₀ Γ A C := by
  induction h with
  | lam hA _ ih => exact .lam (hA.mono hL) ih
  | newref hint hX _ ih => exact .newref (hL.1 hint) hX ih
  | assign hint _ _ ih₁ ih₂ => exact .assign (hL.1 hint) ih₁ ih₂
  | deref hint _ ih => exact .deref (hL.1 hint) ih
  | newsem hint hX _ ih => exact .newsem (hL.1 hint) hX ih
  | grab hint _ ih => exact .grab (hL.1 hint) ih
  | release hint _ ih => exact .release (hL.1 hint) ih
  | mkvar hint _ _ ih₁ ih₂ => exact .mkvar (hL.1 hint) ih₁ ih₂
  | mksem hint _ _ ih₁ ih₂ => exact .mksem (hL.1 hint) ih₁ ih₂
  | letIn hX hY _ _ ih₁ ih₂ => exact .letIn hX hY ih₁ ih₂
  | plet hpar hX hY _ _ _ ih₁ ih₂ ih₃ => exact .plet (hL.2 hpar) hX hY ih₁ ih₂ ih₃
  | _ => constructor <;> assumption

/-- Renaming the outer context of a typed program context preserves context typing. -/
theorem rename {L : Fragment} {Γ₀ Γ Δ : Ctx} {A₀ A : Ty} {C : TermCtx} {ρ : ℕ → ℕ}
    (hρ : ∀ i B, Γ[i]? = some B → Δ[ρ i]? = some B)
    (h : CtxHasType L Γ₀ A₀ Γ A C) : CtxHasType L Γ₀ A₀ Δ A (C.rename ρ) := by
  induction h generalizing Δ ρ with
  | hole hσ => exact .hole (fun i B hi ↦ hρ _ B (hσ i B hi))
  | skip => exact .skip
  | tt => exact .tt
  | ff => exact .ff
  | natLit n => exact .natLit n
  | var hi => exact .var (hρ _ _ hi)
  | lam hA _ ih => exact .lam hA (ih (ren_lift hρ))
  | app _ _ ih₁ ih₂ => exact .app (ih₁ hρ) (ih₂ hρ)
  | seq hX _ _ ih₁ ih₂ => exact .seq hX (ih₁ hρ) (ih₂ hρ)
  | ite hX _ _ _ ih₁ ih₂ ih₃ => exact .ite hX (ih₁ hρ) (ih₂ hρ) (ih₃ hρ)
  | succ _ ih => exact .succ (ih hρ)
  | pred _ ih => exact .pred (ih hρ)
  | iszero _ ih => exact .iszero (ih hρ)
  | letIn hX hY _ _ ih₁ ih₂ => exact .letIn hX hY (ih₁ hρ) (ih₂ (ren_lift hρ))
  | fix _ ih => exact .fix (ih hρ)
  | newref hint hX _ ih => exact .newref hint hX (ih (ren_lift hρ))
  | assign hint _ _ ih₁ ih₂ => exact .assign hint (ih₁ hρ) (ih₂ hρ)
  | deref hint _ ih => exact .deref hint (ih hρ)
  | newsem hint hX _ ih => exact .newsem hint hX (ih (ren_lift hρ))
  | grab hint _ ih => exact .grab hint (ih hρ)
  | release hint _ ih => exact .release hint (ih hρ)
  | mkvar hint _ _ ih₁ ih₂ => exact .mkvar hint (ih₁ hρ) (ih₂ hρ)
  | mksem hint _ _ ih₁ ih₂ => exact .mksem hint (ih₁ hρ) (ih₂ hρ)
  | plet hpar hX hY _ _ _ ih₁ ih₂ ih₃ =>
    exact .plet hpar hX hY (ih₁ hρ) (ih₂ hρ) (ih₃ (ren_lift (ren_lift hρ)))

/-- Plugging a well-typed term into a well-typed program context yields a well-typed term. -/
theorem plug {L : Fragment} {Γ₀ Γ : Ctx} {A₀ A : Ty} {C : TermCtx} {M : Term}
    (hC : CtxHasType L Γ₀ A₀ Γ A C) (hM : HasType ∅ Γ₀ M A₀) :
    HasType ∅ Γ (C.plug M) A := by
  induction hC with
  | hole hρ => exact hM.rename hρ
  | letIn hX hY _ _ ih₁ ih₂ => exact .letIn hX hY ih₁ ih₂
  | plet _ hX hY _ _ _ ih₁ ih₂ ih₃ => exact .plet hX hY ih₁ ih₂ ih₃
  | _ => constructor <;> assumption

/-- Plugging a surface fragment-typed term into a typed context preserves fragment typing. -/
theorem plug_fragment {L : Fragment} {Γ₀ Γ : Ctx} {A₀ A : Ty} {C : TermCtx} {M : Term}
    (hC : CtxHasType L Γ₀ A₀ Γ A C) (hM : HasFragmentType L Γ₀ M A₀)
    (hΓ : Ctx.InFragment L Γ) (hA : A.InFragment L) :
    HasFragmentType L Γ (C.plug M) A :=
  ⟨hC.plug hM.1, hC.inFragment.plug hM.2.1, hΓ, hA⟩

/-- Composition of typed program contexts preserves context typing. -/
theorem comp {L : Fragment} {Γ₀ Γ₁ Γ₂ : Ctx} {A₀ A₁ A₂ : Ty} {C₁ C₂ : TermCtx}
    (h₁ : CtxHasType L Γ₁ A₁ Γ₂ A₂ C₁) (h₂ : CtxHasType L Γ₀ A₀ Γ₁ A₁ C₂) :
    CtxHasType L Γ₀ A₀ Γ₂ A₂ (C₁.comp C₂) := by
  induction h₁ with
  | hole hρ => exact h₂.rename hρ
  | letIn hX hY _ _ ih₁ ih₂ => exact .letIn hX hY ih₁ ih₂
  | plet hpar hX hY _ _ _ ih₁ ih₂ ih₃ => exact .plet hpar hX hY ih₁ ih₂ ih₃
  | _ => constructor <;> assumption

end CtxHasType

end

end IdealizedParallelAlgol
