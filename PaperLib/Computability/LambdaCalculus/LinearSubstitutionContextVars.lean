module

public import PaperLib.Computability.LambdaCalculus.LinearSubstitutionContexts

/-!
# Context Embeddings, Free-Variable Bounds, and Value Preservation in the LSC

This module develops embeddings, variable-occurrence laws, and value preservation for the five
one-hole context grammars defined in
`PaperLib.Computability.LambdaCalculus.LinearSubstitutionContexts`:

1. **Canonical injective context embeddings**: `SubCtx.toWeakCtx`, `SubCtx.toNameCtx`,
   `NameCtx.toWeakCtx`, `CbVCtx.toWeakCtx`, and `WeakCtx.toFullCtx`, commuting with hole plugging,
   captured variables, composition, permutations, and variable swapping.
2. **Free and shallow free variables on contexts**: `fv` on all five context classes (`SubCtx`,
   `WeakCtx`, `NameCtx`, `CbVCtx`, `FullCtx`) and `ofv` on `SubCtx`, `WeakCtx`, `NameCtx`, and
   `CbVCtx`, together with upper bounds `(C.plug t).fv ⊆ t.fv ∪ C.fv`, lower bounds
   `t.fv \ C.capturedVars ⊆ (C.plug t).fv`, and exact equalities under binder disjointness.
3. **Value characterization under plugging**: `(E.plug t).IsValue ↔ E = .hole ∧ t.IsValue` for
   call-by-value applicative contexts `E : CbVCtx V`.
4. **Non-vacuity witnesses**: variable capture versus capture-disjoint plugging and value
   preservation on `V = ℕ`.

## Axioms

All results in this module rely solely on standard Lean axioms.
-/

public section

namespace LinearSubstitutionCalculus

universe u

private theorem mem_image_perm_iff {V : Type u} [DecidableEq V]
    (π : Equiv.Perm V) (S : Finset V) (x : V) :
    x ∈ S.image π ↔ π.symm x ∈ S := by
  rw [Finset.mem_image]
  exact ⟨by rintro ⟨y, hy, rfl⟩; simpa using hy, fun h => ⟨π.symm x, h, π.apply_symm_apply x⟩⟩
section Basic

variable {V : Type u} [DecidableEq V]

/-! ### 6. Canonical Context Embeddings -/

/-- Canonical embedding of substitution contexts into weak contexts. -/
def SubCtx.toWeakCtx : SubCtx V → WeakCtx V
  | .hole => .hole
  | .esub C x u => .esubL C.toWeakCtx x u

/-- Definitional unfolding of `SubCtx.toWeakCtx`. -/
theorem SubCtx.toWeakCtx_def (C : SubCtx V) :
    C.toWeakCtx = match C with
      | .hole => .hole
      | .esub C' x u => .esubL C'.toWeakCtx x u := by
  cases C <;> rfl

@[simp] theorem SubCtx.toWeakCtx_hole : (SubCtx.hole : SubCtx V).toWeakCtx = .hole := by rfl

@[simp] theorem SubCtx.toWeakCtx_esub (C : SubCtx V) (x : V) (u : Term V) :
    (SubCtx.esub C x u).toWeakCtx = .esubL C.toWeakCtx x u := by rfl

/-- Embedding `SubCtx.toWeakCtx` commutes with hole plugging. -/
@[simp] theorem SubCtx.plug_toWeakCtx (C : SubCtx V) (t : Term V) :
    C.toWeakCtx.plug t = C.plug t := by
  induction C <;> simp [*]

/-- Embedding `SubCtx.toWeakCtx` preserves captured variables. -/
@[simp] theorem SubCtx.capturedVars_toWeakCtx (C : SubCtx V) :
    C.toWeakCtx.capturedVars = C.capturedVars := by
  induction C <;> simp [*]

/-- Embedding `SubCtx.toWeakCtx` commutes with composition. -/
theorem SubCtx.toWeakCtx_comp (C₁ C₂ : SubCtx V) :
    (C₁.comp C₂).toWeakCtx = C₁.toWeakCtx.comp C₂.toWeakCtx := by
  induction C₁ <;> simp [*]

/-- Embedding `SubCtx.toWeakCtx` commutes with variable permutations. -/
theorem SubCtx.toWeakCtx_perm (π : Equiv.Perm V) (C : SubCtx V) :
    (C.perm π).toWeakCtx = C.toWeakCtx.perm π := by
  induction C <;> simp [*]

/-- Embedding `SubCtx.toWeakCtx` commutes with variable swapping. -/
theorem SubCtx.toWeakCtx_swapVar (x y : V) (C : SubCtx V) :
    (C.swapVar x y).toWeakCtx = C.toWeakCtx.swapVar x y :=
  by simp [SubCtx.swapVar_apply, WeakCtx.swapVar_apply, SubCtx.toWeakCtx_perm]

/-- Embedding `SubCtx.toWeakCtx` is injective. -/
theorem SubCtx.toWeakCtx_injective : Function.Injective (SubCtx.toWeakCtx (V := V)) := by
  intro C₁ C₂ h
  induction C₁ generalizing C₂ with
  | hole => cases C₂ <;> simp_all
  | esub C₁ x u ih =>
    cases C₂ with
    | hole => simp at h
    | esub C₂ y v =>
      injection h with hC hx hu; subst hx hu; rw [ih hC]

/-- Canonical embedding of substitution contexts into call-by-name contexts. -/
def SubCtx.toNameCtx : SubCtx V → NameCtx V
  | .hole => .hole
  | .esub C x u => .esubL C.toNameCtx x u

/-- Definitional unfolding of `SubCtx.toNameCtx`. -/
theorem SubCtx.toNameCtx_def (C : SubCtx V) :
    C.toNameCtx = match C with
      | .hole => .hole
      | .esub C' x u => .esubL C'.toNameCtx x u := by
  cases C <;> rfl

@[simp] theorem SubCtx.toNameCtx_hole : (SubCtx.hole : SubCtx V).toNameCtx = .hole := by rfl

@[simp] theorem SubCtx.toNameCtx_esub (C : SubCtx V) (x : V) (u : Term V) :
    (SubCtx.esub C x u).toNameCtx = .esubL C.toNameCtx x u := by rfl

/-- Embedding `SubCtx.toNameCtx` commutes with hole plugging. -/
@[simp] theorem SubCtx.plug_toNameCtx (C : SubCtx V) (t : Term V) :
    C.toNameCtx.plug t = C.plug t := by
  induction C <;> simp [*]

/-- Embedding `SubCtx.toNameCtx` preserves captured variables. -/
@[simp] theorem SubCtx.capturedVars_toNameCtx (C : SubCtx V) :
    C.toNameCtx.capturedVars = C.capturedVars := by
  induction C <;> simp [*]

/-- Embedding `SubCtx.toNameCtx` commutes with composition. -/
theorem SubCtx.toNameCtx_comp (C₁ C₂ : SubCtx V) :
    (C₁.comp C₂).toNameCtx = C₁.toNameCtx.comp C₂.toNameCtx := by
  induction C₁ <;> simp [*]

/-- Embedding `SubCtx.toNameCtx` commutes with variable permutations. -/
theorem SubCtx.toNameCtx_perm (π : Equiv.Perm V) (C : SubCtx V) :
    (C.perm π).toNameCtx = C.toNameCtx.perm π := by
  induction C <;> simp [*]

/-- Embedding `SubCtx.toNameCtx` commutes with variable swapping. -/
theorem SubCtx.toNameCtx_swapVar (x y : V) (C : SubCtx V) :
    (C.swapVar x y).toNameCtx = C.toNameCtx.swapVar x y :=
  by simp [SubCtx.swapVar_apply, NameCtx.swapVar_apply, SubCtx.toNameCtx_perm]

/-- Embedding `SubCtx.toNameCtx` is injective. -/
theorem SubCtx.toNameCtx_injective : Function.Injective (SubCtx.toNameCtx (V := V)) := by
  intro C₁ C₂ h
  induction C₁ generalizing C₂ with
  | hole => cases C₂ <;> simp_all
  | esub C₁ x u ih =>
    cases C₂ with
    | hole => simp at h
    | esub C₂ y v =>
      injection h with hC hx hu; subst hx hu; rw [ih hC]

/-- Canonical embedding of call-by-name contexts into weak contexts. -/
def NameCtx.toWeakCtx : NameCtx V → WeakCtx V
  | .hole => .hole
  | .appL C u => .appL C.toWeakCtx u
  | .esubL C x u => .esubL C.toWeakCtx x u

/-- Definitional unfolding of `NameCtx.toWeakCtx`. -/
theorem NameCtx.toWeakCtx_def (C : NameCtx V) :
    C.toWeakCtx = match C with
      | .hole => .hole
      | .appL C' u => .appL C'.toWeakCtx u
      | .esubL C' x u => .esubL C'.toWeakCtx x u := by
  cases C <;> rfl

@[simp] theorem NameCtx.toWeakCtx_hole : (NameCtx.hole : NameCtx V).toWeakCtx = .hole := by rfl

@[simp] theorem NameCtx.toWeakCtx_appL (C : NameCtx V) (u : Term V) :
    (NameCtx.appL C u).toWeakCtx = .appL C.toWeakCtx u := by rfl

@[simp] theorem NameCtx.toWeakCtx_esubL (C : NameCtx V) (x : V) (u : Term V) :
    (NameCtx.esubL C x u).toWeakCtx = .esubL C.toWeakCtx x u := by rfl

/-- Embedding `NameCtx.toWeakCtx` commutes with hole plugging. -/
@[simp] theorem NameCtx.plug_toWeakCtx (C : NameCtx V) (t : Term V) :
    C.toWeakCtx.plug t = C.plug t := by
  induction C <;> simp [*]

/-- Embedding `NameCtx.toWeakCtx` preserves captured variables. -/
@[simp] theorem NameCtx.capturedVars_toWeakCtx (C : NameCtx V) :
    C.toWeakCtx.capturedVars = C.capturedVars := by
  induction C <;> simp [*]

/-- Embedding `NameCtx.toWeakCtx` commutes with composition. -/
theorem NameCtx.toWeakCtx_comp (C₁ C₂ : NameCtx V) :
    (C₁.comp C₂).toWeakCtx = C₁.toWeakCtx.comp C₂.toWeakCtx := by
  induction C₁ <;> simp [*]

/-- Embedding `NameCtx.toWeakCtx` commutes with variable permutations. -/
theorem NameCtx.toWeakCtx_perm (π : Equiv.Perm V) (C : NameCtx V) :
    (C.perm π).toWeakCtx = C.toWeakCtx.perm π := by
  induction C <;> simp [*]

/-- Embedding `NameCtx.toWeakCtx` commutes with variable swapping. -/
theorem NameCtx.toWeakCtx_swapVar (x y : V) (C : NameCtx V) :
    (C.swapVar x y).toWeakCtx = C.toWeakCtx.swapVar x y :=
  by simp [NameCtx.swapVar_apply, WeakCtx.swapVar_apply, NameCtx.toWeakCtx_perm]

/-- Embedding `NameCtx.toWeakCtx` is injective. -/
theorem NameCtx.toWeakCtx_injective : Function.Injective (NameCtx.toWeakCtx (V := V)) := by
  intro C₁ C₂ h
  induction C₁ generalizing C₂ with
  | hole => cases C₂ <;> simp_all
  | appL C₁ u ih =>
    cases C₂ with
    | appL C₂ v => injection h with hC hu; subst hu; rw [ih hC]
    | _ => simp at h
  | esubL C₁ x u ih =>
    cases C₂ with
    | esubL C₂ y v => injection h with hC hx hu; subst hx hu; rw [ih hC]
    | _ => simp at h

/-- Factoring `SubCtx.toWeakCtx` through `SubCtx.toNameCtx` and `NameCtx.toWeakCtx` commutes. -/
theorem NameCtx.toWeakCtx_toNameCtx (C : SubCtx V) :
    C.toNameCtx.toWeakCtx = C.toWeakCtx := by
  induction C <;> simp [*]

/-- Canonical embedding of call-by-value applicative contexts into weak contexts. -/
def CbVCtx.toWeakCtx : CbVCtx V → WeakCtx V
  | .hole => .hole
  | .appL C u => .appL C.toWeakCtx u
  | .appR t C => .appR t C.toWeakCtx

/-- Definitional unfolding of `CbVCtx.toWeakCtx`. -/
theorem CbVCtx.toWeakCtx_def (C : CbVCtx V) :
    C.toWeakCtx = match C with
      | .hole => .hole
      | .appL C' u => .appL C'.toWeakCtx u
      | .appR t C' => .appR t C'.toWeakCtx := by
  cases C <;> rfl

@[simp] theorem CbVCtx.toWeakCtx_hole : (CbVCtx.hole : CbVCtx V).toWeakCtx = .hole := by rfl

@[simp] theorem CbVCtx.toWeakCtx_appL (C : CbVCtx V) (u : Term V) :
    (CbVCtx.appL C u).toWeakCtx = .appL C.toWeakCtx u := by rfl

@[simp] theorem CbVCtx.toWeakCtx_appR (t : Term V) (C : CbVCtx V) :
    (CbVCtx.appR t C).toWeakCtx = .appR t C.toWeakCtx := by rfl

/-- Embedding `CbVCtx.toWeakCtx` commutes with hole plugging. -/
@[simp] theorem CbVCtx.plug_toWeakCtx (C : CbVCtx V) (t : Term V) :
    C.toWeakCtx.plug t = C.plug t := by
  induction C <;> simp [*]

/-- Embedding `CbVCtx.toWeakCtx` preserves captured variables. -/
@[simp] theorem CbVCtx.capturedVars_toWeakCtx (C : CbVCtx V) :
    C.toWeakCtx.capturedVars = C.capturedVars := by
  induction C <;> simp [*]

/-- Embedding `CbVCtx.toWeakCtx` commutes with composition. -/
theorem CbVCtx.toWeakCtx_comp (C₁ C₂ : CbVCtx V) :
    (C₁.comp C₂).toWeakCtx = C₁.toWeakCtx.comp C₂.toWeakCtx := by
  induction C₁ <;> simp [*]

/-- Embedding `CbVCtx.toWeakCtx` commutes with variable permutations. -/
theorem CbVCtx.toWeakCtx_perm (π : Equiv.Perm V) (C : CbVCtx V) :
    (C.perm π).toWeakCtx = C.toWeakCtx.perm π := by
  induction C <;> simp [*]

/-- Embedding `CbVCtx.toWeakCtx` commutes with variable swapping. -/
theorem CbVCtx.toWeakCtx_swapVar (x y : V) (C : CbVCtx V) :
    (C.swapVar x y).toWeakCtx = C.toWeakCtx.swapVar x y :=
  by simp [CbVCtx.swapVar_apply, WeakCtx.swapVar_apply, CbVCtx.toWeakCtx_perm]

/-- Embedding `CbVCtx.toWeakCtx` is injective. -/
theorem CbVCtx.toWeakCtx_injective : Function.Injective (CbVCtx.toWeakCtx (V := V)) := by
  intro C₁ C₂ h
  induction C₁ generalizing C₂ with
  | hole => cases C₂ <;> simp_all
  | appL C₁ u ih =>
    cases C₂ with
    | appL C₂ v => injection h with hC hu; subst hu; rw [ih hC]
    | _ => simp at h
  | appR t C₁ ih =>
    cases C₂ with
    | appR s C₂ => injection h with ht hC; subst ht; rw [ih hC]
    | _ => simp at h

/-- Canonical embedding of weak contexts into full contexts. -/
def WeakCtx.toFullCtx : WeakCtx V → FullCtx V
  | .hole => .hole
  | .appL C u => .appL C.toFullCtx u
  | .appR t C => .appR t C.toFullCtx
  | .esubL C x u => .esubL C.toFullCtx x u
  | .esubR t x C => .esubR t x C.toFullCtx

/-- Definitional unfolding of `WeakCtx.toFullCtx`. -/
theorem WeakCtx.toFullCtx_def (C : WeakCtx V) :
    C.toFullCtx = match C with
      | .hole => .hole
      | .appL C' u => .appL C'.toFullCtx u
      | .appR t C' => .appR t C'.toFullCtx
      | .esubL C' x u => .esubL C'.toFullCtx x u
      | .esubR t x C' => .esubR t x C'.toFullCtx := by
  cases C <;> rfl

@[simp] theorem WeakCtx.toFullCtx_hole : (WeakCtx.hole : WeakCtx V).toFullCtx = .hole := by rfl

@[simp] theorem WeakCtx.toFullCtx_appL (C : WeakCtx V) (u : Term V) :
    (WeakCtx.appL C u).toFullCtx = .appL C.toFullCtx u := by rfl

@[simp] theorem WeakCtx.toFullCtx_appR (t : Term V) (C : WeakCtx V) :
    (WeakCtx.appR t C).toFullCtx = .appR t C.toFullCtx := by rfl

@[simp] theorem WeakCtx.toFullCtx_esubL (C : WeakCtx V) (x : V) (u : Term V) :
    (WeakCtx.esubL C x u).toFullCtx = .esubL C.toFullCtx x u := by rfl

@[simp] theorem WeakCtx.toFullCtx_esubR (t : Term V) (x : V) (C : WeakCtx V) :
    (WeakCtx.esubR t x C).toFullCtx = .esubR t x C.toFullCtx := by rfl

/-- Embedding `WeakCtx.toFullCtx` commutes with hole plugging. -/
@[simp] theorem WeakCtx.plug_toFullCtx (C : WeakCtx V) (t : Term V) :
    C.toFullCtx.plug t = C.plug t := by
  induction C <;> simp [*]

/-- Embedding `WeakCtx.toFullCtx` preserves captured variables. -/
@[simp] theorem WeakCtx.capturedVars_toFullCtx (C : WeakCtx V) :
    C.toFullCtx.capturedVars = C.capturedVars := by
  induction C <;> simp [*]

/-- Embedding `WeakCtx.toFullCtx` commutes with composition. -/
theorem WeakCtx.toFullCtx_comp (C₁ C₂ : WeakCtx V) :
    (C₁.comp C₂).toFullCtx = C₁.toFullCtx.comp C₂.toFullCtx := by
  induction C₁ <;> simp [*]

/-- Embedding `WeakCtx.toFullCtx` commutes with variable permutations. -/
theorem WeakCtx.toFullCtx_perm (π : Equiv.Perm V) (C : WeakCtx V) :
    (C.perm π).toFullCtx = C.toFullCtx.perm π := by
  induction C <;> simp [*]

/-- Embedding `WeakCtx.toFullCtx` commutes with variable swapping. -/
theorem WeakCtx.toFullCtx_swapVar (x y : V) (C : WeakCtx V) :
    (C.swapVar x y).toFullCtx = C.toFullCtx.swapVar x y :=
  by simp [WeakCtx.swapVar_apply, FullCtx.swapVar_apply, WeakCtx.toFullCtx_perm]

/-- Embedding `WeakCtx.toFullCtx` is injective. -/
theorem WeakCtx.toFullCtx_injective : Function.Injective (WeakCtx.toFullCtx (V := V)) := by
  intro C₁ C₂ h
  induction C₁ generalizing C₂ with
  | hole => cases C₂ <;> simp_all
  | appL C₁ u ih =>
    cases C₂ with
    | appL C₂ v => injection h with hC hu; subst hu; rw [ih hC]
    | _ => simp at h
  | appR t C₁ ih =>
    cases C₂ with
    | appR s C₂ => injection h with ht hC; subst ht; rw [ih hC]
    | _ => simp at h
  | esubL C₁ x u ih =>
    cases C₂ with
    | esubL C₂ y v => injection h with hC hx hu; subst hx hu; rw [ih hC]
    | _ => simp at h
  | esubR t x C₁ ih =>
    cases C₂ with
    | esubR s y C₂ => injection h with ht hx hC; subst ht hx; rw [ih hC]
    | _ => simp at h

end Basic

/-! ### 7. Free Variables, Shallow Free Variables, and Occurrence Bounds -/

section InfiniteVars

variable {V : Type u} [DecidableEq V]

private theorem erase_subset_union_erase {A B C : Finset V} (x : V) (h : A ⊆ B ∪ C) :
    A.erase x ⊆ B ∪ C.erase x := by
  intro z hz
  rcases Finset.mem_erase.mp hz with ⟨hzx, hzA⟩
  rcases Finset.mem_union.mp (h hzA) with hzB | hzC
  · exact Finset.mem_union_left _ hzB
  · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hzx, hzC⟩)

private theorem erase_union_subset_union {A B C D : Finset V} (x : V) (h : A ⊆ B ∪ C) :
    A.erase x ∪ D ⊆ B ∪ (C.erase x ∪ D) :=
  (Finset.union_subset_union_left (erase_subset_union_erase x h)).trans
    (Finset.union_assoc _ _ _).subset

private theorem sdiff_insert_subset_erase {A B C : Finset V} (x : V) (h : A \ B ⊆ C) :
    A \ insert x B ⊆ C.erase x := by
  intro z hz
  rcases Finset.mem_sdiff.mp hz with ⟨hzA, hzxB⟩
  rw [Finset.mem_insert, not_or] at hzxB
  exact Finset.mem_erase.mpr ⟨hzxB.1, h (Finset.mem_sdiff.mpr ⟨hzA, hzxB.2⟩)⟩

private theorem erase_union_of_disjoint_insert {A B C K : Finset V} (x : V)
    (hdisj : Disjoint (insert x K) A)
    (ih : Disjoint K A → B = A ∪ C) :
    B.erase x = A ∪ C.erase x := by
  rw [Finset.disjoint_insert_left] at hdisj
  rw [ih hdisj.2]; ext z; by_cases hzx : z = x <;> simp [hzx, hdisj.1]

variable [Infinite V]

namespace SubCtx

/-- Free variables of a substitution context. -/
def fv : SubCtx V → Finset V
  | .hole => ∅
  | .esub C x u => C.fv.erase x ∪ u.fv

/-- Definitional unfolding of `SubCtx.fv`. -/
theorem fv_def (C : SubCtx V) :
    C.fv = match C with
      | .hole => ∅
      | .esub C' x u => C'.fv.erase x ∪ u.fv := by
  cases C <;> rfl

@[simp] theorem fv_hole : (SubCtx.hole : SubCtx V).fv = ∅ := by rfl

@[simp] theorem fv_esub (C : SubCtx V) (x : V) (u : Term V) :
    (SubCtx.esub C x u).fv = C.fv.erase x ∪ u.fv := by rfl

/-- Shallow (open) free variables of a substitution context. -/
def ofv : SubCtx V → Finset V
  | .hole => ∅
  | .esub C x u => C.ofv.erase x ∪ u.ofv

/-- Definitional unfolding of `SubCtx.ofv`. -/
theorem ofv_def (C : SubCtx V) :
    C.ofv = match C with
      | .hole => ∅
      | .esub C' x u => C'.ofv.erase x ∪ u.ofv := by
  cases C <;> rfl

@[simp] theorem ofv_hole : (SubCtx.hole : SubCtx V).ofv = ∅ := by rfl

@[simp] theorem ofv_esub (C : SubCtx V) (x : V) (u : Term V) :
    (SubCtx.esub C x u).ofv = C.ofv.erase x ∪ u.ofv := by rfl

/-- Every shallow free variable of a substitution context is a free variable. -/
theorem ofv_subset_fv (C : SubCtx V) : C.ofv ⊆ C.fv := by
  induction C with
  | hole => exact Finset.Subset.rfl
  | esub C x u ih =>
    exact Finset.union_subset_union (Finset.erase_subset_erase x ih) u.ofv_subset_fv

/-- Free variables of a substitution context transform equivariantly under permutations. -/
theorem fv_perm (π : Equiv.Perm V) (C : SubCtx V) : (C.perm π).fv = C.fv.image π := by
  induction C <;> simp [*, Term.fv_perm, Finset.image_union, Finset.image_erase π.injective]

/-- Membership of a variable in `(C.perm π).fv`. -/
@[simp] theorem mem_fv_perm_iff (π : Equiv.Perm V) (C : SubCtx V) (x : V) :
    x ∈ (C.perm π).fv ↔ π.symm x ∈ C.fv := by
  rw [fv_perm, mem_image_perm_iff]

/-- Shallow free variables of a substitution context transform equivariantly under permutations. -/
theorem ofv_perm (π : Equiv.Perm V) (C : SubCtx V) : (C.perm π).ofv = C.ofv.image π := by
  induction C <;> simp [*, Term.ofv_perm, Finset.image_union, Finset.image_erase π.injective]

/-- Membership of a variable in `(C.perm π).ofv`. -/
@[simp] theorem mem_ofv_perm_iff (π : Equiv.Perm V) (C : SubCtx V) (x : V) :
    x ∈ (C.perm π).ofv ↔ π.symm x ∈ C.ofv := by
  rw [ofv_perm, mem_image_perm_iff]

/-- Free variables of `C.plug t` are contained in `t.fv ∪ C.fv`. -/
theorem fv_plug_subset (C : SubCtx V) (t : Term V) : (C.plug t).fv ⊆ t.fv ∪ C.fv := by
  induction C with
  | hole => simp
  | esub C x u ih => simpa using erase_union_subset_union x ih

/-- Free variables of `t` not captured by `C` remain free in `C.plug t`. -/
theorem fv_sdiff_capturedVars_subset (C : SubCtx V) (t : Term V) :
    t.fv \ C.capturedVars ⊆ (C.plug t).fv := by
  induction C with
  | hole => simp
  | esub C x u ih =>
    simpa using (sdiff_insert_subset_erase x ih).trans Finset.subset_union_left

/-- When `C.capturedVars` is disjoint from `t.fv`, `(C.plug t).fv = t.fv ∪ C.fv`. -/
theorem fv_plug_of_disjoint (C : SubCtx V) (t : Term V)
    (h : Disjoint C.capturedVars t.fv) : (C.plug t).fv = t.fv ∪ C.fv := by
  induction C with
  | hole => simp
  | esub C x u ih =>
    simp only [plug_esub, Term.fv_esub, capturedVars_esub, fv_esub] at h ⊢
    rw [erase_union_of_disjoint_insert x h ih, Finset.union_assoc]

/-- Shallow free variables of `C.plug t` are contained in `t.ofv ∪ C.ofv`. -/
theorem ofv_plug_subset (C : SubCtx V) (t : Term V) : (C.plug t).ofv ⊆ t.ofv ∪ C.ofv := by
  induction C with
  | hole => simp
  | esub C x u ih => simpa using erase_union_subset_union x ih

/-- Shallow free variables of `t` not captured by `C` remain shallow-free in `C.plug t`. -/
theorem ofv_sdiff_capturedVars_subset (C : SubCtx V) (t : Term V) :
    t.ofv \ C.capturedVars ⊆ (C.plug t).ofv := by
  induction C with
  | hole => simp
  | esub C x u ih =>
    simpa using (sdiff_insert_subset_erase x ih).trans Finset.subset_union_left

/-- When `C.capturedVars` is disjoint from `t.ofv`, `(C.plug t).ofv = t.ofv ∪ C.ofv`. -/
theorem ofv_plug_of_disjoint (C : SubCtx V) (t : Term V)
    (h : Disjoint C.capturedVars t.ofv) : (C.plug t).ofv = t.ofv ∪ C.ofv := by
  induction C with
  | hole => simp
  | esub C x u ih =>
    simp only [plug_esub, Term.ofv_esub, capturedVars_esub, ofv_esub] at h ⊢
    rw [erase_union_of_disjoint_insert x h ih, Finset.union_assoc]

/-- Any shallow free variable of `t` not captured by `C` is a shallow free variable of
`C.plug t`. -/
theorem mem_ofv_plug_of_notMem_capturedVars {C : SubCtx V} {t : Term V} {x : V}
    (hxt : x ∈ t.ofv) (hxC : x ∉ C.capturedVars) : x ∈ (C.plug t).ofv :=
  C.ofv_sdiff_capturedVars_subset t (Finset.mem_sdiff.mpr ⟨hxt, hxC⟩)

end SubCtx

namespace WeakCtx

/-- Free variables of a weak context. -/
def fv : WeakCtx V → Finset V
  | .hole => ∅
  | .appL C u => C.fv ∪ u.fv
  | .appR t C => t.fv ∪ C.fv
  | .esubL C x u => C.fv.erase x ∪ u.fv
  | .esubR t x C => t.fv.erase x ∪ C.fv

/-- Definitional unfolding of `WeakCtx.fv`. -/
theorem fv_def (C : WeakCtx V) :
    C.fv = match C with
      | .hole => ∅
      | .appL C' u => C'.fv ∪ u.fv
      | .appR t C' => t.fv ∪ C'.fv
      | .esubL C' x u => C'.fv.erase x ∪ u.fv
      | .esubR t x C' => t.fv.erase x ∪ C'.fv := by
  cases C <;> rfl

@[simp] theorem fv_hole : (WeakCtx.hole : WeakCtx V).fv = ∅ := by rfl

@[simp] theorem fv_appL (C : WeakCtx V) (u : Term V) :
    (WeakCtx.appL C u).fv = C.fv ∪ u.fv := by rfl

@[simp] theorem fv_appR (t : Term V) (C : WeakCtx V) :
    (WeakCtx.appR t C).fv = t.fv ∪ C.fv := by rfl

@[simp] theorem fv_esubL (C : WeakCtx V) (x : V) (u : Term V) :
    (WeakCtx.esubL C x u).fv = C.fv.erase x ∪ u.fv := by rfl

@[simp] theorem fv_esubR (t : Term V) (x : V) (C : WeakCtx V) :
    (WeakCtx.esubR t x C).fv = t.fv.erase x ∪ C.fv := by rfl

/-- Shallow (open) free variables of a weak context. -/
def ofv : WeakCtx V → Finset V
  | .hole => ∅
  | .appL C u => C.ofv ∪ u.ofv
  | .appR t C => t.ofv ∪ C.ofv
  | .esubL C x u => C.ofv.erase x ∪ u.ofv
  | .esubR t x C => t.ofv.erase x ∪ C.ofv

/-- Definitional unfolding of `WeakCtx.ofv`. -/
theorem ofv_def (C : WeakCtx V) :
    C.ofv = match C with
      | .hole => ∅
      | .appL C' u => C'.ofv ∪ u.ofv
      | .appR t C' => t.ofv ∪ C'.ofv
      | .esubL C' x u => C'.ofv.erase x ∪ u.ofv
      | .esubR t x C' => t.ofv.erase x ∪ C'.ofv := by
  cases C <;> rfl

@[simp] theorem ofv_hole : (WeakCtx.hole : WeakCtx V).ofv = ∅ := by rfl

@[simp] theorem ofv_appL (C : WeakCtx V) (u : Term V) :
    (WeakCtx.appL C u).ofv = C.ofv ∪ u.ofv := by rfl

@[simp] theorem ofv_appR (t : Term V) (C : WeakCtx V) :
    (WeakCtx.appR t C).ofv = t.ofv ∪ C.ofv := by rfl

@[simp] theorem ofv_esubL (C : WeakCtx V) (x : V) (u : Term V) :
    (WeakCtx.esubL C x u).ofv = C.ofv.erase x ∪ u.ofv := by rfl

@[simp] theorem ofv_esubR (t : Term V) (x : V) (C : WeakCtx V) :
    (WeakCtx.esubR t x C).ofv = t.ofv.erase x ∪ C.ofv := by rfl

/-- Every shallow free variable of a weak context is a free variable. -/
theorem ofv_subset_fv (C : WeakCtx V) : C.ofv ⊆ C.fv := by
  induction C with
  | hole => exact Finset.Subset.rfl
  | appL _ u ih => exact Finset.union_subset_union ih u.ofv_subset_fv
  | appR s _ ih => exact Finset.union_subset_union s.ofv_subset_fv ih
  | esubL _ x u ih =>
    exact Finset.union_subset_union (Finset.erase_subset_erase x ih) u.ofv_subset_fv
  | esubR s x _ ih =>
    exact Finset.union_subset_union (Finset.erase_subset_erase x s.ofv_subset_fv) ih

/-- Free variables of a weak context transform equivariantly under permutations. -/
theorem fv_perm (π : Equiv.Perm V) (C : WeakCtx V) : (C.perm π).fv = C.fv.image π := by
  induction C <;> simp [*, Term.fv_perm, Finset.image_union, Finset.image_erase π.injective]

/-- Membership of a variable in `(C.perm π).fv`. -/
@[simp] theorem mem_fv_perm_iff (π : Equiv.Perm V) (C : WeakCtx V) (x : V) :
    x ∈ (C.perm π).fv ↔ π.symm x ∈ C.fv := by
  rw [fv_perm, mem_image_perm_iff]

/-- Shallow free variables of a weak context transform equivariantly under permutations. -/
theorem ofv_perm (π : Equiv.Perm V) (C : WeakCtx V) : (C.perm π).ofv = C.ofv.image π := by
  induction C <;> simp [*, Term.ofv_perm, Finset.image_union, Finset.image_erase π.injective]

/-- Membership of a variable in `(C.perm π).ofv`. -/
@[simp] theorem mem_ofv_perm_iff (π : Equiv.Perm V) (C : WeakCtx V) (x : V) :
    x ∈ (C.perm π).ofv ↔ π.symm x ∈ C.ofv := by
  rw [ofv_perm, mem_image_perm_iff]

/-- Free variables of `C.plug t` are contained in `t.fv ∪ C.fv`. -/
theorem fv_plug_subset (C : WeakCtx V) (t : Term V) : (C.plug t).fv ⊆ t.fv ∪ C.fv := by
  induction C with
  | hole => simp
  | appL _ u ih =>
    simpa using (Finset.union_subset_union_left ih).trans (Finset.union_assoc _ _ _).subset
  | appR s _ ih =>
    simpa using (Finset.union_subset_union_right ih).trans
      (Finset.union_left_comm _ _ _).subset
  | esubL _ x u ih => simpa using erase_union_subset_union x ih
  | esubR s x _ ih =>
    simpa using (Finset.union_subset_union_right ih).trans
      (Finset.union_left_comm _ _ _).subset

/-- Free variables of `t` not captured by `C` remain free in `C.plug t`. -/
theorem fv_sdiff_capturedVars_subset (C : WeakCtx V) (t : Term V) :
    t.fv \ C.capturedVars ⊆ (C.plug t).fv := by
  induction C with
  | hole => simp
  | appL _ _ ih => simpa using ih.trans Finset.subset_union_left
  | appR _ _ ih => simpa using ih.trans Finset.subset_union_right
  | esubL _ x _ ih =>
    simpa using (sdiff_insert_subset_erase x ih).trans Finset.subset_union_left
  | esubR _ _ _ ih => simpa using ih.trans Finset.subset_union_right

/-- When `C.capturedVars` is disjoint from `t.fv`, `(C.plug t).fv = t.fv ∪ C.fv`. -/
theorem fv_plug_of_disjoint (C : WeakCtx V) (t : Term V)
    (h : Disjoint C.capturedVars t.fv) : (C.plug t).fv = t.fv ∪ C.fv := by
  induction C with
  | hole => simp
  | appL _ u ih => simp [ih (by simpa using h), Finset.union_assoc]
  | appR s _ ih => simp [ih (by simpa using h), Finset.union_left_comm]
  | esubL _ x u ih =>
    simp only [plug_esubL, Term.fv_esub, capturedVars_esubL, fv_esubL] at h ⊢
    rw [erase_union_of_disjoint_insert x h ih, Finset.union_assoc]
  | esubR s x _ ih => simp [ih (by simpa using h), Finset.union_left_comm]

/-- Shallow free variables of `C.plug t` are contained in `t.ofv ∪ C.ofv`. -/
theorem ofv_plug_subset (C : WeakCtx V) (t : Term V) : (C.plug t).ofv ⊆ t.ofv ∪ C.ofv := by
  induction C with
  | hole => simp
  | appL _ u ih =>
    simpa using (Finset.union_subset_union_left ih).trans (Finset.union_assoc _ _ _).subset
  | appR s _ ih =>
    simpa using (Finset.union_subset_union_right ih).trans
      (Finset.union_left_comm _ _ _).subset
  | esubL _ x u ih => simpa using erase_union_subset_union x ih
  | esubR s x _ ih =>
    simpa using (Finset.union_subset_union_right ih).trans
      (Finset.union_left_comm _ _ _).subset

/-- Shallow free variables of `t` not captured by `C` remain shallow-free in `C.plug t`. -/
theorem ofv_sdiff_capturedVars_subset (C : WeakCtx V) (t : Term V) :
    t.ofv \ C.capturedVars ⊆ (C.plug t).ofv := by
  induction C with
  | hole => simp
  | appL _ _ ih => simpa using ih.trans Finset.subset_union_left
  | appR _ _ ih => simpa using ih.trans Finset.subset_union_right
  | esubL _ x _ ih =>
    simpa using (sdiff_insert_subset_erase x ih).trans Finset.subset_union_left
  | esubR _ _ _ ih => simpa using ih.trans Finset.subset_union_right

/-- When `C.capturedVars` is disjoint from `t.ofv`, `(C.plug t).ofv = t.ofv ∪ C.ofv`. -/
theorem ofv_plug_of_disjoint (C : WeakCtx V) (t : Term V)
    (h : Disjoint C.capturedVars t.ofv) : (C.plug t).ofv = t.ofv ∪ C.ofv := by
  induction C with
  | hole => simp
  | appL _ u ih => simp [ih (by simpa using h), Finset.union_assoc]
  | appR s _ ih => simp [ih (by simpa using h), Finset.union_left_comm]
  | esubL _ x u ih =>
    simp only [plug_esubL, Term.ofv_esub, capturedVars_esubL, ofv_esubL] at h ⊢
    rw [erase_union_of_disjoint_insert x h ih, Finset.union_assoc]
  | esubR s x _ ih => simp [ih (by simpa using h), Finset.union_left_comm]

/-- Any shallow free variable of `t` not captured by `C` is a shallow free variable of
`C.plug t`. -/
theorem mem_ofv_plug_of_notMem_capturedVars {C : WeakCtx V} {t : Term V} {x : V}
    (hxt : x ∈ t.ofv) (hxC : x ∉ C.capturedVars) : x ∈ (C.plug t).ofv :=
  C.ofv_sdiff_capturedVars_subset t (Finset.mem_sdiff.mpr ⟨hxt, hxC⟩)

end WeakCtx

namespace NameCtx

/-- Free variables of a call-by-name context. -/
def fv : NameCtx V → Finset V
  | .hole => ∅
  | .appL C u => C.fv ∪ u.fv
  | .esubL C x u => C.fv.erase x ∪ u.fv

/-- Definitional unfolding of `NameCtx.fv`. -/
theorem fv_def (C : NameCtx V) :
    C.fv = match C with
      | .hole => ∅
      | .appL C' u => C'.fv ∪ u.fv
      | .esubL C' x u => C'.fv.erase x ∪ u.fv := by
  cases C <;> rfl

@[simp] theorem fv_hole : (NameCtx.hole : NameCtx V).fv = ∅ := by rfl

@[simp] theorem fv_appL (C : NameCtx V) (u : Term V) :
    (NameCtx.appL C u).fv = C.fv ∪ u.fv := by rfl

@[simp] theorem fv_esubL (C : NameCtx V) (x : V) (u : Term V) :
    (NameCtx.esubL C x u).fv = C.fv.erase x ∪ u.fv := by rfl

/-- Shallow (open) free variables of a call-by-name context. -/
def ofv : NameCtx V → Finset V
  | .hole => ∅
  | .appL C u => C.ofv ∪ u.ofv
  | .esubL C x u => C.ofv.erase x ∪ u.ofv

/-- Definitional unfolding of `NameCtx.ofv`. -/
theorem ofv_def (C : NameCtx V) :
    C.ofv = match C with
      | .hole => ∅
      | .appL C' u => C'.ofv ∪ u.ofv
      | .esubL C' x u => C'.ofv.erase x ∪ u.ofv := by
  cases C <;> rfl

@[simp] theorem ofv_hole : (NameCtx.hole : NameCtx V).ofv = ∅ := by rfl

@[simp] theorem ofv_appL (C : NameCtx V) (u : Term V) :
    (NameCtx.appL C u).ofv = C.ofv ∪ u.ofv := by rfl

@[simp] theorem ofv_esubL (C : NameCtx V) (x : V) (u : Term V) :
    (NameCtx.esubL C x u).ofv = C.ofv.erase x ∪ u.ofv := by rfl

/-- Every shallow free variable of a call-by-name context is a free variable. -/
theorem ofv_subset_fv (C : NameCtx V) : C.ofv ⊆ C.fv := by
  induction C with
  | hole => exact Finset.Subset.rfl
  | appL _ u ih => exact Finset.union_subset_union ih u.ofv_subset_fv
  | esubL _ x u ih =>
    exact Finset.union_subset_union (Finset.erase_subset_erase x ih) u.ofv_subset_fv

/-- Free variables of a call-by-name context transform equivariantly under permutations. -/
theorem fv_perm (π : Equiv.Perm V) (C : NameCtx V) : (C.perm π).fv = C.fv.image π := by
  induction C <;> simp [*, Term.fv_perm, Finset.image_union, Finset.image_erase π.injective]

/-- Membership of a variable in `(C.perm π).fv`. -/
@[simp] theorem mem_fv_perm_iff (π : Equiv.Perm V) (C : NameCtx V) (x : V) :
    x ∈ (C.perm π).fv ↔ π.symm x ∈ C.fv := by
  rw [fv_perm, mem_image_perm_iff]

/-- Shallow free variables of a call-by-name context transform equivariantly under permutations. -/
theorem ofv_perm (π : Equiv.Perm V) (C : NameCtx V) : (C.perm π).ofv = C.ofv.image π := by
  induction C <;> simp [*, Term.ofv_perm, Finset.image_union, Finset.image_erase π.injective]

/-- Membership of a variable in `(C.perm π).ofv`. -/
@[simp] theorem mem_ofv_perm_iff (π : Equiv.Perm V) (C : NameCtx V) (x : V) :
    x ∈ (C.perm π).ofv ↔ π.symm x ∈ C.ofv := by
  rw [ofv_perm, mem_image_perm_iff]

/-- Free variables of `C.plug t` are contained in `t.fv ∪ C.fv`. -/
theorem fv_plug_subset (C : NameCtx V) (t : Term V) : (C.plug t).fv ⊆ t.fv ∪ C.fv := by
  induction C with
  | hole => simp
  | appL _ u ih =>
    simpa using (Finset.union_subset_union_left ih).trans (Finset.union_assoc _ _ _).subset
  | esubL _ x u ih => simpa using erase_union_subset_union x ih

/-- Free variables of `t` not captured by `C` remain free in `C.plug t`. -/
theorem fv_sdiff_capturedVars_subset (C : NameCtx V) (t : Term V) :
    t.fv \ C.capturedVars ⊆ (C.plug t).fv := by
  induction C with
  | hole => simp
  | appL _ _ ih => simpa using ih.trans Finset.subset_union_left
  | esubL _ x _ ih =>
    simpa using (sdiff_insert_subset_erase x ih).trans Finset.subset_union_left

/-- When `C.capturedVars` is disjoint from `t.fv`, `(C.plug t).fv = t.fv ∪ C.fv`. -/
theorem fv_plug_of_disjoint (C : NameCtx V) (t : Term V)
    (h : Disjoint C.capturedVars t.fv) : (C.plug t).fv = t.fv ∪ C.fv := by
  induction C with
  | hole => simp
  | appL _ u ih => simp [ih (by simpa using h), Finset.union_assoc]
  | esubL _ x u ih =>
    simp only [plug_esubL, Term.fv_esub, capturedVars_esubL, fv_esubL] at h ⊢
    rw [erase_union_of_disjoint_insert x h ih, Finset.union_assoc]

/-- Shallow free variables of `C.plug t` are contained in `t.ofv ∪ C.ofv`. -/
theorem ofv_plug_subset (C : NameCtx V) (t : Term V) : (C.plug t).ofv ⊆ t.ofv ∪ C.ofv := by
  induction C with
  | hole => simp
  | appL _ u ih =>
    simpa using (Finset.union_subset_union_left ih).trans (Finset.union_assoc _ _ _).subset
  | esubL _ x u ih => simpa using erase_union_subset_union x ih

/-- Shallow free variables of `t` not captured by `C` remain shallow-free in `C.plug t`. -/
theorem ofv_sdiff_capturedVars_subset (C : NameCtx V) (t : Term V) :
    t.ofv \ C.capturedVars ⊆ (C.plug t).ofv := by
  induction C with
  | hole => simp
  | appL _ _ ih => simpa using ih.trans Finset.subset_union_left
  | esubL _ x _ ih =>
    simpa using (sdiff_insert_subset_erase x ih).trans Finset.subset_union_left

/-- When `C.capturedVars` is disjoint from `t.ofv`, `(C.plug t).ofv = t.ofv ∪ C.ofv`. -/
theorem ofv_plug_of_disjoint (C : NameCtx V) (t : Term V)
    (h : Disjoint C.capturedVars t.ofv) : (C.plug t).ofv = t.ofv ∪ C.ofv := by
  induction C with
  | hole => simp
  | appL _ u ih => simp [ih (by simpa using h), Finset.union_assoc]
  | esubL _ x u ih =>
    simp only [plug_esubL, Term.ofv_esub, capturedVars_esubL, ofv_esubL] at h ⊢
    rw [erase_union_of_disjoint_insert x h ih, Finset.union_assoc]

/-- Any shallow free variable of `t` not captured by `C` is a shallow free variable of
`C.plug t`. -/
theorem mem_ofv_plug_of_notMem_capturedVars {C : NameCtx V} {t : Term V} {x : V}
    (hxt : x ∈ t.ofv) (hxC : x ∉ C.capturedVars) : x ∈ (C.plug t).ofv :=
  C.ofv_sdiff_capturedVars_subset t (Finset.mem_sdiff.mpr ⟨hxt, hxC⟩)

end NameCtx

namespace CbVCtx

/-- Free variables of a call-by-value context. -/
def fv : CbVCtx V → Finset V
  | .hole => ∅
  | .appL C u => C.fv ∪ u.fv
  | .appR t C => t.fv ∪ C.fv

/-- Definitional unfolding of `CbVCtx.fv`. -/
theorem fv_def (C : CbVCtx V) :
    C.fv = match C with
      | .hole => ∅
      | .appL C' u => C'.fv ∪ u.fv
      | .appR t C' => t.fv ∪ C'.fv := by
  cases C <;> rfl

@[simp] theorem fv_hole : (CbVCtx.hole : CbVCtx V).fv = ∅ := by rfl

@[simp] theorem fv_appL (C : CbVCtx V) (u : Term V) :
    (CbVCtx.appL C u).fv = C.fv ∪ u.fv := by rfl

@[simp] theorem fv_appR (t : Term V) (C : CbVCtx V) :
    (CbVCtx.appR t C).fv = t.fv ∪ C.fv := by rfl

/-- Shallow (open) free variables of a call-by-value context. -/
def ofv : CbVCtx V → Finset V
  | .hole => ∅
  | .appL C u => C.ofv ∪ u.ofv
  | .appR t C => t.ofv ∪ C.ofv

/-- Definitional unfolding of `CbVCtx.ofv`. -/
theorem ofv_def (C : CbVCtx V) :
    C.ofv = match C with
      | .hole => ∅
      | .appL C' u => C'.ofv ∪ u.ofv
      | .appR t C' => t.ofv ∪ C'.ofv := by
  cases C <;> rfl

@[simp] theorem ofv_hole : (CbVCtx.hole : CbVCtx V).ofv = ∅ := by rfl

@[simp] theorem ofv_appL (C : CbVCtx V) (u : Term V) :
    (CbVCtx.appL C u).ofv = C.ofv ∪ u.ofv := by rfl

@[simp] theorem ofv_appR (t : Term V) (C : CbVCtx V) :
    (CbVCtx.appR t C).ofv = t.ofv ∪ C.ofv := by rfl

/-- Every shallow free variable of a call-by-value context is a free variable. -/
theorem ofv_subset_fv (C : CbVCtx V) : C.ofv ⊆ C.fv := by
  induction C with
  | hole => exact Finset.Subset.rfl
  | appL _ u ih => exact Finset.union_subset_union ih u.ofv_subset_fv
  | appR s _ ih => exact Finset.union_subset_union s.ofv_subset_fv ih

/-- Free variables of a call-by-value context transform equivariantly under permutations. -/
theorem fv_perm (π : Equiv.Perm V) (C : CbVCtx V) : (C.perm π).fv = C.fv.image π := by
  induction C <;> simp [*, Term.fv_perm, Finset.image_union]

/-- Membership of a variable in `(C.perm π).fv`. -/
@[simp] theorem mem_fv_perm_iff (π : Equiv.Perm V) (C : CbVCtx V) (x : V) :
    x ∈ (C.perm π).fv ↔ π.symm x ∈ C.fv := by
  rw [fv_perm, mem_image_perm_iff]

/-- Shallow free variables of a call-by-value context transform equivariantly under permutations. -/
theorem ofv_perm (π : Equiv.Perm V) (C : CbVCtx V) : (C.perm π).ofv = C.ofv.image π := by
  induction C <;> simp [*, Term.ofv_perm, Finset.image_union]

/-- Membership of a variable in `(C.perm π).ofv`. -/
@[simp] theorem mem_ofv_perm_iff (π : Equiv.Perm V) (C : CbVCtx V) (x : V) :
    x ∈ (C.perm π).ofv ↔ π.symm x ∈ C.ofv := by
  rw [ofv_perm, mem_image_perm_iff]

/-- Free variables of `C.plug t` equal `t.fv ∪ C.fv` for any call-by-value context `C`. -/
theorem fv_plug (C : CbVCtx V) (t : Term V) : (C.plug t).fv = t.fv ∪ C.fv := by
  induction C with
  | hole => simp
  | appL _ u ih => simp [ih, Finset.union_assoc]
  | appR s _ ih => simp [ih, Finset.union_left_comm]

/-- Free variables of `C.plug t` are contained in `t.fv ∪ C.fv`. -/
theorem fv_plug_subset (C : CbVCtx V) (t : Term V) : (C.plug t).fv ⊆ t.fv ∪ C.fv :=
  (C.fv_plug t).subset

/-- Free variables of `t` not captured by `C` remain free in `C.plug t`. -/
theorem fv_sdiff_capturedVars_subset (C : CbVCtx V) (t : Term V) :
    t.fv \ C.capturedVars ⊆ (C.plug t).fv := by
  rw [C.capturedVars_eq_empty, Finset.sdiff_empty, C.fv_plug]
  exact Finset.subset_union_left

/-- When `C.capturedVars` is disjoint from `t.fv`, `(C.plug t).fv = t.fv ∪ C.fv`. -/
theorem fv_plug_of_disjoint (C : CbVCtx V) (t : Term V)
    (_ : Disjoint C.capturedVars t.fv) : (C.plug t).fv = t.fv ∪ C.fv :=
  C.fv_plug t

/-- Shallow free variables of `C.plug t` equal `t.ofv ∪ C.ofv` for any call-by-value
context `C`. -/
theorem ofv_plug (C : CbVCtx V) (t : Term V) : (C.plug t).ofv = t.ofv ∪ C.ofv := by
  induction C with
  | hole => simp
  | appL _ u ih => simp [ih, Finset.union_assoc]
  | appR s _ ih => simp [ih, Finset.union_left_comm]

/-- Shallow free variables of `C.plug t` are contained in `t.ofv ∪ C.ofv`. -/
theorem ofv_plug_subset (C : CbVCtx V) (t : Term V) : (C.plug t).ofv ⊆ t.ofv ∪ C.ofv :=
  (C.ofv_plug t).subset

/-- Shallow free variables of `t` not captured by `C` remain shallow-free in `C.plug t`. -/
theorem ofv_sdiff_capturedVars_subset (C : CbVCtx V) (t : Term V) :
    t.ofv \ C.capturedVars ⊆ (C.plug t).ofv := by
  rw [C.capturedVars_eq_empty, Finset.sdiff_empty, C.ofv_plug]
  exact Finset.subset_union_left

/-- When `C.capturedVars` is disjoint from `t.ofv`, `(C.plug t).ofv = t.ofv ∪ C.ofv`. -/
theorem ofv_plug_of_disjoint (C : CbVCtx V) (t : Term V)
    (_ : Disjoint C.capturedVars t.ofv) : (C.plug t).ofv = t.ofv ∪ C.ofv :=
  C.ofv_plug t

/-- Any shallow free variable of `t` not captured by `C` is a shallow free variable of
`C.plug t`. -/
theorem mem_ofv_plug_of_notMem_capturedVars {C : CbVCtx V} {t : Term V} {x : V}
    (hxt : x ∈ t.ofv) (hxC : x ∉ C.capturedVars) : x ∈ (C.plug t).ofv :=
  C.ofv_sdiff_capturedVars_subset t (Finset.mem_sdiff.mpr ⟨hxt, hxC⟩)

end CbVCtx

namespace FullCtx

/-- Free variables of a full context. -/
def fv : FullCtx V → Finset V
  | .hole => ∅
  | .lam x C => C.fv.erase x
  | .appL C u => C.fv ∪ u.fv
  | .appR t C => t.fv ∪ C.fv
  | .esubL C x u => C.fv.erase x ∪ u.fv
  | .esubR t x C => t.fv.erase x ∪ C.fv

/-- Definitional unfolding of `FullCtx.fv`. -/
theorem fv_def (C : FullCtx V) :
    C.fv = match C with
      | .hole => ∅
      | .lam x C' => C'.fv.erase x
      | .appL C' u => C'.fv ∪ u.fv
      | .appR t C' => t.fv ∪ C'.fv
      | .esubL C' x u => C'.fv.erase x ∪ u.fv
      | .esubR t x C' => t.fv.erase x ∪ C'.fv := by
  cases C <;> rfl

@[simp] theorem fv_hole : (FullCtx.hole : FullCtx V).fv = ∅ := by rfl

@[simp] theorem fv_lam (x : V) (C : FullCtx V) :
    (FullCtx.lam x C).fv = C.fv.erase x := by rfl

@[simp] theorem fv_appL (C : FullCtx V) (u : Term V) :
    (FullCtx.appL C u).fv = C.fv ∪ u.fv := by rfl

@[simp] theorem fv_appR (t : Term V) (C : FullCtx V) :
    (FullCtx.appR t C).fv = t.fv ∪ C.fv := by rfl

@[simp] theorem fv_esubL (C : FullCtx V) (x : V) (u : Term V) :
    (FullCtx.esubL C x u).fv = C.fv.erase x ∪ u.fv := by rfl

@[simp] theorem fv_esubR (t : Term V) (x : V) (C : FullCtx V) :
    (FullCtx.esubR t x C).fv = t.fv.erase x ∪ C.fv := by rfl

/-- Free variables of a full context transform equivariantly under permutations. -/
theorem fv_perm (π : Equiv.Perm V) (C : FullCtx V) : (C.perm π).fv = C.fv.image π := by
  induction C <;> simp [*, Term.fv_perm, Finset.image_union, Finset.image_erase π.injective]

/-- Membership of a variable in `(C.perm π).fv`. -/
@[simp] theorem mem_fv_perm_iff (π : Equiv.Perm V) (C : FullCtx V) (x : V) :
    x ∈ (C.perm π).fv ↔ π.symm x ∈ C.fv := by
  rw [fv_perm, mem_image_perm_iff]

/-- Free variables of `C.plug t` are contained in `t.fv ∪ C.fv`. -/
theorem fv_plug_subset (C : FullCtx V) (t : Term V) : (C.plug t).fv ⊆ t.fv ∪ C.fv := by
  induction C with
  | hole => simp
  | lam x _ ih => simpa using erase_subset_union_erase x ih
  | appL _ u ih =>
    simpa using (Finset.union_subset_union_left ih).trans (Finset.union_assoc _ _ _).subset
  | appR s _ ih =>
    simpa using (Finset.union_subset_union_right ih).trans
      (Finset.union_left_comm _ _ _).subset
  | esubL _ x u ih => simpa using erase_union_subset_union x ih
  | esubR s x _ ih =>
    simpa using (Finset.union_subset_union_right ih).trans
      (Finset.union_left_comm _ _ _).subset

/-- Free variables of `t` not captured by `C` remain free in `C.plug t`. -/
theorem fv_sdiff_capturedVars_subset (C : FullCtx V) (t : Term V) :
    t.fv \ C.capturedVars ⊆ (C.plug t).fv := by
  induction C with
  | hole => simp
  | lam x _ ih => simpa using sdiff_insert_subset_erase x ih
  | appL _ _ ih => simpa using ih.trans Finset.subset_union_left
  | appR _ _ ih => simpa using ih.trans Finset.subset_union_right
  | esubL _ x _ ih =>
    simpa using (sdiff_insert_subset_erase x ih).trans Finset.subset_union_left
  | esubR _ _ _ ih => simpa using ih.trans Finset.subset_union_right

/-- When `C.capturedVars` is disjoint from `t.fv`, `(C.plug t).fv = t.fv ∪ C.fv`. -/
theorem fv_plug_of_disjoint (C : FullCtx V) (t : Term V)
    (h : Disjoint C.capturedVars t.fv) : (C.plug t).fv = t.fv ∪ C.fv := by
  induction C with
  | hole => simp
  | lam x _ ih =>
    simp only [plug_lam, Term.fv_lam, capturedVars_lam, fv_lam] at h ⊢
    exact erase_union_of_disjoint_insert x h ih
  | appL _ u ih => simp [ih (by simpa using h), Finset.union_assoc]
  | appR s _ ih => simp [ih (by simpa using h), Finset.union_left_comm]
  | esubL _ x u ih =>
    simp only [plug_esubL, Term.fv_esub, capturedVars_esubL, fv_esubL] at h ⊢
    rw [erase_union_of_disjoint_insert x h ih, Finset.union_assoc]
  | esubR s x _ ih => simp [ih (by simpa using h), Finset.union_left_comm]

end FullCtx

/-- Embedding `SubCtx.toWeakCtx` preserves free variables. -/
@[simp] theorem SubCtx.fv_toWeakCtx (C : SubCtx V) : C.toWeakCtx.fv = C.fv := by
  induction C <;> simp [*]

/-- Embedding `SubCtx.toWeakCtx` preserves shallow free variables. -/
@[simp] theorem SubCtx.ofv_toWeakCtx (C : SubCtx V) : C.toWeakCtx.ofv = C.ofv := by
  induction C <;> simp [*]

/-- Embedding `SubCtx.toNameCtx` preserves free variables. -/
@[simp] theorem SubCtx.fv_toNameCtx (C : SubCtx V) : C.toNameCtx.fv = C.fv := by
  induction C <;> simp [*]

/-- Embedding `SubCtx.toNameCtx` preserves shallow free variables. -/
@[simp] theorem SubCtx.ofv_toNameCtx (C : SubCtx V) : C.toNameCtx.ofv = C.ofv := by
  induction C <;> simp [*]

/-- Embedding `NameCtx.toWeakCtx` preserves free variables. -/
@[simp] theorem NameCtx.fv_toWeakCtx (C : NameCtx V) : C.toWeakCtx.fv = C.fv := by
  induction C <;> simp [*]

/-- Embedding `NameCtx.toWeakCtx` preserves shallow free variables. -/
@[simp] theorem NameCtx.ofv_toWeakCtx (C : NameCtx V) : C.toWeakCtx.ofv = C.ofv := by
  induction C <;> simp [*]

/-- Embedding `CbVCtx.toWeakCtx` preserves free variables. -/
@[simp] theorem CbVCtx.fv_toWeakCtx (C : CbVCtx V) : C.toWeakCtx.fv = C.fv := by
  induction C <;> simp [*]

/-- Embedding `CbVCtx.toWeakCtx` preserves shallow free variables. -/
@[simp] theorem CbVCtx.ofv_toWeakCtx (C : CbVCtx V) : C.toWeakCtx.ofv = C.ofv := by
  induction C <;> simp [*]

/-- Embedding `WeakCtx.toFullCtx` preserves free variables. -/
@[simp] theorem WeakCtx.fv_toFullCtx (C : WeakCtx V) : C.toFullCtx.fv = C.fv := by
  induction C <;> simp [*]

end InfiniteVars

/-! ### 8. Non-Vacuity Witnesses -/

section Witnesses

/-- Variable capture under plugging: plugging `0` into `⟨·⟩[0 ← 1]` captures `0`, so
`0 ∈ C.capturedVars` and `0 ∉ (C.plug 0).fv`, witnessing `(C.plug t).fv ≠ t.fv ∪ C.fv`. -/
theorem exists_ctx_plug_capture :
    ∃ (C : SubCtx ℕ) (t : Term ℕ),
      0 ∈ t.fv ∧ 0 ∈ C.capturedVars ∧ 0 ∉ (C.plug t).fv ∧ (C.plug t).fv ≠ t.fv ∪ C.fv := by
  refine ⟨.esub .hole 0 (.var 1), .var 0, by simp, by simp, by simp, ?_⟩
  intro h
  have hmem : (0 : ℕ) ∈ (Term.var 0).fv ∪ (SubCtx.esub .hole (0 : ℕ) (.var 1)).fv := by simp
  rw [← h] at hmem
  simp at hmem

/-- Capture-disjoint plugging: plugging `2` into `⟨·⟩[0 ← 1]` satisfies binder disjointness,
preserving `2` as both a free variable and a shallow free variable. -/
theorem exists_ctx_plug_disjoint :
    ∃ (C : SubCtx ℕ) (t : Term ℕ),
      Disjoint C.capturedVars t.fv ∧ (C.plug t).fv = {1, 2} ∧ 2 ∈ (C.plug t).ofv := by
  refine ⟨.esub .hole 0 (.var 1), .var 2, by simp, ?_, ?_⟩
  · rw [SubCtx.fv_plug_of_disjoint _ _ (by simp)]
    simp [Finset.pair_comm]
  · exact SubCtx.mem_ofv_plug_of_notMem_capturedVars (by simp) (by simp)

/-- Right explicit-substitution contexts `t[x ← ⟨·⟩]` do not capture `x` in their hole:
for `W = 0[0 ← ⟨·⟩]`, `0 ∉ W.capturedVars` and `(W.plug 0).fv = {0}`. -/
theorem exists_weakCtx_esubR_not_capture :
    ∃ (W : WeakCtx ℕ) (t : Term ℕ),
      0 ∉ W.capturedVars ∧ (W.plug t).fv = {0} := by
  refine ⟨.esubR (.var 0) 0 .hole, .var 0, by simp, ?_⟩
  simp

/-- Positive and negative value-plugging witnesses: plugging a value into `CbVCtx.hole` yields a
value, plugging into a non-hole `CbVCtx` yields a non-value, whereas `FullCtx.lam` turns a
non-value into a value. -/
theorem exists_value_plug_witnesses :
    ((CbVCtx.hole : CbVCtx ℕ).plug (.lam 0 (.var 0))).IsValue ∧
      ¬ ((CbVCtx.appL (.hole : CbVCtx ℕ) (.var 1)).plug (.lam 0 (.var 0))).IsValue ∧
      ((FullCtx.lam (0 : ℕ) .hole).plug (.var 0)).IsValue := by
  refine ⟨?_, ?_, ?_⟩
  · rw [CbVCtx.isValue_plug_iff]
    exact ⟨rfl, (Term.isValue_iff _).mpr ⟨0, .var 0, rfl⟩⟩
  · rw [CbVCtx.isValue_plug_iff]
    rintro ⟨h, _⟩
    cases h
  · exact (Term.isValue_iff _).mpr ⟨0, .var 0, by simp⟩

end Witnesses

end LinearSubstitutionCalculus
