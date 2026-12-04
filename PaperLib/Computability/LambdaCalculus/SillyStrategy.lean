module

public import PaperLib.Computability.LambdaCalculus.WeakSillyCalculus

/-!
# Call-by-Silly Strategy

This module defines auxiliary contexts (`AuxCtx`), silly contexts (`SillyCtx`), the
call-by-name and call-by-silly reduction strategies on weak linear substitution terms
(`StepNameMult`, `StepNameExp`, `StepCbSMult`, `StepCbSEaa`, `StepCbSEyn`, `StepCbSNonGC`,
`StepCbSGCVal`, `StepCbS`), labeled call-by-silly reduction sequences (`CbSLabel`,
`StepCbSLabeled`, `CbSSeq`), normal-form characterizations, unique variable-occurrence
decomposition, and determinism of all non-erasing call-by-silly and call-by-name rules.

All definitions and theorems are universe-polymorphic over variable types `V : Type u` with
`[DecidableEq V]` and are proved under standard Lean axioms.
-/

namespace LinearSubstitutionCalculus

public section

universe u

/-! ## Auxiliary Contexts (`AuxCtx`) and Silly Contexts (`SillyCtx`) -/

/-- Auxiliary contexts: holes, right-hand sides of answer-left explicit substitutions,
and left-hand sides of explicit substitutions. -/
inductive AuxCtx (V : Type u) [DecidableEq V] : Type u
  | hole : AuxCtx V
  | ansEsub (a : Term V) (ha : IsAnswer a) (x : V) (A : AuxCtx V) : AuxCtx V
  | esubL (A : AuxCtx V) (x : V) (u : Term V) : AuxCtx V

section AuxCtxAPI

variable {V : Type u} [DecidableEq V]

namespace AuxCtx

/-- Plug a term into an auxiliary context. -/
def plug : AuxCtx V → Term V → Term V
  | .hole, t => t | .ansEsub a _ x A, t => .esub a x (A.plug t)
  | .esubL A x u, t => .esub (A.plug t) x u

theorem plug_def (A : AuxCtx V) (t : Term V) : A.plug t = match A with
    | .hole => t | .ansEsub a _ x A' => .esub a x (A'.plug t)
    | .esubL A' x u => .esub (A'.plug t) x u := by cases A <;> rfl
@[simp] theorem plug_hole (t : Term V) : (AuxCtx.hole : AuxCtx V).plug t = t := by rfl
@[simp] theorem plug_ansEsub (a : Term V) (ha : IsAnswer a) (x : V) (A : AuxCtx V) (t : Term V) :
    (AuxCtx.ansEsub a ha x A).plug t = .esub a x (A.plug t) := by rfl
@[simp] theorem plug_esubL (A : AuxCtx V) (x : V) (u t : Term V) :
    (AuxCtx.esubL A x u).plug t = .esub (A.plug t) x u := by rfl

/-- Variables bound along the hole path of an auxiliary context. -/
def capturedVars : AuxCtx V → Finset V
  | .hole => ∅ | .ansEsub _ _ _ A => A.capturedVars | .esubL A x _ => insert x A.capturedVars

theorem capturedVars_def (A : AuxCtx V) : A.capturedVars = match A with
    | .hole => ∅ | .ansEsub _ _ _ A' => A'.capturedVars
    | .esubL A' x _ => insert x A'.capturedVars := by cases A <;> rfl
@[simp] theorem capturedVars_hole : (AuxCtx.hole : AuxCtx V).capturedVars = ∅ := by rfl
@[simp] theorem capturedVars_ansEsub (a : Term V) (ha : IsAnswer a) (x : V) (A : AuxCtx V) :
    (AuxCtx.ansEsub a ha x A).capturedVars = A.capturedVars := by rfl
@[simp] theorem capturedVars_esubL (A : AuxCtx V) (x : V) (u : Term V) :
    (AuxCtx.esubL A x u).capturedVars = insert x A.capturedVars := by rfl

/-- Compose two auxiliary contexts. -/
def comp : AuxCtx V → AuxCtx V → AuxCtx V
  | .hole, B => B | .ansEsub a ha x A, B => .ansEsub a ha x (A.comp B)
  | .esubL A x u, B => .esubL (A.comp B) x u

theorem comp_def (A B : AuxCtx V) : A.comp B = match A with
    | .hole => B | .ansEsub a ha x A' => .ansEsub a ha x (A'.comp B)
    | .esubL A' x u => .esubL (A'.comp B) x u := by cases A <;> rfl
@[simp] theorem hole_comp (B : AuxCtx V) : (AuxCtx.hole : AuxCtx V).comp B = B := by rfl
@[simp] theorem ansEsub_comp (a : Term V) (ha : IsAnswer a) (x : V) (A B : AuxCtx V) :
    (AuxCtx.ansEsub a ha x A).comp B = .ansEsub a ha x (A.comp B) := by rfl
@[simp] theorem esubL_comp (A : AuxCtx V) (x : V) (u : Term V) (B : AuxCtx V) :
    (AuxCtx.esubL A x u).comp B = .esubL (A.comp B) x u := by rfl
@[simp] theorem comp_hole (A : AuxCtx V) : A.comp .hole = A := by induction A <;> simp [*]
theorem comp_assoc (A₁ A₂ A₃ : AuxCtx V) :
    (A₁.comp A₂).comp A₃ = A₁.comp (A₂.comp A₃) := by induction A₁ <;> simp [*]
theorem plug_comp (A B : AuxCtx V) (t : Term V) :
    (A.comp B).plug t = A.plug (B.plug t) := by induction A <;> simp [*]
theorem capturedVars_comp (A B : AuxCtx V) : (A.comp B).capturedVars =
    A.capturedVars ∪ B.capturedVars := by induction A <;> simp [*, Finset.insert_union]

/-- Embed an auxiliary context into weak contexts. -/
def toWeakCtx : AuxCtx V → WeakCtx V
  | .hole => .hole | .ansEsub a _ x A => .esubR a x A.toWeakCtx
  | .esubL A x u => .esubL A.toWeakCtx x u

theorem toWeakCtx_def (A : AuxCtx V) : A.toWeakCtx = match A with
    | .hole => .hole | .ansEsub a _ x A' => .esubR a x A'.toWeakCtx
    | .esubL A' x u => .esubL A'.toWeakCtx x u := by cases A <;> rfl
@[simp] theorem toWeakCtx_hole : (AuxCtx.hole : AuxCtx V).toWeakCtx = .hole := by rfl
@[simp] theorem toWeakCtx_ansEsub (a : Term V) (ha : IsAnswer a) (x : V) (A : AuxCtx V) :
    (AuxCtx.ansEsub a ha x A).toWeakCtx = .esubR a x A.toWeakCtx := by rfl
@[simp] theorem toWeakCtx_esubL (A : AuxCtx V) (x : V) (u : Term V) :
    (AuxCtx.esubL A x u).toWeakCtx = .esubL A.toWeakCtx x u := by rfl
@[simp] theorem plug_toWeakCtx (A : AuxCtx V) (t : Term V) :
    A.toWeakCtx.plug t = A.plug t := by induction A <;> simp [*]
@[simp] theorem capturedVars_toWeakCtx (A : AuxCtx V) :
    A.toWeakCtx.capturedVars = A.capturedVars := by induction A <;> simp [*]
theorem toWeakCtx_comp (A B : AuxCtx V) :
    (A.comp B).toWeakCtx = A.toWeakCtx.comp B.toWeakCtx := by induction A <;> simp [*]
theorem toWeakCtx_injective : Function.Injective (AuxCtx.toWeakCtx (V := V)) := by
  intro A₁; induction A₁ with
  | hole => intro A₂ h; cases A₂ <;> simp_all
  | ansEsub a ha x A₁ ih =>
    intro A₂ h; cases A₂ <;> simp only [toWeakCtx_ansEsub, toWeakCtx_hole, toWeakCtx_esubL,
      reduceCtorEq, WeakCtx.esubR.injEq] at h
    rcases h with ⟨rfl, rfl, h'⟩; rw [ih h']
  | esubL A₁ x u ih =>
    intro A₂ h; cases A₂ <;> simp only [toWeakCtx_esubL, toWeakCtx_hole, toWeakCtx_ansEsub,
      reduceCtorEq, WeakCtx.esubL.injEq] at h
    rcases h with ⟨h', rfl, rfl⟩; rw [ih h']

/-- Apply a variable permutation to an auxiliary context. -/
def perm (π : Equiv.Perm V) : AuxCtx V → AuxCtx V
  | .hole => .hole | .ansEsub a ha x A => .ansEsub (a.perm π) (ha.perm π) (π x) (A.perm π)
  | .esubL A x u => .esubL (A.perm π) (π x) (u.perm π)

@[simp] theorem perm_hole (π : Equiv.Perm V) : (AuxCtx.hole : AuxCtx V).perm π = .hole := by rfl
@[simp] theorem perm_ansEsub (π : Equiv.Perm V) (a : Term V) (ha : IsAnswer a) (x : V)
    (A : AuxCtx V) :
    (AuxCtx.ansEsub a ha x A).perm π = .ansEsub (a.perm π) (ha.perm π) (π x) (A.perm π) := by rfl
@[simp] theorem perm_esubL (π : Equiv.Perm V) (A : AuxCtx V) (x : V) (u : Term V) :
    (AuxCtx.esubL A x u).perm π = .esubL (A.perm π) (π x) (u.perm π) := by rfl
theorem toWeakCtx_perm (π : Equiv.Perm V) (A : AuxCtx V) :
    (A.perm π).toWeakCtx = A.toWeakCtx.perm π := by induction A <;> simp [*]
theorem plug_perm (π : Equiv.Perm V) (A : AuxCtx V) (t : Term V) :
    (A.perm π).plug (t.perm π) = (A.plug t).perm π := by induction A <;> simp [*]
theorem capturedVars_perm (π : Equiv.Perm V) (A : AuxCtx V) :
    (A.perm π).capturedVars = A.capturedVars.image π := by
  induction A <;> simp [*, Finset.image_insert]
theorem perm_one (A : AuxCtx V) : A.perm 1 = A := by
  apply toWeakCtx_injective; simp [toWeakCtx_perm]
theorem perm_mul (π₁ π₂ : Equiv.Perm V) (A : AuxCtx V) :
    A.perm (π₁ * π₂) = (A.perm π₂).perm π₁ := by
  apply toWeakCtx_injective; simp [toWeakCtx_perm, WeakCtx.perm_mul]

/-- Swap two variables in an auxiliary context. -/
def swapVar (x y : V) (A : AuxCtx V) : AuxCtx V := A.perm (Equiv.swap x y)
theorem swapVar_def (x y : V) (A : AuxCtx V) : A.swapVar x y = A.perm (Equiv.swap x y) := by rfl
@[simp] theorem swapVar_apply (x y : V) (A : AuxCtx V) :
    A.swapVar x y = A.perm (Equiv.swap x y) := by rfl
theorem toWeakCtx_swapVar (x y : V) (A : AuxCtx V) :
    (A.swapVar x y).toWeakCtx = A.toWeakCtx.swapVar x y := by
  simp [toWeakCtx_perm, WeakCtx.swapVar_apply]
theorem plug_swapVar (x y : V) (A : AuxCtx V) (t : Term V) :
    (A.swapVar x y).plug (t.swapVar x y) = (A.plug t).swapVar x y := by
  simp [plug_perm, Term.swapVar_apply]
theorem capturedVars_swapVar (x y : V) (A : AuxCtx V) :
    (A.swapVar x y).capturedVars = A.capturedVars.image (Equiv.swap x y) := by
  simp [capturedVars_perm]

end AuxCtx

theorem IsAnswer.auxCtx_plug_inv [Infinite V] {A : AuxCtx V} {t : Term V}
    (h : IsAnswer (A.plug t)) : IsAnswer t := by
  induction A with
  | hole => exact h | ansEsub _ _ _ _ ih => exact ih h.esub_inv.2
  | esubL _ _ _ ih => exact ih h.esub_inv.1

/-- Embed a substitution context into auxiliary contexts. -/
def SubCtx.toAuxCtx : SubCtx V → AuxCtx V
  | .hole => .hole | .esub C x u => .esubL C.toAuxCtx x u

@[simp] theorem SubCtx.toAuxCtx_hole : (SubCtx.hole : SubCtx V).toAuxCtx = .hole := by rfl
@[simp] theorem SubCtx.toAuxCtx_esub (C : SubCtx V) (x : V) (u : Term V) :
    (SubCtx.esub C x u).toAuxCtx = .esubL C.toAuxCtx x u := by rfl
@[simp] theorem SubCtx.plug_toAuxCtx (C : SubCtx V) (t : Term V) :
    C.toAuxCtx.plug t = C.plug t := by induction C <;> simp [*]
@[simp] theorem SubCtx.capturedVars_toAuxCtx (C : SubCtx V) :
    C.toAuxCtx.capturedVars = C.capturedVars := by induction C <;> simp [*]

end AuxCtxAPI

/-- Silly contexts: an auxiliary context composed outside a call-by-name context. -/
structure SillyCtx (V : Type u) [DecidableEq V] : Type u where
  /-- Outer auxiliary context. -/
  aux : AuxCtx V
  /-- Inner call-by-name context. -/
  name : NameCtx V

section SillyCtxAPI

variable {V : Type u} [DecidableEq V]

namespace SillyCtx

@[ext] theorem ext {Y₁ Y₂ : SillyCtx V} (haux : Y₁.aux = Y₂.aux) (hname : Y₁.name = Y₂.name) :
    Y₁ = Y₂ := by cases Y₁; cases Y₂; subst haux; subst hname; rfl
/-- Embed an auxiliary context into silly contexts. -/
def ofAux (A : AuxCtx V) : SillyCtx V := ⟨A, .hole⟩
/-- Embed a call-by-name context into silly contexts. -/
def ofName (N : NameCtx V) : SillyCtx V := ⟨.hole, N⟩
@[simp] theorem ofAux_aux (A : AuxCtx V) : (ofAux A).aux = A := by rfl
@[simp] theorem ofAux_name (A : AuxCtx V) : (ofAux A).name = .hole := by rfl
@[simp] theorem ofName_aux (N : NameCtx V) : (ofName N).aux = .hole := by rfl
@[simp] theorem ofName_name (N : NameCtx V) : (ofName N).name = N := by rfl
/-- Plug a term into a silly context. -/
def plug (Y : SillyCtx V) (t : Term V) : Term V := Y.aux.plug (Y.name.plug t)
theorem plug_def (Y : SillyCtx V) (t : Term V) : Y.plug t = Y.aux.plug (Y.name.plug t) := by rfl
@[simp] theorem plug_mk (A : AuxCtx V) (N : NameCtx V) (t : Term V) :
    (SillyCtx.mk A N).plug t = A.plug (N.plug t) := by rfl
@[simp] theorem plug_ofAux (A : AuxCtx V) (t : Term V) :
    (ofAux A).plug t = A.plug t := by simp [ofAux, plug_def]
@[simp] theorem plug_ofName (N : NameCtx V) (t : Term V) :
    (ofName N).plug t = N.plug t := by simp [ofName, plug_def]
/-- Embed a silly context into weak contexts. -/
def toWeakCtx (Y : SillyCtx V) : WeakCtx V := Y.aux.toWeakCtx.comp Y.name.toWeakCtx
theorem toWeakCtx_def (Y : SillyCtx V) :
    Y.toWeakCtx = Y.aux.toWeakCtx.comp Y.name.toWeakCtx := by rfl
@[simp] theorem toWeakCtx_mk (A : AuxCtx V) (N : NameCtx V) :
    (SillyCtx.mk A N).toWeakCtx = A.toWeakCtx.comp N.toWeakCtx := by rfl
@[simp] theorem toWeakCtx_ofAux (A : AuxCtx V) :
    (ofAux A).toWeakCtx = A.toWeakCtx := by simp [ofAux, toWeakCtx_def]
@[simp] theorem toWeakCtx_ofName (N : NameCtx V) :
    (ofName N).toWeakCtx = N.toWeakCtx := by simp [ofName, toWeakCtx_def]
@[simp] theorem plug_toWeakCtx (Y : SillyCtx V) (t : Term V) :
    Y.toWeakCtx.plug t = Y.plug t := by simp [toWeakCtx_def, WeakCtx.plug_comp, plug_def]
/-- Variables bound along the hole path of a silly context. -/
def capturedVars (Y : SillyCtx V) : Finset V := Y.toWeakCtx.capturedVars
theorem capturedVars_def (Y : SillyCtx V) : Y.capturedVars = Y.toWeakCtx.capturedVars := by rfl
@[simp] theorem capturedVars_eq (Y : SillyCtx V) :
    Y.capturedVars = Y.aux.capturedVars ∪ Y.name.capturedVars := by
  simp [capturedVars_def, toWeakCtx_def, WeakCtx.capturedVars_comp]
theorem capturedVars_ofAux (A : AuxCtx V) :
    (ofAux A).capturedVars = A.capturedVars := by simp [capturedVars_eq]
theorem capturedVars_ofName (N : NameCtx V) :
    (ofName N).capturedVars = N.capturedVars := by simp [capturedVars_eq]
/-- Apply a variable permutation to a silly context. -/
def perm (π : Equiv.Perm V) (Y : SillyCtx V) : SillyCtx V := ⟨Y.aux.perm π, Y.name.perm π⟩
theorem perm_def (π : Equiv.Perm V) (Y : SillyCtx V) :
    Y.perm π = ⟨Y.aux.perm π, Y.name.perm π⟩ := by rfl
@[simp] theorem perm_mk (π : Equiv.Perm V) (A : AuxCtx V) (N : NameCtx V) :
    (SillyCtx.mk A N).perm π = ⟨A.perm π, N.perm π⟩ := by rfl
@[simp] theorem perm_aux (π : Equiv.Perm V) (Y : SillyCtx V) :
    (Y.perm π).aux = Y.aux.perm π := by rfl
@[simp] theorem perm_name (π : Equiv.Perm V) (Y : SillyCtx V) :
    (Y.perm π).name = Y.name.perm π := by rfl
theorem toWeakCtx_perm (π : Equiv.Perm V) (Y : SillyCtx V) :
    (Y.perm π).toWeakCtx = Y.toWeakCtx.perm π := by
  simp [toWeakCtx_def, AuxCtx.toWeakCtx_perm, NameCtx.toWeakCtx_perm, WeakCtx.comp_perm]
theorem plug_perm (π : Equiv.Perm V) (Y : SillyCtx V) (t : Term V) :
    (Y.perm π).plug (t.perm π) = (Y.plug t).perm π := by
  simp [plug_def, AuxCtx.plug_perm, NameCtx.plug_perm]
theorem capturedVars_perm (π : Equiv.Perm V) (Y : SillyCtx V) :
    (Y.perm π).capturedVars = Y.capturedVars.image π := by
  simp [AuxCtx.capturedVars_perm, NameCtx.capturedVars_perm, Finset.image_union]
/-- Swap two variables in a silly context. -/
def swapVar (x y : V) (Y : SillyCtx V) : SillyCtx V := Y.perm (Equiv.swap x y)
theorem swapVar_def (x y : V) (Y : SillyCtx V) : Y.swapVar x y = Y.perm (Equiv.swap x y) := by rfl
@[simp] theorem swapVar_apply (x y : V) (Y : SillyCtx V) :
    Y.swapVar x y = Y.perm (Equiv.swap x y) := by rfl
theorem toWeakCtx_swapVar (x y : V) (Y : SillyCtx V) :
    (Y.swapVar x y).toWeakCtx = Y.toWeakCtx.swapVar x y := by
  simp [toWeakCtx_perm, WeakCtx.swapVar_apply]
theorem plug_swapVar (x y : V) (Y : SillyCtx V) (t : Term V) :
    (Y.swapVar x y).plug (t.swapVar x y) = (Y.plug t).swapVar x y := by
  simp [plug_perm, Term.swapVar_apply]
theorem mem_capturedVars_swapVar_iff (x y z : V) (Y : SillyCtx V) :
    z ∈ (Y.swapVar x y).capturedVars ↔ Equiv.swap x y z ∈ Y.capturedVars := by
  rw [capturedVars_def, toWeakCtx_swapVar, WeakCtx.mem_capturedVars_swapVar_iff, ← capturedVars_def]

end SillyCtx

end SillyCtxAPI

/-- Top-level outermost constructor view of a silly context. -/
inductive SillyTop (V : Type u) [DecidableEq V] : Type u
  | hole | appL (N : NameCtx V) (u : Term V) | esubL (Y : SillyCtx V) (y : V) (u : Term V)
  | ansEsub (a : Term V) (ha : IsAnswer a) (y : V) (Y : SillyCtx V)

variable {V : Type u} [DecidableEq V]

/-- Extract the outermost constructor of a silly context. -/
def SillyCtx.top (Y : SillyCtx V) : SillyTop V := match Y.aux with
  | .ansEsub a ha y A => .ansEsub a ha y ⟨A, Y.name⟩ | .esubL A y u => .esubL ⟨A, Y.name⟩ y u
  | .hole => match Y.name with
    | .hole => .hole | .appL N u => .appL N u | .esubL N y u => .esubL (.ofName N) y u

/-- Plug a term into a top-level silly context view. -/
def SillyTop.plug (t : Term V) : SillyTop V → Term V
  | .hole => t | .appL N u => .app (N.plug t) u
  | .esubL Y y u => .esub (Y.plug t) y u | .ansEsub a _ y Y => .esub a y (Y.plug t)

@[simp] theorem SillyTop.plug_hole (t : Term V) : (SillyTop.hole : SillyTop V).plug t = t := by rfl
@[simp] theorem SillyTop.plug_appL (N : NameCtx V) (u t : Term V) :
    (SillyTop.appL N u).plug t = .app (N.plug t) u := by rfl
@[simp] theorem SillyTop.plug_esubL (Y : SillyCtx V) (y : V) (u t : Term V) :
    (SillyTop.esubL Y y u).plug t = .esub (Y.plug t) y u := by rfl
@[simp] theorem SillyTop.plug_ansEsub (a : Term V) (ha : IsAnswer a) (y : V) (Y : SillyCtx V)
    (t : Term V) : (SillyTop.ansEsub a ha y Y).plug t = .esub a y (Y.plug t) := by rfl

/-- Captured variables of a top-level silly context view. -/
def SillyTop.capturedVars : SillyTop V → Finset V
  | .hole => ∅ | .appL N _ => N.capturedVars
  | .esubL Y y _ => insert y Y.capturedVars | .ansEsub _ _ _ Y => Y.capturedVars

@[simp] theorem SillyTop.capturedVars_hole :
    (SillyTop.hole : SillyTop V).capturedVars = ∅ := by rfl
@[simp] theorem SillyTop.capturedVars_appL (N : NameCtx V) (u : Term V) :
    (SillyTop.appL N u).capturedVars = N.capturedVars := by rfl
@[simp] theorem SillyTop.capturedVars_esubL (Y : SillyCtx V) (y : V) (u : Term V) :
    (SillyTop.esubL Y y u).capturedVars = insert y Y.capturedVars := by rfl
@[simp] theorem SillyTop.capturedVars_ansEsub (a : Term V) (ha : IsAnswer a) (y : V)
    (Y : SillyCtx V) : (SillyTop.ansEsub a ha y Y).capturedVars = Y.capturedVars := by rfl

theorem SillyCtx.top_plug (Y : SillyCtx V) (t : Term V) : Y.top.plug t = Y.plug t := by
  rcases Y with ⟨A, N⟩; cases A with
  | ansEsub => rfl | esubL => rfl | hole => cases N <;> simp [SillyCtx.top, SillyTop.plug]

theorem SillyCtx.top_capturedVars (Y : SillyCtx V) : Y.top.capturedVars = Y.capturedVars := by
  rcases Y with ⟨A, N⟩; cases A with
  | ansEsub | esubL => simp [SillyCtx.top, SillyTop.capturedVars]
  | hole => cases N <;> simp [SillyCtx.top, SillyTop.capturedVars]

/-! ### Weak Context Predicates -/

/-- Predicate characterizing weak contexts coming from call-by-name contexts. -/
def IsNameWeakCtx (W : WeakCtx V) : Prop := ∃ N : NameCtx V, W = N.toWeakCtx
theorem isNameWeakCtx_def (W : WeakCtx V) :
    IsNameWeakCtx W = ∃ N : NameCtx V, W = N.toWeakCtx := by rfl
theorem isNameWeakCtx_iff {W : WeakCtx V} :
    IsNameWeakCtx W ↔ ∃ N : NameCtx V, W = N.toWeakCtx := by rfl
@[simp] theorem isNameWeakCtx_toWeakCtx (N : NameCtx V) : IsNameWeakCtx N.toWeakCtx := ⟨N, rfl⟩
theorem IsNameWeakCtx.perm (π : Equiv.Perm V) {W : WeakCtx V} (h : IsNameWeakCtx W) :
    IsNameWeakCtx (W.perm π) := by
      rcases h with ⟨N, rfl⟩; exact ⟨N.perm π, (NameCtx.toWeakCtx_perm π N).symm⟩
/-- Predicate characterizing weak contexts coming from auxiliary contexts. -/
def IsAuxWeakCtx (W : WeakCtx V) : Prop := ∃ A : AuxCtx V, W = A.toWeakCtx
theorem isAuxWeakCtx_def (W : WeakCtx V) :
    IsAuxWeakCtx W = ∃ A : AuxCtx V, W = A.toWeakCtx := by rfl
theorem isAuxWeakCtx_iff {W : WeakCtx V} :
    IsAuxWeakCtx W ↔ ∃ A : AuxCtx V, W = A.toWeakCtx := by rfl
@[simp] theorem isAuxWeakCtx_toWeakCtx (A : AuxCtx V) : IsAuxWeakCtx A.toWeakCtx := ⟨A, rfl⟩
theorem IsAuxWeakCtx.perm (π : Equiv.Perm V) {W : WeakCtx V} (h : IsAuxWeakCtx W) :
    IsAuxWeakCtx (W.perm π) := by
      rcases h with ⟨A, rfl⟩; exact ⟨A.perm π, (AuxCtx.toWeakCtx_perm π A).symm⟩
/-- Predicate characterizing weak contexts coming from silly contexts. -/
def IsSillyWeakCtx (W : WeakCtx V) : Prop := ∃ Y : SillyCtx V, W = Y.toWeakCtx
theorem isSillyWeakCtx_def (W : WeakCtx V) :
    IsSillyWeakCtx W = ∃ Y : SillyCtx V, W = Y.toWeakCtx := by rfl
theorem isSillyWeakCtx_iff {W : WeakCtx V} :
    IsSillyWeakCtx W ↔ ∃ Y : SillyCtx V, W = Y.toWeakCtx := by rfl
@[simp] theorem isSillyWeakCtx_toWeakCtx (Y : SillyCtx V) : IsSillyWeakCtx Y.toWeakCtx := ⟨Y, rfl⟩
theorem IsSillyWeakCtx.perm (π : Equiv.Perm V) {W : WeakCtx V} (h : IsSillyWeakCtx W) :
    IsSillyWeakCtx (W.perm π) := by
  rcases h with ⟨Y, rfl⟩; exact ⟨Y.perm π, (SillyCtx.toWeakCtx_perm π Y).symm⟩
theorem IsNameWeakCtx.isSillyWeakCtx {W : WeakCtx V} (h : IsNameWeakCtx W) : IsSillyWeakCtx W := by
  rcases h with ⟨N, rfl⟩; exact ⟨SillyCtx.ofName N, (SillyCtx.toWeakCtx_ofName N).symm⟩
theorem IsAuxWeakCtx.isSillyWeakCtx {W : WeakCtx V} (h : IsAuxWeakCtx W) : IsSillyWeakCtx W := by
  rcases h with ⟨A, rfl⟩; exact ⟨SillyCtx.ofAux A, (SillyCtx.toWeakCtx_ofAux A).symm⟩

/-! ## Call-by-Name and Call-by-Silly Strategy Relations -/

/-- Closure of a root relation under call-by-name contexts. -/
def NameClosure (R : Term V → Term V → Prop) (t t' : Term V) : Prop :=
  ∃ (N : NameCtx V) (r r' : Term V), R r r' ∧ t = N.plug r ∧ t' = N.plug r'
theorem nameClosure_def (R : Term V → Term V → Prop) (t t' : Term V) : NameClosure R t t' =
    ∃ (N : NameCtx V) (r r' : Term V), R r r' ∧ t = N.plug r ∧ t' = N.plug r' := by rfl
theorem nameClosure_iff {R : Term V → Term V → Prop} {t t' : Term V} : NameClosure R t t' ↔
    ∃ (N : NameCtx V) (r r' : Term V), R r r' ∧ t = N.plug r ∧ t' = N.plug r' := by rfl
theorem NameClosure.of_root {R : Term V → Term V → Prop} {r r' : Term V} (h : R r r') :
    NameClosure R r r' := ⟨.hole, r, r', h, by simp, by simp⟩
theorem NameClosure.plug {R : Term V → Term V → Prop} (N : NameCtx V) {t t' : Term V}
    (h : NameClosure R t t') : NameClosure R (N.plug t) (N.plug t') := by
  rcases h with ⟨N', r, r', hr, rfl, rfl⟩
  exact ⟨N.comp N', r, r', hr, (NameCtx.plug_comp N N' r).symm, (NameCtx.plug_comp N N' r').symm⟩
theorem NameClosure.weakClosure {R : Term V → Term V → Prop} {t t' : Term V}
    (h : NameClosure R t t') : WeakClosure R t t' := by
  rcases h with ⟨N, r, r', hr, rfl, rfl⟩; simpa using WeakClosure.plug N.toWeakCtx (.of_root hr)
theorem NameClosure.perm {R : Term V → Term V → Prop}
    (hR : ∀ (π : Equiv.Perm V) r r', R r r' → R (r.perm π) (r'.perm π)) (π : Equiv.Perm V)
    {t t' : Term V} (h : NameClosure R t t') : NameClosure R (t.perm π) (t'.perm π) := by
  rcases h with ⟨N, r, r', hr, rfl, rfl⟩
  exact ⟨N.perm π, r.perm π, r'.perm π, hR π r r' hr,
    (NameCtx.plug_perm π N r).symm, (NameCtx.plug_perm π N r').symm⟩
theorem NameClosure.fv_subset [Infinite V] {R : Term V → Term V → Prop}
    (hR : ∀ r r', R r r' → r'.fv ⊆ r.fv) {t t' : Term V} (h : NameClosure R t t') :
    t'.fv ⊆ t.fv := h.weakClosure.fv_subset hR
/-- Closure of a root relation under auxiliary contexts. -/
def AuxClosure (R : Term V → Term V → Prop) (t t' : Term V) : Prop :=
  ∃ (A : AuxCtx V) (r r' : Term V), R r r' ∧ t = A.plug r ∧ t' = A.plug r'
theorem auxClosure_def (R : Term V → Term V → Prop) (t t' : Term V) : AuxClosure R t t' =
    ∃ (A : AuxCtx V) (r r' : Term V), R r r' ∧ t = A.plug r ∧ t' = A.plug r' := by rfl
theorem auxClosure_iff {R : Term V → Term V → Prop} {t t' : Term V} : AuxClosure R t t' ↔
    ∃ (A : AuxCtx V) (r r' : Term V), R r r' ∧ t = A.plug r ∧ t' = A.plug r' := by rfl
theorem AuxClosure.of_root {R : Term V → Term V → Prop} {r r' : Term V} (h : R r r') :
    AuxClosure R r r' := ⟨.hole, r, r', h, by simp, by simp⟩
theorem AuxClosure.plug {R : Term V → Term V → Prop} (A : AuxCtx V) {t t' : Term V}
    (h : AuxClosure R t t') : AuxClosure R (A.plug t) (A.plug t') := by
  rcases h with ⟨A', r, r', hr, rfl, rfl⟩
  exact ⟨A.comp A', r, r', hr, (AuxCtx.plug_comp A A' r).symm, (AuxCtx.plug_comp A A' r').symm⟩
theorem AuxClosure.weakClosure {R : Term V → Term V → Prop} {t t' : Term V}
    (h : AuxClosure R t t') : WeakClosure R t t' := by
  rcases h with ⟨A, r, r', hr, rfl, rfl⟩; simpa using WeakClosure.plug A.toWeakCtx (.of_root hr)
theorem AuxClosure.perm {R : Term V → Term V → Prop}
    (hR : ∀ (π : Equiv.Perm V) r r', R r r' → R (r.perm π) (r'.perm π)) (π : Equiv.Perm V)
    {t t' : Term V} (h : AuxClosure R t t') : AuxClosure R (t.perm π) (t'.perm π) := by
  rcases h with ⟨A, r, r', hr, rfl, rfl⟩
  exact ⟨A.perm π, r.perm π, r'.perm π, hR π r r' hr,
    (AuxCtx.plug_perm π A r).symm, (AuxCtx.plug_perm π A r').symm⟩
theorem AuxClosure.fv_subset [Infinite V] {R : Term V → Term V → Prop}
    (hR : ∀ r r', R r r' → r'.fv ⊆ r.fv) {t t' : Term V} (h : AuxClosure R t t') :
    t'.fv ⊆ t.fv := h.weakClosure.fv_subset hR
/-- Closure of a root relation under silly contexts. -/
def SillyClosure (R : Term V → Term V → Prop) (t t' : Term V) : Prop :=
  ∃ (Y : SillyCtx V) (r r' : Term V), R r r' ∧ t = Y.plug r ∧ t' = Y.plug r'
theorem sillyClosure_def (R : Term V → Term V → Prop) (t t' : Term V) : SillyClosure R t t' =
    ∃ (Y : SillyCtx V) (r r' : Term V), R r r' ∧ t = Y.plug r ∧ t' = Y.plug r' := by rfl
theorem sillyClosure_iff {R : Term V → Term V → Prop} {t t' : Term V} : SillyClosure R t t' ↔
    ∃ (Y : SillyCtx V) (r r' : Term V), R r r' ∧ t = Y.plug r ∧ t' = Y.plug r' := by rfl
theorem SillyClosure.of_root {R : Term V → Term V → Prop} {r r' : Term V} (h : R r r') :
    SillyClosure R r r' := ⟨SillyCtx.ofAux .hole, r, r', h, by simp, by simp⟩
theorem SillyClosure.of_nameClosure {R : Term V → Term V → Prop} {t t' : Term V}
    (h : NameClosure R t t') : SillyClosure R t t' := by
  rcases h with ⟨N, r, r', hr, rfl, rfl⟩; exact ⟨SillyCtx.ofName N, r, r', hr, by simp, by simp⟩
theorem SillyClosure.of_auxClosure {R : Term V → Term V → Prop} {t t' : Term V}
    (h : AuxClosure R t t') : SillyClosure R t t' := by
  rcases h with ⟨A, r, r', hr, rfl, rfl⟩; exact ⟨SillyCtx.ofAux A, r, r', hr, by simp, by simp⟩
theorem SillyClosure.aux_plug {R : Term V → Term V → Prop} (A : AuxCtx V) {t t' : Term V}
    (h : SillyClosure R t t') : SillyClosure R (A.plug t) (A.plug t') := by
  rcases h with ⟨Y, r, r', hr, rfl, rfl⟩
  refine ⟨⟨A.comp Y.aux, Y.name⟩, r, r', hr, ?_, ?_⟩ <;> simp [SillyCtx.plug_def, AuxCtx.plug_comp]
theorem SillyClosure.weakClosure {R : Term V → Term V → Prop} {t t' : Term V}
    (h : SillyClosure R t t') : WeakClosure R t t' := by
  rcases h with ⟨Y, r, r', hr, rfl, rfl⟩; simpa using WeakClosure.plug Y.toWeakCtx (.of_root hr)
theorem SillyClosure.perm {R : Term V → Term V → Prop}
    (hR : ∀ (π : Equiv.Perm V) r r', R r r' → R (r.perm π) (r'.perm π)) (π : Equiv.Perm V)
    {t t' : Term V} (h : SillyClosure R t t') : SillyClosure R (t.perm π) (t'.perm π) := by
  rcases h with ⟨Y, r, r', hr, rfl, rfl⟩
  exact ⟨Y.perm π, r.perm π, r'.perm π, hR π r r' hr,
    (SillyCtx.plug_perm π Y r).symm, (SillyCtx.plug_perm π Y r').symm⟩
theorem SillyClosure.fv_subset [Infinite V] {R : Term V → Term V → Prop}
    (hR : ∀ r r', R r r' → r'.fv ⊆ r.fv) {t t' : Term V} (h : SillyClosure R t t') :
    t'.fv ⊆ t.fv := h.weakClosure.fv_subset hR

section StrategySteps

variable [Infinite V]

/-- Call-by-name multiplicative step. -/
def StepNameMult (t t' : Term V) : Prop := NameClosure RootMult t t'
theorem stepNameMult_def (t t' : Term V) : StepNameMult t t' = NameClosure RootMult t t' := by rfl
theorem stepNameMult_iff {t t' : Term V} : StepNameMult t t' ↔ NameClosure RootMult t t' := by rfl
/-- Call-by-name exponential step. -/
def StepNameExp (t t' : Term V) : Prop := NameClosure (RootExp IsNameWeakCtx) t t'
theorem stepNameExp_def (t t' : Term V) :
    StepNameExp t t' = NameClosure (RootExp IsNameWeakCtx) t t' := by rfl
theorem stepNameExp_iff {t t' : Term V} :
    StepNameExp t t' ↔ NameClosure (RootExp IsNameWeakCtx) t t' := by rfl
/-- Call-by-silly multiplicative step. -/
def StepCbSMult (t t' : Term V) : Prop := SillyClosure RootMult t t'
theorem stepCbSMult_def (t t' : Term V) : StepCbSMult t t' = SillyClosure RootMult t t' := by rfl
theorem stepCbSMult_iff {t t' : Term V} : StepCbSMult t t' ↔ SillyClosure RootMult t t' := by rfl
/-- Call-by-silly garbage-collection-of-values step. -/
def StepCbSGCVal (t t' : Term V) : Prop := SillyClosure RootGCVal t t'
theorem stepCbSGCVal_def (t t' : Term V) : StepCbSGCVal t t' = SillyClosure RootGCVal t t' := by rfl
theorem stepCbSGCVal_iff {t t' : Term V} : StepCbSGCVal t t' ↔ SillyClosure RootGCVal t t' := by rfl
/-- Call-by-silly auxiliary exponential step. -/
def StepCbSEaa (t t' : Term V) : Prop := AuxClosure (RootExp IsSillyWeakCtx) t t'
theorem stepCbSEaa_def (t t' : Term V) :
    StepCbSEaa t t' = AuxClosure (RootExp IsSillyWeakCtx) t t' := by rfl
theorem stepCbSEaa_iff {t t' : Term V} :
    StepCbSEaa t t' ↔ AuxClosure (RootExp IsSillyWeakCtx) t t' := by rfl
/-- Call-by-silly name exponential step. -/
def StepCbSEyn (t t' : Term V) : Prop := SillyClosure (RootExp IsNameWeakCtx) t t'
theorem stepCbSEyn_def (t t' : Term V) :
    StepCbSEyn t t' = SillyClosure (RootExp IsNameWeakCtx) t t' := by rfl
theorem stepCbSEyn_iff {t t' : Term V} :
    StepCbSEyn t t' ↔ SillyClosure (RootExp IsNameWeakCtx) t t' := by rfl
/-- Non-erasing call-by-silly step. -/
def StepCbSNonGC (t t' : Term V) : Prop := StepCbSMult t t' ∨ StepCbSEaa t t' ∨ StepCbSEyn t t'
theorem stepCbSNonGC_def (t t' : Term V) :
    StepCbSNonGC t t' = (StepCbSMult t t' ∨ StepCbSEaa t t' ∨ StepCbSEyn t t') := by rfl
theorem stepCbSNonGC_iff {t t' : Term V} :
    StepCbSNonGC t t' ↔ StepCbSMult t t' ∨ StepCbSEaa t t' ∨ StepCbSEyn t t' := by rfl
/-- Full call-by-silly step. -/
def StepCbS (t t' : Term V) : Prop :=
  StepCbSMult t t' ∨ StepCbSEaa t t' ∨ StepCbSEyn t t' ∨ StepCbSGCVal t t'
theorem stepCbS_def (t t' : Term V) :
    StepCbS t t' = (StepCbSMult t t' ∨ StepCbSEaa t t' ∨ StepCbSEyn t t' ∨ StepCbSGCVal t t') := by
  rfl
theorem stepCbS_iff {t t' : Term V} :
    StepCbS t t' ↔ StepCbSMult t t' ∨ StepCbSEaa t t' ∨ StepCbSEyn t t' ∨ StepCbSGCVal t t' := by
      rfl

/-- Labels for call-by-silly strategy steps. -/
inductive CbSLabel : Type | mult | eaa | eyn | gcv deriving DecidableEq

/-- Labeled call-by-silly strategy step. -/
def StepCbSLabeled : CbSLabel → Term V → Term V → Prop
  | .mult, t, t' => StepCbSMult t t' | .eaa, t, t' => StepCbSEaa t t'
  | .eyn, t, t' => StepCbSEyn t t' | .gcv, t, t' => StepCbSGCVal t t'

theorem stepCbSLabeled_def (l : CbSLabel) (t t' : Term V) :
    StepCbSLabeled l t t' = match l with
      | .mult => StepCbSMult t t' | .eaa => StepCbSEaa t t'
      | .eyn => StepCbSEyn t t' | .gcv => StepCbSGCVal t t' := by cases l <;> rfl
@[simp] theorem stepCbSLabeled_mult (t t' : Term V) :
    StepCbSLabeled .mult t t' ↔ StepCbSMult t t' := by rfl
@[simp] theorem stepCbSLabeled_eaa (t t' : Term V) :
    StepCbSLabeled .eaa t t' ↔ StepCbSEaa t t' := by rfl
@[simp] theorem stepCbSLabeled_eyn (t t' : Term V) :
    StepCbSLabeled .eyn t t' ↔ StepCbSEyn t t' := by rfl
@[simp] theorem stepCbSLabeled_gcv (t t' : Term V) :
    StepCbSLabeled .gcv t t' ↔ StepCbSGCVal t t' := by rfl

/-- Labeled call-by-silly reduction sequences. -/
abbrev CbSSeq (t t' : Term V) : Type u := Relation.LabeledSeq StepCbSLabeled t t'
theorem cbSSeq_def (t t' : Term V) :
    CbSSeq t t' = Relation.LabeledSeq StepCbSLabeled t t' := by rfl

theorem stepCbS_iff_exists_labeled {t t' : Term V} :
    StepCbS t t' ↔ ∃ l : CbSLabel, StepCbSLabeled l t t' :=
  ⟨fun h => h.elim (fun h => ⟨.mult, h⟩) (fun h => h.elim (fun h => ⟨.eaa, h⟩)
      (fun h => h.elim (fun h => ⟨.eyn, h⟩) (fun h => ⟨.gcv, h⟩))),
    fun ⟨l, h⟩ => by
      cases l with
      | mult => exact Or.inl h | eaa => exact Or.inr (Or.inl h)
      | eyn => exact Or.inr (Or.inr (Or.inl h)) | gcv => exact Or.inr (Or.inr (Or.inr h))⟩

private theorem weakClosure_rootExp_stepWeakExp {P : WeakCtx V → Prop} {t t' : Term V}
    (h : WeakClosure (RootExp P) t t') : StepWeakExp t t' := by
  rw [stepWeakExp_iff, weakClosure_iff] at *
  rcases h with ⟨W, r, r', hr, rfl, rfl⟩; rw [rootExp_iff] at hr
  rcases hr with ⟨W₀, x, u, _, hx, hdisj, rfl, rfl⟩
  exact ⟨W, _, _, rootExp_iff.mpr ⟨W₀, x, u, trivial, hx, hdisj, rfl, rfl⟩, rfl, rfl⟩

theorem StepCbSMult.of_root {r r' : Term V} (h : RootMult r r') : StepCbSMult r r' :=
  SillyClosure.of_root h
theorem StepCbSMult.aux_plug (A : AuxCtx V) {t t' : Term V} (h : StepCbSMult t t') :
    StepCbSMult (A.plug t) (A.plug t') := SillyClosure.aux_plug A h
theorem StepCbSGCVal.of_root {r r' : Term V} (h : RootGCVal r r') : StepCbSGCVal r r' :=
  SillyClosure.of_root h
theorem StepCbSGCVal.aux_plug (A : AuxCtx V) {t t' : Term V} (h : StepCbSGCVal t t') :
    StepCbSGCVal (A.plug t) (A.plug t') := SillyClosure.aux_plug A h
theorem StepCbSEaa.of_root {r r' : Term V} (h : RootExp IsSillyWeakCtx r r') : StepCbSEaa r r' :=
  AuxClosure.of_root h
theorem StepCbSEaa.aux_plug (A : AuxCtx V) {t t' : Term V} (h : StepCbSEaa t t') :
    StepCbSEaa (A.plug t) (A.plug t') := AuxClosure.plug A h
theorem StepCbSEyn.of_root {r r' : Term V} (h : RootExp IsNameWeakCtx r r') : StepCbSEyn r r' :=
  SillyClosure.of_root h
theorem StepCbSEyn.aux_plug (A : AuxCtx V) {t t' : Term V} (h : StepCbSEyn t t') :
    StepCbSEyn (A.plug t) (A.plug t') := SillyClosure.aux_plug A h
theorem StepCbSNonGC.aux_plug (A : AuxCtx V) {t t' : Term V} (h : StepCbSNonGC t t') :
    StepCbSNonGC (A.plug t) (A.plug t') :=
  h.elim (fun h => Or.inl (h.aux_plug A))
    (fun h => h.elim (fun h => Or.inr (Or.inl (h.aux_plug A)))
      (fun h => Or.inr (Or.inr (h.aux_plug A))))
theorem StepNameMult.stepCbSMult {t t' : Term V} (h : StepNameMult t t') : StepCbSMult t t' :=
  SillyClosure.of_nameClosure h
theorem StepNameExp.stepCbSEyn {t t' : Term V} (h : StepNameExp t t') : StepCbSEyn t t' :=
  SillyClosure.of_nameClosure h
theorem StepNameMult.stepWeakMult {t t' : Term V} (h : StepNameMult t t') : StepWeakMult t t' :=
  stepWeakMult_iff.mpr h.weakClosure
theorem StepNameExp.stepWeakExp {t t' : Term V} (h : StepNameExp t t') : StepWeakExp t t' :=
  weakClosure_rootExp_stepWeakExp h.weakClosure
theorem StepCbSMult.stepWeakMult {t t' : Term V} (h : StepCbSMult t t') : StepWeakMult t t' :=
  stepWeakMult_iff.mpr h.weakClosure
theorem StepCbSGCVal.stepWeakGCVal {t t' : Term V} (h : StepCbSGCVal t t') : StepWeakGCVal t t' :=
  stepWeakGCVal_iff.mpr h.weakClosure
theorem StepCbSEaa.stepWeakExp {t t' : Term V} (h : StepCbSEaa t t') : StepWeakExp t t' :=
  weakClosure_rootExp_stepWeakExp h.weakClosure
theorem StepCbSEyn.stepWeakExp {t t' : Term V} (h : StepCbSEyn t t') : StepWeakExp t t' :=
  weakClosure_rootExp_stepWeakExp h.weakClosure
theorem StepCbSNonGC.stepWeakNonGC {t t' : Term V} (h : StepCbSNonGC t t') : StepWeakNonGC t t' :=
  h.elim (fun h => stepWeakNonGC_iff.mpr (Or.inl h.stepWeakMult))
    (fun h => h.elim (fun h => stepWeakNonGC_iff.mpr (Or.inr h.stepWeakExp))
      (fun h => stepWeakNonGC_iff.mpr (Or.inr h.stepWeakExp)))
theorem StepCbSNonGC.stepCbS {t t' : Term V} (h : StepCbSNonGC t t') : StepCbS t t' :=
  h.elim Or.inl (fun h => h.elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr (Or.inl h))))
theorem StepCbS.stepWeakSSC {t t' : Term V} (h : StepCbS t t') : StepWeakSSC t t' :=
  h.elim (fun h => stepWeakSSC_iff.mpr (Or.inl h.stepWeakMult))
    (fun h => h.elim (fun h => stepWeakSSC_iff.mpr (Or.inr (Or.inl h.stepWeakExp)))
      (fun h => h.elim (fun h => stepWeakSSC_iff.mpr (Or.inr (Or.inl h.stepWeakExp)))
        (fun h => stepWeakSSC_iff.mpr (Or.inr (Or.inr h.stepWeakGCVal)))))

theorem StepNameMult.perm (π : Equiv.Perm V) {t t' : Term V} (h : StepNameMult t t') :
    StepNameMult (t.perm π) (t'.perm π) := NameClosure.perm (fun π _ _ hr => hr.perm π) π h
theorem StepNameExp.perm (π : Equiv.Perm V) {t t' : Term V} (h : StepNameExp t t') :
    StepNameExp (t.perm π) (t'.perm π) :=
  NameClosure.perm (fun π _ _ hr => hr.perm π (fun _ hW => hW.perm π)) π h
theorem StepCbSMult.perm (π : Equiv.Perm V) {t t' : Term V} (h : StepCbSMult t t') :
    StepCbSMult (t.perm π) (t'.perm π) := SillyClosure.perm (fun π _ _ hr => hr.perm π) π h
theorem StepCbSGCVal.perm (π : Equiv.Perm V) {t t' : Term V} (h : StepCbSGCVal t t') :
    StepCbSGCVal (t.perm π) (t'.perm π) := SillyClosure.perm (fun π _ _ hr => hr.perm π) π h
theorem StepCbSEaa.perm (π : Equiv.Perm V) {t t' : Term V} (h : StepCbSEaa t t') :
    StepCbSEaa (t.perm π) (t'.perm π) :=
  AuxClosure.perm (fun π _ _ hr => hr.perm π (fun _ hW => hW.perm π)) π h
theorem StepCbSEyn.perm (π : Equiv.Perm V) {t t' : Term V} (h : StepCbSEyn t t') :
    StepCbSEyn (t.perm π) (t'.perm π) :=
  SillyClosure.perm (fun π _ _ hr => hr.perm π (fun _ hW => hW.perm π)) π h
theorem StepCbSNonGC.perm (π : Equiv.Perm V) {t t' : Term V} (h : StepCbSNonGC t t') :
    StepCbSNonGC (t.perm π) (t'.perm π) :=
  h.elim (fun h => Or.inl (h.perm π))
    (fun h => h.elim (fun h => Or.inr (Or.inl (h.perm π)))
      (fun h => Or.inr (Or.inr (h.perm π))))
theorem StepCbS.perm (π : Equiv.Perm V) {t t' : Term V} (h : StepCbS t t') :
    StepCbS (t.perm π) (t'.perm π) :=
  h.elim (fun h => Or.inl (h.perm π))
    (fun h => h.elim (fun h => Or.inr (Or.inl (h.perm π)))
      (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl (h.perm π))))
        (fun h => Or.inr (Or.inr (Or.inr (h.perm π))))))
theorem StepCbSLabeled.perm (π : Equiv.Perm V) {l : CbSLabel} {t t' : Term V}
    (h : StepCbSLabeled l t t') : StepCbSLabeled l (t.perm π) (t'.perm π) := by
  cases l with
  | mult => exact StepCbSMult.perm π h | eaa => exact StepCbSEaa.perm π h
  | eyn => exact StepCbSEyn.perm π h | gcv => exact StepCbSGCVal.perm π h

theorem StepNameMult.fv_subset {t t' : Term V} (h : StepNameMult t t') : t'.fv ⊆ t.fv :=
  h.stepWeakMult.fv_subset
theorem StepNameExp.fv_subset {t t' : Term V} (h : StepNameExp t t') : t'.fv ⊆ t.fv :=
  h.stepWeakExp.fv_subset
theorem StepCbSMult.fv_subset {t t' : Term V} (h : StepCbSMult t t') : t'.fv ⊆ t.fv :=
  h.stepWeakMult.fv_subset
theorem StepCbSEaa.fv_subset {t t' : Term V} (h : StepCbSEaa t t') : t'.fv ⊆ t.fv :=
  h.stepWeakExp.fv_subset
theorem StepCbSEyn.fv_subset {t t' : Term V} (h : StepCbSEyn t t') : t'.fv ⊆ t.fv :=
  h.stepWeakExp.fv_subset
theorem StepCbSGCVal.fv_subset {t t' : Term V} (h : StepCbSGCVal t t') : t'.fv ⊆ t.fv :=
  h.stepWeakGCVal.fv_subset
theorem StepCbSNonGC.fv_subset {t t' : Term V} (h : StepCbSNonGC t t') : t'.fv ⊆ t.fv :=
  h.stepWeakNonGC.fv_subset
theorem StepCbS.fv_subset {t t' : Term V} (h : StepCbS t t') : t'.fv ⊆ t.fv :=
  h.stepWeakSSC.fv_subset
theorem StepCbSNonGC.isClosed {t t' : Term V} (h : StepCbSNonGC t t') (hc : t.IsClosed) :
    t'.IsClosed := h.stepWeakNonGC.isClosed hc
theorem StepCbSGCVal.isClosed {t t' : Term V} (h : StepCbSGCVal t t') (hc : t.IsClosed) :
    t'.IsClosed := h.stepWeakGCVal.isClosed hc
theorem StepCbS.isClosed {t t' : Term V} (h : StepCbS t t') (hc : t.IsClosed) :
    t'.IsClosed := h.stepWeakSSC.isClosed hc

/-! ## Normal Form Characterizations -/

omit [Infinite V] in
private theorem finset_image_swap_eq {S : Finset V} {y y' : V} (hy : y ∉ S) (hy' : y' ∉ S) :
    S.image (Equiv.swap y y') = S := by
  ext z; simp only [Finset.mem_image]; constructor
  · rintro ⟨w, hw, rfl⟩
    rwa [Equiv.swap_apply_of_ne_of_ne (fun h => by subst h; exact hy hw)
      (fun h => by subst h; exact hy' hw)]
  · intro hz; exact ⟨z, hz, Equiv.swap_apply_of_ne_of_ne (fun h => by subst h; exact hy hz)
      (fun h => by subst h; exact hy' hz)⟩

omit [Infinite V] in
private theorem disjoint_image_swap {S T : Finset V} {x y : V} (hx : x ∉ T) (hy : y ∉ T)
    (h : Disjoint S T) : Disjoint (S.image (Equiv.swap y x)) T :=
  Finset.disjoint_left.mpr fun w hw hwt => by
    rcases Finset.mem_image.mp hw with ⟨z, hz, rfl⟩
    have hzx : z ≠ x := fun e => by subst e; rw [Equiv.swap_apply_right] at hwt; exact hy hwt
    have hzy : z ≠ y := fun e => by subst e; rw [Equiv.swap_apply_left] at hwt; exact hx hwt
    rw [Equiv.swap_apply_of_ne_of_ne hzy hzx] at hwt; exact Finset.disjoint_left.mp h hz hwt

private theorem nameCtx_exists_disjoint_plug_var (S : Finset V) (N : NameCtx V) (x : V)
    (hx : x ∉ N.capturedVars) : ∃ N' : NameCtx V, Disjoint N'.capturedVars S ∧
      x ∉ N'.capturedVars ∧ N.plug (.var x) = N'.plug (.var x) := by
  induction N generalizing S with
  | hole => exact ⟨.hole, by simp, by simp, rfl⟩
  | appL N u ih =>
    rcases ih S (by simpa using hx) with ⟨N', hd, hx', heq⟩
    exact ⟨.appL N' u, by simpa, by simpa, by simp [heq]⟩
  | esubL N y u ih =>
    simp only [NameCtx.capturedVars_esubL, Finset.mem_insert, not_or] at hx
    rcases ih (insert y S) hx.2 with ⟨N', hd, hx', heq⟩
    have hyN' : y ∉ N'.capturedVars := Finset.disjoint_right.mp hd (Finset.mem_insert_self y S)
    obtain ⟨y', hy'⟩ := Infinite.exists_notMem_finset
      (insert x (insert y (S ∪ (N'.plug (.var x)).fv ∪ N'.capturedVars)))
    simp only [Finset.mem_insert, Finset.mem_union, not_or] at hy'
    have hcap : (N'.swapVar y y').capturedVars = N'.capturedVars := by
      rw [NameCtx.capturedVars_swapVar]; exact finset_image_swap_eq hyN' hy'.2.2.2
    refine ⟨.esubL (N'.swapVar y y') y' u, ?_, ?_, ?_⟩
    · rw [NameCtx.capturedVars_esubL, Finset.disjoint_insert_left, hcap]
      exact ⟨hy'.2.2.1.1, hd.mono_right (Finset.subset_insert y S)⟩
    · simp [NameCtx.capturedVars_esubL, Ne.symm hy'.1, hcap, hx']
    · rw [NameCtx.plug_esubL, NameCtx.plug_esubL, heq,
        Term.esub_eq_esub_swap (Or.inr hy'.2.2.1.2), ← NameCtx.plug_swapVar, Term.swapVar_var,
        Equiv.swap_apply_of_ne_of_ne hx.1 (Ne.symm hy'.1)]

private theorem auxCtx_exists_disjoint_plug (S : Finset V) (A : AuxCtx V) (x : V) (t : Term V)
    (hx : x ∉ A.capturedVars) : ∃ (A' : AuxCtx V) (π : Equiv.Perm V),
      Disjoint A'.capturedVars S ∧ π x = x ∧ A.plug t = A'.plug (t.perm π) := by
  induction A generalizing S t with
  | hole => exact ⟨.hole, 1, by simp, rfl, by simp⟩
  | ansEsub a ha y A ih =>
    rcases ih S t hx with ⟨A', π, hd, hπx, heq⟩
    exact ⟨.ansEsub a ha y A', π, by simpa, hπx, by simp [heq]⟩
  | esubL A y u ih =>
    simp only [AuxCtx.capturedVars_esubL, Finset.mem_insert, not_or] at hx
    rcases ih (insert y S) t hx.2 with ⟨A', π, hd, hπx, heq⟩
    have hyA' : y ∉ A'.capturedVars := Finset.disjoint_right.mp hd (Finset.mem_insert_self y S)
    obtain ⟨y', hy'⟩ := Infinite.exists_notMem_finset
      (insert x (insert y (S ∪ (A'.plug (t.perm π)).fv ∪ A'.capturedVars)))
    simp only [Finset.mem_insert, Finset.mem_union, not_or] at hy'
    have hcap : (A'.swapVar y y').capturedVars = A'.capturedVars := by
      rw [AuxCtx.capturedVars_swapVar]; exact finset_image_swap_eq hyA' hy'.2.2.2
    refine ⟨.esubL (A'.swapVar y y') y' u, Equiv.swap y y' * π, ?_, ?_, ?_⟩
    · rw [AuxCtx.capturedVars_esubL, Finset.disjoint_insert_left, hcap]
      exact ⟨hy'.2.2.1.1, hd.mono_right (Finset.subset_insert y S)⟩
    · simp [hπx, Equiv.swap_apply_of_ne_of_ne hx.1 (Ne.symm hy'.1)]
    · rw [AuxCtx.plug_esubL, AuxCtx.plug_esubL, heq, Term.esub_eq_esub_swap (Or.inr hy'.2.2.1.2),
        ← AuxCtx.plug_swapVar, Term.swapVar_apply, Term.perm_mul]

private theorem sillyCtx_exists_disjoint_plug_var (S : Finset V) (Y : SillyCtx V) (x : V)
    (hx : x ∉ Y.capturedVars) : ∃ Y' : SillyCtx V, Disjoint Y'.capturedVars S ∧
      x ∉ Y'.capturedVars ∧ Y.plug (.var x) = Y'.plug (.var x) := by
  simp only [SillyCtx.capturedVars_eq, Finset.mem_union, not_or] at hx
  rcases auxCtx_exists_disjoint_plug (insert x S) Y.aux x (Y.name.plug (.var x)) hx.1 with
    ⟨A', π, hdA, hπx, heqA⟩
  have hxNπ : x ∉ (Y.name.perm π).capturedVars := by
    rw [NameCtx.mem_capturedVars_perm_iff, π.symm_apply_eq.mpr hπx.symm]; exact hx.2
  rcases nameCtx_exists_disjoint_plug_var S (Y.name.perm π) x hxNπ with ⟨N', hdN, hxN', heqN⟩
  refine ⟨⟨A', N'⟩, by simp [hdA.mono_right (Finset.subset_insert x S), hdN],
    by simp [Finset.disjoint_right.mp hdA (Finset.mem_insert_self x S), hxN'], ?_⟩
  rw [SillyCtx.plug_def, heqA, ← NameCtx.plug_perm, Term.perm_var, hπx, heqN, SillyCtx.plug_mk]

private theorem isNormalForm_stepNameNonGC_cases {t : Term V}
    (hnf : Relation.IsNormalForm (fun a b => StepNameMult a b ∨ StepNameExp a b) t) :
    (∃ (L : SubCtx V) (x : V) (b : Term V), t = L.plug (.lam x b)) ∨
      (∃ (N : NameCtx V) (x : V), x ∉ N.capturedVars ∧ t = N.plug (.var x)) := by
  induction t using Term.induction with
  | var x => exact Or.inr ⟨.hole, x, by simp, by simp⟩
  | lam x b => exact Or.inl ⟨.hole, x, b, by simp⟩
  | app t u iht _ =>
    rcases iht (fun _ h => h.elim
      (fun h => hnf _ (Or.inl (by simpa [StepNameMult] using NameClosure.plug (.appL .hole u) h)))
      (fun h => hnf _ (Or.inr (by simpa [StepNameExp] using NameClosure.plug (.appL .hole u) h))))
      with ⟨L, x, b, rfl⟩ | ⟨N, x, hx, rfl⟩
    · obtain ⟨L', π, hd, heq⟩ := SubCtx.exists_disjoint_plug u.fv L (.lam x b)
      rcases (Term.isValue_iff _).mp ((Term.isValue_perm π _).mpr
        ((Term.isValue_iff _).mpr ⟨x, b, rfl⟩)) with ⟨y, c, hlam⟩
      exact absurd (NameClosure.of_root (rootMult_iff.mpr ⟨L', y, c, u, hd, by rw [heq, hlam],
        rfl⟩)) (fun h => hnf _ (Or.inl h))
    · exact Or.inr ⟨.appL N u, x, by simpa, by simp⟩
  | esub t z u iht _ =>
    rcases iht (fun _ h => h.elim
      (fun h => hnf _ (Or.inl (by
        simpa [StepNameMult] using NameClosure.plug (.esubL .hole z u) h)))
      (fun h => hnf _ (Or.inr (by
        simpa [StepNameExp] using NameClosure.plug (.esubL .hole z u) h))))
      with ⟨L, x, b, rfl⟩ | ⟨N, x, hx, rfl⟩
    · exact Or.inl ⟨.esub L z u, x, b, by simp⟩
    · by_cases hxz : x = z
      · subst hxz
        obtain ⟨z', hz'⟩ := Infinite.exists_notMem_finset (u.fv ∪ (N.plug (.var x)).fv)
        simp only [Finset.mem_union, not_or] at hz'
        rcases nameCtx_exists_disjoint_plug_var (insert z' u.fv) (N.swapVar x z') z' (by
          rw [NameCtx.mem_capturedVars_swapVar_iff, Equiv.swap_apply_right]; exact hx) with
          ⟨N', hdN', hz'N', heqN'⟩
        have hstep : StepNameExp (.esub (N.plug (.var x)) x u) (.esub (N'.plug u) z' u) := by
          rw [Term.esub_eq_esub_swap (Or.inr hz'.2), ← NameCtx.plug_swapVar, Term.swapVar_var,
            Equiv.swap_apply_left, heqN']
          exact NameClosure.of_root (rootExp_iff.mpr ⟨N'.toWeakCtx, z', u,
            isNameWeakCtx_toWeakCtx N', by simpa,
            by rw [NameCtx.capturedVars_toWeakCtx, Finset.disjoint_insert_left]
               exact ⟨hz'.1, (Finset.disjoint_insert_right.mp hdN').2⟩, by simp, by simp⟩)
        exact absurd hstep (fun h => hnf _ (Or.inr h))
      · exact Or.inr ⟨.esubL N z u, x, by simp [NameCtx.capturedVars_esubL, hxz, hx], by simp⟩

private theorem isNormalForm_stepCbSNonGC_cases {t : Term V}
    (hnf : Relation.IsNormalForm StepCbSNonGC t) :
    IsAnswer t ∨ ∃ (Y : SillyCtx V) (x : V), x ∉ Y.capturedVars ∧ t = Y.plug (.var x) := by
  induction t using Term.induction with
  | var x => exact Or.inr ⟨SillyCtx.ofAux .hole, x, by simp, by simp⟩
  | lam x b => exact Or.inl (.val ((Term.isValue_iff _).mpr ⟨x, b, rfl⟩))
  | app t u =>
    rcases isNormalForm_stepNameNonGC_cases (fun _ h => hnf _ (h.elim
      (fun h => Or.inl h.stepCbSMult) (fun h => Or.inr (Or.inr h.stepCbSEyn))))
      with ⟨L, x, b, heq⟩ | ⟨N, x, hx, heq⟩
    · exact absurd heq.symm (SubCtx.plug_lam_ne_app L x b t u)
    · cases N with
      | hole => simp only [NameCtx.plug_hole] at heq; exact absurd heq.symm (Term.var_ne_app x t u)
      | appL N v =>
        simp only [NameCtx.plug_appL, Term.app_inj] at heq
        exact Or.inr ⟨SillyCtx.ofName (.appL N v), x, by simpa using hx, by simp [heq.1, heq.2]⟩
      | esubL N y v =>
        simp only [NameCtx.plug_esubL] at heq; exact absurd heq.symm (Term.esub_ne_app _ y v t u)
  | esub t z u iht ihu =>
    rcases iht (fun _ h => hnf _ (h.aux_plug (.esubL .hole z u))) with ht | ⟨Y, x, hx, rfl⟩
    · rcases ihu (fun _ h => hnf _ (h.aux_plug (.ansEsub t ht z .hole))) with hu | ⟨Y, x, hx, rfl⟩
      · exact Or.inl (.esub z ht hu)
      · exact Or.inr ⟨⟨.ansEsub t ht z Y.aux, Y.name⟩, x, by simpa using hx,
          by simp [SillyCtx.plug_def]⟩
    · by_cases hxz : x = z
      · subst hxz
        obtain ⟨z', hz'⟩ := Infinite.exists_notMem_finset (u.fv ∪ (Y.plug (.var x)).fv)
        simp only [Finset.mem_union, not_or] at hz'
        rcases sillyCtx_exists_disjoint_plug_var (insert z' u.fv) (Y.swapVar x z') z' (by
          rw [SillyCtx.mem_capturedVars_swapVar_iff, Equiv.swap_apply_right]; exact hx) with
          ⟨Y', hdY', hz'Y', heqY'⟩
        have hstep : StepCbSEaa (.esub (Y.plug (.var x)) x u) (.esub (Y'.plug u) z' u) := by
          rw [Term.esub_eq_esub_swap (Or.inr hz'.2), ← SillyCtx.plug_swapVar, Term.swapVar_var,
            Equiv.swap_apply_left, heqY']
          exact AuxClosure.of_root (rootExp_iff.mpr ⟨Y'.toWeakCtx, z', u,
            isSillyWeakCtx_toWeakCtx Y', by rw [← SillyCtx.capturedVars_def]; exact hz'Y',
            by rw [← SillyCtx.capturedVars_def, Finset.disjoint_insert_left]
               exact ⟨hz'.1, (Finset.disjoint_insert_right.mp hdY').2⟩, by simp, by simp⟩)
        exact absurd hstep (fun h => hnf _ (Or.inr (Or.inl h)))
      · exact Or.inr ⟨⟨.esubL Y.aux z u, Y.name⟩, x,
          by simpa [SillyCtx.capturedVars_eq, hxz] using hx, by simp [SillyCtx.plug_def]⟩

/-- Normal forms of `StepCbSNonGC` on open-value-free terms are precisely answers. -/
theorem isNormalForm_stepCbSNonGC_iff_isAnswer {t : Term V} (hofv : t.ofv = ∅) :
    Relation.IsNormalForm StepCbSNonGC t ↔ IsAnswer t := by
  refine ⟨fun hnf => ?_, fun ha t' ht' =>
    (isNormalForm_stepWeakNonGC_iff_isAnswer hofv).mpr ha t' ht'.stepWeakNonGC⟩
  rcases isNormalForm_stepCbSNonGC_cases hnf with ha | ⟨Y, x, hx, rfl⟩
  · exact ha
  · have hmem : x ∈ (Y.plug (.var x)).ofv := by
      rw [← SillyCtx.plug_toWeakCtx]
      exact WeakCtx.mem_ofv_plug_of_notMem_capturedVars (by simp)
        (by rw [← SillyCtx.capturedVars_def]; exact hx)
    rw [hofv] at hmem; simp at hmem

private theorem isAnswer_isNormalForm_stepCbSGCVal_isStrictAnswer {t : Term V}
    (ha : IsAnswer t) (hnf : Relation.IsNormalForm StepCbSGCVal t) : IsStrictAnswer t := by
  induction ha with
  | val hv => exact .val hv
  | @esub a a' x ha ha' iha iha' =>
    refine .esub x (iha (fun b hb => hnf _ (SillyClosure.aux_plug (.esubL .hole x a') hb)))
      (iha' (fun b hb => hnf _ (SillyClosure.aux_plug (.ansEsub a ha x .hole) hb))) ?_
    by_contra hnot
    obtain ⟨L, y, b, hd, rfl⟩ := ha'.exists_subCtx_lam_disjoint a.fv
    exact hnf (L.plug a) (SillyClosure.of_root
      (rootGCVal_iff.mpr ⟨L, a, .lam y b, x, by simp [Term.isValue_iff], hnot, hd, rfl, rfl⟩))

/-- Equivalence of `StepWeakSSC`-normal forms, `StepCbS`-normal forms, and strict answers
on open-value-free terms. -/
theorem tfae_normalForm_stepCbS {t : Term V} (hofv : t.ofv = ∅) :
    List.TFAE [Relation.IsNormalForm StepWeakSSC t, Relation.IsNormalForm StepCbS t,
      IsStrictAnswer t] := by
  have h12 : Relation.IsNormalForm StepWeakSSC t → Relation.IsNormalForm StepCbS t :=
    fun h t' ht' => h t' ht'.stepWeakSSC
  have h23 : Relation.IsNormalForm StepCbS t → IsStrictAnswer t := fun h =>
    isAnswer_isNormalForm_stepCbSGCVal_isStrictAnswer
      ((isNormalForm_stepCbSNonGC_iff_isAnswer hofv).mp (fun t' ht' => h t' ht'.stepCbS))
      (fun t' ht' => h t' (Or.inr (Or.inr (Or.inr ht'))))
  have h31 : IsStrictAnswer t → Relation.IsNormalForm StepWeakSSC t := fun h =>
    h.isNormalForm_stepWeakSSC
  intro p hp q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
    first | exact Iff.rfl | exact ⟨h12, fun h => h31 (h23 h)⟩ | exact ⟨fun h => h23 (h12 h), h31⟩ |
      exact ⟨fun h => h31 (h23 h), h12⟩ | exact ⟨h23, fun h => h12 (h31 h)⟩ |
      exact ⟨h31, fun h => h23 (h12 h)⟩ | exact ⟨fun h => h12 (h31 h), h23⟩

/-! ## Top-Level Silly Context Decomposition and Determinism -/

theorem SillyCtx.plug_var_not_isAnswer {Y : SillyCtx V} {x : V}
    (hx : x ∉ Y.capturedVars) : ¬ IsAnswer (Y.plug (.var x)) := fun h => by
  have hmem : x ∈ (Y.plug (.var x)).ofv := by
    rw [← SillyCtx.plug_toWeakCtx]
    exact WeakCtx.mem_ofv_plug_of_notMem_capturedVars (by simp)
      (by rw [← SillyCtx.capturedVars_def]; exact hx)
  rw [h.ofv_eq_empty] at hmem; simp at hmem

theorem SillyCtx.notMem_fv_plug (Y : SillyCtx V) {t u : Term V} {y : V}
    (hyu : y ∉ u.fv) (hyt : y ∉ (Y.plug t).fv) : y ∉ (Y.plug u).fv := fun hmem => by
  rw [← SillyCtx.plug_toWeakCtx] at hmem
  rcases Finset.mem_union.mp (WeakCtx.fv_plug_subset Y.toWeakCtx u hmem) with h1 | h2
  · exact hyu h1
  · exact hyt (by rw [← SillyCtx.plug_toWeakCtx]; exact WeakCtx.fv_subset_plug Y.toWeakCtx t h2)

omit [Infinite V] in
private theorem sillyCtx_disjoint_swap (Y : SillyCtx V) {T : Finset V} {x y : V}
    (hx : x ∉ T) (hy : y ∉ T) (hd : Disjoint Y.capturedVars T) :
    Disjoint (Y.swapVar y x).capturedVars T := by
  rw [SillyCtx.swapVar_apply, SillyCtx.capturedVars_perm]; exact disjoint_image_swap hx hy hd

private theorem sillyCtx_plug_var_unique_aux (n : ℕ) :
    ∀ {Y₁ Y₂ : SillyCtx V} {x₁ x₂ : V},
      (Y₁.plug (.var x₁)).size ≤ n → x₁ ∉ Y₁.capturedVars → x₂ ∉ Y₂.capturedVars →
      Y₁.plug (.var x₁) = Y₂.plug (.var x₂) →
      x₁ = x₂ ∧ ∀ u : Term V, Disjoint (insert x₁ Y₁.capturedVars) u.fv →
        Disjoint (insert x₂ Y₂.capturedVars) u.fv → Y₁.plug u = Y₂.plug u := by
  induction n with
  | zero => intro Y₁ _ x₁ _ hsz; exact absurd hsz (Nat.not_le_of_gt (Term.size_pos _))
  | succ n ih =>
    intro Y₁ Y₂ x₁ x₂ hsz hx₁ hx₂ heq
    rw [← Y₁.top_plug, ← Y₂.top_plug] at heq; rw [← Y₁.top_plug] at hsz
    rw [← Y₁.top_capturedVars] at hx₁; rw [← Y₂.top_capturedVars] at hx₂
    have hres : x₁ = x₂ ∧ ∀ u : Term V, Disjoint (insert x₁ Y₁.top.capturedVars) u.fv →
        Disjoint (insert x₂ Y₂.top.capturedVars) u.fv → Y₁.top.plug u = Y₂.top.plug u := by
      cases hT₁ : Y₁.top with
      | hole =>
        cases hT₂ : Y₂.top with
        | hole =>
          simp only [hT₁, hT₂, SillyTop.plug_hole, Term.var_inj] at heq; subst heq
          exact ⟨rfl, fun _ _ _ => rfl⟩
        | appL | esubL | ansEsub => simp [hT₁, hT₂] at heq
      | appL N₁ v₁ =>
        cases hT₂ : Y₂.top with
        | hole | esubL | ansEsub => simp [hT₁, hT₂] at heq
        | appL N₂ v₂ =>
          simp only [hT₁, hT₂, SillyTop.plug_appL, Term.app_inj] at heq
          rcases heq with ⟨heq1, rfl⟩; simp only [hT₁, SillyTop.plug_appL, Term.size_app] at hsz
          simp only [hT₁, hT₂, SillyTop.capturedVars_appL] at hx₁ hx₂
          obtain ⟨rfl, hfn⟩ := ih (Y₁ := .ofName N₁) (Y₂ := .ofName N₂) (x₁ := x₁) (x₂ := x₂)
            (by simp only [SillyCtx.plug_ofName]; omega) (by simpa using hx₁)
            (by simpa using hx₂) (by simpa using heq1)
          exact ⟨rfl, fun u hd₁ hd₂ => by
            simpa [SillyTop.plug_appL] using congrArg (Term.app · v₁)
              (hfn u (by simpa using hd₁) (by simpa using hd₂))⟩
      | ansEsub a₁ ha₁ y₁ Y₁' =>
        cases hT₂ : Y₂.top with
        | hole | appL => simp [hT₁, hT₂] at heq
        | esubL Y₂' y₂ v₂ =>
          simp only [hT₁, hT₂, SillyTop.plug_ansEsub, SillyTop.plug_esubL,
            Term.esub_eq_esub_iff] at heq
          simp only [hT₂, SillyTop.capturedVars_esubL, Finset.mem_insert, not_or] at hx₂
          rcases heq with ⟨_, ⟨rfl, h1⟩ | ⟨_, _, h1⟩⟩
          · exact absurd (h1 ▸ ha₁) (SillyCtx.plug_var_not_isAnswer hx₂.2)
          · have h1' := congrArg (Term.swapVar y₂ y₁) h1; rw [Term.swapVar_swapVar] at h1'
            exact absurd (h1' ▸ ha₁.swapVar y₂ y₁) (SillyCtx.plug_var_not_isAnswer hx₂.2)
        | ansEsub a₂ ha₂ y₂ Y₂' =>
          simp only [hT₁, hT₂, SillyTop.plug_ansEsub, Term.esub_eq_esub_iff] at heq
          simp only [hT₁, SillyTop.plug_ansEsub, Term.size_esub] at hsz
          simp only [hT₁, hT₂, SillyTop.capturedVars_ansEsub] at hx₁ hx₂
          obtain ⟨rfl, hfn⟩ := ih (by omega) hx₁ hx₂ heq.1
          exact ⟨rfl, fun u hd₁ hd₂ => by
            simp only [SillyTop.plug_ansEsub, SillyTop.capturedVars_ansEsub] at hd₁ hd₂ ⊢
            rw [hfn u hd₁ hd₂, Term.esub_eq_esub_iff]; exact ⟨rfl, heq.2⟩⟩
      | esubL Y₁' y₁ v₁ =>
        cases hT₂ : Y₂.top with
        | hole | appL => simp [hT₁, hT₂] at heq
        | ansEsub a₂ ha₂ y₂ Y₂' =>
          simp only [hT₁, hT₂, SillyTop.plug_esubL, SillyTop.plug_ansEsub,
            Term.esub_eq_esub_iff] at heq
          simp only [hT₁, SillyTop.capturedVars_esubL, Finset.mem_insert, not_or] at hx₁
          rcases heq with ⟨_, ⟨rfl, h1⟩ | ⟨_, _, h1⟩⟩
          · exact absurd (h1.symm ▸ ha₂) (SillyCtx.plug_var_not_isAnswer hx₁.2)
          · exact absurd (h1 ▸ ha₂.swapVar y₂ y₁) (SillyCtx.plug_var_not_isAnswer hx₁.2)
        | esubL Y₂' y₂ v₂ =>
          simp only [hT₁, hT₂, SillyTop.plug_esubL, Term.esub_eq_esub_iff] at heq
          simp only [hT₁, SillyTop.plug_esubL, Term.size_esub] at hsz
          simp only [hT₁, hT₂, SillyTop.capturedVars_esubL, Finset.mem_insert, not_or] at hx₁ hx₂
          rcases heq with ⟨rfl, ⟨rfl, hplug⟩ | ⟨_, hyfv, hplug⟩⟩
          · obtain ⟨rfl, hfn⟩ := ih (by omega) hx₁.2 hx₂.2 hplug
            exact ⟨rfl, fun u hd₁ hd₂ => by
              simp only [SillyTop.plug_esubL, SillyTop.capturedVars_esubL] at hd₁ hd₂ ⊢
              rw [hfn u (hd₁.mono_left (Finset.insert_subset_insert x₁ (Finset.subset_insert y₁ _)))
                (hd₂.mono_left (Finset.insert_subset_insert x₁ (Finset.subset_insert y₁ _)))]⟩
          · have hx₂fv : x₂ ∈ (Y₂'.plug (.var x₂)).fv := by
              rw [← SillyCtx.plug_toWeakCtx]
              exact WeakCtx.fv_sdiff_capturedVars_subset Y₂'.toWeakCtx (.var x₂)
                (Finset.mem_sdiff.mpr ⟨by simp, by rw [← SillyCtx.capturedVars_def]; exact hx₂.2⟩)
            have hy₁x₂ : y₁ ≠ x₂ := fun h => hyfv (h ▸ hx₂fv)
            have hswap_plug : (Y₂'.plug (.var x₂)).swapVar y₂ y₁ =
                (Y₂'.swapVar y₂ y₁).plug (.var x₂) := by
              rw [← SillyCtx.plug_swapVar, Term.swapVar_var,
                Equiv.swap_apply_of_ne_of_ne hx₂.1 hy₁x₂.symm]
            have hx₂_swap : x₂ ∉ (Y₂'.swapVar y₂ y₁).capturedVars := by
              rw [SillyCtx.mem_capturedVars_swapVar_iff,
                Equiv.swap_apply_of_ne_of_ne hx₂.1 hy₁x₂.symm]
              exact hx₂.2
            obtain ⟨rfl, hfn⟩ := ih (by omega) hx₁.2 hx₂_swap (hplug.trans hswap_plug)
            refine ⟨rfl, fun u hd₁ hd₂ => ?_⟩
            simp only [SillyTop.plug_esubL, SillyTop.capturedVars_esubL] at hd₁ hd₂ ⊢
            have hy₁u : y₁ ∉ u.fv := Finset.disjoint_left.mp hd₁
              (Finset.mem_insert_of_mem (Finset.mem_insert_self y₁ _))
            have hy₂u : y₂ ∉ u.fv := Finset.disjoint_left.mp hd₂
              (Finset.mem_insert_of_mem (Finset.mem_insert_self y₂ _))
            have hdu₂ : Disjoint (insert x₁ (Y₂'.swapVar y₂ y₁).capturedVars) u.fv := by
              rw [Finset.disjoint_insert_left]
              exact ⟨Finset.disjoint_left.mp hd₂ (Finset.mem_insert_self _ _),
                sillyCtx_disjoint_swap Y₂' hy₁u hy₂u (hd₂.mono_left
                  fun _ hz => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz))⟩
            have huswap : u.swapVar y₂ y₁ = u := by
              rw [← Term.subst_swapVar_of_notMem_fv hy₁u, Term.subst_of_notMem_fv hy₂u]
            have hy₁_plug : y₁ ∉ (Y₂'.plug u).fv := Y₂'.notMem_fv_plug hy₁u hyfv
            have hu_sw : (Y₂'.swapVar y₂ y₁).plug u = (Y₂'.plug u).swapVar y₂ y₁ := by
              conv_lhs => rw [← huswap, SillyCtx.plug_swapVar]
            rw [Term.esub_eq_esub_swap (Or.inr hy₁_plug), ← hu_sw, ← hfn u
              (hd₁.mono_left (Finset.insert_subset_insert x₁ (Finset.subset_insert y₁ _))) hdu₂]
    refine ⟨hres.1, fun u hd₁ hd₂ => ?_⟩
    rw [← Y₁.top_plug, ← Y₂.top_plug]
    exact hres.2 u (by rwa [Y₁.top_capturedVars]) (by rwa [Y₂.top_capturedVars])

/-- Unique decomposition of a variable occurrence inside a silly context. -/
theorem SillyCtx.plug_var_unique {Y₁ Y₂ : SillyCtx V} {x₁ x₂ : V}
    (hx₁ : x₁ ∉ Y₁.capturedVars) (hx₂ : x₂ ∉ Y₂.capturedVars)
    (heq : Y₁.plug (.var x₁) = Y₂.plug (.var x₂)) :
    x₁ = x₂ ∧ ∀ u : Term V, Disjoint (insert x₁ Y₁.capturedVars) u.fv →
      Disjoint (insert x₂ Y₂.capturedVars) u.fv → Y₁.plug u = Y₂.plug u :=
  sillyCtx_plug_var_unique_aux _ (le_refl _) hx₁ hx₂ heq

/-- Unique decomposition of a variable occurrence inside a call-by-name context. -/
theorem NameCtx.plug_var_unique {N₁ N₂ : NameCtx V} {x₁ x₂ : V}
    (hx₁ : x₁ ∉ N₁.capturedVars) (hx₂ : x₂ ∉ N₂.capturedVars)
    (heq : N₁.plug (.var x₁) = N₂.plug (.var x₂)) :
    x₁ = x₂ ∧ ∀ u : Term V, Disjoint (insert x₁ N₁.capturedVars) u.fv →
      Disjoint (insert x₂ N₂.capturedVars) u.fv → N₁.plug u = N₂.plug u := by
  simpa using SillyCtx.plug_var_unique (Y₁ := SillyCtx.ofName N₁) (Y₂ := SillyCtx.ofName N₂)
    (by simpa using hx₁) (by simpa using hx₂) (by simpa using heq)

/-- Exact free variables of plugging a term into a substitution context. -/
theorem SubCtx.fv_plug (L : SubCtx V) (t : Term V) :
    (L.plug t).fv = (t.fv \ L.capturedVars) ∪ L.fv := by
  apply Finset.Subset.antisymm
  · induction L with
    | hole => simp
    | esub L x u ih =>
      simp only [SubCtx.plug_esub, Term.fv_esub, SubCtx.capturedVars_esub, SubCtx.fv_esub]
      intro z hz; rcases Finset.mem_union.mp hz with hz1 | hz2
      · rw [Finset.mem_erase] at hz1; rcases Finset.mem_union.mp (ih hz1.2) with h | h
        · rw [Finset.mem_sdiff] at h
          exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h.1, by simp [hz1.1, h.2]⟩)
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hz1.1, h⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ hz2)
  · rw [Finset.union_subset_iff]
    refine ⟨SubCtx.fv_sdiff_capturedVars_subset L t, ?_⟩
    rw [← SubCtx.plug_toWeakCtx, ← SubCtx.fv_toWeakCtx]
    exact WeakCtx.fv_subset_plug L.toWeakCtx t

omit [Infinite V] in
private theorem subCtx_plug_lam_eq_lam_inv {L : SubCtx V} {x y : V} {b c : Term V}
    (h : L.plug (.lam x b) = .lam y c) : L = .hole := by
  cases L with
  | hole => rfl
  | esub L z u => simp only [SubCtx.plug_esub] at h; exact absurd h (Term.esub_ne_lam _ z u y c)

/-- Confluence of two substitution-context decompositions of the same abstraction term. -/
theorem SubCtx.plug_lam_join {L₁ L₂ : SubCtx V} {x₁ x₂ : V} {b₁ b₂ s : Term V}
    (hd₁ : Disjoint L₁.capturedVars s.fv) (hd₂ : Disjoint L₂.capturedVars s.fv)
    (heq : L₁.plug (.lam x₁ b₁) = L₂.plug (.lam x₂ b₂)) :
    L₁.plug s = L₂.plug s ∧ (∀ u : Term V, Disjoint L₁.capturedVars u.fv →
      Disjoint L₂.capturedVars u.fv → L₁.plug (.esub b₁ x₁ u) = L₂.plug (.esub b₂ x₂ u)) := by
  induction L₁ generalizing L₂ x₂ b₂ with
  | hole =>
    simp only [SubCtx.plug_hole] at heq; obtain rfl := subCtx_plug_lam_eq_lam_inv heq.symm
    simp only [SubCtx.plug_hole, Term.lam_eq_lam_iff] at heq
    refine ⟨by simp, fun u _ _ => ?_⟩
    rcases heq with ⟨rfl, rfl⟩ | ⟨_, hfv, rfl⟩
    · simp
    · simp only [SubCtx.plug_hole]; exact (Term.esub_eq_esub_swap (Or.inr hfv)).symm
  | esub L₁ y₁ v₁ ih =>
    cases L₂ with
    | hole =>
      simp only [SubCtx.plug_esub, SubCtx.plug_hole] at heq
      exact absurd heq (Term.esub_ne_lam _ y₁ v₁ x₂ b₂)
    | esub L₂ y₂ v₂ =>
      simp only [SubCtx.capturedVars_esub, Finset.disjoint_insert_left] at hd₁ hd₂
      simp only [SubCtx.plug_esub, Term.esub_eq_esub_iff] at heq
      rcases heq with ⟨rfl, ⟨rfl, hplug⟩ | ⟨_, hyfv, hplug⟩⟩
      · obtain ⟨hs, hfn⟩ := ih hd₁.2 hd₂.2 hplug
        refine ⟨by simp [hs], fun u hu₁ hu₂ => ?_⟩
        simp only [SubCtx.capturedVars_esub, Finset.disjoint_insert_left] at hu₁ hu₂
        simp [hfn u hu₁.2 hu₂.2]
      · have hcap_sw : ∀ (t : Term V), y₁ ∉ t.fv → y₂ ∉ t.fv → Disjoint L₂.capturedVars t.fv →
            Disjoint (L₂.swapVar y₂ y₁).capturedVars t.fv := fun t h1 h2 h => by
          rw [SubCtx.capturedVars_swapVar]; exact disjoint_image_swap h1 h2 h
        have hplug' : L₁.plug (.lam x₁ b₁) =
            (L₂.swapVar y₂ y₁).plug (.lam (Equiv.swap y₂ y₁ x₂) (b₂.swapVar y₂ y₁)) := by
          rw [hplug, ← SubCtx.plug_swapVar, Term.swapVar_lam]
        obtain ⟨hs, hfn⟩ := ih hd₁.2 (hcap_sw s hd₁.1 hd₂.1 hd₂.2) hplug'
        have hy₁_s : y₁ ∉ (L₂.plug s).fv := by
          rw [SubCtx.fv_plug, Finset.mem_union, not_or]
          exact ⟨fun h => hd₁.1 (Finset.mem_sdiff.mp h).1,
            fun h => hyfv (by rw [SubCtx.fv_plug]; exact Finset.mem_union_right _ h)⟩
        refine ⟨?_, fun u hu₁ hu₂ => ?_⟩
        · rw [SubCtx.plug_esub, SubCtx.plug_esub, Term.esub_eq_esub_swap (Or.inr hy₁_s),
            ← SubCtx.plug_swapVar, ← Term.subst_swapVar_of_notMem_fv hd₁.1,
            Term.subst_of_notMem_fv hd₂.1, hs]
        · simp only [SubCtx.capturedVars_esub, Finset.disjoint_insert_left] at hu₁ hu₂
          have hfn' := hfn u hu₁.2 (hcap_sw u hu₁.1 hu₂.1 hu₂.2)
          have hy₁_u : y₁ ∉ (L₂.plug (.esub b₂ x₂ u)).fv := by
            rw [SubCtx.fv_plug, Finset.mem_union, not_or]
            refine ⟨fun h => ?_,
              fun h => hyfv (by rw [SubCtx.fv_plug]; exact Finset.mem_union_right _ h)⟩
            have hm := (Finset.mem_sdiff.mp h).1; rw [Term.fv_esub, Finset.mem_union] at hm
            rcases hm with hb | hu
            · rw [Finset.mem_erase] at hb
              exact hyfv (by
                rw [SubCtx.fv_plug]; exact Finset.mem_union_left _
                  (Finset.mem_sdiff.mpr ⟨by simp [Term.fv_lam, hb.1, hb.2],
                    (Finset.mem_sdiff.mp h).2⟩))
            · exact absurd hu hu₁.1
          rw [SubCtx.plug_esub, SubCtx.plug_esub, Term.esub_eq_esub_swap (Or.inr hy₁_u),
            ← SubCtx.plug_swapVar, Term.swapVar_esub, ← Term.subst_swapVar_of_notMem_fv hu₁.1,
            Term.subst_of_notMem_fv hu₂.1, hfn']

private theorem isDeterministic_rootMult : Relation.IsDeterministic (RootMult (V := V)) := by
  rw [Relation.isDeterministic_iff]; intro r r₁ r₂ h₁ h₂
  rw [rootMult_iff] at h₁ h₂; rcases h₁ with ⟨L₁, x₁, b₁, u₁, hd₁, rfl, rfl⟩
  rcases h₂ with ⟨L₂, x₂, b₂, u₂, hd₂, heq, rfl⟩; rw [Term.app_inj] at heq
  rcases heq with ⟨hL, rfl⟩; exact (SubCtx.plug_lam_join hd₁ hd₂ hL).2 u₁ hd₁ hd₂

private theorem rootExp_isSillyWeakCtx_det :
    Relation.IsDeterministic (RootExp (IsSillyWeakCtx (V := V))) := by
  rw [Relation.isDeterministic_iff]; intro r r₁ r₂ h₁ h₂; rw [rootExp_iff] at h₁ h₂
  rcases h₁ with ⟨W₁, x₁, u₁, ⟨Y₁, rfl⟩, hx₁, hdisj₁, rfl, rfl⟩
  rcases h₂ with ⟨W₂, x₂, u₂, ⟨Y₂, rfl⟩, hx₂, hdisj₂, heq, rfl⟩
  simp only [SillyCtx.plug_toWeakCtx, ← SillyCtx.capturedVars_def] at hx₁ hx₂ hdisj₁ hdisj₂ heq ⊢
  rw [Term.esub_eq_esub_iff] at heq
  rcases heq with ⟨rfl, ⟨rfl, hplug⟩ | ⟨_, hxfv, hplug⟩⟩
  · rw [(SillyCtx.plug_var_unique hx₁ hx₂ hplug).2 u₁ hdisj₁ hdisj₂]
  · have hswap : (Y₂.plug (.var x₂)).swapVar x₂ x₁ = (Y₂.swapVar x₂ x₁).plug (.var x₁) := by
      rw [← SillyCtx.plug_swapVar, Term.swapVar_var, Equiv.swap_apply_left]
    have hx₁_sw : x₁ ∉ (Y₂.swapVar x₂ x₁).capturedVars := by
      rw [SillyCtx.mem_capturedVars_swapVar_iff, Equiv.swap_apply_right]; exact hx₂
    have hx₁u : x₁ ∉ u₁.fv := Finset.disjoint_left.mp hdisj₁ (Finset.mem_insert_self _ _)
    have hx₂u : x₂ ∉ u₁.fv := Finset.disjoint_left.mp hdisj₂ (Finset.mem_insert_self _ _)
    have hd_sw : Disjoint (insert x₁ (Y₂.swapVar x₂ x₁).capturedVars) u₁.fv := by
      rw [Finset.disjoint_insert_left]
      exact ⟨hx₁u, sillyCtx_disjoint_swap Y₂ hx₁u hx₂u
        (hdisj₂.mono_left (Finset.subset_insert _ _))⟩
    have hfn := (SillyCtx.plug_var_unique hx₁ hx₁_sw (hplug.trans hswap)).2 u₁ hdisj₁ hd_sw
    have huswap : u₁.swapVar x₂ x₁ = u₁ := by
      rw [← Term.subst_swapVar_of_notMem_fv hx₁u, Term.subst_of_notMem_fv hx₂u]
    have hy₁_plug : x₁ ∉ (Y₂.plug u₁).fv := Y₂.notMem_fv_plug hx₁u hxfv
    have hu_sw : (Y₂.swapVar x₂ x₁).plug u₁ = (Y₂.plug u₁).swapVar x₂ x₁ := by
      conv_lhs => rw [← huswap, SillyCtx.plug_swapVar]
    rw [hfn, hu_sw, ← Term.esub_eq_esub_swap (Or.inr hy₁_plug)]

private theorem rootExp_isNameWeakCtx_det :
    Relation.IsDeterministic (RootExp (IsNameWeakCtx (V := V))) := by
  rw [Relation.isDeterministic_iff]; intro r r₁ r₂ h₁ h₂; rw [rootExp_iff] at h₁ h₂
  rcases h₁ with ⟨W₁, x₁, u₁, hW₁, hx₁, hd₁, rfl, rfl⟩
  rcases h₂ with ⟨W₂, x₂, u₂, hW₂, hx₂, hd₂, heq, rfl⟩
  exact Relation.isDeterministic_iff.mp rootExp_isSillyWeakCtx_det _ _ _
    (rootExp_iff.mpr ⟨W₁, x₁, u₁, hW₁.isSillyWeakCtx, hx₁, hd₁, rfl, rfl⟩)
    (rootExp_iff.mpr ⟨W₂, x₂, u₂, hW₂.isSillyWeakCtx, hx₂, hd₂, heq, rfl⟩)

omit [Infinite V] in
theorem IsAnswer.not_app (t u : Term V) : ¬ IsAnswer (.app t u) := by
  have aux : ∀ s : Term V, IsAnswer s → s ≠ .app t u := fun s hs => by
    cases hs with
    | val hv =>
      rw [Term.isValue_iff] at hv; rcases hv with ⟨x, b, rfl⟩; exact Term.lam_ne_app _ _ _ _
    | esub => exact Term.esub_ne_app _ _ _ _ _
  exact fun h => aux (.app t u) h rfl

theorem IsAnswer.nameCtx_plug_inv {N : NameCtx V} {t : Term V}
    (h : IsAnswer (N.plug t)) : IsAnswer t := by
  induction N with
  | hole => simpa using h
  | appL N u => simp only [NameCtx.plug_appL] at h; exact absurd h (IsAnswer.not_app _ _)
  | esubL N x u ih => simp only [NameCtx.plug_esubL] at h; exact ih h.esub_inv.1

theorem IsAnswer.sillyCtx_plug_inv {Y : SillyCtx V} {t : Term V}
    (h : IsAnswer (Y.plug t)) : IsAnswer t :=
  IsAnswer.nameCtx_plug_inv (IsAnswer.auxCtx_plug_inv h)

private theorem sillyCtx_plug_var_ne_sillyCtx_esub_aux (n : ℕ) :
    ∀ {Y₁ Y₂ Y₃ : SillyCtx V} {x₁ x₂ : V} {u : Term V},
      (Y₁.plug (.var x₁)).size ≤ n → x₁ ∉ Y₁.capturedVars → x₂ ∉ Y₂.capturedVars →
      Y₁.plug (.var x₁) ≠ Y₃.plug (.esub (Y₂.plug (.var x₂)) x₂ u) := by
  induction n with
  | zero => intro Y₁ _ _ x₁ _ _ hsz; exact absurd hsz (Nat.not_le_of_gt (Term.size_pos _))
  | succ n ih =>
    intro Y₁ Y₂ Y₃ x₁ x₂ u hsz hx₁ hx₂ heq
    rw [← Y₁.top_plug, ← Y₃.top_plug] at heq; rw [← Y₁.top_plug] at hsz
    rw [← Y₁.top_capturedVars] at hx₁
    have hna : ∀ {Y' : SillyCtx V}, ¬ IsAnswer (Y'.plug (.esub (Y₂.plug (.var x₂)) x₂ u)) :=
      fun h => SillyCtx.plug_var_not_isAnswer hx₂ (IsAnswer.sillyCtx_plug_inv h).esub_inv.1
    cases hT₁ : Y₁.top with
    | hole => cases hT₃ : Y₃.top <;> simp [hT₁, hT₃] at heq
    | appL N₁ v₁ =>
      cases hT₃ : Y₃.top with
      | hole | esubL | ansEsub => simp [hT₁, hT₃] at heq
      | appL N₃ v₃ =>
        simp only [hT₁, hT₃, SillyTop.plug_appL, Term.app_inj] at heq
        simp only [hT₁, SillyTop.plug_appL, Term.size_app, SillyTop.capturedVars_appL] at hsz hx₁
        exact ih (Y₁ := .ofName N₁) (Y₃ := .ofName N₃) (x₁ := x₁) (x₂ := x₂)
          (by simp only [SillyCtx.plug_ofName]; omega) (by simpa using hx₁) hx₂
          (by simpa only [SillyCtx.plug_ofName] using heq.1)
    | ansEsub a₁ ha₁ y₁ Y₁' =>
      cases hT₃ : Y₃.top with
      | hole =>
        simp only [hT₁, hT₃, SillyTop.plug_ansEsub, SillyTop.plug_hole,
          Term.esub_eq_esub_iff] at heq
        rcases heq with ⟨_, ⟨rfl, h1⟩ | ⟨_, _, h1⟩⟩
        · exact SillyCtx.plug_var_not_isAnswer hx₂ (h1 ▸ ha₁)
        · have h1' := congrArg (Term.swapVar x₂ y₁) h1; rw [Term.swapVar_swapVar] at h1'
          exact SillyCtx.plug_var_not_isAnswer hx₂ (h1' ▸ ha₁.swapVar x₂ y₁)
      | appL => simp [hT₁, hT₃] at heq
      | esubL Y₃' y₃ v₃ =>
        simp only [hT₁, hT₃, SillyTop.plug_ansEsub, SillyTop.plug_esubL,
          Term.esub_eq_esub_iff] at heq
        rcases heq with ⟨_, ⟨rfl, h1⟩ | ⟨_, _, h1⟩⟩
        · exact hna (h1 ▸ ha₁)
        · have h1' := congrArg (Term.swapVar y₃ y₁) h1; rw [Term.swapVar_swapVar] at h1'
          exact hna (h1' ▸ ha₁.swapVar y₃ y₁)
      | ansEsub a₃ ha₃ y₃ Y₃' =>
        simp only [hT₁, hT₃, SillyTop.plug_ansEsub, Term.esub_eq_esub_iff] at heq
        simp only [hT₁, SillyTop.plug_ansEsub, Term.size_esub,
          SillyTop.capturedVars_ansEsub] at hsz hx₁
        exact ih (by omega) hx₁ hx₂ heq.1
    | esubL Y₁' y₁ v₁ =>
      cases hT₃ : Y₃.top with
      | hole =>
        simp only [hT₁, hT₃, SillyTop.plug_esubL, SillyTop.plug_hole, Term.esub_eq_esub_iff] at heq
        simp only [hT₁, SillyTop.capturedVars_esubL, Finset.mem_insert, not_or] at hx₁
        rcases heq with ⟨_, ⟨rfl, h1⟩ | ⟨_, _, h1⟩⟩
        · exact hx₁.1 (SillyCtx.plug_var_unique hx₁.2 hx₂ h1).1
        · have h1' : Y₁'.plug (.var x₁) = (Y₂.swapVar x₂ y₁).plug (.var y₁) := by
            rw [h1, ← SillyCtx.plug_swapVar, Term.swapVar_var, Equiv.swap_apply_left]
          have hy₁_sw : y₁ ∉ (Y₂.swapVar x₂ y₁).capturedVars := by
            rw [SillyCtx.mem_capturedVars_swapVar_iff, Equiv.swap_apply_right]; exact hx₂
          exact hx₁.1 (SillyCtx.plug_var_unique hx₁.2 hy₁_sw h1').1
      | appL => simp [hT₁, hT₃] at heq
      | ansEsub a₃ ha₃ y₃ Y₃' =>
        simp only [hT₁, hT₃, SillyTop.plug_esubL, SillyTop.plug_ansEsub,
          Term.esub_eq_esub_iff] at heq
        simp only [hT₁, SillyTop.capturedVars_esubL, Finset.mem_insert, not_or] at hx₁
        rcases heq with ⟨_, ⟨rfl, h1⟩ | ⟨_, _, h1⟩⟩
        · exact SillyCtx.plug_var_not_isAnswer hx₁.2 (h1.symm ▸ ha₃)
        · exact SillyCtx.plug_var_not_isAnswer hx₁.2 (h1 ▸ ha₃.swapVar y₃ y₁)
      | esubL Y₃' y₃ v₃ =>
        simp only [hT₁, hT₃, SillyTop.plug_esubL, Term.esub_eq_esub_iff] at heq
        simp only [hT₁, SillyTop.plug_esubL, Term.size_esub, SillyTop.capturedVars_esubL,
          Finset.mem_insert, not_or] at hsz hx₁
        rcases heq with ⟨_, ⟨rfl, h1⟩ | ⟨_, _, h1⟩⟩
        · exact ih (by omega) hx₁.2 hx₂ h1
        · have h1' : Y₁'.plug (.var x₁) = (Y₃'.swapVar y₃ y₁).plug (.esub
              ((Y₂.swapVar y₃ y₁).plug (.var (Equiv.swap y₃ y₁ x₂)))
              (Equiv.swap y₃ y₁ x₂) (u.swapVar y₃ y₁)) := by
            rw [h1, ← SillyCtx.plug_swapVar, Term.swapVar_esub, ← SillyCtx.plug_swapVar,
              Term.swapVar_var]
          have hx₂' : Equiv.swap y₃ y₁ x₂ ∉ (Y₂.swapVar y₃ y₁).capturedVars := by
            rw [SillyCtx.mem_capturedVars_swapVar_iff, Equiv.swap_apply_self]; exact hx₂
          exact ih (by omega) hx₁.2 hx₂' h1'

private theorem sillyCtx_plug_var_ne_sillyCtx_esub {Y₁ Y₂ Y₃ : SillyCtx V} {x₁ x₂ : V}
    {u : Term V} (hx₁ : x₁ ∉ Y₁.capturedVars) (hx₂ : x₂ ∉ Y₂.capturedVars) :
    Y₁.plug (.var x₁) ≠ Y₃.plug (.esub (Y₂.plug (.var x₂)) x₂ u) :=
  sillyCtx_plug_var_ne_sillyCtx_esub_aux _ (le_refl _) hx₁ hx₂

private theorem sillyClosure_isDeterministic_aux {R : Term V → Term V → Prop}
    (hdet : Relation.IsDeterministic R)
    (hperm : ∀ (π : Equiv.Perm V) r r', R r r' → R (r.perm π) (r'.perm π))
    (hfv : ∀ r r', R r r' → r'.fv ⊆ r.fv) (hno_ans : ∀ r r', R r r' → ¬ IsAnswer r)
    (hno_app : ∀ r₁ r₁' (N : NameCtx V) r₂ r₂' v, R r₁ r₁' → R r₂ r₂' → r₁ ≠ .app (N.plug r₂) v)
    (hno_esub : ∀ r₁ r₁' (Y : SillyCtx V) r₂ r₂' y v, R r₁ r₁' → R r₂ r₂' →
      r₁ ≠ .esub (Y.plug r₂) y v)
    (hno_ansEsub : ∀ r₁ r₁' (a : Term V), IsAnswer a → ∀ y t, R r₁ r₁' → r₁ ≠ .esub a y t)
    (n : ℕ) : ∀ {t t₁ t₂ : Term V},
      t.size ≤ n → SillyClosure R t t₁ → SillyClosure R t t₂ → t₁ = t₂ := by
  induction n with
  | zero => intro _ _ _ hsz; exact absurd hsz (Nat.not_le_of_gt (Term.size_pos _))
  | succ n ih =>
    intro t t₁ t₂ hsz h₁ h₂
    rcases h₁ with ⟨Y₁, r₁, r₁', hr₁, rfl, rfl⟩; rcases h₂ with ⟨Y₂, r₂, r₂', hr₂, heq, rfl⟩
    rw [← Y₁.top_plug, ← Y₂.top_plug] at heq ⊢; rw [← Y₁.top_plug] at hsz
    cases hT₁ : Y₁.top with
    | hole =>
      cases hT₂ : Y₂.top with
      | hole =>
        simp only [hT₁, hT₂, SillyTop.plug_hole] at heq ⊢
        exact Relation.isDeterministic_iff.mp hdet _ _ _ hr₁ (heq ▸ hr₂)
      | appL N₂ v₂ =>
        simp only [hT₁, hT₂, SillyTop.plug_hole, SillyTop.plug_appL] at heq
        exact absurd heq (hno_app _ _ N₂ _ _ v₂ hr₁ hr₂)
      | ansEsub a₂ ha₂ y₂ _ =>
        simp only [hT₁, hT₂, SillyTop.plug_hole, SillyTop.plug_ansEsub] at heq
        exact absurd heq (hno_ansEsub _ _ a₂ ha₂ y₂ _ hr₁)
      | esubL Y₂' y₂ v₂ =>
        simp only [hT₁, hT₂, SillyTop.plug_hole, SillyTop.plug_esubL] at heq
        exact absurd heq (hno_esub _ _ Y₂' _ _ y₂ v₂ hr₁ hr₂)
    | appL N₁ v₁ =>
      cases hT₂ : Y₂.top with
      | hole =>
        simp only [hT₁, hT₂, SillyTop.plug_hole, SillyTop.plug_appL] at heq
        exact absurd heq.symm (hno_app _ _ N₁ _ _ v₁ hr₂ hr₁)
      | esubL | ansEsub => simp [hT₁, hT₂] at heq
      | appL N₂ v₂ =>
        simp only [hT₁, hT₂, SillyTop.plug_appL, Term.app_inj] at heq ⊢
        rcases heq with ⟨heq1, rfl⟩; simp only [hT₁, SillyTop.plug_appL, Term.size_app] at hsz
        exact ⟨ih (by omega)
          ⟨.ofName N₁, r₁, r₁', hr₁, (SillyCtx.plug_ofName N₁ r₁).symm,
            (SillyCtx.plug_ofName N₁ r₁').symm⟩
          ⟨.ofName N₂, r₂, r₂', hr₂,
            (SillyCtx.plug_ofName N₁ r₁).trans (heq1.trans (SillyCtx.plug_ofName N₂ r₂).symm),
            (SillyCtx.plug_ofName N₂ r₂').symm⟩, rfl⟩
    | ansEsub a₁ ha₁ y₁ Y₁' =>
      cases hT₂ : Y₂.top with
      | hole =>
        simp only [hT₁, hT₂, SillyTop.plug_hole, SillyTop.plug_ansEsub] at heq
        exact absurd heq.symm (hno_ansEsub _ _ a₁ ha₁ y₁ _ hr₂)
      | appL => simp [hT₁, hT₂] at heq
      | esubL Y₂' y₂ v₂ =>
        simp only [hT₁, hT₂, SillyTop.plug_ansEsub, SillyTop.plug_esubL,
          Term.esub_eq_esub_iff] at heq
        rcases heq with ⟨_, ⟨rfl, h1⟩ | ⟨_, _, h1⟩⟩
        · exact absurd (IsAnswer.sillyCtx_plug_inv (h1 ▸ ha₁)) (hno_ans _ _ hr₂)
        · have h1' := congrArg (Term.swapVar y₂ y₁) h1; rw [Term.swapVar_swapVar] at h1'
          exact absurd (IsAnswer.sillyCtx_plug_inv (h1' ▸ ha₁.swapVar y₂ y₁)) (hno_ans _ _ hr₂)
      | ansEsub a₂ ha₂ y₂ Y₂' =>
        simp only [hT₁, hT₂, SillyTop.plug_ansEsub, Term.esub_eq_esub_iff] at heq ⊢
        simp only [hT₁, SillyTop.plug_ansEsub, Term.size_esub] at hsz
        exact ⟨ih (by omega) ⟨Y₁', r₁, r₁', hr₁, rfl, rfl⟩ ⟨Y₂', r₂, r₂', hr₂, heq.1, rfl⟩, heq.2⟩
    | esubL Y₁' y₁ v₁ =>
      cases hT₂ : Y₂.top with
      | hole =>
        simp only [hT₁, hT₂, SillyTop.plug_hole, SillyTop.plug_esubL] at heq
        exact absurd heq.symm (hno_esub _ _ Y₁' _ _ y₁ v₁ hr₂ hr₁)
      | appL => simp [hT₁, hT₂] at heq
      | ansEsub a₂ ha₂ y₂ Y₂' =>
        simp only [hT₁, hT₂, SillyTop.plug_esubL, SillyTop.plug_ansEsub,
          Term.esub_eq_esub_iff] at heq
        rcases heq with ⟨_, ⟨rfl, h1⟩ | ⟨_, _, h1⟩⟩
        · exact absurd (IsAnswer.sillyCtx_plug_inv (h1.symm ▸ ha₂)) (hno_ans _ _ hr₁)
        · exact absurd (IsAnswer.sillyCtx_plug_inv (h1 ▸ ha₂.swapVar y₂ y₁)) (hno_ans _ _ hr₁)
      | esubL Y₂' y₂ v₂ =>
        simp only [hT₁, hT₂, SillyTop.plug_esubL, Term.esub_eq_esub_iff] at heq ⊢
        simp only [hT₁, SillyTop.plug_esubL, Term.size_esub] at hsz
        rcases heq with ⟨rfl, ⟨rfl, hplug⟩ | ⟨_, hyfv, hplug⟩⟩
        · exact ⟨rfl, Or.inl ⟨rfl, ih (by omega) ⟨Y₁', _, _, hr₁, rfl, rfl⟩
            ⟨Y₂', _, _, hr₂, hplug, rfl⟩⟩⟩
        · have hs₂ : SillyClosure R (Y₂'.plug r₂) (Y₂'.plug r₂') := ⟨Y₂', _, _, hr₂, rfl, rfl⟩
          have hs₂_sw : SillyClosure R ((Y₂'.plug r₂).swapVar y₂ y₁)
              ((Y₂'.plug r₂').swapVar y₂ y₁) := by
            simpa [Term.swapVar_apply] using hs₂.perm hperm (Equiv.swap y₂ y₁)
          rw [← hplug] at hs₂_sw
          have hs_eq := ih (by omega) ⟨Y₁', _, _, hr₁, rfl, rfl⟩ hs₂_sw
          have he := Term.esub_eq_esub_swap (x := y₂) (y := y₁) (t := Y₂'.plug r₂') (u := v₁)
            (Or.inr fun h => hyfv (hs₂.fv_subset hfv h))
          rw [← hs_eq] at he; exact ⟨rfl, (Term.esub_eq_esub_iff.mp he.symm).2⟩

private theorem subCtx_plug_lam_ne_nameCtx_plug_app (L : SubCtx V) (x : V) (b : Term V)
    (N : NameCtx V) (t₁ t₂ : Term V) : L.plug (.lam x b) ≠ N.plug (.app t₁ t₂) := by
  induction N generalizing L x b with
  | hole => simpa using SubCtx.plug_lam_ne_app L x b t₁ t₂
  | appL N u => simpa using SubCtx.plug_lam_ne_app L x b (N.plug (.app t₁ t₂)) u
  | esubL N y u ih =>
    intro h; cases L with
    | hole =>
      simp only [SubCtx.plug_hole, NameCtx.plug_esubL] at h; exact Term.lam_ne_esub x b _ y u h
    | esub L z v =>
      simp only [SubCtx.plug_esub, NameCtx.plug_esubL, Term.esub_eq_esub_iff] at h
      rcases h with ⟨_, ⟨_, hplug⟩ | ⟨_, _, hplug⟩⟩
      · exact ih L x b hplug
      · have hplug' := congrArg (Term.swapVar y z) hplug
        rw [Term.swapVar_swapVar, ← SubCtx.plug_swapVar, Term.swapVar_lam] at hplug'
        exact ih (L.swapVar y z) _ _ hplug'

/-- Call-by-silly multiplicative reduction is deterministic. -/
theorem isDeterministic_stepCbSMult : Relation.IsDeterministic (StepCbSMult (V := V)) := by
  rw [Relation.isDeterministic_iff]; intro t t₁ t₂ h₁ h₂
  refine sillyClosure_isDeterministic_aux isDeterministic_rootMult (fun π _ _ h => h.perm π)
    (fun _ _ h => h.fv_subset) (fun r _ hr ha => ?_) (fun r₁ _ N r₂ _ v hr₁ hr₂ h => ?_)
    (fun r₁ _ _ _ _ _ _ hr₁ _ h => ?_) (fun r₁ _ _ _ _ _ hr₁ h => ?_) t.size (le_refl _) h₁ h₂
  · rw [rootMult_iff] at hr; rcases hr with ⟨_, _, _, _, _, rfl, _⟩; exact IsAnswer.not_app _ _ ha
  · rw [rootMult_iff] at hr₁ hr₂; rcases hr₁ with ⟨L₁, x₁, b₁, _, _, rfl, _⟩
    rcases hr₂ with ⟨L₂, x₂, b₂, u₂, _, rfl, _⟩; rw [Term.app_inj] at h
    exact subCtx_plug_lam_ne_nameCtx_plug_app L₁ x₁ b₁ N _ _ h.1
  · rw [rootMult_iff] at hr₁; rcases hr₁ with ⟨_, _, _, _, _, rfl, _⟩
    exact Term.app_ne_esub _ _ _ _ _ h
  · rw [rootMult_iff] at hr₁; rcases hr₁ with ⟨_, _, _, _, _, rfl, _⟩
    exact Term.app_ne_esub _ _ _ _ _ h

/-- Call-by-name multiplicative reduction is deterministic. -/
theorem isDeterministic_stepNameMult : Relation.IsDeterministic (StepNameMult (V := V)) := by
  rw [Relation.isDeterministic_iff]; exact fun _ _ _ h₁ h₂ =>
    Relation.isDeterministic_iff.mp isDeterministic_stepCbSMult _ _ _ h₁.stepCbSMult h₂.stepCbSMult

private theorem rootExp_no_esub {P : WeakCtx V → Prop} (hP : ∀ W, P W → IsSillyWeakCtx W) :
    ∀ {r₁ r₁' r₂ r₂' : Term V} {Y : SillyCtx V} {y : V} {v : Term V},
      RootExp P r₁ r₁' → RootExp P r₂ r₂' → r₁ ≠ .esub (Y.plug r₂) y v := by
  intro r₁ r₁' r₂ r₂' Y y v hr₁ hr₂ heq; rw [rootExp_iff] at hr₁ hr₂
  rcases hr₁ with ⟨W₁, x₁, u₁, hW₁, hx₁, _, rfl, _⟩
  rcases hr₂ with ⟨W₂, x₂, u₂, hW₂, hx₂, _, rfl, _⟩
  rcases hP W₁ hW₁ with ⟨Y₁, rfl⟩; rcases hP W₂ hW₂ with ⟨Y₂, rfl⟩
  simp only [SillyCtx.plug_toWeakCtx, ← SillyCtx.capturedVars_def,
    Term.esub_eq_esub_iff] at heq hx₁ hx₂
  rcases heq with ⟨_, ⟨rfl, h1⟩ | ⟨_, _, h1⟩⟩
  · exact absurd h1 (sillyCtx_plug_var_ne_sillyCtx_esub hx₁ hx₂)
  · have h1' := congrArg (Term.swapVar y x₁) h1
    rw [Term.swapVar_swapVar, ← SillyCtx.plug_swapVar, Term.swapVar_var,
      Equiv.swap_apply_right] at h1'
    exact absurd h1' (sillyCtx_plug_var_ne_sillyCtx_esub
      (by rw [SillyCtx.mem_capturedVars_swapVar_iff, Equiv.swap_apply_left]; exact hx₁) hx₂)

private theorem rootExp_no_ansEsub {P : WeakCtx V → Prop} (hP : ∀ W, P W → IsSillyWeakCtx W) :
    ∀ {r₁ r₁' a : Term V} {y : V} {t : Term V}, RootExp P r₁ r₁' → IsAnswer a →
      r₁ ≠ .esub a y t := by
  intro r₁ r₁' a y t hr₁ ha heq; rw [rootExp_iff] at hr₁
  rcases hr₁ with ⟨W₁, x₁, u₁, hW₁, hx₁, _, rfl, _⟩; rcases hP W₁ hW₁ with ⟨Y₁, rfl⟩
  simp only [SillyCtx.plug_toWeakCtx, ← SillyCtx.capturedVars_def, Term.esub_eq_esub_iff] at heq hx₁
  rcases heq with ⟨_, ⟨rfl, h1⟩ | ⟨_, _, h1⟩⟩
  · exact SillyCtx.plug_var_not_isAnswer hx₁ (h1 ▸ ha)
  · exact SillyCtx.plug_var_not_isAnswer hx₁ (h1 ▸ ha.swapVar y x₁)

/-- A root exponential redex with silly context predicate is never an answer. -/
theorem RootExp.not_isAnswer {P : WeakCtx V → Prop} (hP : ∀ W, P W → IsSillyWeakCtx W)
    {r r' : Term V} (hr : RootExp P r r') : ¬ IsAnswer r := fun ha => by
  rw [rootExp_iff] at hr; rcases hr with ⟨W, x, u, hW, hx, _, rfl, _⟩; rcases hP W hW with ⟨Y, rfl⟩
  simp only [SillyCtx.plug_toWeakCtx, ← SillyCtx.capturedVars_def] at hx ha
  exact SillyCtx.plug_var_not_isAnswer hx ha.esub_inv.1

private theorem sillyClosure_rootExp_det {P : WeakCtx V → Prop}
    (hdet : Relation.IsDeterministic (RootExp P))
    (hperm : ∀ (π : Equiv.Perm V) W, P W → P (W.perm π))
    (hP : ∀ W, P W → IsSillyWeakCtx W) : Relation.IsDeterministic (SillyClosure (RootExp P)) := by
  rw [Relation.isDeterministic_iff]; intro t t₁ t₂ h₁ h₂
  refine sillyClosure_isDeterministic_aux hdet (fun π _ _ h => h.perm π (hperm π))
    (fun _ _ h => h.fv_subset) (fun _ _ hr => RootExp.not_isAnswer hP hr)
    (fun _ _ _ _ _ _ hr₁ _ h => by
      rw [rootExp_iff] at hr₁; rcases hr₁ with ⟨_, _, _, _, _, _, rfl, _⟩
      exact Term.esub_ne_app _ _ _ _ _ h)
    (fun _ _ _ _ _ _ _ hr₁ hr₂ => rootExp_no_esub hP hr₁ hr₂)
    (fun _ _ _ ha _ _ hr₁ => rootExp_no_ansEsub hP hr₁ ha) t.size (le_refl _) h₁ h₂

/-- Call-by-silly name exponential reduction is deterministic. -/
theorem isDeterministic_stepCbSEyn : Relation.IsDeterministic (StepCbSEyn (V := V)) :=
  sillyClosure_rootExp_det rootExp_isNameWeakCtx_det (fun π _ hW => hW.perm π)
    (fun _ hW => hW.isSillyWeakCtx)

/-- Call-by-name exponential reduction is deterministic. -/
theorem isDeterministic_stepNameExp : Relation.IsDeterministic (StepNameExp (V := V)) := by
  rw [Relation.isDeterministic_iff]; exact fun _ _ _ h₁ h₂ =>
    Relation.isDeterministic_iff.mp isDeterministic_stepCbSEyn _ _ _ h₁.stepCbSEyn h₂.stepCbSEyn

/-- Call-by-silly auxiliary exponential reduction is deterministic. -/
theorem isDeterministic_stepCbSEaa : Relation.IsDeterministic (StepCbSEaa (V := V)) := by
  rw [Relation.isDeterministic_iff]; exact fun _ _ _ h₁ h₂ =>
    Relation.isDeterministic_iff.mp (sillyClosure_rootExp_det rootExp_isSillyWeakCtx_det
      (fun π _ hW => hW.perm π) (fun _ => id)) _ _ _
      (SillyClosure.of_auxClosure h₁) (SillyClosure.of_auxClosure h₂)

end StrategySteps

/-! ## Non-Vacuity Witnesses -/

/-- Witness that `StepCbSMult` fires on a closed redex and does not fire inside an abstraction. -/
theorem exists_stepCbSMult_and_not_stepCbSMult :
    StepCbSMult (.app (.lam (0 : ℕ) (.var 0)) (.lam 1 (.var 1)))
      (.esub (.var 0) 0 (.lam 1 (.var 1))) ∧
    ¬ ∃ t', StepCbSMult (.lam (0 : ℕ) (.app (.lam 1 (.var 1)) (.var 0))) t' := by
  refine ⟨StepCbSMult.of_root (rootMult_iff.mpr ⟨.hole, 0, .var 0, .lam 1 (.var 1),
    by simp, by simp, by simp⟩), fun ⟨t', ht'⟩ =>
    (isNormalForm_stepCbSNonGC_iff_isAnswer (by simp)).mpr
      (.val ((Term.isValue_iff _).mpr ⟨0, _, rfl⟩)) t' (Or.inl ht')⟩

/-- Witness that `StepCbSEaa` and `StepCbSEyn` are both inhabited on concrete terms over `ℕ`. -/
theorem exists_stepCbSEaa_and_stepCbSEyn :
    StepCbSEaa (.esub (.var (0 : ℕ)) 0 (.lam 1 (.var 1)))
      (.esub (.lam 1 (.var 1)) 0 (.lam 1 (.var 1))) ∧
    StepCbSEyn (.esub (.var (0 : ℕ)) 0 (.lam 1 (.var 1)))
      (.esub (.lam 1 (.var 1)) 0 (.lam 1 (.var 1))) :=
  ⟨StepCbSEaa.of_root (rootExp_iff.mpr ⟨.hole, 0, .lam 1 (.var 1),
      ⟨SillyCtx.ofAux .hole, by simp⟩, by simp, by simp, by simp, by simp⟩),
    StepCbSEyn.of_root (rootExp_iff.mpr ⟨.hole, 0, .lam 1 (.var 1),
      ⟨NameCtx.hole, by simp⟩, by simp, by simp, by simp, by simp⟩)⟩

/-- Witness separating `StepCbSNonGC`-normal forms from `StepCbS`-normal forms over `ℕ`. -/
theorem exists_stepCbSGCVal_and_not_stepCbS_nf :
    StepCbSGCVal (.esub (.lam (0 : ℕ) (.var 0)) 1 (.lam 2 (.var 2))) (.lam 0 (.var 0)) ∧
    Relation.IsNormalForm StepCbSNonGC (.esub (.lam (0 : ℕ) (.var 0)) 1 (.lam 2 (.var 2))) ∧
    ¬ Relation.IsNormalForm StepCbS (.esub (.lam (0 : ℕ) (.var 0)) 1 (.lam 2 (.var 2))) := by
  have hgc : StepCbSGCVal (.esub (.lam (0 : ℕ) (.var 0)) 1 (.lam 2 (.var 2))) (.lam 0 (.var 0)) :=
    StepCbSGCVal.of_root (rootGCVal_iff.mpr ⟨.hole, .lam 0 (.var 0), .lam 2 (.var 2), 1,
      (Term.isValue_iff _).mpr ⟨2, .var 2, rfl⟩, by simp, by simp, by simp, by simp⟩)
  exact ⟨hgc, (isNormalForm_stepCbSNonGC_iff_isAnswer (by simp)).mpr (.esub 1
      (.val ((Term.isValue_iff _).mpr ⟨0, .var 0, rfl⟩))
      (.val ((Term.isValue_iff _).mpr ⟨2, .var 2, rfl⟩))),
    fun hnf => hnf _ (Or.inr (Or.inr (Or.inr hgc)))⟩

end

end LinearSubstitutionCalculus
