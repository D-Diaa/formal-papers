module

public import PaperLib.Computability.LambdaCalculus.LinearSubstitutionTerm

/-!
# Evaluation and Structural Contexts for the Linear Substitution Calculus

This module defines the five canonical one-hole context grammars over α-equivalence classes
`Term V` of Linear Substitution Calculus (LSC) terms:

1. **Substitution contexts** (`LinearSubstitutionCalculus.SubCtx`): `L ::= ⟨·⟩ | L[x ← u]`.
2. **Weak contexts** (`LinearSubstitutionCalculus.WeakCtx`):
   `W ::= ⟨·⟩ | W u | t W | W[x ← u] | t[x ← W]`.
3. **Call-by-name contexts** (`LinearSubstitutionCalculus.NameCtx`):
   `N ::= ⟨·⟩ | N u | N[x ← u]`.
4. **Call-by-value applicative contexts** (`LinearSubstitutionCalculus.CbVCtx`):
   `E ::= ⟨·⟩ | E u | t E`.
5. **Full contexts** (`LinearSubstitutionCalculus.FullCtx`):
   `C ::= ⟨·⟩ | λx. C | C u | t C | C[x ← u] | t[x ← C]`.

## Main Declarations

* Hole plugging (`plug`), captured binder sets (`capturedVars`), context composition (`comp`),
  and equivariant variable permutation and swapping actions (`perm`, `swapVar`) for all five
  context classes, together with monoid, group-action, and distributivity laws.
* Positive and negative non-vacuity witnesses on `V = ℕ` for hole plugging, composition, and
  variable capture.

## Axioms

All results in this module rely solely on standard Lean axioms.
-/
public section

namespace LinearSubstitutionCalculus

universe u

section Basic

variable {V : Type u} [DecidableEq V]

private theorem mem_image_perm_iff (π : Equiv.Perm V) (S : Finset V) (x : V) :
    x ∈ S.image π ↔ π.symm x ∈ S := by
  rw [Finset.mem_image]
  exact ⟨by rintro ⟨y, hy, rfl⟩; simpa using hy, fun h => ⟨π.symm x, h, π.apply_symm_apply x⟩⟩

private theorem perm_swap_apply (π : Equiv.Perm V) (x y z : V) :
    π (Equiv.swap x y z) = Equiv.swap (π x) (π y) (π z) := by
  by_cases hzx : z = x <;> by_cases hzy : z =
    y <;> simp [Equiv.swap_apply_def, hzx, hzy, π.injective.eq_iff]

/-! ### 1. Substitution Contexts (`SubCtx`) -/

/-- Substitution contexts `L ::= ⟨·⟩ | L[x ← u]` over α-equivalence classes of LSC terms. -/
inductive SubCtx (V : Type u) [DecidableEq V] : Type u
  /-- The empty context (hole) `⟨·⟩`. -/
  | hole : SubCtx V
  /-- Explicit substitution context `C[x ← u]` with hole in the body. -/
  | esub (C : SubCtx V) (x : V) (u : Term V) : SubCtx V

namespace SubCtx

/-- Plug a term `t` into the hole of a substitution context `C`. -/
def plug : SubCtx V → Term V → Term V
  | .hole, t => t
  | .esub C x u, t => .esub (C.plug t) x u

/-- Definitional unfolding of `SubCtx.plug`. -/
theorem plug_def (C : SubCtx V) (t : Term V) :
    C.plug t = match C with
      | .hole => t
      | .esub C' x u => .esub (C'.plug t) x u := by
  cases C <;> rfl

@[simp] theorem plug_hole (t : Term V) : (SubCtx.hole : SubCtx V).plug t = t := by rfl

@[simp] theorem plug_esub (C : SubCtx V) (x : V) (u t : Term V) :
    (SubCtx.esub C x u).plug t = .esub (C.plug t) x u := by rfl

/-- Variables bound around the hole of a substitution context `C`. -/
def capturedVars : SubCtx V → Finset V
  | .hole => ∅
  | .esub C x _ => insert x C.capturedVars

/-- Definitional unfolding of `SubCtx.capturedVars`. -/
theorem capturedVars_def (C : SubCtx V) :
    C.capturedVars = match C with
      | .hole => ∅
      | .esub C' x _ => insert x C'.capturedVars := by
  cases C <;> rfl

@[simp] theorem capturedVars_hole : (SubCtx.hole : SubCtx V).capturedVars = ∅ := by rfl

@[simp] theorem capturedVars_esub (C : SubCtx V) (x : V) (u : Term V) :
    (SubCtx.esub C x u).capturedVars = insert x C.capturedVars := by rfl

/-- Compose an outer substitution context `C₁` with an inner substitution context `C₂`. -/
def comp : SubCtx V → SubCtx V → SubCtx V
  | .hole, C₂ => C₂
  | .esub C₁ x u, C₂ => .esub (C₁.comp C₂) x u

/-- Definitional unfolding of `SubCtx.comp`. -/
theorem comp_def (C₁ C₂ : SubCtx V) :
    C₁.comp C₂ = match C₁ with
      | .hole => C₂
      | .esub C₁' x u => .esub (C₁'.comp C₂) x u := by
  cases C₁ <;> rfl

@[simp] theorem hole_comp (C : SubCtx V) : SubCtx.hole.comp C = C := by rfl

@[simp] theorem esub_comp (C₁ : SubCtx V) (x : V) (u : Term V) (C₂ : SubCtx V) :
    (SubCtx.esub C₁ x u).comp C₂ = .esub (C₁.comp C₂) x u := by rfl

/-- The hole is a right identity for substitution-context composition. -/
@[simp] theorem comp_hole (C : SubCtx V) : C.comp .hole = C := by
  induction C <;> simp [*]

/-- Composition of substitution contexts is associative. -/
theorem comp_assoc (C₁ C₂ C₃ : SubCtx V) :
    (C₁.comp C₂).comp C₃ = C₁.comp (C₂.comp C₃) := by
  induction C₁ <;> simp [*]

/-- Plugging into a composed substitution context equals iterated plugging. -/
@[simp] theorem plug_comp (C₁ C₂ : SubCtx V) (t : Term V) :
    (C₁.comp C₂).plug t = C₁.plug (C₂.plug t) := by
  induction C₁ <;> simp [*]

/-- Captured variables of a composed substitution context equal the union of captured variables. -/
@[simp] theorem capturedVars_comp (C₁ C₂ : SubCtx V) :
    (C₁.comp C₂).capturedVars = C₁.capturedVars ∪ C₂.capturedVars := by
  induction C₁ <;> simp [*, Finset.insert_union]

/-- Action of a variable permutation `π` on a substitution context. -/
def perm (π : Equiv.Perm V) : SubCtx V → SubCtx V
  | .hole => .hole
  | .esub C x u => .esub (C.perm π) (π x) (u.perm π)

/-- Definitional unfolding of `SubCtx.perm`. -/
theorem perm_def (π : Equiv.Perm V) (C : SubCtx V) :
    C.perm π = match C with
      | .hole => .hole
      | .esub C' x u => .esub (C'.perm π) (π x) (u.perm π) := by
  cases C <;> rfl

@[simp] theorem perm_hole (π : Equiv.Perm V) : (SubCtx.hole : SubCtx V).perm π = .hole := by rfl

@[simp] theorem perm_esub (π : Equiv.Perm V) (C : SubCtx V) (x : V) (u : Term V) :
    (SubCtx.esub C x u).perm π = .esub (C.perm π) (π x) (u.perm π) := by rfl

/-- The identity permutation acts trivially on substitution contexts. -/
@[simp] theorem perm_one (C : SubCtx V) : C.perm 1 = C := by
  induction C <;> simp [*]

/-- Permutation action on substitution contexts is compatible with group multiplication. -/
theorem perm_mul (π₁ π₂ : Equiv.Perm V) (C : SubCtx V) :
    C.perm (π₁ * π₂) = (C.perm π₂).perm π₁ := by
  induction C <;> simp [*, Term.perm_mul]

/-- Applying `π⁻¹` cancels `π` on a substitution context. -/
@[simp] theorem perm_inv_perm (π : Equiv.Perm V) (C : SubCtx V) :
    (C.perm π).perm π⁻¹ = C := by
  rw [← perm_mul, inv_mul_cancel, perm_one]

/-- Applying `π` cancels `π⁻¹` on a substitution context. -/
@[simp] theorem perm_perm_inv (π : Equiv.Perm V) (C : SubCtx V) :
    (C.perm π⁻¹).perm π = C := by
  rw [← perm_mul, mul_inv_cancel, perm_one]

/-- Plugging commutes with variable permutations on substitution contexts. -/
@[simp] theorem plug_perm (π : Equiv.Perm V) (C : SubCtx V) (t : Term V) :
    (C.perm π).plug (t.perm π) = (C.plug t).perm π := by
  induction C <;> simp [*]

/-- Captured variables transform equivariantly under permutations. -/
theorem capturedVars_perm (π : Equiv.Perm V) (C : SubCtx V) :
    (C.perm π).capturedVars = C.capturedVars.image π := by
  induction C <;> simp [*, Finset.image_insert]

/-- Membership of a variable in `(C.perm π).capturedVars`. -/
@[simp] theorem mem_capturedVars_perm_iff (π : Equiv.Perm V) (C : SubCtx V) (x : V) :
    x ∈ (C.perm π).capturedVars ↔ π.symm x ∈ C.capturedVars := by
  rw [capturedVars_perm, mem_image_perm_iff]

/-- Permutation action distributes over substitution-context composition. -/
theorem comp_perm (π : Equiv.Perm V) (C₁ C₂ : SubCtx V) :
    (C₁.comp C₂).perm π = (C₁.perm π).comp (C₂.perm π) := by
  induction C₁ <;> simp [*]

/-- Swap two variables `x` and `y` throughout a substitution context. -/
def swapVar (x y : V) (C : SubCtx V) : SubCtx V := C.perm (Equiv.swap x y)

/-- Definitional unfolding of `SubCtx.swapVar`. -/
theorem swapVar_def (x y : V) (C : SubCtx V) :
    C.swapVar x y = C.perm (Equiv.swap x y) := by rfl

/-- Application equation for `SubCtx.swapVar`. -/
theorem swapVar_apply (x y : V) (C : SubCtx V) :
    C.swapVar x y = C.perm (Equiv.swap x y) := by rfl

@[simp] theorem swapVar_hole (x y : V) :
    (SubCtx.hole : SubCtx V).swapVar x y = .hole := by rfl

@[simp] theorem swapVar_esub (x y : V) (C : SubCtx V) (z : V) (u : Term V) :
    (SubCtx.esub C z u).swapVar x y =
      .esub (C.swapVar x y) (Equiv.swap x y z) (u.swapVar x y) := by
        simp [swapVar_apply, Term.swapVar_apply]

/-- Swapping a variable with itself leaves a substitution context unchanged. -/
@[simp] theorem swapVar_self (x : V) (C : SubCtx V) : C.swapVar x x = C := by
  rw [swapVar_apply, Equiv.swap_self]; exact perm_one C

/-- Variable swapping on substitution contexts is symmetric. -/
theorem swapVar_comm (x y : V) (C : SubCtx V) : C.swapVar x y = C.swapVar y x := by
  rw [swapVar_apply, swapVar_apply, Equiv.swap_comm]

/-- Swapping the same pair of variables twice is the identity. -/
@[simp] theorem swapVar_swapVar (x y : V) (C : SubCtx V) :
    (C.swapVar x y).swapVar x y = C := by
  rw [swapVar_apply, swapVar_apply, ← perm_mul, Equiv.swap_mul_self, perm_one]

/-- Permutations conjugate variable swappings on substitution contexts. -/
theorem swapVar_perm (π : Equiv.Perm V) (x y : V) (C : SubCtx V) :
    (C.swapVar x y).perm π = (C.perm π).swapVar (π x) (π y) := by
  induction C <;> simp [*, Term.swapVar_perm, perm_swap_apply]

/-- Plugging commutes with variable swapping on substitution contexts. -/
@[simp] theorem plug_swapVar (x y : V) (C : SubCtx V) (t : Term V) :
    (C.swapVar x y).plug (t.swapVar x y) = (C.plug t).swapVar x y := by
  rw [swapVar_apply, Term.swapVar_apply, plug_perm, ← Term.swapVar_apply]

/-- Captured variables transform equivariantly under variable swapping. -/
theorem capturedVars_swapVar (x y : V) (C : SubCtx V) :
    (C.swapVar x y).capturedVars = C.capturedVars.image (Equiv.swap x y) :=
  capturedVars_perm (Equiv.swap x y) C

/-- Membership of a variable in `(C.swapVar x y).capturedVars`. -/
@[simp] theorem mem_capturedVars_swapVar_iff (x y z : V) (C : SubCtx V) :
    z ∈ (C.swapVar x y).capturedVars ↔ Equiv.swap x y z ∈ C.capturedVars := by
  rw [swapVar_apply, mem_capturedVars_perm_iff, Equiv.symm_swap]

/-- Variable swapping distributes over substitution-context composition. -/
theorem comp_swapVar (x y : V) (C₁ C₂ : SubCtx V) :
    (C₁.comp C₂).swapVar x y = (C₁.swapVar x y).comp (C₂.swapVar x y) :=
  comp_perm (Equiv.swap x y) C₁ C₂

/-- Plugging a term into a substitution context yields a value iff the context is the hole and
the plugged term is a value. -/
theorem isValue_plug_iff (C : SubCtx V) (t : Term V) :
    (C.plug t).IsValue ↔ C = .hole ∧ t.IsValue := by
  cases C <;> simp

end SubCtx

/-! ### 2. Weak Contexts (`WeakCtx`) -/

/-- Weak contexts `W ::= ⟨·⟩ | W u | t W | W[x ← u] | t[x ← W]` over LSC terms. -/
inductive WeakCtx (V : Type u) [DecidableEq V] : Type u
  /-- The empty context (hole) `⟨·⟩`. -/
  | hole : WeakCtx V
  /-- Left application context `C u`. -/
  | appL (C : WeakCtx V) (u : Term V) : WeakCtx V
  /-- Right application context `t C`. -/
  | appR (t : Term V) (C : WeakCtx V) : WeakCtx V
  /-- Left explicit substitution context `C[x ← u]` with hole in the body. -/
  | esubL (C : WeakCtx V) (x : V) (u : Term V) : WeakCtx V
  /-- Right explicit substitution context `t[x ← C]` with hole in the argument. -/
  | esubR (t : Term V) (x : V) (C : WeakCtx V) : WeakCtx V

namespace WeakCtx

/-- Plug a term `t` into the hole of a weak context `C`. -/
def plug : WeakCtx V → Term V → Term V
  | .hole, t => t
  | .appL C u, t => .app (C.plug t) u
  | .appR s C, t => .app s (C.plug t)
  | .esubL C x u, t => .esub (C.plug t) x u
  | .esubR s x C, t => .esub s x (C.plug t)

/-- Definitional unfolding of `WeakCtx.plug`. -/
theorem plug_def (C : WeakCtx V) (t : Term V) :
    C.plug t = match C with
      | .hole => t
      | .appL C' u => .app (C'.plug t) u
      | .appR s C' => .app s (C'.plug t)
      | .esubL C' x u => .esub (C'.plug t) x u
      | .esubR s x C' => .esub s x (C'.plug t) := by
  cases C <;> rfl

@[simp] theorem plug_hole (t : Term V) : (WeakCtx.hole : WeakCtx V).plug t = t := by rfl

@[simp] theorem plug_appL (C : WeakCtx V) (u t : Term V) :
    (WeakCtx.appL C u).plug t = .app (C.plug t) u := by rfl

@[simp] theorem plug_appR (s : Term V) (C : WeakCtx V) (t : Term V) :
    (WeakCtx.appR s C).plug t = .app s (C.plug t) := by rfl

@[simp] theorem plug_esubL (C : WeakCtx V) (x : V) (u t : Term V) :
    (WeakCtx.esubL C x u).plug t = .esub (C.plug t) x u := by rfl

@[simp] theorem plug_esubR (s : Term V) (x : V) (C : WeakCtx V) (t : Term V) :
    (WeakCtx.esubR s x C).plug t = .esub s x (C.plug t) := by rfl

/-- Variables bound around the hole of a weak context `C`. In `esubR t x C`, `x` is bound in
`t` rather than in `C`. -/
def capturedVars : WeakCtx V → Finset V
  | .hole => ∅
  | .appL C _ => C.capturedVars
  | .appR _ C => C.capturedVars
  | .esubL C x _ => insert x C.capturedVars
  | .esubR _ _ C => C.capturedVars

/-- Definitional unfolding of `WeakCtx.capturedVars`. -/
theorem capturedVars_def (C : WeakCtx V) :
    C.capturedVars = match C with
      | .hole => ∅
      | .appL C' _ => C'.capturedVars
      | .appR _ C' => C'.capturedVars
      | .esubL C' x _ => insert x C'.capturedVars
      | .esubR _ _ C' => C'.capturedVars := by
  cases C <;> rfl

@[simp] theorem capturedVars_hole : (WeakCtx.hole : WeakCtx V).capturedVars = ∅ := by rfl

@[simp] theorem capturedVars_appL (C : WeakCtx V) (u : Term V) :
    (WeakCtx.appL C u).capturedVars = C.capturedVars := by rfl

@[simp] theorem capturedVars_appR (t : Term V) (C : WeakCtx V) :
    (WeakCtx.appR t C).capturedVars = C.capturedVars := by rfl

@[simp] theorem capturedVars_esubL (C : WeakCtx V) (x : V) (u : Term V) :
    (WeakCtx.esubL C x u).capturedVars = insert x C.capturedVars := by rfl

@[simp] theorem capturedVars_esubR (t : Term V) (x : V) (C : WeakCtx V) :
    (WeakCtx.esubR t x C).capturedVars = C.capturedVars := by rfl

/-- Compose an outer weak context `C₁` with an inner weak context `C₂`. -/
def comp : WeakCtx V → WeakCtx V → WeakCtx V
  | .hole, C₂ => C₂
  | .appL C₁ u, C₂ => .appL (C₁.comp C₂) u
  | .appR t C₁, C₂ => .appR t (C₁.comp C₂)
  | .esubL C₁ x u, C₂ => .esubL (C₁.comp C₂) x u
  | .esubR t x C₁, C₂ => .esubR t x (C₁.comp C₂)

/-- Definitional unfolding of `WeakCtx.comp`. -/
theorem comp_def (C₁ C₂ : WeakCtx V) :
    C₁.comp C₂ = match C₁ with
      | .hole => C₂
      | .appL C₁' u => .appL (C₁'.comp C₂) u
      | .appR t C₁' => .appR t (C₁'.comp C₂)
      | .esubL C₁' x u => .esubL (C₁'.comp C₂) x u
      | .esubR t x C₁' => .esubR t x (C₁'.comp C₂) := by
  cases C₁ <;> rfl

@[simp] theorem hole_comp (C : WeakCtx V) : WeakCtx.hole.comp C = C := by rfl

@[simp] theorem appL_comp (C₁ : WeakCtx V) (u : Term V) (C₂ : WeakCtx V) :
    (WeakCtx.appL C₁ u).comp C₂ = .appL (C₁.comp C₂) u := by rfl

@[simp] theorem appR_comp (t : Term V) (C₁ C₂ : WeakCtx V) :
    (WeakCtx.appR t C₁).comp C₂ = .appR t (C₁.comp C₂) := by rfl

@[simp] theorem esubL_comp (C₁ : WeakCtx V) (x : V) (u : Term V) (C₂ : WeakCtx V) :
    (WeakCtx.esubL C₁ x u).comp C₂ = .esubL (C₁.comp C₂) x u := by rfl

@[simp] theorem esubR_comp (t : Term V) (x : V) (C₁ C₂ : WeakCtx V) :
    (WeakCtx.esubR t x C₁).comp C₂ = .esubR t x (C₁.comp C₂) := by rfl

/-- The hole is a right identity for weak-context composition. -/
@[simp] theorem comp_hole (C : WeakCtx V) : C.comp .hole = C := by
  induction C <;> simp [*]

/-- Composition of weak contexts is associative. -/
theorem comp_assoc (C₁ C₂ C₃ : WeakCtx V) :
    (C₁.comp C₂).comp C₃ = C₁.comp (C₂.comp C₃) := by
  induction C₁ <;> simp [*]

/-- Plugging into a composed weak context equals iterated plugging. -/
@[simp] theorem plug_comp (C₁ C₂ : WeakCtx V) (t : Term V) :
    (C₁.comp C₂).plug t = C₁.plug (C₂.plug t) := by
  induction C₁ <;> simp [*]

/-- Captured variables of a composed weak context equal the union of captured variables. -/
@[simp] theorem capturedVars_comp (C₁ C₂ : WeakCtx V) :
    (C₁.comp C₂).capturedVars = C₁.capturedVars ∪ C₂.capturedVars := by
  induction C₁ <;> simp [*, Finset.insert_union]

/-- Action of a variable permutation `π` on a weak context. -/
def perm (π : Equiv.Perm V) : WeakCtx V → WeakCtx V
  | .hole => .hole
  | .appL C u => .appL (C.perm π) (u.perm π)
  | .appR t C => .appR (t.perm π) (C.perm π)
  | .esubL C x u => .esubL (C.perm π) (π x) (u.perm π)
  | .esubR t x C => .esubR (t.perm π) (π x) (C.perm π)

/-- Definitional unfolding of `WeakCtx.perm`. -/
theorem perm_def (π : Equiv.Perm V) (C : WeakCtx V) :
    C.perm π = match C with
      | .hole => .hole
      | .appL C' u => .appL (C'.perm π) (u.perm π)
      | .appR t C' => .appR (t.perm π) (C'.perm π)
      | .esubL C' x u => .esubL (C'.perm π) (π x) (u.perm π)
      | .esubR t x C' => .esubR (t.perm π) (π x) (C'.perm π) := by
  cases C <;> rfl

@[simp] theorem perm_hole (π : Equiv.Perm V) : (WeakCtx.hole : WeakCtx V).perm π = .hole := by rfl

@[simp] theorem perm_appL (π : Equiv.Perm V) (C : WeakCtx V) (u : Term V) :
    (WeakCtx.appL C u).perm π = .appL (C.perm π) (u.perm π) := by rfl

@[simp] theorem perm_appR (π : Equiv.Perm V) (t : Term V) (C : WeakCtx V) :
    (WeakCtx.appR t C).perm π = .appR (t.perm π) (C.perm π) := by rfl

@[simp] theorem perm_esubL (π : Equiv.Perm V) (C : WeakCtx V) (x : V) (u : Term V) :
    (WeakCtx.esubL C x u).perm π = .esubL (C.perm π) (π x) (u.perm π) := by rfl

@[simp] theorem perm_esubR (π : Equiv.Perm V) (t : Term V) (x : V) (C : WeakCtx V) :
    (WeakCtx.esubR t x C).perm π = .esubR (t.perm π) (π x) (C.perm π) := by rfl

/-- The identity permutation acts trivially on weak contexts. -/
@[simp] theorem perm_one (C : WeakCtx V) : C.perm 1 = C := by
  induction C <;> simp [*]

/-- Permutation action on weak contexts is compatible with group multiplication. -/
theorem perm_mul (π₁ π₂ : Equiv.Perm V) (C : WeakCtx V) :
    C.perm (π₁ * π₂) = (C.perm π₂).perm π₁ := by
  induction C <;> simp [*, Term.perm_mul]

/-- Applying `π⁻¹` cancels `π` on a weak context. -/
@[simp] theorem perm_inv_perm (π : Equiv.Perm V) (C : WeakCtx V) :
    (C.perm π).perm π⁻¹ = C := by
  rw [← perm_mul, inv_mul_cancel, perm_one]

/-- Applying `π` cancels `π⁻¹` on a weak context. -/
@[simp] theorem perm_perm_inv (π : Equiv.Perm V) (C : WeakCtx V) :
    (C.perm π⁻¹).perm π = C := by
  rw [← perm_mul, mul_inv_cancel, perm_one]

/-- Plugging commutes with variable permutations on weak contexts. -/
@[simp] theorem plug_perm (π : Equiv.Perm V) (C : WeakCtx V) (t : Term V) :
    (C.perm π).plug (t.perm π) = (C.plug t).perm π := by
  induction C <;> simp [*]

/-- Captured variables transform equivariantly under permutations. -/
theorem capturedVars_perm (π : Equiv.Perm V) (C : WeakCtx V) :
    (C.perm π).capturedVars = C.capturedVars.image π := by
  induction C <;> simp [*, Finset.image_insert]

/-- Membership of a variable in `(C.perm π).capturedVars`. -/
@[simp] theorem mem_capturedVars_perm_iff (π : Equiv.Perm V) (C : WeakCtx V) (x : V) :
    x ∈ (C.perm π).capturedVars ↔ π.symm x ∈ C.capturedVars := by
  rw [capturedVars_perm, mem_image_perm_iff]

/-- Permutation action distributes over weak-context composition. -/
theorem comp_perm (π : Equiv.Perm V) (C₁ C₂ : WeakCtx V) :
    (C₁.comp C₂).perm π = (C₁.perm π).comp (C₂.perm π) := by
  induction C₁ <;> simp [*]

/-- Swap two variables `x` and `y` throughout a weak context. -/
def swapVar (x y : V) (C : WeakCtx V) : WeakCtx V := C.perm (Equiv.swap x y)

/-- Definitional unfolding of `WeakCtx.swapVar`. -/
theorem swapVar_def (x y : V) (C : WeakCtx V) :
    C.swapVar x y = C.perm (Equiv.swap x y) := by rfl

/-- Application equation for `WeakCtx.swapVar`. -/
theorem swapVar_apply (x y : V) (C : WeakCtx V) :
    C.swapVar x y = C.perm (Equiv.swap x y) := by rfl

@[simp] theorem swapVar_hole (x y : V) :
    (WeakCtx.hole : WeakCtx V).swapVar x y = .hole := by rfl

@[simp] theorem swapVar_appL (x y : V) (C : WeakCtx V) (u : Term V) :
    (WeakCtx.appL C u).swapVar x y = .appL (C.swapVar x y) (u.swapVar x y) := by
      simp [swapVar_apply, Term.swapVar_apply]

@[simp] theorem swapVar_appR (x y : V) (t : Term V) (C : WeakCtx V) :
    (WeakCtx.appR t C).swapVar x y = .appR (t.swapVar x y) (C.swapVar x y) := by
      simp [swapVar_apply, Term.swapVar_apply]

@[simp] theorem swapVar_esubL (x y : V) (C : WeakCtx V) (z : V) (u : Term V) :
    (WeakCtx.esubL C z u).swapVar x y =
      .esubL (C.swapVar x y) (Equiv.swap x y z) (u.swapVar x y) := by
        simp [swapVar_apply, Term.swapVar_apply]

@[simp] theorem swapVar_esubR (x y : V) (t : Term V) (z : V) (C : WeakCtx V) :
    (WeakCtx.esubR t z C).swapVar x y =
      .esubR (t.swapVar x y) (Equiv.swap x y z) (C.swapVar x y) := by
        simp [swapVar_apply, Term.swapVar_apply]

/-- Swapping a variable with itself leaves a weak context unchanged. -/
@[simp] theorem swapVar_self (x : V) (C : WeakCtx V) : C.swapVar x x = C := by
  rw [swapVar_apply, Equiv.swap_self]; exact perm_one C

/-- Variable swapping on weak contexts is symmetric. -/
theorem swapVar_comm (x y : V) (C : WeakCtx V) : C.swapVar x y = C.swapVar y x := by
  rw [swapVar_apply, swapVar_apply, Equiv.swap_comm]

/-- Swapping the same pair of variables twice is the identity. -/
@[simp] theorem swapVar_swapVar (x y : V) (C : WeakCtx V) :
    (C.swapVar x y).swapVar x y = C := by
  rw [swapVar_apply, swapVar_apply, ← perm_mul, Equiv.swap_mul_self, perm_one]

/-- Permutations conjugate variable swappings on weak contexts. -/
theorem swapVar_perm (π : Equiv.Perm V) (x y : V) (C : WeakCtx V) :
    (C.swapVar x y).perm π = (C.perm π).swapVar (π x) (π y) := by
  induction C <;> simp [*, Term.swapVar_perm, perm_swap_apply]

/-- Plugging commutes with variable swapping on weak contexts. -/
@[simp] theorem plug_swapVar (x y : V) (C : WeakCtx V) (t : Term V) :
    (C.swapVar x y).plug (t.swapVar x y) = (C.plug t).swapVar x y := by
  rw [swapVar_apply, Term.swapVar_apply, plug_perm, ← Term.swapVar_apply]

/-- Captured variables transform equivariantly under variable swapping. -/
theorem capturedVars_swapVar (x y : V) (C : WeakCtx V) :
    (C.swapVar x y).capturedVars = C.capturedVars.image (Equiv.swap x y) :=
  capturedVars_perm (Equiv.swap x y) C

/-- Membership of a variable in `(C.swapVar x y).capturedVars`. -/
@[simp] theorem mem_capturedVars_swapVar_iff (x y z : V) (C : WeakCtx V) :
    z ∈ (C.swapVar x y).capturedVars ↔ Equiv.swap x y z ∈ C.capturedVars := by
  rw [swapVar_apply, mem_capturedVars_perm_iff, Equiv.symm_swap]

/-- Variable swapping distributes over weak-context composition. -/
theorem comp_swapVar (x y : V) (C₁ C₂ : WeakCtx V) :
    (C₁.comp C₂).swapVar x y = (C₁.swapVar x y).comp (C₂.swapVar x y) :=
  comp_perm (Equiv.swap x y) C₁ C₂

/-- Plugging a term into a weak context yields a value iff the context is the hole and the
plugged term is a value. -/
theorem isValue_plug_iff (C : WeakCtx V) (t : Term V) :
    (C.plug t).IsValue ↔ C = .hole ∧ t.IsValue := by
  cases C <;> simp

end WeakCtx

/-! ### 3. Call-by-Name Contexts (`NameCtx`) -/

/-- Call-by-name (head-spine) contexts `N ::= ⟨·⟩ | N u | N[x ← u]` over LSC terms. -/
inductive NameCtx (V : Type u) [DecidableEq V] : Type u
  /-- The empty context (hole) `⟨·⟩`. -/
  | hole : NameCtx V
  /-- Left application context `C u`. -/
  | appL (C : NameCtx V) (u : Term V) : NameCtx V
  /-- Left explicit substitution context `C[x ← u]` with hole in the body. -/
  | esubL (C : NameCtx V) (x : V) (u : Term V) : NameCtx V

namespace NameCtx

/-- Plug a term `t` into the hole of a call-by-name context `C`. -/
def plug : NameCtx V → Term V → Term V
  | .hole, t => t
  | .appL C u, t => .app (C.plug t) u
  | .esubL C x u, t => .esub (C.plug t) x u

/-- Definitional unfolding of `NameCtx.plug`. -/
theorem plug_def (C : NameCtx V) (t : Term V) :
    C.plug t = match C with
      | .hole => t
      | .appL C' u => .app (C'.plug t) u
      | .esubL C' x u => .esub (C'.plug t) x u := by
  cases C <;> rfl

@[simp] theorem plug_hole (t : Term V) : (NameCtx.hole : NameCtx V).plug t = t := by rfl

@[simp] theorem plug_appL (C : NameCtx V) (u t : Term V) :
    (NameCtx.appL C u).plug t = .app (C.plug t) u := by rfl

@[simp] theorem plug_esubL (C : NameCtx V) (x : V) (u t : Term V) :
    (NameCtx.esubL C x u).plug t = .esub (C.plug t) x u := by rfl

/-- Variables bound around the hole of a call-by-name context `C`. -/
def capturedVars : NameCtx V → Finset V
  | .hole => ∅
  | .appL C _ => C.capturedVars
  | .esubL C x _ => insert x C.capturedVars

/-- Definitional unfolding of `NameCtx.capturedVars`. -/
theorem capturedVars_def (C : NameCtx V) :
    C.capturedVars = match C with
      | .hole => ∅
      | .appL C' _ => C'.capturedVars
      | .esubL C' x _ => insert x C'.capturedVars := by
  cases C <;> rfl

@[simp] theorem capturedVars_hole : (NameCtx.hole : NameCtx V).capturedVars = ∅ := by rfl

@[simp] theorem capturedVars_appL (C : NameCtx V) (u : Term V) :
    (NameCtx.appL C u).capturedVars = C.capturedVars := by rfl

@[simp] theorem capturedVars_esubL (C : NameCtx V) (x : V) (u : Term V) :
    (NameCtx.esubL C x u).capturedVars = insert x C.capturedVars := by rfl

/-- Compose an outer call-by-name context `C₁` with an inner call-by-name context `C₂`. -/
def comp : NameCtx V → NameCtx V → NameCtx V
  | .hole, C₂ => C₂
  | .appL C₁ u, C₂ => .appL (C₁.comp C₂) u
  | .esubL C₁ x u, C₂ => .esubL (C₁.comp C₂) x u

/-- Definitional unfolding of `NameCtx.comp`. -/
theorem comp_def (C₁ C₂ : NameCtx V) :
    C₁.comp C₂ = match C₁ with
      | .hole => C₂
      | .appL C₁' u => .appL (C₁'.comp C₂) u
      | .esubL C₁' x u => .esubL (C₁'.comp C₂) x u := by
  cases C₁ <;> rfl

@[simp] theorem hole_comp (C : NameCtx V) : NameCtx.hole.comp C = C := by rfl

@[simp] theorem appL_comp (C₁ : NameCtx V) (u : Term V) (C₂ : NameCtx V) :
    (NameCtx.appL C₁ u).comp C₂ = .appL (C₁.comp C₂) u := by rfl

@[simp] theorem esubL_comp (C₁ : NameCtx V) (x : V) (u : Term V) (C₂ : NameCtx V) :
    (NameCtx.esubL C₁ x u).comp C₂ = .esubL (C₁.comp C₂) x u := by rfl

/-- The hole is a right identity for call-by-name context composition. -/
@[simp] theorem comp_hole (C : NameCtx V) : C.comp .hole = C := by
  induction C <;> simp [*]

/-- Composition of call-by-name contexts is associative. -/
theorem comp_assoc (C₁ C₂ C₃ : NameCtx V) :
    (C₁.comp C₂).comp C₃ = C₁.comp (C₂.comp C₃) := by
  induction C₁ <;> simp [*]

/-- Plugging into a composed call-by-name context equals iterated plugging. -/
@[simp] theorem plug_comp (C₁ C₂ : NameCtx V) (t : Term V) :
    (C₁.comp C₂).plug t = C₁.plug (C₂.plug t) := by
  induction C₁ <;> simp [*]

/-- Captured variables of a composed call-by-name context equal the union of captured variables. -/
@[simp] theorem capturedVars_comp (C₁ C₂ : NameCtx V) :
    (C₁.comp C₂).capturedVars = C₁.capturedVars ∪ C₂.capturedVars := by
  induction C₁ <;> simp [*, Finset.insert_union]

/-- Action of a variable permutation `π` on a call-by-name context. -/
def perm (π : Equiv.Perm V) : NameCtx V → NameCtx V
  | .hole => .hole
  | .appL C u => .appL (C.perm π) (u.perm π)
  | .esubL C x u => .esubL (C.perm π) (π x) (u.perm π)

/-- Definitional unfolding of `NameCtx.perm`. -/
theorem perm_def (π : Equiv.Perm V) (C : NameCtx V) :
    C.perm π = match C with
      | .hole => .hole
      | .appL C' u => .appL (C'.perm π) (u.perm π)
      | .esubL C' x u => .esubL (C'.perm π) (π x) (u.perm π) := by
  cases C <;> rfl

@[simp] theorem perm_hole (π : Equiv.Perm V) : (NameCtx.hole : NameCtx V).perm π = .hole := by rfl

@[simp] theorem perm_appL (π : Equiv.Perm V) (C : NameCtx V) (u : Term V) :
    (NameCtx.appL C u).perm π = .appL (C.perm π) (u.perm π) := by rfl

@[simp] theorem perm_esubL (π : Equiv.Perm V) (C : NameCtx V) (x : V) (u : Term V) :
    (NameCtx.esubL C x u).perm π = .esubL (C.perm π) (π x) (u.perm π) := by rfl

/-- The identity permutation acts trivially on call-by-name contexts. -/
@[simp] theorem perm_one (C : NameCtx V) : C.perm 1 = C := by
  induction C <;> simp [*]

/-- Permutation action on call-by-name contexts is compatible with group multiplication. -/
theorem perm_mul (π₁ π₂ : Equiv.Perm V) (C : NameCtx V) :
    C.perm (π₁ * π₂) = (C.perm π₂).perm π₁ := by
  induction C <;> simp [*, Term.perm_mul]

/-- Applying `π⁻¹` cancels `π` on a call-by-name context. -/
@[simp] theorem perm_inv_perm (π : Equiv.Perm V) (C : NameCtx V) :
    (C.perm π).perm π⁻¹ = C := by
  rw [← perm_mul, inv_mul_cancel, perm_one]

/-- Applying `π` cancels `π⁻¹` on a call-by-name context. -/
@[simp] theorem perm_perm_inv (π : Equiv.Perm V) (C : NameCtx V) :
    (C.perm π⁻¹).perm π = C := by
  rw [← perm_mul, mul_inv_cancel, perm_one]

/-- Plugging commutes with variable permutations on call-by-name contexts. -/
@[simp] theorem plug_perm (π : Equiv.Perm V) (C : NameCtx V) (t : Term V) :
    (C.perm π).plug (t.perm π) = (C.plug t).perm π := by
  induction C <;> simp [*]

/-- Captured variables transform equivariantly under permutations. -/
theorem capturedVars_perm (π : Equiv.Perm V) (C : NameCtx V) :
    (C.perm π).capturedVars = C.capturedVars.image π := by
  induction C <;> simp [*, Finset.image_insert]

/-- Membership of a variable in `(C.perm π).capturedVars`. -/
@[simp] theorem mem_capturedVars_perm_iff (π : Equiv.Perm V) (C : NameCtx V) (x : V) :
    x ∈ (C.perm π).capturedVars ↔ π.symm x ∈ C.capturedVars := by
  rw [capturedVars_perm, mem_image_perm_iff]

/-- Permutation action distributes over call-by-name context composition. -/
theorem comp_perm (π : Equiv.Perm V) (C₁ C₂ : NameCtx V) :
    (C₁.comp C₂).perm π = (C₁.perm π).comp (C₂.perm π) := by
  induction C₁ <;> simp [*]

/-- Swap two variables `x` and `y` throughout a call-by-name context. -/
def swapVar (x y : V) (C : NameCtx V) : NameCtx V := C.perm (Equiv.swap x y)

/-- Definitional unfolding of `NameCtx.swapVar`. -/
theorem swapVar_def (x y : V) (C : NameCtx V) :
    C.swapVar x y = C.perm (Equiv.swap x y) := by rfl

/-- Application equation for `NameCtx.swapVar`. -/
theorem swapVar_apply (x y : V) (C : NameCtx V) :
    C.swapVar x y = C.perm (Equiv.swap x y) := by rfl

@[simp] theorem swapVar_hole (x y : V) :
    (NameCtx.hole : NameCtx V).swapVar x y = .hole := by rfl

@[simp] theorem swapVar_appL (x y : V) (C : NameCtx V) (u : Term V) :
    (NameCtx.appL C u).swapVar x y = .appL (C.swapVar x y) (u.swapVar x y) := by
      simp [swapVar_apply, Term.swapVar_apply]

@[simp] theorem swapVar_esubL (x y : V) (C : NameCtx V) (z : V) (u : Term V) :
    (NameCtx.esubL C z u).swapVar x y =
      .esubL (C.swapVar x y) (Equiv.swap x y z) (u.swapVar x y) := by
        simp [swapVar_apply, Term.swapVar_apply]

/-- Swapping a variable with itself leaves a call-by-name context unchanged. -/
@[simp] theorem swapVar_self (x : V) (C : NameCtx V) : C.swapVar x x = C := by
  rw [swapVar_apply, Equiv.swap_self]; exact perm_one C

/-- Variable swapping on call-by-name contexts is symmetric. -/
theorem swapVar_comm (x y : V) (C : NameCtx V) : C.swapVar x y = C.swapVar y x := by
  rw [swapVar_apply, swapVar_apply, Equiv.swap_comm]

/-- Swapping the same pair of variables twice is the identity. -/
@[simp] theorem swapVar_swapVar (x y : V) (C : NameCtx V) :
    (C.swapVar x y).swapVar x y = C := by
  rw [swapVar_apply, swapVar_apply, ← perm_mul, Equiv.swap_mul_self, perm_one]

/-- Permutations conjugate variable swappings on call-by-name contexts. -/
theorem swapVar_perm (π : Equiv.Perm V) (x y : V) (C : NameCtx V) :
    (C.swapVar x y).perm π = (C.perm π).swapVar (π x) (π y) := by
  induction C <;> simp [*, Term.swapVar_perm, perm_swap_apply]

/-- Plugging commutes with variable swapping on call-by-name contexts. -/
@[simp] theorem plug_swapVar (x y : V) (C : NameCtx V) (t : Term V) :
    (C.swapVar x y).plug (t.swapVar x y) = (C.plug t).swapVar x y := by
  rw [swapVar_apply, Term.swapVar_apply, plug_perm, ← Term.swapVar_apply]

/-- Captured variables transform equivariantly under variable swapping. -/
theorem capturedVars_swapVar (x y : V) (C : NameCtx V) :
    (C.swapVar x y).capturedVars = C.capturedVars.image (Equiv.swap x y) :=
  capturedVars_perm (Equiv.swap x y) C

/-- Membership of a variable in `(C.swapVar x y).capturedVars`. -/
@[simp] theorem mem_capturedVars_swapVar_iff (x y z : V) (C : NameCtx V) :
    z ∈ (C.swapVar x y).capturedVars ↔ Equiv.swap x y z ∈ C.capturedVars := by
  rw [swapVar_apply, mem_capturedVars_perm_iff, Equiv.symm_swap]

/-- Variable swapping distributes over call-by-name context composition. -/
theorem comp_swapVar (x y : V) (C₁ C₂ : NameCtx V) :
    (C₁.comp C₂).swapVar x y = (C₁.swapVar x y).comp (C₂.swapVar x y) :=
  comp_perm (Equiv.swap x y) C₁ C₂

/-- Plugging a term into a call-by-name context yields a value iff the context is the hole and
the plugged term is a value. -/
theorem isValue_plug_iff (C : NameCtx V) (t : Term V) :
    (C.plug t).IsValue ↔ C = .hole ∧ t.IsValue := by
  cases C <;> simp

end NameCtx

/-! ### 4. Call-by-Value Applicative Contexts (`CbVCtx`) -/

/-- Call-by-value applicative contexts `E ::= ⟨·⟩ | E u | t E` over LSC terms. -/
inductive CbVCtx (V : Type u) [DecidableEq V] : Type u
  /-- The empty context (hole) `⟨·⟩`. -/
  | hole : CbVCtx V
  /-- Left application context `C u`. -/
  | appL (C : CbVCtx V) (u : Term V) : CbVCtx V
  /-- Right application context `t C`. -/
  | appR (t : Term V) (C : CbVCtx V) : CbVCtx V

namespace CbVCtx

/-- Plug a term `t` into the hole of a call-by-value context `C`. -/
def plug : CbVCtx V → Term V → Term V
  | .hole, t => t
  | .appL C u, t => .app (C.plug t) u
  | .appR s C, t => .app s (C.plug t)

/-- Definitional unfolding of `CbVCtx.plug`. -/
theorem plug_def (C : CbVCtx V) (t : Term V) :
    C.plug t = match C with
      | .hole => t
      | .appL C' u => .app (C'.plug t) u
      | .appR s C' => .app s (C'.plug t) := by
  cases C <;> rfl

@[simp] theorem plug_hole (t : Term V) : (CbVCtx.hole : CbVCtx V).plug t = t := by rfl

@[simp] theorem plug_appL (C : CbVCtx V) (u t : Term V) :
    (CbVCtx.appL C u).plug t = .app (C.plug t) u := by rfl

@[simp] theorem plug_appR (s : Term V) (C : CbVCtx V) (t : Term V) :
    (CbVCtx.appR s C).plug t = .app s (C.plug t) := by rfl

/-- Variables bound around the hole of a call-by-value context `C` (always empty). -/
def capturedVars : CbVCtx V → Finset V
  | .hole => ∅
  | .appL C _ => C.capturedVars
  | .appR _ C => C.capturedVars

/-- Definitional unfolding of `CbVCtx.capturedVars`. -/
theorem capturedVars_def (C : CbVCtx V) :
    C.capturedVars = match C with
      | .hole => ∅
      | .appL C' _ => C'.capturedVars
      | .appR _ C' => C'.capturedVars := by
  cases C <;> rfl

@[simp] theorem capturedVars_hole : (CbVCtx.hole : CbVCtx V).capturedVars = ∅ := by rfl

@[simp] theorem capturedVars_appL (C : CbVCtx V) (u : Term V) :
    (CbVCtx.appL C u).capturedVars = C.capturedVars := by rfl

@[simp] theorem capturedVars_appR (t : Term V) (C : CbVCtx V) :
    (CbVCtx.appR t C).capturedVars = C.capturedVars := by rfl

/-- Every call-by-value context captures no variables. -/
theorem capturedVars_eq_empty (C : CbVCtx V) : C.capturedVars = ∅ := by
  induction C <;> simp [*]

/-- Compose an outer call-by-value context `C₁` with an inner call-by-value context `C₂`. -/
def comp : CbVCtx V → CbVCtx V → CbVCtx V
  | .hole, C₂ => C₂
  | .appL C₁ u, C₂ => .appL (C₁.comp C₂) u
  | .appR t C₁, C₂ => .appR t (C₁.comp C₂)

/-- Definitional unfolding of `CbVCtx.comp`. -/
theorem comp_def (C₁ C₂ : CbVCtx V) :
    C₁.comp C₂ = match C₁ with
      | .hole => C₂
      | .appL C₁' u => .appL (C₁'.comp C₂) u
      | .appR t C₁' => .appR t (C₁'.comp C₂) := by
  cases C₁ <;> rfl

@[simp] theorem hole_comp (C : CbVCtx V) : CbVCtx.hole.comp C = C := by rfl

@[simp] theorem appL_comp (C₁ : CbVCtx V) (u : Term V) (C₂ : CbVCtx V) :
    (CbVCtx.appL C₁ u).comp C₂ = .appL (C₁.comp C₂) u := by rfl

@[simp] theorem appR_comp (t : Term V) (C₁ C₂ : CbVCtx V) :
    (CbVCtx.appR t C₁).comp C₂ = .appR t (C₁.comp C₂) := by rfl

/-- The hole is a right identity for call-by-value context composition. -/
@[simp] theorem comp_hole (C : CbVCtx V) : C.comp .hole = C := by
  induction C <;> simp [*]

/-- Composition of call-by-value contexts is associative. -/
theorem comp_assoc (C₁ C₂ C₃ : CbVCtx V) :
    (C₁.comp C₂).comp C₃ = C₁.comp (C₂.comp C₃) := by
  induction C₁ <;> simp [*]

/-- Plugging into a composed call-by-value context equals iterated plugging. -/
@[simp] theorem plug_comp (C₁ C₂ : CbVCtx V) (t : Term V) :
    (C₁.comp C₂).plug t = C₁.plug (C₂.plug t) := by
  induction C₁ <;> simp [*]

/-- Captured variables of a composed call-by-value context equal the union of captured variables. -/
@[simp] theorem capturedVars_comp (C₁ C₂ : CbVCtx V) :
    (C₁.comp C₂).capturedVars = C₁.capturedVars ∪ C₂.capturedVars := by
  induction C₁ <;> simp [*]

/-- Action of a variable permutation `π` on a call-by-value context. -/
def perm (π : Equiv.Perm V) : CbVCtx V → CbVCtx V
  | .hole => .hole
  | .appL C u => .appL (C.perm π) (u.perm π)
  | .appR t C => .appR (t.perm π) (C.perm π)

/-- Definitional unfolding of `CbVCtx.perm`. -/
theorem perm_def (π : Equiv.Perm V) (C : CbVCtx V) :
    C.perm π = match C with
      | .hole => .hole
      | .appL C' u => .appL (C'.perm π) (u.perm π)
      | .appR t C' => .appR (t.perm π) (C'.perm π) := by
  cases C <;> rfl

@[simp] theorem perm_hole (π : Equiv.Perm V) : (CbVCtx.hole : CbVCtx V).perm π = .hole := by rfl

@[simp] theorem perm_appL (π : Equiv.Perm V) (C : CbVCtx V) (u : Term V) :
    (CbVCtx.appL C u).perm π = .appL (C.perm π) (u.perm π) := by rfl

@[simp] theorem perm_appR (π : Equiv.Perm V) (t : Term V) (C : CbVCtx V) :
    (CbVCtx.appR t C).perm π = .appR (t.perm π) (C.perm π) := by rfl

/-- The identity permutation acts trivially on call-by-value contexts. -/
@[simp] theorem perm_one (C : CbVCtx V) : C.perm 1 = C := by
  induction C <;> simp [*]

/-- Permutation action on call-by-value contexts is compatible with group multiplication. -/
theorem perm_mul (π₁ π₂ : Equiv.Perm V) (C : CbVCtx V) :
    C.perm (π₁ * π₂) = (C.perm π₂).perm π₁ := by
  induction C <;> simp [*, Term.perm_mul]

/-- Applying `π⁻¹` cancels `π` on a call-by-value context. -/
@[simp] theorem perm_inv_perm (π : Equiv.Perm V) (C : CbVCtx V) :
    (C.perm π).perm π⁻¹ = C := by
  rw [← perm_mul, inv_mul_cancel, perm_one]

/-- Applying `π` cancels `π⁻¹` on a call-by-value context. -/
@[simp] theorem perm_perm_inv (π : Equiv.Perm V) (C : CbVCtx V) :
    (C.perm π⁻¹).perm π = C := by
  rw [← perm_mul, mul_inv_cancel, perm_one]

/-- Plugging commutes with variable permutations on call-by-value contexts. -/
@[simp] theorem plug_perm (π : Equiv.Perm V) (C : CbVCtx V) (t : Term V) :
    (C.perm π).plug (t.perm π) = (C.plug t).perm π := by
  induction C <;> simp [*]

/-- Captured variables transform equivariantly under permutations. -/
theorem capturedVars_perm (π : Equiv.Perm V) (C : CbVCtx V) :
    (C.perm π).capturedVars = C.capturedVars.image π := by
  induction C <;> simp [*]

/-- Membership of a variable in `(C.perm π).capturedVars`. -/
@[simp] theorem mem_capturedVars_perm_iff (π : Equiv.Perm V) (C : CbVCtx V) (x : V) :
    x ∈ (C.perm π).capturedVars ↔ π.symm x ∈ C.capturedVars := by
  rw [capturedVars_perm, mem_image_perm_iff]

/-- Permutation action distributes over call-by-value context composition. -/
theorem comp_perm (π : Equiv.Perm V) (C₁ C₂ : CbVCtx V) :
    (C₁.comp C₂).perm π = (C₁.perm π).comp (C₂.perm π) := by
  induction C₁ <;> simp [*]

/-- Swap two variables `x` and `y` throughout a call-by-value context. -/
def swapVar (x y : V) (C : CbVCtx V) : CbVCtx V := C.perm (Equiv.swap x y)

/-- Definitional unfolding of `CbVCtx.swapVar`. -/
theorem swapVar_def (x y : V) (C : CbVCtx V) :
    C.swapVar x y = C.perm (Equiv.swap x y) := by rfl

/-- Application equation for `CbVCtx.swapVar`. -/
theorem swapVar_apply (x y : V) (C : CbVCtx V) :
    C.swapVar x y = C.perm (Equiv.swap x y) := by rfl

@[simp] theorem swapVar_hole (x y : V) :
    (CbVCtx.hole : CbVCtx V).swapVar x y = .hole := by rfl

@[simp] theorem swapVar_appL (x y : V) (C : CbVCtx V) (u : Term V) :
    (CbVCtx.appL C u).swapVar x y = .appL (C.swapVar x y) (u.swapVar x y) := by
      simp [swapVar_apply, Term.swapVar_apply]

@[simp] theorem swapVar_appR (x y : V) (t : Term V) (C : CbVCtx V) :
    (CbVCtx.appR t C).swapVar x y = .appR (t.swapVar x y) (C.swapVar x y) := by
      simp [swapVar_apply, Term.swapVar_apply]

/-- Swapping a variable with itself leaves a call-by-value context unchanged. -/
@[simp] theorem swapVar_self (x : V) (C : CbVCtx V) : C.swapVar x x = C := by
  rw [swapVar_apply, Equiv.swap_self]; exact perm_one C

/-- Variable swapping on call-by-value contexts is symmetric. -/
theorem swapVar_comm (x y : V) (C : CbVCtx V) : C.swapVar x y = C.swapVar y x := by
  rw [swapVar_apply, swapVar_apply, Equiv.swap_comm]

/-- Swapping the same pair of variables twice is the identity. -/
@[simp] theorem swapVar_swapVar (x y : V) (C : CbVCtx V) :
    (C.swapVar x y).swapVar x y = C := by
  rw [swapVar_apply, swapVar_apply, ← perm_mul, Equiv.swap_mul_self, perm_one]

/-- Permutations conjugate variable swappings on call-by-value contexts. -/
theorem swapVar_perm (π : Equiv.Perm V) (x y : V) (C : CbVCtx V) :
    (C.swapVar x y).perm π = (C.perm π).swapVar (π x) (π y) := by
  induction C <;> simp [*, Term.swapVar_perm]

/-- Plugging commutes with variable swapping on call-by-value contexts. -/
@[simp] theorem plug_swapVar (x y : V) (C : CbVCtx V) (t : Term V) :
    (C.swapVar x y).plug (t.swapVar x y) = (C.plug t).swapVar x y := by
  rw [swapVar_apply, Term.swapVar_apply, plug_perm, ← Term.swapVar_apply]

/-- Captured variables transform equivariantly under variable swapping. -/
theorem capturedVars_swapVar (x y : V) (C : CbVCtx V) :
    (C.swapVar x y).capturedVars = C.capturedVars.image (Equiv.swap x y) :=
  capturedVars_perm (Equiv.swap x y) C

/-- Membership of a variable in `(C.swapVar x y).capturedVars`. -/
@[simp] theorem mem_capturedVars_swapVar_iff (x y z : V) (C : CbVCtx V) :
    z ∈ (C.swapVar x y).capturedVars ↔ Equiv.swap x y z ∈ C.capturedVars := by
  rw [swapVar_apply, mem_capturedVars_perm_iff, Equiv.symm_swap]

/-- Variable swapping distributes over call-by-value context composition. -/
theorem comp_swapVar (x y : V) (C₁ C₂ : CbVCtx V) :
    (C₁.comp C₂).swapVar x y = (C₁.swapVar x y).comp (C₂.swapVar x y) :=
  comp_perm (Equiv.swap x y) C₁ C₂

/-- Plugging a term into a call-by-value context yields a value iff the context is the hole and
the plugged term is a value. -/
theorem isValue_plug_iff (C : CbVCtx V) (t : Term V) :
    (C.plug t).IsValue ↔ C = .hole ∧ t.IsValue := by
  cases C <;> simp

end CbVCtx

/-! ### 5. Full Contexts (`FullCtx`) -/

/-- Full contexts `C ::= ⟨·⟩ | λx. C | C u | t C | C[x ← u] | t[x ← C]` over LSC terms. -/
inductive FullCtx (V : Type u) [DecidableEq V] : Type u
  /-- The empty context (hole) `⟨·⟩`. -/
  | hole : FullCtx V
  /-- Lambda abstraction context `λx. C`. -/
  | lam (x : V) (C : FullCtx V) : FullCtx V
  /-- Left application context `C u`. -/
  | appL (C : FullCtx V) (u : Term V) : FullCtx V
  /-- Right application context `t C`. -/
  | appR (t : Term V) (C : FullCtx V) : FullCtx V
  /-- Left explicit substitution context `C[x ← u]` with hole in the body. -/
  | esubL (C : FullCtx V) (x : V) (u : Term V) : FullCtx V
  /-- Right explicit substitution context `t[x ← C]` with hole in the argument. -/
  | esubR (t : Term V) (x : V) (C : FullCtx V) : FullCtx V

namespace FullCtx

/-- Plug a term `t` into the hole of a full context `C`. -/
def plug : FullCtx V → Term V → Term V
  | .hole, t => t
  | .lam x C, t => .lam x (C.plug t)
  | .appL C u, t => .app (C.plug t) u
  | .appR s C, t => .app s (C.plug t)
  | .esubL C x u, t => .esub (C.plug t) x u
  | .esubR s x C, t => .esub s x (C.plug t)

/-- Definitional unfolding of `FullCtx.plug`. -/
theorem plug_def (C : FullCtx V) (t : Term V) :
    C.plug t = match C with
      | .hole => t
      | .lam x C' => .lam x (C'.plug t)
      | .appL C' u => .app (C'.plug t) u
      | .appR s C' => .app s (C'.plug t)
      | .esubL C' x u => .esub (C'.plug t) x u
      | .esubR s x C' => .esub s x (C'.plug t) := by
  cases C <;> rfl

@[simp] theorem plug_hole (t : Term V) : (FullCtx.hole : FullCtx V).plug t = t := by rfl

@[simp] theorem plug_lam (x : V) (C : FullCtx V) (t : Term V) :
    (FullCtx.lam x C).plug t = .lam x (C.plug t) := by rfl

@[simp] theorem plug_appL (C : FullCtx V) (u t : Term V) :
    (FullCtx.appL C u).plug t = .app (C.plug t) u := by rfl

@[simp] theorem plug_appR (s : Term V) (C : FullCtx V) (t : Term V) :
    (FullCtx.appR s C).plug t = .app s (C.plug t) := by rfl

@[simp] theorem plug_esubL (C : FullCtx V) (x : V) (u t : Term V) :
    (FullCtx.esubL C x u).plug t = .esub (C.plug t) x u := by rfl

@[simp] theorem plug_esubR (s : Term V) (x : V) (C : FullCtx V) (t : Term V) :
    (FullCtx.esubR s x C).plug t = .esub s x (C.plug t) := by rfl

/-- Variables bound around the hole of a full context `C`. In `esubR t x C`, `x` is bound in
`t` rather than in `C`. -/
def capturedVars : FullCtx V → Finset V
  | .hole => ∅
  | .lam x C => insert x C.capturedVars
  | .appL C _ => C.capturedVars
  | .appR _ C => C.capturedVars
  | .esubL C x _ => insert x C.capturedVars
  | .esubR _ _ C => C.capturedVars

/-- Definitional unfolding of `FullCtx.capturedVars`. -/
theorem capturedVars_def (C : FullCtx V) :
    C.capturedVars = match C with
      | .hole => ∅
      | .lam x C' => insert x C'.capturedVars
      | .appL C' _ => C'.capturedVars
      | .appR _ C' => C'.capturedVars
      | .esubL C' x _ => insert x C'.capturedVars
      | .esubR _ _ C' => C'.capturedVars := by
  cases C <;> rfl

@[simp] theorem capturedVars_hole : (FullCtx.hole : FullCtx V).capturedVars = ∅ := by rfl

@[simp] theorem capturedVars_lam (x : V) (C : FullCtx V) :
    (FullCtx.lam x C).capturedVars = insert x C.capturedVars := by rfl

@[simp] theorem capturedVars_appL (C : FullCtx V) (u : Term V) :
    (FullCtx.appL C u).capturedVars = C.capturedVars := by rfl

@[simp] theorem capturedVars_appR (t : Term V) (C : FullCtx V) :
    (FullCtx.appR t C).capturedVars = C.capturedVars := by rfl

@[simp] theorem capturedVars_esubL (C : FullCtx V) (x : V) (u : Term V) :
    (FullCtx.esubL C x u).capturedVars = insert x C.capturedVars := by rfl

@[simp] theorem capturedVars_esubR (t : Term V) (x : V) (C : FullCtx V) :
    (FullCtx.esubR t x C).capturedVars = C.capturedVars := by rfl

/-- Compose an outer full context `C₁` with an inner full context `C₂`. -/
def comp : FullCtx V → FullCtx V → FullCtx V
  | .hole, C₂ => C₂
  | .lam x C₁, C₂ => .lam x (C₁.comp C₂)
  | .appL C₁ u, C₂ => .appL (C₁.comp C₂) u
  | .appR t C₁, C₂ => .appR t (C₁.comp C₂)
  | .esubL C₁ x u, C₂ => .esubL (C₁.comp C₂) x u
  | .esubR t x C₁, C₂ => .esubR t x (C₁.comp C₂)

/-- Definitional unfolding of `FullCtx.comp`. -/
theorem comp_def (C₁ C₂ : FullCtx V) :
    C₁.comp C₂ = match C₁ with
      | .hole => C₂
      | .lam x C₁' => .lam x (C₁'.comp C₂)
      | .appL C₁' u => .appL (C₁'.comp C₂) u
      | .appR t C₁' => .appR t (C₁'.comp C₂)
      | .esubL C₁' x u => .esubL (C₁'.comp C₂) x u
      | .esubR t x C₁' => .esubR t x (C₁'.comp C₂) := by
  cases C₁ <;> rfl

@[simp] theorem hole_comp (C : FullCtx V) : FullCtx.hole.comp C = C := by rfl

@[simp] theorem lam_comp (x : V) (C₁ C₂ : FullCtx V) :
    (FullCtx.lam x C₁).comp C₂ = .lam x (C₁.comp C₂) := by rfl

@[simp] theorem appL_comp (C₁ : FullCtx V) (u : Term V) (C₂ : FullCtx V) :
    (FullCtx.appL C₁ u).comp C₂ = .appL (C₁.comp C₂) u := by rfl

@[simp] theorem appR_comp (t : Term V) (C₁ C₂ : FullCtx V) :
    (FullCtx.appR t C₁).comp C₂ = .appR t (C₁.comp C₂) := by rfl

@[simp] theorem esubL_comp (C₁ : FullCtx V) (x : V) (u : Term V) (C₂ : FullCtx V) :
    (FullCtx.esubL C₁ x u).comp C₂ = .esubL (C₁.comp C₂) x u := by rfl

@[simp] theorem esubR_comp (t : Term V) (x : V) (C₁ C₂ : FullCtx V) :
    (FullCtx.esubR t x C₁).comp C₂ = .esubR t x (C₁.comp C₂) := by rfl

/-- The hole is a right identity for full-context composition. -/
@[simp] theorem comp_hole (C : FullCtx V) : C.comp .hole = C := by
  induction C <;> simp [*]

/-- Composition of full contexts is associative. -/
theorem comp_assoc (C₁ C₂ C₃ : FullCtx V) :
    (C₁.comp C₂).comp C₃ = C₁.comp (C₂.comp C₃) := by
  induction C₁ <;> simp [*]

/-- Plugging into a composed full context equals iterated plugging. -/
@[simp] theorem plug_comp (C₁ C₂ : FullCtx V) (t : Term V) :
    (C₁.comp C₂).plug t = C₁.plug (C₂.plug t) := by
  induction C₁ <;> simp [*]

/-- Captured variables of a composed full context equal the union of captured variables. -/
@[simp] theorem capturedVars_comp (C₁ C₂ : FullCtx V) :
    (C₁.comp C₂).capturedVars = C₁.capturedVars ∪ C₂.capturedVars := by
  induction C₁ <;> simp [*, Finset.insert_union]

/-- Action of a variable permutation `π` on a full context. -/
def perm (π : Equiv.Perm V) : FullCtx V → FullCtx V
  | .hole => .hole
  | .lam x C => .lam (π x) (C.perm π)
  | .appL C u => .appL (C.perm π) (u.perm π)
  | .appR t C => .appR (t.perm π) (C.perm π)
  | .esubL C x u => .esubL (C.perm π) (π x) (u.perm π)
  | .esubR t x C => .esubR (t.perm π) (π x) (C.perm π)

/-- Definitional unfolding of `FullCtx.perm`. -/
theorem perm_def (π : Equiv.Perm V) (C : FullCtx V) :
    C.perm π = match C with
      | .hole => .hole
      | .lam x C' => .lam (π x) (C'.perm π)
      | .appL C' u => .appL (C'.perm π) (u.perm π)
      | .appR t C' => .appR (t.perm π) (C'.perm π)
      | .esubL C' x u => .esubL (C'.perm π) (π x) (u.perm π)
      | .esubR t x C' => .esubR (t.perm π) (π x) (C'.perm π) := by
  cases C <;> rfl

@[simp] theorem perm_hole (π : Equiv.Perm V) : (FullCtx.hole : FullCtx V).perm π = .hole := by rfl

@[simp] theorem perm_lam (π : Equiv.Perm V) (x : V) (C : FullCtx V) :
    (FullCtx.lam x C).perm π = .lam (π x) (C.perm π) := by rfl

@[simp] theorem perm_appL (π : Equiv.Perm V) (C : FullCtx V) (u : Term V) :
    (FullCtx.appL C u).perm π = .appL (C.perm π) (u.perm π) := by rfl

@[simp] theorem perm_appR (π : Equiv.Perm V) (t : Term V) (C : FullCtx V) :
    (FullCtx.appR t C).perm π = .appR (t.perm π) (C.perm π) := by rfl

@[simp] theorem perm_esubL (π : Equiv.Perm V) (C : FullCtx V) (x : V) (u : Term V) :
    (FullCtx.esubL C x u).perm π = .esubL (C.perm π) (π x) (u.perm π) := by rfl

@[simp] theorem perm_esubR (π : Equiv.Perm V) (t : Term V) (x : V) (C : FullCtx V) :
    (FullCtx.esubR t x C).perm π = .esubR (t.perm π) (π x) (C.perm π) := by rfl

/-- The identity permutation acts trivially on full contexts. -/
@[simp] theorem perm_one (C : FullCtx V) : C.perm 1 = C := by
  induction C <;> simp [*]

/-- Permutation action on full contexts is compatible with group multiplication. -/
theorem perm_mul (π₁ π₂ : Equiv.Perm V) (C : FullCtx V) :
    C.perm (π₁ * π₂) = (C.perm π₂).perm π₁ := by
  induction C <;> simp [*, Term.perm_mul]

/-- Applying `π⁻¹` cancels `π` on a full context. -/
@[simp] theorem perm_inv_perm (π : Equiv.Perm V) (C : FullCtx V) :
    (C.perm π).perm π⁻¹ = C := by
  rw [← perm_mul, inv_mul_cancel, perm_one]

/-- Applying `π` cancels `π⁻¹` on a full context. -/
@[simp] theorem perm_perm_inv (π : Equiv.Perm V) (C : FullCtx V) :
    (C.perm π⁻¹).perm π = C := by
  rw [← perm_mul, mul_inv_cancel, perm_one]

/-- Plugging commutes with variable permutations on full contexts. -/
@[simp] theorem plug_perm (π : Equiv.Perm V) (C : FullCtx V) (t : Term V) :
    (C.perm π).plug (t.perm π) = (C.plug t).perm π := by
  induction C <;> simp [*]

/-- Captured variables transform equivariantly under permutations. -/
theorem capturedVars_perm (π : Equiv.Perm V) (C : FullCtx V) :
    (C.perm π).capturedVars = C.capturedVars.image π := by
  induction C <;> simp [*, Finset.image_insert]

/-- Membership of a variable in `(C.perm π).capturedVars`. -/
@[simp] theorem mem_capturedVars_perm_iff (π : Equiv.Perm V) (C : FullCtx V) (x : V) :
    x ∈ (C.perm π).capturedVars ↔ π.symm x ∈ C.capturedVars := by
  rw [capturedVars_perm, mem_image_perm_iff]

/-- Permutation action distributes over full-context composition. -/
theorem comp_perm (π : Equiv.Perm V) (C₁ C₂ : FullCtx V) :
    (C₁.comp C₂).perm π = (C₁.perm π).comp (C₂.perm π) := by
  induction C₁ <;> simp [*]

/-- Swap two variables `x` and `y` throughout a full context. -/
def swapVar (x y : V) (C : FullCtx V) : FullCtx V := C.perm (Equiv.swap x y)

/-- Definitional unfolding of `FullCtx.swapVar`. -/
theorem swapVar_def (x y : V) (C : FullCtx V) :
    C.swapVar x y = C.perm (Equiv.swap x y) := by rfl

/-- Application equation for `FullCtx.swapVar`. -/
theorem swapVar_apply (x y : V) (C : FullCtx V) :
    C.swapVar x y = C.perm (Equiv.swap x y) := by rfl

@[simp] theorem swapVar_hole (x y : V) :
    (FullCtx.hole : FullCtx V).swapVar x y = .hole := by rfl

@[simp] theorem swapVar_lam (x y z : V) (C : FullCtx V) :
    (FullCtx.lam z C).swapVar x y = .lam (Equiv.swap x y z) (C.swapVar x y) := by
  simp [swapVar_apply]

@[simp] theorem swapVar_appL (x y : V) (C : FullCtx V) (u : Term V) :
    (FullCtx.appL C u).swapVar x y = .appL (C.swapVar x y) (u.swapVar x y) := by
      simp [swapVar_apply, Term.swapVar_apply]

@[simp] theorem swapVar_appR (x y : V) (t : Term V) (C : FullCtx V) :
    (FullCtx.appR t C).swapVar x y = .appR (t.swapVar x y) (C.swapVar x y) := by
      simp [swapVar_apply, Term.swapVar_apply]

@[simp] theorem swapVar_esubL (x y : V) (C : FullCtx V) (z : V) (u : Term V) :
    (FullCtx.esubL C z u).swapVar x y =
      .esubL (C.swapVar x y) (Equiv.swap x y z) (u.swapVar x y) := by
        simp [swapVar_apply, Term.swapVar_apply]

@[simp] theorem swapVar_esubR (x y : V) (t : Term V) (z : V) (C : FullCtx V) :
    (FullCtx.esubR t z C).swapVar x y =
      .esubR (t.swapVar x y) (Equiv.swap x y z) (C.swapVar x y) := by
        simp [swapVar_apply, Term.swapVar_apply]

/-- Swapping a variable with itself leaves a full context unchanged. -/
@[simp] theorem swapVar_self (x : V) (C : FullCtx V) : C.swapVar x x = C := by
  rw [swapVar_apply, Equiv.swap_self]; exact perm_one C

/-- Variable swapping on full contexts is symmetric. -/
theorem swapVar_comm (x y : V) (C : FullCtx V) : C.swapVar x y = C.swapVar y x := by
  rw [swapVar_apply, swapVar_apply, Equiv.swap_comm]

/-- Swapping the same pair of variables twice is the identity. -/
@[simp] theorem swapVar_swapVar (x y : V) (C : FullCtx V) :
    (C.swapVar x y).swapVar x y = C := by
  rw [swapVar_apply, swapVar_apply, ← perm_mul, Equiv.swap_mul_self, perm_one]

/-- Permutations conjugate variable swappings on full contexts. -/
theorem swapVar_perm (π : Equiv.Perm V) (x y : V) (C : FullCtx V) :
    (C.swapVar x y).perm π = (C.perm π).swapVar (π x) (π y) := by
  induction C <;> simp [*, Term.swapVar_perm, perm_swap_apply]

/-- Plugging commutes with variable swapping on full contexts. -/
@[simp] theorem plug_swapVar (x y : V) (C : FullCtx V) (t : Term V) :
    (C.swapVar x y).plug (t.swapVar x y) = (C.plug t).swapVar x y := by
  rw [swapVar_apply, Term.swapVar_apply, plug_perm, ← Term.swapVar_apply]

/-- Captured variables transform equivariantly under variable swapping. -/
theorem capturedVars_swapVar (x y : V) (C : FullCtx V) :
    (C.swapVar x y).capturedVars = C.capturedVars.image (Equiv.swap x y) :=
  capturedVars_perm (Equiv.swap x y) C

/-- Membership of a variable in `(C.swapVar x y).capturedVars`. -/
@[simp] theorem mem_capturedVars_swapVar_iff (x y z : V) (C : FullCtx V) :
    z ∈ (C.swapVar x y).capturedVars ↔ Equiv.swap x y z ∈ C.capturedVars := by
  rw [swapVar_apply, mem_capturedVars_perm_iff, Equiv.symm_swap]

/-- Variable swapping distributes over full-context composition. -/
theorem comp_swapVar (x y : V) (C₁ C₂ : FullCtx V) :
    (C₁.comp C₂).swapVar x y = (C₁.swapVar x y).comp (C₂.swapVar x y) :=
  comp_perm (Equiv.swap x y) C₁ C₂

end FullCtx
/-! ### 6. Non-Vacuity Witnesses -/

section Witnesses

/-- Positive and negative witnesses on `V = ℕ`: plugging into `SubCtx` places the plugged term
under explicit substitutions while recording captured binders, whereas `SubCtx.hole` captures no
variables. -/
theorem exists_ctx_plug_and_capture_witnesses :
    (SubCtx.esub (.hole : SubCtx ℕ) 0 (.var 1)).plug (.var 2) =
        Term.esub (.var 2) 0 (.var 1) ∧
      (0 : ℕ) ∈ (SubCtx.esub (.hole : SubCtx ℕ) 0 (.var 1)).capturedVars ∧
      (SubCtx.hole : SubCtx ℕ).capturedVars = ∅ :=
  ⟨rfl, by simp, rfl⟩

end Witnesses

end Basic

end LinearSubstitutionCalculus
